import GeasSpec.Expand
import GeasSpec.Builtins

/-!
# Expression evaluation (`asm/evaluator.go`, `asm/evaluator_builtins.go`)

Values are `lzint.Value`s; arithmetic works on the integer part (`Value.Int()`), so leading
zero bytes are dropped by every operation (`evaluator.go:212-303`).

Label references evaluate to the PC of the referenced label instance. Before label positions are
known (`labelsValid = false`, the pre-evaluation pass) every label reference yields the special
`unassigned` outcome (`evaluator.go:38,127-160,198-210`), as does a reference to a label that was
never instantiated.
-/

namespace Geas.Spec

/-- Evaluation environment (`evalEnvironment`, `evaluator.go:69-81`): an expanded section
(document + instruction-macro arguments), or the body of an expression macro call (its
definition's document + parameter bindings; no instruction-macro arguments,
`evaluator.go:84-90`). -/
inductive Env where
  | sec (s : SecEnv)
  | call (doc : DocPath) (vars : List (Bytes × Value))
  deriving Inhabited

/-- Evaluation failure: a `Fail` of the spec, or the `unassignedLabelError` signal. -/
inductive EFail where
  | fail (f : Fail)
  | unassigned
  deriving DecidableEq, Repr, Inhabited

abbrev ERes := Except EFail

@[inline] def ERes.lift {α : Type} : Res α → ERes α
  | .ok a => .ok a
  | .error f => .error (.fail f)

@[inline] def eerr {α : Type} (msg : String) : ERes α := .error (.fail (.error msg))

/-- What the evaluator knows about the compiled program. -/
structure EvalCtx where
  prog : Program
  /-- `labelsValid` (`evaluator.go:38`) -/
  labelsValid : Bool
  /-- PCs of the label instances, in program order (`labelInstr`; later instances of the same
  key overwrite earlier ones, `evaluator.go:106-115`) -/
  marks : List ((LabelKey × LabelDef) × Nat)
  /-- instantiated global labels -/
  globals : List (Bytes × LabelDef)
  /-- `assemble()` of an already resolved file name: compile it with the current fork as the
  default fork (`evaluator_builtins.go:188-222`) -/
  asm : Bytes → Res Bytes

/-- Integer arithmetic of `big.Int` (`evaluator.go:231-303`). Division and modulo are
Euclidean (Go `big.Int.Div`/`Mod`), bitwise operations use two's complement, shifts are
arithmetic and their amount must be in `[0, MaxUint]` (`MaxUint = 2^64 - 1`, 64-bit Go). -/
def arithInt (op : ArithOp) (a b : Int) : Res Int :=
  match op with
  | .plus => .ok (a + b)
  | .minus => .ok (a - b)
  | .mul => .ok (a * b)
  | .div => if b == 0 then err "division by zero" else .ok (Int.ediv a b)
  | .mod => if b == 0 then err "modulo by zero" else .ok (Int.emod a b)
  | .and => .ok (intAnd a b)
  | .or => .ok (intOr a b)
  | .xor => .ok (intXor a b)
  | .lshift =>
    if b < 0 then err "negative lshift amount"
    else if b > 2 ^ 64 - 1 then err "lshift amount overflows uint"
    else .ok (a <<< b.toNat)
  | .rshift =>
    if b < 0 then err "negative rshift amount"
    else if b > 2 ^ 64 - 1 then err "rshift amount overflows uint"
    else .ok (a >>> b.toNat)
where
  /-- two's complement AND (`-[n+1] = ~n`) -/
  intAnd : Int → Int → Int
    | .ofNat a, .ofNat b => .ofNat (a &&& b)
    | .ofNat a, .negSucc n => .ofNat (a ^^^ (a &&& n))
    | .negSucc m, .ofNat b => .ofNat (b ^^^ (b &&& m))
    | .negSucc m, .negSucc n => .negSucc (m ||| n)
  intOr : Int → Int → Int
    | .ofNat a, .ofNat b => .ofNat (a ||| b)
    | .ofNat a, .negSucc n => .negSucc (n ^^^ (n &&& a))
    | .negSucc m, .ofNat b => .negSucc (m ^^^ (m &&& b))
    | .negSucc m, .negSucc n => .negSucc (m &&& n)
  intXor : Int → Int → Int
    | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
    | .ofNat a, .negSucc n => .negSucc (a ^^^ n)
    | .negSucc m, .ofNat b => .negSucc (m ^^^ b)
    | .negSucc m, .negSucc n => .ofNat (m ^^^ n)

namespace EvalCtx

/-- The document of an environment. -/
def envDoc : Env → DocRef
  | .sec s => s.doc
  | .call d _ => .loaded d

/-- `lookupLabel` + `evalLabelRef` (`evaluator.go:127-160,198-210`). -/
def labelValue (ctx : EvalCtx) (env : Env) (name : Bytes) (dotted : Bool) : ERes Value :=
  if !ctx.labelsValid then .error .unassigned else
  let doc := envDoc env
  match lookupLabelDef ctx.prog ctx.globals name doc with
  | none => eerr "undefined label"
  | some l =>
    if dotted && !l.dotted then eerr "can't use @.name to refer to label name:" else
    let pcOf (k : LabelKey) : Option Nat := lookup (k, l) ctx.marks.reverse
    let pc :=
      if isGlobalName name then pcOf .global
      else (ctx.prog.refChain doc).findSome? fun d => pcOf (.local d)
    match pc with
    | some pc => .ok (Value.ofInt pc)
    | none => .error .unassigned

end EvalCtx

/-- Builtin expression macros (`evaluator_builtins.go:36-47`). `ev` evaluates an argument in the
calling environment, `file` is the file of that environment's document (`env.doc.File`). Returns
`none` if `name` is not a builtin. -/
def builtin (ctx : EvalCtx) (fuel : Nat) (file : Bytes) (ev : Expr → ERes Value) (name : Bytes)
    (args : List Expr) : Option (ERes Value) :=
  let one : ERes Expr := match args with
    | [a] => .ok a
    | _ => eerr "invalid number of arguments"
  let evBytes (a : Expr) : ERes Bytes := do
    let v ← ev a
    ERes.lift v.toBytes
  let litText : ERes Bytes := do
    match (← one) with
    | .lit text _ _ => .ok text
    | _ => eerr "requires literal argument"
  if name == bs "len" then some do
    let v ← ev (← one); .ok (Value.ofInt v.byteLen)
  else if name == bs "abs" then some do
    let v ← ev (← one); .ok (Value.ofInt v.int.natAbs)
  else if name == bs "intbits" || name == bs "bitlen" then some do
    let v ← ev (← one); .ok (Value.ofInt v.integerBitLen)
  else if name == bs "bytelen" then some do
    let v ← ev (← one); .ok (Value.ofInt ((v.integerBitLen + 7) / 8))
  else if name == bs "address" then some do
    let a ← ERes.lift (Address.parse (← litText)); .ok (Value.ofBytes a)
  else if name == bs "selector" then some do
    let t ← litText
    ERes.lift (Selector.check fuel t)
    .ok (Value.ofBytes ((keccak256 t).take 4))
  else if name == bs "keccak256" then some do
    let b ← evBytes (← one); .ok (Value.ofBytes (keccak256 b))
  else if name == bs "sha256" then some do
    let b ← evBytes (← one); .ok (Value.ofBytes (sha256 b))
  else if name == bs "assemble" then some do
    let b ← evBytes (← one)
    let f ← ERes.lift (resolveRelative file b)
    let out ← ERes.lift (ctx.asm f)
    .ok (Value.ofBytes out)
  else none

/-- `evaluator.eval` (`evaluator.go:168-187`). `stack` lists the expression macros being evaluated
(`inStack`, used to reject recursion, `evaluator.go:374-385`). -/
def eval : Nat → EvalCtx → List StmtId → Env → Expr → ERes Value
  | 0, _, _, _, _ => .error (.fail .fuel)
  | n + 1, ctx, stack, env, e =>
    match e with
    | .lit _ _ v => .ok v
    | .labelRef name dotted => ctx.labelValue env name dotted
    | .group inner => eval n ctx stack env inner
    | .unary _ a => do
      -- the parser only produces unary minus (`parse.go:719-732`)
      let v ← eval n ctx stack env a
      .ok (Value.ofInt (- v.int))
    | .binary op l r => do
      let a ← eval n ctx stack env l
      let b ← eval n ctx stack env r
      let c ← ERes.lift (arithInt op a.int b.int)
      .ok (Value.ofInt c)
    | .var name =>
      -- `evalVariable` (`evaluator.go:305-321`)
      match env with
      | .call _ vars =>
        match lookup name vars with
        | some v => .ok v
        | none => eerr "undefined macro parameter"
      | .sec s =>
        match s.args with
        | none => eerr "undefined macro parameter"
        | some (m, args, callsite) =>
          match indexOf? name m.params with
          | none => eerr "undefined macro parameter"
          | some i =>
            match args[i]? with
            | some a => eval n ctx stack (.sec callsite) a
            | none => eerr "undefined macro parameter"   -- not reached: arity was checked
    | .call name isBuiltin args =>
      -- `evalMacroCall` (`evaluator.go:323-365`)
      let doc := EvalCtx.envDoc env
      let file := ctx.prog.fileOf doc
      let bi (missing : String) : ERes Value :=
        (builtin ctx n file (eval n ctx stack env) name args).getD (eerr missing)
      if isBuiltin then bi "undefined builtin macro"
      else match ctx.prog.lookupExpr name (Program.scopeDoc doc) with
        -- no user-defined macro: try the builtin of that name
        | none => bi "undefined macro"
        | some d =>
          if args.length != d.params.length then eerr "invalid number of arguments" else do
          -- arguments are evaluated in the calling environment, before the recursion check
          let vals ← args.mapM (eval n ctx stack env)
          if stack.contains d.id then eerr "recursive call of macro" else
          -- later bindings of a repeated parameter name win (Go map assignment)
          eval n ctx (d.id :: stack) (.call d.doc (d.params.zip vals).reverse) d.body

end Geas.Spec
