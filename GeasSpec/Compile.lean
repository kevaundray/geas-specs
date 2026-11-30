import GeasSpec.Eval

/-!
# Compilation (`asm/compiler.go`, `asm/compiler_eval.go`)

After expansion (`Expand.lean`):

1. **Pre-evaluation** (`preEvaluateArgs`, `compiler_eval.go:31-76`), labels unknown: every
   `#bytes` value is evaluated to bytes (a label reference is an error); every push argument is
   evaluated — if it reaches a label reference it is deferred, otherwise its value and size are
   fixed (variable-size `push` gets the minimal size, at least 1 if the fork lacks `PUSH0`).
2. **Push sizing** (`compiler.go:204-227`, `evaluateArgs`): deferred pushes start with size 1
   (or their explicit size). Repeat: compute PCs; evaluate the deferred pushes in program order;
   at the first variable-size push whose value does not fit, grow that push by one byte and
   start over; any other error is fatal. This is the exact Go iteration (it need not reach the
   smallest consistent sizes when label expressions are non-monotonic).
3. **PC labels** must equal the final PC at their position (`checkPCLabels`).
4. **Output** (`generateOutput`, `compiler.go:249-317`): opcodes with immediates, `#bytes`
   data, and pushes `0x5f + size` followed by the value left-padded to `size` bytes.
-/

namespace Geas.Spec

/-- A pre-evaluated item. -/
inductive Slot where
  | label (key : LabelKey) (ldef : LabelDef)
  /-- fixed output bytes (opcodes, `#bytes`) -/
  | fixed (out : Bytes)
  | pcLabel (pc : Nat)
  /-- push whose argument does not depend on labels: size and value bytes -/
  | push (size : Nat) (data : Bytes)
  /-- push whose argument depends on labels: explicit size (if any), current size, argument -/
  | pushL (explicit : Option Nat) (size : Nat) (arg : Expr) (env : SecEnv)
  deriving Inhabited

/-- Encoded size of a slot (`instruction.encodedSize`). -/
def Slot.size : Slot → Nat
  | .label .. | .pcLabel _ => 0
  | .fixed out => out.length
  | .push size _ | .pushL _ size _ _ => 1 + size

/-- Outcome of `assignPushArg` (`compiler_eval.go:110-134`). -/
inductive PushFit where
  | ok (size : Nat) (data : Bytes)
  /-- `ecVariablePushOverflow`: grow and retry -/
  | grow

/-- `assignPushArg`: `setSize` is true during pre-evaluation. -/
def assignPushArg (fork : Fork) (explicit : Option Nat) (size : Nat) (v : Value) (setSize : Bool) :
    Res PushFit :=
  if v.int < 0 then err "expression result is negative number" else
  let b := natToBytesBE v.int.toNat
  if b.length > 32 then err "instruction argument > 256 bits" else
  let size :=
    if setSize && explicit.isNone then
      -- `autoPushSize` (`compiler_eval.go:136-144`)
      if b.isEmpty && !fork.supportsPush0 then 1 else b.length
    else size
  if b.length > size then
    if explicit.isNone then .ok .grow
    else err "instruction argument overflows explicitly given PUSH<n> size"
  else .ok (.ok size b)

/-- Context for evaluating with label positions given by `slots`. -/
def ctxFor (prog : Program) (globals : List (Bytes × LabelDef)) (asm : Bytes → Res Bytes)
    (valid : Bool) (slots : List Slot) : EvalCtx :=
  let marks := (slots.foldl (fun (acc : List ((LabelKey × LabelDef) × Nat) × Nat) s =>
      match s with
      | .label k l => (((k, l), acc.2) :: acc.1, acc.2)
      | s => (acc.1, acc.2 + s.size)) ([], 0)).1.reverse
  { prog, labelsValid := valid, marks, globals, asm }

/-- Pre-evaluation of one item (`preEvaluateArgs`). -/
def preEvalItem (fuel : Nat) (ctx : EvalCtx) : Item → Res Slot
  | .label k l => .ok (.label k l)
  | .op code imm => .ok (.fixed (code :: imm))
  | .pcLabel pc => .ok (.pcLabel pc)
  | .bytes e env =>
    match eval fuel ctx [] (.sec env) e with
    | .ok v => (.fixed ·) <$> v.toBytes
    | .error .unassigned => err "labels can't be used in #bytes"
    | .error (.fail f) => .error f
  | .push explicit e env =>
    let size := explicit.getD 1
    match eval fuel ctx [] (.sec env) e with
    | .error .unassigned => .ok (.pushL explicit size e env)
    | .error (.fail f) => .error f
    | .ok v => do
      match ← assignPushArg ctx.prog.fork explicit size v true with
      | .ok size data => .ok (.push size data)
      | .grow => err "instruction argument overflows push"   -- not reached when sizing

/-- One round of `evaluateArgs` (`compiler_eval.go:79-103`): `.inl slots` if every deferred
push fits (the slots then hold the values), `.inr i` if the variable-size push at index `i` is
the first that must grow. -/
def evalRound (fuel : Nat) (ctx : EvalCtx) : List Slot → Nat → Res (List Slot ⊕ Nat)
  | [], _ => .ok (.inl [])
  | s :: rest, i =>
    match s with
    | .pushL explicit size e env =>
      match eval fuel ctx [] (.sec env) e with
      | .error .unassigned => err "label not instantiated in program"
      | .error (.fail f) => .error f
      | .ok v => do
        match ← assignPushArg ctx.prog.fork explicit size v false with
        | .grow => .ok (.inr i)
        | .ok size data => do
          match ← evalRound fuel ctx rest (i + 1) with
          | .inl rest' => .ok (.inl (.push size data :: rest'))
          | .inr j => .ok (.inr j)
    | s => do
      match ← evalRound fuel ctx rest (i + 1) with
      | .inl rest' => .ok (.inl (s :: rest'))
      | .inr j => .ok (.inr j)

/-- Grow the size of slot `i` by one. -/
def growAt (slots : List Slot) (i : Nat) : List Slot :=
  slots.modify i fun
    | .pushL explicit size e env => .pushL explicit (size + 1) e env
    | s => s

/-- The push-sizing fixpoint iteration (`compiler.go:204-227`). -/
def sizePushes : Nat → Program → List (Bytes × LabelDef) → (Bytes → Res Bytes) → List Slot →
    Res (List Slot)
  | 0, _, _, _, _ => outOfFuel
  | n + 1, prog, globals, asm, slots => do
    let ctx := ctxFor prog globals asm true slots
    match ← evalRound n ctx slots 0 with
    | .inl final => .ok final
    | .inr i => sizePushes n prog globals asm (growAt slots i)

/-- `checkPCLabels` (`compiler_analysis.go:43-49`). -/
def checkPCLabels (slots : List Slot) : Res Unit :=
  go slots 0
where
  go : List Slot → Nat → Res Unit
    | [], _ => .ok ()
    | .pcLabel pc :: rest, pos =>
      if pc == pos then go rest pos else err "PC value mismatch at label"
    | s :: rest, pos => go rest (pos + s.size)

/-- `generateOutput` (`compiler.go:249-317`). -/
def Slot.output : Slot → Bytes
  | .label .. | .pcLabel _ => []
  | .fixed out => out
  | .push size data => (0x5f + size).toUInt8 :: (List.replicate (size - data.length) 0 ++ data)
  | .pushL _ size _ _ => (0x5f + size).toUInt8 :: List.replicate size 0  -- not reached

/-- `Compiler.compile` (`compiler.go:181-246`) given the parsed main document. `asm` performs
`assemble()` of a resolved file name with a given default fork. -/
def compileStmts (fuel : Nat) (fs : Option FileSys) (file : Bytes) (stmts : List Stmt)
    (defaultFork : Fork) (asm : Bytes → Fork → Res Bytes) : Res Bytes := do
  let prog ← loadProgram fuel fs file stmts defaultFork
  let st ← expandProgram fuel prog
  let asm' := fun f => asm f prog.fork
  let ctx0 := ctxFor prog st.globals asm' false []
  let slots ← st.items.mapM (preEvalItem fuel ctx0)
  let slots ← sizePushes fuel prog st.globals asm' slots
  checkPCLabels slots
  .ok (slots.flatMap Slot.output)

/-- A file compilation in progress: the file and its default fork. -/
abbrev Nesting := List (Bytes × Fork)

/-- `Compiler.CompileFile` (`compiler.go:136-145`) with file system `fs` (`none`: no file system,
as in `geas -a -` / `asm.New(nil)`), main file `file`, and default fork; `stack` lists the
compilations in progress (outermost last) that led to this one through `assemble()`.

Errors of nested `assemble()` compilations make the outer compilation fail
(`evaluator_builtins.go:217`). A compilation is a deterministic function of (file, default fork)
(the file system and the include depth limit are fixed), so a nested `assemble()` of a
(file, fork) pair that is already in progress repeats itself forever: Go overflows its goroutine
stack and crashes (exit 2). The spec reports that repeat as an error. -/
def compileFile : Nat → Option FileSys → Nesting → Bytes → Fork → Res Bytes
  | 0, _, _, _, _ => outOfFuel
  | n + 1, fs, stack, file, fork => do
    -- `fs.ReadFile` on a nil file system panics (nil interface); with `fs` it fails on a
    -- missing/invalid path
    let fsys ← Res.ofOption "panic: nil file system" fs
    let src ← Res.ofOption "file not found" (readFile fsys file)
    let stmts ← parseSource n src
    let stack := (file, fork) :: stack
    compileStmts n fs file stmts fork fun f fk =>
      if stack.contains (f, fk) then err "panic: assemble() recursion (goroutine stack overflow)"
      else compileFile n fs stack f fk

/-- `Compiler.CompileString` (`compiler.go:122-131`): the source has file name `""`. -/
def compileString (fuel : Nat) (fs : Option FileSys) (src : Bytes) (fork : Fork) : Res Bytes := do
  let stmts ← parseSource fuel src
  compileStmts fuel fs [] stmts fork (compileFile fuel fs [])

end Geas.Spec
