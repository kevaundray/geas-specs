import GeasSpec.ParserMono
import GeasSpec.Path
import GeasSpec.Fork

/-!
# Loading: documents, includes and definition scopes (`internal/loader/`)

geas identifies documents and definitions by Go pointer. The spec names every *loaded* document
by a `DocPath`: the main file is `[]`, the body of the instruction macro defined by statement
`i` of document `d` is `d ++ [i]`, and the document included by statement `i` of `d` is also
`d ++ [i]` (a statement is either a macro definition or an `#include`, never both). Definitions
are identified by the `StmtId := (document, statement index)` of the statement that creates
them. Each `#include` statement is parsed once (`loader.go:141-151`), so a file included by two
statements yields two documents, and a document included from a macro body is shared by all
expansions of that macro.

Document parents (`ast.Document.Parent`): a macro body's parent is the document containing the
definition (`parse.go:394`); the main document and included documents have no parent
(`loader.go:203-209`).
-/

namespace Geas.Spec

/-- Path of a loaded document. -/
abbrev DocPath := List Nat

/-- A statement of a loaded document (identity of definitions). -/
abbrev StmtId := DocPath × Nat

/-- A loaded document. -/
structure DocInfo where
  path : DocPath
  file : Bytes
  parent : Option DocPath
  stmts : List Stmt
  deriving Inhabited

/-- A label definition (`ast.LabelDef`). Named `#bytes` define a dotted label. -/
structure LabelDef where
  id : StmtId
  name : Bytes
  dotted : Bool
  deriving DecidableEq, Repr, Inhabited

/-- An expression macro definition (`ast.ExpressionMacroDef`); `doc` is `def.Document()`, the
document whose scope the body is evaluated in. Named `#bytes` define an implicit macro without
parameters whose body is the `#bytes` expression (`loader.go:129-139`). -/
structure ExprDef where
  id : StmtId
  doc : DocPath
  params : List Bytes
  body : Expr
  deriving Inhabited

/-- An instruction macro definition (`ast.InstructionMacroDef`); `body` is the path of its body
document. -/
structure InstrDef where
  id : StmtId
  params : List Bytes
  body : DocPath
  deriving Inhabited

/-- The loaded program (`loader.Program`, `program.go:28-37`). Association lists keep the
registration order; lookups return the first binding. -/
structure Program where
  docs : List DocInfo := []
  localLabels : List ((DocPath × Bytes) × LabelDef) := []
  /-- first-registered definition of each global label (`program.go:156-168`) -/
  globalLabels : List (Bytes × LabelDef) := []
  localExpr : List ((DocPath × Bytes) × ExprDef) := []
  globalExpr : List (Bytes × ExprDef) := []
  localInstr : List ((DocPath × Bytes) × InstrDef) := []
  globalInstr : List (Bytes × InstrDef) := []
  fork : Fork
  forkDefined : Bool := false
  deriving Inhabited

namespace Program

/-- The loaded document at `p`. -/
def doc (prog : Program) (p : DocPath) : Option DocInfo := prog.docs.find? (·.path == p)

/-- The document scope chain of a loaded document (`for doc := in; doc != nil; doc = doc.Parent`).
Parents are strict prefixes, so `p.length + 1` steps suffice. -/
def chain (prog : Program) (p : DocPath) : List DocPath :=
  go (p.length + 1) p
where
  go : Nat → DocPath → List DocPath
    | 0, _ => []
    | n + 1, p => p :: match (prog.doc p).bind DocInfo.parent with
      | some q => go n q
      | none => []

/-- `registerLabel` (`program.go:156-176`): global labels are not checked for duplicates here
(the compiler checks duplicate *instantiation*); the first definition is remembered. -/
def registerLabel (prog : Program) (d : DocPath) (l : LabelDef) : Res Program :=
  if isGlobalName l.name then
    if (lookup l.name prog.globalLabels).isSome then .ok prog
    else .ok { prog with globalLabels := prog.globalLabels ++ [(l.name, l)] }
  else if (lookup (d, l.name) prog.localLabels).isSome then err "label already defined"
  else .ok { prog with localLabels := prog.localLabels ++ [((d, l.name), l)] }

/-- `registerExprMacro` (`program.go:94-108`). -/
def registerExpr (prog : Program) (d : DocPath) (name : Bytes) (m : ExprDef) : Res Program :=
  if isGlobalName name then
    if (lookup name prog.globalExpr).isSome then err "macro already defined"
    else .ok { prog with globalExpr := prog.globalExpr ++ [(name, m)] }
  else if (lookup (d, name) prog.localExpr).isSome then err "macro already defined"
  else .ok { prog with localExpr := prog.localExpr ++ [((d, name), m)] }

/-- `registerInstrMacro` (`program.go:126-140`). -/
def registerInstr (prog : Program) (d : DocPath) (name : Bytes) (m : InstrDef) : Res Program :=
  if isGlobalName name then
    if (lookup name prog.globalInstr).isSome then err "macro already defined"
    else .ok { prog with globalInstr := prog.globalInstr ++ [(name, m)] }
  else if (lookup (d, name) prog.localInstr).isSome then err "macro already defined"
  else .ok { prog with localInstr := prog.localInstr ++ [((d, name), m)] }

/-- `LookupExprMacro` (`program.go:81-92`): global names only in the global scope, local
names along the scope chain. -/
def lookupExpr (prog : Program) (name : Bytes) (inDoc : DocPath) : Option ExprDef :=
  if isGlobalName name then lookup name prog.globalExpr
  else (prog.chain inDoc).findSome? fun d => lookup (d, name) prog.localExpr

/-- `LookupInstrMacro` (`program.go:110-124`): global scope first (for global names), then the
scope chain. -/
def lookupInstr (prog : Program) (name : Bytes) (inDoc : DocPath) : Option InstrDef :=
  let g := if isGlobalName name then lookup name prog.globalInstr else none
  match g with
  | some m => some m
  | none => (prog.chain inDoc).findSome? fun d => lookup (d, name) prog.localInstr

/-- `Program.LookupLabel` (`program.go:144-154`), ignoring the `inMacro` flag (unused by the
compiler, `compiler_prog.go:101`). -/
def lookupLabel (prog : Program) (name : Bytes) (inDoc : DocPath) : Option LabelDef :=
  if isGlobalName name then lookup name prog.globalLabels
  else (prog.chain inDoc).findSome? fun d => lookup (d, name) prog.localLabels

end Program

/-- `#include` depth limit (`loader.go:41`, `maxIncDepth: 128`). -/
def maxIncludeDepth : Nat := 128

/-- `processPragma` (`loader.go:164-181`). `depth` is the length of the include/macro stack. -/
def processPragma (prog : Program) (opt val : Bytes) (depth : Nat) : Res Program :=
  if opt == bs "target" then do
    require (depth == 0) "#pragma target cannot be used in #include'd files"
    require (!prog.forkDefined) "duplicate '#pragma target ...' directive"
    let f ← Res.ofOption "unknown #pragma target" (Fork.find? val)
    .ok { prog with fork := f, forkDefined := true }
  else err "unknown #pragma"

/-- Parse an included file (`parseIncludeFile`, `loader.go:183-211`). -/
def parseIncludeFile (fuel : Nat) (fs : Option FileSys) (file : Bytes) (depth : Nat) :
    Res (List Stmt) := do
  let fs ← Res.ofOption "#include not allowed" fs
  require (depth ≤ maxIncludeDepth) "#include depth limit reached"
  let src ← Res.ofOption "file not found" (readFile fs file)
  parseSource fuel src

/-- First pass of `loadDocument` over the statements of `d` (`loader.go:108-153`): register
definitions, process pragmas, parse includes. Returns the program and the sub-documents to load
next: macro bodies (in order) then included documents (in order). One step per statement;
`rec` continues with the remaining statements and `n` is the fuel for parsing includes. -/
def loadStmtsStep (n : Nat) (fs : Option FileSys) (d : DocInfo) (depth : Nat)
    (rec : Program → List (Stmt × Nat) → List DocInfo → List DocInfo →
      Res (Program × List DocInfo)) :
    Program → List (Stmt × Nat) → List DocInfo → List DocInfo → Res (Program × List DocInfo)
  | prog, [], macros, incs => .ok (prog, macros.reverse ++ incs.reverse)
  | prog, (st, i) :: rest, macros, incs =>
    let sid : StmtId := (d.path, i)
    match st with
    | .pragma opt val => do
      let prog ← processPragma prog opt val depth
      rec prog rest macros incs
    | .labelDef name dotted => do
      let prog ← prog.registerLabel d.path ⟨sid, name, dotted⟩
      rec prog rest macros incs
    | .exprMacroDef name params body => do
      let prog ← prog.registerExpr d.path name ⟨sid, d.path, params, body⟩
      rec prog rest macros incs
    | .instrMacroDef name params body => do
      let bodyPath := d.path ++ [i]
      let prog ← prog.registerInstr d.path name ⟨sid, params, bodyPath⟩
      rec prog rest (⟨bodyPath, d.file, some d.path, body⟩ :: macros) incs
    | .bytes (some name) value => do
      let prog ← prog.registerLabel d.path ⟨sid, name, true⟩
      let prog ← prog.registerExpr d.path name ⟨sid, d.path, [], value⟩
      rec prog rest macros incs
    | .include fname => do
      let file ← resolveRelative d.file fname
      let stmts ← parseIncludeFile n fs file (depth + 1)
      rec prog rest macros (⟨d.path ++ [i], file, none, stmts⟩ :: incs)
    | _ => rec prog rest macros incs

/-- `loadStmtsStep` iterated, fuel-bounded. -/
def loadStmts : Nat → Option FileSys → DocInfo → Nat →
    Program → List (Stmt × Nat) → List DocInfo → List DocInfo → Res (Program × List DocInfo)
  | 0 => fun _ _ _ _ _ _ _ => outOfFuel
  | n + 1 => fun fs d depth => loadStmtsStep n fs d depth (loadStmts n fs d depth)

/-- Loader recursion queries: load a document, or load a list of sub-documents in order. -/
inductive LoadQ where
  | doc (prog : Program) (d : DocInfo) (depth : Nat)
  | subs (prog : Program) (ds : List DocInfo) (depth : Nat)

/-- One step of `loadDocument` (`loader.go:104-162`): register `d`, then recurse into macro
bodies and included documents (depth-first, in that order). -/
def loadStep (n : Nat) (fs : Option FileSys) (rec : LoadQ → Res Program) : LoadQ → Res Program
  | .doc prog d depth => do
    let prog := { prog with docs := prog.docs ++ [d] }
    let (prog, subs) ← loadStmts n fs d depth prog (d.stmts.zipIdx) [] []
    rec (.subs prog subs (depth + 1))
  | .subs prog [] _ => .ok prog
  | .subs prog (d :: ds) depth => do
    let prog ← rec (.doc prog d depth)
    rec (.subs prog ds depth)

/-- The loader recursion, fuel-bounded. -/
def loadRun : Nat → Option FileSys → LoadQ → Res Program
  | 0 => fun _ _ => outOfFuel
  | n + 1 => fun fs => loadStep n fs (loadRun n fs)

/-- `Loader.LoadSource` minus parsing (`loader.go:83-98`): load the main document of `file`. -/
def loadProgram (fuel : Nat) (fs : Option FileSys) (file : Bytes) (stmts : List Stmt)
    (defaultFork : Fork) : Res Program :=
  loadRun fuel fs (.doc { fork := defaultFork } ⟨[], file, none, stmts⟩ 0)

/-! ### Fuel monotonicity -/

-- the pointwise order on 8-argument functions needs a larger instance search
set_option synthInstance.maxSize 1024

open Lean.Order

theorem parseIncludeFile_mono (fs : Option FileSys) (file : Bytes) (depth : Nat) :
    monotone (fun n => parseIncludeFile n fs file depth) := by
  unfold parseIncludeFile; mono

@[partial_fixpoint_monotone]
theorem parseIncludeFile_mono' {γ : Type} [PartialOrder γ] {N : γ → Nat} (hN : monotone N)
    (fs : Option FileSys) (file : Bytes) (depth : Nat) :
    monotone (fun x => parseIncludeFile (N x) fs file depth) :=
  monotone_compose (f := N) (g := fun n => parseIncludeFile n fs file depth) hN
    (parseIncludeFile_mono fs file depth)

theorem loadStmts_mono : monotone loadStmts :=
  fuel_mono (S := fun n g fs d depth => loadStmtsStep n fs d depth (g fs d depth))
    (fun _ _ _ _ _ _ _ _ => except_bot_le _) (fun _ => rfl)
    (fun _ => by unfold loadStmtsStep; mono) (fun _ => by unfold loadStmtsStep; mono)

@[partial_fixpoint_monotone]
theorem loadStmts_mono' {γ : Type} [PartialOrder γ] {N : γ → Nat} (hN : monotone N)
    (fs : Option FileSys) (d : DocInfo) (depth : Nat) (prog : Program) (stmts : List (Stmt × Nat))
    (macros incs : List DocInfo) :
    monotone (fun x => loadStmts (N x) fs d depth prog stmts macros incs) :=
  fun x y h => monotone_compose hN loadStmts_mono x y h fs d depth prog stmts macros incs

theorem loadRun_mono : monotone loadRun :=
  fuel_mono (S := fun n g fs => loadStep n fs (g fs)) (fun _ _ _ => except_bot_le _)
    (fun _ => rfl) (fun _ => by unfold loadStep; mono) (fun _ => by unfold loadStep; mono)

theorem loadProgram_mono (fs : Option FileSys) (file : Bytes) (stmts : List Stmt) (fork : Fork) :
    monotone (fun n => loadProgram n fs file stmts fork) :=
  fun n m h => loadRun_mono n m h fs _

end Geas.Spec
