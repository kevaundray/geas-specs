import GeasSpec.Value

/-!
# Abstract syntax (`internal/ast/ast.go`, `internal/ast/expr.go`, `internal/ast/arith.go`)

Source positions, comments and formatting information (`startsBlock`, attached comments,
`StartComment`) are dropped: they only influence diagnostics, the formatter and the stack
checker, none of which affect the assembler's output or exit status.
-/

namespace Geas.Spec

/-- Binary/unary arithmetic operators (`arith.go:24-37`). -/
inductive ArithOp where
  | plus | minus | mul | div | mod | lshift | rshift | and | or | xor
  deriving DecidableEq, Repr, Inhabited

/-- Precedence (`arith.go:80-96`): `* / % << >> &` bind tighter (2) than `+ - | ^` (1). -/
def ArithOp.prec : ArithOp → Nat
  | .mul | .div | .mod | .lshift | .rshift | .and => 2
  | .plus | .minus | .or | .xor => 1

/-- Expressions (`expr.go:21-69`). -/
inductive Expr where
  /-- `LiteralExpr`: raw `text` as written (for strings: between the quotes, escapes not
  processed), whether it is a string literal, and its value. -/
  | lit (text : Bytes) (isString : Bool) (v : Value)
  /-- `LabelRefExpr`: `@name` or `@.name`. -/
  | labelRef (name : Bytes) (dotted : Bool)
  /-- `VariableExpr`: `$name`. -/
  | var (name : Bytes)
  /-- `MacroCallExpr`: `name`, `name(args)`, or builtin `.name(args)`. -/
  | call (name : Bytes) (builtin : Bool) (args : List Expr)
  /-- `BinaryExpr`. -/
  | binary (op : ArithOp) (l r : Expr)
  /-- `UnaryExpr` (only `-` is produced by the parser). -/
  | unary (op : ArithOp) (arg : Expr)
  /-- `GroupExpr`: explicit parentheses. -/
  | group (inner : Expr)
  deriving Repr, Inhabited

/-- `ast.MakeString` (`expr.go:92-98`), used by `#assemble`. -/
def Expr.mkString (s : Bytes) : Expr := .lit s true (Value.ofBytes s)

/-- Statements (`ast.go:103-181`). `Comment` statements are not represented (they are ignored
by everything but the formatter and stack checker). -/
inductive Stmt where
  /-- `Opcode`: name as written, optional argument, bracketed immediates, and
  `pushSize` = n+1 for a name matching `(?i)^PUSH([0-9]*)$` with 0 ≤ n ≤ 32, else 0. -/
  | opcode (op : Bytes) (arg : Option Expr) (imms : List Nat) (pushSize : Nat)
  /-- `LabelDef`: `name:` or `.name:`. -/
  | labelDef (name : Bytes) (dotted : Bool)
  /-- `PCLabel`: `0x..:`. -/
  | pcLabel (pc : Nat)
  /-- `InstructionMacroCall`: `%name` or `%name(args)`. -/
  | macroCall (name : Bytes) (args : List Expr)
  /-- `#include "file"` (raw literal text, escapes not processed). -/
  | include (file : Bytes)
  /-- `#assemble "file"` (raw literal text). -/
  | assemble (file : Bytes)
  /-- `#pragma option value` (value: raw string-literal or number text). -/
  | pragma (option value : Bytes)
  /-- `#bytes [name:] expr`. -/
  | bytes (label : Option Bytes) (value : Expr)
  /-- `#define name(params) = expr`. -/
  | exprMacroDef (name : Bytes) (params : List Bytes) (body : Expr)
  /-- `#define %name(params) { body }`. -/
  | instrMacroDef (name : Bytes) (params : List Bytes) (body : List Stmt)
  deriving Repr, Inhabited

end Geas.Spec
