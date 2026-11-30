import GeasSpec.Unicode

/-!
# Lexer (`internal/ast/lexer.go`)

A transcription of geas' state-machine lexer. The input is the file content decoded into Go
runes (`decodeChars`); every token carries the raw bytes it spans (Go: `input[start:pos]`).
Token positions (line/column) only appear in diagnostics and are not modelled.

Go's `next()` returns rune `0` both at end of input (width 0) and for a NUL character
(width 1); the spec distinguishes `none` (EOF) from a `GChar` with rune 0 and reproduces each
place where Go conflates them (`lexer.go:281-287`, `lexer.go:340-356`).
-/

namespace Geas.Spec

/-- Token types (`lexer.go:53-80`). -/
inductive TokTy where
  | eof | lineStart | lineEnd | invalid
  | ident | dottedIdent | varIdent | labelRef | dottedLabelRef
  | label | dottedLabel | pcLabel | number | string
  | openParen | closeParen | comma | directive | instMacroIdent
  | openBrace | closeBrace | openBracket | closeBracket | equals | arith | comment
  deriving DecidableEq, Repr, Inhabited

/-- A token: type and raw text (`lexer.go:34-39`). -/
structure Token where
  ty : TokTy
  text : Bytes
  deriving DecidableEq, Repr, Inhabited

namespace Lex

/-- Concatenated raw bytes of a run of characters. -/
def rawOf (cs : List GChar) : Bytes := (cs.map GChar.raw).flatten

/-- `isHex` (`lexer.go:444-446`): note it accepts every Unicode decimal digit. -/
def isHex (r : Nat) : Bool :=
  Unicode.isDigit r || (0x61 ≤ r && r ≤ 0x66) || (0x41 ≤ r && r ≤ 0x46)

/-- `isIdentBegin` (`lexer.go:448-450`). -/
def isIdentBegin (r : Nat) : Bool := r == 0x5F || Unicode.isLetter r

/-- `isIdent` (`lexer.go:452-454`). -/
def isIdent (r : Nat) : Bool := r == 0x5F || Unicode.isLetter r || Unicode.isNumber r

/-- `acceptRun(fn)`: the longest prefix of characters satisfying `p`, and the rest. -/
def span (p : Nat → Bool) : List GChar → List GChar × List GChar
  | [] => ([], [])
  | c :: cs => if p c.rune then let (a, b) := span p cs; (c :: a, b) else ([], c :: cs)

/-- Rune of the next character, `none` at end of input (`peek`). -/
def peek : List GChar → Option Nat
  | [] => none
  | c :: _ => some c.rune

/-- Single-character arithmetic operators (`arith.go:42-50`; `%` is handled separately). -/
def isArithChar (r : Nat) : Bool :=
  r == 0x2B || r == 0x2D || r == 0x2A || r == 0x2F || r == 0x26 || r == 0x7C || r == 0x5E

/-- `lexInsideString` (`lexer.go:331-359`), entered after the opening quote. Returns the token
(string literal with the text between the quotes, or `invalid` when unterminated) and the
remaining input. Scanning: a backslash consumes the following character unless that is rune 0
or EOF; an unescaped `"` ends the literal; rune 0 (NUL) or EOF makes it unterminated. -/
def lexString (fuel : Nat) (cs : List GChar) : Res (Token × List GChar) :=
  go fuel cs []
where
  unterminated (acc : List GChar) : Token := ⟨.invalid, bs "\"" ++ rawOf acc.reverse⟩
  go : Nat → List GChar → List GChar → Res (Token × List GChar)
    | 0, _, _ => outOfFuel
    | _ + 1, [], acc => .ok (unterminated acc, [])
    | _ + 1, [c], acc =>
      if c.rune == 0x22 then .ok (⟨.string, rawOf acc.reverse⟩, [])    -- '"'
      else if c.rune == 0 then .ok (unterminated acc, [c])             -- NUL
      else .ok (unterminated (c :: acc), [])                           -- EOF follows
    | n + 1, c :: d :: rest', acc =>
      if c.rune == 0x5C then                                           -- '\\'
        if d.rune == 0 then go n (d :: rest') (c :: acc) else go n rest' (d :: c :: acc)
      else if c.rune == 0x22 then .ok (⟨.string, rawOf acc.reverse⟩, d :: rest')
      else if c.rune == 0 then .ok (unterminated acc, c :: d :: rest')
      else go n (d :: rest') (c :: acc)

end Lex

open Lex in
/-- The lexer main loop `lexNext` (`lexer.go:192-292`) together with the per-token states.
`acc` accumulates tokens in reverse. -/
def lexLoop : Nat → List GChar → List Token → Res (List Token)
  | 0, _, _ => outOfFuel
  | _ + 1, [], acc => .ok (⟨.eof, []⟩ :: acc).reverse                -- `lexer.go:111`
  | fuel + 1, c :: cs, acc =>
    let r := c.rune
    let emit (t : Token) (rest : List GChar) := lexLoop fuel rest (t :: acc)
    if r == 0x3B then                                                  -- ';' lexComment
      let (body, rest) := span (· != 0x0A) cs
      emit ⟨.comment, c.raw ++ rawOf body⟩ rest
    else if r == 0x40 then                                             -- '@' lexLabel
      match cs with
      | d :: cs' =>
        if d.rune == 0x2E then
          let (name, rest) := span isIdent cs'
          emit ⟨.dottedLabelRef, rawOf name⟩ rest
        else
          let (name, rest) := span isIdent cs
          emit ⟨.labelRef, rawOf name⟩ rest
      | [] => emit ⟨.labelRef, []⟩ []
    else if r == 0x24 then                                             -- '$' lexVariable
      let (name, rest) := span isIdent cs
      emit ⟨.varIdent, rawOf name⟩ rest
    else if r == 0x22 then                                             -- '"' lexInsideString
      match lexString fuel cs with
      | .ok (t, rest) => emit t rest
      | .error e => .error e
    else if r == 0x28 then emit ⟨.openParen, c.raw⟩ cs
    else if r == 0x29 then emit ⟨.closeParen, c.raw⟩ cs
    else if r == 0x7B then emit ⟨.openBrace, c.raw⟩ cs
    else if r == 0x7D then emit ⟨.closeBrace, c.raw⟩ cs
    else if r == 0x5B then emit ⟨.openBracket, c.raw⟩ cs
    else if r == 0x5D then emit ⟨.closeBracket, c.raw⟩ cs
    else if r == 0x2C then emit ⟨.comma, c.raw⟩ cs
    else if r == 0x23 then                                             -- '#' lexPreprocessor
      let (name, rest) := span isIdent cs
      emit ⟨.directive, c.raw ++ rawOf name⟩ rest
    else if r == 0x3D then emit ⟨.equals, c.raw⟩ cs
    else if Unicode.isDigit r then                                     -- lexNumber
      -- optional x/X, then a run of digits (decimal mode) or hex chars (hex mode)
      let (pre, cs1, hexMode) :=
        match cs with
        | d :: cs' => if d.rune == 0x78 || d.rune == 0x58 then ([c, d], cs', true) else ([c], cs, false)
        | [] => ([c], cs, false)
      let (run, cs2) := span (if hexMode then isHex else Unicode.isDigit) cs1
      -- a number followed by more hex chars and ':' is a pc label
      let (more, cs3) := span isHex cs2
      match cs3 with
      | e :: cs4 =>
        if e.rune == 0x3A then emit ⟨.pcLabel, rawOf (pre ++ run ++ more)⟩ cs4
        else emit ⟨.number, rawOf (pre ++ run)⟩ cs2
      | [] => emit ⟨.number, rawOf (pre ++ run)⟩ cs2
    else if r == 0x2E || isIdentBegin r then                           -- lexIdentifier
      let dotted := r == 0x2E
      let (name, rest) := span isIdent cs
      let text := if dotted then rawOf name else c.raw ++ rawOf name
      match rest with
      | e :: rest' =>
        if e.rune == 0x3A then emit ⟨if dotted then .dottedLabel else .label, text⟩ rest'
        else emit ⟨if dotted then .dottedIdent else .ident, text⟩ rest
      | [] => emit ⟨if dotted then .dottedIdent else .ident, text⟩ []
    else if r == 0x3C || r == 0x3E then                                -- lexLshift / lexRshift
      match cs with
      | d :: cs' =>
        if d.rune == r then emit ⟨.arith, c.raw ++ d.raw⟩ cs' else emit ⟨.invalid, c.raw⟩ cs
      | [] => emit ⟨.invalid, c.raw⟩ []
    else if r == 0x25 then                                             -- '%' lexPercent
      match peek cs with
      | some d =>
        if isIdentBegin d then
          let (name, rest) := span isIdent cs
          emit ⟨.instMacroIdent, rawOf name⟩ rest
        else emit ⟨.arith, c.raw⟩ cs
      | none => emit ⟨.arith, c.raw⟩ cs
    else if isArithChar r then emit ⟨.arith, c.raw⟩ cs
    else if r == 0x0A then                                             -- '\n'
      lexLoop fuel cs (⟨.lineStart, []⟩ :: ⟨.lineEnd, c.raw⟩ :: acc)
    else if Unicode.isSpace r then lexLoop fuel cs acc
    else emit ⟨.invalid, c.raw⟩ cs                                     -- NUL and everything else

/-- Lex a source file: `lineStart`, the tokens, `eof` (`lexer.go:98-116`). -/
def lex (fuel : Nat) (src : Bytes) : Res (List Token) :=
  lexLoop fuel (decodeChars src) [⟨.lineStart, []⟩]

end Geas.Spec
