import GeasSpec.Lexer
import GeasSpec.Ast

/-!
# Parser (`internal/ast/parse.go`)

A transcription of geas' recursive-descent parser over the token list produced by `lex`.
Go's parser recovers from errors to report several of them; since *any* parse error makes geas
fail (`internal/loader/loader.go:86,201`, `errorlist.go:67-84`), the spec stops at the first one.
The only non-fatal diagnostic, the "legacy definition syntax" warning (`parse.go:343-350`), is
ignored.

The token stream is a `List Token`; Go's `unread` pushes back onto a LIFO buffer
(`parse.go:64-66`), which is `List.cons`. Reading past the end yields `eof` tokens forever (Go
receives the zero `token` from the closed channel, whose type is `eof`).

All functions take `fuel`; running out yields `Fail.fuel` (see `Basic.lean`).
-/

namespace Geas.Spec

namespace Parse

abbrev Toks := List Token

/-- `Parser.next` (`parse.go:53-61`). -/
def next : Toks → Token × Toks
  | [] => (⟨.eof, []⟩, [])
  | t :: ts => (t, ts)

/-- `tokenArithOp` (`arith.go:99-117`) for an `arith` token. -/
def arithOpOf (t : Token) : Option ArithOp :=
  let s := t.text
  if s == bs "<<" then some .lshift
  else if s == bs ">>" then some .rshift
  else if s == bs "%" then some .mod
  else if s == bs "+" then some .plus
  else if s == bs "-" then some .minus
  else if s == bs "*" then some .mul
  else if s == bs "/" then some .div
  else if s == bs "&" then some .and
  else if s == bs "|" then some .or
  else if s == bs "^" then some .xor
  else none

/-- `parseStringText` (`parse.go:812-860`): process escape sequences of a string literal.
The text is first converted to runes (`[]rune(s)`, invalid bytes become U+FFFD), ordinary
runes are re-encoded as UTF-8 (`WriteRune`). `\xHH` needs two runes satisfying `isHex`
(which accepts all Unicode digits); a non-ASCII digit there makes `hexToByte` panic
(`parse.go:872`), which the spec treats as failure. -/
def stringText (s : Bytes) : Res Bytes :=
  go ((decodeChars s).map GChar.rune)
where
  go : List Nat → Res Bytes
    | [] => .ok []
    | r :: rest =>
      if r != 0x5C then (encodeRune r ++ ·) <$> go rest
      else match rest with
        | [] => err "incomplete escape sequence at end of string"
        | e :: rest2 =>
          if e == 0x78 then         -- 'x'
            match rest2 with
            | h1 :: h2 :: rest3 =>
              if !(Lex.isHex h1 && Lex.isHex h2) then err "invalid hex escape sequence in string"
              else match hexDigitVal h1.toUInt8, hexDigitVal h2.toUInt8 with
                | some a, some b =>
                  if h1 < 0x80 && h2 < 0x80 then ((a * 16 + b).toUInt8 :: ·) <$> go rest3
                  else err "panic: BUG: invalid hex in hexToByte"
                | _, _ => err "panic: BUG: invalid hex in hexToByte"
            | _ => err "incomplete hex escape sequence in string"
          else
            let v : Option UInt8 :=
              if e == 0x5C || e == 0x22 then some e.toUInt8
              else if e == 0x6E then some 0x0A
              else if e == 0x72 then some 0x0D
              else if e == 0x74 then some 0x09
              else none
            match v with
            | some b => (b :: ·) <$> go rest2
            | none => err "invalid escape sequence in string"

/-- Simple case folding used by the `(?i)` regexp for the letters of `PUSH` (Go `regexp/syntax`
folds via `unicode.SimpleFold`; the orbits are {P,p}, {U,u}, {S,s,ſ (U+017F)}, {H,h}). -/
def foldMatches (r : Nat) (upper : Nat) : Bool :=
  r == upper || r == upper + 32 || (upper == 0x53 && r == 0x17F)

/-- `parsePushSize` (`parse.go:540-555`) combined with `parseOpcode`'s range check
(`parse.go:484-487`): `n + 1` if `name` matches `(?i)^PUSH([0-9]*)$` with a non-empty digit
string whose value `n` is at most 32, else `0`. (For digit strings too large for `Atoi` the Go
code returns "not a push"; their value exceeds 32 either way.) -/
def pushSize (name : Bytes) : Nat :=
  match (decodeChars name).map GChar.rune with
  | p :: u :: s :: h :: digits =>
    if foldMatches p 0x50 && foldMatches u 0x55 && foldMatches s 0x53 && foldMatches h 0x48 &&
        !digits.isEmpty && digits.all (fun d => 0x30 ≤ d && d ≤ 0x39) then
      let n := digits.foldl (fun acc d => acc * 10 + (d - 0x30)) 0
      if n ≤ 32 then n + 1 else 0
    else 0
  | _ => 0

/-- `parsePCLabel` (`parse.go:255-272`): `0x`/`0X` prefix required, then
`strconv.ParseUint(text, 16, 32)`. -/
def pcLabel (text : Bytes) : Res Nat :=
  match text with
  | b0 :: b1 :: hex =>
    if b0 == ch '0' && (b1 == ch 'x' || b1 == ch 'X') then
      match parseHexDigits hex with
      | some n => if n < 2 ^ 32 then .ok n else err "invalid pc label"
      | none => err "invalid pc label"
    else err "missing 0x prefix in pc label"
  | _ => err "missing 0x prefix in pc label"

/-- Is the token one of the given types? -/
@[inline] def _root_.Geas.Spec.Token.isOneOf (t : Token) (tys : List TokTy) : Bool :=
  tys.contains t.ty

/-- Result of `parseStatement`: `done` when the document (or macro body) ended. -/
inductive StmtRes where
  | done
  | stmt (s : Option Stmt)   -- `none`: a comment-only line (dropped)

mutual

/-- `parseExpr` (`parse.go:574-577`). -/
def expr : Nat → Token → Toks → Res (Expr × Toks)
  | 0, _, _ => outOfFuel
  | n + 1, tok, ts => do
    let (left, ts) ← primary n tok ts
    let (t, ts) := next ts
    arith n left t 0 ts

/-- `parseArith` (`parse.go:580-626`). -/
def arith : Nat → Expr → Token → Nat → Toks → Res (Expr × Toks)
  | 0, _, _, _, _ => outOfFuel
  | n + 1, left, tok, minPrec, ts =>
    let opAndToks : Option (ArithOp × Toks) :=
      match tok.ty with
      | .arith =>
        match arithOpOf tok with
        | some op => if op.prec < minPrec then none else some (op, ts)
        | none => none   -- unreachable: the lexer only emits valid operators
      | .instMacroIdent =>
        -- `%name` inside an expression is `%` followed by the identifier `name`
        if ArithOp.mod.prec < minPrec then none
        else some (.mod, ⟨.ident, tok.text⟩ :: ts)
      | _ => none
    match opAndToks with
    | none => .ok (left, tok :: ts)
    | some (op, ts) =>
      let (rt, ts) := next ts
      if rt.isOneOf [.comma, .closeParen, .closeBrace, .lineEnd, .eof] then
        err "expected right operand in arithmetic expression"
      else do
        let (right, ts) ← primary n rt ts
        let (right, ts) ← arithInner n right op.prec ts
        let (t, ts) := next ts
        arith n (.binary op left right) t minPrec ts

/-- `parseArithInner` (`parse.go:628-651`). -/
def arithInner : Nat → Expr → Nat → Toks → Res (Expr × Toks)
  | 0, _, _, _ => outOfFuel
  | n + 1, right, curPrec, ts =>
    let (tok, ts') := next ts
    match tok.ty with
    | .arith =>
      match arithOpOf tok with
      | some op =>
        if op.prec ≤ curPrec then .ok (right, ts)
        else do
          let (right, ts) ← arith n right tok (curPrec + 1) ts'
          arithInner n right curPrec ts
      | none => .ok (right, ts)
    | .instMacroIdent =>
      if ArithOp.mod.prec ≤ curPrec then .ok (right, ts)
      else do
        let (right, ts) ← arith n right tok (curPrec + 1) ts'
        arithInner n right curPrec ts
    | _ => .ok (right, ts)

/-- `parsePrimaryExpr` (`parse.go:653-717`). -/
def primary : Nat → Token → Toks → Res (Expr × Toks)
  | 0, _, _ => outOfFuel
  | n + 1, tok, ts =>
    match tok.ty with
    | .ident | .dottedIdent =>
      let builtin := tok.ty == .dottedIdent
      let (t, ts') := next ts
      if t.ty == .openParen then do
        let (args, ts) ← callArgs n [] ts'
        .ok (.call tok.text builtin args, ts)
      else .ok (.call tok.text builtin [], ts)
    | .varIdent => .ok (.var tok.text, ts)
    | .labelRef => .ok (.labelRef tok.text false, ts)
    | .dottedLabelRef => .ok (.labelRef tok.text true, ts)
    | .number => do
      let v ← parseNumberLiteral tok.text
      .ok (.lit tok.text false v, ts)
    | .string => do
      let b ← stringText tok.text
      .ok (.lit tok.text true (Value.ofBytes b), ts)
    | .arith =>
      -- `parseUnaryExpr` (`parse.go:719-732`): only `-` is a unary operator
      if arithOpOf tok == some .minus then do
        let (t, ts) := next ts
        let (arg, ts) ← primary n t ts
        .ok (.unary .minus arg, ts)
      else err "unexpected arithmetic op"
    | .openParen =>
      -- `parseParenExpr` (`parse.go:734-757`)
      let (t, ts) := next ts
      if t.ty == .closeParen then err "empty parenthesized expression"
      else do
        let (inner, ts) ← expr n t ts
        let ts ← closeParen n ts
        .ok (.group inner, ts)
    | _ => err "unexpected token"

/-- The closing-paren loop of `parseParenExpr` (`parse.go:747-756`). -/
def closeParen : Nat → Toks → Res Toks
  | 0, _ => outOfFuel
  | n + 1, ts =>
    let (t, ts) := next ts
    match t.ty with
    | .closeParen => .ok ts
    | .lineStart | .lineEnd => closeParen n ts
    | _ => err "unexpected token"

/-- `parseCallArguments` (`parse.go:778-793`); `acc` in reverse. -/
def callArgs : Nat → List Expr → Toks → Res (List Expr × Toks)
  | 0, _, _ => outOfFuel
  | n + 1, acc, ts =>
    let (t, ts) := next ts
    if t.ty == .closeParen then .ok (acc.reverse, ts)
    else do
      let (a, ts) ← expr n t ts
      let (stop, ts) ← listEnd n ts
      if stop then .ok ((a :: acc).reverse, ts) else callArgs n (a :: acc) ts

/-- `parseListEnd` (`parse.go:795-809`): `true` at `)`, `false` after `,`. -/
def listEnd : Nat → Toks → Res (Bool × Toks)
  | 0, _ => outOfFuel
  | n + 1, ts =>
    let (t, ts) := next ts
    match t.ty with
    | .comma => .ok (false, ts)
    | .lineStart | .lineEnd => listEnd n ts
    | .closeParen => .ok (true, ts)
    | _ => err "unexpected token"

/-- `parseParameterList` (`parse.go:760-775`); `acc` in reverse. -/
def paramList : Nat → List Bytes → Toks → Res (List Bytes × Toks)
  | 0, _, _ => outOfFuel
  | n + 1, acc, ts =>
    let (t, ts) := next ts
    match t.ty with
    | .closeParen => .ok (acc.reverse, ts)
    | .ident => do
      let (stop, ts) ← listEnd n ts
      if stop then .ok ((t.text :: acc).reverse, ts) else paramList n (t.text :: acc) ts
    | _ => err "unexpected token"

/-- `parseStatement` (`parse.go:187-245`). `top` is `atDocumentTop()` (false inside an
instruction macro body). -/
def statement : Nat → Bool → Toks → Res (StmtRes × Toks)
  | 0, _, _ => outOfFuel
  | n + 1, top, ts =>
    let (tok, ts) := next ts
    match tok.ty with
    | .eof | .closeBrace =>
      if top != (tok.ty == .eof) then err "unexpected token" else .ok (.done, ts)
    | .lineStart | .lineEnd => statement n top ts
    | .comment => endOfLine (none) ts      -- comment-only line
    | .label => endOfLine (some (.labelDef tok.text false)) ts
    | .dottedLabel => endOfLine (some (.labelDef tok.text true)) ts
    | .pcLabel => do
      let pc ← pcLabel tok.text
      endOfLine (some (.pcLabel pc)) ts
    | .directive => do
      let (st, ts) ← directive n top tok ts
      match st with
      | .instrMacroDef .. => .ok (.stmt (some st), ts)   -- no end-of-line check (`parse.go:229`)
      | _ => endOfLine (some st) ts
    | .ident => do
      let (st, ts) ← opcode n tok ts
      endOfLine (some st) ts
    | .instMacroIdent => do
      let (st, ts) ← macroCall n tok ts
      endOfLine (some st) ts
    | _ => err "unexpected token"
where
  /-- After a statement: consume a line end or trailing comment; anything else starts the next
  statement on the same line (`parse.go:229-240`). -/
  endOfLine (st : Option Stmt) (ts : Toks) : Res (StmtRes × Toks) :=
    let (t, ts') := next ts
    match t.ty with
    | .lineEnd | .comment => .ok (.stmt st, ts')
    | _ => .ok (.stmt st, ts)

/-- Parse statements until `parseStatement` reports the end (`parse.go:99-106`, `399-400`);
`acc` in reverse. -/
def statements : Nat → Bool → List Stmt → Toks → Res (List Stmt × Toks)
  | 0, _, _, _ => outOfFuel
  | n + 1, top, acc, ts => do
    let (r, ts) ← statement n top ts
    match r with
    | .done => .ok (acc.reverse, ts)
    | .stmt none => statements n top acc ts
    | .stmt (some s) => statements n top (s :: acc) ts

/-- `parseDirective` (`parse.go:274-293`). -/
def directive : Nat → Bool → Token → Toks → Res (Stmt × Toks)
  | 0, _, _, _ => outOfFuel
  | n + 1, top, tok, ts =>
    let d := tok.text
    if d == bs "#define" then
      if !top then err "nested macro definitions are not allowed" else macroDef n ts
    else if d == bs "#include" then
      let (t, ts) := next ts
      if t.ty == .string then .ok (.include t.text, ts) else err "expected filename following #include"
    else if d == bs "#assemble" then
      let (t, ts) := next ts
      if t.ty == .string then .ok (.assemble t.text, ts) else err "expected filename following #assemble"
    else if d == bs "#pragma" then
      -- `parsePragma` (`parse.go:435-452`)
      let (t, ts) := next ts
      if t.ty == .ident then
        let (v, ts) := next ts
        if v.ty == .string || v.ty == .number then .ok (.pragma t.text v.text, ts)
        else if v.ty == .equals then err "unexpected = after #pragma"
        else err "#pragma option value must be string or number literal"
      else err "expected option name following #pragma"
    else if d == bs "#bytes" then bytesDir n none ts
    else err "unknown compiler directive"

/-- `parseBytes` (`parse.go:454-477`). -/
def bytesDir : Nat → Option Bytes → Toks → Res (Stmt × Toks)
  | 0, _, _ => outOfFuel
  | n + 1, label, ts =>
    let (t, ts) := next ts
    match t.ty with
    | .lineEnd | .eof => err "expected expression following #bytes"
    | .label => if label.isSome then err "extra label on #bytes" else bytesDir n (some t.text) ts
    | _ => do
      let (e, ts) ← expr n t ts
      .ok (.bytes label e, ts)

/-- `parseMacroDef` (`parse.go:295-353`). -/
def macroDef : Nat → Toks → Res (Stmt × Toks)
  | 0, _ => outOfFuel
  | n + 1, ts =>
    let (name, ts) := next ts
    match name.ty with
    | .dottedIdent => err "attempt to redefine builtin macro"
    | .instMacroIdent => instrMacroDef n name.text none ts
    | .ident => exprMacroDef n name.text none ts
    | _ => err "unexpected token"

/-- The parameter/body loop of `parseMacroDef` (`parse.go:315-352`). `params = none` until a
parameter list was parsed (`didParams`). A second `(` starts the body (legacy syntax). -/
def exprMacroDef : Nat → Bytes → Option (List Bytes) → Toks → Res (Stmt × Toks)
  | 0, _, _, _ => outOfFuel
  | n + 1, name, params, ts =>
    let (t, ts) := next ts
    let finish (bodyTok : Token) (ts : Toks) : Res (Stmt × Toks) := do
      let (body, ts) ← expr n bodyTok ts
      .ok (.exprMacroDef name (params.getD []) body, ts)
    match t.ty with
    | .lineEnd | .eof | .comment => err "incomplete macro definition"
    | .openBrace => err "unexpected { in expression macro definition"
    | .openParen =>
      match params with
      | some _ => finish t ts
      | none => do
        let (ps, ts) ← paramList n [] ts
        exprMacroDef n name (some ps) ts
    | .equals =>
      let (b, ts) := next ts
      finish b ts
    | _ => finish t ts

/-- `parseInstructionMacroDef` (`parse.go:355-411`): parameter loop, optional comment after
`{`, then the body statements (parsed with `atDocumentTop() = false`) up to `}`. Note that in
the parameter loop a second `(` is silently skipped (`parse.go:365-370`). -/
def instrMacroDef : Nat → Bytes → Option (List Bytes) → Toks → Res (Stmt × Toks)
  | 0, _, _, _ => outOfFuel
  | n + 1, name, params, ts =>
    let (t, ts) := next ts
    match t.ty with
    | .lineEnd | .eof | .comment => err "incomplete macro definition"
    | .openBrace => do
      let ts ← skipBlankLines n ts
      let (body, ts) ← statements n false [] ts
      .ok (.instrMacroDef name (params.getD []) body, ts)
    | .openParen =>
      match params with
      | none => do
        let (ps, ts) ← paramList n [] ts
        instrMacroDef n name (some ps) ts
      | some _ => instrMacroDef n name params ts
    | _ => err "unexpected token"

/-- `commentLoop` of `parseInstructionMacroDef` (`parse.go:379-390`). -/
def skipBlankLines : Nat → Toks → Res Toks
  | 0, _ => outOfFuel
  | n + 1, ts =>
    let (t, ts') := next ts
    match t.ty with
    | .lineEnd | .lineStart => skipBlankLines n ts'
    | .comment => .ok ts'
    | _ => .ok ts

/-- `parseOpcode` (`parse.go:479-503`). -/
def opcode : Nat → Token → Toks → Res (Stmt × Toks)
  | 0, _, _ => outOfFuel
  | n + 1, tok, ts => do
    let (t, ts) := next ts
    let (imms, t, ts) ← if t.ty == .openBracket then do
        let (imms, ts) ← immediates n [] ts
        let (t, ts) := next ts
        pure (imms, t, ts)
      else pure ([], t, ts)
    if t.isOneOf [.lineEnd, .eof, .comment] then
      .ok (.opcode tok.text none imms (pushSize tok.text), t :: ts)
    else do
      let (a, ts) ← expr n t ts
      .ok (.opcode tok.text (some a) imms (pushSize tok.text), ts)

/-- `parseImmediates` (`parse.go:505-538`): at most 2 numbers of at most 8 bits; `acc` in
reverse. -/
def immediates : Nat → List Nat → Toks → Res (List Nat × Toks)
  | 0, _, _ => outOfFuel
  | n + 1, acc, ts => do
    let (t, ts) := next ts
    let acc ← match t.ty with
      | .number => do
        let v ← parseNumberLiteral t.text
        if v.integerBitLen > 8 then err "immediate value > 8 bits" else pure (v.int.toNat :: acc)
      | .lineEnd | .eof | .comment => err "unexpected end of immediates"
      | _ => err "expected number in immediates list"
    let (t, ts) := next ts
    match t.ty with
    | .closeBracket => .ok (acc.reverse, ts)
    | .comma => if acc.length ≥ 2 then err "too many immediates" else immediates n acc ts
    | .lineEnd | .eof | .comment => err "unexpected end of immediates"
    | _ => err "expected ',' or ']'"

/-- `parseInstructionMacroCall` (`parse.go:557-571`). -/
def macroCall : Nat → Token → Toks → Res (Stmt × Toks)
  | 0, _, _ => outOfFuel
  | n + 1, tok, ts =>
    let (t, ts') := next ts
    match t.ty with
    | .lineEnd | .eof | .comment => .ok (.macroCall tok.text [], ts)
    | .openParen => do
      let (args, ts) ← callArgs n [] ts'
      .ok (.macroCall tok.text args, ts)
    | _ => err "unexpected token"

end

end Parse

/-- Parse a whole document (`Parser.Parse`, `parse.go:99-106`). -/
def parseDocument (fuel : Nat) (toks : List Token) : Res (List Stmt) := do
  let (stmts, _) ← Parse.statements fuel true [] toks
  .ok stmts

/-- Lex and parse a source file. -/
def parseSource (fuel : Nat) (src : Bytes) : Res (List Stmt) := do
  let toks ← lex fuel src
  parseDocument fuel toks

end Geas.Spec
