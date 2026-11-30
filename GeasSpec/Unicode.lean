import GeasSpec.Basic
import GeasSpec.UnicodeTables

/-!
# UTF-8 decoding and the Unicode predicates geas uses

geas reads source files as Go strings and lexes them rune by rune with
`utf8.DecodeRuneInString` (`internal/ast/lexer.go:118-127`). Character classes come from Go's
`unicode` package (`lexer.go:440-454`, `names.go:25-27`), case mapping from
`strings.ToUpper`/`strings.ToLower` (`compiler_expand.go:81`, `instruction_set.go:52`). The
tables in `UnicodeTables.lean` are generated from Go by `tools/unicodegen.go`.
-/

namespace Geas.Spec

/-- `utf8.RuneError` (U+FFFD). -/
def runeError : Nat := 0xFFFD

/-- Is `b` a UTF-8 continuation byte within `[lo, hi]`? -/
@[inline] def contIn (b : UInt8) (lo hi : Nat) : Bool := lo ≤ b.toNat && b.toNat ≤ hi

/-- Go's `utf8.DecodeRune` on a non-empty input: the rune and its width in bytes.
Invalid encodings (bad start byte, bad continuation, overlong, surrogate, > U+10FFFF,
truncated) decode as `(RuneError, 1)` (Go `unicode/utf8/utf8.go`, `DecodeRune`). -/
def decodeRune : Bytes → Nat × Nat
  | [] => (runeError, 0)
  | b0 :: rest =>
    let x := b0.toNat
    if x < 0x80 then (x, 1)
    else if x < 0xC2 then (runeError, 1)
    else if x < 0xE0 then
      match rest with
      | b1 :: _ => if contIn b1 0x80 0xBF then ((x &&& 0x1F) * 64 + (b1.toNat &&& 0x3F), 2)
                   else (runeError, 1)
      | _ => (runeError, 1)
    else if x < 0xF0 then
      let lo := if x = 0xE0 then 0xA0 else 0x80
      let hi := if x = 0xED then 0x9F else 0xBF
      match rest with
      | b1 :: b2 :: _ =>
        if contIn b1 lo hi && contIn b2 0x80 0xBF then
          ((x &&& 0x0F) * 4096 + (b1.toNat &&& 0x3F) * 64 + (b2.toNat &&& 0x3F), 3)
        else (runeError, 1)
      | _ => (runeError, 1)
    else if x < 0xF5 then
      let lo := if x = 0xF0 then 0x90 else 0x80
      let hi := if x = 0xF4 then 0x8F else 0xBF
      match rest with
      | b1 :: b2 :: b3 :: _ =>
        if contIn b1 lo hi && contIn b2 0x80 0xBF && contIn b3 0x80 0xBF then
          ((x &&& 0x07) * 262144 + (b1.toNat &&& 0x3F) * 4096 + (b2.toNat &&& 0x3F) * 64
            + (b3.toNat &&& 0x3F), 4)
        else (runeError, 1)
      | _ => (runeError, 1)
    else (runeError, 1)

/-- A decoded source character: the rune Go's lexer sees and the raw bytes it spans. -/
structure GChar where
  rune : Nat
  raw : Bytes
  deriving DecidableEq, Repr, Inhabited

/-- Decode a byte string into Go runes with their raw bytes (`[]rune(s)` / repeated
`utf8.DecodeRuneInString`). Every input byte belongs to exactly one `GChar`. -/
def decodeChars (b : Bytes) : List GChar :=
  go b.length b
where
  go : Nat → Bytes → List GChar
    | 0, _ => []
    | _, [] => []
    | fuel + 1, b@(_ :: _) =>
      let (r, w) := decodeRune b
      -- `w ≥ 1` for non-empty input
      ⟨r, b.take w⟩ :: go fuel (b.drop w)

/-- Go's `utf8.AppendRune` / `bytes.Buffer.WriteRune` for a valid scalar value (all runes in the
spec come from `decodeRune`, hence are valid or `RuneError`). -/
def encodeRune (r : Nat) : Bytes :=
  if r < 0x80 then [r.toUInt8]
  else if r < 0x800 then [(0xC0 + r / 64).toUInt8, (0x80 + r % 64).toUInt8]
  else if r < 0x10000 then
    [(0xE0 + r / 4096).toUInt8, (0x80 + (r / 64) % 64).toUInt8, (0x80 + r % 64).toUInt8]
  else
    [(0xF0 + r / 262144).toUInt8, (0x80 + (r / 4096) % 64).toUInt8,
     (0x80 + (r / 64) % 64).toUInt8, (0x80 + r % 64).toUInt8]

namespace Unicode

/-- Membership in a range table. -/
def inRanges (r : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (lo, hi) :: rest => (lo ≤ r && r ≤ hi) || inRanges r rest

/-- `unicode.IsLetter`. -/
def isLetter (r : Nat) : Bool :=
  if r < 0x80 then (0x41 ≤ r && r ≤ 0x5A) || (0x61 ≤ r && r ≤ 0x7A) else inRanges r letterRanges

/-- `unicode.IsDigit`. -/
def isDigit (r : Nat) : Bool :=
  if r < 0x80 then 0x30 ≤ r && r ≤ 0x39 else inRanges r digitRanges

/-- `unicode.IsNumber`. -/
def isNumber (r : Nat) : Bool :=
  if r < 0x80 then 0x30 ≤ r && r ≤ 0x39 else inRanges r numberRanges

/-- `unicode.IsSpace`. -/
def isSpace (r : Nat) : Bool :=
  if r < 0x80 then r == 0x20 || (0x09 ≤ r && r ≤ 0x0D) else inRanges r spaceRanges

/-- `unicode.IsUpper`. -/
def isUpper (r : Nat) : Bool :=
  if r < 0x80 then 0x41 ≤ r && r ≤ 0x5A else inRanges r upperRanges

/-- `unicode.ToUpper r` if it is ASCII, else `none`. -/
def toUpperAscii (r : Nat) : Option Nat :=
  if r < 0x80 then some (if 0x61 ≤ r && r ≤ 0x7A then r - 32 else r)
  else lookup r upperToAscii

/-- `unicode.ToLower r` if it is ASCII, else `none`. -/
def toLowerAscii (r : Nat) : Option Nat :=
  if r < 0x80 then some (if 0x41 ≤ r && r ≤ 0x5A then r + 32 else r)
  else lookup r lowerToAscii

end Unicode

/-- `strings.ToUpper s` when the result is pure ASCII, else `none`. Since every name geas compares
the result with (opcode names, `"PUSH"`, `"PUSH0"`) is ASCII, a non-ASCII result never matches
anything, which the spec represents by `none`. -/
def toUpperAscii (s : Bytes) : Option Bytes :=
  (decodeChars s).mapM fun c => (Unicode.toUpperAscii c.rune).map Nat.toUInt8

/-- `strings.ToLower s` when the result is pure ASCII, else `none` (see `toUpperAscii`). -/
def toLowerAscii (s : Bytes) : Option Bytes :=
  (decodeChars s).mapM fun c => (Unicode.toLowerAscii c.rune).map Nat.toUInt8

/-- `ast.IsGlobal` (`internal/ast/names.go:25-27`): the first rune is upper case. -/
def isGlobalName (name : Bytes) : Bool :=
  match decodeChars name with
  | [] => false
  | c :: _ => Unicode.isUpper c.rune

end Geas.Spec
