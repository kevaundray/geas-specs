import GeasSpec.Basic

/-!
# Expression values (`internal/lzint/value.go`)

A geas value is an arbitrary-precision integer that also remembers how many leading zero
*nibbles* it was written with (`lznib`), and whether it came from an odd-length hex literal.
Go additionally records whether the value came from hex/bytes (`flagWasHex`, `flagWasBytes`);
those flags only affect `Value.String()` (diagnostics, stack-comment warnings) and are omitted.
-/

namespace Geas.Spec

/-- `lzint.Value` (`value.go:61-65`). -/
structure Value where
  int : Int
  /-- leading zero nibble count -/
  lznib : Nat := 0
  /-- `flagHexOddLength` -/
  oddHex : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace Value

/-- `lzint.FromInt` (`value.go:67-72`): plain integer, no leading zeros. -/
def ofInt (i : Int) : Value := { int := i }

/-- Number of leading zero bytes of a byte string. -/
def leadingZeros : Bytes → Nat
  | [] => 0
  | b :: bs => if b == 0 then leadingZeros bs + 1 else 0

/-- `lzint.FromBytes` (`value.go:80-91`). -/
def ofBytes (b : Bytes) : Value :=
  { int := bytesToNatBE b, lznib := 2 * leadingZeros b }

/-- `big.Int.BitLen` (bit length of the absolute value). -/
def intBitLen (i : Int) : Nat := natBitLen i.natAbs

/-- `Value.ByteLen` (`value.go:155-160`). -/
def byteLen (v : Value) : Nat := v.lznib / 2 + (intBitLen v.int + 7) / 8

/-- `Value.IntegerBitLen` (`value.go:164-169`). -/
def integerBitLen (v : Value) : Nat := intBitLen v.int

/-- Left-pad with zero bytes to length `n` (`big.Int.FillBytes`; the value always fits). -/
def padTo (n : Nat) (b : Bytes) : Bytes := List.replicate (n - b.length) 0 ++ b

/-- `Value.Bytes` (`value.go:139-151`): fails for negative values ("negative int in bytes
context") and odd-length hex literals ("odd-length hex in bytes context"); otherwise the
big-endian bytes of the integer, left-padded to `byteLen` (so leading zero bytes are kept). -/
def toBytes (v : Value) : Res Bytes :=
  if v.int < 0 then err "negative int in bytes context"
  else if v.oddHex then err "odd-length hex in bytes context"
  else .ok (padTo v.byteLen (natToBytesBE v.int.toNat))

end Value

/-- Value of an ASCII hex digit. -/
def hexDigitVal (b : UInt8) : Option Nat :=
  let x := b.toNat
  if 0x30 ≤ x && x ≤ 0x39 then some (x - 0x30)
  else if 0x61 ≤ x && x ≤ 0x66 then some (x - 0x61 + 10)
  else if 0x41 ≤ x && x ≤ 0x46 then some (x - 0x41 + 10)
  else none

/-- Value of an ASCII decimal digit. -/
def decDigitVal (b : UInt8) : Option Nat :=
  if 0x30 ≤ b.toNat && b.toNat ≤ 0x39 then some (b.toNat - 0x30) else none

/-- `big.Int.SetString(s, 16)` / `strconv.ParseUint(s, 16, _)` on sign-free input:
a non-empty string of ASCII hex digits (no `_`, which Go only accepts for base 0). -/
def parseHexDigits (s : Bytes) : Option Nat :=
  if s.isEmpty then none
  else s.foldlM (fun acc b => (hexDigitVal b).map (acc * 16 + ·)) 0

/-- `big.Int.SetString(s, 10)` on sign-free input: a non-empty string of ASCII digits. -/
def parseDecDigits (s : Bytes) : Option Nat :=
  if s.isEmpty then none
  else s.foldlM (fun acc b => (decDigitVal b).map (acc * 10 + ·)) 0

/-- Count of leading `'0'` characters. -/
def leadingZeroChars : Bytes → Nat
  | [] => 0
  | b :: bs => if b == ch '0' then leadingZeroChars bs + 1 else 0

/-- `lzint.ParseNumberLiteral` (`value.go:94-126`). The lexer never produces a sign, so Go's
acceptance of a leading `+`/`-` by `SetString` is irrelevant. -/
def parseNumberLiteral (text : Bytes) : Res Value :=
  match text with
  | [] => err "empty number text"
  | b0 :: rest =>
    match rest with
    | b1 :: hex =>
      if b0 == ch '0' && (b1 == ch 'x' || b1 == ch 'X') then
        match parseHexDigits hex with
        | some n => .ok { int := n, lznib := leadingZeroChars hex, oddHex := hex.length % 2 != 0 }
        | none => err "invalid hex"
      else if b0 == ch '0' then err "leading zero not allowed in decimal integer"
      else (parseDecDigits text).elim (err "invalid number") fun n => .ok (Value.ofInt n)
    | [] => (parseDecDigits text).elim (err "invalid number") fun n => .ok (Value.ofInt n)

end Geas.Spec
