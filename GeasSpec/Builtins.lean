import GeasSpec.Hash
import GeasSpec.Value
import GeasSpec.Fuel

/-!
# Literal-only builtins: `selector()` and `address()`

Both take the *raw text* of a literal argument (`LiteralExpr.Text()`, escapes not processed) and
delegate to go-ethereum v1.16.8 (`go.mod`): `abi.ParseSelector`
(`accounts/abi/selector_parser.go`) and `common.NewMixedcaseAddressFromString` /
`MixedcaseAddress.ValidChecksum` (`common/types.go`). Go strings are indexed by byte, so these are
byte-level definitions.
-/

namespace Geas.Spec

namespace Selector

def isDigit (c : UInt8) : Bool := ch '0' ≤ c && c ≤ ch '9'
def isAlpha (c : UInt8) : Bool := (ch 'a' ≤ c && c ≤ ch 'z') || (ch 'A' ≤ c && c ≤ ch 'Z')
def isIdentSym (c : UInt8) : Bool := c == ch '$' || c == ch '_'

/-- `parseToken` (`selector_parser.go:42-59`): returns the rest after the token. -/
def parseToken (s : Bytes) (isIdent : Bool) : Res Bytes :=
  match s with
  | [] => err "empty token"
  | c :: rest =>
    if !(isAlpha c || (isIdent && isIdentSym c)) then err "invalid token start"
    else .ok (rest.dropWhile fun c => isAlpha c || isDigit c || (isIdent && isIdentSym c))

/-- The selector-type parser functions of `selector_parser.go`, as queries of one
fuel-recursive function; every query returns the unparsed rest of the input. -/
inductive Q where
  /-- The array-suffix loop of `parseElementaryType` (`selector_parser.go:65-85`):
  `[digits*]` suffixes. -/
  | arrays (s : Bytes)
  /-- `parseCompositeType` (`selector_parser.go:87-110`). -/
  | composite (s : Bytes)
  /-- The element loop of `parseCompositeType` (`selector_parser.go:96-101`). -/
  | elems (s : Bytes)
  /-- `parseType` (`selector_parser.go:112-121`). -/
  | type (s : Bytes)

/-- One step of the selector parser.
* `arrays`: while the rest starts with `[`, skip digits and require `]`.
* `composite`: `(`, a type, the elements, `)`, and an optional `[]`. On empty input Go panics
  (index out of range while formatting the error message, `selector_parser.go:89`), which is
  also a failure.
* `elems`: while the rest is non-empty and does not start with `)`, skip one byte (any byte,
  normally `,`) and parse a type.
* `type`: a composite type if it starts with `(`, else an elementary type (a token without
  identifier symbols, then array suffixes). -/
def step (rec : Q → Res Bytes) : Q → Res Bytes
  | .arrays rest =>
    match rest with
    | c :: r =>
      if c == ch '[' then
        match r.dropWhile isDigit with
        | d :: r' => if d == ch ']' then rec (.arrays r') else err "failed to parse array"
        | [] => err "failed to parse array"
      else .ok rest
    | [] => .ok rest
  | .composite s =>
    match s with
    | c :: r =>
      if c != ch '(' then err "expected '('"
      else do
        let rest ← rec (.type r)
        let rest ← rec (.elems rest)
        match rest with
        | c :: r' =>
          if c != ch ')' then err "expected ')'"
          else match r' with
            | d :: e :: r'' => .ok (if d == ch '[' && e == ch ']' then r'' else r')
            | _ => .ok r'
        | [] => err "expected ')'"
    | [] => err "panic: index out of range"
  | .elems rest =>
    match rest with
    | c :: r => if c == ch ')' then .ok rest else do
        let rest ← rec (.type r)
        rec (.elems rest)
    | [] => .ok []
  | .type s =>
    match s with
    | [] => err "empty type"
    | c :: _ =>
      if c == ch '(' then rec (.composite s)
      else do
        let rest ← parseToken s false
        rec (.arrays rest)

/-- The selector-type parser, fuel-bounded. -/
def run : Nat → Q → Res Bytes
  | 0 => fun _ => outOfFuel
  | n + 1 => step (run n)

/-- `abi.ParseSelector` succeeds (`selector_parser.go:152-177`): an identifier, then either
`()` or a composite type, then nothing. (`assembleArgs` cannot fail on parser output.) -/
def check (fuel : Nat) (s : Bytes) : Res Unit := do
  let rest ← parseToken s true
  let rest ← match rest with
    | c :: d :: r => if c == ch '(' && d == ch ')' then .ok r else run fuel (.composite rest)
    | _ => run fuel (.composite rest)
  require rest.isEmpty "unexpected string"

open Lean.Order in
theorem run_mono : monotone run :=
  fuel_mono (S := fun _ => step) (fun _ _ => except_bot_le _) (fun _ => rfl)
    (fun _ => by unfold step; mono) (fun _ => monotone_const _)

open Lean.Order in
@[partial_fixpoint_monotone]
theorem run_mono' {γ : Type} [PartialOrder γ] {N : γ → Nat} (hN : monotone N) (q : Q) :
    monotone (fun x => run (N x) q) :=
  fun x y h => monotone_compose hN run_mono x y h q

open Lean.Order in
theorem check_mono (s : Bytes) : monotone (fun n => check n s) := by
  unfold check; mono

open Lean.Order in
@[partial_fixpoint_monotone]
theorem check_mono' {γ : Type} [PartialOrder γ] {N : γ → Nat} (hN : monotone N) (s : Bytes) :
    monotone (fun x => check (N x) s) :=
  monotone_compose (f := N) (g := fun n => check n s) hN (check_mono s)

end Selector

namespace Address

/-- `has0xPrefix` (`common/bytes.go:51-53`). -/
def strip0x : Bytes → Bytes
  | c :: d :: r => if c == ch '0' && (d == ch 'x' || d == ch 'X') then r else c :: d :: r
  | s => s

/-- `IsHexAddress` (`common/types.go:233-238`): optional `0x`/`0X`, then exactly 40 hex digits. -/
def isHexAddress (s : Bytes) : Bool :=
  let h := strip0x s
  h.length == 40 && h.all fun c => (hexDigitVal c).isSome

/-- The 20 address bytes of a valid hex address (`FromHex` + `BytesToAddress`). -/
def addrBytes (s : Bytes) : Bytes :=
  let h := strip0x s
  (List.range 20).map fun i =>
    ((hexDigitVal (h.getD (2 * i) 0)).getD 0 * 16
      + (hexDigitVal (h.getD (2 * i + 1) 0)).getD 0).toUInt8

/-- Lower-case hex digit. -/
def hexChar (n : Nat) : UInt8 := if n < 10 then (0x30 + n).toUInt8 else (0x61 + n - 10).toUInt8

/-- `Address.Hex` (`common/types.go:261-277`): `0x` + EIP-55 mixed-case checksum encoding. -/
def checksumHex (a : Bytes) : Bytes :=
  let lower := a.flatMap fun b => [hexChar (b.toNat / 16), hexChar (b.toNat % 16)]
  let hash := keccak256 lower
  let digits := lower.zipIdx.map fun (c, i) =>
    let hb := (hash.getD (i / 2) 0).toNat
    let nib := if i % 2 == 0 then hb / 16 else hb % 16
    if c > ch '9' && nib > 7 then c - 32 else c
  bs "0x" ++ digits

/-- `isChecksumAddress` (`evaluator_builtins.go:184-186`): contains one of `ABCDEF`. -/
def hasUpperHex (s : Bytes) : Bool := s.any fun c => ch 'A' ≤ c && c ≤ ch 'F'

/-- `addressMacro`'s checks (`evaluator_builtins.go:163-182`); returns the 20 address bytes.
A mixed-case literal must equal `Address.Hex()` exactly (so it needs a lower-case `0x`). -/
def parse (text : Bytes) : Res Bytes :=
  if !isHexAddress text then err "invalid Ethereum address"
  else
    let a := addrBytes text
    if hasUpperHex text && text != checksumHex a then err "address has invalid checksum"
    else .ok a

end Address

end Geas.Spec
