/-!
# Basic types of the geas specification

Everything in `GeasSpec` models geas v0.3.3 (https://github.com/fjl/geas, tag `v0.3.3`) as a *partial function from
inputs to bytecode*: the spec says which byte string the Go assembler outputs with exit status
0, and implicitly rejects everything else (errors, Go panics, non-termination).

Go strings and `[]byte` are both modelled as `Bytes := List UInt8`, so that invalid UTF-8,
NUL bytes etc. are represented faithfully.

Non-structural recursion in the spec is bounded by an explicit `fuel : Nat` argument. Running
out of fuel yields `Fail.fuel`, which is *not* an error of geas: the top-level predicates
quantify over fuel (`∃ fuel, ... = .ok out`), see `GeasSpec/Spec.lean`.
-/

namespace Geas.Spec

/-- Raw bytes (Go `string` / `[]byte`). -/
abbrev Bytes := List UInt8

/-- Why a spec computation did not produce a result. -/
inductive Fail where
  /-- geas reports an error (or panics); the message is informative only. -/
  | error (msg : String)
  /-- the spec ran out of fuel (no claim about geas). -/
  | fuel
  deriving DecidableEq, Repr, Inhabited

/-- Result monad of the spec. -/
abbrev Res := Except Fail

/-- Raise a geas error. -/
@[inline] def err {α : Type} (msg : String) : Res α := .error (.error msg)


deriving instance DecidableEq for Except
/-- Raise the out-of-fuel condition. -/
@[inline] def outOfFuel {α : Type} : Res α := .error .fuel

/-- Lift an `Option` into `Res`, failing with `msg`. -/
@[inline] def Res.ofOption {α : Type} (msg : String) : Option α → Res α
  | some a => .ok a
  | none => err msg

/-- Fail with `msg` unless `b`. -/
@[inline] def require (b : Bool) (msg : String) : Res Unit :=
  if b then .ok () else err msg

/-- UTF-8 bytes of a Lean string literal (used for ASCII keywords in the spec). -/
def bs (s : String) : Bytes := s.toUTF8.toList

/-- ASCII code of a character literal (only used with ASCII characters). -/
@[inline] def ch (c : Char) : UInt8 := c.toNat.toUInt8

/-- Association-list lookup returning the first binding. -/
def lookup {α β : Type} [BEq α] (k : α) : List (α × β) → Option β
  | [] => none
  | (k', v) :: rest => if k' == k then some v else lookup k rest

/-- Index of the first occurrence of `a` in `l`. -/
def indexOf? {α : Type} [BEq α] (a : α) : List α → Option Nat
  | [] => none
  | x :: xs => if x == a then some 0 else (indexOf? a xs).map (· + 1)

/-- `true` iff the list has a repeated element. -/
def hasDup {α : Type} [BEq α] : List α → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDup xs

/-- Big-endian minimal encoding of a natural number (`big.Int.Bytes`); `0 ↦ []`. -/
def natToBytesBE (n : Nat) : Bytes :=
  go n (n + 1) []
where
  go (n fuel : Nat) (acc : Bytes) : Bytes :=
    match fuel with
    | 0 => acc
    | fuel + 1 => if n = 0 then acc else go (n / 256) fuel ((n % 256).toUInt8 :: acc)

/-- Big-endian decoding (`big.Int.SetBytes`). -/
def bytesToNatBE (b : Bytes) : Nat :=
  b.foldl (fun acc x => acc * 256 + x.toNat) 0

/-- Bit length of a natural number (`big.Int.BitLen` of a non-negative value). -/
def natBitLen (n : Nat) : Nat :=
  go n (n + 1) 0
where
  go (n fuel acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel + 1 => if n = 0 then acc else go (n / 2) fuel (acc + 1)

end Geas.Spec
