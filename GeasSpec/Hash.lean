import GeasSpec.Basic

/-!
# Hash functions used by geas builtins

* `keccak256` — Keccak-256 with the original Keccak padding (domain byte `0x01`), i.e.
  `sha3.NewLegacyKeccak256` (`asm/evaluator_builtins.go:121-133,151-154`). Defined from the
  Keccak-f[1600] permutation (FIPS 202 §3, Keccak reference; rate 1088 bits, capacity 512).
* `sha256` — SHA-256 (FIPS 180-4), `crypto/sha256.Sum256` (`evaluator_builtins.go:109-119`).

Both are written over `List`s so that the kernel can evaluate them (`decide`).
-/

namespace Geas.Spec

namespace Keccak

/-- Round constants `RC[i]` of Keccak-f[1600]. -/
def roundConstants : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- Rotation offsets `r[x + 5y]`. -/
def rotations : List Nat := [
  0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- 64-bit left rotation. -/
def rotl (x : UInt64) (n : Nat) : UInt64 :=
  if n % 64 = 0 then x else (x <<< (n % 64).toUInt64) ||| (x >>> (64 - n % 64).toUInt64)

/-- Lane `(x, y)` of a state given as 25 lanes indexed `x + 5y`. -/
@[inline] def lane (a : List UInt64) (x y : Nat) : UInt64 := a.getD (x % 5 + 5 * (y % 5)) 0

/-- One round of Keccak-f[1600]: θ, ρ, π, χ, ι. -/
def round (a : List UInt64) (rc : UInt64) : List UInt64 :=
  -- θ
  let c := (List.range 5).map fun x =>
    lane a x 0 ^^^ lane a x 1 ^^^ lane a x 2 ^^^ lane a x 3 ^^^ lane a x 4
  let d := (List.range 5).map fun x => c.getD ((x + 4) % 5) 0 ^^^ rotl (c.getD ((x + 1) % 5) 0) 1
  let a := (List.range 25).map fun i => a.getD i 0 ^^^ d.getD (i % 5) 0
  -- ρ and π: B[y, 2x + 3y] = rot(A[x, y], r[x, y]). Each target lane B[X, Y] is computed from
  -- its unique source lane (x, y): y = X and 2x + 3y ≡ Y (mod 5).
  let b := (List.range 25).map fun j =>
    let X := j % 5
    let Y := j / 5
    -- x = 2⁻¹ (Y - 3X) = 3 (Y - 3X) mod 5 (adding 15 keeps the difference non-negative)
    let x := (3 * (Y + 5 * 3 - 3 * X)) % 5
    let y := X
    rotl (lane a x y) (rotations.getD (x + 5 * y) 0)
  -- χ
  let a := (List.range 25).map fun j =>
    let x := j % 5
    let y := j / 5
    lane b x y ^^^ ((~~~ lane b (x + 1) y) &&& lane b (x + 2) y)
  -- ι
  match a with
  | a0 :: rest => (a0 ^^^ rc) :: rest
  | [] => []

/-- The permutation Keccak-f[1600] (24 rounds). -/
def permute (a : List UInt64) : List UInt64 :=
  roundConstants.foldl round a

/-- Little-endian 64-bit word from 8 bytes. -/
def wordLE (b : Bytes) : UInt64 :=
  b.foldr (fun x acc => (acc <<< 8) ||| x.toUInt64) 0

/-- Little-endian bytes of a 64-bit word. -/
def wordBytesLE (w : UInt64) : Bytes :=
  (List.range 8).map fun i => (w >>> (8 * i).toUInt64).toUInt8

/-- Rate in bytes of Keccak-256. -/
def rate : Nat := 136

/-- Absorb one `rate`-byte block. -/
def absorbBlock (a : List UInt64) (blk : Bytes) : List UInt64 :=
  let ws := (List.range 17).map fun i => wordLE ((blk.drop (8 * i)).take 8)
  permute ((List.range 25).map fun i => a.getD i 0 ^^^ ws.getD i 0)

/-- Original Keccak multi-rate padding `pad10*1` with domain bits `01`: append `0x01`, zeros,
and set the top bit of the last byte of the block. -/
def pad (m : Bytes) : Bytes :=
  let k := rate - m.length % rate      -- 1 ≤ k ≤ rate
  if k = 1 then m ++ [0x81]
  else m ++ [0x01] ++ List.replicate (k - 2) 0 ++ [0x80]

/-- Split into `rate`-byte blocks. -/
def blocks (m : Bytes) : List Bytes :=
  go (m.length / rate + 1) m
where
  go : Nat → Bytes → List Bytes
    | 0, _ => []
    | _, [] => []
    | n + 1, m@(_ :: _) => m.take rate :: go n (m.drop rate)

end Keccak

/-- Keccak-256 (legacy Keccak padding, as used by Ethereum). -/
def keccak256 (m : Bytes) : Bytes :=
  let st := (Keccak.blocks (Keccak.pad m)).foldl Keccak.absorbBlock (List.replicate 25 0)
  ((st.take 4).map Keccak.wordBytesLE).flatten

namespace Sha256

/-- SHA-256 round constants `K`. -/
def K : List UInt32 := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- Initial hash value `H(0)`. -/
def H0 : List UInt32 := [
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def rotr (x : UInt32) (n : Nat) : UInt32 :=
  (x >>> n.toUInt32) ||| (x <<< (32 - n).toUInt32)

def bigSigma0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
def bigSigma1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
def smallSigma0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
def smallSigma1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)

/-- Big-endian 32-bit word from 4 bytes. -/
def wordBE (b : Bytes) : UInt32 :=
  b.foldl (fun acc x => (acc <<< 8) ||| x.toUInt32) 0

/-- Message schedule `W[0..63]` (built in reverse, then reversed). -/
def schedule (blk : Bytes) : List UInt32 :=
  let w0 := (List.range 16).map fun i => wordBE ((blk.drop (4 * i)).take 4)
  let rec ext : Nat → List UInt32 → List UInt32   -- `acc` holds W[t-1], W[t-2], ...
    | 0, acc => acc
    | n + 1, acc =>
      let wt := smallSigma1 (acc.getD 1 0) + acc.getD 6 0 + smallSigma0 (acc.getD 14 0)
        + acc.getD 15 0
      ext n (wt :: acc)
  (ext 48 w0.reverse).reverse

/-- Compression function on one 64-byte block. -/
def compress (h : List UInt32) (blk : Bytes) : List UInt32 :=
  let w := schedule blk
  let step (s : List UInt32) (kw : UInt32 × UInt32) : List UInt32 :=
    match s with
    | [a, b, c, d, e, f, g, hh] =>
      let t1 := hh + bigSigma1 e + ((e &&& f) ^^^ ((~~~ e) &&& g)) + kw.1 + kw.2
      let t2 := bigSigma0 a + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
      [t1 + t2, a, b, c, d + t1, e, f, g]
    | s => s
  let s := (K.zip w).foldl step h
  (h.zip s).map fun (x, y) => x + y

/-- Padding: `0x80`, zeros, 64-bit big-endian bit length. -/
def pad (m : Bytes) : Bytes :=
  let k := (64 + 56 - (m.length + 1) % 64) % 64
  let bits := 8 * m.length
  let lenBytes : Bytes := (List.range 8).reverse.map fun i => (bits >>> (8 * i)).toUInt8
  m ++ [0x80] ++ List.replicate k (0 : UInt8) ++ lenBytes

/-- Split into 64-byte blocks. -/
def blocks (m : Bytes) : List Bytes :=
  go (m.length / 64 + 1) m
where
  go : Nat → Bytes → List Bytes
    | 0, _ => []
    | _, [] => []
    | n + 1, m@(_ :: _) => m.take 64 :: go n (m.drop 64)

end Sha256

/-- SHA-256. -/
def sha256 (m : Bytes) : Bytes :=
  let h := (Sha256.blocks (Sha256.pad m)).foldl Sha256.compress Sha256.H0
  h.flatMap fun (w : UInt32) =>
    [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

end Geas.Spec
