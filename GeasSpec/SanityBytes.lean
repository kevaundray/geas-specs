import GeasSpec.Basic

/-!
# `natToBytesBE` is the minimal big-endian encoding (`big.Int.Bytes`)

`natToBytesBE n` decodes back to `n` (`bytesToNatBE`), has no leading zero byte, and is empty
exactly for `0`. Push data and `Value.ofBytes`/`toBytes` rely on these facts.
-/

namespace Geas.Spec

theorem foldl_bytes (init : Nat) (l : Bytes) :
    l.foldl (fun acc x => acc * 256 + x.toNat) init =
      init * 256 ^ l.length + l.foldl (fun acc x => acc * 256 + x.toNat) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (init * 256 + b.toNat), ih (0 * 256 + b.toNat), Nat.pow_succ']
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc]
    omega

theorem bytesToNatBE_cons (b : UInt8) (l : Bytes) :
    bytesToNatBE (b :: l) = b.toNat * 256 ^ l.length + bytesToNatBE l := by
  unfold bytesToNatBE
  rw [List.foldl_cons, foldl_bytes]
  simp

theorem natToBytesBE_go_dec (fuel n : Nat) (acc : Bytes) (h : n < 256 ^ fuel) :
    bytesToNatBE (natToBytesBE.go n fuel acc) = n * 256 ^ acc.length + bytesToNatBE acc := by
  induction fuel generalizing n acc with
  | zero =>
    have : n = 0 := by simp at h; omega
    subst this; simp [natToBytesBE.go]
  | succ fuel ih =>
    unfold natToBytesBE.go
    split
    · subst_vars; simp
    · rw [ih (n / 256) _ (by rw [Nat.pow_succ] at h; omega), bytesToNatBE_cons]
      simp only [List.length_cons, Nat.pow_succ]
      have h1 : ((n % 256).toUInt8).toNat = n % 256 := by
        simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_mod_of_dvd]
      rw [h1]
      have := Nat.div_add_mod n 256
      calc n / 256 * (256 ^ acc.length * 256) + (n % 256 * 256 ^ acc.length + bytesToNatBE acc)
          = (256 * (n / 256) + n % 256) * 256 ^ acc.length + bytesToNatBE acc := by
            rw [Nat.add_mul, Nat.mul_comm 256 (n / 256), Nat.mul_assoc, Nat.mul_comm 256]; omega
        _ = n * 256 ^ acc.length + bytesToNatBE acc := by rw [this]

theorem lt_256_pow_succ (n : Nat) : n < 256 ^ (n + 1) :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_trans (Nat.pow_le_pow_left (by decide) n)
    (Nat.pow_le_pow_right (by decide : 256 > 0) (Nat.le_succ n)))

/-- `natToBytesBE` is inverted by `bytesToNatBE`. -/
theorem bytesToNatBE_natToBytesBE (n : Nat) : bytesToNatBE (natToBytesBE n) = n := by
  unfold natToBytesBE
  rw [natToBytesBE_go_dec _ _ _ (lt_256_pow_succ n)]
  simp [bytesToNatBE]

theorem natToBytesBE_go_head (fuel n : Nat) (acc : Bytes) (h : n < 256 ^ fuel)
    (hacc : n ≠ 0 ∨ ∀ b, acc.head? = some b → b ≠ 0) :
    ∀ b, (natToBytesBE.go n fuel acc).head? = some b → b ≠ 0 := by
  induction fuel generalizing n acc with
  | zero =>
    have : n = 0 := by simp at h; omega
    subst this
    simpa [natToBytesBE.go] using hacc
  | succ fuel ih =>
    unfold natToBytesBE.go
    split
    · subst_vars; simpa using hacc
    · rename_i hn
      apply ih _ _ (by rw [Nat.pow_succ] at h; omega)
      by_cases h0 : n / 256 = 0
      · right
        intro b hb
        simp only [List.head?_cons, Option.some.injEq] at hb
        subst hb
        intro hz
        have : n % 256 = 0 := by
          have := congrArg UInt8.toNat hz
          simpa [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_mod_of_dvd] using this
        omega
      · exact .inl h0

/-- `natToBytesBE` has no leading zero byte (it is minimal). -/
theorem natToBytesBE_head_ne_zero (n : Nat) :
    ∀ b, (natToBytesBE n).head? = some b → b ≠ 0 :=
  natToBytesBE_go_head _ _ _ (lt_256_pow_succ n) (by
    by_cases h : n = 0
    · exact .inr (by simp)
    · exact .inl h)

theorem natToBytesBE_eq_nil_iff (n : Nat) : natToBytesBE n = [] ↔ n = 0 := by
  constructor
  · intro h
    have := bytesToNatBE_natToBytesBE n
    rw [h] at this
    simp [bytesToNatBE] at this
    omega
  · intro h; subst h; rfl

end Geas.Spec
