import GeasSpec.Fuel

/-!
# "Eventually not out of fuel"

`Ev f`: from some fuel on, `f` does not run out of fuel. For fuel-monotone `f` this is the same
as one fuel value that does not run out (`Ev.of_mono`), and `Ev` composes along `bind`.
-/

namespace Geas.Spec

open Lean.Order

/-- From some fuel on, `f` does not run out of fuel. -/
def Ev {β : Type} (f : Nat → Res β) : Prop := ∃ N, ∀ n ≥ N, f n ≠ .error .fuel

/-- For a fuel-monotone function, a result that is not out of fuel is stable. -/
theorem stable_of_mono {β : Type} {f : Nat → Res β} (hf : monotone f) {N n : Nat}
    (h : f N ≠ .error .fuel) (hn : N ≤ n) : f n = f N :=
  (except_eq_of_le (hf N n hn) h).symm

theorem Ev.of_mono {β : Type} {f : Nat → Res β} (hf : monotone f) {N : Nat}
    (h : f N ≠ .error .fuel) : Ev f :=
  ⟨N, fun n hn => by rw [stable_of_mono hf h hn]; exact h⟩

theorem Ev.const {β : Type} {a : Res β} (h : a ≠ .error .fuel) : Ev (fun _ => a) :=
  ⟨0, fun _ _ => h⟩

theorem Ev.shift {β : Type} {f : Nat → Res β} (h : Ev (fun n => f (n + 1))) : Ev f := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact hN m (by omega)

/-- Bind of a result that does not depend on the fuel. -/
theorem Ev.bind_const {α β : Type} {a : Res α} {k : Nat → α → Res β} (ha : a ≠ .error .fuel)
    (hk : ∀ x, a = .ok x → Ev (fun n => k n x)) : Ev (fun n => a >>= k n) := by
  cases a with
  | error e => exact ⟨0, fun _ _ h => by cases h; exact ha rfl⟩
  | ok x =>
    obtain ⟨N, hN⟩ := hk x rfl
    exact ⟨N, fun n hn => hN n hn⟩

/-- Bind of a fuel-monotone computation. -/
theorem Ev.bind {α β : Type} {f : Nat → Res α} {k : Nat → α → Res β} (hm : monotone f)
    (hf : Ev f) (hk : ∀ x, (∃ n, f n = .ok x) → Ev (fun n => k n x)) :
    Ev (fun n => f n >>= k n) := by
  obtain ⟨N1, h1⟩ := hf
  have hs : ∀ n, N1 ≤ n → f n = f N1 := fun n hn => stable_of_mono hm (h1 N1 (Nat.le_refl _)) hn
  cases hr : f N1 with
  | error e =>
    refine ⟨N1, fun n hn h => ?_⟩
    change f n >>= k n = _ at h
    rw [hs n hn, hr] at h
    cases h
    exact h1 N1 (Nat.le_refl _) hr
  | ok x =>
    obtain ⟨N2, h2⟩ := hk x ⟨N1, hr⟩
    refine ⟨max N1 N2, fun n hn => ?_⟩
    show f n >>= k n ≠ _
    rw [hs n (by omega), hr]
    exact h2 n (by omega)

theorem Ev.mono_ne {β : Type} {f : Nat → Res β} (h : Ev f) : ∃ N, f N ≠ .error .fuel :=
  let ⟨N, hN⟩ := h; ⟨N, hN N (Nat.le_refl _)⟩

theorem bind_eq_ok {α β : Type} {a : Res α} {k : α → Res β} {y : β} (h : (a >>= k) = .ok y) :
    ∃ x, a = .ok x ∧ k x = .ok y := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

end Geas.Spec
