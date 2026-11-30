import GeasSpec.Basic

/-!
# Fuel monotonicity infrastructure

Every recursive function of the spec takes a `fuel : Nat` and returns `.error .fuel` (the
"bottom" result) when it runs out. *Fuel monotonicity* says that more fuel never changes a
result that is not bottom. It is stated with the flat order of `Lean.Order` (the order used by
`partial_fixpoint`): `r ⊑ r'` iff `r` is bottom or `r = r'`.

* `Except ε α` gets that flat order for every `ε` with a designated bottom (`FuelBot`), and
  `bind` is monotone (`MonoBind`), so Lean's `monotonicity` tactic proves monotonicity of the
  step functions of the spec.
* `Nat` is ordered by `≤` (scoped instance), so "monotone in the fuel argument" is also a
  `monotone` goal.
* `fuel_mono` turns step-function monotonicity into monotonicity of the fuel-recursive function.
-/

namespace Geas.Spec

open Lean.Order

/-- An error type with a designated "out of fuel" element. -/
class FuelBot (ε : Type) where
  bot : ε

instance : FuelBot Fail := ⟨.fuel⟩

/-- The flat order on `Except ε α` with bottom `.error FuelBot.bot`. -/
instance instOrderExcept {ε α : Type} [FuelBot ε] : PartialOrder (Except ε α) :=
  inferInstanceAs (PartialOrder (FlatOrder (Except.error (FuelBot.bot : ε) : Except ε α)))

theorem except_bot_le {ε α : Type} [FuelBot ε] (r : Except ε α) :
    (Except.error (FuelBot.bot : ε) : Except ε α) ⊑ r :=
  FlatOrder.rel.bot

/-- In the flat order, a result that is not bottom is preserved. -/
theorem except_eq_of_le {ε α : Type} [FuelBot ε] {r r' : Except ε α} (h : r ⊑ r')
    (hr : r ≠ .error FuelBot.bot) : r = r' := by
  cases h with
  | bot => exact absurd rfl hr
  | refl => rfl

theorem except_le_iff {ε α : Type} [FuelBot ε] {r r' : Except ε α} :
    r ⊑ r' ↔ r = .error FuelBot.bot ∨ r = r' := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl rfl
    | refl => exact .inr rfl
  · rintro (h | h)
    · subst h; exact FlatOrder.rel.bot
    · subst h; exact PartialOrder.rel_refl

instance instMonoBindExcept {ε : Type} [FuelBot ε] : MonoBind (Except ε) where
  bind_mono_left {α β} {a₁ a₂} {f} h := by
    cases h with
    | bot => exact FlatOrder.rel.bot
    | refl => exact PartialOrder.rel_refl
  bind_mono_right {α β} {a} {f₁ f₂} h := by
    cases a with
    | error e => exact PartialOrder.rel_refl
    | ok v => exact h v

/-- A function that maps bottom to bottom is monotone on the flat order. -/
theorem except_map_le {ε α ε' β : Type} [FuelBot ε] [FuelBot ε'] (k : Except ε α → Except ε' β)
    (hk : k (.error FuelBot.bot) = .error FuelBot.bot) {r r' : Except ε α} (h : r ⊑ r') :
    k r ⊑ k r' := by
  rcases except_le_iff.mp h with h | h
  · subst h; rw [hk]; exact except_bot_le _
  · subst h; exact PartialOrder.rel_refl

/-- Fuel is ordered by `≤`. -/
scoped instance instOrderNat : PartialOrder Nat where
  rel := (· ≤ ·)
  rel_refl := Nat.le_refl _
  rel_trans := Nat.le_trans
  rel_antisymm := Nat.le_antisymm

theorem nat_rel_iff {n m : Nat} : n ⊑ m ↔ n ≤ m := Iff.rfl

/-- `monotone F`, applied: the form used to push a monotonicity proof into a relational goal
(`F` is found by higher-order pattern unification when `a` is a free variable). -/
theorem rel_of_mono {α β : Sort _} [PartialOrder α] [PartialOrder β] {F : α → β} {a b : α}
    (hF : monotone F) (h : a ⊑ b) : F a ⊑ F b :=
  hF a b h

/-- **Fuel monotonicity of a fuel-recursive function.** If `f 0` is below everything,
`f (n+1) = S n (f n)`, and the step `S n g` is monotone in `n` and in the recursive
function `g`, then `f` is monotone in the fuel. -/
theorem fuel_mono {X : Type _} [PartialOrder X] {f : Nat → X} {S : Nat → X → X}
    (h0 : ∀ x, f 0 ⊑ x) (hs : ∀ n, f (n + 1) = S n (f n))
    (hrec : ∀ n, monotone (S n)) (hfuel : ∀ g, monotone (fun n => S n g)) :
    monotone f := by
  have step : ∀ n, f n ⊑ f (n + 1) := by
    intro n
    induction n with
    | zero => exact h0 _
    | succ n ih =>
      have e1 : f (n + 1) = S n (f n) := hs n
      have e2 : f (n + 1 + 1) = S (n + 1) (f (n + 1)) := hs (n + 1)
      rw [e2, e1]
      refine PartialOrder.rel_trans (hrec n _ _ ih) ?_
      rw [← e1]
      exact hfuel _ n (n + 1) (Nat.le_succ n)
  intro n m h
  induction h with
  | refl => exact PartialOrder.rel_refl
  | step _ ih => exact PartialOrder.rel_trans ih (step _)

/-- Fuel monotonicity with an additional monotone parameter `p` that the recursion passes on
unchanged (e.g. the `assemble()` callback of the evaluation context). -/
theorem fuel_mono2 {P X : Type _} [PartialOrder P] [PartialOrder X] {f : Nat → P → X}
    {S : Nat → X → P → X}
    (h0 : ∀ p x, f 0 p ⊑ x) (hs : ∀ n p, f (n + 1) p = S n (f n p) p)
    (hrec : ∀ n p, monotone (fun g => S n g p)) (hfuel : ∀ g p, monotone (fun n => S n g p))
    (hpar : ∀ n g, monotone (fun p => S n g p)) :
    ∀ n m p p', n ≤ m → p ⊑ p' → f n p ⊑ f m p' := by
  intro n
  induction n with
  | zero => intro m p p' _ _; exact h0 _ _
  | succ n ih =>
    intro m p p' hm hp
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hs n p, hs m p']
    refine PartialOrder.rel_trans (hrec n p _ _ (ih m p p' (by omega) hp)) ?_
    refine PartialOrder.rel_trans (hfuel _ p n m (by show n ≤ m; omega)) ?_
    exact hpar m _ p p' hp

/-- Monotone functions into a pi type, applied to fixed arguments (for composing lemmas). -/
theorem monotone_app2 {γ A B : Sort _} {X : Sort _} [PartialOrder γ] [PartialOrder X]
    {F : γ → A → B → X} (hF : monotone F) (a : A) (b : B) : monotone (fun x => F x a b) :=
  fun x y h => hF x y h a b

/-- Bottom of a pi type of results (pointwise bottom). -/
theorem pi_bot_le {ε : Type} [FuelBot ε] {A : Sort _} {β : A → Type}
    (g : (a : A) → Except ε (β a)) : (fun _ => .error FuelBot.bot) ⊑ g :=
  fun a => except_bot_le (g a)

/-- Pointwise order on functions, as an introduction rule. -/
theorem pi_le {A : Sort _} {β : A → Sort _} [∀ a, PartialOrder (β a)] {f g : (a : A) → β a}
    (h : ∀ a, f a ⊑ g a) : f ⊑ g := h

end Geas.Spec

/-- Introduce the arguments of a pointwise order goal `f ⊑ g` between functions. -/
macro "pi_intro" : tactic => `(tactic| repeat (apply Geas.Spec.pi_le; intro _))

open Lean.Order in
/-- Solve a `monotone` goal of the spec completely (Lean's `monotonicity` is a single step). -/
macro "mono" : tactic =>
  `(tactic| (repeat' monotonicity))
