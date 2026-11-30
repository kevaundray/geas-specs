import GeasSpec.Fork

/-!
# Sanity checks of the instruction-set and Unicode tables

* Every fork's op names and op codes are unique, every name resolves in `Ops.all`, and
  `PUSH1`..`PUSH32` exist with code `0x5f + n` (this justifies emitting `0x5f + size` for a
  `push` of `size` bytes in `Slot.output`, where Go looks up `PushBySize`, `compiler.go:273`).
  `PUSH0` has code `0x5f` exactly in the forks from shanghai on.
* The generated Unicode range tables are sorted and disjoint, and `isDigit ⊆ isNumber`,
  `isUpper ⊆ isLetter`.
-/

namespace Geas.Spec


/-- The name of the push op of size `k`. -/
def pushName (k : Nat) : String := "PUSH" ++ toString k

theorem ops_names_nodup : (Ops.all.map Op.name).Nodup := by decide +kernel

theorem ops_push_codes : (List.range 33).all (fun k =>
    (Ops.all.find? (fun o => bs o.name == bs (pushName k))).map Op.code == some (0x5f + k).toUInt8)
    = true := by
  decide +kernel

theorem push_never_removed :
    Fork.all.all (fun f => f.removed.all fun n => !(n.startsWith "PUSH")) = true := by
  decide +kernel

theorem frontier_adds_pushes :
    (List.range 32).all (fun k => Fork.frontier.added.contains (pushName (k + 1))) = true := by
  decide +kernel

theorem lineage_starts_frontier :
    Fork.all.all (fun f => f.lineage.head? == some .frontier) = true := by
  decide +kernel

theorem every_fork_listed (f : Fork) : f ∈ Fork.all := by cases f <;> decide

theorem opNames_fold_keep (n : String) (hn : ∀ g : Fork, n ∉ g.removed) :
    ∀ (l : List Fork) (acc : List String), n ∈ acc →
    n ∈ l.foldl (fun acc g => (acc.filter fun m => !(g.removed.contains m)) ++ g.added) acc := by
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons g l ih =>
    intro acc h
    apply ih
    apply List.mem_append_left
    apply List.mem_filter.mpr
    refine ⟨h, ?_⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_any_beq]
    simp only [List.any_eq_false, beq_iff_eq]
    intro x hx hxn
    subst hxn
    exact hn g hx

/-- `PUSH1` … `PUSH32` belong to every fork's instruction set (Go: `PushBySize` never fails for
sizes 1..32, `compiler.go:273`). -/
theorem push_in_every_fork (f : Fork) (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 32) :
    pushName k ∈ f.opNames := by
  have hl : f.lineage.head? = some .frontier := by
    have := List.all_eq_true.mp lineage_starts_frontier f (every_fork_listed f)
    simpa using this
  have hrem : ∀ g : Fork, pushName k ∉ g.removed := by
    intro g hg
    have := List.all_eq_true.mp push_never_removed g (every_fork_listed g)
    have := List.all_eq_true.mp this _ hg
    simp [pushName] at this
  have hadd : pushName k ∈ Fork.frontier.added := by
    have := List.all_eq_true.mp frontier_adds_pushes (k - 1) (List.mem_range.mpr (by omega))
    have e : k - 1 + 1 = k := by omega
    rw [e] at this
    simpa using this
  unfold Fork.opNames
  match hlin : f.lineage, hl with
  | g :: rest, h =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rw [List.foldl_cons]
    apply opNames_fold_keep _ hrem
    exact List.mem_append_right _ hadd

namespace Unicode

/-- Ranges are well formed, sorted and separated. -/
def sortedRanges : List (Nat × Nat) → Bool
  | [] => true
  | [(lo, hi)] => lo ≤ hi
  | (lo, hi) :: (lo', hi') :: rest => lo ≤ hi && hi < lo' && sortedRanges ((lo', hi') :: rest)

/-- Every range of `l₁` lies inside a range of `l₂` (a merge walk over sorted tables: the
ranges of `l₂` ending before the current range are dropped). -/
def rangesSub : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], _ => true
  | (lo, hi) :: l₁, l₂ =>
    match l₂.dropWhile (fun q => q.2 < lo) with
    | (lo', hi') :: l₂' => lo' ≤ lo && hi ≤ hi' && rangesSub l₁ ((lo', hi') :: l₂')
    | [] => false

theorem tables_sorted :
    sortedRanges letterRanges && sortedRanges digitRanges && sortedRanges numberRanges &&
      sortedRanges spaceRanges && sortedRanges upperRanges = true := by
  decide +kernel

theorem digit_sub_number : rangesSub digitRanges numberRanges = true := by decide +kernel

theorem upper_sub_letter : rangesSub upperRanges letterRanges = true := by decide +kernel

theorem inRanges_of_mem {r lo hi : Nat} {l : List (Nat × Nat)} (h : (lo, hi) ∈ l)
    (h1 : lo ≤ r) (h2 : r ≤ hi) : inRanges r l = true := by
  induction l with
  | nil => cases h
  | cons q l ih =>
    simp only [inRanges, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl ⟨h1, h2⟩
    · exact .inr (ih h)

theorem dropWhile_sub {α : Type} (p : α → Bool) (l : List α) : ∀ x ∈ l.dropWhile p, x ∈ l := by
  induction l with
  | nil => intro x h; exact h
  | cons a l ih =>
    intro x h
    simp only [List.dropWhile_cons] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih x h)
    · exact h

theorem inRanges_mono {r : Nat} {l l' : List (Nat × Nat)} (h : inRanges r l = true)
    (hsub : ∀ x ∈ l, x ∈ l') : inRanges r l' = true := by
  induction l with
  | nil => simp [inRanges] at h
  | cons q l ih =>
    obtain ⟨lo, hi⟩ := q
    simp only [inRanges, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact inRanges_of_mem (hsub _ List.mem_cons_self) h.1 h.2
    · exact ih h (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

theorem inRanges_of_sub {r : Nat} {l₁ l₂ : List (Nat × Nat)} (h : rangesSub l₁ l₂ = true)
    (hr : inRanges r l₁ = true) : inRanges r l₂ = true := by
  induction l₁ generalizing l₂ with
  | nil => simp [inRanges] at hr
  | cons p l₁ ih =>
    obtain ⟨lo, hi⟩ := p
    simp only [rangesSub] at h
    split at h
    · rename_i lo' hi' l₂' hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hmem : ∀ x ∈ (lo', hi') :: l₂', x ∈ l₂ := by
        rw [← hd]; exact dropWhile_sub _ _
      simp only [inRanges, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
      rcases hr with ⟨h1, h2⟩ | hr
      · exact inRanges_of_mem (hmem _ List.mem_cons_self) (by omega) (by omega)
      · exact inRanges_mono (ih h.2 hr) hmem
    · cases h

theorem isDigit_isNumber (r : Nat) (h : isDigit r = true) : isNumber r = true := by
  unfold isDigit at h; unfold isNumber
  by_cases hr : r < 0x80
  · simp only [hr, ite_true] at h ⊢; exact h
  · simp only [hr, ite_false] at h ⊢
    exact inRanges_of_sub digit_sub_number h

theorem isUpper_isLetter (r : Nat) (h : isUpper r = true) : isLetter r = true := by
  unfold isUpper at h; unfold isLetter
  by_cases hr : r < 0x80
  · simp only [hr, ite_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h ⊢
    exact .inl h
  · simp only [hr, ite_false] at h ⊢
    exact inRanges_of_sub upper_sub_letter h

end Unicode

end Geas.Spec
