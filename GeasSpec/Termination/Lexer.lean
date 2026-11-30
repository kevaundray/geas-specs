import GeasSpec.Spec

/-!
# Termination bounds (fuel sufficient for a non-`.fuel` result)

Front end (lexer, parser, loader, expansion). Fuel bounds the *depth* of recursion, so these
bounds are polynomial in the input size.
-/

namespace Geas.Spec

theorem Lex.span_snd_length (p : Nat → Bool) :
    ∀ (cs : List GChar), (Lex.span p cs).2.length ≤ cs.length := by
  intro cs
  induction cs with
  | nil => simp [Lex.span]
  | cons c cs ih =>
    simp only [Lex.span]
    split
    · simp only [List.length_cons]; omega
    · simp

theorem Lex.lexString_go_noFuel : ∀ (n : Nat) (cs acc : List GChar), cs.length < n →
    Lex.lexString.go n cs acc ≠ .error .fuel ∧
      ∀ t rest, Lex.lexString.go n cs acc = .ok (t, rest) → rest.length ≤ cs.length := by
  intro n
  induction n with
  | zero => intro cs acc h; omega
  | succ n ih =>
    intro cs acc h
    match cs with
    | [] => simp [Lex.lexString.go]
    | [c] =>
      simp only [Lex.lexString.go]
      refine ⟨by split <;> (try split) <;> nofun, ?_⟩
      intro t rest h
      split at h <;> (try split at h) <;> (cases h; simp)
    | c :: d :: rest' =>
      simp only [Lex.lexString.go]
      have h1 := ih (d :: rest') (c :: acc) (by simp at h ⊢; omega)
      have h2 := ih rest' (d :: c :: acc) (by simp at h ⊢; omega)
      refine ⟨?_, ?_⟩
      · split
        · split
          · exact h1.1
          · exact h2.1
        · split
          · nofun
          · split
            · nofun
            · exact h1.1
      · intro t rest hr
        split at hr
        · split at hr
          · have := h1.2 t rest hr; simp at this ⊢; omega
          · have := h2.2 t rest hr; simp at this ⊢; omega
        · split at hr
          · cases hr; simp
          · split at hr
            · cases hr; simp
            · have := h1.2 t rest hr; simp at this ⊢; omega

/-- `l.length ≤ l'.length` for `l` obtained from `l'` by `Lex.span` suffixes and tails. -/
syntax "len_le" : tactic
macro_rules
  | `(tactic| len_le) => `(tactic| first
      | exact Nat.le_refl _
      | exact Nat.le_trans (Lex.span_snd_length _ _) (by len_le)
      | (simp only [List.length_cons]; omega)
      | exact Nat.le_trans (Lex.span_snd_length _ _) (by simp only [List.length_cons]; omega)
      | exact Nat.le_trans (Lex.span_snd_length _ _) (by split <;> (dsimp only; len_le)))

theorem ite_ne_of {α : Sort _} {c : Prop} [Decidable c] {a b x : α} (h1 : c → a ≠ x)
    (h2 : ¬c → b ≠ x) : (if c then a else b) ≠ x := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

theorem tail_len {α : Type} {X Y t : List α} {e : α} (h : X = e :: t) (hX : X.length ≤ Y.length) :
    t.length < Y.length := by
  subst h; simp only [List.length_cons] at hX; omega

theorem lexLoop_noFuel : ∀ (n : Nat) (cs : List GChar) (acc : List Token), cs.length < n →
    lexLoop n cs acc ≠ .error .fuel := by
  intro n
  induction n with
  | zero => intro cs acc h; omega
  | succ n ih =>
    intro cs acc h
    cases cs with
    | nil => simp [lexLoop]
    | cons c cs =>
      have hc : cs.length < n := by simp at h; omega
      have hspan := fun p => Lex.span_snd_length p cs
      have hstr := Lex.lexString_go_noFuel n cs [] hc
      unfold lexLoop
      dsimp only
      repeat' (apply ite_ne_of <;> intro _)
      all_goals (intro hf; repeat' split at hf; try dsimp only at *)
      all_goals first
        | (cases hf; done)
        | exact ih [] _ (by simp only [List.length_nil]; omega) hf
        | exact ih _ _ (Nat.lt_of_le_of_lt (by len_le) hc) hf
        | (rename_i hh; exact ih _ _ (by have := hstr.2 _ _ hh; omega) hf)
        | (rename_i hh; cases hf; exact hstr.1 hh)
        | exact ih _ _ (Nat.lt_of_lt_of_le (tail_len ‹_ = _ :: _› (by len_le)) (Nat.le_of_lt hc)) hf

theorem lex_noFuel {n : Nat} {src : Bytes} (h : (decodeChars src).length + 1 ≤ n) :
    lex n src ≠ .error .fuel :=
  lexLoop_noFuel n _ _ (by omega)

/-! ## Selector types -/

namespace Selector

/-- Measure of a selector-parser query. -/
def Q.len : Q → Nat
  | .arrays s | .composite s | .elems s | .type s => s.length

def Q.rank : Q → Nat
  | .arrays _ => 0
  | .composite _ => 1
  | .elems _ => 1
  | .type _ => 2

theorem dropWhile_len {α : Type} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.dropWhile_cons]
    split
    · simp only [List.length_cons]; omega
    · exact Nat.le_refl _

theorem parseToken_len {s rest : Bytes} {b : Bool} (h : parseToken s b = .ok rest) :
    rest.length < s.length := by
  cases s with
  | nil => simp [parseToken, err] at h
  | cons c r =>
    simp only [parseToken] at h
    split at h
    · cases h
    · cases h
      have := dropWhile_len (fun c => isAlpha c || isDigit c || (b && isIdentSym c)) r
      simp only [List.length_cons]; omega

theorem parseToken_ne_fuel (s : Bytes) (b : Bool) : parseToken s b ≠ .error .fuel := by
  unfold parseToken
  split
  · intro h; cases h
  · split <;> (intro h; cases h)

theorem bind_ne_fuel {α β : Type} {a : Res α} {k : α → Res β} (ha : a ≠ .error .fuel)
    (hk : ∀ x, a = .ok x → k x ≠ .error .fuel) : a >>= k ≠ .error .fuel := by
  cases a with
  | error e => intro h; cases h; exact ha rfl
  | ok x => exact hk x rfl

theorem require_ne_fuel (b : Bool) (m : String) : require b m ≠ .error .fuel := by
  unfold require; split <;> (intro h; cases h)

/-- A result that is not out of fuel and, if successful, returns at most `L` bytes. -/
def Good (L : Nat) (r : Res Bytes) : Prop := r ≠ .error .fuel ∧ ∀ out, r = .ok out → out.length ≤ L

theorem Good.err {L : Nat} (m : String) : Good L (err m) :=
  ⟨(by intro h; cases h), (by intro _ h; cases h)⟩

theorem Good.ok {L : Nat} {x : Bytes} (h : x.length ≤ L) : Good L (.ok x) :=
  ⟨(by intro h; cases h), (by intro _ h'; cases h'; exact h)⟩

theorem parseToken_good {c : UInt8} {r : Bytes} (b : Bool) :
    Good r.length (parseToken (c :: r) b) :=
  ⟨parseToken_ne_fuel _ _, fun out h => by
    have := parseToken_len h; simp only [List.length_cons] at this; omega⟩

theorem Good.mono {L L' : Nat} {r : Res Bytes} (h : Good L r) (hL : L ≤ L') : Good L' r :=
  ⟨h.1, fun out ho => Nat.le_trans (h.2 out ho) hL⟩

theorem Good.bind {L L₁ : Nat} {a : Res Bytes} {k : Bytes → Res Bytes} (ha : Good L₁ a)
    (hk : ∀ x, x.length ≤ L₁ → Good L (k x)) : Good L (a >>= k) := by
  cases a with
  | error e => exact ⟨by intro h; cases h; exact ha.1 rfl, by intro _ h; cases h⟩
  | ok x => exact hk x (ha.2 x rfl)

theorem run_noFuel : ∀ (n : Nat) (q : Q), 4 * q.len + q.rank < n → Good q.len (run n q) := by
  intro n
  induction n with
  | zero => intro q h; omega
  | succ n ih =>
    intro q hq
    cases q with
    | arrays s =>
      simp only [Q.len, Q.rank] at hq ⊢
      show Good _ (step (run n) (.arrays s))
      simp only [step]
      split
      · rename_i c r
        split
        · split
          · rename_i d r' hd
            split
            · have hlen := dropWhile_len isDigit r
              rw [hd] at hlen
              simp only [List.length_cons] at hlen hq ⊢
              exact (ih (.arrays r') (by simp only [Q.len, Q.rank]; omega)).mono
                (by simp only [Q.len]; omega)
            · exact Good.err _
          · exact Good.err _
        · exact Good.ok (Nat.le_refl _)
      · exact Good.ok (Nat.le_refl _)
    | composite s =>
      simp only [Q.len, Q.rank] at hq ⊢
      show Good _ (step (run n) (.composite s))
      simp only [step]
      split
      · rename_i c r
        split
        · exact Good.err _
        · simp only [List.length_cons] at hq ⊢
          refine Good.bind (L₁ := r.length) ((ih (.type r) (by simp only [Q.len, Q.rank]; omega)))
            fun x hx => ?_
          refine Good.bind (L₁ := x.length) ((ih (.elems x) (by simp only [Q.len, Q.rank]; omega)))
            fun y hy => ?_
          split
          · split
            · exact Good.err _
            · split
              · rename_i d e r'' _ _
                exact Good.ok (by split <;> simp only [List.length_cons] at hy ⊢ <;> omega)
              · exact Good.ok (by simp only [List.length_cons] at hy ⊢; omega)
          · exact Good.err _
      · exact Good.err _
    | elems s =>
      simp only [Q.len, Q.rank] at hq ⊢
      show Good _ (step (run n) (.elems s))
      simp only [step]
      split
      · rename_i c r
        split
        · exact Good.ok (Nat.le_refl _)
        · simp only [List.length_cons] at hq ⊢
          refine Good.bind (L₁ := r.length) ((ih (.type r) (by simp only [Q.len, Q.rank]; omega)))
            fun x hx => ?_
          exact (ih (.elems x) (by simp only [Q.len, Q.rank]; omega)).mono
            (by simp only [Q.len]; omega)
      · exact Good.ok (Nat.zero_le _)
    | type s =>
      simp only [Q.len, Q.rank] at hq ⊢
      show Good _ (step (run n) (.type s))
      simp only [step]
      split
      · exact Good.err _
      · rename_i c r
        split
        · exact ih (.composite (c :: r)) (by simp only [Q.len, Q.rank] at hq ⊢; omega)
        · refine Good.bind (L₁ := r.length) (parseToken_good false) fun x hx => ?_
          exact (ih (.arrays x) (by simp only [Q.len, Q.rank, List.length_cons] at hq ⊢; omega)).mono
            (by simp only [Q.len, List.length_cons]; omega)

/-- **`selector()` terminates**: `4 |t| + 4` fuel suffices for `Selector.check`. -/
theorem check_noFuel {n : Nat} {t : Bytes} (h : 4 * t.length + 4 ≤ n) :
    check n t ≠ .error .fuel := by
  unfold check
  refine bind_ne_fuel (parseToken_ne_fuel _ _) fun rest hp => ?_
  have hl := parseToken_len hp
  have hc := (run_noFuel n (.composite rest) (by simp only [Q.len, Q.rank]; omega)).1
  dsimp only
  split
  · split
    · exact bind_ne_fuel (by intro h; cases h) fun _ _ => require_ne_fuel _ _
    · exact bind_ne_fuel hc fun _ _ => require_ne_fuel _ _
  · exact bind_ne_fuel hc fun _ _ => require_ne_fuel _ _

end Selector

end Geas.Spec
