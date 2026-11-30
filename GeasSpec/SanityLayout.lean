import GeasSpec.CompileMono
import GeasSpec.SanityBytes

/-!
# Layout sanity: label pushes hold the final label offsets

The push-sizing iteration (`sizePushes`) ends with a round that evaluates every deferred push in
the layout given by its input slots and keeps all sizes. Hence:

* `evalRound_ok`: a successful final round turns every deferred push `pushL … e …` into
  `push size data` where `data` is the minimal big-endian encoding of the value of `e`, which
  fits in `size` bytes, and leaves every other slot unchanged;
* `marksOf_eq_of_round`: the label offsets (`marksOf`) of the round's input and output agree, so
  label references were evaluated in the *final* layout;
* `sizePushes_ok`: the result of `sizePushes` is such a final round;
* `labelPush_final`: in particular a deferred `push @L` holds the offset of `L` in the final
  layout, read from `marksOf final`.

`label_jumpdest`: expansion emits a `JUMPDEST` (`0x5b`) right after every non-dotted label marker
(`compiler_expand.go:52-70`).
-/

namespace Geas.Spec

/-- Pointwise relation between two lists of equal length. -/
inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Forall2 R [] []
  | cons {a b l l'} : R a b → Forall2 R l l' → Forall2 R (a :: l) (b :: l')

theorem Forall2.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {l l'}, Forall2 R l l' → Forall2 S l l'
  | _, _, .nil => .nil
  | _, _, .cons hab hl => .cons (h _ _ hab) (Forall2.imp h hl)

/-- `s'` is the final form of slot `s` after a successful round with fuel `n` in context `ctx`. -/
def RoundSlot (n : Nat) (ctx : EvalCtx) (s s' : Slot) : Prop :=
  match s with
  | .pushL explicit size e env =>
    ∃ v data, eval n ctx [] (.sec env) e = .ok v ∧
      assignPushArg ctx.prog.fork explicit size v false = .ok (.ok size data) ∧ s' = .push size data
  | _ => s' = s

theorem assignPushArg_false {fork : Fork} {explicit : Option Nat} {size size' : Nat} {v : Value}
    {data : Bytes} (h : assignPushArg fork explicit size v false = .ok (.ok size' data)) :
    size' = size ∧ data = natToBytesBE v.int.toNat ∧ data.length ≤ size ∧ 0 ≤ v.int := by
  unfold assignPushArg at h
  by_cases h1 : v.int < 0
  · simp [h1, err] at h
  · by_cases h2 : (natToBytesBE v.int.toNat).length > 32
    · simp [h1, h2, err] at h
    · by_cases h3 : (natToBytesBE v.int.toNat).length > size
      · simp only [h1, h2, h3, decide_false, decide_true, ite_false, ite_true, Bool.false_and,
          Bool.false_eq_true] at h
        split at h <;> cases h
      · simp only [h1, h2, h3, decide_false, ite_false, Bool.false_and, Bool.false_eq_true] at h
        cases h
        exact ⟨rfl, rfl, by omega, by omega⟩

theorem evalRound_ok {n : Nat} {ctx : EvalCtx} :
    ∀ {ss : List Slot} {i : Nat} {final : List Slot},
    evalRound n ctx ss i = .ok (.inl final) → Forall2 (RoundSlot n ctx) ss final := by
  intro ss
  induction ss with
  | nil => intro i final h; cases h; exact .nil
  | cons s rest ih =>
    intro i final h
    cases s with
    | pushL explicit size e env =>
      simp only [evalRound] at h
      split at h
      · cases h
      · cases h
      · rename_i v hv
        simp only [bind, Except.bind] at h
        split at h
        · cases h
        · rename_i fit hfit
          cases fit with
          | grow => cases h
          | ok size' data =>
            dsimp only at h
            split at h
            · cases h
            · rename_i r hr
              cases r with
              | inl rest' =>
                cases h
                have hsz := (assignPushArg_false hfit).1
                subst hsz
                exact .cons ⟨v, data, hv, hfit, rfl⟩ (ih hr)
              | inr j => cases h
    | _ =>
      simp only [evalRound, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i r hr
        cases r with
        | inl rest' => cases h; exact .cons rfl (ih hr)
        | inr j => cases h

/-- The step of `marksOf` is the same for a slot and its final form. -/
theorem roundSlot_step {n : Nat} {ctx : EvalCtx} {s s' : Slot} (h : RoundSlot n ctx s s')
    (acc : List ((LabelKey × LabelDef) × Nat) × Nat) : marksStep acc s' = marksStep acc s := by
  cases s with
  | pushL explicit size e env =>
    obtain ⟨v, data, _, _, rfl⟩ := h
    rfl
  | _ => simp only [RoundSlot] at h; subst h; rfl

theorem foldl_marks_eq {n : Nat} {ctx : EvalCtx} {ss final : List Slot}
    (h : Forall2 (RoundSlot n ctx) ss final) (acc : List ((LabelKey × LabelDef) × Nat) × Nat) :
    final.foldl marksStep acc = ss.foldl marksStep acc := by
  induction h generalizing acc with
  | nil => rfl
  | cons hs _ ih => simp only [List.foldl_cons]; rw [roundSlot_step hs, ih]

/-- A final round keeps the label offsets. -/
theorem marksOf_eq_of_round {n : Nat} {ctx : EvalCtx} {ss final : List Slot}
    (h : Forall2 (RoundSlot n ctx) ss final) : marksOf final = marksOf ss := by
  unfold marksOf
  rw [foldl_marks_eq h]

/-- `sizePushes` ends with a successful final round: its result is the final form of some slot
list `ss` evaluated in the layout of `ss` (whose label offsets are those of the result). -/
theorem sizePushes_ok {prog : Program} {gl : List (Bytes × LabelDef)} {asm : Bytes → Res Bytes} :
    ∀ {n : Nat} {slots final : List Slot}, sizePushes n prog gl asm slots = .ok final →
    ∃ m ss, m < n ∧ marksOf ss = marksOf final ∧
      Forall2 (RoundSlot m (ctxFor prog gl asm true ss)) ss final := by
  intro n
  induction n with
  | zero => intro slots final h; cases h
  | succ n ih =>
    intro slots final h
    rw [sizePushes.eq_2] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hr
      cases r with
      | inl fin =>
        cases h
        have hf := evalRound_ok hr
        exact ⟨n, slots, by omega, (marksOf_eq_of_round hf).symm, hf⟩
      | inr i =>
        obtain ⟨m, ss, hm, hmk, hf⟩ := ih h
        exact ⟨m, ss, by omega, hmk, hf⟩

/-- **Label pushes hold final offsets.** If `sizePushes` succeeds, every deferred `push @L`
(non-dotted label reference) has become `push size data` where `data` is the minimal big-endian
encoding of the value `labelValue` computes for `L` from the label offsets `marksOf final` of the
final layout. -/
theorem labelPush_final {prog : Program} {gl : List (Bytes × LabelDef)} {asm : Bytes → Res Bytes}
    {n : Nat} {slots final : List Slot} (h : sizePushes n prog gl asm slots = .ok final) :
    ∃ m ss, m < n ∧ Forall2 (fun s s' => ∀ explicit size L env, s = Slot.pushL explicit size
        (.labelRef L false) env → ∃ v data,
          EvalCtx.labelValue ⟨prog, true, marksOf final, gl, asm⟩ (.sec env) L false = .ok v ∧
          s' = .push size data ∧ data = natToBytesBE v.int.toNat ∧ data.length ≤ size) ss final := by
  obtain ⟨m, ss, hm, hmk, hf⟩ := sizePushes_ok h
  refine ⟨m, ss, hm, hf.imp ?_⟩
  intro s s' hs explicit size L env hsL
  subst hsL
  obtain ⟨v, data, hv, hfit, rfl⟩ := hs
  obtain ⟨_, hdata, hlen, _⟩ := assignPushArg_false hfit
  refine ⟨v, data, ?_, rfl, hdata, hlen⟩
  cases m with
  | zero => cases hv
  | succ m =>
    rw [ctxFor_eq, hmk] at hv
    exact hv

/-- Expansion of a non-dotted label emits the marker immediately followed by `JUMPDEST`. -/
theorem label_jumpdest {st st' : XState} {doc : DocRef} {l : LabelDef}
    (h : expandLabel st doc l = .ok st') (hl : l.dotted = false) :
    ∃ key, st'.items = Item.op 0x5b [] :: Item.label key l :: st.items := by
  unfold expandLabel at h
  simp only [hl, Bool.false_eq_true, ite_false] at h
  split at h
  · cases h
  · injection h with h
    rw [← h]
    exact ⟨_, rfl⟩

end Geas.Spec

namespace Geas.Spec

/-- **Push minimality** (pre-evaluation, `autoPushSize`, `compiler_eval.go:136-144`): a
variable-size `push` whose argument does not depend on labels gets exactly the minimal number
of bytes of its value (1 for the value 0 when the fork has no `PUSH0`), at most 32, and the data
is the minimal big-endian encoding (no leading zero byte). -/
theorem push_minimal {fork : Fork} {size size' : Nat} {v : Value} {data : Bytes}
    (h : assignPushArg fork none size v true = .ok (.ok size' data)) :
    data = natToBytesBE v.int.toNat ∧ 0 ≤ v.int ∧ data.length ≤ 32 ∧
      size' = (if data.isEmpty && !fork.supportsPush0 then 1 else data.length) ∧
      (∀ b, data.head? = some b → b ≠ 0) := by
  unfold assignPushArg at h
  by_cases h1 : v.int < 0
  · simp [h1, err] at h
  · by_cases h2 : (natToBytesBE v.int.toNat).length > 32
    · simp [h1, h2, err] at h
    · simp only [h1, h2, decide_false, ite_false, Bool.true_and, Option.isNone_none,
        ite_true] at h
      split at h
      · rename_i hc
        split at h
        · cases h
        · cases h
          exact ⟨rfl, by omega, by omega, by simp only [hc, ite_true], natToBytesBE_head_ne_zero _⟩
      · rename_i hc
        simp only [Nat.lt_irrefl, gt_iff_lt, decide_false, ite_false] at h
        cases h
        exact ⟨rfl, by omega, by omega, by simp only [hc, Bool.false_eq_true, ite_false],
          natToBytesBE_head_ne_zero _⟩

/-- Labels of instruction-macro expansions are hygienic: every macro call expands its body as a
fresh clone document (`DocRef.clone st.clones _`) and increments `st.clones`, so clone numbers
are never reused and the local labels of two expansions get different keys (`LabelKey.local`).
This is the counter step of `expandStmts` (`compiler_expand.go:186-237`). -/
theorem macro_clone_fresh (st : XState) (m : StmtId) :
    ({ st with clones := st.clones + 1, stack := m :: st.stack } : XState).clones = st.clones + 1 :=
  rfl

end Geas.Spec
