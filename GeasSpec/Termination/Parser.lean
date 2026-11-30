import GeasSpec.Termination.Lexer
import GeasSpec.ParserMono

/-!
# Termination of the parser

The 19 mutually recursive parser functions consume tokens; `[]` behaves as an endless stream
of `eof` tokens (`Parse.next`). The measure of a call is `4 * w + rank`, where `w` counts the
non-`eof` tokens of the remaining stream (including the current token for `expr`, `arith`,
`primary`) and `rank ∈ [0, 3]` orders the calls that consume nothing (e.g. `callArgs → expr`).
Every recursive call has a smaller measure, so fuel `4 * w + 2` suffices for `statements`.
The induction carries, for every function, a bound on the length of the returned stream.
-/

namespace Geas.Spec.Parse

/-! ## The token measure -/

/-- Number of non-`eof` tokens. -/
def w : Toks → Nat
  | [] => 0
  | t :: ts => (if t.ty = .eof then 0 else 1) + w ts

theorem w_cons_of {t : Token} {ts : Toks} (h : t.ty ≠ .eof) : w (t :: ts) = w ts + 1 := by
  simp only [w, h, ite_false]; omega

theorem w_le_cons (t : Token) (ts : Toks) : w ts ≤ w (t :: ts) := by
  simp only [w]; omega

theorem next_eq (ts : Toks) : ∃ t ts', next ts = (t, ts') := ⟨_, _, rfl⟩

theorem w_next {ts : Toks} {t : Token} {ts' : Toks} (h : next ts = (t, ts')) :
    w (t :: ts') = w ts := by
  cases ts with
  | nil => cases h; rfl
  | cons a l => cases h; rfl

theorem w_next_le {ts : Toks} {t : Token} {ts' : Toks} (h : next ts = (t, ts')) :
    w ts' ≤ w ts := by
  rw [← w_next h]; exact w_le_cons _ _

theorem w_next_lt {ts : Toks} {t : Token} {ts' : Toks} (h : next ts = (t, ts'))
    (ht : t.ty ≠ .eof) : w ts' + 1 = w ts := by
  rw [← w_next h, w_cons_of ht]

theorem w_nx (ts : Toks) : w ((next ts).1 :: (next ts).2) = w ts := w_next rfl

theorem w_nx_le (ts : Toks) : w (next ts).2 ≤ w ts := w_next_le rfl

theorem w_nx_lt {ts : Toks} (h : (next ts).1.ty ≠ .eof) : w (next ts).2 + 1 = w ts :=
  w_next_lt rfl h

theorem ne_eof {t : Token} {c : TokTy} (h : t.ty = c) (hc : c ≠ .eof := by decide) :
    t.ty ≠ .eof := by
  rw [h]; exact hc

theorem ne_eof_beq {t : Token} {c : TokTy} (h : (t.ty == c) = true) (hc : c ≠ .eof := by decide) :
    t.ty ≠ .eof := by
  rw [beq_iff_eq] at h; rw [h]; exact hc

/-! ## Results that are not out of fuel -/

/-- `r` is not out of fuel and every successful result satisfies `P`. -/
def G {β : Type} (r : Res β) (P : β → Prop) : Prop :=
  r ≠ .error .fuel ∧ ∀ x, r = .ok x → P x

theorem G.ok {β : Type} {P : β → Prop} {x : β} (h : P x) : G (.ok x) P :=
  ⟨(by intro h; cases h), fun _ h' => by cases h'; exact h⟩

theorem G.pure {β : Type} {P : β → Prop} {x : β} (h : P x) : G (pure x : Res β) P := G.ok h

theorem G.err {β : Type} {P : β → Prop} (m : String) : G (err m : Res β) P :=
  ⟨(by intro h; cases h), fun _ h => by cases h⟩

theorem G.mono {β : Type} {P Q : β → Prop} {r : Res β} (h : G r P) (hPQ : ∀ x, P x → Q x) :
    G r Q :=
  ⟨h.1, fun x hx => hPQ x (h.2 x hx)⟩

theorem G.bind {β γ : Type} {P : β → Prop} {Q : γ → Prop} {a : Res β} {k : β → Res γ}
    (ha : G a P) (hk : ∀ x, P x → G (k x) Q) : G (a >>= k) Q := by
  cases a with
  | error e => exact ⟨(by intro h; cases h; exact ha.1 rfl), (by intro _ h; cases h)⟩
  | ok x => exact hk x (ha.2 x rfl)

theorem G.of_ne {β : Type} {r : Res β} (h : r ≠ .error .fuel) : G r (fun _ => True) :=
  ⟨h, fun _ _ => trivial⟩

/-! ## Non-recursive helpers never run out of fuel -/

theorem parseNumberLiteral_ne_fuel (text : Bytes) : parseNumberLiteral text ≠ .error .fuel := by
  unfold parseNumberLiteral
  repeat' split
  all_goals first
    | (intro h; cases h; done)
    | (generalize parseDecDigits _ = o; cases o <;> (intro h; cases h))

theorem pcLabel_ne_fuel (text : Bytes) : pcLabel text ≠ .error .fuel := by
  unfold pcLabel
  repeat' split
  all_goals (intro h; cases h)

theorem map_ne_fuel {α β : Type} {f : α → β} {r : Res α} (h : r ≠ .error .fuel) :
    f <$> r ≠ .error .fuel := by
  cases r with
  | error e => intro h'; apply h; cases h'; rfl
  | ok x => intro h'; cases h'

theorem stringText_go_ne_fuel : ∀ (n : Nat) (l : List Nat), l.length < n →
    stringText.go l ≠ .error .fuel
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, l, h => by
    have ih := fun l (hl : l.length < n) => stringText_go_ne_fuel n l hl
    unfold stringText.go
    repeat' split
    all_goals first
      | (intro h; cases h; done)
      | (exact map_ne_fuel (ih _ (by simp only [List.length_cons] at *; omega)))

theorem stringText_ne_fuel (s : Bytes) : stringText s ≠ .error .fuel :=
  stringText_go_ne_fuel _ _ (Nat.lt_succ_self _)

/-! ## The operator test of `arith` -/

/-- The operator accepted by `arith` at the current token (copy of its `opAndToks`). -/
def opToks (tok : Token) (minPrec : Nat) (ts : Toks) : Option (ArithOp × Toks) :=
  match tok.ty with
  | .arith =>
    match arithOpOf tok with
    | some op => if op.prec < minPrec then none else some (op, ts)
    | none => none
  | .instMacroIdent =>
    if ArithOp.mod.prec < minPrec then none
    else some (.mod, ⟨.ident, tok.text⟩ :: ts)
  | _ => none

theorem arith_eq (n : Nat) (left : Expr) (tok : Token) (minPrec : Nat) (ts : Toks) :
    arith (n + 1) left tok minPrec ts =
      (match opToks tok minPrec ts with
      | none => .ok (left, tok :: ts)
      | some (op, ts) =>
        let (rt, ts) := next ts
        if rt.isOneOf [.comma, .closeParen, .closeBrace, .lineEnd, .eof] then
          err "expected right operand in arithmetic expression"
        else do
          let (right, ts) ← primary n rt ts
          let (right, ts) ← arithInner n right op.prec ts
          let (t, ts) := next ts
          arith n (.binary op left right) t minPrec ts) := by
  rw [arith.eq_2]; rfl

theorem opToks_w {tok : Token} {minPrec : Nat} {ts : Toks} {op : ArithOp} {ts' : Toks}
    (h : opToks tok minPrec ts = some (op, ts')) : w ts' ≤ w (tok :: ts) := by
  unfold opToks at h
  split at h
  · split at h
    · split at h
      · cases h
      · cases h; exact w_le_cons _ _
    · cases h
  · rename_i hty
    split at h
    · cases h
    · cases h
      rw [w_cons_of (ne_eof hty), w_cons_of (t := ⟨.ident, tok.text⟩) (by intro h; cases h)]
      exact Nat.le_refl _
  · cases h

/-! ## The induction -/

/-- Postcondition of `arith`: the stream does not grow, and shrinks if an operator was
accepted. -/
def ArithPost (tok : Token) (minPrec : Nat) (ts : Toks) (r : Expr × Toks) : Prop :=
  w r.2 ≤ w (tok :: ts) ∧ (opToks tok minPrec ts ≠ none → w r.2 < w (tok :: ts))

/-- Postcondition of `statement`: the stream does not grow, and shrinks for a statement. -/
def StmtPost (ts : Toks) (r : StmtRes × Toks) : Prop :=
  w r.2 ≤ w ts ∧ ∀ s, r.1 = .stmt s → w r.2 < w ts

/-- All parser functions at fuel `n` terminate on calls of measure below `n`. -/
structure Ok (n : Nat) : Prop where
  expr : ∀ tok ts, 4 * w (tok :: ts) + 1 < n →
    G (Parse.expr n tok ts) (fun r => w r.2 < w (tok :: ts))
  arith : ∀ left tok minPrec ts, 4 * w (tok :: ts) + 1 < n →
    G (Parse.arith n left tok minPrec ts) (ArithPost tok minPrec ts)
  arithInner : ∀ right curPrec ts, 4 * w ts + 2 < n →
    G (Parse.arithInner n right curPrec ts) (fun r => w r.2 ≤ w ts)
  primary : ∀ tok ts, 4 * w (tok :: ts) < n →
    G (Parse.primary n tok ts) (fun r => w r.2 < w (tok :: ts))
  closeParen : ∀ ts, 4 * w ts < n → G (Parse.closeParen n ts) (fun r => w r ≤ w ts)
  callArgs : ∀ acc ts, 4 * w ts + 2 < n → G (Parse.callArgs n acc ts) (fun r => w r.2 ≤ w ts)
  listEnd : ∀ ts, 4 * w ts < n → G (Parse.listEnd n ts) (fun r => w r.2 < w ts)
  paramList : ∀ acc ts, 4 * w ts < n → G (Parse.paramList n acc ts) (fun r => w r.2 ≤ w ts)
  statement : ∀ top ts, 4 * w ts < n → G (Parse.statement n top ts) (StmtPost ts)
  statements : ∀ top acc ts, 4 * w ts + 1 < n →
    G (Parse.statements n top acc ts) (fun r => w r.2 ≤ w ts)
  directive : ∀ top tok ts, 4 * w ts + 3 < n →
    G (Parse.directive n top tok ts) (fun r => w r.2 ≤ w ts)
  bytesDir : ∀ label ts, 4 * w ts + 2 < n →
    G (Parse.bytesDir n label ts) (fun r => w r.2 ≤ w ts)
  macroDef : ∀ ts, 4 * w ts < n → G (Parse.macroDef n ts) (fun r => w r.2 ≤ w ts)
  exprMacroDef : ∀ name params ts, 4 * w ts + 2 < n →
    G (Parse.exprMacroDef n name params ts) (fun r => w r.2 ≤ w ts)
  instrMacroDef : ∀ name params ts, 4 * w ts < n →
    G (Parse.instrMacroDef n name params ts) (fun r => w r.2 ≤ w ts)
  skipBlankLines : ∀ ts, 4 * w ts < n → G (Parse.skipBlankLines n ts) (fun r => w r ≤ w ts)
  opcode : ∀ tok ts, 4 * w ts + 2 < n → G (Parse.opcode n tok ts) (fun r => w r.2 ≤ w ts)
  immediates : ∀ acc ts, 4 * w ts < n → G (Parse.immediates n acc ts) (fun r => w r.2 ≤ w ts)
  macroCall : ∀ tok ts, 4 * w ts < n → G (Parse.macroCall n tok ts) (fun r => w r.2 ≤ w ts)

theorem endOfLine_G (st : Option Stmt) (ts : Toks) :
    G (statement.endOfLine st ts) (fun r => w r.2 ≤ w ts) := by
  unfold statement.endOfLine
  dsimp only
  have := w_nx_le ts
  split
  · exact G.ok this
  · exact G.ok this
  · exact G.ok (Nat.le_refl _)

section Steps

variable {n : Nat} (ih : Ok n)
include ih

theorem expr_step (tok : Token) (ts : Toks) (hf : 4 * w (tok :: ts) + 1 < n + 1) :
    G (expr (n + 1) tok ts) (fun r => w r.2 < w (tok :: ts)) := by
  rw [expr.eq_2]
  refine G.bind (ih.primary tok ts (by omega)) fun x h1 => ?_
  obtain ⟨left, ts1⟩ := x
  dsimp only at h1 ⊢
  obtain ⟨t, ts2, hn⟩ := next_eq ts1
  rw [hn]; dsimp only
  have := w_next hn
  exact (ih.arith left t 0 ts2 (by omega)).mono fun r hr => by have := hr.1; omega

theorem arith_step (left : Expr) (tok : Token) (minPrec : Nat) (ts : Toks)
    (hf : 4 * w (tok :: ts) + 1 < n + 1) :
    G (arith (n + 1) left tok minPrec ts) (ArithPost tok minPrec ts) := by
  rw [arith_eq]
  cases hop : opToks tok minPrec ts with
  | none => exact G.ok ⟨Nat.le_refl _, fun h => absurd hop h⟩
  | some p =>
    obtain ⟨op, ts'⟩ := p
    have hw := opToks_w hop
    dsimp only
    obtain ⟨rt, ts2, hn⟩ := next_eq ts'
    rw [hn]; dsimp only
    have hw2 := w_next hn
    split
    · exact G.err _
    · refine G.bind (ih.primary rt ts2 (by omega)) fun x h1 => ?_
      obtain ⟨right, ts3⟩ := x
      dsimp only at h1 ⊢
      refine G.bind (ih.arithInner right op.prec ts3 (by omega)) fun x h2 => ?_
      obtain ⟨right2, ts4⟩ := x
      dsimp only at h2 ⊢
      obtain ⟨t, ts5, hn5⟩ := next_eq ts4
      rw [hn5]; dsimp only
      have := w_next hn5
      exact (ih.arith _ t minPrec ts5 (by omega)).mono fun r hr => by
        have := hr.1; exact ⟨by omega, fun _ => by omega⟩


theorem arithInner_step (right : Expr) (curPrec : Nat) (ts : Toks)
    (hf : 4 * w ts + 2 < n + 1) :
    G (arithInner (n + 1) right curPrec ts) (fun r => w r.2 ≤ w ts) := by
  rw [arithInner.eq_2]
  obtain ⟨t, ts', hn⟩ := next_eq ts; rw [hn]; dsimp only
  have hw := w_next hn
  split
  · rename_i hty
    split
    · rename_i op hop
      split
      · exact G.ok (Nat.le_refl _)
      · rename_i hp
        have hs : opToks t (curPrec + 1) ts' = some (op, ts') := by
          unfold opToks; rw [hty]; dsimp only; rw [hop]; dsimp only
          split
          · omega
          · rfl
        refine G.bind (ih.arith right t (curPrec + 1) ts' (by omega)) fun x hx => ?_
        have := hx.2 (by rw [hs]; nofun)
        exact (ih.arithInner x.1 curPrec x.2 (by omega)).mono fun r hr => by omega
    · exact G.ok (Nat.le_refl _)
  · rename_i hty
    split
    · exact G.ok (Nat.le_refl _)
    · rename_i hp
      have hs : opToks t (curPrec + 1) ts' = some (.mod, ⟨.ident, t.text⟩ :: ts') := by
        unfold opToks; rw [hty]; dsimp only
        split
        · omega
        · rfl
      refine G.bind (ih.arith right t (curPrec + 1) ts' (by omega)) fun x hx => ?_
      have := hx.2 (by rw [hs]; nofun)
      exact (ih.arithInner x.1 curPrec x.2 (by omega)).mono fun r hr => by omega
  · exact G.ok (Nat.le_refl _)

theorem primary_step (tok : Token) (ts : Toks) (hf : 4 * w (tok :: ts) < n + 1) :
    G (primary (n + 1) tok ts) (fun r => w r.2 < w (tok :: ts)) := by
  rw [primary.eq_2]
  have ident : tok.ty ≠ .eof → G (match next ts with
      | (t, ts') =>
        if (t.ty == TokTy.openParen) = true then do
          let __x ← callArgs n [] ts'
          match __x with
            | (args, ts) => Except.ok (Expr.call tok.text (tok.ty == TokTy.dottedIdent) args, ts)
        else Except.ok (Expr.call tok.text (tok.ty == TokTy.dottedIdent) [], ts))
      (fun r => w r.2 < w (tok :: ts)) := fun hne => by
    have hw := w_cons_of (ts := ts) hne
    obtain ⟨t, ts', hn⟩ := next_eq ts; rw [hn]; dsimp only
    split
    · rename_i hp
      have := w_next_lt hn (ne_eof_beq hp)
      exact G.bind (ih.callArgs [] ts' (by omega)) fun x hx => G.ok (by dsimp only; omega)
    · exact G.ok (by dsimp only; omega)
  split
  all_goals rename_i hty
  · exact ident (ne_eof hty)
  · exact ident (ne_eof hty)
  · exact G.ok (by dsimp only; rw [w_cons_of (ne_eof hty)]; omega)
  · exact G.ok (by dsimp only; rw [w_cons_of (ne_eof hty)]; omega)
  · exact G.ok (by dsimp only; rw [w_cons_of (ne_eof hty)]; omega)
  · exact G.bind (G.of_ne (parseNumberLiteral_ne_fuel _)) fun x _ =>
      G.ok (by dsimp only; rw [w_cons_of (ne_eof hty)]; omega)
  · exact G.bind (G.of_ne (stringText_ne_fuel _)) fun x _ =>
      G.ok (by dsimp only; rw [w_cons_of (ne_eof hty)]; omega)
  · have hw := w_cons_of (ts := ts) (ne_eof hty)
    split
    · obtain ⟨t, ts', hn⟩ := next_eq ts; rw [hn]; dsimp only
      have := w_next hn
      exact G.bind (ih.primary t ts' (by omega)) fun x hx => G.ok (by dsimp only; omega)
    · exact G.err _
  · have hw := w_cons_of (ts := ts) (ne_eof hty)
    obtain ⟨t, ts', hn⟩ := next_eq ts; rw [hn]; dsimp only
    have := w_next hn
    split
    · exact G.err _
    · refine G.bind (ih.expr t ts' (by omega)) fun x hx => ?_
      exact G.bind (ih.closeParen x.2 (by omega)) fun y hy => G.ok (by dsimp only; omega)
  · exact G.err _

theorem closeParen_step (ts : Toks) (hf : 4 * w ts < n + 1) :
    G (closeParen (n + 1) ts) (fun r => w r ≤ w ts) := by
  rw [closeParen.eq_2]
  obtain ⟨t, ts', hn⟩ := next_eq ts; rw [hn]; dsimp only
  have := w_next_le hn
  split
  · exact G.ok this
  all_goals rename_i hty
  · have := w_next_lt hn (ne_eof hty)
    exact (ih.closeParen ts' (by omega)).mono fun r hr => by omega
  · have := w_next_lt hn (ne_eof hty)
    exact (ih.closeParen ts' (by omega)).mono fun r hr => by omega
  · exact G.err _

theorem callArgs_step (acc : List Expr) (ts : Toks) (hf : 4 * w ts + 2 < n + 1) :
    G (callArgs (n + 1) acc ts) (fun r => w r.2 ≤ w ts) := by
  rw [callArgs.eq_2]
  obtain ⟨t, ts', hn⟩ := next_eq ts; rw [hn]; dsimp only
  have h1 := w_next_le hn
  have h2 := w_next hn
  split
  · exact G.ok h1
  · refine G.bind (ih.expr t ts' (by omega)) fun x hx => ?_
    refine G.bind (ih.listEnd x.2 (by omega)) fun y hy => ?_
    split
    · exact G.ok (by dsimp only; omega)
    · exact (ih.callArgs _ y.2 (by omega)).mono fun r hr => by omega

theorem listEnd_step (ts : Toks) (hf : 4 * w ts < n + 1) :
    G (listEnd (n + 1) ts) (fun r => w r.2 < w ts) := by
  rw [listEnd.eq_2]
  obtain ⟨t, ts', hn⟩ := next_eq ts; rw [hn]; dsimp only
  split
  all_goals rename_i hty
  · exact G.ok (by have := w_next_lt hn (ne_eof hty); dsimp only; omega)
  · have := w_next_lt hn (ne_eof hty)
    exact (ih.listEnd ts' (by omega)).mono fun r hr => by omega
  · have := w_next_lt hn (ne_eof hty)
    exact (ih.listEnd ts' (by omega)).mono fun r hr => by omega
  · exact G.ok (by have := w_next_lt hn (ne_eof hty); dsimp only; omega)
  · exact G.err _

theorem paramList_step (acc : List Bytes) (ts : Toks) (hf : 4 * w ts < n + 1) :
    G (paramList (n + 1) acc ts) (fun r => w r.2 ≤ w ts) := by
  rw [paramList.eq_2]
  obtain ⟨t, ts', hn⟩ := next_eq ts; rw [hn]; dsimp only
  have := w_next_le hn
  split
  all_goals rename_i hty
  · exact G.ok (by dsimp only; omega)
  · have := w_next_lt hn (ne_eof hty)
    refine G.bind (ih.listEnd ts' (by omega)) fun y hy => ?_
    split
    · exact G.ok (by dsimp only; omega)
    · exact (ih.paramList _ y.2 (by omega)).mono fun r hr => by omega
  · exact G.err _

theorem statement_step (top : Bool) (ts : Toks) (hf : 4 * w ts < n + 1) :
    G (statement (n + 1) top ts) (StmtPost ts) := by
  rw [statement.eq_2]
  obtain ⟨t, ts', hn⟩ := next_eq ts; rw [hn]; dsimp only
  have h1 := w_next_le hn
  have eol : ∀ st ts'', w ts'' < w ts →
      G (statement.endOfLine st ts'') (StmtPost ts) := fun st ts'' h =>
    (endOfLine_G st ts'').mono fun r hr => ⟨by omega, fun _ _ => by omega⟩
  split
  all_goals rename_i hty
  · split
    · exact G.err _
    · exact G.ok ⟨h1, fun _ h => by cases h⟩
  · split
    · exact G.err _
    · exact G.ok ⟨h1, fun _ h => by cases h⟩
  · have := w_next_lt hn (ne_eof hty)
    exact (ih.statement top ts' (by omega)).mono fun r hr =>
      ⟨by have := hr.1; omega, fun _ _ => by have := hr.1; omega⟩
  · have := w_next_lt hn (ne_eof hty)
    exact (ih.statement top ts' (by omega)).mono fun r hr =>
      ⟨by have := hr.1; omega, fun _ _ => by have := hr.1; omega⟩
  · exact eol _ _ (by have := w_next_lt hn (ne_eof hty); omega)
  · exact eol _ _ (by have := w_next_lt hn (ne_eof hty); omega)
  · exact eol _ _ (by have := w_next_lt hn (ne_eof hty); omega)
  · exact G.bind (G.of_ne (pcLabel_ne_fuel _)) fun _ _ =>
      eol _ _ (by have := w_next_lt hn (ne_eof hty); omega)
  · have := w_next_lt hn (ne_eof hty)
    refine G.bind (ih.directive top t ts' (by omega)) fun x hx => ?_
    split
    · exact G.ok ⟨by dsimp only; omega, fun _ _ => by dsimp only; omega⟩
    · exact eol _ _ (by omega)
  · have := w_next_lt hn (ne_eof hty)
    exact G.bind (ih.opcode t ts' (by omega)) fun x hx => eol _ _ (by omega)
  · have := w_next_lt hn (ne_eof hty)
    exact G.bind (ih.macroCall t ts' (by omega)) fun x hx => eol _ _ (by omega)
  · exact G.err _

theorem statements_step (top : Bool) (acc : List Stmt) (ts : Toks) (hf : 4 * w ts + 1 < n + 1) :
    G (statements (n + 1) top acc ts) (fun r => w r.2 ≤ w ts) := by
  rw [statements.eq_2]
  refine G.bind (ih.statement top ts (by omega)) fun x hx => ?_
  obtain ⟨r, ts'⟩ := x
  dsimp only at hx ⊢
  split
  · exact G.ok hx.1
  · have := hx.2 _ rfl; dsimp only at this hx
    exact (ih.statements top acc ts' (by omega)).mono fun r hr => by omega
  · have := hx.2 _ rfl; dsimp only at this hx
    exact (ih.statements top _ ts' (by omega)).mono fun r hr => by omega

theorem directive_step (top : Bool) (tok : Token) (ts : Toks) (hf : 4 * w ts + 3 < n + 1) :
    G (directive (n + 1) top tok ts) (fun r => w r.2 ≤ w ts) := by
  rw [directive.eq_2]
  dsimp only
  have h1 := w_nx_le ts
  have h2 := w_nx_le (next ts).2
  repeat' split
  all_goals first
    | exact G.err _
    | exact G.ok (by dsimp only; omega)
    | exact ih.macroDef ts (by omega)
    | exact ih.bytesDir none ts (by omega)

theorem bytesDir_step (label : Option Bytes) (ts : Toks) (hf : 4 * w ts + 2 < n + 1) :
    G (bytesDir (n + 1) label ts) (fun r => w r.2 ≤ w ts) := by
  rw [bytesDir.eq_2]
  obtain ⟨t, ts', hn⟩ := next_eq ts; rw [hn]; dsimp only
  have := w_next hn
  split
  · exact G.err _
  · exact G.err _
  · rename_i hty
    have := w_next_lt hn (ne_eof hty)
    split
    · exact G.err _
    · exact (ih.bytesDir _ ts' (by omega)).mono fun r hr => by omega
  · exact G.bind (ih.expr t ts' (by omega)) fun x hx => G.ok (by dsimp only; omega)

theorem macroDef_step (ts : Toks) (hf : 4 * w ts < n + 1) :
    G (macroDef (n + 1) ts) (fun r => w r.2 ≤ w ts) := by
  rw [macroDef.eq_2]
  obtain ⟨t, ts', hn⟩ := next_eq ts; rw [hn]; dsimp only
  split
  all_goals rename_i hty
  · exact G.err _
  · have := w_next_lt hn (ne_eof hty)
    exact (ih.instrMacroDef _ none ts' (by omega)).mono fun r hr => by omega
  · have := w_next_lt hn (ne_eof hty)
    exact (ih.exprMacroDef _ none ts' (by omega)).mono fun r hr => by omega
  · exact G.err _

theorem exprMacroDef_step (name : Bytes) (params : Option (List Bytes)) (ts : Toks)
    (hf : 4 * w ts + 2 < n + 1) :
    G (exprMacroDef (n + 1) name params ts) (fun r => w r.2 ≤ w ts) := by
  rw [exprMacroDef.eq_2]
  obtain ⟨t, ts', hn⟩ := next_eq ts; rw [hn]; dsimp only
  have h0 := w_next hn
  split
  all_goals rename_i hty
  · exact G.err _
  · exact G.err _
  · exact G.err _
  · exact G.err _
  · have := w_next_lt hn (ne_eof hty)
    split
    · exact G.bind (ih.expr t ts' (by omega)) fun x hx => G.ok (by dsimp only; omega)
    · refine G.bind (ih.paramList [] ts' (by omega)) fun x hx => ?_
      exact (ih.exprMacroDef _ _ x.2 (by omega)).mono fun r hr => by omega
  · have := w_next_lt hn (ne_eof hty)
    have := w_nx ts'
    exact G.bind (ih.expr _ _ (by omega)) fun x hx => G.ok (by dsimp only; omega)
  · exact G.bind (ih.expr t ts' (by omega)) fun x hx => G.ok (by dsimp only; omega)

theorem instrMacroDef_step (name : Bytes) (params : Option (List Bytes)) (ts : Toks)
    (hf : 4 * w ts < n + 1) :
    G (instrMacroDef (n + 1) name params ts) (fun r => w r.2 ≤ w ts) := by
  rw [instrMacroDef.eq_2]
  obtain ⟨t, ts', hn⟩ := next_eq ts; rw [hn]; dsimp only
  split
  all_goals rename_i hty
  · exact G.err _
  · exact G.err _
  · exact G.err _
  · have := w_next_lt hn (ne_eof hty)
    refine G.bind (ih.skipBlankLines ts' (by omega)) fun x hx => ?_
    exact G.bind (ih.statements false [] x (by omega)) fun y hy => G.ok (by dsimp only; omega)
  · have := w_next_lt hn (ne_eof hty)
    split
    · refine G.bind (ih.paramList [] ts' (by omega)) fun x hx => ?_
      exact (ih.instrMacroDef _ _ x.2 (by omega)).mono fun r hr => by omega
    · exact (ih.instrMacroDef _ _ ts' (by omega)).mono fun r hr => by omega
  · exact G.err _

theorem skipBlankLines_step (ts : Toks) (hf : 4 * w ts < n + 1) :
    G (skipBlankLines (n + 1) ts) (fun r => w r ≤ w ts) := by
  rw [skipBlankLines.eq_2]
  obtain ⟨t, ts', hn⟩ := next_eq ts; rw [hn]; dsimp only
  have := w_next_le hn
  split
  all_goals rename_i hty
  · have := w_next_lt hn (ne_eof hty)
    exact (ih.skipBlankLines ts' (by omega)).mono fun r hr => by omega
  · have := w_next_lt hn (ne_eof hty)
    exact (ih.skipBlankLines ts' (by omega)).mono fun r hr => by omega
  · exact G.ok this
  · exact G.ok (Nat.le_refl _)

theorem opcode_step (tok : Token) (ts : Toks) (hf : 4 * w ts + 2 < n + 1) :
    G (opcode (n + 1) tok ts) (fun r => w r.2 ≤ w ts) := by
  rw [opcode.eq_2]
  obtain ⟨t, ts', hn⟩ := next_eq ts; rw [hn]; dsimp only
  have h0 := w_next hn
  split
  · rename_i hty
    have := w_next_lt hn (ne_eof_beq hty)
    refine G.bind (ih.immediates [] ts' (by omega)) fun x hx => ?_
    have := w_nx x.2
    simp only [pure_bind]
    split
    · exact G.ok (by dsimp only; omega)
    · exact G.bind (ih.expr _ _ (by omega)) fun z hz => G.ok (by dsimp only; omega)
  · simp only [pure_bind]
    split
    · exact G.ok (by dsimp only; omega)
    · exact G.bind (ih.expr _ _ (by omega)) fun z hz => G.ok (by dsimp only; omega)

theorem immediates_step (acc : List Nat) (ts : Toks) (hf : 4 * w ts < n + 1) :
    G (immediates (n + 1) acc ts) (fun r => w r.2 ≤ w ts) := by
  rw [immediates.eq_2]
  obtain ⟨t, ts', hn⟩ := next_eq ts; rw [hn]; dsimp only
  have h0 := w_next_le hn
  have h1 := w_nx_le ts'
  repeat' split
  all_goals first
    | exact G.err _
    | refine G.bind (G.of_ne (parseNumberLiteral_ne_fuel _)) fun v _ => ?_
    | skip
  all_goals (try simp only [pure_bind])
  all_goals (repeat' split)
  all_goals first
    | exact G.err _
    | exact G.ok (by dsimp only; omega)
    | (have := w_nx_lt (ts := ts') (ne_eof ‹(next ts').fst.ty = .comma›)
       exact (ih.immediates _ _ (by omega)).mono fun r hr => by omega)

theorem macroCall_step (tok : Token) (ts : Toks) (hf : 4 * w ts < n + 1) :
    G (macroCall (n + 1) tok ts) (fun r => w r.2 ≤ w ts) := by
  rw [macroCall.eq_2]
  obtain ⟨t, ts', hn⟩ := next_eq ts; rw [hn]; dsimp only
  split
  all_goals rename_i hty
  · exact G.ok (Nat.le_refl _)
  · exact G.ok (Nat.le_refl _)
  · exact G.ok (Nat.le_refl _)
  · have := w_next_lt hn (ne_eof hty)
    exact G.bind (ih.callArgs [] ts' (by omega)) fun x hx => G.ok (by dsimp only; omega)
  · exact G.err _

end Steps

theorem ok_zero : Ok 0 := by
  constructor <;> (intros; omega)

theorem ok_succ {n : Nat} (ih : Ok n) : Ok (n + 1) :=
  ⟨expr_step ih, arith_step ih, arithInner_step ih, primary_step ih, closeParen_step ih,
    callArgs_step ih, listEnd_step ih, paramList_step ih, statement_step ih, statements_step ih,
    directive_step ih, bytesDir_step ih, macroDef_step ih, exprMacroDef_step ih,
    instrMacroDef_step ih, skipBlankLines_step ih, opcode_step ih, immediates_step ih,
    macroCall_step ih⟩

theorem ok_all : ∀ n, Ok n
  | 0 => ok_zero
  | n + 1 => ok_succ (ok_all n)

theorem w_le_length : ∀ ts : Toks, w ts ≤ ts.length
  | [] => Nat.le_refl _
  | t :: ts => by have := w_le_length ts; simp only [w, List.length_cons]; split <;> omega

/-- `statements` terminates with fuel `4 * |ts| + 2`. -/
theorem statements_noFuel {n : Nat} {ts : Toks} (top : Bool) (acc : List Stmt)
    (h : 4 * ts.length + 2 ≤ n) : statements n top acc ts ≠ .error .fuel :=
  ((ok_all n).statements top acc ts (by have := w_le_length ts; omega)).1

end Geas.Spec.Parse

namespace Geas.Spec

open Lean.Order

theorem parseDocument_noFuel {n : Nat} {toks : List Token} (h : 4 * toks.length + 2 ≤ n) :
    parseDocument n toks ≠ .error .fuel := by
  unfold parseDocument
  exact Selector.bind_ne_fuel (Parse.statements_noFuel true [] h) fun _ _ => by
    intro h; cases h

/-- **The parser terminates**: some fuel makes `parseSource` produce a result other than
`.fuel` (and by `parseSource_mono` every larger fuel gives the same result). -/
theorem parseSource_eventually (src : Bytes) :
    ∃ N, ∀ n ≥ N, parseSource n src ≠ .error .fuel := by
  have hne : lex ((decodeChars src).length + 1) src ≠ .error .fuel := lex_noFuel (Nat.le_refl _)
  have hlex : ∀ n, (decodeChars src).length + 1 ≤ n →
      lex n src = lex ((decodeChars src).length + 1) src := fun n hn =>
    (except_eq_of_le (lex_mono src _ n hn) hne).symm
  cases hl : lex ((decodeChars src).length + 1) src with
  | error e =>
    refine ⟨(decodeChars src).length + 1, fun n hn => ?_⟩
    unfold parseSource
    rw [hlex n hn, hl]
    intro h; cases h; exact hne hl
  | ok toks =>
    refine ⟨max ((decodeChars src).length + 1) (4 * toks.length + 2), fun n hn => ?_⟩
    unfold parseSource
    rw [hlex n (by omega), hl]
    exact parseDocument_noFuel (by omega)

end Geas.Spec

