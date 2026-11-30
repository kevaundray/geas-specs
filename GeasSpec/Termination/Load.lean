import GeasSpec.Termination.Parser
import GeasSpec.Termination.Ev

/-!
# Termination of the loader

`loadRun` walks the document tree: macro bodies and included documents of each document, one
level deeper (`depth + 1`). A macro body is a sub-term of a statement of its parent document,
and an include is parsed only at `depth + 1 ≤ maxIncludeDepth` (otherwise loading fails). So
`(maxIncludeDepth + 1 - depth, sizeOf d.stmts)` decreases lexicographically from a document to
each sub-document. Parsing an include terminates by `parseSource_eventually`; everything is
fuel-monotone, so the fuel bounds compose (`Ev`).
-/

namespace Geas.Spec

open Lean.Order

theorem ofOption_ne_fuel {α : Type} (m : String) (o : Option α) :
    Res.ofOption m o ≠ .error .fuel := by
  cases o <;> (intro h; cases h)

theorem processPragma_ne_fuel (prog : Program) (opt val : Bytes) (depth : Nat) :
    processPragma prog opt val depth ≠ .error .fuel := by
  unfold processPragma
  split
  · exact Selector.bind_ne_fuel (Selector.require_ne_fuel _ _) fun _ _ =>
      Selector.bind_ne_fuel (Selector.require_ne_fuel _ _) fun _ _ =>
        Selector.bind_ne_fuel (ofOption_ne_fuel _ _) fun _ _ => by intro h; cases h
  · intro h; cases h

theorem registerLabel_ne_fuel (prog : Program) (d : DocPath) (l : LabelDef) :
    prog.registerLabel d l ≠ .error .fuel := by
  unfold Program.registerLabel
  repeat' split
  all_goals (intro h; cases h)

theorem registerExpr_ne_fuel (prog : Program) (d : DocPath) (name : Bytes) (m : ExprDef) :
    prog.registerExpr d name m ≠ .error .fuel := by
  unfold Program.registerExpr
  repeat' split
  all_goals (intro h; cases h)

theorem registerInstr_ne_fuel (prog : Program) (d : DocPath) (name : Bytes) (m : InstrDef) :
    prog.registerInstr d name m ≠ .error .fuel := by
  unfold Program.registerInstr
  repeat' split
  all_goals (intro h; cases h)

theorem resolveRelative_ne_fuel (base name : Bytes) : resolveRelative base name ≠ .error .fuel := by
  unfold resolveRelative
  dsimp only
  split <;> (intro h; cases h)

theorem parseIncludeFile_ev (fs : Option FileSys) (file : Bytes) (depth : Nat) :
    Ev (fun n => parseIncludeFile n fs file depth) := by
  unfold parseIncludeFile
  refine Ev.bind_const (ofOption_ne_fuel _ _) fun fs' _ => ?_
  refine Ev.bind_const (Selector.require_ne_fuel _ _) fun _ _ => ?_
  refine Ev.bind_const (ofOption_ne_fuel _ _) fun src _ => ?_
  exact parseSource_eventually src

theorem parseIncludeFile_depth {n : Nat} {fs : Option FileSys} {file : Bytes} {depth : Nat}
    {stmts : List Stmt} (h : parseIncludeFile n fs file depth = .ok stmts) :
    depth ≤ maxIncludeDepth := by
  unfold parseIncludeFile at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, hr, _⟩ := bind_eq_ok h
  unfold require at hr
  split at hr
  · rename_i hb; exact of_decide_eq_true hb
  · cases hr

theorem loadStmts_ev (fs : Option FileSys) (d : DocInfo) (depth : Nat) :
    ∀ (stmts : List (Stmt × Nat)) (prog : Program) (macros incs : List DocInfo),
      Ev (fun n => loadStmts n fs d depth prog stmts macros incs)
  | [], prog, macros, incs => Ev.shift ⟨0, fun _ _ h => by cases h⟩
  | (st, i) :: rest, prog, macros, incs => by
    have ih := fun p m c => loadStmts_ev fs d depth rest p m c
    refine Ev.shift ?_
    show Ev (fun n => loadStmtsStep n fs d depth (loadStmts n fs d depth) prog ((st, i) :: rest)
      macros incs)
    cases st with
    | pragma opt val =>
      simp only [loadStmtsStep]
      exact Ev.bind_const (processPragma_ne_fuel _ _ _ _) fun p _ => ih p macros incs
    | labelDef name dotted =>
      simp only [loadStmtsStep]
      exact Ev.bind_const (registerLabel_ne_fuel _ _ _) fun p _ => ih p macros incs
    | exprMacroDef name params body =>
      simp only [loadStmtsStep]
      exact Ev.bind_const (registerExpr_ne_fuel _ _ _ _) fun p _ => ih p macros incs
    | instrMacroDef name params body =>
      simp only [loadStmtsStep]
      exact Ev.bind_const (registerInstr_ne_fuel _ _ _ _) fun p _ => ih p _ incs
    | bytes label value =>
      cases label with
      | none => simp only [loadStmtsStep]; exact ih prog macros incs
      | some name =>
        simp only [loadStmtsStep]
        exact Ev.bind_const (registerLabel_ne_fuel _ _ _) fun p _ =>
          Ev.bind_const (registerExpr_ne_fuel _ _ _ _) fun p' _ => ih p' macros incs
    | «include» fname =>
      simp only [loadStmtsStep]
      refine Ev.bind_const (resolveRelative_ne_fuel _ _) fun file _ => ?_
      exact Ev.bind (fun a b h => parseIncludeFile_mono fs file (depth + 1) a b h)
        (parseIncludeFile_ev fs file (depth + 1)) fun stmts _ => ih prog macros _
    | opcode => simp only [loadStmtsStep]; exact ih prog macros incs
    | pcLabel => simp only [loadStmtsStep]; exact ih prog macros incs
    | macroCall => simp only [loadStmtsStep]; exact ih prog macros incs
    | assemble => simp only [loadStmtsStep]; exact ih prog macros incs

/-- A sub-document of `d` (loaded at depth `depth + 1`) is a macro body of `d` or an include
at an admissible depth. -/
def SubOk (d : DocInfo) (depth : Nat) (e : DocInfo) : Prop :=
  (∃ name params, Stmt.instrMacroDef name params e.stmts ∈ d.stmts) ∨
    depth + 1 ≤ maxIncludeDepth

theorem loadStmts_subs (fs : Option FileSys) (d : DocInfo) (depth : Nat) :
    ∀ (n : Nat) (stmts : List (Stmt × Nat)) (prog : Program) (macros incs : List DocInfo)
      (prog' : Program) (subs : List DocInfo),
      loadStmts n fs d depth prog stmts macros incs = .ok (prog', subs) →
      (∀ e ∈ macros, SubOk d depth e) → (∀ e ∈ incs, SubOk d depth e) →
      (∀ p ∈ stmts, p.1 ∈ d.stmts) → ∀ e ∈ subs, SubOk d depth e
  | 0, _, _, _, _, _, _, h, _, _, _ => by cases h
  | n + 1, [], prog, macros, incs, prog', subs, h, hm, hi, _ => by
    change Except.ok (prog, macros.reverse ++ incs.reverse) = _ at h
    cases h
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hm e (List.mem_reverse.mp he)
    · exact hi e (List.mem_reverse.mp he)
  | n + 1, (st, i) :: rest, prog, macros, incs, prog', subs, h, hm, hi, hs => by
    have ih := loadStmts_subs fs d depth n rest
    have hs' : ∀ p ∈ rest, p.1 ∈ d.stmts := fun p hp => hs p (List.mem_cons_of_mem _ hp)
    have hst : st ∈ d.stmts := hs (st, i) List.mem_cons_self
    change loadStmtsStep n fs d depth (loadStmts n fs d depth) prog ((st, i) :: rest)
      macros incs = _ at h
    cases st with
    | pragma opt val =>
      simp only [loadStmtsStep] at h
      obtain ⟨p, _, h⟩ := bind_eq_ok h
      exact ih _ _ _ _ _ h hm hi hs'
    | labelDef name dotted =>
      simp only [loadStmtsStep] at h
      obtain ⟨p, _, h⟩ := bind_eq_ok h
      exact ih _ _ _ _ _ h hm hi hs'
    | exprMacroDef name params body =>
      simp only [loadStmtsStep] at h
      obtain ⟨p, _, h⟩ := bind_eq_ok h
      exact ih _ _ _ _ _ h hm hi hs'
    | instrMacroDef name params body =>
      simp only [loadStmtsStep] at h
      obtain ⟨p, _, h⟩ := bind_eq_ok h
      refine ih _ _ _ _ _ h ?_ hi hs'
      intro e he
      rcases List.mem_cons.mp he with he | he
      · subst he; exact .inl ⟨name, params, hst⟩
      · exact hm e he
    | bytes label value =>
      cases label with
      | none =>
        simp only [loadStmtsStep] at h
        exact ih _ _ _ _ _ h hm hi hs'
      | some name =>
        simp only [loadStmtsStep] at h
        obtain ⟨p, _, h⟩ := bind_eq_ok h
        obtain ⟨p', _, h⟩ := bind_eq_ok h
        exact ih _ _ _ _ _ h hm hi hs'
    | «include» fname =>
      simp only [loadStmtsStep] at h
      obtain ⟨file, _, h⟩ := bind_eq_ok h
      obtain ⟨stmts, hp, h⟩ := bind_eq_ok h
      have hd := parseIncludeFile_depth hp
      refine ih _ _ _ _ _ h hm ?_ hs'
      intro e he
      rcases List.mem_cons.mp he with he | he
      · exact .inr hd
      · exact hi e he
    | opcode => simp only [loadStmtsStep] at h; exact ih _ _ _ _ _ h hm hi hs'
    | pcLabel => simp only [loadStmtsStep] at h; exact ih _ _ _ _ _ h hm hi hs'
    | macroCall => simp only [loadStmtsStep] at h; exact ih _ _ _ _ _ h hm hi hs'
    | assemble => simp only [loadStmtsStep] at h; exact ih _ _ _ _ _ h hm hi hs'

theorem loadRun_q_mono (fs : Option FileSys) (q : LoadQ) : monotone (fun n => loadRun n fs q) :=
  fun a b h => loadRun_mono a b h fs q

theorem subs_ev (fs : Option FileSys) :
    ∀ (ds : List DocInfo) (depth : Nat) (prog : Program),
      (∀ e ∈ ds, ∀ p, Ev (fun n => loadRun n fs (.doc p e depth))) →
      Ev (fun n => loadRun n fs (.subs prog ds depth))
  | [], _, _, _ => Ev.shift ⟨0, fun _ _ h => by cases h⟩
  | e :: ds, depth, prog, h => Ev.shift (by
      show Ev (fun n => loadStep n fs (loadRun n fs) (.subs prog (e :: ds) depth))
      simp only [loadStep]
      exact Ev.bind (loadRun_q_mono fs _) (h e List.mem_cons_self prog) fun p _ =>
        subs_ev fs ds depth p fun e' he' => h e' (List.mem_cons_of_mem _ he'))

theorem doc_ev_step (fs : Option FileSys) (prog : Program) (d : DocInfo) (depth : Nat)
    (hsub : ∀ e, SubOk d depth e → ∀ p, Ev (fun n => loadRun n fs (.doc p e (depth + 1)))) :
    Ev (fun n => loadRun n fs (.doc prog d depth)) := Ev.shift (by
  show Ev (fun n => loadStep n fs (loadRun n fs) (.doc prog d depth))
  simp only [loadStep]
  refine Ev.bind (fun a b h => loadStmts_mono a b h fs d depth _ _ _ _)
    (loadStmts_ev fs d depth _ _ _ _) fun x ⟨m, hm⟩ => ?_
  obtain ⟨prog2, subs⟩ := x
  exact subs_ev fs subs (depth + 1) prog2 fun e he p =>
    hsub e (loadStmts_subs fs d depth m _ _ _ _ _ _ hm (fun _ h => nomatch h)
      (fun _ h => nomatch h) (fun _ hp => List.fst_mem_of_mem_zipIdx hp) e he) p)

theorem doc_ev (fs : Option FileSys) : ∀ (k : Nat) (prog : Program) (d : DocInfo) (depth : Nat),
    maxIncludeDepth + 1 - depth ≤ k → Ev (fun n => loadRun n fs (.doc prog d depth)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    intro prog d depth hk
    suffices H : ∀ s (prog' : Program) (d' : DocInfo) (depth' : Nat),
        maxIncludeDepth + 1 - depth' ≤ k → sizeOf d'.stmts = s →
        Ev (fun n => loadRun n fs (.doc prog' d' depth')) from H _ prog d depth hk rfl
    intro s
    induction s using Nat.strongRecOn with
    | ind s ihs =>
      intro prog' d' depth' hk' hs
      apply doc_ev_step
      intro e he p
      rcases he with ⟨name, params, hm⟩ | hinc
      · have h1 := List.sizeOf_lt_of_mem hm
        rw [Stmt.instrMacroDef.sizeOf_spec] at h1
        exact ihs _ (by omega) p e (depth' + 1) (by omega) rfl
      · exact ihk (maxIncludeDepth + 1 - (depth' + 1)) (by unfold maxIncludeDepth at *; omega)
          p e (depth' + 1) (Nat.le_refl _)

/-- **The loader terminates**: from some fuel on, `loadProgram` does not run out of fuel (and
by `loadProgram_mono` its result no longer changes). -/
theorem loadProgram_eventually (fs : Option FileSys) (file : Bytes) (stmts : List Stmt)
    (fork : Fork) : ∃ N, ∀ n ≥ N, loadProgram n fs file stmts fork ≠ .error .fuel :=
  doc_ev fs _ _ _ 0 (Nat.le_refl _)

end Geas.Spec
