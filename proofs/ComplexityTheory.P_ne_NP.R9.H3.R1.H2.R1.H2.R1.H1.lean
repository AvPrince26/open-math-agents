import OMAReductions.R_ComplexityTheory_P_ne_NP_R9_H3_R1_H2_R1_H2_R1


section TM2Comp

open Turing StateTransition

private def stmtPushCount {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushCount q
  | .peek _ _ q => stmtPushCount q
  | .pop _ _ q => stmtPushCount q
  | .load _ q => stmtPushCount q
  | .branch _ q₁ q₂ => max (stmtPushCount q₁) (stmtPushCount q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k₀ : K) :
    ((TM2.stepAux q v S).stk k₀).length ≤ (S k₀).length + stmtPushCount q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, stmtPushCount]
    have h := ih v (Function.update S k (f v :: S k))
    have hu : (Function.update S k (f v :: S k) k₀).length ≤ (S k₀).length + 1 := by
      by_cases hk : k₀ = k
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    omega
  | peek k f q ih =>
    simp only [TM2.stepAux, stmtPushCount]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, stmtPushCount]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have hu : (Function.update S k (S k).tail k₀).length ≤ (S k₀).length := by
      by_cases hk : k₀ = k
      · subst hk; simp [List.length_tail]
      · simp [Function.update_of_ne hk]
    omega
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushCount]
    exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushCount]
    cases f v with
    | false =>
      simp only [cond_false]
      have h := ih₂ v S
      have : stmtPushCount q₂ ≤ max (stmtPushCount q₁) (stmtPushCount q₂) := le_max_right _ _
      omega
    | true =>
      simp only [cond_true]
      have h := ih₁ v S
      have : stmtPushCount q₁ ≤ max (stmtPushCount q₁) (stmtPushCount q₂) := le_max_left _ _
      omega
  | goto f => simp [TM2.stepAux, stmtPushCount]
  | halt => simp [TM2.stepAux, stmtPushCount]

private def tmPushBound (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtPushCount (tm.m l)

private lemma evalsTo_stk_length_le (tm : FinTM2) (k₀ : tm.K) :
    ∀ (n : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[n] (some c) = some c' →
      (c'.stk k₀).length ≤ (c.stk k₀).length + n * tmPushBound tm := by
  letI := tm.ΛFin
  letI := tm.kDecidableEq
  intro n
  induction n with
  | zero =>
    intro c c' h
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    simp
  | succ n ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c) = some c' at h
    cases hc : c.l with
    | none =>
      have hnone : tm.step c = none := by
        cases c; simp only at hc; subst hc; rfl
      rw [hnone] at h
      have : ∀ m : ℕ, (flip bind tm.step)^[m] none = none := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm]; rfl
      rw [this] at h
      cases h
    | some l =>
      have hstep : tm.step c = some (TM2.stepAux (tm.m l) c.var c.stk) := by
        cases c; simp only at hc; subst hc; rfl
      rw [hstep] at h
      have h1 := ih (TM2.stepAux (tm.m l) c.var c.stk) c' h
      have h2 := stepAux_stk_length_le (tm.m l) c.var c.stk k₀
      have hB : stmtPushCount (tm.m l) ≤ tmPushBound tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushCount (tm.m l)) (Finset.mem_univ l)
      have : (n + 1) * tmPushBound tm = n * tmPushBound tm + tmPushBound tm := by ring
      omega

private lemma eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private abbrev KComp (tm1 tm2 : FinTM2) : Type :=
  Option ({k : tm1.K // k ≠ tm1.k₁} ⊕ {k : tm2.K // k ≠ tm2.k₀})

private instance instDecidableEqKComp (tm1 tm2 : FinTM2) : DecidableEq (KComp tm1 tm2) := by
  letI := tm1.kDecidableEq
  letI := tm2.kDecidableEq
  infer_instance

private instance instFintypeKComp (tm1 tm2 : FinTM2) : Fintype (KComp tm1 tm2) := by
  letI := tm1.kDecidableEq
  letI := tm2.kDecidableEq
  letI := tm1.kFin
  letI := tm2.kFin
  infer_instance

private def ΓComp (tm1 tm2 : FinTM2) (βΓ : Type) : KComp tm1 tm2 → Type
  | none => βΓ
  | some (Sum.inl ⟨k, _⟩) => tm1.Γ k
  | some (Sum.inr ⟨k, _⟩) => tm2.Γ k

private def emb1 (tm1 tm2 : FinTM2) (k : tm1.K) : KComp tm1 tm2 :=
  @dite _ (k = tm1.k₁) (tm1.kDecidableEq k tm1.k₁)
    (fun _ => none) (fun h => some (Sum.inl ⟨k, h⟩))

private def emb2 (tm1 tm2 : FinTM2) (k : tm2.K) : KComp tm1 tm2 :=
  @dite _ (k = tm2.k₀) (tm2.kDecidableEq k tm2.k₀)
    (fun _ => none) (fun h => some (Sum.inr ⟨k, h⟩))

private def α1 {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h1 : TM2ComputableInPolyTime eα eβ f) (tm2 : FinTM2) (k : h1.tm.K) :
    h1.tm.Γ k ≃ ΓComp h1.tm tm2 βΓ (emb1 h1.tm tm2 k) :=
  @dite _ (k = h1.tm.k₁) (h1.tm.kDecidableEq k h1.tm.k₁)
    (fun hk => by
      subst hk
      have h : emb1 h1.tm tm2 h1.tm.k₁ = none := by
        letI := h1.tm.kDecidableEq; simp [emb1]
      rw [h]; exact h1.outputAlphabet)
    (fun hk => by
      have h : emb1 h1.tm tm2 k = some (Sum.inl ⟨k, hk⟩) := by
        letI := h1.tm.kDecidableEq; simp [emb1, hk]
      rw [h]; exact Equiv.refl _)

private def α2 {β γ βΓ γΓ : Type} {eβ : β → List βΓ} {eγ : γ → List γΓ} {g : β → γ}
    (tm1 : FinTM2) (h2 : TM2ComputableInPolyTime eβ eγ g) (k : h2.tm.K) :
    h2.tm.Γ k ≃ ΓComp tm1 h2.tm βΓ (emb2 tm1 h2.tm k) :=
  @dite _ (k = h2.tm.k₀) (h2.tm.kDecidableEq k h2.tm.k₀)
    (fun hk => by
      subst hk
      have h : emb2 tm1 h2.tm h2.tm.k₀ = none := by
        letI := h2.tm.kDecidableEq; simp [emb2]
      rw [h]; exact h2.inputAlphabet)
    (fun hk => by
      have h : emb2 tm1 h2.tm k = some (Sum.inr ⟨k, hk⟩) := by
        letI := h2.tm.kDecidableEq; simp [emb2, hk]
      rw [h]; exact Equiv.refl _)

private def liftStk1 {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h1 : TM2ComputableInPolyTime eα eβ f) (tm2 : FinTM2)
    (S : ∀ k, List (h1.tm.Γ k)) : ∀ k : KComp h1.tm tm2, List (ΓComp h1.tm tm2 βΓ k)
  | none => (S h1.tm.k₁).map h1.outputAlphabet
  | some (Sum.inl ⟨k, _⟩) => S k
  | some (Sum.inr _) => []

private def liftStk2 {β γ βΓ γΓ : Type} {eβ : β → List βΓ} {eγ : γ → List γΓ} {g : β → γ}
    (tm1 : FinTM2) (h2 : TM2ComputableInPolyTime eβ eγ g)
    (S : ∀ k, List (h2.tm.Γ k)) : ∀ k : KComp tm1 h2.tm, List (ΓComp tm1 h2.tm βΓ k)
  | none => (S h2.tm.k₀).map h2.inputAlphabet
  | some (Sum.inl _) => []
  | some (Sum.inr ⟨k, _⟩) => S k

private lemma liftStk1_emb1 {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h1 : TM2ComputableInPolyTime eα eβ f) (tm2 : FinTM2)
    (S : ∀ k, List (h1.tm.Γ k)) (k : h1.tm.K) :
    liftStk1 h1 tm2 S (emb1 h1.tm tm2 k) = (S k).map (α1 h1 tm2 k) := by
  letI := h1.tm.kDecidableEq
  by_cases hk : k = h1.tm.k₁
  · subst hk
    dsimp only [α1]
    rw [dif_pos rfl]
    generalize_proofs h
    have he : emb1 h1.tm tm2 h1.tm.k₁ = none := by dsimp only [emb1]; rw [dif_pos rfl]
    revert h; rw [he]; intro h; rfl
  · dsimp only [α1]
    rw [dif_neg hk]
    generalize_proofs h
    have he : emb1 h1.tm tm2 k = some (Sum.inl ⟨k, hk⟩) := by dsimp only [emb1]; rw [dif_neg hk]
    revert h; rw [he]; intro h
    exact (List.map_id _).symm

private lemma liftStk2_emb2 {β γ βΓ γΓ : Type} {eβ : β → List βΓ} {eγ : γ → List γΓ} {g : β → γ}
    (tm1 : FinTM2) (h2 : TM2ComputableInPolyTime eβ eγ g)
    (S : ∀ k, List (h2.tm.Γ k)) (k : h2.tm.K) :
    liftStk2 tm1 h2 S (emb2 tm1 h2.tm k) = (S k).map (α2 tm1 h2 k) := by
  letI := h2.tm.kDecidableEq
  by_cases hk : k = h2.tm.k₀
  · subst hk
    dsimp only [α2]
    rw [dif_pos rfl]
    generalize_proofs h
    have he : emb2 tm1 h2.tm h2.tm.k₀ = none := by dsimp only [emb2]; rw [dif_pos rfl]
    revert h; rw [he]; intro h; rfl
  · dsimp only [α2]
    rw [dif_neg hk]
    generalize_proofs h
    have he : emb2 tm1 h2.tm k = some (Sum.inr ⟨k, hk⟩) := by dsimp only [emb2]; rw [dif_neg hk]
    revert h; rw [he]; intro h
    exact (List.map_id _).symm

private lemma update_liftStk1 {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h1 : TM2ComputableInPolyTime eα eβ f) (tm2 : FinTM2)
    (S : ∀ k, List (h1.tm.Γ k)) (k : h1.tm.K) (l : List (h1.tm.Γ k)) :
    Function.update (liftStk1 h1 tm2 S) (emb1 h1.tm tm2 k) (l.map (α1 h1 tm2 k)) =
      liftStk1 h1 tm2 (Function.update S k l) := by
  letI := h1.tm.kDecidableEq
  letI := tm2.kDecidableEq
  funext k'
  by_cases hk : k = h1.tm.k₁
  · subst hk
    have he : emb1 h1.tm tm2 h1.tm.k₁ = none := by dsimp only [emb1]; rw [dif_pos rfl]
    dsimp only [α1]
    rw [dif_pos rfl]
    generalize_proofs h
    revert h; rw [he]; intro h
    dsimp only [ΓComp] at h
    rw [show h = rfl from rfl]
    cases k' with
    | none => simp only [liftStk1, Function.update, ↓reduceDIte]; rfl
    | some s =>
      rcases s with ⟨k', hk'⟩ | ⟨k', hk'⟩
      · simp [ΓComp, liftStk1, Function.update, hk']
      · simp [ΓComp, liftStk1, Function.update]
  · have he : emb1 h1.tm tm2 k = some (Sum.inl ⟨k, hk⟩) := by dsimp only [emb1]; rw [dif_neg hk]
    dsimp only [α1]
    rw [dif_neg hk]
    generalize_proofs h
    revert h; rw [he]; intro h
    cases k' with
    | none => simp [ΓComp, liftStk1, Function.update, Ne.symm hk]
    | some s =>
      rcases s with ⟨k', hk'⟩ | ⟨k', hk'⟩
      · by_cases heq : k' = k
        · subst heq; simp only [liftStk1, Function.update, ↓reduceDIte]; exact List.map_id _
        · have hne : (some (Sum.inl ⟨k', hk'⟩) : KComp h1.tm tm2) ≠ some (Sum.inl ⟨k, hk⟩) := by
            intro h'; cases h'; exact heq rfl
          rw [Function.update_of_ne hne]
          simp [ΓComp, liftStk1, Function.update, heq]
      · simp [ΓComp, liftStk1, Function.update]

private lemma update_liftStk2 {β γ βΓ γΓ : Type} {eβ : β → List βΓ} {eγ : γ → List γΓ} {g : β → γ}
    (tm1 : FinTM2) (h2 : TM2ComputableInPolyTime eβ eγ g)
    (S : ∀ k, List (h2.tm.Γ k)) (k : h2.tm.K) (l : List (h2.tm.Γ k)) :
    Function.update (liftStk2 tm1 h2 S) (emb2 tm1 h2.tm k) (l.map (α2 tm1 h2 k)) =
      liftStk2 tm1 h2 (Function.update S k l) := by
  letI := tm1.kDecidableEq
  letI := h2.tm.kDecidableEq
  funext k'
  by_cases hk : k = h2.tm.k₀
  · subst hk
    have he : emb2 tm1 h2.tm h2.tm.k₀ = none := by dsimp only [emb2]; rw [dif_pos rfl]
    dsimp only [α2]
    rw [dif_pos rfl]
    generalize_proofs h
    revert h; rw [he]; intro h
    dsimp only [ΓComp] at h
    rw [show h = rfl from rfl]
    cases k' with
    | none => simp only [liftStk2, Function.update, ↓reduceDIte]; rfl
    | some s =>
      rcases s with ⟨k', hk'⟩ | ⟨k', hk'⟩
      · simp [ΓComp, liftStk2, Function.update]
      · simp [ΓComp, liftStk2, Function.update, hk']
  · have he : emb2 tm1 h2.tm k = some (Sum.inr ⟨k, hk⟩) := by dsimp only [emb2]; rw [dif_neg hk]
    dsimp only [α2]
    rw [dif_neg hk]
    generalize_proofs h
    revert h; rw [he]; intro h
    cases k' with
    | none => simp [ΓComp, liftStk2, Function.update, Ne.symm hk]
    | some s =>
      rcases s with ⟨k', hk'⟩ | ⟨k', hk'⟩
      · simp [ΓComp, liftStk2, Function.update]
      · by_cases heq : k' = k
        · subst heq; simp only [liftStk2, Function.update, ↓reduceDIte]; exact List.map_id _
        · have hne : (some (Sum.inr ⟨k', hk'⟩) : KComp tm1 h2.tm) ≠ some (Sum.inr ⟨k, hk⟩) := by
            intro h'; cases h'; exact heq rfl
          rw [Function.update_of_ne hne]
          simp [ΓComp, liftStk2, Function.update, heq]

private def liftStmt1 {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h1 : TM2ComputableInPolyTime eα eβ f) (tm2 : FinTM2) :
    TM2.Stmt h1.tm.Γ h1.tm.Λ h1.tm.σ →
      TM2.Stmt (ΓComp h1.tm tm2 βΓ) (h1.tm.Λ ⊕ tm2.Λ) (h1.tm.σ × tm2.σ)
  | .push k g q => .push (emb1 h1.tm tm2 k) (fun s => α1 h1 tm2 k (g s.1)) (liftStmt1 h1 tm2 q)
  | .peek k g q => .peek (emb1 h1.tm tm2 k)
      (fun s o => (g s.1 (o.map (α1 h1 tm2 k).symm), s.2)) (liftStmt1 h1 tm2 q)
  | .pop k g q => .pop (emb1 h1.tm tm2 k)
      (fun s o => (g s.1 (o.map (α1 h1 tm2 k).symm), s.2)) (liftStmt1 h1 tm2 q)
  | .load g q => .load (fun s => (g s.1, s.2)) (liftStmt1 h1 tm2 q)
  | .branch g q₁ q₂ => .branch (fun s => g s.1) (liftStmt1 h1 tm2 q₁) (liftStmt1 h1 tm2 q₂)
  | .goto g => .goto (fun s => Sum.inl (g s.1))
  | .halt => .goto (fun _ => Sum.inr tm2.main)

private def liftStmt2 {β γ βΓ γΓ : Type} {eβ : β → List βΓ} {eγ : γ → List γΓ} {g : β → γ}
    (tm1 : FinTM2) (h2 : TM2ComputableInPolyTime eβ eγ g) :
    TM2.Stmt h2.tm.Γ h2.tm.Λ h2.tm.σ →
      TM2.Stmt (ΓComp tm1 h2.tm βΓ) (tm1.Λ ⊕ h2.tm.Λ) (tm1.σ × h2.tm.σ)
  | .push k f q => .push (emb2 tm1 h2.tm k) (fun s => α2 tm1 h2 k (f s.2)) (liftStmt2 tm1 h2 q)
  | .peek k f q => .peek (emb2 tm1 h2.tm k)
      (fun s o => (s.1, f s.2 (o.map (α2 tm1 h2 k).symm))) (liftStmt2 tm1 h2 q)
  | .pop k f q => .pop (emb2 tm1 h2.tm k)
      (fun s o => (s.1, f s.2 (o.map (α2 tm1 h2 k).symm))) (liftStmt2 tm1 h2 q)
  | .load f q => .load (fun s => (s.1, f s.2)) (liftStmt2 tm1 h2 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (liftStmt2 tm1 h2 q₁) (liftStmt2 tm1 h2 q₂)
  | .goto f => .goto (fun s => Sum.inr (f s.2))
  | .halt => .halt

private def tmComp {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f) (h2 : TM2ComputableInPolyTime eβ eγ g) : FinTM2 :=
  letI := h1.tm.kDecidableEq
  letI := h2.tm.kDecidableEq
  letI := h1.tm.kFin
  letI := h2.tm.kFin
  letI := h1.tm.ΛFin
  letI := h2.tm.ΛFin
  letI := h1.tm.σFin
  letI := h2.tm.σFin
  letI := h1.tm.Γk₀Fin
  letI : Fintype (ΓComp h1.tm h2.tm βΓ (emb1 h1.tm h2.tm h1.tm.k₀)) :=
    Fintype.ofEquiv (h1.tm.Γ h1.tm.k₀) (α1 h1 h2.tm h1.tm.k₀)
  { K := KComp h1.tm h2.tm
    k₀ := emb1 h1.tm h2.tm h1.tm.k₀
    k₁ := emb2 h1.tm h2.tm h2.tm.k₁
    Γ := ΓComp h1.tm h2.tm βΓ
    Λ := h1.tm.Λ ⊕ h2.tm.Λ
    main := Sum.inl h1.tm.main
    σ := h1.tm.σ × h2.tm.σ
    initialState := (h1.tm.initialState, h2.tm.initialState)
    m := fun
      | Sum.inl l => liftStmt1 h1 h2.tm (h1.tm.m l)
      | Sum.inr l => liftStmt2 h1.tm h2 (h2.tm.m l) }

private def liftCfg1 {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f) (h2 : TM2ComputableInPolyTime eβ eγ g)
    (c : h1.tm.Cfg) : (tmComp h1 h2).Cfg where
  l := match c.l with
    | some l => some (Sum.inl l)
    | none => some (Sum.inr h2.tm.main)
  var := (c.var, h2.tm.initialState)
  stk := liftStk1 h1 h2.tm c.stk

private def liftCfg2 {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f) (h2 : TM2ComputableInPolyTime eβ eγ g)
    (c : h2.tm.Cfg) : (tmComp h1 h2).Cfg where
  l := c.l.map Sum.inr
  var := (h1.tm.initialState, c.var)
  stk := liftStk2 h1.tm h2 c.stk

private lemma stepAux_liftStmt1 {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f) (h2 : TM2ComputableInPolyTime eβ eγ g)
    (q : TM2.Stmt h1.tm.Γ h1.tm.Λ h1.tm.σ) (v : h1.tm.σ) (S : ∀ k, List (h1.tm.Γ k)) :
    TM2.stepAux (liftStmt1 h1 h2.tm q) (v, h2.tm.initialState) (liftStk1 h1 h2.tm S) =
      liftCfg1 h1 h2 (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k fn q ih =>
    simp only [liftStmt1, TM2.stepAux]
    have hcons : α1 h1 h2.tm k (fn v) :: liftStk1 h1 h2.tm S (emb1 h1.tm h2.tm k) =
        (fn v :: S k).map (α1 h1 h2.tm k) := by
      rw [liftStk1_emb1]; rfl
    rw [hcons, update_liftStk1]
    exact ih v (Function.update S k (fn v :: S k))
  | peek k fn q ih =>
    simp only [liftStmt1, TM2.stepAux]
    rw [liftStk1_emb1, List.head?_map, Option.map_map]
    have hcomp : (α1 h1 h2.tm k).symm ∘ (α1 h1 h2.tm k) = id := by ext x; simp
    rw [hcomp, Option.map_id]
    exact ih (fn v (S k).head?) S
  | pop k fn q ih =>
    simp only [liftStmt1, TM2.stepAux]
    rw [liftStk1_emb1, List.head?_map, Option.map_map, ← List.map_tail]
    have hcomp : (α1 h1 h2.tm k).symm ∘ (α1 h1 h2.tm k) = id := by ext x; simp
    rw [hcomp, Option.map_id, update_liftStk1]
    exact ih (fn v (S k).head?) (Function.update S k (S k).tail)
  | load fn q ih =>
    simp only [liftStmt1, TM2.stepAux]
    exact ih (fn v) S
  | branch fn q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt1, TM2.stepAux]
    cases fn v <;> simp only [cond_false, cond_true]
    · exact ih₂ v S
    · exact ih₁ v S
  | goto fn => rfl
  | halt => rfl

private lemma stepAux_liftStmt2 {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f) (h2 : TM2ComputableInPolyTime eβ eγ g)
    (q : TM2.Stmt h2.tm.Γ h2.tm.Λ h2.tm.σ) (v : h2.tm.σ) (S : ∀ k, List (h2.tm.Γ k)) :
    TM2.stepAux (liftStmt2 h1.tm h2 q) (h1.tm.initialState, v) (liftStk2 h1.tm h2 S) =
      liftCfg2 h1 h2 (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k fn q ih =>
    simp only [liftStmt2, TM2.stepAux]
    have hcons : α2 h1.tm h2 k (fn v) :: liftStk2 h1.tm h2 S (emb2 h1.tm h2.tm k) =
        (fn v :: S k).map (α2 h1.tm h2 k) := by
      rw [liftStk2_emb2]; rfl
    rw [hcons, update_liftStk2]
    exact ih v (Function.update S k (fn v :: S k))
  | peek k fn q ih =>
    simp only [liftStmt2, TM2.stepAux]
    rw [liftStk2_emb2, List.head?_map, Option.map_map]
    have hcomp : (α2 h1.tm h2 k).symm ∘ (α2 h1.tm h2 k) = id := by ext x; simp
    rw [hcomp, Option.map_id]
    exact ih (fn v (S k).head?) S
  | pop k fn q ih =>
    simp only [liftStmt2, TM2.stepAux]
    rw [liftStk2_emb2, List.head?_map, Option.map_map, ← List.map_tail]
    have hcomp : (α2 h1.tm h2 k).symm ∘ (α2 h1.tm h2 k) = id := by ext x; simp
    rw [hcomp, Option.map_id, update_liftStk2]
    exact ih (fn v (S k).head?) (Function.update S k (S k).tail)
  | load fn q ih =>
    simp only [liftStmt2, TM2.stepAux]
    exact ih (fn v) S
  | branch fn q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt2, TM2.stepAux]
    cases fn v <;> simp only [cond_false, cond_true]
    · exact ih₂ v S
    · exact ih₁ v S
  | goto fn => rfl
  | halt => rfl

private lemma sim1 {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f) (h2 : TM2ComputableInPolyTime eβ eγ g)
    (n : ℕ) (c c' : h1.tm.Cfg)
    (h : (flip bind h1.tm.step)^[n] (some c) = some c') :
    (flip bind (tmComp h1 h2).step)^[n] (some (liftCfg1 h1 h2 c)) =
      some (liftCfg1 h1 h2 c') := by
  induction n generalizing c with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    exact congrArg (liftCfg1 h1 h2) h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind h1.tm.step)^[n] (h1.tm.step c) = some c' at h
    cases hc : c.l with
    | none =>
      have hnone : h1.tm.step c = none := by cases c; simp only at hc; subst hc; rfl
      rw [hnone] at h
      have : ∀ m : ℕ, (flip bind h1.tm.step)^[m] none = none := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm]; rfl
      rw [this] at h
      cases h
    | some l =>
      have hstep1 : h1.tm.step c = some (TM2.stepAux (h1.tm.m l) c.var c.stk) := by
        cases c; simp only at hc; subst hc; rfl
      have hstepC : (tmComp h1 h2).step (liftCfg1 h1 h2 c) =
          some (liftCfg1 h1 h2 (TM2.stepAux (h1.tm.m l) c.var c.stk)) := by
        cases c; simp only at hc; subst hc
        change some (TM2.stepAux (liftStmt1 h1 h2.tm (h1.tm.m l)) _ _) = _
        exact congrArg some (stepAux_liftStmt1 h1 h2 (h1.tm.m l) _ _)
      rw [hstep1] at h
      change (flip bind (tmComp h1 h2).step)^[n] ((tmComp h1 h2).step (liftCfg1 h1 h2 c)) = _
      rw [hstepC]
      exact ih _ h

private lemma sim2 {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f) (h2 : TM2ComputableInPolyTime eβ eγ g)
    (n : ℕ) (c c' : h2.tm.Cfg)
    (h : (flip bind h2.tm.step)^[n] (some c) = some c') :
    (flip bind (tmComp h1 h2).step)^[n] (some (liftCfg2 h1 h2 c)) =
      some (liftCfg2 h1 h2 c') := by
  induction n generalizing c with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    exact congrArg (liftCfg2 h1 h2) h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind h2.tm.step)^[n] (h2.tm.step c) = some c' at h
    cases hc : c.l with
    | none =>
      have hnone : h2.tm.step c = none := by cases c; simp only at hc; subst hc; rfl
      rw [hnone] at h
      have : ∀ m : ℕ, (flip bind h2.tm.step)^[m] none = none := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm]; rfl
      rw [this] at h
      cases h
    | some l =>
      have hstep2 : h2.tm.step c = some (TM2.stepAux (h2.tm.m l) c.var c.stk) := by
        cases c; simp only at hc; subst hc; rfl
      have hstepC : (tmComp h1 h2).step (liftCfg2 h1 h2 c) =
          some (liftCfg2 h1 h2 (TM2.stepAux (h2.tm.m l) c.var c.stk)) := by
        cases c; simp only at hc; subst hc
        change some (TM2.stepAux (liftStmt2 h1.tm h2 (h2.tm.m l)) _ _) = _
        exact congrArg some (stepAux_liftStmt2 h1 h2 (h2.tm.m l) _ _)
      rw [hstep2] at h
      change (flip bind (tmComp h1 h2).step)^[n] ((tmComp h1 h2).step (liftCfg2 h1 h2 c)) = _
      rw [hstepC]
      exact ih _ h

private noncomputable def tm2Comp {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f) (h2 : TM2ComputableInPolyTime eβ eγ g) :
    TM2ComputableInPolyTime eα eγ (g ∘ f) := by
  letI := h1.tm.kDecidableEq
  letI := h2.tm.kDecidableEq
  letI := h1.tm.ΛFin
  let B : ℕ := tmPushBound h1.tm
  let inEq : (tmComp h1 h2).Γ (tmComp h1 h2).k₀ ≃ αΓ :=
    (α1 h1 h2.tm h1.tm.k₀).symm.trans h1.inputAlphabet
  let outEq : (tmComp h1 h2).Γ (tmComp h1 h2).k₁ ≃ γΓ :=
    (α2 h1.tm h2 h2.tm.k₁).symm.trans h2.outputAlphabet
  refine {
    tm := tmComp h1 h2
    inputAlphabet := inEq
    outputAlphabet := outEq
    time := h2.time.comp (Polynomial.X + Polynomial.C B * h1.time) + h1.time
    outputsFun := fun a => ?_
  }
  have hev1 := h1.outputsFun a
  have hev2 := h2.outputsFun (f a)
  have hinit_upd : ∀ (tm : FinTM2) (s : List (tm.Γ tm.k₀)),
      (initList tm s).stk = @Function.update tm.K (fun k => List (tm.Γ k)) tm.kDecidableEq
        (fun _ => []) tm.k₀ s := by
    intro tm s
    funext k
    letI := tm.kDecidableEq
    by_cases h : k = tm.k₀
    · subst h; simp [initList, Function.update]
    · simp [initList, Function.update, h]
  have hhalt_upd : ∀ (tm : FinTM2) (s : List (tm.Γ tm.k₁)),
      (haltList tm s).stk = @Function.update tm.K (fun k => List (tm.Γ k)) tm.kDecidableEq
        (fun _ => []) tm.k₁ s := by
    intro tm s
    funext k
    letI := tm.kDecidableEq
    by_cases h : k = tm.k₁
    · subst h; simp [haltList, Function.update]
    · simp [haltList, Function.update, h]
  have hnil1 : liftStk1 h1 h2.tm (fun _ => []) = fun _ => [] := by
    funext k'; cases k' with
    | none => rfl
    | some s => rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
  have hnil2 : liftStk2 h1.tm h2 (fun _ => []) = fun _ => [] := by
    funext k'; cases k' with
    | none => rfl
    | some s => rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
  have hinit :
      liftCfg1 h1 h2 (initList h1.tm ((eα a).map h1.inputAlphabet.invFun)) =
        initList (tmComp h1 h2) ((eα a).map inEq.invFun) := by
    have hstk1 : liftStk1 h1 h2.tm (initList h1.tm ((eα a).map h1.inputAlphabet.invFun)).stk =
        (initList (tmComp h1 h2) ((eα a).map inEq.invFun)).stk := by
      rw [hinit_upd, hinit_upd, ← update_liftStk1, hnil1, List.map_map]
      rfl
    exact congrArg (TM2.Cfg.mk (some (Sum.inl h1.tm.main))
      (h1.tm.initialState, h2.tm.initialState)) hstk1
  have hbridge :
      liftCfg1 h1 h2 (haltList h1.tm ((eβ (f a)).map h1.outputAlphabet.invFun)) =
        liftCfg2 h1 h2 (initList h2.tm ((eβ (f a)).map h2.inputAlphabet.invFun)) := by
    have hstk_b : liftStk1 h1 h2.tm (haltList h1.tm ((eβ (f a)).map h1.outputAlphabet.invFun)).stk =
        liftStk2 h1.tm h2 (initList h2.tm ((eβ (f a)).map h2.inputAlphabet.invFun)).stk := by
      rw [hhalt_upd, hinit_upd]
      funext k'
      cases k' with
      | none =>
        simp only [liftStk1, liftStk2, Function.update_self]
        dsimp only [ΓComp]
        rw [List.map_map, List.map_map]
        have h1id : (h1.outputAlphabet : h1.tm.Γ h1.tm.k₁ → βΓ) ∘ h1.outputAlphabet.invFun = id := by
          ext x; exact h1.outputAlphabet.apply_symm_apply x
        have h2id : (h2.inputAlphabet : h2.tm.Γ h2.tm.k₀ → βΓ) ∘ h2.inputAlphabet.invFun = id := by
          ext x; exact h2.inputAlphabet.apply_symm_apply x
        rw [h1id, h2id]
      | some s =>
        rcases s with ⟨k', hk'⟩ | ⟨k', hk'⟩
        · simp only [liftStk1, liftStk2, Function.update_of_ne hk']; rfl
        · simp only [liftStk1, liftStk2, Function.update_of_ne hk']; rfl
    exact congrArg (TM2.Cfg.mk (some (Sum.inr h2.tm.main))
      (h1.tm.initialState, h2.tm.initialState)) hstk_b
  have hhalt :
      liftCfg2 h1 h2 (haltList h2.tm ((eγ (g (f a))).map h2.outputAlphabet.invFun)) =
        haltList (tmComp h1 h2) ((eγ (g (f a))).map outEq.invFun) := by
    have hstk2 : liftStk2 h1.tm h2 (haltList h2.tm ((eγ (g (f a))).map h2.outputAlphabet.invFun)).stk =
        (haltList (tmComp h1 h2) ((eγ (g (f a))).map outEq.invFun)).stk := by
      rw [hhalt_upd, hhalt_upd, ← update_liftStk2, hnil2, List.map_map]
      rfl
    exact congrArg (TM2.Cfg.mk none (h1.tm.initialState, h2.tm.initialState)) hstk2
  let hrun1 : EvalsTo (tmComp h1 h2).step
      (initList (tmComp h1 h2) ((eα a).map inEq.invFun))
      (some (liftCfg2 h1 h2 (initList h2.tm ((eβ (f a)).map h2.inputAlphabet.invFun)))) :=
    ⟨hev1.steps, by rw [← hinit, ← hbridge]; exact sim1 h1 h2 hev1.steps _ _ hev1.evals_in_steps⟩
  let hrun2 : EvalsTo (tmComp h1 h2).step
      (liftCfg2 h1 h2 (initList h2.tm ((eβ (f a)).map h2.inputAlphabet.invFun)))
      (some (haltList (tmComp h1 h2) ((eγ (g (f a))).map outEq.invFun))) :=
    ⟨hev2.steps, by rw [← hhalt]; exact sim2 h1 h2 hev2.steps _ _ hev2.evals_in_steps⟩
  have hlen_out : (eβ (f a)).length ≤ (eα a).length + B * h1.time.eval (eα a).length := by
    have hstk := evalsTo_stk_length_le h1.tm h1.tm.k₁ hev1.steps
      (initList h1.tm ((eα a).map h1.inputAlphabet.invFun))
      (haltList h1.tm ((eβ (f a)).map h1.outputAlphabet.invFun))
      hev1.evals_in_steps
    have hlhs : ((haltList h1.tm ((eβ (f a)).map h1.outputAlphabet.invFun)).stk h1.tm.k₁).length =
        (eβ (f a)).length := by
      simp [haltList]
    have hrhs : ((initList h1.tm ((eα a).map h1.inputAlphabet.invFun)).stk h1.tm.k₁).length ≤
        (eα a).length := by
      rw [hinit_upd]
      by_cases hk : h1.tm.k₁ = h1.tm.k₀
      · rw [hk, Function.update_self]; simp
      · rw [Function.update_of_ne hk]; simp
    have hsteps1 : hev1.steps * tmPushBound h1.tm ≤ B * h1.time.eval (eα a).length := by
      dsimp only [B]
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hev1.steps_le_m
    omega
  have hsteps2 : hev2.steps ≤
      (h2.time.comp (Polynomial.X + Polynomial.C B * h1.time)).eval (eα a).length := by
    have h1' : hev2.steps ≤ h2.time.eval (eβ (f a)).length := hev2.steps_le_m
    have h2' : h2.time.eval (eβ (f a)).length ≤
        h2.time.eval ((eα a).length + B * h1.time.eval (eα a).length) :=
      eval_mono_nat h2.time hlen_out
    have h3' : h2.time.eval ((eα a).length + B * h1.time.eval (eα a).length) =
        (h2.time.comp (Polynomial.X + Polynomial.C B * h1.time)).eval (eα a).length := by
      simp [Polynomial.eval_comp]
    omega
  refine ⟨EvalsTo.trans _ _ _ _ hrun1 hrun2, ?_⟩
  simp only [EvalsTo.trans, Polynomial.eval_add]
  exact Nat.add_le_add hsteps2 hev1.steps_le_m

end TM2Comp


namespace PHGuardClosure

open ComplexityTheory BitstringEncoding Turing StateTransition

-- ============================================================================
-- Section 1: Composition, output-length bound, and RunsIn helpers
-- ============================================================================

private lemma bitEncode_list_nil :
    bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private lemma bitEncode_list_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [bitEncode_list_cons, ih]; omega

private lemma bitEncode_pair_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private lemma isPolyTime_comp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (g ∘ f) := by
  obtain ⟨h1⟩ := hf
  obtain ⟨h2⟩ := hg
  exact ⟨tm2Comp h1 h2⟩

private lemma isPolyTime_output_len_bound {g : List Bool → List Bool} (hg : IsPolyTime g) :
    ∃ p : Polynomial ℕ, ∀ u : List Bool, (g u).length ≤ p.eval u.length := by
  obtain ⟨h⟩ := hg
  let B := tmPushBound h.tm
  refine ⟨Polynomial.C 3 * Polynomial.X + Polynomial.C B * h.time.comp (Polynomial.C 3 * Polynomial.X),
    fun u => ?_⟩
  have hev := h.outputsFun u
  have hinit_upd : (initList h.tm ((bitEncode u).map h.inputAlphabet.invFun)).stk =
      Function.update (fun _ => []) h.tm.k₀ ((bitEncode u).map h.inputAlphabet.invFun) := by
    funext k
    unfold initList
    by_cases hk : k = h.tm.k₀
    · subst hk; simp
    · simp [Function.update_of_ne hk, dif_neg hk]
  have hlen_out : (bitEncode (g u)).length ≤
      (bitEncode u).length + B * h.time.eval (bitEncode u).length := by
    have hstk := evalsTo_stk_length_le h.tm h.tm.k₁ hev.steps
      (initList h.tm ((bitEncode u).map h.inputAlphabet.invFun))
      (haltList h.tm ((bitEncode (g u)).map h.outputAlphabet.invFun))
      hev.evals_in_steps
    have hlhs : ((haltList h.tm ((bitEncode (g u)).map h.outputAlphabet.invFun)).stk h.tm.k₁).length =
        (bitEncode (g u)).length := by
      simp [haltList]
    have hrhs : ((initList h.tm ((bitEncode u).map h.inputAlphabet.invFun)).stk h.tm.k₁).length ≤
        (bitEncode u).length := by
      rw [hinit_upd]
      by_cases hk : h.tm.k₁ = h.tm.k₀
      · rw [hk, Function.update_self]; simp
      · rw [Function.update_of_ne hk]; simp
    have hsteps : hev.steps * tmPushBound h.tm ≤ B * h.time.eval (bitEncode u).length := by
      dsimp only [B]
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hev.steps_le_m
    omega
  have hgu : (bitEncode (g u)).length = 3 * (g u).length := bitEncode_list_length (g u)
  have hu : (bitEncode u).length = 3 * u.length := bitEncode_list_length u
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_comp]
  rw [hgu, hu] at hlen_out
  omega

private def RunsIn (tm : FinTM2) (a : tm.Cfg) (b : Option tm.Cfg) (m : ℕ) : Prop :=
  Nonempty (EvalsToInTime tm.step a b m)

private lemma runsIn_refl (tm : FinTM2) (a : tm.Cfg) : RunsIn tm a (some a) 0 :=
  ⟨EvalsToInTime.refl tm.step a⟩

private lemma runsIn_trans {tm : FinTM2} {a b : tm.Cfg} {c : Option tm.Cfg} {m₁ m₂ : ℕ}
    (h₁ : RunsIn tm a (some b) m₁) (h₂ : RunsIn tm b c m₂) :
    RunsIn tm a c (m₂ + m₁) := by
  obtain ⟨e₁⟩ := h₁; obtain ⟨e₂⟩ := h₂
  exact ⟨EvalsToInTime.trans tm.step m₁ m₂ a b c e₁ e₂⟩

private lemma runsIn_weaken {tm : FinTM2} {a : tm.Cfg} {b : Option tm.Cfg}
    {m₁ m₂ : ℕ} (h : RunsIn tm a b m₁) (hle : m₁ ≤ m₂) :
    RunsIn tm a b m₂ := by
  obtain ⟨e⟩ := h
  exact ⟨⟨e.toEvalsTo, le_trans e.steps_le_m hle⟩⟩

private lemma runsIn_one {tm : FinTM2} {a b : tm.Cfg} (hstep : tm.step a = some b) :
    RunsIn tm a (some b) 1 :=
  ⟨⟨⟨1, hstep⟩, le_rfl⟩⟩

private lemma runsIn_step {tm : FinTM2} {a b : tm.Cfg} {c : Option tm.Cfg} {m : ℕ}
    (hstep : tm.step a = some b) (hrest : RunsIn tm b c m) :
    RunsIn tm a c (m + 1) :=
  runsIn_trans (runsIn_one hstep) hrest

-- ============================================================================
-- Section 2: Pairing combinator `isPolyTime_pair`
-- ============================================================================

private abbrev PairK (tm1 tm2 : FinTM2) := Fin 4 ⊕ tm1.K ⊕ tm2.K

private abbrev pkIn {tm1 tm2 : FinTM2} : PairK tm1 tm2 := Sum.inl 0
private abbrev pkBak {tm1 tm2 : FinTM2} : PairK tm1 tm2 := Sum.inl 1
private abbrev pkOut1 {tm1 tm2 : FinTM2} : PairK tm1 tm2 := Sum.inl 2
private abbrev pkOut {tm1 tm2 : FinTM2} : PairK tm1 tm2 := Sum.inl 3

private abbrev pairΓ (tm1 tm2 : FinTM2) : PairK tm1 tm2 → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl k) => tm1.Γ k
  | Sum.inr (Sum.inr k) => tm2.Γ k

private inductive PairCtrl : Type
  | copyIn
  | revToM1
  | saveM1
  | revToM2
  | saveM2
  | emit2
  | emit1
  deriving DecidableEq

private instance : Fintype PairCtrl where
  elems := {.copyIn, .revToM1, .saveM1, .revToM2, .saveM2, .emit2, .emit1}
  complete := by intro x; cases x <;> simp

private abbrev PairΛ (tm1 tm2 : FinTM2) := PairCtrl ⊕ tm1.Λ ⊕ tm2.Λ
private abbrev Pairσ (tm1 tm2 : FinTM2) := Option Bool × tm1.σ × tm2.σ

private def liftPStmt1 {tm1 tm2 : FinTM2} :
    TM2.Stmt tm1.Γ tm1.Λ tm1.σ → TM2.Stmt (pairΓ tm1 tm2) (PairΛ tm1 tm2) (Pairσ tm1 tm2)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (liftPStmt1 q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftPStmt1 q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftPStmt1 q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (liftPStmt1 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (liftPStmt1 q₁) (liftPStmt1 q₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt => .goto (fun _ => Sum.inl .saveM1)

private def liftPStmt2 {tm1 tm2 : FinTM2} :
    TM2.Stmt tm2.Γ tm2.Λ tm2.σ → TM2.Stmt (pairΓ tm1 tm2) (PairΛ tm1 tm2) (Pairσ tm1 tm2)
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (liftPStmt2 q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (liftPStmt2 q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (liftPStmt2 q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (liftPStmt2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.2) (liftPStmt2 q₁) (liftPStmt2 q₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inr (f v.2.2)))
  | .halt => .goto (fun _ => Sum.inl .saveM2)

private def pairStmt {α β₁ β₂ : Type} [BitstringEncoding α] [BitstringEncoding β₁]
    [BitstringEncoding β₂] {f₁ : α → β₁} {f₂ : α → β₂}
    (M₁ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₁ → List Bool) f₁)
    (M₂ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₂ → List Bool) f₂) :
    PairΛ M₁.tm M₂.tm →
      TM2.Stmt (pairΓ M₁.tm M₂.tm) (PairΛ M₁.tm M₂.tm) (Pairσ M₁.tm M₂.tm)
  | Sum.inl .copyIn =>
    .pop pkIn (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push pkBak (fun v => v.1.getD false)
          (.push pkOut1 (fun v => v.1.getD false) (.goto fun _ => Sum.inl .copyIn)))
        (.goto fun _ => Sum.inl .revToM1))
  | Sum.inl .revToM1 =>
    .pop pkOut1 (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inl M₁.tm.k₀)) (fun v => M₁.inputAlphabet.invFun (v.1.getD false))
          (.goto fun _ => Sum.inl .revToM1))
        (.load (fun v => (none, M₁.tm.initialState, v.2.2))
          (.goto fun _ => Sum.inr (Sum.inl M₁.tm.main))))
  | Sum.inl .saveM1 =>
    .pop (Sum.inr (Sum.inl M₁.tm.k₁)) (fun v o => (o.map M₁.outputAlphabet.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push pkOut1 (fun v => v.1.getD false) (.goto fun _ => Sum.inl .saveM1))
        (.goto fun _ => Sum.inl .revToM2))
  | Sum.inl .revToM2 =>
    .pop pkBak (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr M₂.tm.k₀)) (fun v => M₂.inputAlphabet.invFun (v.1.getD false))
          (.goto fun _ => Sum.inl .revToM2))
        (.load (fun v => (none, v.2.1, M₂.tm.initialState))
          (.goto fun _ => Sum.inr (Sum.inr M₂.tm.main))))
  | Sum.inl .saveM2 =>
    .pop (Sum.inr (Sum.inr M₂.tm.k₁)) (fun v o => (o.map M₂.outputAlphabet.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push pkBak (fun v => v.1.getD false) (.goto fun _ => Sum.inl .saveM2))
        (.goto fun _ => Sum.inl .emit2))
  | Sum.inl .emit2 =>
    .pop pkBak (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push pkOut (fun v => v.1.getD false) (.goto fun _ => Sum.inl .emit2))
        (.push pkOut (fun _ => false) (.goto fun _ => Sum.inl .emit1)))
  | Sum.inl .emit1 =>
    .pop pkOut1 (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push pkOut (fun v => v.1.getD false)
          (.push pkOut (fun _ => true) (.goto fun _ => Sum.inl .emit1)))
        (.load (fun _ => (none, M₁.tm.initialState, M₂.tm.initialState)) .halt))
  | Sum.inr (Sum.inl l) => liftPStmt1 (M₁.tm.m l)
  | Sum.inr (Sum.inr l) => liftPStmt2 (M₂.tm.m l)

private instance instDecidableEqPairK (tm1 tm2 : FinTM2) : DecidableEq (PairK tm1 tm2) := by
  letI := tm1.kDecidableEq
  letI := tm2.kDecidableEq
  infer_instance

private instance instFintypePairK (tm1 tm2 : FinTM2) : Fintype (PairK tm1 tm2) := by
  letI := tm1.kFin
  letI := tm2.kFin
  infer_instance

private instance instFintypePairΛ (tm1 tm2 : FinTM2) : Fintype (PairΛ tm1 tm2) := by
  letI := tm1.ΛFin
  letI := tm2.ΛFin
  infer_instance

private instance instFintypePairσ (tm1 tm2 : FinTM2) : Fintype (Pairσ tm1 tm2) := by
  letI := tm1.σFin
  letI := tm2.σFin
  infer_instance

private abbrev pairTM {α β₁ β₂ : Type} [BitstringEncoding α] [BitstringEncoding β₁]
    [BitstringEncoding β₂] {f₁ : α → β₁} {f₂ : α → β₂}
    (M₁ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₁ → List Bool) f₁)
    (M₂ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₂ → List Bool) f₂) :
    FinTM2 where
  K := PairK M₁.tm M₂.tm
  k₀ := pkIn
  k₁ := pkOut
  Γ := pairΓ M₁.tm M₂.tm
  Λ := PairΛ M₁.tm M₂.tm
  main := Sum.inl .copyIn
  σ := Pairσ M₁.tm M₂.tm
  initialState := (none, M₁.tm.initialState, M₂.tm.initialState)
  m := pairStmt M₁ M₂

private def mkPStk {tm1 tm2 : FinTM2} (sIn sBak sOut1 sOut : List Bool)
    (S1 : ∀ k, List (tm1.Γ k)) (S2 : ∀ k, List (tm2.Γ k)) :
    ∀ k : PairK tm1 tm2, List (pairΓ tm1 tm2 k)
  | Sum.inl ⟨0, _⟩ => sIn
  | Sum.inl ⟨1, _⟩ => sBak
  | Sum.inl ⟨2, _⟩ => sOut1
  | Sum.inl ⟨3, _⟩ => sOut
  | Sum.inr (Sum.inl k) => S1 k
  | Sum.inr (Sum.inr k) => S2 k

private lemma mkPStk_update_1 {tm1 tm2 : FinTM2}
    (sIn sBak sOut1 sOut : List Bool) (S1 : ∀ k, List (tm1.Γ k)) (S2 : ∀ k, List (tm2.Γ k))
    (k : tm1.K) (l : List (tm1.Γ k)) :
    @Function.update (PairK tm1 tm2) _ (instDecidableEqPairK tm1 tm2)
      (mkPStk sIn sBak sOut1 sOut S1 S2) (Sum.inr (Sum.inl k)) l =
      mkPStk sIn sBak sOut1 sOut (@Function.update tm1.K _ tm1.kDecidableEq S1 k l) S2 := by
  funext x
  rcases x with i | (k1 | k2)
  · dsimp only [Function.update]
    rw [dif_neg (by simp)]
    fin_cases i <;> rfl
  · dsimp only [Function.update, mkPStk]
    split_ifs
    · rename_i h1 h2; cases h2; rfl
    · rename_i h1 h2; exact (h2 (Sum.inl.inj (Sum.inr.inj h1))).elim
    · rename_i h1 h2; cases h2; exact (h1 rfl).elim
    · rfl
  · dsimp only [Function.update]
    rw [dif_neg (by simp)]
    rfl

private lemma mkPStk_update_2 {tm1 tm2 : FinTM2}
    (sIn sBak sOut1 sOut : List Bool) (S1 : ∀ k, List (tm1.Γ k)) (S2 : ∀ k, List (tm2.Γ k))
    (k : tm2.K) (l : List (tm2.Γ k)) :
    @Function.update (PairK tm1 tm2) _ (instDecidableEqPairK tm1 tm2)
      (mkPStk sIn sBak sOut1 sOut S1 S2) (Sum.inr (Sum.inr k)) l =
      mkPStk sIn sBak sOut1 sOut S1 (@Function.update tm2.K _ tm2.kDecidableEq S2 k l) := by
  funext x
  rcases x with i | (k1 | k2)
  · dsimp only [Function.update]
    rw [dif_neg (by simp)]
    fin_cases i <;> rfl
  · dsimp only [Function.update]
    rw [dif_neg (by simp)]
    rfl
  · dsimp only [Function.update, mkPStk]
    split_ifs
    · rename_i h1 h2; cases h2; rfl
    · rename_i h1 h2; exact (h2 (Sum.inr.inj (Sum.inr.inj h1))).elim
    · rename_i h1 h2; cases h2; exact (h1 rfl).elim
    · rfl

private lemma stepAux_liftPStmt1 {tm1 tm2 : FinTM2}
    (q : TM2.Stmt tm1.Γ tm1.Λ tm1.σ) (vo : Option Bool) (v1 : tm1.σ) (v2 : tm2.σ)
    (sIn sBak sOut1 sOut : List Bool) (S1 : ∀ k, List (tm1.Γ k)) (S2 : ∀ k, List (tm2.Γ k)) :
    let c := @TM2.stepAux tm1.K tm1.Γ tm1.Λ tm1.σ tm1.kDecidableEq q v1 S1
    @TM2.stepAux (PairK tm1 tm2) (pairΓ tm1 tm2) (PairΛ tm1 tm2) (Pairσ tm1 tm2)
      (instDecidableEqPairK tm1 tm2) (liftPStmt1 (tm2 := tm2) q) (vo, v1, v2)
      (mkPStk sIn sBak sOut1 sOut S1 S2) =
      { l := some (match c.l with | some l => Sum.inr (Sum.inl l) | none => Sum.inl .saveM1)
        var := (vo, c.var, v2)
        stk := mkPStk sIn sBak sOut1 sOut c.stk S2 } := by
  induction q generalizing v1 S1 with
  | push k f q ih =>
    simp only [liftPStmt1, TM2.stepAux]
    exact (congrArg
      (@TM2.stepAux (PairK tm1 tm2) (pairΓ tm1 tm2) (PairΛ tm1 tm2) (Pairσ tm1 tm2)
        (instDecidableEqPairK tm1 tm2) (liftPStmt1 (tm2 := tm2) q) (vo, v1, v2))
      (mkPStk_update_1 sIn sBak sOut1 sOut S1 S2 k (f v1 :: S1 k))).trans
      (ih v1 (@Function.update tm1.K _ tm1.kDecidableEq S1 k (f v1 :: S1 k)))
  | peek k f q ih =>
    simp only [liftPStmt1, TM2.stepAux]
    exact ih (f v1 (S1 k).head?) S1
  | pop k f q ih =>
    simp only [liftPStmt1, TM2.stepAux]
    exact (congrArg
      (@TM2.stepAux (PairK tm1 tm2) (pairΓ tm1 tm2) (PairΛ tm1 tm2) (Pairσ tm1 tm2)
        (instDecidableEqPairK tm1 tm2) (liftPStmt1 (tm2 := tm2) q) (vo, f v1 (S1 k).head?, v2))
      (mkPStk_update_1 sIn sBak sOut1 sOut S1 S2 k (S1 k).tail)).trans
      (ih (f v1 (S1 k).head?) (@Function.update tm1.K _ tm1.kDecidableEq S1 k (S1 k).tail))
  | load a q ih =>
    simp only [liftPStmt1, TM2.stepAux]
    exact ih (a v1) S1
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftPStmt1, TM2.stepAux]
    cases f v1
    · exact ih₂ v1 S1
    · exact ih₁ v1 S1
  | goto f => simp [liftPStmt1, TM2.stepAux]
  | halt => simp [liftPStmt1, TM2.stepAux]

private lemma stepAux_liftPStmt2 {tm1 tm2 : FinTM2}
    (q : TM2.Stmt tm2.Γ tm2.Λ tm2.σ) (vo : Option Bool) (v1 : tm1.σ) (v2 : tm2.σ)
    (sIn sBak sOut1 sOut : List Bool) (S1 : ∀ k, List (tm1.Γ k)) (S2 : ∀ k, List (tm2.Γ k)) :
    let c := @TM2.stepAux tm2.K tm2.Γ tm2.Λ tm2.σ tm2.kDecidableEq q v2 S2
    @TM2.stepAux (PairK tm1 tm2) (pairΓ tm1 tm2) (PairΛ tm1 tm2) (Pairσ tm1 tm2)
      (instDecidableEqPairK tm1 tm2) (liftPStmt2 (tm1 := tm1) q) (vo, v1, v2)
      (mkPStk sIn sBak sOut1 sOut S1 S2) =
      { l := some (match c.l with | some l => Sum.inr (Sum.inr l) | none => Sum.inl .saveM2)
        var := (vo, v1, c.var)
        stk := mkPStk sIn sBak sOut1 sOut S1 c.stk } := by
  induction q generalizing v2 S2 with
  | push k f q ih =>
    simp only [liftPStmt2, TM2.stepAux]
    exact (congrArg
      (@TM2.stepAux (PairK tm1 tm2) (pairΓ tm1 tm2) (PairΛ tm1 tm2) (Pairσ tm1 tm2)
        (instDecidableEqPairK tm1 tm2) (liftPStmt2 (tm1 := tm1) q) (vo, v1, v2))
      (mkPStk_update_2 sIn sBak sOut1 sOut S1 S2 k (f v2 :: S2 k))).trans
      (ih v2 (@Function.update tm2.K _ tm2.kDecidableEq S2 k (f v2 :: S2 k)))
  | peek k f q ih =>
    simp only [liftPStmt2, TM2.stepAux]
    exact ih (f v2 (S2 k).head?) S2
  | pop k f q ih =>
    simp only [liftPStmt2, TM2.stepAux]
    exact (congrArg
      (@TM2.stepAux (PairK tm1 tm2) (pairΓ tm1 tm2) (PairΛ tm1 tm2) (Pairσ tm1 tm2)
        (instDecidableEqPairK tm1 tm2) (liftPStmt2 (tm1 := tm1) q) (vo, v1, f v2 (S2 k).head?))
      (mkPStk_update_2 sIn sBak sOut1 sOut S1 S2 k (S2 k).tail)).trans
      (ih (f v2 (S2 k).head?) (@Function.update tm2.K _ tm2.kDecidableEq S2 k (S2 k).tail))
  | load a q ih =>
    simp only [liftPStmt2, TM2.stepAux]
    exact ih (a v2) S2
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftPStmt2, TM2.stepAux]
    cases f v2
    · exact ih₂ v2 S2
    · exact ih₁ v2 S2
  | goto f => simp [liftPStmt2, TM2.stepAux]
  | halt => simp [liftPStmt2, TM2.stepAux]

private lemma pair_sim1 {α β₁ β₂ : Type} [BitstringEncoding α] [BitstringEncoding β₁]
    [BitstringEncoding β₂] {f₁ : α → β₁} {f₂ : α → β₂}
    (M₁ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₁ → List Bool) f₁)
    (M₂ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₂ → List Bool) f₂)
    (sIn sBak sOut1 sOut : List Bool) (S2 : ∀ k, List (M₂.tm.Γ k))
    (vo : Option Bool) (v2 : M₂.tm.σ) :
    ∀ (t : ℕ) (c c' : M₁.tm.Cfg),
      (flip bind M₁.tm.step)^[t] (some c) = some c' →
      RunsIn (pairTM M₁ M₂)
        ⟨some (match c.l with | some l => Sum.inr (Sum.inl l) | none => Sum.inl PairCtrl.saveM1 : PairΛ M₁.tm M₂.tm),
          (vo, c.var, v2), mkPStk sIn sBak sOut1 sOut c.stk S2⟩
        (some ⟨some (match c'.l with | some l => Sum.inr (Sum.inl l) | none => Sum.inl PairCtrl.saveM1 : PairΛ M₁.tm M₂.tm),
          (vo, c'.var, v2), mkPStk sIn sBak sOut1 sOut c'.stk S2⟩)
        t := by
  intro t
  induction t with
  | zero =>
    intro c c' h
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    exact runsIn_refl _ _
  | succ t ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h
    change (flip bind M₁.tm.step)^[t] (M₁.tm.step c) = some c' at h
    cases hstep1 : M₁.tm.step c with
    | none =>
      rw [hstep1] at h
      have hnone : ∀ n : ℕ, (flip bind M₁.tm.step)^[n] none = none := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn => rw [Function.iterate_succ_apply', ihn]; rfl
      rw [hnone] at h; cases h
    | some c₁ =>
      rw [hstep1] at h
      have hrec := ih c₁ c' h
      cases hcl : c.l with
      | none =>
        have : M₁.tm.step c = none := by cases c; simp only at hcl; subst hcl; rfl
        rw [this] at hstep1; cases hstep1
      | some l =>
        have hc1 : c₁ = @TM2.stepAux M₁.tm.K M₁.tm.Γ M₁.tm.Λ M₁.tm.σ M₁.tm.kDecidableEq
            (M₁.tm.m l) c.var c.stk := by
          have hs : M₁.tm.step c = some (@TM2.stepAux M₁.tm.K M₁.tm.Γ M₁.tm.Λ M₁.tm.σ
              M₁.tm.kDecidableEq (M₁.tm.m l) c.var c.stk) := by
            cases c; simp only at hcl; subst hcl; rfl
          rw [hs] at hstep1; exact (Option.some.inj hstep1).symm
        have hstepP : (pairTM M₁ M₂).step
            ⟨some (Sum.inr (Sum.inl l) : PairΛ M₁.tm M₂.tm), (vo, c.var, v2), mkPStk sIn sBak sOut1 sOut c.stk S2⟩ =
            some ⟨some (match c₁.l with | some l' => Sum.inr (Sum.inl l') | none => Sum.inl PairCtrl.saveM1 : PairΛ M₁.tm M₂.tm),
              (vo, c₁.var, v2), mkPStk sIn sBak sOut1 sOut c₁.stk S2⟩ := by
          have haux := stepAux_liftPStmt1 (M₁.tm.m l) vo c.var v2 sIn sBak sOut1 sOut c.stk S2
          dsimp only at haux
          rw [← hc1] at haux
          dsimp only [FinTM2.step, TM2.step, pairTM, pairStmt]
          rw [haux]; cases c₁.l <;> rfl
        exact runsIn_step hstepP hrec

private lemma pair_sim2 {α β₁ β₂ : Type} [BitstringEncoding α] [BitstringEncoding β₁]
    [BitstringEncoding β₂] {f₁ : α → β₁} {f₂ : α → β₂}
    (M₁ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₁ → List Bool) f₁)
    (M₂ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₂ → List Bool) f₂)
    (sIn sBak sOut1 sOut : List Bool) (S1 : ∀ k, List (M₁.tm.Γ k))
    (vo : Option Bool) (v1 : M₁.tm.σ) :
    ∀ (t : ℕ) (c c' : M₂.tm.Cfg),
      (flip bind M₂.tm.step)^[t] (some c) = some c' →
      RunsIn (pairTM M₁ M₂)
        ⟨some (match c.l with | some l => Sum.inr (Sum.inr l) | none => Sum.inl PairCtrl.saveM2 : PairΛ M₁.tm M₂.tm),
          (vo, v1, c.var), mkPStk sIn sBak sOut1 sOut S1 c.stk⟩
        (some ⟨some (match c'.l with | some l => Sum.inr (Sum.inr l) | none => Sum.inl PairCtrl.saveM2 : PairΛ M₁.tm M₂.tm),
          (vo, v1, c'.var), mkPStk sIn sBak sOut1 sOut S1 c'.stk⟩)
        t := by
  intro t
  induction t with
  | zero =>
    intro c c' h
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    exact runsIn_refl _ _
  | succ t ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h
    change (flip bind M₂.tm.step)^[t] (M₂.tm.step c) = some c' at h
    cases hstep2 : M₂.tm.step c with
    | none =>
      rw [hstep2] at h
      have hnone : ∀ n : ℕ, (flip bind M₂.tm.step)^[n] none = none := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn => rw [Function.iterate_succ_apply', ihn]; rfl
      rw [hnone] at h; cases h
    | some c₁ =>
      rw [hstep2] at h
      have hrec := ih c₁ c' h
      cases hcl : c.l with
      | none =>
        have : M₂.tm.step c = none := by cases c; simp only at hcl; subst hcl; rfl
        rw [this] at hstep2; cases hstep2
      | some l =>
        have hc1 : c₁ = @TM2.stepAux M₂.tm.K M₂.tm.Γ M₂.tm.Λ M₂.tm.σ M₂.tm.kDecidableEq
            (M₂.tm.m l) c.var c.stk := by
          have hs : M₂.tm.step c = some (@TM2.stepAux M₂.tm.K M₂.tm.Γ M₂.tm.Λ M₂.tm.σ
              M₂.tm.kDecidableEq (M₂.tm.m l) c.var c.stk) := by
            cases c; simp only at hcl; subst hcl; rfl
          rw [hs] at hstep2; exact (Option.some.inj hstep2).symm
        have hstepP : (pairTM M₁ M₂).step
            ⟨some (Sum.inr (Sum.inr l) : PairΛ M₁.tm M₂.tm), (vo, v1, c.var), mkPStk sIn sBak sOut1 sOut S1 c.stk⟩ =
            some ⟨some (match c₁.l with | some l' => Sum.inr (Sum.inr l') | none => Sum.inl PairCtrl.saveM2 : PairΛ M₁.tm M₂.tm),
              (vo, v1, c₁.var), mkPStk sIn sBak sOut1 sOut S1 c₁.stk⟩ := by
          have haux := stepAux_liftPStmt2 (M₂.tm.m l) vo v1 c.var sIn sBak sOut1 sOut S1 c.stk
          dsimp only at haux
          rw [← hc1] at haux
          dsimp only [FinTM2.step, TM2.step, pairTM, pairStmt]
          rw [haux]; cases c₁.l <;> rfl
        exact runsIn_step hstepP hrec

private def delimitPrefix : List Bool → List Bool
  | [] => []
  | b :: t => true :: b :: delimitPrefix t

private lemma delimitPrefix_append (l₁ l₂ : List Bool) :
    delimitPrefix (l₁ ++ l₂) = delimitPrefix l₁ ++ delimitPrefix l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b t ih => simp [delimitPrefix, ih]

private lemma delimitPrefix_eq (l₁ l₂ : List Bool) :
    delimitPrefix l₁ ++ (false :: l₂) = delimit l₁ ++ l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b t ih =>
    change true :: b :: (delimitPrefix t ++ (false :: l₂)) = true :: b :: (delimit t ++ l₂)
    rw [ih]

private lemma initList_pair {α β₁ β₂ : Type} [BitstringEncoding α] [BitstringEncoding β₁]
    [BitstringEncoding β₂] {f₁ : α → β₁} {f₂ : α → β₂}
    (M₁ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₁ → List Bool) f₁)
    (M₂ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₂ → List Bool) f₂)
    (l : List Bool) :
    initList (pairTM M₁ M₂) l =
      ⟨some (Sum.inl PairCtrl.copyIn : PairΛ M₁.tm M₂.tm), (none, M₁.tm.initialState, M₂.tm.initialState),
        mkPStk l [] [] [] (fun _ => []) (fun _ => [])⟩ := by
  unfold initList
  congr 1
  funext (k : PairK M₁.tm M₂.tm)
  rcases k with i | (k1 | k2)
  · fin_cases i <;> rfl
  · rfl
  · rfl

private lemma haltList_pair {α β₁ β₂ : Type} [BitstringEncoding α] [BitstringEncoding β₁]
    [BitstringEncoding β₂] {f₁ : α → β₁} {f₂ : α → β₂}
    (M₁ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₁ → List Bool) f₁)
    (M₂ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₂ → List Bool) f₂)
    (l : List Bool) :
    haltList (pairTM M₁ M₂) l =
      ⟨none, (none, M₁.tm.initialState, M₂.tm.initialState),
        mkPStk [] [] [] l (fun _ => []) (fun _ => [])⟩ := by
  unfold haltList
  congr 1
  funext (k : PairK M₁.tm M₂.tm)
  rcases k with i | (k1 | k2)
  · fin_cases i <;> rfl
  · rfl
  · rfl

private lemma pair_emit1_run {α β₁ β₂ : Type} [BitstringEncoding α] [BitstringEncoding β₁]
    [BitstringEncoding β₂] {f₁ : α → β₁} {f₂ : α → β₂}
    (M₁ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₁ → List Bool) f₁)
    (M₂ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₂ → List Bool) f₂)
    (sOut1 sOut : List Bool) (vo : Option Bool) (v1 : M₁.tm.σ) (v2 : M₂.tm.σ) :
    RunsIn (pairTM M₁ M₂)
      ⟨some (Sum.inl PairCtrl.emit1 : PairΛ M₁.tm M₂.tm), (vo, v1, v2), mkPStk [] [] sOut1 sOut (fun _ => []) (fun _ => [])⟩
      (some (haltList (pairTM M₁ M₂) (delimitPrefix sOut1.reverse ++ sOut)))
      (sOut1.length + 1) := by
  induction sOut1 generalizing sOut vo with
  | nil =>
    have hstep : (pairTM M₁ M₂).step
        ⟨some (Sum.inl PairCtrl.emit1 : PairΛ M₁.tm M₂.tm), (vo, v1, v2), mkPStk [] [] [] sOut (fun _ => []) (fun _ => [])⟩ =
        some (haltList (pairTM M₁ M₂) sOut) := by
      rw [haltList_pair]
      simp only [pairTM, FinTM2.step, TM2.step, pairStmt, TM2.stepAux, mkPStk, List.head?_nil,
        Option.isSome_none, cond_false, List.tail_nil]
      congr 1; congr 1
      funext (k : PairK M₁.tm M₂.tm)
      rcases k with i | (k1 | k2)
      · fin_cases i <;> simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
    exact runsIn_one hstep
  | cons b t ih =>
    have hstep : (pairTM M₁ M₂).step
        ⟨some (Sum.inl PairCtrl.emit1 : PairΛ M₁.tm M₂.tm), (vo, v1, v2),
          mkPStk [] [] (b :: t) sOut (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl PairCtrl.emit1 : PairΛ M₁.tm M₂.tm), (some b, v1, v2),
          mkPStk [] [] t (true :: b :: sOut) (fun _ => []) (fun _ => [])⟩ := by
      simp only [pairTM, FinTM2.step, TM2.step, pairStmt, TM2.stepAux, mkPStk, List.head?_cons,
        Option.isSome_some, Option.getD_some, cond_true, List.tail_cons]
      congr 1; congr 1
      funext (k : PairK M₁.tm M₂.tm)
      rcases k with i | (k1 | k2)
      · fin_cases i <;> simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
    have hrest := ih (true :: b :: sOut) (some b)
    have heq : delimitPrefix t.reverse ++ (true :: b :: sOut) =
        delimitPrefix (b :: t).reverse ++ sOut := by
      rw [List.reverse_cons, delimitPrefix_append]
      simp [delimitPrefix, List.append_assoc]
    have hrest' := (congrArg (fun l => RunsIn (pairTM M₁ M₂)
      ⟨some (Sum.inl PairCtrl.emit1 : PairΛ M₁.tm M₂.tm), (some b, v1, v2),
        mkPStk [] [] t (true :: b :: sOut) (fun _ => []) (fun _ => [])⟩
      (some (haltList (pairTM M₁ M₂) l)) (t.length + 1)) heq).mp hrest
    exact runsIn_weaken (runsIn_step hstep hrest') (by simp)

private lemma pair_emit2_run {α β₁ β₂ : Type} [BitstringEncoding α] [BitstringEncoding β₁]
    [BitstringEncoding β₂] {f₁ : α → β₁} {f₂ : α → β₂}
    (M₁ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₁ → List Bool) f₁)
    (M₂ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₂ → List Bool) f₂)
    (sBak sOut1 sOut : List Bool) (vo : Option Bool) (v1 : M₁.tm.σ) (v2 : M₂.tm.σ) :
    RunsIn (pairTM M₁ M₂)
      ⟨some (Sum.inl PairCtrl.emit2 : PairΛ M₁.tm M₂.tm), (vo, v1, v2), mkPStk [] sBak sOut1 sOut (fun _ => []) (fun _ => [])⟩
      (some (haltList (pairTM M₁ M₂) (delimit sOut1.reverse ++ (sBak.reverse ++ sOut))))
      (sBak.length + sOut1.length + 2) := by
  induction sBak generalizing sOut vo with
  | nil =>
    have hstep : (pairTM M₁ M₂).step
        ⟨some (Sum.inl PairCtrl.emit2 : PairΛ M₁.tm M₂.tm), (vo, v1, v2), mkPStk [] [] sOut1 sOut (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl PairCtrl.emit1 : PairΛ M₁.tm M₂.tm), (none, v1, v2),
          mkPStk [] [] sOut1 (false :: sOut) (fun _ => []) (fun _ => [])⟩ := by
      simp only [pairTM, FinTM2.step, TM2.step, pairStmt, TM2.stepAux, mkPStk, List.head?_nil,
        Option.isSome_none, cond_false, List.tail_nil]
      congr 1; congr 1
      funext (k : PairK M₁.tm M₂.tm)
      rcases k with i | (k1 | k2)
      · fin_cases i <;> simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
    have hrest := pair_emit1_run M₁ M₂ sOut1 (false :: sOut) none v1 v2
    have heq : delimitPrefix sOut1.reverse ++ (false :: sOut) =
        delimit sOut1.reverse ++ (([] : List Bool).reverse ++ sOut) := by
      simpa using delimitPrefix_eq sOut1.reverse sOut
    have hrest' := (congrArg (fun l => RunsIn (pairTM M₁ M₂)
      ⟨some (Sum.inl PairCtrl.emit1 : PairΛ M₁.tm M₂.tm), (none, v1, v2),
        mkPStk [] [] sOut1 (false :: sOut) (fun _ => []) (fun _ => [])⟩
      (some (haltList (pairTM M₁ M₂) l)) (sOut1.length + 1)) heq).mp hrest
    exact runsIn_weaken (runsIn_step hstep hrest') (by simp)
  | cons b t ih =>
    have hstep : (pairTM M₁ M₂).step
        ⟨some (Sum.inl PairCtrl.emit2 : PairΛ M₁.tm M₂.tm), (vo, v1, v2),
          mkPStk [] (b :: t) sOut1 sOut (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl PairCtrl.emit2 : PairΛ M₁.tm M₂.tm), (some b, v1, v2),
          mkPStk [] t sOut1 (b :: sOut) (fun _ => []) (fun _ => [])⟩ := by
      simp only [pairTM, FinTM2.step, TM2.step, pairStmt, TM2.stepAux, mkPStk, List.head?_cons,
        Option.isSome_some, Option.getD_some, cond_true, List.tail_cons]
      congr 1; congr 1
      funext (k : PairK M₁.tm M₂.tm)
      rcases k with i | (k1 | k2)
      · fin_cases i <;> simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
    have hrest := ih (b :: sOut) (some b)
    have heq : delimit sOut1.reverse ++ (t.reverse ++ (b :: sOut)) =
        delimit sOut1.reverse ++ ((b :: t).reverse ++ sOut) := by
      simp [List.reverse_cons, List.append_assoc]
    have hrest' := (congrArg (fun l => RunsIn (pairTM M₁ M₂)
      ⟨some (Sum.inl PairCtrl.emit2 : PairΛ M₁.tm M₂.tm), (some b, v1, v2),
        mkPStk [] t sOut1 (b :: sOut) (fun _ => []) (fun _ => [])⟩
      (some (haltList (pairTM M₁ M₂) l)) (t.length + sOut1.length + 2)) heq).mp hrest
    exact runsIn_weaken (runsIn_step hstep hrest') (by simp; try omega)

private lemma pair_saveM2_run {α β₁ β₂ : Type} [BitstringEncoding α] [BitstringEncoding β₁]
    [BitstringEncoding β₂] {f₁ : α → β₁} {f₂ : α → β₂}
    (M₁ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₁ → List Bool) f₁)
    (M₂ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₂ → List Bool) f₂)
    (s2 : List (M₂.tm.Γ M₂.tm.k₁)) (sBak sOut1 : List Bool)
    (vo : Option Bool) (v1 : M₁.tm.σ) (v2 : M₂.tm.σ) :
    letI := M₂.tm.kDecidableEq
    RunsIn (pairTM M₁ M₂)
      ⟨some (Sum.inl PairCtrl.saveM2 : PairΛ M₁.tm M₂.tm), (vo, v1, v2),
        mkPStk [] sBak sOut1 [] (fun _ => []) (Function.update (fun _ => []) M₂.tm.k₁ s2)⟩
      (some ⟨some (Sum.inl PairCtrl.emit2 : PairΛ M₁.tm M₂.tm), (none, v1, v2),
        mkPStk [] ((s2.map M₂.outputAlphabet.toFun).reverse ++ sBak) sOut1 []
          (fun _ => []) (fun _ => [])⟩)
      (s2.length + 1) := by
  letI := M₂.tm.kDecidableEq
  induction s2 generalizing sBak vo with
  | nil =>
    have hstep : (pairTM M₁ M₂).step
        ⟨some (Sum.inl PairCtrl.saveM2 : PairΛ M₁.tm M₂.tm), (vo, v1, v2),
          mkPStk [] sBak sOut1 [] (fun _ => []) (Function.update (fun _ => []) M₂.tm.k₁ [])⟩ =
        some ⟨some (Sum.inl PairCtrl.emit2 : PairΛ M₁.tm M₂.tm), (none, v1, v2),
          mkPStk [] sBak sOut1 [] (fun _ => []) (fun _ => [])⟩ := by
      simp only [pairTM, FinTM2.step, TM2.step, pairStmt, TM2.stepAux, mkPStk,
        Function.update_self, List.head?_nil, Option.map_none, Option.isSome_none, cond_false,
        List.tail_nil]
      congr 1; congr 1
      funext (k : PairK M₁.tm M₂.tm)
      rcases k with i | (k1 | k2)
      · fin_cases i <;> simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
      · by_cases h : k2 = M₂.tm.k₁
        · subst h; simp [Function.update, mkPStk]
        · simp [Function.update, h, mkPStk]
    exact runsIn_one hstep
  | cons c t ih =>
    have hstep : (pairTM M₁ M₂).step
        ⟨some (Sum.inl PairCtrl.saveM2 : PairΛ M₁.tm M₂.tm), (vo, v1, v2),
          mkPStk [] sBak sOut1 [] (fun _ => []) (Function.update (fun _ => []) M₂.tm.k₁ (c :: t))⟩ =
        some ⟨some (Sum.inl PairCtrl.saveM2 : PairΛ M₁.tm M₂.tm), (some (M₂.outputAlphabet.toFun c), v1, v2),
          mkPStk [] (M₂.outputAlphabet.toFun c :: sBak) sOut1 []
            (fun _ => []) (Function.update (fun _ => []) M₂.tm.k₁ t)⟩ := by
      simp only [pairTM, FinTM2.step, TM2.step, pairStmt, TM2.stepAux, mkPStk,
        Function.update_self, List.head?_cons, Option.map_some, Option.isSome_some,
        Option.getD_some, cond_true, List.tail_cons]
      congr 1; congr 1
      funext (k : PairK M₁.tm M₂.tm)
      rcases k with i | (k1 | k2)
      · fin_cases i <;> simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
      · by_cases h : k2 = M₂.tm.k₁
        · subst h; simp [Function.update, mkPStk]
        · simp [Function.update, h, mkPStk]
    have hrest := ih (M₂.outputAlphabet.toFun c :: sBak) (some (M₂.outputAlphabet.toFun c))
    have heq : (t.map M₂.outputAlphabet.toFun).reverse ++ (M₂.outputAlphabet.toFun c :: sBak) =
        ((c :: t).map M₂.outputAlphabet.toFun).reverse ++ sBak := by
      simp [List.reverse_cons, List.append_assoc]
    have hrest' := (congrArg (fun l => RunsIn (pairTM M₁ M₂)
      ⟨some (Sum.inl PairCtrl.saveM2 : PairΛ M₁.tm M₂.tm), (some (M₂.outputAlphabet.toFun c), v1, v2),
        mkPStk [] (M₂.outputAlphabet.toFun c :: sBak) sOut1 []
          (fun _ => []) (Function.update (fun _ => []) M₂.tm.k₁ t)⟩
      (some ⟨some (Sum.inl PairCtrl.emit2 : PairΛ M₁.tm M₂.tm), (none, v1, v2),
        mkPStk [] l sOut1 [] (fun _ => []) (fun _ => [])⟩) (t.length + 1)) heq).mp hrest
    exact runsIn_weaken (runsIn_step hstep hrest') (by simp)

private lemma pair_revToM2_run {α β₁ β₂ : Type} [BitstringEncoding α] [BitstringEncoding β₁]
    [BitstringEncoding β₂] {f₁ : α → β₁} {f₂ : α → β₂}
    (M₁ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₁ → List Bool) f₁)
    (M₂ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₂ → List Bool) f₂)
    (sBak sOut1 : List Bool) (s2 : List (M₂.tm.Γ M₂.tm.k₀))
    (vo : Option Bool) (v1 : M₁.tm.σ) (v2 : M₂.tm.σ) :
    letI := M₂.tm.kDecidableEq
    RunsIn (pairTM M₁ M₂)
      ⟨some (Sum.inl PairCtrl.revToM2 : PairΛ M₁.tm M₂.tm), (vo, v1, v2),
        mkPStk [] sBak sOut1 [] (fun _ => []) (Function.update (fun _ => []) M₂.tm.k₀ s2)⟩
      (some ⟨some (Sum.inr (Sum.inr M₂.tm.main) : PairΛ M₁.tm M₂.tm), (none, v1, M₂.tm.initialState),
        mkPStk [] [] sOut1 [] (fun _ => [])
          (Function.update (fun _ => []) M₂.tm.k₀ (sBak.reverse.map M₂.inputAlphabet.invFun ++ s2))⟩)
      (sBak.length + 1) := by
  letI := M₂.tm.kDecidableEq
  induction sBak generalizing s2 vo with
  | nil =>
    have hstep : (pairTM M₁ M₂).step
        ⟨some (Sum.inl PairCtrl.revToM2 : PairΛ M₁.tm M₂.tm), (vo, v1, v2),
          mkPStk [] [] sOut1 [] (fun _ => []) (Function.update (fun _ => []) M₂.tm.k₀ s2)⟩ =
        some ⟨some (Sum.inr (Sum.inr M₂.tm.main) : PairΛ M₁.tm M₂.tm), (none, v1, M₂.tm.initialState),
          mkPStk [] [] sOut1 [] (fun _ => []) (Function.update (fun _ => []) M₂.tm.k₀ s2)⟩ := by
      simp only [pairTM, FinTM2.step, TM2.step, pairStmt, TM2.stepAux, mkPStk,
        List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
      congr 1; congr 1
      funext (k : PairK M₁.tm M₂.tm)
      rcases k with i | (k1 | k2)
      · fin_cases i <;> simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
    exact runsIn_one hstep
  | cons b t ih =>
    have hstep : (pairTM M₁ M₂).step
        ⟨some (Sum.inl PairCtrl.revToM2 : PairΛ M₁.tm M₂.tm), (vo, v1, v2),
          mkPStk [] (b :: t) sOut1 [] (fun _ => []) (Function.update (fun _ => []) M₂.tm.k₀ s2)⟩ =
        some ⟨some (Sum.inl PairCtrl.revToM2 : PairΛ M₁.tm M₂.tm), (some b, v1, v2),
          mkPStk [] t sOut1 [] (fun _ => [])
            (Function.update (fun _ => []) M₂.tm.k₀ (M₂.inputAlphabet.invFun b :: s2))⟩ := by
      simp only [pairTM, FinTM2.step, TM2.step, pairStmt, TM2.stepAux, mkPStk,
        List.head?_cons, Option.isSome_some, Option.getD_some, cond_true, List.tail_cons]
      congr 1; congr 1
      funext (k : PairK M₁.tm M₂.tm)
      rcases k with i | (k1 | k2)
      · fin_cases i <;> simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
      · by_cases h : k2 = M₂.tm.k₀
        · subst h; simp [Function.update, mkPStk]
        · simp [Function.update, h, mkPStk]
    have hrest := ih (M₂.inputAlphabet.invFun b :: s2) (some b)
    have heq : t.reverse.map M₂.inputAlphabet.invFun ++ (M₂.inputAlphabet.invFun b :: s2) =
        (b :: t).reverse.map M₂.inputAlphabet.invFun ++ s2 := by
      simp [List.reverse_cons, List.map_append, List.append_assoc]
    have hrest' := (congrArg (fun l => RunsIn (pairTM M₁ M₂)
      ⟨some (Sum.inl PairCtrl.revToM2 : PairΛ M₁.tm M₂.tm), (some b, v1, v2),
        mkPStk [] t sOut1 [] (fun _ => [])
          (Function.update (fun _ => []) M₂.tm.k₀ (M₂.inputAlphabet.invFun b :: s2))⟩
      (some ⟨some (Sum.inr (Sum.inr M₂.tm.main) : PairΛ M₁.tm M₂.tm), (none, v1, M₂.tm.initialState),
        mkPStk [] [] sOut1 [] (fun _ => []) (Function.update (fun _ => []) M₂.tm.k₀ l)⟩)
      (t.length + 1)) heq).mp hrest
    exact runsIn_weaken (runsIn_step hstep hrest') (by simp)

private lemma pair_saveM1_run {α β₁ β₂ : Type} [BitstringEncoding α] [BitstringEncoding β₁]
    [BitstringEncoding β₂] {f₁ : α → β₁} {f₂ : α → β₂}
    (M₁ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₁ → List Bool) f₁)
    (M₂ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₂ → List Bool) f₂)
    (s1 : List (M₁.tm.Γ M₁.tm.k₁)) (sBak sOut1 : List Bool)
    (vo : Option Bool) (v1 : M₁.tm.σ) (v2 : M₂.tm.σ) :
    letI := M₁.tm.kDecidableEq
    RunsIn (pairTM M₁ M₂)
      ⟨some (Sum.inl PairCtrl.saveM1 : PairΛ M₁.tm M₂.tm), (vo, v1, v2),
        mkPStk [] sBak sOut1 [] (Function.update (fun _ => []) M₁.tm.k₁ s1) (fun _ => [])⟩
      (some ⟨some (Sum.inl PairCtrl.revToM2 : PairΛ M₁.tm M₂.tm), (none, v1, v2),
        mkPStk [] sBak ((s1.map M₁.outputAlphabet.toFun).reverse ++ sOut1) []
          (fun _ => []) (fun _ => [])⟩)
      (s1.length + 1) := by
  letI := M₁.tm.kDecidableEq
  induction s1 generalizing sOut1 vo with
  | nil =>
    have hstep : (pairTM M₁ M₂).step
        ⟨some (Sum.inl PairCtrl.saveM1 : PairΛ M₁.tm M₂.tm), (vo, v1, v2),
          mkPStk [] sBak sOut1 [] (Function.update (fun _ => []) M₁.tm.k₁ []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl PairCtrl.revToM2 : PairΛ M₁.tm M₂.tm), (none, v1, v2),
          mkPStk [] sBak sOut1 [] (fun _ => []) (fun _ => [])⟩ := by
      simp only [pairTM, FinTM2.step, TM2.step, pairStmt, TM2.stepAux, mkPStk,
        Function.update_self, List.head?_nil, Option.map_none, Option.isSome_none, cond_false,
        List.tail_nil]
      congr 1; congr 1
      funext (k : PairK M₁.tm M₂.tm)
      rcases k with i | (k1 | k2)
      · fin_cases i <;> simp [Function.update, mkPStk]
      · by_cases h : k1 = M₁.tm.k₁
        · subst h; simp [Function.update, mkPStk]
        · simp [Function.update, h, mkPStk]
      · simp [Function.update, mkPStk]
    exact runsIn_one hstep
  | cons c t ih =>
    have hstep : (pairTM M₁ M₂).step
        ⟨some (Sum.inl PairCtrl.saveM1 : PairΛ M₁.tm M₂.tm), (vo, v1, v2),
          mkPStk [] sBak sOut1 [] (Function.update (fun _ => []) M₁.tm.k₁ (c :: t)) (fun _ => [])⟩ =
        some ⟨some (Sum.inl PairCtrl.saveM1 : PairΛ M₁.tm M₂.tm), (some (M₁.outputAlphabet.toFun c), v1, v2),
          mkPStk [] sBak (M₁.outputAlphabet.toFun c :: sOut1) []
            (Function.update (fun _ => []) M₁.tm.k₁ t) (fun _ => [])⟩ := by
      simp only [pairTM, FinTM2.step, TM2.step, pairStmt, TM2.stepAux, mkPStk,
        Function.update_self, List.head?_cons, Option.map_some, Option.isSome_some,
        Option.getD_some, cond_true, List.tail_cons]
      congr 1; congr 1
      funext (k : PairK M₁.tm M₂.tm)
      rcases k with i | (k1 | k2)
      · fin_cases i <;> simp [Function.update, mkPStk]
      · by_cases h : k1 = M₁.tm.k₁
        · subst h; simp [Function.update, mkPStk]
        · simp [Function.update, h, mkPStk]
      · simp [Function.update, mkPStk]
    have hrest := ih (M₁.outputAlphabet.toFun c :: sOut1) (some (M₁.outputAlphabet.toFun c))
    have heq : (t.map M₁.outputAlphabet.toFun).reverse ++ (M₁.outputAlphabet.toFun c :: sOut1) =
        ((c :: t).map M₁.outputAlphabet.toFun).reverse ++ sOut1 := by
      simp [List.reverse_cons, List.append_assoc]
    have hrest' := (congrArg (fun l => RunsIn (pairTM M₁ M₂)
      ⟨some (Sum.inl PairCtrl.saveM1 : PairΛ M₁.tm M₂.tm), (some (M₁.outputAlphabet.toFun c), v1, v2),
        mkPStk [] sBak (M₁.outputAlphabet.toFun c :: sOut1) []
          (Function.update (fun _ => []) M₁.tm.k₁ t) (fun _ => [])⟩
      (some ⟨some (Sum.inl PairCtrl.revToM2 : PairΛ M₁.tm M₂.tm), (none, v1, v2),
        mkPStk [] sBak l [] (fun _ => []) (fun _ => [])⟩) (t.length + 1)) heq).mp hrest
    exact runsIn_weaken (runsIn_step hstep hrest') (by simp)

private lemma pair_revToM1_run {α β₁ β₂ : Type} [BitstringEncoding α] [BitstringEncoding β₁]
    [BitstringEncoding β₂] {f₁ : α → β₁} {f₂ : α → β₂}
    (M₁ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₁ → List Bool) f₁)
    (M₂ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₂ → List Bool) f₂)
    (sBak sOut1 : List Bool) (s1 : List (M₁.tm.Γ M₁.tm.k₀))
    (vo : Option Bool) (v1 : M₁.tm.σ) (v2 : M₂.tm.σ) :
    letI := M₁.tm.kDecidableEq
    RunsIn (pairTM M₁ M₂)
      ⟨some (Sum.inl PairCtrl.revToM1 : PairΛ M₁.tm M₂.tm), (vo, v1, v2),
        mkPStk [] sBak sOut1 [] (Function.update (fun _ => []) M₁.tm.k₀ s1) (fun _ => [])⟩
      (some ⟨some (Sum.inr (Sum.inl M₁.tm.main) : PairΛ M₁.tm M₂.tm), (none, M₁.tm.initialState, v2),
        mkPStk [] sBak [] []
          (Function.update (fun _ => []) M₁.tm.k₀ (sOut1.reverse.map M₁.inputAlphabet.invFun ++ s1))
          (fun _ => [])⟩)
      (sOut1.length + 1) := by
  letI := M₁.tm.kDecidableEq
  induction sOut1 generalizing s1 vo with
  | nil =>
    have hstep : (pairTM M₁ M₂).step
        ⟨some (Sum.inl PairCtrl.revToM1 : PairΛ M₁.tm M₂.tm), (vo, v1, v2),
          mkPStk [] sBak [] [] (Function.update (fun _ => []) M₁.tm.k₀ s1) (fun _ => [])⟩ =
        some ⟨some (Sum.inr (Sum.inl M₁.tm.main) : PairΛ M₁.tm M₂.tm), (none, M₁.tm.initialState, v2),
          mkPStk [] sBak [] [] (Function.update (fun _ => []) M₁.tm.k₀ s1) (fun _ => [])⟩ := by
      simp only [pairTM, FinTM2.step, TM2.step, pairStmt, TM2.stepAux, mkPStk,
        List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
      congr 1; congr 1
      funext (k : PairK M₁.tm M₂.tm)
      rcases k with i | (k1 | k2)
      · fin_cases i <;> simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
    exact runsIn_one hstep
  | cons b t ih =>
    have hstep : (pairTM M₁ M₂).step
        ⟨some (Sum.inl PairCtrl.revToM1 : PairΛ M₁.tm M₂.tm), (vo, v1, v2),
          mkPStk [] sBak (b :: t) [] (Function.update (fun _ => []) M₁.tm.k₀ s1) (fun _ => [])⟩ =
        some ⟨some (Sum.inl PairCtrl.revToM1 : PairΛ M₁.tm M₂.tm), (some b, v1, v2),
          mkPStk [] sBak t []
            (Function.update (fun _ => []) M₁.tm.k₀ (M₁.inputAlphabet.invFun b :: s1))
            (fun _ => [])⟩ := by
      simp only [pairTM, FinTM2.step, TM2.step, pairStmt, TM2.stepAux, mkPStk,
        List.head?_cons, Option.isSome_some, Option.getD_some, cond_true, List.tail_cons]
      congr 1; congr 1
      funext (k : PairK M₁.tm M₂.tm)
      rcases k with i | (k1 | k2)
      · fin_cases i <;> simp [Function.update, mkPStk]
      · by_cases h : k1 = M₁.tm.k₀
        · subst h; simp [Function.update, mkPStk]
        · simp [Function.update, h, mkPStk]
      · simp [Function.update, mkPStk]
    have hrest := ih (M₁.inputAlphabet.invFun b :: s1) (some b)
    have heq : t.reverse.map M₁.inputAlphabet.invFun ++ (M₁.inputAlphabet.invFun b :: s1) =
        (b :: t).reverse.map M₁.inputAlphabet.invFun ++ s1 := by
      simp [List.reverse_cons, List.map_append, List.append_assoc]
    have hrest' := (congrArg (fun l => RunsIn (pairTM M₁ M₂)
      ⟨some (Sum.inl PairCtrl.revToM1 : PairΛ M₁.tm M₂.tm), (some b, v1, v2),
        mkPStk [] sBak t []
          (Function.update (fun _ => []) M₁.tm.k₀ (M₁.inputAlphabet.invFun b :: s1))
          (fun _ => [])⟩
      (some ⟨some (Sum.inr (Sum.inl M₁.tm.main) : PairΛ M₁.tm M₂.tm), (none, M₁.tm.initialState, v2),
        mkPStk [] sBak [] [] (Function.update (fun _ => []) M₁.tm.k₀ l) (fun _ => [])⟩)
      (t.length + 1)) heq).mp hrest
    exact runsIn_weaken (runsIn_step hstep hrest') (by simp)

private lemma pair_copyIn_run {α β₁ β₂ : Type} [BitstringEncoding α] [BitstringEncoding β₁]
    [BitstringEncoding β₂] {f₁ : α → β₁} {f₂ : α → β₂}
    (M₁ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₁ → List Bool) f₁)
    (M₂ : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β₂ → List Bool) f₂)
    (sIn sBak sOut1 : List Bool) (vo : Option Bool) (v1 : M₁.tm.σ) (v2 : M₂.tm.σ) :
    RunsIn (pairTM M₁ M₂)
      ⟨some (Sum.inl PairCtrl.copyIn : PairΛ M₁.tm M₂.tm), (vo, v1, v2),
        mkPStk sIn sBak sOut1 [] (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl PairCtrl.revToM1 : PairΛ M₁.tm M₂.tm), (none, v1, v2),
        mkPStk [] (sIn.reverse ++ sBak) (sIn.reverse ++ sOut1) [] (fun _ => []) (fun _ => [])⟩)
      (sIn.length + 1) := by
  induction sIn generalizing sBak sOut1 vo with
  | nil =>
    have hstep : (pairTM M₁ M₂).step
        ⟨some (Sum.inl PairCtrl.copyIn : PairΛ M₁.tm M₂.tm), (vo, v1, v2),
          mkPStk [] sBak sOut1 [] (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl PairCtrl.revToM1 : PairΛ M₁.tm M₂.tm), (none, v1, v2),
          mkPStk [] sBak sOut1 [] (fun _ => []) (fun _ => [])⟩ := by
      simp only [pairTM, FinTM2.step, TM2.step, pairStmt, TM2.stepAux, mkPStk,
        List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
      congr 1; congr 1
      funext (k : PairK M₁.tm M₂.tm)
      rcases k with i | (k1 | k2)
      · fin_cases i <;> simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
    exact runsIn_one hstep
  | cons b t ih =>
    have hstep : (pairTM M₁ M₂).step
        ⟨some (Sum.inl PairCtrl.copyIn : PairΛ M₁.tm M₂.tm), (vo, v1, v2),
          mkPStk (b :: t) sBak sOut1 [] (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl PairCtrl.copyIn : PairΛ M₁.tm M₂.tm), (some b, v1, v2),
          mkPStk t (b :: sBak) (b :: sOut1) [] (fun _ => []) (fun _ => [])⟩ := by
      simp only [pairTM, FinTM2.step, TM2.step, pairStmt, TM2.stepAux, mkPStk,
        List.head?_cons, Option.isSome_some, Option.getD_some, cond_true, List.tail_cons]
      congr 1; congr 1
      funext (k : PairK M₁.tm M₂.tm)
      rcases k with i | (k1 | k2)
      · fin_cases i <;> simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
      · simp [Function.update, mkPStk]
    have hrest := ih (b :: sBak) (b :: sOut1) (some b)
    have heq1 : t.reverse ++ (b :: sBak) = (b :: t).reverse ++ sBak := by
      simp [List.reverse_cons, List.append_assoc]
    have heq2 : t.reverse ++ (b :: sOut1) = (b :: t).reverse ++ sOut1 := by
      simp [List.reverse_cons, List.append_assoc]
    have hrest1 := (congrArg (fun a : List Bool => RunsIn (pairTM M₁ M₂)
      ⟨some (Sum.inl PairCtrl.copyIn : PairΛ M₁.tm M₂.tm), (some b, v1, v2),
        mkPStk t (b :: sBak) (b :: sOut1) [] (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl PairCtrl.revToM1 : PairΛ M₁.tm M₂.tm), (none, v1, v2),
        mkPStk [] a (t.reverse ++ (b :: sOut1)) [] (fun _ => []) (fun _ => [])⟩) (t.length + 1))
      heq1).mp hrest
    have hrest' := (congrArg (fun a : List Bool => RunsIn (pairTM M₁ M₂)
      ⟨some (Sum.inl PairCtrl.copyIn : PairΛ M₁.tm M₂.tm), (some b, v1, v2),
        mkPStk t (b :: sBak) (b :: sOut1) [] (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl PairCtrl.revToM1 : PairΛ M₁.tm M₂.tm), (none, v1, v2),
        mkPStk [] ((b :: t).reverse ++ sBak) a [] (fun _ => []) (fun _ => [])⟩) (t.length + 1))
      heq2).mp hrest1
    exact runsIn_weaken (runsIn_step hstep hrest') (by simp)

private theorem isPolyTime_pair {α β₁ β₂ : Type} [BitstringEncoding α] [BitstringEncoding β₁]
    [BitstringEncoding β₂] {f₁ : α → β₁} {f₂ : α → β₂}
    (hf₁ : IsPolyTime f₁) (hf₂ : IsPolyTime f₂) :
    IsPolyTime (fun x : α => (f₁ x, f₂ x)) := by
  obtain ⟨M₁⟩ := hf₁
  obtain ⟨M₂⟩ := hf₂
  let B1 := tmPushBound M₁.tm
  let B2 := tmPushBound M₂.tm
  let T : Polynomial ℕ :=
    Polynomial.C 7 * Polynomial.X + Polynomial.C (2 * B1 + 1) * M₁.time +
      Polynomial.C (2 * B2 + 1) * M₂.time + Polynomial.C 10
  refine ⟨{
    tm := pairTM M₁ M₂
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun x => by
      have hgoal : RunsIn (pairTM M₁ M₂) (initList (pairTM M₁ M₂) (bitEncode x))
          (some (haltList (pairTM M₁ M₂) (delimit (bitEncode (f₁ x)) ++ bitEncode (f₂ x))))
          (T.eval (bitEncode x).length) := by
        rw [initList_pair M₁ M₂]
        letI := M₁.tm.kDecidableEq
        letI := M₂.tm.kDecidableEq
        let l := bitEncode x
        let y1 := bitEncode (f₁ x)
        let y2 := bitEncode (f₂ x)
        have h1 := pair_copyIn_run M₁ M₂ l [] [] none M₁.tm.initialState M₂.tm.initialState
        simp only [List.append_nil] at h1
        have h2 := pair_revToM1_run M₁ M₂ l.reverse l.reverse [] none M₁.tm.initialState M₂.tm.initialState
        have h2_upd : Function.update (fun k : M₁.tm.K => ([] : List (M₁.tm.Γ k))) M₁.tm.k₀ [] =
            (fun k => []) := by
          funext k; by_cases h : k = M₁.tm.k₀
          · subst h; simp [Function.update]
          · simp [Function.update, h]
        have h2' := (congrArg (fun S => RunsIn (pairTM M₁ M₂)
          ⟨some (Sum.inl PairCtrl.revToM1 : PairΛ M₁.tm M₂.tm), (none, M₁.tm.initialState, M₂.tm.initialState),
            mkPStk [] l.reverse l.reverse [] S (fun _ => [])⟩ _ _) h2_upd).mp h2
        have h12 := runsIn_trans h1 h2'
        -- Run M1
        have hev1 := M₁.outputsFun x
        have hinit1_stk : (initList M₁.tm (l.map M₁.inputAlphabet.invFun)).stk =
            Function.update (fun _ => []) M₁.tm.k₀ (l.reverse.reverse.map M₁.inputAlphabet.invFun ++ []) := by
          funext k
          unfold initList
          by_cases hk : k = M₁.tm.k₀
          · subst hk; simp
          · simp [Function.update_of_ne hk, dif_neg hk]
        have hhalt1_stk : (haltList M₁.tm (y1.map M₁.outputAlphabet.invFun)).stk =
            Function.update (fun _ => []) M₁.tm.k₁ (y1.map M₁.outputAlphabet.invFun) := by
          funext k
          unfold haltList
          by_cases hk : k = M₁.tm.k₁
          · subst hk; simp
          · simp [Function.update_of_ne hk, dif_neg hk]
        have hsim1 := pair_sim1 M₁ M₂ [] l.reverse [] [] (fun _ => []) none M₂.tm.initialState
          hev1.steps (initList M₁.tm (l.map M₁.inputAlphabet.invFun))
          (haltList M₁.tm (y1.map M₁.outputAlphabet.invFun)) hev1.evals_in_steps
        have hsim1' : RunsIn (pairTM M₁ M₂)
            ⟨some (Sum.inr (Sum.inl M₁.tm.main) : PairΛ M₁.tm M₂.tm), (none, M₁.tm.initialState, M₂.tm.initialState),
              mkPStk [] l.reverse [] []
                (Function.update (fun _ => []) M₁.tm.k₀ (l.reverse.reverse.map M₁.inputAlphabet.invFun ++ []))
                (fun _ => [])⟩
            (some ⟨some (Sum.inl PairCtrl.saveM1 : PairΛ M₁.tm M₂.tm), (none, M₁.tm.initialState, M₂.tm.initialState),
              mkPStk [] l.reverse [] []
                (Function.update (fun _ => []) M₁.tm.k₁ (y1.map M₁.outputAlphabet.invFun))
                (fun _ => [])⟩)
            hev1.steps := by
          convert hsim1 using 1
          simp only [← hinit1_stk, ← hhalt1_stk]
          rfl
        have h123 := runsIn_trans h12 hsim1'
        -- Save M1
        have hsave1 := pair_saveM1_run M₁ M₂ (y1.map M₁.outputAlphabet.invFun) l.reverse [] none
          M₁.tm.initialState M₂.tm.initialState
        have hy1_map : ((y1.map M₁.outputAlphabet.invFun).map M₁.outputAlphabet.toFun).reverse ++ [] =
            y1.reverse := by simp [List.map_map, Function.comp_def]
        have hsave1' := (congrArg (fun s => RunsIn (pairTM M₁ M₂) _
          (some ⟨some (Sum.inl PairCtrl.revToM2 : PairΛ M₁.tm M₂.tm), (none, M₁.tm.initialState, M₂.tm.initialState),
            mkPStk [] l.reverse s [] (fun _ => []) (fun _ => [])⟩) _) hy1_map).mp hsave1
        have h1234 := runsIn_trans h123 hsave1'
        -- revToM2
        have hrev2 := pair_revToM2_run M₁ M₂ l.reverse y1.reverse [] none
          M₁.tm.initialState M₂.tm.initialState
        have hrev2_upd : Function.update (fun _ : M₂.tm.K => ([] : List (M₂.tm.Γ _))) M₂.tm.k₀ [] =
            (fun k : M₂.tm.K => ([] : List (M₂.tm.Γ k))) := by
          funext k; by_cases h : k = M₂.tm.k₀
          · subst h; simp [Function.update]
          · simp [Function.update, h]
        have hrev2' := (congrArg (fun S => RunsIn (pairTM M₁ M₂)
          ⟨some (Sum.inl PairCtrl.revToM2 : PairΛ M₁.tm M₂.tm), (none, M₁.tm.initialState, M₂.tm.initialState),
            mkPStk [] l.reverse y1.reverse [] (fun _ => []) S⟩ _ _) hrev2_upd).mp hrev2
        have h12345 := runsIn_trans h1234 hrev2'
        -- Run M2
        have hev2 := M₂.outputsFun x
        have hinit2_stk : (initList M₂.tm (l.map M₂.inputAlphabet.invFun)).stk =
            Function.update (fun _ => []) M₂.tm.k₀ (l.reverse.reverse.map M₂.inputAlphabet.invFun ++ []) := by
          funext k
          unfold initList
          by_cases hk : k = M₂.tm.k₀
          · subst hk; simp
          · simp [Function.update_of_ne hk, dif_neg hk]
        have hhalt2_stk : (haltList M₂.tm (y2.map M₂.outputAlphabet.invFun)).stk =
            Function.update (fun _ => []) M₂.tm.k₁ (y2.map M₂.outputAlphabet.invFun) := by
          funext k
          unfold haltList
          by_cases hk : k = M₂.tm.k₁
          · subst hk; simp
          · simp [Function.update_of_ne hk, dif_neg hk]
        have hsim2 := pair_sim2 M₁ M₂ [] [] y1.reverse [] (fun _ => []) none M₁.tm.initialState
          hev2.steps (initList M₂.tm (l.map M₂.inputAlphabet.invFun))
          (haltList M₂.tm (y2.map M₂.outputAlphabet.invFun)) hev2.evals_in_steps
        have hsim2' : RunsIn (pairTM M₁ M₂)
            ⟨some (Sum.inr (Sum.inr M₂.tm.main) : PairΛ M₁.tm M₂.tm), (none, M₁.tm.initialState, M₂.tm.initialState),
              mkPStk [] [] y1.reverse [] (fun _ => [])
                (Function.update (fun _ => []) M₂.tm.k₀ (l.reverse.reverse.map M₂.inputAlphabet.invFun ++ []))⟩
            (some ⟨some (Sum.inl PairCtrl.saveM2 : PairΛ M₁.tm M₂.tm), (none, M₁.tm.initialState, M₂.tm.initialState),
              mkPStk [] [] y1.reverse [] (fun _ => [])
                (Function.update (fun _ => []) M₂.tm.k₁ (y2.map M₂.outputAlphabet.invFun))⟩)
            hev2.steps := by
          convert hsim2 using 1
          simp only [← hinit2_stk, ← hhalt2_stk]
          rfl
        have h123456 := runsIn_trans h12345 hsim2'
        -- Save M2
        have hsave2 := pair_saveM2_run M₁ M₂ (y2.map M₂.outputAlphabet.invFun) [] y1.reverse none
          M₁.tm.initialState M₂.tm.initialState
        have hy2_map : ((y2.map M₂.outputAlphabet.invFun).map M₂.outputAlphabet.toFun).reverse ++ [] =
            y2.reverse := by simp [List.map_map, Function.comp_def]
        have hsave2' := (congrArg (fun s => RunsIn (pairTM M₁ M₂) _
          (some ⟨some (Sum.inl PairCtrl.emit2 : PairΛ M₁.tm M₂.tm), (none, M₁.tm.initialState, M₂.tm.initialState),
            mkPStk [] s y1.reverse [] (fun _ => []) (fun _ => [])⟩) _) hy2_map).mp hsave2
        have h1234567 := runsIn_trans h123456 hsave2'
        -- Emit2 + Emit1
        have hemit := pair_emit2_run M₁ M₂ y2.reverse y1.reverse [] none
          M₁.tm.initialState M₂.tm.initialState
        have hemit_eq : delimit y1.reverse.reverse ++ (y2.reverse.reverse ++ []) =
            delimit y1 ++ y2 := by simp
        have hemit' := (congrArg (fun s => RunsIn (pairTM M₁ M₂) _
          (some (haltList (pairTM M₁ M₂) s)) _) hemit_eq).mp hemit
        have hall := runsIn_trans h1234567 hemit'
        -- Time bound using output length bounds for M1 and M2
        have hy1_len : y1.length ≤ l.length + B1 * M₁.time.eval l.length := by
          have hstk := evalsTo_stk_length_le M₁.tm M₁.tm.k₁ hev1.steps
            (initList M₁.tm (l.map M₁.inputAlphabet.invFun))
            (haltList M₁.tm (y1.map M₁.outputAlphabet.invFun)) hev1.evals_in_steps
          have hlhs : ((haltList M₁.tm (y1.map M₁.outputAlphabet.invFun)).stk M₁.tm.k₁).length =
              y1.length := by simp [haltList]
          have hrhs : ((initList M₁.tm (l.map M₁.inputAlphabet.invFun)).stk M₁.tm.k₁).length ≤
              l.length := by
            rw [hinit1_stk]
            by_cases hk : M₁.tm.k₁ = M₁.tm.k₀
            · rw [hk, Function.update_self]; simp
            · rw [Function.update_of_ne hk]; simp
          have hs1 : hev1.steps * tmPushBound M₁.tm ≤ B1 * M₁.time.eval l.length := by
            dsimp only [B1]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hev1.steps_le_m
          omega
        have hy2_len : y2.length ≤ l.length + B2 * M₂.time.eval l.length := by
          have hstk := evalsTo_stk_length_le M₂.tm M₂.tm.k₁ hev2.steps
            (initList M₂.tm (l.map M₂.inputAlphabet.invFun))
            (haltList M₂.tm (y2.map M₂.outputAlphabet.invFun)) hev2.evals_in_steps
          have hlhs : ((haltList M₂.tm (y2.map M₂.outputAlphabet.invFun)).stk M₂.tm.k₁).length =
              y2.length := by simp [haltList]
          have hrhs : ((initList M₂.tm (l.map M₂.inputAlphabet.invFun)).stk M₂.tm.k₁).length ≤
              l.length := by
            rw [hinit2_stk]
            by_cases hk : M₂.tm.k₁ = M₂.tm.k₀
            · rw [hk, Function.update_self]; simp
            · rw [Function.update_of_ne hk]; simp
          have hs2 : hev2.steps * tmPushBound M₂.tm ≤ B2 * M₂.time.eval l.length := by
            dsimp only [B2]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hev2.steps_le_m
          omega
        have hs1_le : hev1.steps ≤ M₁.time.eval l.length := hev1.steps_le_m
        have hs2_le : hev2.steps ≤ M₂.time.eval l.length := hev2.steps_le_m
        refine runsIn_weaken hall ?_
        simp only [List.length_map, List.length_reverse, T, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        change _ ≤ 7 * l.length + (2 * B1 + 1) * M₁.time.eval l.length +
          (2 * B2 + 1) * M₂.time.eval l.length + 10
        nlinarith
      have hfin := Classical.choice hgoal
      have heq1 : initList (pairTM M₁ M₂) (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
          initList (pairTM M₁ M₂) (bitEncode x) :=
        congrArg (initList (pairTM M₁ M₂)) (List.map_id (bitEncode x))
      have heq2 : Option.map (haltList (pairTM M₁ M₂))
            (some (List.map (Equiv.refl Bool).invFun (bitEncode (f₁ x, f₂ x)))) =
          some (haltList (pairTM M₁ M₂) (delimit (bitEncode (f₁ x)) ++ bitEncode (f₂ x))) := by
        simp only [Option.map_some, bitEncode_pair_eq]
        exact congrArg (some ∘ haltList (pairTM M₁ M₂)) (List.map_id _)
      dsimp only [TM2OutputsInTime]
      rw [show (BitstringEncoding.toEncoding (α := α)).encode x = bitEncode x from rfl]
      rw [show (BitstringEncoding.toEncoding (α := β₁ × β₂)).encode (f₁ x, f₂ x) =
        bitEncode (f₁ x, f₂ x) from rfl]
      rw [heq1, heq2]
      exact hfin
  }⟩

-- ============================================================================
-- Section 3: Six small linear-time FinTM2 building blocks
-- ============================================================================

-- 3.1: `fun p : Bool × Bool => if p.1 then p.2 else pol`
private abbrev BiK := Fin 2
private abbrev biIn : BiK := 0
private abbrev biOut : BiK := 1

private def boolIteTM (pol : Bool) : FinTM2 where
  K := BiK
  k₀ := biIn
  k₁ := biOut
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool × Option Bool
  initialState := (none, none)
  m := fun _ =>
    .pop biIn (fun v _ => v)
      (.pop biIn (fun v o => (o, v.2))
        (.pop biIn (fun v _ => v)
          (.pop biIn (fun v o => (v.1, o))
            (.push biOut (fun v => if v.1.getD false then v.2.getD false else pol)
              (.load (fun _ => (none, none)) .halt)))))

private lemma boolIte_isPolyTime (pol : Bool) :
    IsPolyTime (fun p : Bool × Bool => if p.1 then p.2 else pol) := by
  refine ⟨{
    tm := boolIteTM pol
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 1
    outputsFun := fun p => by
      have hgoal : RunsIn (boolIteTM pol)
          (initList (boolIteTM pol) (bitEncode p))
          (some (haltList (boolIteTM pol) (bitEncode (if p.1 then p.2 else pol))))
          ((Polynomial.C 1).eval (bitEncode p).length) := by
        rcases p with ⟨a, b⟩
        have hstep : (boolIteTM pol).step (initList (boolIteTM pol) [true, a, false, b]) =
            some (haltList (boolIteTM pol) [if a then b else pol]) := by
          simp only [boolIteTM, initList, haltList, FinTM2.step, TM2.step, TM2.stepAux]
          congr 1; congr 1
          funext (k : Fin 2); fin_cases k <;> rfl
        have henc1 : bitEncode (a, b) = [true, a, false, b] := rfl
        have henc2 : bitEncode (if a then b else pol) = [if a then b else pol] := rfl
        rw [henc1, henc2, Polynomial.eval_C]
        exact runsIn_one hstep
      have hfin := Classical.choice hgoal
      have heq1 : initList (boolIteTM pol) (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          initList (boolIteTM pol) (bitEncode p) :=
        congrArg (initList (boolIteTM pol)) (List.map_id (bitEncode p))
      have heq2 : Option.map (haltList (boolIteTM pol))
            (some (List.map (Equiv.refl Bool).invFun (bitEncode (if p.1 then p.2 else pol)))) =
          some (haltList (boolIteTM pol) (bitEncode (if p.1 then p.2 else pol))) :=
        congrArg (some ∘ haltList (boolIteTM pol)) (List.map_id _)
      dsimp only [TM2OutputsInTime]
      rw [show (BitstringEncoding.toEncoding (α := Bool × Bool)).encode p = bitEncode p from rfl]
      rw [show (BitstringEncoding.toEncoding (α := Bool)).encode _ = bitEncode _ from rfl]
      rw [heq1, heq2]
      exact hfin
  }⟩

-- 3.2: `Prod.fst : List Bool × List Bool → List Bool`
private inductive FstΛ : Type | read | drain | rev deriving DecidableEq
private instance : Fintype FstΛ := by
  let e : FstΛ ≃ Fin 3 :=
    { toFun := fun | .read => 0 | .drain => 1 | .rev => 2
      invFun := fun | ⟨0, _⟩ => .read | ⟨1, _⟩ => .drain | ⟨2, _⟩ => .rev
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  exact Fintype.ofEquiv _ e.symm

private abbrev FstK := Fin 3
private abbrev fkIn : FstK := 0
private abbrev fkRev : FstK := 1
private abbrev fkOut : FstK := 2

private def fstTM : FinTM2 where
  K := FstK
  k₀ := fkIn
  k₁ := fkOut
  Γ := fun _ => Bool
  Λ := FstΛ
  main := .read
  σ := Option Bool
  initialState := none
  m
  | .read =>
    .pop fkIn (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.pop fkIn (fun _ o => o)
          (.push fkRev (fun v => v.getD false) (.goto fun _ => .read)))
        (.goto fun _ => .drain))
  | .drain =>
    .pop fkIn (fun _ o => o)
      (.branch Option.isSome (.goto fun _ => .drain) (.goto fun _ => .rev))
  | .rev =>
    .pop fkRev (fun _ o => o)
      (.branch Option.isSome
        (.push fkOut (fun v => v.getD false) (.goto fun _ => .rev))
        (.load (fun _ => none) .halt))

private def mk3Stk (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2

private lemma fst_rev_run (sRev sOut : List Bool) (v : Option Bool) :
    RunsIn fstTM ⟨some .rev, v, mk3Stk [] sRev sOut⟩
      (some (haltList fstTM (sRev.reverse ++ sOut))) (sRev.length + 1) := by
  induction sRev generalizing sOut v with
  | nil =>
    refine runsIn_one ?_
    simp only [fstTM, haltList, FinTM2.step, TM2.step, TM2.stepAux, mk3Stk, List.head?,
      List.tail_nil, Option.isSome_none, cond_false, List.reverse_nil,
      List.nil_append]
    congr 1; congr 1; funext (k : Fin 3); fin_cases k <;> rfl
  | cons b t ih =>
    have hstep : fstTM.step ⟨some .rev, v, mk3Stk [] (b :: t) sOut⟩ =
        some ⟨some .rev, some b, mk3Stk [] t (b :: sOut)⟩ := by
      simp only [fstTM, FinTM2.step, TM2.step, TM2.stepAux, mk3Stk, List.head?, List.tail_cons,
        Option.isSome_some, cond_true, cond_false, Option.getD_some]
      congr 1; congr 1; funext (k : Fin 3); fin_cases k <;> rfl
    have hrest := ih (b :: sOut) (some b)
    have heq : t.reverse ++ (b :: sOut) = (b :: t).reverse ++ sOut := by simp
    exact runsIn_weaken (runsIn_step hstep ((congrArg (fun s =>
      RunsIn fstTM _ (some (haltList fstTM s)) _) heq).mp hrest)) (by simp)

private lemma fst_drain_run (sIn sRev : List Bool) (v : Option Bool) :
    RunsIn fstTM ⟨some .drain, v, mk3Stk sIn sRev []⟩
      (some (haltList fstTM sRev.reverse)) (sIn.length + sRev.length + 2) := by
  induction sIn generalizing v with
  | nil =>
    have hstep : fstTM.step ⟨some .drain, v, mk3Stk [] sRev []⟩ =
        some ⟨some .rev, none, mk3Stk [] sRev []⟩ := by
      simp only [fstTM, FinTM2.step, TM2.step, TM2.stepAux, mk3Stk, List.head?, List.tail_nil,
        Option.isSome_none, cond_false]
      congr 1; congr 1; funext (k : Fin 3); fin_cases k <;> rfl
    have hrev := fst_rev_run sRev [] none
    have heq : sRev.reverse ++ [] = sRev.reverse := by simp
    exact runsIn_weaken (runsIn_step hstep ((congrArg (fun s =>
      RunsIn fstTM _ (some (haltList fstTM s)) _) heq).mp hrev)) (by simp; try omega)
  | cons b t ih =>
    have hstep : fstTM.step ⟨some .drain, v, mk3Stk (b :: t) sRev []⟩ =
        some ⟨some .drain, some b, mk3Stk t sRev []⟩ := by
      simp only [fstTM, FinTM2.step, TM2.step, TM2.stepAux, mk3Stk, List.head?, List.tail_cons,
        Option.isSome_some, cond_true, cond_false]
      congr 1; congr 1; funext (k : Fin 3); fin_cases k <;> rfl
    exact runsIn_weaken (runsIn_step hstep (ih (some b))) (by simp; try omega)

private lemma fst_read_run (l₁ l₂ sRev : List Bool) (v : Option Bool) :
    RunsIn fstTM ⟨some .read, v, mk3Stk (delimit l₁ ++ l₂) sRev []⟩
      (some (haltList fstTM (sRev.reverse ++ l₁))) (2 * l₁.length + l₂.length + sRev.length + 3) := by
  induction l₁ generalizing sRev v with
  | nil =>
    have hstep : fstTM.step ⟨some .read, v, mk3Stk (false :: l₂) sRev []⟩ =
        some ⟨some .drain, some false, mk3Stk l₂ sRev []⟩ := by
      simp only [fstTM, FinTM2.step, TM2.step, TM2.stepAux, mk3Stk, List.head?, List.tail_cons,
        Option.getD_some, cond_false]
      congr 1; congr 1; funext (k : Fin 3); fin_cases k <;> rfl
    have hdr := fst_drain_run l₂ sRev (some false)
    have heq : sRev.reverse = sRev.reverse ++ [] := by simp
    exact runsIn_weaken (runsIn_step hstep ((congrArg (fun s =>
      RunsIn fstTM _ (some (haltList fstTM s)) _) heq).mp hdr)) (by simp; try omega)
  | cons b t ih =>
    have hstep : fstTM.step ⟨some .read, v, mk3Stk (true :: b :: (delimit t ++ l₂)) sRev []⟩ =
        some ⟨some .read, some b, mk3Stk (delimit t ++ l₂) (b :: sRev) []⟩ := by
      simp only [fstTM, FinTM2.step, TM2.step, TM2.stepAux, mk3Stk, List.head?, List.tail_cons,
        Option.getD_some, cond_true, cond_false]
      congr 1; congr 1; funext (k : Fin 3); fin_cases k <;> rfl
    have hrest := ih (b :: sRev) (some b)
    have heq : (b :: sRev).reverse ++ t = sRev.reverse ++ (b :: t) := by simp
    exact runsIn_weaken (runsIn_step hstep ((congrArg (fun s =>
      RunsIn fstTM _ (some (haltList fstTM s)) _) heq).mp hrest)) (by simp; try omega)

private lemma fst_isPolyTime : IsPolyTime (Prod.fst : List Bool × List Bool → List Bool) := by
  refine ⟨{
    tm := fstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
    outputsFun := fun p => by
      have hgoal : RunsIn fstTM
          (initList fstTM (bitEncode p))
          (some (haltList fstTM (bitEncode p.1)))
          ((Polynomial.C 2 * Polynomial.X + Polynomial.C 3).eval (bitEncode p).length) := by
        rcases p with ⟨a, b⟩
        have hinit : initList fstTM (bitEncode (a, b)) =
            ⟨some .read, none, mk3Stk (delimit (bitEncode a) ++ bitEncode b) [] []⟩ := by
          unfold initList; congr 1; funext (k : Fin 3); fin_cases k <;> rfl
        rw [hinit]
        have hrun := fst_read_run (bitEncode a) (bitEncode b) [] none
        have heq : ([] : List Bool).reverse ++ bitEncode a = bitEncode a := by simp
        have hrun' := (congrArg (fun s => RunsIn fstTM _ (some (haltList fstTM s)) _) heq).mp hrun
        have hlen : (delimit (bitEncode a)).length = 2 * (bitEncode a).length + 1 := by
          clear hrun hrun' hinit
          induction (bitEncode a) with
          | nil => rfl
          | cons _ _ ih => change (true :: _ :: delimit _).length = _; simp [ih]; omega
        refine runsIn_weaken hrun' ?_
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          bitEncode_pair_eq, List.length_append, List.length_nil, hlen]
        omega
      have hfin := Classical.choice hgoal
      have heq1 : initList fstTM (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          initList fstTM (bitEncode p) := congrArg (initList fstTM) (List.map_id _)
      have heq2 : Option.map (haltList fstTM)
            (some (List.map (Equiv.refl Bool).invFun (bitEncode p.1))) =
          some (haltList fstTM (bitEncode p.1)) :=
        congrArg (some ∘ haltList fstTM) (List.map_id _)
      dsimp only [TM2OutputsInTime]
      rw [show (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode p =
        bitEncode p from rfl]
      rw [show (BitstringEncoding.toEncoding (α := List Bool)).encode p.1 = bitEncode p.1 from rfl]
      rw [heq1, heq2]
      exact hfin
  }⟩

-- 3.3: `Prod.snd : List Bool × List Bool → List Bool`
private inductive SndΛ : Type | skip | copy | rev deriving DecidableEq
private instance : Fintype SndΛ := by
  let e : SndΛ ≃ Fin 3 :=
    { toFun := fun | .skip => 0 | .copy => 1 | .rev => 2
      invFun := fun | ⟨0, _⟩ => .skip | ⟨1, _⟩ => .copy | ⟨2, _⟩ => .rev
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  exact Fintype.ofEquiv _ e.symm

private def sndTM : FinTM2 where
  K := FstK
  k₀ := fkIn
  k₁ := fkOut
  Γ := fun _ => Bool
  Λ := SndΛ
  main := .skip
  σ := Option Bool
  initialState := none
  m
  | .skip =>
    .pop fkIn (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.pop fkIn (fun _ o => o) (.goto fun _ => .skip))
        (.goto fun _ => .copy))
  | .copy =>
    .pop fkIn (fun _ o => o)
      (.branch Option.isSome
        (.push fkRev (fun v => v.getD false) (.goto fun _ => .copy))
        (.goto fun _ => .rev))
  | .rev =>
    .pop fkRev (fun _ o => o)
      (.branch Option.isSome
        (.push fkOut (fun v => v.getD false) (.goto fun _ => .rev))
        (.load (fun _ => none) .halt))

private lemma snd_rev_run (sRev sOut : List Bool) (v : Option Bool) :
    RunsIn sndTM ⟨some .rev, v, mk3Stk [] sRev sOut⟩
      (some (haltList sndTM (sRev.reverse ++ sOut))) (sRev.length + 1) := by
  induction sRev generalizing sOut v with
  | nil =>
    refine runsIn_one ?_
    simp only [sndTM, haltList, FinTM2.step, TM2.step, TM2.stepAux, mk3Stk, List.head?,
      List.tail_nil, Option.isSome_none, cond_false, List.reverse_nil,
      List.nil_append]
    congr 1; congr 1; funext (k : Fin 3); fin_cases k <;> rfl
  | cons b t ih =>
    have hstep : sndTM.step ⟨some .rev, v, mk3Stk [] (b :: t) sOut⟩ =
        some ⟨some .rev, some b, mk3Stk [] t (b :: sOut)⟩ := by
      simp only [sndTM, FinTM2.step, TM2.step, TM2.stepAux, mk3Stk, List.head?, List.tail_cons,
        Option.isSome_some, cond_true, cond_false, Option.getD_some]
      congr 1; congr 1; funext (k : Fin 3); fin_cases k <;> rfl
    have hrest := ih (b :: sOut) (some b)
    have heq : t.reverse ++ (b :: sOut) = (b :: t).reverse ++ sOut := by simp
    exact runsIn_weaken (runsIn_step hstep ((congrArg (fun s =>
      RunsIn sndTM _ (some (haltList sndTM s)) _) heq).mp hrest)) (by simp)

private lemma snd_copy_run (sIn sRev : List Bool) (v : Option Bool) :
    RunsIn sndTM ⟨some .copy, v, mk3Stk sIn sRev []⟩
      (some (haltList sndTM (sRev.reverse ++ sIn))) (2 * sIn.length + sRev.length + 2) := by
  induction sIn generalizing sRev v with
  | nil =>
    have hstep : sndTM.step ⟨some .copy, v, mk3Stk [] sRev []⟩ =
        some ⟨some .rev, none, mk3Stk [] sRev []⟩ := by
      simp only [sndTM, FinTM2.step, TM2.step, TM2.stepAux, mk3Stk, List.head?, List.tail_nil,
        Option.isSome_none, cond_false]
      congr 1; congr 1; funext (k : Fin 3); fin_cases k <;> rfl
    have hrev := snd_rev_run sRev [] none
    exact runsIn_weaken (runsIn_step hstep hrev) (by simp; try omega)
  | cons b t ih =>
    have hstep : sndTM.step ⟨some .copy, v, mk3Stk (b :: t) sRev []⟩ =
        some ⟨some .copy, some b, mk3Stk t (b :: sRev) []⟩ := by
      simp only [sndTM, FinTM2.step, TM2.step, TM2.stepAux, mk3Stk, List.head?, List.tail_cons,
        Option.isSome_some, cond_true, cond_false, Option.getD_some]
      congr 1; congr 1; funext (k : Fin 3); fin_cases k <;> rfl
    have hrest := ih (b :: sRev) (some b)
    have heq : (b :: sRev).reverse ++ t = sRev.reverse ++ (b :: t) := by simp
    exact runsIn_weaken (runsIn_step hstep ((congrArg (fun s =>
      RunsIn sndTM _ (some (haltList sndTM s)) _) heq).mp hrest)) (by simp; try omega)

private lemma snd_skip_run (l₁ l₂ : List Bool) (v : Option Bool) :
    RunsIn sndTM ⟨some .skip, v, mk3Stk (delimit l₁ ++ l₂) [] []⟩
      (some (haltList sndTM l₂)) (l₁.length + 2 * l₂.length + 3) := by
  induction l₁ generalizing v with
  | nil =>
    have hstep : sndTM.step ⟨some .skip, v, mk3Stk (false :: l₂) [] []⟩ =
        some ⟨some .copy, some false, mk3Stk l₂ [] []⟩ := by
      simp only [sndTM, FinTM2.step, TM2.step, TM2.stepAux, mk3Stk, List.head?, List.tail_cons,
        Option.getD_some, cond_false]
      congr 1; congr 1; funext (k : Fin 3); fin_cases k <;> rfl
    have hcp := snd_copy_run l₂ [] (some false)
    have heq : ([] : List Bool).reverse ++ l₂ = l₂ := by simp
    exact runsIn_weaken (runsIn_step hstep ((congrArg (fun s =>
      RunsIn sndTM _ (some (haltList sndTM s)) _) heq).mp hcp)) (by simp; try omega)
  | cons b t ih =>
    have hstep : sndTM.step ⟨some .skip, v, mk3Stk (true :: b :: (delimit t ++ l₂)) [] []⟩ =
        some ⟨some .skip, some b, mk3Stk (delimit t ++ l₂) [] []⟩ := by
      simp only [sndTM, FinTM2.step, TM2.step, TM2.stepAux, mk3Stk, List.head?, List.tail_cons,
        Option.getD_some, cond_true, cond_false]
      congr 1; congr 1; funext (k : Fin 3); fin_cases k <;> rfl
    exact runsIn_weaken (runsIn_step hstep (ih (some b))) (by simp; try omega)

private lemma snd_isPolyTime : IsPolyTime (Prod.snd : List Bool × List Bool → List Bool) := by
  refine ⟨{
    tm := sndTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
    outputsFun := fun p => by
      have hgoal : RunsIn sndTM
          (initList sndTM (bitEncode p))
          (some (haltList sndTM (bitEncode p.2)))
          ((Polynomial.C 2 * Polynomial.X + Polynomial.C 3).eval (bitEncode p).length) := by
        rcases p with ⟨a, b⟩
        have hinit : initList sndTM (bitEncode (a, b)) =
            ⟨some .skip, none, mk3Stk (delimit (bitEncode a) ++ bitEncode b) [] []⟩ := by
          unfold initList; congr 1; funext (k : Fin 3); fin_cases k <;> rfl
        rw [hinit]
        have hrun := snd_skip_run (bitEncode a) (bitEncode b) none
        have hlen : (delimit (bitEncode a)).length = 2 * (bitEncode a).length + 1 := by
          clear hrun hinit
          induction (bitEncode a) with
          | nil => rfl
          | cons _ _ ih => change (true :: _ :: delimit _).length = _; simp [ih]; omega
        refine runsIn_weaken hrun ?_
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          bitEncode_pair_eq, List.length_append, hlen]
        omega
      have hfin := Classical.choice hgoal
      have heq1 : initList sndTM (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          initList sndTM (bitEncode p) := congrArg (initList sndTM) (List.map_id _)
      have heq2 : Option.map (haltList sndTM)
            (some (List.map (Equiv.refl Bool).invFun (bitEncode p.2))) =
          some (haltList sndTM (bitEncode p.2)) :=
        congrArg (some ∘ haltList sndTM) (List.map_id _)
      dsimp only [TM2OutputsInTime]
      rw [show (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode p =
        bitEncode p from rfl]
      rw [show (BitstringEncoding.toEncoding (α := List Bool)).encode p.2 = bitEncode p.2 from rfl]
      rw [heq1, heq2]
      exact hfin
  }⟩

-- 3.4: `fun z : List Bool => (undelimit z).isSome`
private inductive ValidΛ : Type | parse | drain deriving DecidableEq
private instance : Fintype ValidΛ := by
  let e : ValidΛ ≃ Fin 2 :=
    { toFun := fun | .parse => 0 | .drain => 1
      invFun := fun | ⟨0, _⟩ => .parse | ⟨1, _⟩ => .drain
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  exact Fintype.ofEquiv _ e.symm

private def validTM : FinTM2 where
  K := BiK
  k₀ := biIn
  k₁ := biOut
  Γ := fun _ => Bool
  Λ := ValidΛ
  main := .parse
  σ := Option Bool
  initialState := none
  m
  | .parse =>
    .pop biIn (fun _ o => o)
      (.branch Option.isSome
        (.pop biIn (fun _ o => o)
          (.pop biIn (fun v _ => v)
            (.branch (fun v => v.getD false)
              (.pop biIn (fun _ o => o)
                (.branch Option.isSome
                  (.pop biIn (fun _ o => o)
                    (.pop biIn (fun v _ => v) (.goto fun _ => .parse)))
                  (.push biOut (fun _ => false) (.load (fun _ => none) .halt))))
              (.push biOut (fun _ => true) (.goto fun _ => .drain)))))
        (.push biOut (fun _ => false) (.load (fun _ => none) .halt)))
  | .drain =>
    .pop biIn (fun _ o => o)
      (.branch Option.isSome (.goto fun _ => .drain) (.load (fun _ => none) .halt))

private def mk2Stk (s0 s1 : List Bool) : ∀ _ : Fin 2, List Bool
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1

private lemma valid_drain_run (sIn sOut : List Bool) (v : Option Bool) :
    RunsIn validTM ⟨some .drain, v, mk2Stk sIn sOut⟩
      (some (haltList validTM sOut)) (sIn.length + 1) := by
  induction sIn generalizing v with
  | nil =>
    refine runsIn_one ?_
    simp [validTM, Function.update, haltList, FinTM2.step, TM2.step, TM2.stepAux, mk2Stk, List.head?,
      List.tail_nil, Option.isSome_none, cond_false]
    congr 1; congr 1; funext (k : Fin 2); fin_cases k <;> rfl
  | cons b t ih =>
    have hstep : validTM.step ⟨some .drain, v, mk2Stk (b :: t) sOut⟩ =
        some ⟨some .drain, some b, mk2Stk t sOut⟩ := by
      simp [validTM, Function.update, FinTM2.step, TM2.step, TM2.stepAux, mk2Stk, List.head?, List.tail_cons,
        Option.isSome_some, cond_true, cond_false]
      congr 1; congr 1; funext (k : Fin 2); fin_cases k <;> rfl
    exact runsIn_weaken (runsIn_step hstep (ih (some b))) (by simp)

private lemma valid_parse_run (z : List Bool) (v : Option Bool) :
    RunsIn validTM ⟨some .parse, v, mk2Stk (bitEncode z) []⟩
      (some (haltList validTM [(undelimit z).isSome])) (3 * z.length + 2) := by
  generalize hlen : z.length = len
  induction len using Nat.strongRecOn generalizing z v with
  | ind len ih =>
    subst hlen
    cases z with
    | nil =>
      refine runsIn_weaken (runsIn_one ?_) (by simp)
      simp [validTM, Function.update, haltList, FinTM2.step, TM2.step, TM2.stepAux, mk2Stk, bitEncode_list_nil,
        List.head?, List.tail_nil, Option.isSome_none, cond_false, undelimit]
      congr 1; congr 1; funext (k : Fin 2); fin_cases k <;> rfl
    | cons b₁ t₁ =>
      cases b₁ with
      | false =>
        have hstep : validTM.step ⟨some .parse, v, mk2Stk (bitEncode (false :: t₁)) []⟩ =
            some ⟨some .drain, some false, mk2Stk (bitEncode t₁) [true]⟩ := by
          simp [validTM, Function.update, FinTM2.step, TM2.step, TM2.stepAux, mk2Stk, bitEncode_list_cons,
            List.head?, List.tail_cons, Option.isSome_some, Option.getD_some, cond_false]
          congr 1; congr 1; funext (k : Fin 2); fin_cases k <;> rfl
        have hdr := valid_drain_run (bitEncode t₁) [true] (some false)
        have hund : (undelimit (false :: t₁)).isSome = true := rfl
        rw [hund]
        exact runsIn_weaken (runsIn_step hstep hdr) (by simp [bitEncode_list_length]; try omega)
      | true =>
        cases t₁ with
        | nil =>
          refine runsIn_weaken (runsIn_one ?_) (by simp)
          simp [validTM, Function.update, haltList, FinTM2.step, TM2.step, TM2.stepAux, mk2Stk,
            bitEncode_list_cons, bitEncode_list_nil, List.head?, List.tail_cons, List.tail_nil,
            Option.isSome_some, Option.isSome_none, Option.getD_some, cond_false, undelimit]
          congr 1; congr 1; funext (k : Fin 2); fin_cases k <;> rfl
        | cons b₂ t₂ =>
          have hstep : validTM.step ⟨some .parse, v, mk2Stk (bitEncode (true :: b₂ :: t₂)) []⟩ =
              some ⟨some .parse, some b₂, mk2Stk (bitEncode t₂) []⟩ := by
            simp [validTM, Function.update, FinTM2.step, TM2.step, TM2.stepAux, mk2Stk, bitEncode_list_cons,
              List.head?, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true, cond_false]
            congr 1; congr 1; funext (k : Fin 2); fin_cases k <;> rfl
          have hrec := ih t₂.length (by simp) t₂ (some b₂) rfl
          have hund : (undelimit (true :: b₂ :: t₂)).isSome = (undelimit t₂).isSome := by
            simp [undelimit]
          rw [hund]
          exact runsIn_weaken (runsIn_step hstep hrec) (by simp; try omega)

private lemma validUndelimit_isPolyTime :
    IsPolyTime (fun z : List Bool => (undelimit z).isSome) := by
  refine ⟨{
    tm := validTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun z => by
      have hgoal : RunsIn validTM
          (initList validTM (bitEncode z))
          (some (haltList validTM (bitEncode (undelimit z).isSome)))
          ((Polynomial.X + Polynomial.C 2).eval (bitEncode z).length) := by
        have hinit : initList validTM (bitEncode z) = ⟨some .parse, none, mk2Stk (bitEncode z) []⟩ := by
          unfold initList; congr 1; funext (k : Fin 2); fin_cases k <;> rfl
        rw [hinit]
        refine runsIn_weaken (valid_parse_run z none) ?_
        simp [bitEncode_list_length]
      have hfin := Classical.choice hgoal
      have heq1 : initList validTM (List.map (Equiv.refl Bool).invFun (bitEncode z)) =
          initList validTM (bitEncode z) := congrArg (initList validTM) (List.map_id _)
      have heq2 : Option.map (haltList validTM)
            (some (List.map (Equiv.refl Bool).invFun (bitEncode (undelimit z).isSome))) =
          some (haltList validTM (bitEncode (undelimit z).isSome)) :=
        congrArg (some ∘ haltList validTM) (List.map_id _)
      dsimp only [TM2OutputsInTime]
      rw [show (BitstringEncoding.toEncoding (α := List Bool)).encode z = bitEncode z from rfl]
      rw [show (BitstringEncoding.toEncoding (α := Bool)).encode _ = bitEncode _ from rfl]
      rw [heq1, heq2]
      exact hfin
  }⟩

-- 3.5: `splitUndelimit : List Bool → List Bool × List Bool`
private def splitUndelimit (z : List Bool) : List Bool × List Bool :=
  match undelimit z with
  | some p => p
  | none => ([], [])

private inductive SplitΛ : Type | parseU | parseW | emitW | emitU | fail deriving DecidableEq
private instance : Fintype SplitΛ := by
  let e : SplitΛ ≃ Fin 5 :=
    { toFun := fun | .parseU => 0 | .parseW => 1 | .emitW => 2 | .emitU => 3 | .fail => 4
      invFun := fun
        | ⟨0, _⟩ => .parseU | ⟨1, _⟩ => .parseW | ⟨2, _⟩ => .emitW
        | ⟨3, _⟩ => .emitU | ⟨4, _⟩ => .fail
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  exact Fintype.ofEquiv _ e.symm

private abbrev SplitK := Fin 4
private abbrev skIn : SplitK := 0
private abbrev skU : SplitK := 1
private abbrev skW : SplitK := 2
private abbrev skOut : SplitK := 3

private def mk4Stk (s0 s1 s2 s3 : List Bool) : ∀ _ : Fin 4, List Bool
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2
  | ⟨3, _⟩ => s3

private def splitTM : FinTM2 where
  K := SplitK
  k₀ := skIn
  k₁ := skOut
  Γ := fun _ => Bool
  Λ := SplitΛ
  main := .parseU
  σ := Option Bool
  initialState := none
  m
  | .parseU =>
    .pop skIn (fun _ o => o)
      (.branch Option.isSome
        (.pop skIn (fun _ o => o)
          (.pop skIn (fun v _ => v)
            (.branch (fun v => v.getD false)
              (.pop skIn (fun _ o => o)
                (.branch Option.isSome
                  (.pop skIn (fun _ o => o)
                    (.pop skIn (fun v _ => v)
                      (.push skU (fun v => v.getD false) (.goto fun _ => .parseU))))
                  (.goto fun _ => .fail)))
              (.goto fun _ => .parseW))))
        (.goto fun _ => .fail))
  | .parseW =>
    .pop skIn (fun _ o => o)
      (.branch Option.isSome
        (.pop skIn (fun _ o => o)
          (.pop skIn (fun v _ => v)
            (.push skW (fun v => v.getD false) (.goto fun _ => .parseW))))
        (.goto fun _ => .emitW))
  | .emitW =>
    .pop skW (fun _ o => o)
      (.branch Option.isSome
        (.push skOut (fun _ => false)
          (.push skOut (fun v => v.getD false)
            (.push skOut (fun _ => true) (.goto fun _ => .emitW))))
        (.push skOut (fun _ => false) (.goto fun _ => .emitU)))
  | .emitU =>
    .pop skU (fun _ o => o)
      (.branch Option.isSome
        (.push skOut (fun _ => false)
          (.push skOut (fun _ => true)
            (.push skOut (fun v => v.getD false)
              (.push skOut (fun _ => true)
                (.push skOut (fun _ => true)
                  (.push skOut (fun _ => true) (.goto fun _ => .emitU)))))))
        (.load (fun _ => none) .halt))
  | .fail =>
    .pop skU (fun _ o => o)
      (.branch Option.isSome
        (.goto fun _ => .fail)
        (.push skOut (fun _ => false) (.load (fun _ => none) .halt)))

private lemma delimit_bitEncode_cons (b : Bool) (u : List Bool) :
    delimit (bitEncode (b :: u)) = true :: true :: true :: b :: true :: false :: delimit (bitEncode u) :=
  rfl

private lemma split_fail_run (sU : List Bool) (v : Option Bool) :
    RunsIn splitTM ⟨some .fail, v, mk4Stk [] sU [] []⟩
      (some (haltList splitTM [false])) (sU.length + 1) := by
  induction sU generalizing v with
  | nil =>
    refine runsIn_one ?_
    simp [splitTM, Function.update, haltList, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, List.head?,
      List.tail_nil, Option.isSome_none, cond_false]
    congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
  | cons b t ih =>
    have hstep : splitTM.step ⟨some .fail, v, mk4Stk [] (b :: t) [] []⟩ =
        some ⟨some .fail, some b, mk4Stk [] t [] []⟩ := by
      simp [splitTM, Function.update, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, List.head?, List.tail_cons,
        Option.isSome_some, cond_true, cond_false]
      congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
    exact runsIn_weaken (runsIn_step hstep (ih (some b))) (by simp)

private lemma split_emitU_run (sU uTail wEnc : List Bool) (v : Option Bool) :
    RunsIn splitTM ⟨some .emitU, v, mk4Stk [] sU [] (delimit (bitEncode uTail) ++ wEnc)⟩
      (some (haltList splitTM (delimit (bitEncode (sU.reverse ++ uTail)) ++ wEnc))) (sU.length + 1) := by
  induction sU generalizing uTail v with
  | nil =>
    refine runsIn_one ?_
    simp [splitTM, Function.update, haltList, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, List.head?,
      List.tail_nil, Option.isSome_none, cond_false, List.reverse_nil,
      List.nil_append]
    congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
  | cons b t ih =>
    have hstep : splitTM.step ⟨some .emitU, v, mk4Stk [] (b :: t) [] (delimit (bitEncode uTail) ++ wEnc)⟩ =
        some ⟨some .emitU, some b, mk4Stk [] t [] (delimit (bitEncode (b :: uTail)) ++ wEnc)⟩ := by
      simp [splitTM, Function.update, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, List.head?, List.tail_cons,
        Option.isSome_some, Option.getD_some, cond_true, cond_false, delimit_bitEncode_cons, List.cons_append]
      congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
    have hrest := ih (b :: uTail) (some b)
    have heq : t.reverse ++ (b :: uTail) = (b :: t).reverse ++ uTail := by simp
    exact runsIn_weaken (runsIn_step hstep ((congrArg (fun u =>
      RunsIn splitTM _ (some (haltList splitTM (delimit (bitEncode u) ++ wEnc))) _) heq).mp hrest)) (by simp)

private lemma split_emitW_run (sU sW wTail : List Bool) (v : Option Bool) :
    RunsIn splitTM ⟨some .emitW, v, mk4Stk [] sU sW (bitEncode wTail)⟩
      (some (haltList splitTM (delimit (bitEncode sU.reverse) ++ bitEncode (sW.reverse ++ wTail))))
      (sW.length + sU.length + 2) := by
  induction sW generalizing wTail v with
  | nil =>
    have hstep : splitTM.step ⟨some .emitW, v, mk4Stk [] sU [] (bitEncode wTail)⟩ =
        some ⟨some .emitU, none, mk4Stk [] sU [] (delimit (bitEncode ([] : List Bool)) ++ bitEncode wTail)⟩ := by
      simp [splitTM, Function.update, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, List.head?, List.tail_nil,
        Option.isSome_none, cond_false, bitEncode_list_nil, delimit, List.cons_append,
        List.nil_append]
      congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
    have hemitU := split_emitU_run sU [] (bitEncode wTail) none
    have heq : sU.reverse ++ [] = sU.reverse := by simp
    have heq2 : ([] : List Bool).reverse ++ wTail = wTail := by simp
    rw [heq2]
    exact runsIn_weaken (runsIn_step hstep ((congrArg (fun u =>
      RunsIn splitTM _ (some (haltList splitTM (delimit (bitEncode u) ++ bitEncode wTail))) _) heq).mp hemitU))
      (by simp; try omega)
  | cons b t ih =>
    have hstep : splitTM.step ⟨some .emitW, v, mk4Stk [] sU (b :: t) (bitEncode wTail)⟩ =
        some ⟨some .emitW, some b, mk4Stk [] sU t (bitEncode (b :: wTail))⟩ := by
      simp [splitTM, Function.update, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, List.head?, List.tail_cons,
        Option.isSome_some, Option.getD_some, cond_true, cond_false, bitEncode_list_cons]
      congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
    have hrest := ih (b :: wTail) (some b)
    have heq : t.reverse ++ (b :: wTail) = (b :: t).reverse ++ wTail := by simp
    exact runsIn_weaken (runsIn_step hstep ((congrArg (fun w =>
      RunsIn splitTM _ (some (haltList splitTM (delimit (bitEncode sU.reverse) ++ bitEncode w))) _) heq).mp hrest))
      (by simp; try omega)

private lemma split_parseW_run (w sU sW : List Bool) (v : Option Bool) :
    RunsIn splitTM ⟨some .parseW, v, mk4Stk (bitEncode w) sU sW []⟩
      (some (haltList splitTM (delimit (bitEncode sU.reverse) ++ bitEncode (sW.reverse ++ w))))
      (2 * w.length + sW.length + sU.length + 3) := by
  induction w generalizing sW v with
  | nil =>
    have hstep : splitTM.step ⟨some .parseW, v, mk4Stk [] sU sW []⟩ =
        some ⟨some .emitW, none, mk4Stk [] sU sW (bitEncode ([] : List Bool))⟩ := by
      simp [splitTM, Function.update, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, List.head?, List.tail_nil,
        Option.isSome_none, cond_false, bitEncode_list_nil]
      congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
    have hemit := split_emitW_run sU sW [] none
    exact runsIn_weaken (runsIn_step hstep hemit) (by simp; try omega)
  | cons b t ih =>
    have hstep : splitTM.step ⟨some .parseW, v, mk4Stk (bitEncode (b :: t)) sU sW []⟩ =
        some ⟨some .parseW, some b, mk4Stk (bitEncode t) sU (b :: sW) []⟩ := by
      simp [splitTM, Function.update, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, bitEncode_list_cons,
        List.head?, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true, cond_false]
      congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
    have hrest := ih (b :: sW) (some b)
    have heq : (b :: sW).reverse ++ t = sW.reverse ++ (b :: t) := by simp
    exact runsIn_weaken (runsIn_step hstep ((congrArg (fun w' =>
      RunsIn splitTM _ (some (haltList splitTM (delimit (bitEncode sU.reverse) ++ bitEncode w'))) _) heq).mp hrest))
      (by simp; try omega)

private lemma split_parseU_run (z sU : List Bool) (v : Option Bool) :
    RunsIn splitTM ⟨some .parseU, v, mk4Stk (bitEncode z) sU [] []⟩
      (some (haltList splitTM (match undelimit z with
        | some (u, w) => delimit (bitEncode (sU.reverse ++ u)) ++ bitEncode w
        | none => [false])))
      (2 * z.length + sU.length + 4) := by
  generalize hlen : z.length = len
  induction len using Nat.strongRecOn generalizing z sU v with
  | ind len ih =>
    subst hlen
    cases z with
    | nil =>
      have hstep : splitTM.step ⟨some .parseU, v, mk4Stk [] sU [] []⟩ =
          some ⟨some .fail, none, mk4Stk [] sU [] []⟩ := by
        simp [splitTM, Function.update, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, List.head?, List.tail_nil,
          Option.isSome_none, cond_false]
        congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
      exact runsIn_weaken (runsIn_step hstep (split_fail_run sU none)) (by simp; try omega)
    | cons b₁ t₁ =>
      cases b₁ with
      | false =>
        have hstep : splitTM.step ⟨some .parseU, v, mk4Stk (bitEncode (false :: t₁)) sU [] []⟩ =
            some ⟨some .parseW, some false, mk4Stk (bitEncode t₁) sU [] []⟩ := by
          simp [splitTM, Function.update, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, bitEncode_list_cons,
            List.head?, List.tail_cons, Option.isSome_some, Option.getD_some, cond_false]
          congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
        have hpw := split_parseW_run t₁ sU [] (some false)
        have heq : delimit (bitEncode sU.reverse) ++ bitEncode (([] : List Bool).reverse ++ t₁) =
            match undelimit (false :: t₁) with
            | some (u, w) => delimit (bitEncode (sU.reverse ++ u)) ++ bitEncode w
            | none => [false] := by simp [undelimit]
        exact runsIn_weaken (runsIn_step hstep ((congrArg (fun s =>
          RunsIn splitTM _ (some (haltList splitTM s)) _) heq).mp hpw)) (by simp; try omega)
      | true =>
        cases t₁ with
        | nil =>
          have hstep : splitTM.step ⟨some .parseU, v, mk4Stk (bitEncode [true]) sU [] []⟩ =
              some ⟨some .fail, none, mk4Stk [] sU [] []⟩ := by
            simp [splitTM, Function.update, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, bitEncode_list_cons,
              bitEncode_list_nil, List.head?, List.tail_cons, List.tail_nil, Option.isSome_some,
              Option.isSome_none, Option.getD_some, cond_false]
            congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
          exact runsIn_weaken (runsIn_step hstep (split_fail_run sU none)) (by simp; try omega)
        | cons b₂ t₂ =>
          have hstep : splitTM.step ⟨some .parseU, v, mk4Stk (bitEncode (true :: b₂ :: t₂)) sU [] []⟩ =
              some ⟨some .parseU, some b₂, mk4Stk (bitEncode t₂) (b₂ :: sU) [] []⟩ := by
            simp [splitTM, Function.update, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, bitEncode_list_cons,
              List.head?, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true, cond_false]
            congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
          have hrec := ih t₂.length (by simp) t₂ (b₂ :: sU) (some b₂) rfl
          have heq : (match undelimit t₂ with
              | some (u, w) => delimit (bitEncode ((b₂ :: sU).reverse ++ u)) ++ bitEncode w
              | none => [false]) =
              (match undelimit (true :: b₂ :: t₂) with
              | some (u, w) => delimit (bitEncode (sU.reverse ++ u)) ++ bitEncode w
              | none => [false]) := by
            simp only [undelimit]
            cases undelimit t₂ with
            | none => rfl
            | some p => simp
          exact runsIn_weaken (runsIn_step hstep ((congrArg (fun s =>
            RunsIn splitTM _ (some (haltList splitTM s)) _) heq).mp hrec)) (by simp; try omega)

private lemma splitUndelimit_isPolyTime : IsPolyTime splitUndelimit := by
  refine ⟨{
    tm := splitTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 4
    outputsFun := fun z => by
      have hgoal : RunsIn splitTM
          (initList splitTM (bitEncode z))
          (some (haltList splitTM (bitEncode (splitUndelimit z))))
          ((Polynomial.X + Polynomial.C 4).eval (bitEncode z).length) := by
        have hinit : initList splitTM (bitEncode z) =
            ⟨some .parseU, none, mk4Stk (bitEncode z) [] [] []⟩ := by
          unfold initList; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
        rw [hinit]
        have hrun := split_parseU_run z [] none
        have heq : (match undelimit z with
            | some (u, w) => delimit (bitEncode (([] : List Bool).reverse ++ u)) ++ bitEncode w
            | none => [false]) = bitEncode (splitUndelimit z) := by
          unfold splitUndelimit
          cases undelimit z with
          | none => rfl
          | some p => rcases p with ⟨u, w⟩; simp [bitEncode_pair_eq]
        refine runsIn_weaken ((congrArg (fun s =>
          RunsIn splitTM _ (some (haltList splitTM s)) _) heq).mp hrun) ?_
        simp [bitEncode_list_length]; omega
      have hfin := Classical.choice hgoal
      have heq1 : initList splitTM (List.map (Equiv.refl Bool).invFun (bitEncode z)) =
          initList splitTM (bitEncode z) := congrArg (initList splitTM) (List.map_id _)
      have heq2 : Option.map (haltList splitTM)
            (some (List.map (Equiv.refl Bool).invFun (bitEncode (splitUndelimit z)))) =
          some (haltList splitTM (bitEncode (splitUndelimit z))) :=
        congrArg (some ∘ haltList splitTM) (List.map_id _)
      dsimp only [TM2OutputsInTime]
      rw [show (BitstringEncoding.toEncoding (α := List Bool)).encode z = bitEncode z from rfl]
      rw [show (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode _ =
        bitEncode _ from rfl]
      rw [heq1, heq2]
      exact hfin
  }⟩

-- 3.6: `joinDelimit : List Bool × List Bool → List Bool`
private def joinDelimit (p : List Bool × List Bool) : List Bool :=
  delimit p.1 ++ p.2

private inductive JoinΛ : Type | parseY | parseW | emitW | emitY deriving DecidableEq
private instance : Fintype JoinΛ := by
  let e : JoinΛ ≃ Fin 4 :=
    { toFun := fun | .parseY => 0 | .parseW => 1 | .emitW => 2 | .emitY => 3
      invFun := fun | ⟨0, _⟩ => .parseY | ⟨1, _⟩ => .parseW | ⟨2, _⟩ => .emitW | ⟨3, _⟩ => .emitY
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  exact Fintype.ofEquiv _ e.symm

private def joinTM : FinTM2 where
  K := SplitK
  k₀ := skIn
  k₁ := skOut
  Γ := fun _ => Bool
  Λ := JoinΛ
  main := .parseY
  σ := Option Bool
  initialState := none
  m
  | .parseY =>
    .pop skIn (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.pop skIn (fun _ o => o)
          (.pop skIn (fun _ o => o)
            (.pop skIn (fun _ o => o)
              (.pop skIn (fun v _ => v)
                (.pop skIn (fun v _ => v)
                  (.push skU (fun v => v.getD false) (.goto fun _ => .parseY)))))))
        (.goto fun _ => .parseW))
  | .parseW =>
    .pop skIn (fun _ o => o)
      (.branch Option.isSome
        (.pop skIn (fun _ o => o)
          (.pop skIn (fun v _ => v)
            (.push skW (fun v => v.getD false) (.goto fun _ => .parseW))))
        (.goto fun _ => .emitW))
  | .emitW =>
    .pop skW (fun _ o => o)
      (.branch Option.isSome
        (.push skOut (fun _ => false)
          (.push skOut (fun v => v.getD false)
            (.push skOut (fun _ => true) (.goto fun _ => .emitW))))
        (.push skOut (fun _ => false)
          (.push skOut (fun _ => false)
            (.push skOut (fun _ => true) (.goto fun _ => .emitY)))))
  | .emitY =>
    .pop skU (fun _ o => o)
      (.branch Option.isSome
        (.push skOut (fun _ => false)
          (.push skOut (fun v => v.getD false)
            (.push skOut (fun _ => true)
              (.push skOut (fun _ => false)
                (.push skOut (fun _ => true)
                  (.push skOut (fun _ => true) (.goto fun _ => .emitY)))))))
        (.load (fun _ => none) .halt))

private lemma join_emitY_run (sY yTail w : List Bool) (v : Option Bool) :
    RunsIn joinTM ⟨some .emitY, v, mk4Stk [] sY [] (bitEncode (delimit yTail ++ w))⟩
      (some (haltList joinTM (bitEncode (delimit (sY.reverse ++ yTail) ++ w)))) (sY.length + 1) := by
  induction sY generalizing yTail v with
  | nil =>
    refine runsIn_one ?_
    simp only [joinTM, haltList, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, List.head?,
      List.tail_nil, Option.isSome_none, cond_false, List.reverse_nil,
      List.nil_append]
    congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
  | cons b t ih =>
    have hstep : joinTM.step ⟨some .emitY, v, mk4Stk [] (b :: t) [] (bitEncode (delimit yTail ++ w))⟩ =
        some ⟨some .emitY, some b, mk4Stk [] t [] (bitEncode (delimit (b :: yTail) ++ w))⟩ := by
      simp only [joinTM, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, List.head?, List.tail_cons,
        Option.isSome_some, Option.getD_some, cond_true, cond_false, delimit, List.cons_append,
        bitEncode_list_cons]
      congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
    have hrest := ih (b :: yTail) (some b)
    have heq : t.reverse ++ (b :: yTail) = (b :: t).reverse ++ yTail := by simp
    exact runsIn_weaken (runsIn_step hstep ((congrArg (fun y =>
      RunsIn joinTM _ (some (haltList joinTM (bitEncode (delimit y ++ w)))) _) heq).mp hrest)) (by simp)

private lemma join_emitW_run (sY sW wTail : List Bool) (v : Option Bool) :
    RunsIn joinTM ⟨some .emitW, v, mk4Stk [] sY sW (bitEncode wTail)⟩
      (some (haltList joinTM (bitEncode (delimit sY.reverse ++ (sW.reverse ++ wTail)))))
      (sW.length + sY.length + 2) := by
  induction sW generalizing wTail v with
  | nil =>
    have hstep : joinTM.step ⟨some .emitW, v, mk4Stk [] sY [] (bitEncode wTail)⟩ =
        some ⟨some .emitY, none, mk4Stk [] sY [] (bitEncode (delimit ([] : List Bool) ++ wTail))⟩ := by
      simp only [joinTM, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, List.head?, List.tail_nil,
        Option.isSome_none, cond_false, delimit, List.cons_append,
        List.nil_append, bitEncode_list_cons]
      congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
    have hemitY := join_emitY_run sY [] wTail none
    have heq : sY.reverse ++ [] = sY.reverse := by simp
    have heq2 : ([] : List Bool).reverse ++ wTail = wTail := by simp
    rw [heq2]
    exact runsIn_weaken (runsIn_step hstep ((congrArg (fun y =>
      RunsIn joinTM _ (some (haltList joinTM (bitEncode (delimit y ++ wTail)))) _) heq).mp hemitY))
      (by simp; try omega)
  | cons b t ih =>
    have hstep : joinTM.step ⟨some .emitW, v, mk4Stk [] sY (b :: t) (bitEncode wTail)⟩ =
        some ⟨some .emitW, some b, mk4Stk [] sY t (bitEncode (b :: wTail))⟩ := by
      simp only [joinTM, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, List.head?, List.tail_cons,
        Option.isSome_some, Option.getD_some, cond_true, cond_false, bitEncode_list_cons]
      congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
    have hrest := ih (b :: wTail) (some b)
    have heq : t.reverse ++ (b :: wTail) = (b :: t).reverse ++ wTail := by simp
    exact runsIn_weaken (runsIn_step hstep ((congrArg (fun w =>
      RunsIn joinTM _ (some (haltList joinTM (bitEncode (delimit sY.reverse ++ w)))) _) heq).mp hrest))
      (by simp; try omega)

private lemma join_parseW_run (w sY sW : List Bool) (v : Option Bool) :
    RunsIn joinTM ⟨some .parseW, v, mk4Stk (bitEncode w) sY sW []⟩
      (some (haltList joinTM (bitEncode (delimit sY.reverse ++ (sW.reverse ++ w)))))
      (2 * w.length + sW.length + sY.length + 3) := by
  induction w generalizing sW v with
  | nil =>
    have hstep : joinTM.step ⟨some .parseW, v, mk4Stk [] sY sW []⟩ =
        some ⟨some .emitW, none, mk4Stk [] sY sW (bitEncode ([] : List Bool))⟩ := by
      simp only [joinTM, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, List.head?, List.tail_nil,
        Option.isSome_none, cond_false, bitEncode_list_nil]
      congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
    exact runsIn_weaken (runsIn_step hstep (join_emitW_run sY sW [] none)) (by simp; try omega)
  | cons b t ih =>
    have hstep : joinTM.step ⟨some .parseW, v, mk4Stk (bitEncode (b :: t)) sY sW []⟩ =
        some ⟨some .parseW, some b, mk4Stk (bitEncode t) sY (b :: sW) []⟩ := by
      simp only [joinTM, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, bitEncode_list_cons,
        List.head?, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true, cond_false]
      congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
    have hrest := ih (b :: sW) (some b)
    have heq : (b :: sW).reverse ++ t = sW.reverse ++ (b :: t) := by simp
    exact runsIn_weaken (runsIn_step hstep ((congrArg (fun w' =>
      RunsIn joinTM _ (some (haltList joinTM (bitEncode (delimit sY.reverse ++ w')))) _) heq).mp hrest))
      (by simp; try omega)

private lemma join_parseY_run (y w sY : List Bool) (v : Option Bool) :
    RunsIn joinTM ⟨some .parseY, v, mk4Stk (delimit (bitEncode y) ++ bitEncode w) sY [] []⟩
      (some (haltList joinTM (bitEncode (delimit (sY.reverse ++ y) ++ w))))
      (2 * y.length + 2 * w.length + sY.length + 4) := by
  induction y generalizing sY v with
  | nil =>
    have hstep : joinTM.step ⟨some .parseY, v, mk4Stk (false :: bitEncode w) sY [] []⟩ =
        some ⟨some .parseW, some false, mk4Stk (bitEncode w) sY [] []⟩ := by
      simp only [joinTM, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, List.head?, List.tail_cons,
        Option.getD_some, cond_false]
      congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
    have hpw := join_parseW_run w sY [] (some false)
    have heq : delimit sY.reverse ++ (([] : List Bool).reverse ++ w) =
        delimit (sY.reverse ++ []) ++ w := by simp
    exact runsIn_weaken (runsIn_step hstep ((congrArg (fun l =>
      RunsIn joinTM _ (some (haltList joinTM (bitEncode l))) _) heq).mp hpw)) (by simp; try omega)
  | cons b t ih =>
    have hstep : joinTM.step
        ⟨some .parseY, v, mk4Stk (delimit (bitEncode (b :: t)) ++ bitEncode w) sY [] []⟩ =
        some ⟨some .parseY, some b, mk4Stk (delimit (bitEncode t) ++ bitEncode w) (b :: sY) [] []⟩ := by
      simp only [joinTM, FinTM2.step, TM2.step, TM2.stepAux, mk4Stk, delimit_bitEncode_cons,
        List.cons_append, List.head?, List.tail_cons, Option.getD_some, cond_true, cond_false]
      congr 1; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
    have hrest := ih (b :: sY) (some b)
    have heq : (b :: sY).reverse ++ t = sY.reverse ++ (b :: t) := by simp
    exact runsIn_weaken (runsIn_step hstep ((congrArg (fun y' =>
      RunsIn joinTM _ (some (haltList joinTM (bitEncode (delimit y' ++ w)))) _) heq).mp hrest))
      (by simp; try omega)

private lemma joinDelimit_isPolyTime : IsPolyTime joinDelimit := by
  refine ⟨{
    tm := joinTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 4
    outputsFun := fun p => by
      have hgoal : RunsIn joinTM
          (initList joinTM (bitEncode p))
          (some (haltList joinTM (bitEncode (joinDelimit p))))
          ((Polynomial.X + Polynomial.C 4).eval (bitEncode p).length) := by
        rcases p with ⟨y, w⟩
        have hinit : initList joinTM (bitEncode (y, w)) =
            ⟨some .parseY, none, mk4Stk (delimit (bitEncode y) ++ bitEncode w) [] [] []⟩ := by
          unfold initList; congr 1; funext (k : Fin 4); fin_cases k <;> rfl
        rw [hinit]
        have hrun := join_parseY_run y w [] none
        have heq : ([] : List Bool).reverse ++ y = y := by simp
        have hrun' := (congrArg (fun y' =>
          RunsIn joinTM _ (some (haltList joinTM (bitEncode (delimit y' ++ w)))) _) heq).mp hrun
        have hlen : (delimit (bitEncode y)).length = 6 * y.length + 1 := by
          have hd : ∀ l : List Bool, (delimit l).length = 2 * l.length + 1 := by
            intro l; induction l with
            | nil => rfl
            | cons _ _ ih => change (true :: _ :: delimit _).length = _; simp [ih]; omega
          rw [hd (bitEncode y), bitEncode_list_length]; omega
        refine runsIn_weaken hrun' ?_
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, bitEncode_pair_eq,
          List.length_append, bitEncode_list_length, List.length_nil, hlen]
        omega
      have hfin := Classical.choice hgoal
      have heq1 : initList joinTM (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          initList joinTM (bitEncode p) := congrArg (initList joinTM) (List.map_id _)
      have heq2 : Option.map (haltList joinTM)
            (some (List.map (Equiv.refl Bool).invFun (bitEncode (joinDelimit p)))) =
          some (haltList joinTM (bitEncode (joinDelimit p))) :=
        congrArg (some ∘ haltList joinTM) (List.map_id _)
      dsimp only [TM2OutputsInTime]
      rw [show (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode p =
        bitEncode p from rfl]
      rw [show (BitstringEncoding.toEncoding (α := List Bool)).encode _ = bitEncode _ from rfl]
      rw [heq1, heq2]
      exact hfin
  }⟩

-- 3.7: `id : List Bool → List Bool`
private def idTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m := fun _ => .halt

private lemma id_isPolyTime : IsPolyTime (id : List Bool → List Bool) := by
  refine ⟨{
    tm := idTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 1
    outputsFun := fun x => by
      have hgoal : RunsIn idTM (initList idTM (bitEncode x))
          (some (haltList idTM (bitEncode x))) ((Polynomial.C 1).eval (bitEncode x).length) := by
        rw [Polynomial.eval_C]
        refine runsIn_one ?_
        rfl
      have hfin := Classical.choice hgoal
      have heq1 : initList idTM (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
          initList idTM (bitEncode x) := congrArg (initList idTM) (List.map_id _)
      have heq2 : Option.map (haltList idTM)
            (some (List.map (Equiv.refl Bool).invFun (bitEncode x))) =
          some (haltList idTM (bitEncode x)) := congrArg (some ∘ haltList idTM) (List.map_id _)
      dsimp only [TM2OutputsInTime]
      simp only [id_eq]
      rw [show (BitstringEncoding.toEncoding (α := List Bool)).encode x = bitEncode x from rfl]
      rw [heq1, heq2]
      exact hfin
  }⟩

-- ============================================================================
-- Section 4: Polynomial-time TM2 for `lenLePoly p`
-- ============================================================================

private def lenLePoly (p : Polynomial ℕ) (x : List Bool × List Bool) : Bool :=
  decide (x.2.length ≤ p.eval x.1.length)

private def polyMaxCoeff (p : Polynomial ℕ) : ℕ :=
  (Finset.range (p.natDegree + 1)).sup (fun i => p.coeff i)

private lemma coeff_le_polyMaxCoeff (p : Polynomial ℕ) (i : ℕ) (hi : i ≤ p.natDegree) :
    p.coeff i ≤ polyMaxCoeff p :=
  Finset.le_sup (f := fun j => p.coeff j) (Finset.mem_range.mpr (by omega))

private inductive LenΛ (d M : ℕ) : Type
  | parseY
  | parseW
  | addC (k : Fin (d + 1)) (rem : Fin (M + 1))
  | mul (k : Fin d)
  | copy (k : Fin d)
  | rest (k : Fin d)
  | move (k : Fin d)
  | cmp
  | clean (idx : Fin 6)
  deriving DecidableEq

private instance (d M : ℕ) : Fintype (LenΛ d M) := by
  let e : LenΛ d M ≃ (Fin 3 ⊕ (Fin (d + 1) × Fin (M + 1)) ⊕ (Fin 4 × Fin d) ⊕ Fin 6) :=
    { toFun := fun
        | .parseY => Sum.inl 0
        | .parseW => Sum.inl 1
        | .cmp => Sum.inl 2
        | .addC k r => Sum.inr (Sum.inl (k, r))
        | .mul k => Sum.inr (Sum.inr (Sum.inl (0, k)))
        | .copy k => Sum.inr (Sum.inr (Sum.inl (1, k)))
        | .rest k => Sum.inr (Sum.inr (Sum.inl (2, k)))
        | .move k => Sum.inr (Sum.inr (Sum.inl (3, k)))
        | .clean idx => Sum.inr (Sum.inr (Sum.inr idx))
      invFun := fun
        | Sum.inl ⟨0, _⟩ => .parseY
        | Sum.inl ⟨1, _⟩ => .parseW
        | Sum.inl ⟨2, _⟩ => .cmp
        | Sum.inr (Sum.inl (k, r)) => .addC k r
        | Sum.inr (Sum.inr (Sum.inl (⟨0, _⟩, k))) => .mul k
        | Sum.inr (Sum.inr (Sum.inl (⟨1, _⟩, k))) => .copy k
        | Sum.inr (Sum.inr (Sum.inl (⟨2, _⟩, k))) => .rest k
        | Sum.inr (Sum.inr (Sum.inl (⟨3, _⟩, k))) => .move k
        | Sum.inr (Sum.inr (Sum.inr idx)) => .clean idx
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with i | (p | (⟨i, k⟩ | idx))
        · fin_cases i <;> rfl
        · rfl
        · fin_cases i <;> rfl
        · rfl }
  exact Fintype.ofEquiv _ e.symm

private abbrev LenK := Fin 7
private abbrev lkIn : LenK := 0
private abbrev lkY : LenK := 1
private abbrev lkW : LenK := 2
private abbrev lkAcc : LenK := 3
private abbrev lkTmp : LenK := 4
private abbrev lkBak : LenK := 5
private abbrev lkOut : LenK := 6

private abbrev cleanLenStack (idx : Fin 6) : LenK := ⟨idx.1, by omega⟩

private def mk7Stk (s0 s1 s2 s3 s4 s5 s6 : List Bool) : ∀ _ : LenK, List Bool
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2
  | ⟨3, _⟩ => s3
  | ⟨4, _⟩ => s4
  | ⟨5, _⟩ => s5
  | ⟨6, _⟩ => s6

private def lenStmt (p : Polynomial ℕ) :
    LenΛ p.natDegree (polyMaxCoeff p) →
      TM2.Stmt (fun _ : LenK => Bool) (LenΛ p.natDegree (polyMaxCoeff p)) (Option Bool)
  | .parseY =>
    .pop lkIn (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.pop lkIn (fun _ o => o)
          (.pop lkIn (fun _ o => o)
            (.pop lkIn (fun _ o => o)
              (.pop lkIn (fun _ o => o)
                (.pop lkIn (fun _ o => o)
                  (.push lkY (fun _ => true) (.goto fun _ => .parseY)))))))
        (.goto fun _ => .parseW))
  | .parseW =>
    .pop lkIn (fun _ o => o)
      (.branch Option.isSome
        (.pop lkIn (fun _ o => o)
          (.pop lkIn (fun _ o => o)
            (.push lkW (fun _ => true) (.goto fun _ => .parseW))))
        (.goto fun _ => .addC ⟨p.natDegree, by omega⟩
          ⟨p.coeff p.natDegree, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p p.natDegree le_rfl)⟩))
  | .addC k rem =>
    match hrem : rem.1 with
    | 0 =>
      match hk : k.1 with
      | 0 => .goto fun _ => .cmp
      | k' + 1 => .goto fun _ => .mul ⟨k', by omega⟩
    | r' + 1 =>
      .push lkAcc (fun _ => true) (.goto fun _ => .addC k ⟨r', by omega⟩)
  | .mul k =>
    .pop lkAcc (fun _ o => o)
      (.branch Option.isSome (.goto fun _ => .copy k) (.goto fun _ => .move k))
  | .copy k =>
    .pop lkY (fun _ o => o)
      (.branch Option.isSome
        (.push lkBak (fun _ => true) (.push lkTmp (fun _ => true) (.goto fun _ => .copy k)))
        (.goto fun _ => .rest k))
  | .rest k =>
    .pop lkBak (fun _ o => o)
      (.branch Option.isSome
        (.push lkY (fun _ => true) (.goto fun _ => .rest k))
        (.goto fun _ => .mul k))
  | .move k =>
    .pop lkTmp (fun _ o => o)
      (.branch Option.isSome
        (.push lkAcc (fun _ => true) (.goto fun _ => .move k))
        (.goto fun _ => .addC ⟨k.1, by omega⟩
          ⟨p.coeff k.1, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p k.1 (by omega))⟩))
  | .cmp =>
    .pop lkW (fun _ o => o)
      (.branch Option.isSome
        (.pop lkAcc (fun _ o => o)
          (.branch Option.isSome
            (.goto fun _ => .cmp)
            (.push lkOut (fun _ => false) (.goto fun _ => .clean 0))))
        (.push lkOut (fun _ => true) (.goto fun _ => .clean 0)))
  | .clean idx =>
    .pop (cleanLenStack idx) (fun _ o => o)
      (.branch Option.isSome
        (.goto fun _ => .clean idx)
        (if h : idx.1 + 1 < 6 then
          .goto fun _ => .clean ⟨idx.1 + 1, h⟩
        else
          .load (fun _ => none) .halt))

private def lenTM (p : Polynomial ℕ) : FinTM2 where
  K := LenK
  k₀ := lkIn
  k₁ := lkOut
  Γ := fun _ => Bool
  Λ := LenΛ p.natDegree (polyMaxCoeff p)
  main := .parseY
  σ := Option Bool
  initialState := none
  m := lenStmt p

private lemma len_clean_stack (p : Polynomial ℕ) (idx : Fin 6) (v : Option Bool)
    (S : ∀ _ : LenK, List Bool) :
    RunsIn (lenTM p) ⟨some (.clean idx), v, S⟩
      (some ⟨if h : idx.1 + 1 < 6 then some (.clean ⟨idx.1 + 1, h⟩) else none,
        none, Function.update S (cleanLenStack idx) []⟩)
      ((S (cleanLenStack idx)).length + 1) := by
  generalize hs : S (cleanLenStack idx) = l
  induction l generalizing S v with
  | nil =>
    refine runsIn_one ?_
    by_cases h : idx.1 + 1 < 6
    · simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, hs, h]; rfl
    · simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, hs, h]; rfl
  | cons b t ih =>
    have hstep : (lenTM p).step ⟨some (.clean idx), v, S⟩ =
        some ⟨some (.clean idx), some b, Function.update S (cleanLenStack idx) t⟩ := by
      simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, hs]; rfl
    have hrest := ih (some b) (Function.update S (cleanLenStack idx) t) (by simp)
    have hupd : Function.update (Function.update S (cleanLenStack idx) t) (cleanLenStack idx) [] =
        Function.update S (cleanLenStack idx) [] := by
      funext k; by_cases hk : k = cleanLenStack idx <;> simp [Function.update, hk]
    have hrest' := (congrArg (fun S' => RunsIn (lenTM p)
      ⟨some (.clean idx), some b, Function.update S (cleanLenStack idx) t⟩
      (some ⟨if h : idx.1 + 1 < 6 then some (.clean ⟨idx.1 + 1, h⟩) else none, none, S'⟩)
      (t.length + 1)) hupd).mp hrest
    exact runsIn_weaken (runsIn_step hstep hrest') (by simp)

private lemma len_clean_all (p : Polynomial ℕ) (s0 s1 s2 s3 s4 s5 sOut : List Bool) (v : Option Bool) :
    RunsIn (lenTM p) ⟨some (.clean 0), v, mk7Stk s0 s1 s2 s3 s4 s5 sOut⟩
      (some (haltList (lenTM p) sOut))
      (s0.length + s1.length + s2.length + s3.length + s4.length + s5.length + 6) := by
  have h0 := len_clean_stack p 0 v (mk7Stk s0 s1 s2 s3 s4 s5 sOut)
  simp only [show (0 : Fin 6).1 + 1 < 6 by decide, ↓reduceDIte] at h0
  have h0' := (congrArg (fun S => RunsIn (lenTM p) _ (some ⟨some (.clean 1), none, S⟩) _)
    (by funext (k : Fin 7); fin_cases k <;> rfl :
      Function.update (mk7Stk s0 s1 s2 s3 s4 s5 sOut) (cleanLenStack 0) [] =
      mk7Stk [] s1 s2 s3 s4 s5 sOut)).mp h0
  have h1 := len_clean_stack p 1 none (mk7Stk [] s1 s2 s3 s4 s5 sOut)
  simp only [show (1 : Fin 6).1 + 1 < 6 by decide, ↓reduceDIte] at h1
  have h1' := (congrArg (fun S => RunsIn (lenTM p) _ (some ⟨some (.clean 2), none, S⟩) _)
    (by funext (k : Fin 7); fin_cases k <;> rfl :
      Function.update (mk7Stk [] s1 s2 s3 s4 s5 sOut) (cleanLenStack 1) [] =
      mk7Stk [] [] s2 s3 s4 s5 sOut)).mp h1
  have h2 := len_clean_stack p 2 none (mk7Stk [] [] s2 s3 s4 s5 sOut)
  simp only [show (2 : Fin 6).1 + 1 < 6 by decide, ↓reduceDIte] at h2
  have h2' := (congrArg (fun S => RunsIn (lenTM p) _ (some ⟨some (.clean 3), none, S⟩) _)
    (by funext (k : Fin 7); fin_cases k <;> rfl :
      Function.update (mk7Stk [] [] s2 s3 s4 s5 sOut) (cleanLenStack 2) [] =
      mk7Stk [] [] [] s3 s4 s5 sOut)).mp h2
  have h3 := len_clean_stack p 3 none (mk7Stk [] [] [] s3 s4 s5 sOut)
  simp only [show (3 : Fin 6).1 + 1 < 6 by decide, ↓reduceDIte] at h3
  have h3' := (congrArg (fun S => RunsIn (lenTM p) _ (some ⟨some (.clean 4), none, S⟩) _)
    (by funext (k : Fin 7); fin_cases k <;> rfl :
      Function.update (mk7Stk [] [] [] s3 s4 s5 sOut) (cleanLenStack 3) [] =
      mk7Stk [] [] [] [] s4 s5 sOut)).mp h3
  have h4 := len_clean_stack p 4 none (mk7Stk [] [] [] [] s4 s5 sOut)
  simp only [show (4 : Fin 6).1 + 1 < 6 by decide, ↓reduceDIte] at h4
  have h4' := (congrArg (fun S => RunsIn (lenTM p) _ (some ⟨some (.clean 5), none, S⟩) _)
    (by funext (k : Fin 7); fin_cases k <;> rfl :
      Function.update (mk7Stk [] [] [] [] s4 s5 sOut) (cleanLenStack 4) [] =
      mk7Stk [] [] [] [] [] s5 sOut)).mp h4
  have h5 := len_clean_stack p 5 none (mk7Stk [] [] [] [] [] s5 sOut)
  simp only [show ¬ ((5 : Fin 6).1 + 1 < 6) by decide, ↓reduceDIte] at h5
  have h5eq : (⟨none, none, Function.update (mk7Stk [] [] [] [] [] s5 sOut) (cleanLenStack 5) []⟩ :
      (lenTM p).Cfg) = haltList (lenTM p) sOut := by
    unfold haltList; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
  have h5' := (congrArg (fun c => RunsIn (lenTM p) _ (some c) _) h5eq).mp h5
  exact runsIn_weaken (runsIn_trans (runsIn_trans (runsIn_trans (runsIn_trans
    (runsIn_trans h0' h1') h2') h3') h4') h5') (by simp [mk7Stk]; omega)

private lemma len_cmp_run (p : Polynomial ℕ) (sY sW sAcc : List Bool) (v : Option Bool) :
    RunsIn (lenTM p) ⟨some .cmp, v, mk7Stk [] sY sW sAcc [] [] []⟩
      (some (haltList (lenTM p) [decide (sW.length ≤ sAcc.length)]))
      (sY.length + 2 * sW.length + 2 * sAcc.length + 8) := by
  induction sW generalizing sAcc v with
  | nil =>
    have hstep : (lenTM p).step ⟨some .cmp, v, mk7Stk [] sY [] sAcc [] [] []⟩ =
        some ⟨some (.clean 0), none, mk7Stk [] sY [] sAcc [] [] [true]⟩ := by
      simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, mk7Stk, List.head?,
        List.tail_nil, Option.isSome_none, cond_false]
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
    exact runsIn_weaken (runsIn_step hstep (len_clean_all p [] sY [] sAcc [] [] [true] none))
      (by simp; try omega)
  | cons bw tw ih =>
    cases sAcc with
    | nil =>
      have hstep : (lenTM p).step ⟨some .cmp, v, mk7Stk [] sY (bw :: tw) [] [] [] []⟩ =
          some ⟨some (.clean 0), none, mk7Stk [] sY tw [] [] [] [false]⟩ := by
        simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, mk7Stk, List.head?,
          List.tail_cons, List.tail_nil, Option.isSome_some, Option.isSome_none, cond_false, Function.update, show lkAcc ≠ lkW by decide]
        congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
      exact runsIn_weaken (runsIn_step hstep (len_clean_all p [] sY tw [] [] [] [false] none))
        (by simp; try omega)
    | cons ba ta =>
      have hstep : (lenTM p).step ⟨some .cmp, v, mk7Stk [] sY (bw :: tw) (ba :: ta) [] [] []⟩ =
          some ⟨some .cmp, some ba, mk7Stk [] sY tw ta [] [] []⟩ := by
        simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, mk7Stk, List.head?,
          List.tail_cons, Option.isSome_some, cond_true, cond_false, Function.update,
          show lkAcc ≠ lkW by decide]
        congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
      have hrest := ih ta (some ba)
      have hdec : decide ((bw :: tw).length ≤ (ba :: ta).length) = decide (tw.length ≤ ta.length) := by
        simp
      have hrest' := (congrArg (fun b => RunsIn (lenTM p) _
        (some (haltList (lenTM p) [b])) _) hdec.symm).mp hrest
      exact runsIn_weaken (runsIn_step hstep hrest') (by simp; try omega)

private def hornerRem (p : Polynomial ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc + p.coeff 0
  | k + 1, acc => hornerRem p n k ((acc + p.coeff (k + 1)) * n)

private lemma hornerRem_eq (p : Polynomial ℕ) (n k acc : ℕ) :
    hornerRem p n k acc = acc * n ^ k + ∑ j ∈ Finset.range (k + 1), p.coeff j * n ^ j := by
  induction k generalizing acc with
  | zero => simp [hornerRem]
  | succ k ih =>
    simp only [hornerRem, ih, Finset.sum_range_succ, pow_succ]
    ring

private lemma hornerRem_natDegree (p : Polynomial ℕ) (n : ℕ) :
    hornerRem p n p.natDegree 0 = p.eval n := by
  rw [hornerRem_eq, zero_mul, zero_add, Polynomial.eval_eq_sum_range]

private def hornerTime (M n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => M + 1
  | k + 1, acc => (acc + M) * (3 * n + 3) + M + 3 + hornerTime M n k ((acc + M) * n)

private lemma hornerTime_mono_acc (M n k : ℕ) {a b : ℕ} (h : a ≤ b) :
    hornerTime M n k a ≤ hornerTime M n k b := by
  induction k generalizing a b with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [hornerTime]
    have h1 := Nat.mul_le_mul_right (3 * n + 3) (Nat.add_le_add_right h M)
    have h2 := ih (Nat.mul_le_mul_right n (Nat.add_le_add_right h M))
    omega

private lemma hornerTime_le_poly (M n k acc : ℕ) :
    hornerTime M n k acc ≤ (acc + (k + 1) * M + 1) * (k + 1) * (3 * n + 4) * (n + 1) ^ k := by
  induction k generalizing acc with
  | zero => simp only [hornerTime, pow_zero, mul_one, zero_add, one_mul]; nlinarith
  | succ k ih =>
    simp only [hornerTime]
    have hrec := ih ((acc + M) * n)
    have hacc_le : (acc + M) * n + (k + 1) * M + 1 ≤ (acc + (k + 2) * M + 1) * (n + 1) := by
      have : (k + 1) * M ≤ (k + 1) * M * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    have hstep1 : ((acc + M) * n + (k + 1) * M + 1) * (k + 1) * (3 * n + 4) * (n + 1) ^ k ≤
        (acc + (k + 2) * M + 1) * (k + 1) * (3 * n + 4) * (n + 1) ^ (k + 1) := by
      rw [pow_succ']
      calc ((acc + M) * n + (k + 1) * M + 1) * (k + 1) * (3 * n + 4) * (n + 1) ^ k
          ≤ ((acc + (k + 2) * M + 1) * (n + 1)) * (k + 1) * (3 * n + 4) * (n + 1) ^ k := by
            gcongr
        _ = (acc + (k + 2) * M + 1) * (k + 1) * (3 * n + 4) * ((n + 1) * (n + 1) ^ k) := by ring
    have hstep2 : (acc + M) * (3 * n + 3) + M + 3 ≤
        (acc + (k + 2) * M + 1) * 1 * (3 * n + 4) * (n + 1) ^ (k + 1) := by
      have hpow1 : 1 ≤ (n + 1) ^ (k + 1) := Nat.one_le_pow (k + 1) (n + 1) (by omega)
      have h0 : (acc + M) * (3 * n + 3) + M + 3 ≤ (acc + (k + 2) * M + 1) * (3 * n + 4) := by
        have : M ≤ (k + 1) * M := Nat.le_mul_of_pos_left M (by omega)
        nlinarith
      calc (acc + M) * (3 * n + 3) + M + 3
          ≤ (acc + (k + 2) * M + 1) * (3 * n + 4) := h0
        _ = (acc + (k + 2) * M + 1) * 1 * (3 * n + 4) * 1 := by ring
        _ ≤ (acc + (k + 2) * M + 1) * 1 * (3 * n + 4) * (n + 1) ^ (k + 1) :=
            Nat.mul_le_mul_left _ hpow1
    have hsum : (acc + (k + 2) * M + 1) * 1 * (3 * n + 4) * (n + 1) ^ (k + 1) +
        (acc + (k + 2) * M + 1) * (k + 1) * (3 * n + 4) * (n + 1) ^ (k + 1) =
        (acc + (k + 2) * M + 1) * (k + 2) * (3 * n + 4) * (n + 1) ^ (k + 1) := by ring
    exact le_trans (Nat.add_le_add hstep2 (le_trans hrec hstep1)) (le_of_eq hsum)

private lemma len_copy_run (p : Polynomial ℕ) (k : Fin p.natDegree)
    (sY sW sAcc sTmp sBak : List Bool) (v : Option Bool) :
    ∃ sTmp' sBak' v',
      sTmp'.length = sTmp.length + sY.length ∧
      sBak'.length = sBak.length + sY.length ∧
      RunsIn (lenTM p)
        ⟨some (.copy k), v, mk7Stk [] sY sW sAcc sTmp sBak []⟩
        (some ⟨some (.rest k), v', mk7Stk [] [] sW sAcc sTmp' sBak' []⟩)
        (sY.length + 1) := by
  induction sY generalizing sTmp sBak v with
  | nil =>
    refine ⟨sTmp, sBak, none, by simp, by simp, runsIn_one ?_⟩
    simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, mk7Stk, List.head?,
      List.tail_nil, Option.isSome_none, cond_false]
    congr 1; congr 1; funext (j : Fin 7); fin_cases j <;> rfl
  | cons b t ih =>
    have hstep : (lenTM p).step ⟨some (.copy k), v, mk7Stk [] (b :: t) sW sAcc sTmp sBak []⟩ =
        some ⟨some (.copy k), some b, mk7Stk [] t sW sAcc (true :: sTmp) (true :: sBak) []⟩ := by
      simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, mk7Stk, List.head?,
        List.tail_cons, Option.isSome_some, cond_true, cond_false, Function.update,
        show lkTmp ≠ lkBak by decide, show lkTmp ≠ lkY by decide, show lkBak ≠ lkY by decide]
      congr 1; congr 1; funext (j : Fin 7); fin_cases j <;> rfl
    obtain ⟨sTmp', sBak', v', h1, h2, hrest⟩ := ih (true :: sTmp) (true :: sBak) (some b)
    exact ⟨sTmp', sBak', v', by simp [h1]; omega, by simp [h2]; omega,
      runsIn_weaken (runsIn_step hstep hrest) (by simp)⟩

private lemma len_rest_run (p : Polynomial ℕ) (k : Fin p.natDegree)
    (sY sW sAcc sTmp sBak : List Bool) (v : Option Bool) :
    ∃ sY' v',
      sY'.length = sY.length + sBak.length ∧
      RunsIn (lenTM p)
        ⟨some (.rest k), v, mk7Stk [] sY sW sAcc sTmp sBak []⟩
        (some ⟨some (.mul k), v', mk7Stk [] sY' sW sAcc sTmp [] []⟩)
        (sBak.length + 1) := by
  induction sBak generalizing sY v with
  | nil =>
    refine ⟨sY, none, by simp, runsIn_one ?_⟩
    simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, mk7Stk, List.head?,
      List.tail_nil, Option.isSome_none, cond_false]
    congr 1; congr 1; funext (j : Fin 7); fin_cases j <;> rfl
  | cons b t ih =>
    have hstep : (lenTM p).step ⟨some (.rest k), v, mk7Stk [] sY sW sAcc sTmp (b :: t) []⟩ =
        some ⟨some (.rest k), some b, mk7Stk [] (true :: sY) sW sAcc sTmp t []⟩ := by
      simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, mk7Stk, List.head?,
        List.tail_cons, Option.isSome_some, cond_true, cond_false, Function.update,
        show lkY ≠ lkBak by decide]
      congr 1; congr 1; funext (j : Fin 7); fin_cases j <;> rfl
    obtain ⟨sY', v', h1, hrest⟩ := ih (true :: sY) (some b)
    exact ⟨sY', v', by simp [h1]; omega, runsIn_weaken (runsIn_step hstep hrest) (by simp)⟩

private lemma len_move_run (p : Polynomial ℕ) (k : Fin p.natDegree)
    (sY sW sAcc sTmp : List Bool) (v : Option Bool) :
    ∃ sAcc' v',
      sAcc'.length = sAcc.length + sTmp.length ∧
      RunsIn (lenTM p)
        ⟨some (.move k), v, mk7Stk [] sY sW sAcc sTmp [] []⟩
        (some ⟨some (.addC ⟨k.1, by omega⟩
          ⟨p.coeff k.1, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p k.1 (by omega))⟩),
          v', mk7Stk [] sY sW sAcc' [] [] []⟩)
        (sTmp.length + 1) := by
  induction sTmp generalizing sAcc v with
  | nil =>
    refine ⟨sAcc, none, by simp, runsIn_one ?_⟩
    simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, mk7Stk, List.head?,
      List.tail_nil, Option.isSome_none, cond_false]
    congr 1; congr 1; funext (j : Fin 7); fin_cases j <;> rfl
  | cons b t ih =>
    have hstep : (lenTM p).step ⟨some (.move k), v, mk7Stk [] sY sW sAcc (b :: t) [] []⟩ =
        some ⟨some (.move k), some b, mk7Stk [] sY sW (true :: sAcc) t [] []⟩ := by
      simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, mk7Stk, List.head?,
        List.tail_cons, Option.isSome_some, cond_true, cond_false, Function.update,
        show lkAcc ≠ lkTmp by decide]
      congr 1; congr 1; funext (j : Fin 7); fin_cases j <;> rfl
    obtain ⟨sAcc', v', h1, hrest⟩ := ih (true :: sAcc) (some b)
    exact ⟨sAcc', v', by simp [h1]; omega, runsIn_weaken (runsIn_step hstep hrest) (by simp)⟩

private lemma len_mul_run (p : Polynomial ℕ) (k : Fin p.natDegree)
    (sY sW sAcc sTmp : List Bool) (v : Option Bool) :
    ∃ sY' sAcc' v',
      sY'.length = sY.length ∧
      sAcc'.length = sTmp.length + sAcc.length * sY.length ∧
      RunsIn (lenTM p)
        ⟨some (.mul k), v, mk7Stk [] sY sW sAcc sTmp [] []⟩
        (some ⟨some (.addC ⟨k.1, by omega⟩
          ⟨p.coeff k.1, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p k.1 (by omega))⟩),
          v', mk7Stk [] sY' sW sAcc' [] [] []⟩)
        (sAcc.length * (2 * sY.length + 3) + (sTmp.length + sAcc.length * sY.length) + 2) := by
  induction sAcc generalizing sY sTmp v with
  | nil =>
    have hstep : (lenTM p).step ⟨some (.mul k), v, mk7Stk [] sY sW [] sTmp [] []⟩ =
        some ⟨some (.move k), none, mk7Stk [] sY sW [] sTmp [] []⟩ := by
      simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, mk7Stk, List.head?,
        List.tail_nil, Option.isSome_none, cond_false]
      congr 1; congr 1; funext (j : Fin 7); fin_cases j <;> rfl
    obtain ⟨sAcc', v', hlen, hmove⟩ := len_move_run p k sY sW [] sTmp none
    exact ⟨sY, sAcc', v', rfl, by simpa using hlen,
      runsIn_weaken (runsIn_step hstep hmove) (by simp; try omega)⟩
  | cons b t ih =>
    have hstep : (lenTM p).step ⟨some (.mul k), v, mk7Stk [] sY sW (b :: t) sTmp [] []⟩ =
        some ⟨some (.copy k), some b, mk7Stk [] sY sW t sTmp [] []⟩ := by
      simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, mk7Stk, List.head?,
        List.tail_cons, Option.isSome_some, cond_true, cond_false]
      congr 1; congr 1; funext (j : Fin 7); fin_cases j <;> rfl
    obtain ⟨sTmp₁, sBak₁, v₁, htmp₁, hbak₁, hcopy⟩ := len_copy_run p k sY sW t sTmp [] (some b)
    obtain ⟨sY₁, v₂, hy₁, hrest⟩ := len_rest_run p k [] sW t sTmp₁ sBak₁ v₁
    obtain ⟨sY', sAcc', v', hy', hacc', hrec⟩ := ih sY₁ sTmp₁ v₂
    have hy1_eq : sY₁.length = sY.length := by simp at hy₁ hbak₁; omega
    have hacc_eq : sAcc'.length = sTmp.length + (t.length + 1) * sY.length := by
      rw [hacc', htmp₁, hy1_eq]; ring
    have hall := runsIn_trans (runsIn_trans (runsIn_one hstep) hcopy) (runsIn_trans hrest hrec)
    refine ⟨sY', sAcc', v', by omega, by simpa using hacc_eq, runsIn_weaken hall ?_⟩
    simp only [List.length_cons]
    rw [hy1_eq, htmp₁, show sBak₁.length = sY.length by simpa using hbak₁]
    nlinarith

private lemma len_addC_rem_run (p : Polynomial ℕ) (k : Fin (p.natDegree + 1))
    (rem : Fin (polyMaxCoeff p + 1)) (sY sW sAcc : List Bool) (v : Option Bool) :
    ∃ sAcc',
      sAcc'.length = sAcc.length + rem.1 ∧
      RunsIn (lenTM p)
        ⟨some (.addC k rem), v, mk7Stk [] sY sW sAcc [] [] []⟩
        (some ⟨some (.addC k ⟨0, by omega⟩), v, mk7Stk [] sY sW sAcc' [] [] []⟩)
        rem.1 := by
  obtain ⟨r, hr⟩ := rem
  induction r generalizing sAcc with
  | zero => exact ⟨sAcc, by simp, runsIn_refl _ _⟩
  | succ r ih =>
    have hstep : (lenTM p).step ⟨some (.addC k ⟨r + 1, hr⟩), v, mk7Stk [] sY sW sAcc [] [] []⟩ =
        some ⟨some (.addC k ⟨r, by omega⟩), v, mk7Stk [] sY sW (true :: sAcc) [] [] []⟩ := by
      simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, mk7Stk]
      congr 1; congr 1; funext (j : Fin 7); fin_cases j <;> rfl
    obtain ⟨sAcc', hlen, hrest⟩ := ih (true :: sAcc) (by omega)
    exact ⟨sAcc', by simp [hlen]; omega, runsIn_step hstep hrest⟩

private lemma len_horner_run (p : Polynomial ℕ) :
    ∀ (k : ℕ) (hk : k ≤ p.natDegree) (sY sW sAcc : List Bool) (v : Option Bool),
    ∃ sY' sAcc' v',
      sY'.length = sY.length ∧
      sAcc'.length = hornerRem p sY.length k sAcc.length ∧
      RunsIn (lenTM p)
        ⟨some (.addC ⟨k, by omega⟩
          ⟨p.coeff k, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p k hk)⟩),
          v, mk7Stk [] sY sW sAcc [] [] []⟩
        (some ⟨some .cmp, v', mk7Stk [] sY' sW sAcc' [] [] []⟩)
        (hornerTime (polyMaxCoeff p) sY.length k sAcc.length) := by
  intro k
  induction k with
  | zero =>
    intro hk sY sW sAcc v
    obtain ⟨sAcc₁, hlen₁, hadd⟩ := len_addC_rem_run p ⟨0, by omega⟩
      ⟨p.coeff 0, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p 0 hk)⟩ sY sW sAcc v
    have hstep : (lenTM p).step
        ⟨some (.addC ⟨0, by omega⟩ ⟨0, by omega⟩), v, mk7Stk [] sY sW sAcc₁ [] [] []⟩ =
        some ⟨some .cmp, v, mk7Stk [] sY sW sAcc₁ [] [] []⟩ := by
      rfl
    have hc0 : p.coeff 0 ≤ polyMaxCoeff p := coeff_le_polyMaxCoeff p 0 hk
    exact ⟨sY, sAcc₁, v, rfl, by simpa [hornerRem] using hlen₁,
      runsIn_weaken (runsIn_trans hadd (runsIn_one hstep)) (by simp only [hornerTime]; omega)⟩
  | succ k ih =>
    intro hk sY sW sAcc v
    obtain ⟨sAcc₁, hlen₁, hadd⟩ := len_addC_rem_run p ⟨k + 1, by omega⟩
      ⟨p.coeff (k + 1), Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p (k + 1) hk)⟩ sY sW sAcc v
    have hstep : (lenTM p).step
        ⟨some (.addC ⟨k + 1, by omega⟩ ⟨0, by omega⟩), v, mk7Stk [] sY sW sAcc₁ [] [] []⟩ =
        some ⟨some (.mul ⟨k, by omega⟩), v, mk7Stk [] sY sW sAcc₁ [] [] []⟩ := by
      rfl
    obtain ⟨sY₂, sAcc₂, v₂, hy₂, hacc₂, hmul⟩ := len_mul_run p ⟨k, by omega⟩ sY sW sAcc₁ [] v
    obtain ⟨sY', sAcc', v', hy', hacc', hrec⟩ := ih (by omega) sY₂ sW sAcc₂ v₂
    have hc : p.coeff (k + 1) ≤ polyMaxCoeff p := coeff_le_polyMaxCoeff p (k + 1) hk
    have hacc1_le : sAcc₁.length ≤ sAcc.length + polyMaxCoeff p := by simp at hlen₁; omega
    have hacc2_eq : sAcc₂.length = (sAcc.length + p.coeff (k + 1)) * sY.length := by
      simpa [hlen₁] using hacc₂
    have hacc2_le : sAcc₂.length ≤ (sAcc.length + polyMaxCoeff p) * sY.length := by
      rw [hacc2_eq]; exact Nat.mul_le_mul_right _ (by omega)
    have hrec_time : hornerTime (polyMaxCoeff p) sY₂.length k sAcc₂.length ≤
        hornerTime (polyMaxCoeff p) sY.length k ((sAcc.length + polyMaxCoeff p) * sY.length) := by
      rw [hy₂]; exact hornerTime_mono_acc _ _ _ hacc2_le
    have hall := runsIn_trans (runsIn_trans hadd (runsIn_one hstep)) (runsIn_trans hmul hrec)
    refine ⟨sY', sAcc', v', by omega, by rw [hacc', hy₂, hacc2_eq]; rfl, runsIn_weaken hall ?_⟩
    simp only [hornerTime, List.length_nil, zero_add]
    have hmul_le : sAcc₁.length * (2 * sY.length + 3) + sAcc₁.length * sY.length ≤
        (sAcc.length + polyMaxCoeff p) * (3 * sY.length + 3) := by nlinarith
    omega

private lemma len_parseW_run (p : Polynomial ℕ) (w sY sW : List Bool) (v : Option Bool) :
    ∃ sW',
      sW'.length = sW.length + w.length ∧
      RunsIn (lenTM p) ⟨some .parseW, v, mk7Stk (bitEncode w) sY sW [] [] [] []⟩
        (some ⟨some (.addC ⟨p.natDegree, by omega⟩
          ⟨p.coeff p.natDegree, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p p.natDegree le_rfl)⟩),
          none, mk7Stk [] sY sW' [] [] [] []⟩)
        (w.length + 1) := by
  induction w generalizing sW v with
  | nil =>
    refine ⟨sW, by simp, runsIn_one ?_⟩
    simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, mk7Stk, bitEncode_list_nil,
      List.head?, List.tail_nil, Option.isSome_none, cond_false]
    congr 1; congr 1; funext (j : Fin 7); fin_cases j <;> rfl
  | cons b t ih =>
    have hstep : (lenTM p).step
        ⟨some .parseW, v, mk7Stk (bitEncode (b :: t)) sY sW [] [] [] []⟩ =
        some ⟨some .parseW, some false, mk7Stk (bitEncode t) sY (true :: sW) [] [] [] []⟩ := by
      simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, mk7Stk, bitEncode_list_cons,
        List.head?, List.tail_cons, Option.isSome_some, cond_true, cond_false, Function.update,
        show lkW ≠ lkIn by decide]
      congr 1; congr 1; funext (j : Fin 7); fin_cases j <;> rfl
    obtain ⟨sW', hlen, hrest⟩ := ih (true :: sW) (some false)
    exact ⟨sW', by simp [hlen]; omega, runsIn_weaken (runsIn_step hstep hrest) (by simp)⟩

private lemma len_parseY_run (p : Polynomial ℕ) (y w sY : List Bool) (v : Option Bool) :
    ∃ sY',
      sY'.length = sY.length + y.length ∧
      RunsIn (lenTM p)
        ⟨some .parseY, v, mk7Stk (delimit (bitEncode y) ++ bitEncode w) sY [] [] [] [] []⟩
        (some ⟨some .parseW, some false, mk7Stk (bitEncode w) sY' [] [] [] [] []⟩)
        (y.length + 1) := by
  induction y generalizing sY v with
  | nil =>
    refine ⟨sY, by simp, runsIn_one ?_⟩
    simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, mk7Stk, bitEncode_list_nil,
      delimit, List.cons_append, List.nil_append, List.head?, List.tail_cons, Option.getD_some,
      cond_false]
    congr 1; congr 1; funext (j : Fin 7); fin_cases j <;> rfl
  | cons b t ih =>
    have hstep : (lenTM p).step
        ⟨some .parseY, v, mk7Stk (delimit (bitEncode (b :: t)) ++ bitEncode w) sY [] [] [] [] []⟩ =
        some ⟨some .parseY, some false,
          mk7Stk (delimit (bitEncode t) ++ bitEncode w) (true :: sY) [] [] [] [] []⟩ := by
      simp [lenTM, FinTM2.step, TM2.step, lenStmt, TM2.stepAux, mk7Stk, delimit_bitEncode_cons,
        List.cons_append, List.head?, List.tail_cons, Option.getD_some, cond_true, cond_false, Function.update,
        show lkY ≠ lkIn by decide]
      congr 1; congr 1; funext (j : Fin 7); fin_cases j <;> rfl
    obtain ⟨sY', hlen, hrest⟩ := ih (true :: sY) (some false)
    exact ⟨sY', by simp [hlen]; omega, runsIn_weaken (runsIn_step hstep hrest) (by simp)⟩

private lemma lenLePoly_isPolyTime (p : Polynomial ℕ) : IsPolyTime (lenLePoly p) := by
  let d := p.natDegree
  let M := polyMaxCoeff p
  let T : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X +
    Polynomial.C 2 * p +
    Polynomial.C (((d + 1) * M + 1) * (d + 1)) *
      (Polynomial.C 3 * Polynomial.X + Polynomial.C 4) *
      (Polynomial.X + Polynomial.C 1) ^ d +
    Polynomial.C 12
  refine ⟨{
    tm := lenTM p
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun x => by
      have hgoal : RunsIn (lenTM p)
          (initList (lenTM p) (bitEncode x))
          (some (haltList (lenTM p) (bitEncode (lenLePoly p x))))
          (T.eval (bitEncode x).length) := by
        rcases x with ⟨y, w⟩
        have hinit : initList (lenTM p) (bitEncode (y, w)) =
            ⟨some .parseY, none, mk7Stk (delimit (bitEncode y) ++ bitEncode w) [] [] [] [] [] []⟩ := by
          unfold initList; congr 1; funext (j : Fin 7); fin_cases j <;> rfl
        rw [hinit]
        obtain ⟨sY, hy_len, hpy⟩ := len_parseY_run p y w [] none
        obtain ⟨sW, hw_len, hpw⟩ := len_parseW_run p w sY [] (some false)
        obtain ⟨sY', sAcc', v', hy', hacc', hhorner⟩ := len_horner_run p d le_rfl sY sW [] none
        have hcmp := len_cmp_run p sY' sW sAcc' v'
        have hy_eq : sY.length = y.length := by simpa using hy_len
        have hw_eq : sW.length = w.length := by simpa using hw_len
        have hacc_eq : sAcc'.length = p.eval y.length := by
          rw [hacc', hy_eq, List.length_nil, hornerRem_natDegree]
        have hdec : decide (sW.length ≤ sAcc'.length) = lenLePoly p (y, w) := by
          simp [lenLePoly, hw_eq, hacc_eq]
        have hcmp' := (congrArg (fun b => RunsIn (lenTM p) _
          (some (haltList (lenTM p) [b])) _) hdec).mp hcmp
        have hall := runsIn_trans (runsIn_trans hpy hpw) (runsIn_trans hhorner hcmp')
        have hN : (bitEncode (y, w)).length = 6 * y.length + 1 + 3 * w.length := by
          have hd : ∀ l : List Bool, (delimit l).length = 2 * l.length + 1 := by
            intro l; induction l with
            | nil => rfl
            | cons _ _ ih => change (true :: _ :: delimit _).length = _; simp [ih]; omega
          simp [bitEncode_pair_eq, hd, bitEncode_list_length]; omega
        set N := (bitEncode (y, w)).length
        have hy_le : y.length ≤ N := by omega
        have hw_le : w.length ≤ N := by omega
        have hp_le : p.eval y.length ≤ p.eval N := eval_mono_nat p hy_le
        have hht_le : hornerTime M sY.length d ([] : List Bool).length ≤
            ((d + 1) * M + 1) * (d + 1) * (3 * N + 4) * (N + 1) ^ d := by
          rw [hy_eq, List.length_nil]
          have h1 := hornerTime_le_poly M y.length d 0
          simp only [zero_add] at h1
          have h2 : (3 * y.length + 4) * (y.length + 1) ^ d ≤ (3 * N + 4) * (N + 1) ^ d :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) d)
          calc hornerTime M y.length d 0
              ≤ ((d + 1) * M + 1) * (d + 1) * (3 * y.length + 4) * (y.length + 1) ^ d := h1
            _ = (((d + 1) * M + 1) * (d + 1)) * ((3 * y.length + 4) * (y.length + 1) ^ d) := by ring
            _ ≤ (((d + 1) * M + 1) * (d + 1)) * ((3 * N + 4) * (N + 1) ^ d) :=
                Nat.mul_le_mul_left _ h2
            _ = ((d + 1) * M + 1) * (d + 1) * (3 * N + 4) * (N + 1) ^ d := by ring
        refine runsIn_weaken hall ?_
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, hy', hy_eq, hw_eq, hacc_eq]
        dsimp only [d, M] at hht_le ⊢
        rw [hy_eq] at hht_le
        omega
      have hfin := Classical.choice hgoal
      have heq1 : initList (lenTM p) (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
          initList (lenTM p) (bitEncode x) := congrArg (initList (lenTM p)) (List.map_id _)
      have heq2 : Option.map (haltList (lenTM p))
            (some (List.map (Equiv.refl Bool).invFun (bitEncode (lenLePoly p x)))) =
          some (haltList (lenTM p) (bitEncode (lenLePoly p x))) :=
        congrArg (some ∘ haltList (lenTM p)) (List.map_id _)
      dsimp only [TM2OutputsInTime]
      rw [show (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode x =
        bitEncode x from rfl]
      rw [show (BitstringEncoding.toEncoding (α := Bool)).encode _ = bitEncode _ from rfl]
      rw [heq1, heq2]
      exact hfin
  }⟩

-- ============================================================================
-- Section 5: Main induction proving `OMA.solution`
-- ============================================================================

private lemma undelimit_delimit_append (u w : List Bool) :
    undelimit (delimit u ++ w) = some (u, w) := by
  induction u with
  | nil => rfl
  | cons b t ih =>
    change undelimit (true :: b :: (delimit t ++ w)) = some (b :: t, w)
    simp [undelimit, ih]

private def inSigmaAux : ℕ → DecisionProblem → Prop :=
  Nat.rec (fun L => L ∈ P)
    (fun _ prev L =>
      ∃ (p : Polynomial ℕ) (M : DecisionProblem),
        prev M ∧
        ∀ x : List Bool, L x = true ↔
          ∃ w : List Bool, w.length ≤ p.eval x.length ∧ M (delimit x ++ w) = false)

private lemma inSigmaAux_guard (m : ℕ) :
    ∀ (L : DecisionProblem) (pred : List Bool → Bool) (g : List Bool → List Bool) (pol : Bool),
      IsPolyTime pred → IsPolyTime g → inSigmaAux m L →
      inSigmaAux m (fun u => if pred u then L (g u) else pol) := by
  induction m with
  | zero =>
    intro L pred g pol hpred hg hL
    change IsPolyTime L at hL
    change IsPolyTime (fun u => if pred u then L (g u) else pol)
    have h1 : IsPolyTime (fun u => (pred u, (L ∘ g) u)) :=
      isPolyTime_pair hpred (isPolyTime_comp hg hL)
    exact isPolyTime_comp h1 (boolIte_isPolyTime pol)
  | succ m ih =>
    intro L pred g pol hpred hg hL
    rcases hL with ⟨p, M, hM, hspec⟩
    obtain ⟨pg, hpg⟩ := isPolyTime_output_len_bound hg
    -- Step 1: Build polynomial-time helper functions
    have hsplit : IsPolyTime splitUndelimit := splitUndelimit_isPolyTime
    have hmapFst : IsPolyTime (fun q : List Bool × List Bool => (g q.1, q.2)) :=
      isPolyTime_pair (isPolyTime_comp fst_isPolyTime hg) snd_isPolyTime
    have hmapSplit : IsPolyTime ((fun q : List Bool × List Bool => (g q.1, q.2)) ∘ splitUndelimit) :=
      isPolyTime_comp hsplit hmapFst
    let g' : List Bool → List Bool :=
      joinDelimit ∘ ((fun q : List Bool × List Bool => (g q.1, q.2)) ∘ splitUndelimit)
    have hg' : IsPolyTime g' := isPolyTime_comp hmapSplit joinDelimit_isPolyTime
    let predLen : List Bool → Bool :=
      (fun q : Bool × Bool => if q.1 then q.2 else false) ∘
        (fun z => ((undelimit z).isSome, (lenLePoly p ∘ ((fun q : List Bool × List Bool => (g q.1, q.2)) ∘ splitUndelimit)) z))
    have hpredLen : IsPolyTime predLen :=
      isPolyTime_comp
        (isPolyTime_pair validUndelimit_isPolyTime (isPolyTime_comp hmapSplit (lenLePoly_isPolyTime p)))
        (boolIte_isPolyTime false)
    -- Step 2: Apply IH to M to get M₁
    let M₁ : DecisionProblem := fun z => if predLen z then M (g' z) else true
    have hM₁ : inSigmaAux m M₁ := ih M predLen g' true hpredLen hg' hM
    -- Step 3: Build pred₂ and apply IH to M₁ (with g := id)
    let pred₂ : List Bool → Bool :=
      (fun q : Bool × Bool => if q.1 then q.2 else pol) ∘
        (fun z => ((undelimit z).isSome, (pred ∘ Prod.fst ∘ splitUndelimit) z))
    have hpred₂ : IsPolyTime pred₂ :=
      isPolyTime_comp
        (isPolyTime_pair validUndelimit_isPolyTime
          (isPolyTime_comp (isPolyTime_comp hsplit fst_isPolyTime) hpred))
        (boolIte_isPolyTime pol)
    let M' : DecisionProblem := fun z => if pred₂ z then M₁ (id z) else !pol
    have hM' : inSigmaAux m M' := ih M₁ pred₂ id (!pol) hpred₂ id_isPolyTime hM₁
    refine ⟨p.comp pg, M', hM', fun u => ?_⟩
    have hM'_eval : ∀ w : List Bool,
        M' (delimit u ++ w) =
          if pred u then
            (if w.length ≤ p.eval (g u).length then M (delimit (g u) ++ w) else true)
          else !pol := by
      intro w
      have hund := undelimit_delimit_append u w
      simp only [M', M₁, pred₂, predLen, g', splitUndelimit, joinDelimit, lenLePoly,
        Function.comp_apply, id_eq, hund, Option.isSome_some, ↓reduceIte, decide_eq_true_eq]
    cases hpu : pred u with
    | true =>
      simp only [hpu, ↓reduceIte]
      rw [hspec (g u)]
      constructor
      · rintro ⟨w, hw, hMw⟩
        refine ⟨w, ?_, ?_⟩
        · have hle : p.eval (g u).length ≤ (p.comp pg).eval u.length := by
            rw [Polynomial.eval_comp]
            exact eval_mono_nat p (hpg u)
          omega
        · rw [hM'_eval w, hpu]; simp [hw, hMw]
      · rintro ⟨w, _, hMw⟩
        rw [hM'_eval w, hpu] at hMw
        simp only [↓reduceIte] at hMw
        by_cases hlen : w.length ≤ p.eval (g u).length
        · simp only [hlen, ↓reduceIte] at hMw
          exact ⟨w, hlen, hMw⟩
        · simp only [hlen, ↓reduceIte, Bool.true_eq_false] at hMw
    | false =>
      cases pol with
      | false =>
        simp only [hpu, Bool.false_eq_true, ↓reduceIte, false_iff, not_exists, not_and]
        intro w _
        rw [hM'_eval w, hpu]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_eq_false, not_false_eq_true]
      | true =>
        simp only [hpu, Bool.false_eq_true, ↓reduceIte, true_iff]
        refine ⟨[], by simp, ?_⟩
        rw [hM'_eval [], hpu]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]

end PHGuardClosure

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R9_H3_R1_H2_R1_H2_R1.H1 :=
  fun m => PHGuardClosure.inSigmaAux_guard m
