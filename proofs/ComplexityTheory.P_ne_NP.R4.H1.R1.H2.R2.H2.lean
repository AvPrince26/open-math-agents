import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H2
-- Credit: @para1lel

/-
# Proof of `ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H2`

Composes polynomial-time `FinTM2` machines for `invert` and `f` to decide
`f (invert p) = p.2.1` in polynomial time.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2.H2Proof

open Computability Turing StateTransition

private abbrev enc (p : ℕ × List Bool × List Bool) : List (Option Bool) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some

/- ### Part 1: General `FinTM2` output-length bound via per-statement push count -/

private def stmtPushes {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      rw [Function.update_self, List.length_cons] at h
      omega
    · rw [Function.update_of_ne hk] at h
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      rw [Function.update_self] at h
      have htl : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · rw [Function.update_of_ne hk] at h
      exact h
  | load f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases f v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f =>
    simp [TM2.stepAux, stmtPushes]
  | halt =>
    simp [TM2.stepAux, stmtPushes]

private def maxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => stmtPushes (tm.m l))

private lemma step_stk_length_le (tm : FinTM2) {c c' : tm.Cfg}
    (hstep : tm.step c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + maxPushes tm := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at hstep
  · simp only [FinTM2.step, TM2.step] at hstep
    injection hstep with hstep
    rw [← hstep]
    have h1 := stepAux_stk_length_le (tm.m l) v S k
    have h2 : stmtPushes (tm.m l) ≤ maxPushes tm := by
      let : Fintype tm.Λ := tm.ΛFin
      exact Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
    dsimp only
    omega

private lemma iterate_stk_length_le (tm : FinTM2) :
    ∀ (t : ℕ) {c c' : tm.Cfg},
      (flip bind tm.step)^[t] (some c) = some c' →
      ∀ k : tm.K, (c'.stk k).length ≤ (c.stk k).length + maxPushes tm * t
  | 0, c, c', h, k => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | t + 1, c, c', h, k => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[t] (tm.step c) = some c' at h
    cases hs : tm.step c with
    | none =>
      rw [hs] at h
      have hnone : ∀ m, (flip bind tm.step)^[m] none = none := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply]; exact ih
      rw [hnone] at h
      cases h
    | some c₁ =>
      rw [hs] at h
      have h1 := step_stk_length_le tm hs k
      have h2 := iterate_stk_length_le tm t h k
      have hmul : maxPushes tm * (t + 1) = maxPushes tm * t + maxPushes tm := by ring
      omega

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  dsimp only [initList]
  split_ifs with h
  · subst h
    simp
  · simp

private lemma haltList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  dsimp only [haltList]
  rw [dif_pos rfl]
  rfl

private lemma haltList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₁)) {k : tm.K} (hk : k ≠ tm.k₁) :
    (haltList tm s).stk k = [] := by
  dsimp only [haltList]
  rw [dif_neg hk]

private lemma output_length_le {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {g : α → β} (c : TM2ComputableInPolyTime ea eb g) (a : α) :
    (eb (g a)).length ≤ (ea a).length + maxPushes c.tm * (c.outputsFun a).steps := by
  have hev := (c.outputsFun a).evals_in_steps
  have hlen := iterate_stk_length_le c.tm (c.outputsFun a).steps hev c.tm.k₁
  rw [haltList_stk_self, List.length_map] at hlen
  have hinit := initList_stk_length_le c.tm (List.map c.inputAlphabet.invFun (ea a)) c.tm.k₁
  rw [List.length_map] at hinit
  omega

private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/- ### Part 2: Iteration combinators -/

private lemma iterate_succ_of_step {σ : Type*} {f : σ → Option σ} {a b c : σ} {k : ℕ}
    (h1 : f a = some b) (h2 : (flip bind f)^[k] (some b) = some c) :
    (flip bind f)^[k + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change (flip bind f)^[k] (f a) = some c
  rw [h1, h2]

private lemma iterate_one {σ : Type*} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    (flip bind f)^[1] (some a) = some b :=
  iterate_succ_of_step h rfl

private lemma iterate_trans {σ : Type*} {f : σ → Option σ} {a b c : σ} {k m : ℕ}
    (h1 : (flip bind f)^[k] (some a) = some b)
    (h2 : (flip bind f)^[m] (some b) = some c) :
    (flip bind f)^[k + m] (some a) = some c := by
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

/- ### Part 3: Composite `FinTM2` construction -/

private inductive AuxK
  | kIn
  | kOut
  | kCopy
  | kYRev
  | kY
  | kRev
  deriving DecidableEq

private def auxKEquiv : AuxK ≃ Fin 6 where
  toFun
    | .kIn => 0
    | .kOut => 1
    | .kCopy => 2
    | .kYRev => 3
    | .kY => 4
    | .kRev => 5
  invFun
    | ⟨0, _⟩ => .kIn
    | ⟨1, _⟩ => .kOut
    | ⟨2, _⟩ => .kCopy
    | ⟨3, _⟩ => .kYRev
    | ⟨4, _⟩ => .kY
    | ⟨5, _⟩ => .kRev
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype AuxK := Fintype.ofEquiv (Fin 6) auxKEquiv.symm

private inductive AuxL
  | scan0
  | scan1
  | scan2
  | restoreIn
  | revY
  | revOut1
  | loadM2
  | cmp
  | drainM2
  | drainY
  deriving DecidableEq

private def auxLEquiv : AuxL ≃ Fin 10 where
  toFun
    | .scan0 => 0
    | .scan1 => 1
    | .scan2 => 2
    | .restoreIn => 3
    | .revY => 4
    | .revOut1 => 5
    | .loadM2 => 6
    | .cmp => 7
    | .drainM2 => 8
    | .drainY => 9
  invFun
    | ⟨0, _⟩ => .scan0
    | ⟨1, _⟩ => .scan1
    | ⟨2, _⟩ => .scan2
    | ⟨3, _⟩ => .restoreIn
    | ⟨4, _⟩ => .revY
    | ⟨5, _⟩ => .revOut1
    | ⟨6, _⟩ => .loadM2
    | ⟨7, _⟩ => .cmp
    | ⟨8, _⟩ => .drainM2
    | ⟨9, _⟩ => .drainY
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype AuxL := Fintype.ofEquiv (Fin 10) auxLEquiv.symm

private abbrev auxΓ : AuxK → Type
  | .kIn => Option Bool
  | .kOut => Bool
  | .kCopy => Option Bool
  | .kYRev => Bool
  | .kY => Bool
  | .kRev => Bool

private abbrev CompK (tm1 tm2 : FinTM2) : Type := AuxK ⊕ (tm1.K ⊕ tm2.K)
private abbrev CompL (tm1 tm2 : FinTM2) : Type := AuxL ⊕ (tm1.Λ ⊕ tm2.Λ)
private abbrev Compσ (tm1 tm2 : FinTM2) : Type :=
  tm1.σ × tm2.σ × Option (Option Bool) × (Option Bool × Option Bool)

private abbrev CompΓ (tm1 tm2 : FinTM2) : CompK tm1 tm2 → Type
  | .inl k => auxΓ k
  | .inr (.inl k) => tm1.Γ k
  | .inr (.inr k) => tm2.Γ k

private def initVar (tm1 tm2 : FinTM2) : Compσ tm1 tm2 :=
  (tm1.initialState, tm2.initialState, none, (none, none))

private def liftStmt1 (tm1 tm2 : FinTM2) :
    TM2.Stmt tm1.Γ tm1.Λ tm1.σ →
      TM2.Stmt (CompΓ tm1 tm2) (CompL tm1 tm2) (Compσ tm1 tm2)
  | .push s f q => .push (.inr (.inl s)) (fun v => f v.1) (liftStmt1 tm1 tm2 q)
  | .peek s f q => .peek (.inr (.inl s)) (fun v o => (f v.1 o, v.2)) (liftStmt1 tm1 tm2 q)
  | .pop s f q => .pop (.inr (.inl s)) (fun v o => (f v.1 o, v.2)) (liftStmt1 tm1 tm2 q)
  | .load f q => .load (fun v => (f v.1, v.2)) (liftStmt1 tm1 tm2 q)
  | .branch f q₁ q₂ =>
    .branch (fun v => f v.1) (liftStmt1 tm1 tm2 q₁) (liftStmt1 tm1 tm2 q₂)
  | .goto f => .goto (fun v => .inr (.inl (f v.1)))
  | .halt => .goto (fun _ => .inl .revOut1)

private def liftStmt2 (tm1 tm2 : FinTM2) :
    TM2.Stmt tm2.Γ tm2.Λ tm2.σ →
      TM2.Stmt (CompΓ tm1 tm2) (CompL tm1 tm2) (Compσ tm1 tm2)
  | .push s f q => .push (.inr (.inr s)) (fun v => f v.2.1) (liftStmt2 tm1 tm2 q)
  | .peek s f q =>
    .peek (.inr (.inr s)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftStmt2 tm1 tm2 q)
  | .pop s f q =>
    .pop (.inr (.inr s)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftStmt2 tm1 tm2 q)
  | .load f q => .load (fun v => (v.1, f v.2.1, v.2.2)) (liftStmt2 tm1 tm2 q)
  | .branch f q₁ q₂ =>
    .branch (fun v => f v.2.1) (liftStmt2 tm1 tm2 q₁) (liftStmt2 tm1 tm2 q₂)
  | .goto f => .goto (fun v => .inr (.inr (f v.2.1)))
  | .halt => .goto (fun _ => .inl .cmp)

private def auxStmt {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f) :
    AuxL → TM2.Stmt (CompΓ ci.tm cf.tm) (CompL ci.tm cf.tm) (Compσ ci.tm cf.tm)
  | .scan0 =>
    .pop (.inl .kIn) (fun v o => (v.1, v.2.1, o, v.2.2.2))
      (.branch (fun v => v.2.2.1.isSome)
        (.push (.inl .kCopy) (fun v => v.2.2.1.getD none)
          (.branch (fun v => (v.2.2.1.getD none).isNone)
            (.goto (fun _ => .inl .scan1))
            (.goto (fun _ => .inl .scan0))))
        (.goto (fun _ => .inl .restoreIn)))
  | .scan1 =>
    .pop (.inl .kIn) (fun v o => (v.1, v.2.1, o, v.2.2.2))
      (.branch (fun v => v.2.2.1.isSome)
        (.push (.inl .kCopy) (fun v => v.2.2.1.getD none)
          (.branch (fun v => (v.2.2.1.getD none).isSome)
            (.push (.inl .kYRev) (fun v => (v.2.2.1.getD none).getD false)
              (.goto (fun _ => .inl .scan1)))
            (.goto (fun _ => .inl .scan2))))
        (.goto (fun _ => .inl .restoreIn)))
  | .scan2 =>
    .pop (.inl .kIn) (fun v o => (v.1, v.2.1, o, v.2.2.2))
      (.branch (fun v => v.2.2.1.isSome)
        (.push (.inl .kCopy) (fun v => v.2.2.1.getD none)
          (.goto (fun _ => .inl .scan2)))
        (.goto (fun _ => .inl .restoreIn)))
  | .restoreIn =>
    .pop (.inl .kCopy) (fun v o => (v.1, v.2.1, o, v.2.2.2))
      (.branch (fun v => v.2.2.1.isSome)
        (.push (.inr (.inl ci.tm.k₀)) (fun v => ci.inputAlphabet.invFun (v.2.2.1.getD none))
          (.goto (fun _ => .inl .restoreIn)))
        (.goto (fun _ => .inl .revY)))
  | .revY =>
    .pop (.inl .kYRev) (fun v o => (v.1, v.2.1, v.2.2.1, (o, v.2.2.2.2)))
      (.branch (fun v => v.2.2.2.1.isSome)
        (.push (.inl .kY) (fun v => v.2.2.2.1.getD false)
          (.goto (fun _ => .inl .revY)))
        (.load (fun _ => initVar ci.tm cf.tm)
          (.goto (fun _ => .inr (.inl ci.tm.main)))))
  | .revOut1 =>
    .pop (.inr (.inl ci.tm.k₁))
      (fun v o => (v.1, v.2.1, v.2.2.1, (o.map ci.outputAlphabet.toFun, v.2.2.2.2)))
      (.branch (fun v => v.2.2.2.1.isSome)
        (.push (.inl .kRev) (fun v => v.2.2.2.1.getD false)
          (.goto (fun _ => .inl .revOut1)))
        (.goto (fun _ => .inl .loadM2)))
  | .loadM2 =>
    .pop (.inl .kRev) (fun v o => (v.1, v.2.1, v.2.2.1, (o, v.2.2.2.2)))
      (.branch (fun v => v.2.2.2.1.isSome)
        (.push (.inr (.inr cf.tm.k₀)) (fun v => cf.inputAlphabet.invFun (v.2.2.2.1.getD false))
          (.goto (fun _ => .inl .loadM2)))
        (.load (fun _ => initVar ci.tm cf.tm)
          (.goto (fun _ => .inr (.inr cf.tm.main)))))
  | .cmp =>
    .pop (.inr (.inr cf.tm.k₁))
      (fun v o => (v.1, v.2.1, v.2.2.1, (o.map cf.outputAlphabet.toFun, v.2.2.2.2)))
      (.pop (.inl .kY) (fun v o => (v.1, v.2.1, v.2.2.1, (v.2.2.2.1, o)))
        (.branch (fun v => v.2.2.2.1 == v.2.2.2.2)
          (.branch (fun v => v.2.2.2.1.isNone)
            (.push (.inl .kOut) (fun _ => true)
              (.load (fun _ => initVar ci.tm cf.tm) .halt))
            (.goto (fun _ => .inl .cmp)))
          (.goto (fun _ => .inl .drainM2))))
  | .drainM2 =>
    .pop (.inr (.inr cf.tm.k₁))
      (fun v o => (v.1, v.2.1, v.2.2.1, (o.map cf.outputAlphabet.toFun, v.2.2.2.2)))
      (.branch (fun v => v.2.2.2.1.isSome)
        (.goto (fun _ => .inl .drainM2))
        (.goto (fun _ => .inl .drainY)))
  | .drainY =>
    .pop (.inl .kY) (fun v o => (v.1, v.2.1, v.2.2.1, (o, v.2.2.2.2)))
      (.branch (fun v => v.2.2.2.1.isSome)
        (.goto (fun _ => .inl .drainY))
        (.push (.inl .kOut) (fun _ => false)
          (.load (fun _ => initVar ci.tm cf.tm) .halt)))

private def compTM {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f) : FinTM2 where
  K := CompK ci.tm cf.tm
  kDecidableEq := inferInstance
  kFin := letI := ci.tm.kFin; letI := cf.tm.kFin; inferInstance
  k₀ := .inl .kIn
  k₁ := .inl .kOut
  Γ := CompΓ ci.tm cf.tm
  Λ := CompL ci.tm cf.tm
  main := .inl .scan0
  ΛFin := letI := ci.tm.ΛFin; letI := cf.tm.ΛFin; inferInstance
  σ := Compσ ci.tm cf.tm
  initialState := initVar ci.tm cf.tm
  σFin := letI := ci.tm.σFin; letI := cf.tm.σFin; inferInstance
  Γk₀Fin := show Fintype (Option Bool) from inferInstance
  m
    | .inl l => auxStmt ci cf l
    | .inr (.inl l) => liftStmt1 ci.tm cf.tm (ci.tm.m l)
    | .inr (.inr l) => liftStmt2 ci.tm cf.tm (cf.tm.m l)

/- ### Part 4: Stack constructors and update lemmas -/

private def mkStk (tm1 tm2 : FinTM2)
    (sIn : List (Option Bool)) (sOut : List Bool) (sCopy : List (Option Bool))
    (sYRev : List Bool) (sY : List Bool) (sRev : List Bool)
    (S1 : ∀ k : tm1.K, List (tm1.Γ k))
    (S2 : ∀ k : tm2.K, List (tm2.Γ k)) :
    ∀ k : CompK tm1 tm2, List (CompΓ tm1 tm2 k)
  | .inl .kIn => sIn
  | .inl .kOut => sOut
  | .inl .kCopy => sCopy
  | .inl .kYRev => sYRev
  | .inl .kY => sY
  | .inl .kRev => sRev
  | .inr (.inl k) => S1 k
  | .inr (.inr k) => S2 k

private def emptyS (tm : FinTM2) : ∀ k : tm.K, List (tm.Γ k) := fun _ => []

private def singleS (tm : FinTM2) (k₀ : tm.K) (l : List (tm.Γ k₀)) :
    ∀ k : tm.K, List (tm.Γ k) :=
  fun k => if h : k = k₀ then h ▸ l else []

private lemma singleS_self (tm : FinTM2) (k₀ : tm.K) (l : List (tm.Γ k₀)) :
    singleS tm k₀ l k₀ = l := by
  simp [singleS]

private lemma update_singleS (tm : FinTM2) (k₀ : tm.K) (l l' : List (tm.Γ k₀)) :
    Function.update (singleS tm k₀ l) k₀ l' = singleS tm k₀ l' := by
  funext k
  by_cases h : k = k₀
  · subst h; simp [singleS]
  · simp [singleS, h]

private lemma singleS_nil (tm : FinTM2) (k₀ : tm.K) :
    singleS tm k₀ [] = emptyS tm := by
  funext k
  by_cases h : k = k₀
  · subst h; simp [singleS, emptyS]
  · simp [singleS, emptyS, h]

private lemma singleS_eq_initList_stk (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    singleS tm tm.k₀ l = (initList tm l).stk := by
  funext k
  dsimp only [singleS, initList]
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma singleS_eq_haltList_stk (tm : FinTM2) (l : List (tm.Γ tm.k₁)) :
    singleS tm tm.k₁ l = (haltList tm l).stk := by
  funext k
  dsimp only [singleS, haltList]
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma update_mkStk_kIn (tm1 tm2 : FinTM2) {inst : DecidableEq (CompK tm1 tm2)}
    (sIn sIn' sCopy : List (Option Bool)) (sOut sYRev sY sRev : List Bool) (S1 S2) :
    @Function.update _ _ inst (mkStk tm1 tm2 sIn sOut sCopy sYRev sY sRev S1 S2) (.inl .kIn) sIn' =
      mkStk tm1 tm2 sIn' sOut sCopy sYRev sY sRev S1 S2 := by
  funext k
  dsimp only [Function.update]
  by_cases h : k = .inl .kIn
  · subst h; rw [dif_pos rfl]; rfl
  · rw [dif_neg h]
    rcases k with k | (k | k)
    · cases k <;> simp_all [mkStk]
    · rfl
    · rfl

private lemma update_mkStk_kOut (tm1 tm2 : FinTM2) {inst : DecidableEq (CompK tm1 tm2)}
    (sIn sCopy : List (Option Bool)) (sOut sOut' sYRev sY sRev : List Bool) (S1 S2) :
    @Function.update _ _ inst (mkStk tm1 tm2 sIn sOut sCopy sYRev sY sRev S1 S2) (.inl .kOut) sOut' =
      mkStk tm1 tm2 sIn sOut' sCopy sYRev sY sRev S1 S2 := by
  funext k
  dsimp only [Function.update]
  by_cases h : k = .inl .kOut
  · subst h; rw [dif_pos rfl]; rfl
  · rw [dif_neg h]
    rcases k with k | (k | k)
    · cases k <;> simp_all [mkStk]
    · rfl
    · rfl

private lemma update_mkStk_kCopy (tm1 tm2 : FinTM2) {inst : DecidableEq (CompK tm1 tm2)}
    (sIn sCopy sCopy' : List (Option Bool)) (sOut sYRev sY sRev : List Bool) (S1 S2) :
    @Function.update _ _ inst (mkStk tm1 tm2 sIn sOut sCopy sYRev sY sRev S1 S2) (.inl .kCopy) sCopy' =
      mkStk tm1 tm2 sIn sOut sCopy' sYRev sY sRev S1 S2 := by
  funext k
  dsimp only [Function.update]
  by_cases h : k = .inl .kCopy
  · subst h; rw [dif_pos rfl]; rfl
  · rw [dif_neg h]
    rcases k with k | (k | k)
    · cases k <;> simp_all [mkStk]
    · rfl
    · rfl

private lemma update_mkStk_kYRev (tm1 tm2 : FinTM2) {inst : DecidableEq (CompK tm1 tm2)}
    (sIn sCopy : List (Option Bool)) (sOut sYRev sYRev' sY sRev : List Bool) (S1 S2) :
    @Function.update _ _ inst (mkStk tm1 tm2 sIn sOut sCopy sYRev sY sRev S1 S2) (.inl .kYRev) sYRev' =
      mkStk tm1 tm2 sIn sOut sCopy sYRev' sY sRev S1 S2 := by
  funext k
  dsimp only [Function.update]
  by_cases h : k = .inl .kYRev
  · subst h; rw [dif_pos rfl]; rfl
  · rw [dif_neg h]
    rcases k with k | (k | k)
    · cases k <;> simp_all [mkStk]
    · rfl
    · rfl

private lemma update_mkStk_kY (tm1 tm2 : FinTM2) {inst : DecidableEq (CompK tm1 tm2)}
    (sIn sCopy : List (Option Bool)) (sOut sYRev sY sY' sRev : List Bool) (S1 S2) :
    @Function.update _ _ inst (mkStk tm1 tm2 sIn sOut sCopy sYRev sY sRev S1 S2) (.inl .kY) sY' =
      mkStk tm1 tm2 sIn sOut sCopy sYRev sY' sRev S1 S2 := by
  funext k
  dsimp only [Function.update]
  by_cases h : k = .inl .kY
  · subst h; rw [dif_pos rfl]; rfl
  · rw [dif_neg h]
    rcases k with k | (k | k)
    · cases k <;> simp_all [mkStk]
    · rfl
    · rfl

private lemma update_mkStk_kRev (tm1 tm2 : FinTM2) {inst : DecidableEq (CompK tm1 tm2)}
    (sIn sCopy : List (Option Bool)) (sOut sYRev sY sRev sRev' : List Bool) (S1 S2) :
    @Function.update _ _ inst (mkStk tm1 tm2 sIn sOut sCopy sYRev sY sRev S1 S2) (.inl .kRev) sRev' =
      mkStk tm1 tm2 sIn sOut sCopy sYRev sY sRev' S1 S2 := by
  funext k
  dsimp only [Function.update]
  by_cases h : k = .inl .kRev
  · subst h; rw [dif_pos rfl]; rfl
  · rw [dif_neg h]
    rcases k with k | (k | k)
    · cases k <;> simp_all [mkStk]
    · rfl
    · rfl

private lemma update_mkStk_m1 (tm1 tm2 : FinTM2) {inst : DecidableEq (CompK tm1 tm2)}
    (sIn sCopy : List (Option Bool)) (sOut sYRev sY sRev : List Bool) (S1 S2)
    (j : tm1.K) (l : List (tm1.Γ j)) :
    @Function.update _ _ inst (mkStk tm1 tm2 sIn sOut sCopy sYRev sY sRev S1 S2) (.inr (.inl j)) l =
      mkStk tm1 tm2 sIn sOut sCopy sYRev sY sRev (Function.update S1 j l) S2 := by
  funext k
  dsimp only [Function.update]
  rcases k with k | (k | k)
  · rw [dif_neg (by simp)]; cases k <;> rfl
  · by_cases h : k = j
    · subst h; rw [dif_pos rfl]; simp [mkStk]
    · rw [dif_neg (by simp [h])]; simp [mkStk, h]
  · rw [dif_neg (by simp)]; rfl

private lemma update_mkStk_m2 (tm1 tm2 : FinTM2) {inst : DecidableEq (CompK tm1 tm2)}
    (sIn sCopy : List (Option Bool)) (sOut sYRev sY sRev : List Bool) (S1 S2)
    (j : tm2.K) (l : List (tm2.Γ j)) :
    @Function.update _ _ inst (mkStk tm1 tm2 sIn sOut sCopy sYRev sY sRev S1 S2) (.inr (.inr j)) l =
      mkStk tm1 tm2 sIn sOut sCopy sYRev sY sRev S1 (Function.update S2 j l) := by
  funext k
  dsimp only [Function.update]
  rcases k with k | (k | k)
  · rw [dif_neg (by simp)]; cases k <;> rfl
  · rw [dif_neg (by simp)]; rfl
  · by_cases h : k = j
    · subst h; rw [dif_pos rfl]; simp [mkStk]
    · rw [dif_neg (by simp [h])]; simp [mkStk, h]

private def auxCfg {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f)
    (l : AuxL) (v : Compσ ci.tm cf.tm)
    (sIn sCopy : List (Option Bool)) (sOut sYRev sY sRev : List Bool)
    (S1 : ∀ k : ci.tm.K, List (ci.tm.Γ k))
    (S2 : ∀ k : cf.tm.K, List (cf.tm.Γ k)) : (compTM ci cf).Cfg :=
  ⟨some (.inl l), v, mkStk ci.tm cf.tm sIn sOut sCopy sYRev sY sRev S1 S2⟩

private lemma initList_compTM {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f) (s : List (Option Bool)) :
    initList (compTM ci cf) s =
      auxCfg ci cf .scan0 (initVar ci.tm cf.tm) s [] [] [] [] [] (emptyS ci.tm) (emptyS cf.tm) := by
  dsimp only [initList, auxCfg, compTM]
  congr 1
  funext k
  rcases k with k | (k | k)
  · cases k <;> rfl
  · rfl
  · rfl

private lemma haltList_compTM {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f) (b : Bool) :
    haltList (compTM ci cf) [b] =
      ⟨none, initVar ci.tm cf.tm,
        mkStk ci.tm cf.tm [] [b] [] [] [] [] (emptyS ci.tm) (emptyS cf.tm)⟩ := by
  dsimp only [haltList, compTM]
  congr 1
  funext k
  rcases k with k | (k | k)
  · cases k <;> rfl
  · rfl
  · rfl

/- ### Part 5: Lifting `M_invert` and `M_f` simulations -/

private def liftCfg1 {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f)
    (y : List Bool) (c : ci.tm.Cfg) : (compTM ci cf).Cfg :=
  ⟨some (match c.l with | some l => .inr (.inl l) | none => .inl .revOut1),
   (c.var, cf.tm.initialState, none, (none, none)),
   mkStk ci.tm cf.tm [] [] [] [] y [] c.stk (emptyS cf.tm)⟩

private lemma stepAux_liftStmt1 {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f) (y : List Bool)
    (q : TM2.Stmt ci.tm.Γ ci.tm.Λ ci.tm.σ)
    (v1 : ci.tm.σ) (S1 : ∀ k : ci.tm.K, List (ci.tm.Γ k)) :
    TM2.stepAux (liftStmt1 ci.tm cf.tm q) (v1, cf.tm.initialState, none, (none, none))
      (mkStk ci.tm cf.tm [] [] [] [] y [] S1 (emptyS cf.tm)) =
      liftCfg1 ci cf y (TM2.stepAux q v1 S1) := by
  induction q generalizing v1 S1 with
  | push s fn q ih =>
    simp only [liftStmt1, TM2.stepAux, mkStk, update_mkStk_m1]
    exact ih v1 (Function.update S1 s (fn v1 :: S1 s))
  | peek s fn q ih =>
    simp only [liftStmt1, TM2.stepAux, mkStk]
    exact ih (fn v1 (S1 s).head?) S1
  | pop s fn q ih =>
    simp only [liftStmt1, TM2.stepAux, mkStk, update_mkStk_m1]
    exact ih (fn v1 (S1 s).head?) (Function.update S1 s (S1 s).tail)
  | load fn q ih =>
    simp only [liftStmt1, TM2.stepAux]
    exact ih (fn v1) S1
  | branch fn q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt1, TM2.stepAux]
    cases fn v1
    · exact ih₂ v1 S1
    · exact ih₁ v1 S1
  | goto fn =>
    rfl
  | halt =>
    rfl

private lemma step_liftCfg1 {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f) (y : List Bool) {c c' : ci.tm.Cfg}
    (h : ci.tm.step c = some c') :
    (compTM ci cf).step (liftCfg1 ci cf y c) = some (liftCfg1 ci cf y c') := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    injection h with h
    rw [← h]
    change some (TM2.stepAux (liftStmt1 ci.tm cf.tm (ci.tm.m l))
      (v, cf.tm.initialState, none, (none, none))
      (mkStk ci.tm cf.tm [] [] [] [] y [] S (emptyS cf.tm))) = _
    rw [stepAux_liftStmt1]
    rfl

private lemma iterate_liftCfg1 {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f) (y : List Bool) :
    ∀ (t : ℕ) {c c' : ci.tm.Cfg},
      (flip bind ci.tm.step)^[t] (some c) = some c' →
      (flip bind (compTM ci cf).step)^[t] (some (liftCfg1 ci cf y c)) =
        some (liftCfg1 ci cf y c')
  | 0, c, c', h => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    rfl
  | t + 1, c, c', h => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind ci.tm.step)^[t] (ci.tm.step c) = some c' at h
    cases hs : ci.tm.step c with
    | none =>
      rw [hs] at h
      have hnone : ∀ m, (flip bind ci.tm.step)^[m] none = none := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply]; exact ih
      rw [hnone] at h
      cases h
    | some c₁ =>
      rw [hs] at h
      exact iterate_succ_of_step (step_liftCfg1 ci cf y hs) (iterate_liftCfg1 ci cf y t h)

private def liftCfg2 {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f)
    (y : List Bool) (c : cf.tm.Cfg) : (compTM ci cf).Cfg :=
  ⟨some (match c.l with | some l => .inr (.inr l) | none => .inl .cmp),
   (ci.tm.initialState, c.var, none, (none, none)),
   mkStk ci.tm cf.tm [] [] [] [] y [] (emptyS ci.tm) c.stk⟩

private lemma stepAux_liftStmt2 {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f) (y : List Bool)
    (q : TM2.Stmt cf.tm.Γ cf.tm.Λ cf.tm.σ)
    (v2 : cf.tm.σ) (S2 : ∀ k : cf.tm.K, List (cf.tm.Γ k)) :
    TM2.stepAux (liftStmt2 ci.tm cf.tm q) (ci.tm.initialState, v2, none, (none, none))
      (mkStk ci.tm cf.tm [] [] [] [] y [] (emptyS ci.tm) S2) =
      liftCfg2 ci cf y (TM2.stepAux q v2 S2) := by
  induction q generalizing v2 S2 with
  | push s fn q ih =>
    simp only [liftStmt2, TM2.stepAux, mkStk, update_mkStk_m2]
    exact ih v2 (Function.update S2 s (fn v2 :: S2 s))
  | peek s fn q ih =>
    simp only [liftStmt2, TM2.stepAux, mkStk]
    exact ih (fn v2 (S2 s).head?) S2
  | pop s fn q ih =>
    simp only [liftStmt2, TM2.stepAux, mkStk, update_mkStk_m2]
    exact ih (fn v2 (S2 s).head?) (Function.update S2 s (S2 s).tail)
  | load fn q ih =>
    simp only [liftStmt2, TM2.stepAux]
    exact ih (fn v2) S2
  | branch fn q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt2, TM2.stepAux]
    cases fn v2
    · exact ih₂ v2 S2
    · exact ih₁ v2 S2
  | goto fn =>
    rfl
  | halt =>
    rfl

private lemma step_liftCfg2 {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f) (y : List Bool) {c c' : cf.tm.Cfg}
    (h : cf.tm.step c = some c') :
    (compTM ci cf).step (liftCfg2 ci cf y c) = some (liftCfg2 ci cf y c') := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    injection h with h
    rw [← h]
    change some (TM2.stepAux (liftStmt2 ci.tm cf.tm (cf.tm.m l))
      (ci.tm.initialState, v, none, (none, none))
      (mkStk ci.tm cf.tm [] [] [] [] y [] (emptyS ci.tm) S)) = _
    rw [stepAux_liftStmt2]
    rfl

private lemma iterate_liftCfg2 {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f) (y : List Bool) :
    ∀ (t : ℕ) {c c' : cf.tm.Cfg},
      (flip bind cf.tm.step)^[t] (some c) = some c' →
      (flip bind (compTM ci cf).step)^[t] (some (liftCfg2 ci cf y c)) =
        some (liftCfg2 ci cf y c')
  | 0, c, c', h => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    rfl
  | t + 1, c, c', h => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind cf.tm.step)^[t] (cf.tm.step c) = some c' at h
    cases hs : cf.tm.step c with
    | none =>
      rw [hs] at h
      have hnone : ∀ m, (flip bind cf.tm.step)^[m] none = none := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply]; exact ih
      rw [hnone] at h
      cases h
    | some c₁ =>
      rw [hs] at h
      exact iterate_succ_of_step (step_liftCfg2 ci cf y hs) (iterate_liftCfg2 ci cf y t h)

/- ### Part 6: Execution lemmas for each auxiliary phase -/

private lemma compTM_step_aux {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f)
    (l : AuxL) (v : Compσ ci.tm cf.tm)
    (sIn : List (Option Bool)) (sOut : List Bool) (sCopy : List (Option Bool))
    (sYRev sY sRev : List Bool) (S1 S2) :
    (compTM ci cf).step
      ⟨some (.inl l), v, mkStk ci.tm cf.tm sIn sOut sCopy sYRev sY sRev S1 S2⟩ =
      some (TM2.stepAux (auxStmt ci cf l) v (mkStk ci.tm cf.tm sIn sOut sCopy sYRev sY sRev S1 S2)) :=
  rfl

private lemma run_scan0 {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f)
    (n : ℕ) (rest acc : List (Option Bool)) (v : Compσ ci.tm cf.tm) :
    ∃ v', (flip bind (compTM ci cf).step)^[n + 1]
      (some (auxCfg ci cf .scan0 v (List.replicate n (some true) ++ none :: rest) acc
        [] [] [] [] (emptyS ci.tm) (emptyS cf.tm))) =
      some (auxCfg ci cf .scan1 v' rest
        (none :: (List.replicate n (some true)).reverse ++ acc)
        [] [] [] [] (emptyS ci.tm) (emptyS cf.tm)) := by
  induction n generalizing acc v with
  | zero =>
    refine ⟨(v.1, v.2.1, some none, v.2.2.2), iterate_one ?_⟩
    simp only [List.replicate_zero, List.nil_append, List.reverse_nil, List.singleton_append,
      compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
      List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
      Option.getD_some, Option.isNone_none, update_mkStk_kIn, update_mkStk_kCopy]
    rfl
  | succ n ih =>
    have hstep : (compTM ci cf).step
        (auxCfg ci cf .scan0 v (List.replicate (n + 1) (some true) ++ none :: rest) acc
          [] [] [] [] (emptyS ci.tm) (emptyS cf.tm)) =
        some (auxCfg ci cf .scan0 (v.1, v.2.1, some (some true), v.2.2.2)
          (List.replicate n (some true) ++ none :: rest) (some true :: acc)
          [] [] [] [] (emptyS ci.tm) (emptyS cf.tm)) := by
      simp only [List.replicate_succ, List.cons_append,
        compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, Option.isNone_some, Bool.cond_false,
        update_mkStk_kIn, update_mkStk_kCopy]
      rfl
    obtain ⟨v', hv'⟩ := ih (some true :: acc) (v.1, v.2.1, some (some true), v.2.2.2)
    refine ⟨v', ?_⟩
    rw [show n + 1 + 1 = (n + 1) + 1 by rfl]
    refine iterate_succ_of_step hstep ?_
    simpa [List.replicate_succ, List.reverse_cons, List.append_assoc] using hv'

private lemma run_scan1 {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f)
    (y : List Bool) (rest acc : List (Option Bool)) (yacc : List Bool) (v : Compσ ci.tm cf.tm) :
    ∃ v', (flip bind (compTM ci cf).step)^[y.length + 1]
      (some (auxCfg ci cf .scan1 v (y.map some ++ none :: rest) acc
        [] yacc [] [] (emptyS ci.tm) (emptyS cf.tm))) =
      some (auxCfg ci cf .scan2 v' rest
        (none :: (y.map some).reverse ++ acc)
        [] (y.reverse ++ yacc) [] [] (emptyS ci.tm) (emptyS cf.tm)) := by
  induction y generalizing acc yacc v with
  | nil =>
    refine ⟨(v.1, v.2.1, some none, v.2.2.2), iterate_one ?_⟩
    simp only [List.map_nil, List.nil_append, List.reverse_nil,
      List.singleton_append, compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
      List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
      Option.getD_some, Option.isSome_none, Bool.cond_false,
      update_mkStk_kIn, update_mkStk_kCopy]
    rfl
  | cons b bs ih =>
    have hstep : (compTM ci cf).step
        (auxCfg ci cf .scan1 v ((b :: bs).map some ++ none :: rest) acc
          [] yacc [] [] (emptyS ci.tm) (emptyS cf.tm)) =
        some (auxCfg ci cf .scan1 (v.1, v.2.1, some (some b), v.2.2.2)
          (bs.map some ++ none :: rest) (some b :: acc)
          [] (b :: yacc) [] [] (emptyS ci.tm) (emptyS cf.tm)) := by
      simp only [List.map_cons, List.cons_append,
        compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_mkStk_kIn, update_mkStk_kCopy, update_mkStk_kYRev]
      rfl
    obtain ⟨v', hv'⟩ := ih (some b :: acc) (b :: yacc) (v.1, v.2.1, some (some b), v.2.2.2)
    refine ⟨v', ?_⟩
    rw [show (b :: bs).length + 1 = (bs.length + 1) + 1 by simp]
    refine iterate_succ_of_step hstep ?_
    simpa [List.map_cons, List.reverse_cons, List.append_assoc] using hv'

private lemma run_scan2 {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f)
    (s acc : List (Option Bool)) (yrev : List Bool) (v : Compσ ci.tm cf.tm) :
    ∃ v', (flip bind (compTM ci cf).step)^[s.length + 1]
      (some (auxCfg ci cf .scan2 v s acc [] yrev [] [] (emptyS ci.tm) (emptyS cf.tm))) =
      some (auxCfg ci cf .restoreIn v' [] (s.reverse ++ acc)
        [] yrev [] [] (emptyS ci.tm) (emptyS cf.tm)) := by
  induction s generalizing acc v with
  | nil =>
    refine ⟨(v.1, v.2.1, none, v.2.2.2), iterate_one ?_⟩
    simp only [List.reverse_nil, List.nil_append,
      compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkStk_kIn]
    rfl
  | cons x xs ih =>
    have hstep : (compTM ci cf).step
        (auxCfg ci cf .scan2 v (x :: xs) acc [] yrev [] [] (emptyS ci.tm) (emptyS cf.tm)) =
        some (auxCfg ci cf .scan2 (v.1, v.2.1, some x, v.2.2.2) xs (x :: acc)
          [] yrev [] [] (emptyS ci.tm) (emptyS cf.tm)) := by
      simp only [compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_mkStk_kIn, update_mkStk_kCopy]
      rfl
    obtain ⟨v', hv'⟩ := ih (x :: acc) (v.1, v.2.1, some x, v.2.2.2)
    refine ⟨v', ?_⟩
    rw [show (x :: xs).length + 1 = (xs.length + 1) + 1 by simp]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using hv'

private lemma run_restoreIn {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f)
    (s : List (Option Bool)) (acc : List (ci.tm.Γ ci.tm.k₀)) (yrev : List Bool)
    (v : Compσ ci.tm cf.tm) :
    ∃ v', (flip bind (compTM ci cf).step)^[s.length + 1]
      (some (auxCfg ci cf .restoreIn v [] s [] yrev [] []
        (singleS ci.tm ci.tm.k₀ acc) (emptyS cf.tm))) =
      some (auxCfg ci cf .revY v' [] [] [] yrev [] []
        (singleS ci.tm ci.tm.k₀ (s.reverse.map ci.inputAlphabet.invFun ++ acc))
        (emptyS cf.tm)) := by
  induction s generalizing acc v with
  | nil =>
    refine ⟨(v.1, v.2.1, none, v.2.2.2), iterate_one ?_⟩
    simp only [List.reverse_nil, List.map_nil, List.nil_append,
      compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkStk_kCopy]
    rfl
  | cons x xs ih =>
    have hstep : (compTM ci cf).step
        (auxCfg ci cf .restoreIn v [] (x :: xs) [] yrev [] []
          (singleS ci.tm ci.tm.k₀ acc) (emptyS cf.tm)) =
        some (auxCfg ci cf .restoreIn (v.1, v.2.1, some x, v.2.2.2) [] xs [] yrev [] []
          (singleS ci.tm ci.tm.k₀ (ci.inputAlphabet.invFun x :: acc)) (emptyS cf.tm)) := by
      simp only [compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_mkStk_kCopy, update_mkStk_m1, singleS_self, update_singleS]
      rfl
    obtain ⟨v', hv'⟩ := ih (ci.inputAlphabet.invFun x :: acc) (v.1, v.2.1, some x, v.2.2.2)
    refine ⟨v', ?_⟩
    rw [show (x :: xs).length + 1 = (xs.length + 1) + 1 by simp]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using hv'

private lemma run_revY {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f)
    (s acc : List Bool) (inp : List (ci.tm.Γ ci.tm.k₀)) (v : Compσ ci.tm cf.tm) :
    (flip bind (compTM ci cf).step)^[s.length + 1]
      (some (auxCfg ci cf .revY v [] [] [] s acc []
        (singleS ci.tm ci.tm.k₀ inp) (emptyS cf.tm))) =
      some (liftCfg1 ci cf (s.reverse ++ acc) (initList ci.tm inp)) := by
  induction s generalizing acc v with
  | nil =>
    refine iterate_one ?_
    simp only [List.reverse_nil, List.nil_append,
      compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkStk_kYRev,
      liftCfg1, initVar, singleS_eq_initList_stk]
    rfl
  | cons b bs ih =>
    have hstep : (compTM ci cf).step
        (auxCfg ci cf .revY v [] [] [] (b :: bs) acc []
          (singleS ci.tm ci.tm.k₀ inp) (emptyS cf.tm)) =
        some (auxCfg ci cf .revY (v.1, v.2.1, v.2.2.1, (some b, v.2.2.2.2)) [] [] [] bs
          (b :: acc) [] (singleS ci.tm ci.tm.k₀ inp) (emptyS cf.tm)) := by
      simp only [compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_mkStk_kYRev, update_mkStk_kY]
      rfl
    rw [show (b :: bs).length + 1 = (bs.length + 1) + 1 by simp]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using
      ih (b :: acc) (v.1, v.2.1, v.2.2.1, (some b, v.2.2.2.2))

private lemma run_revOut1 {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f)
    (s : List Bool) (y acc : List Bool) (v : Compσ ci.tm cf.tm) :
    ∃ v', (flip bind (compTM ci cf).step)^[s.length + 1]
      (some (auxCfg ci cf .revOut1 v [] [] [] [] y acc
        (singleS ci.tm ci.tm.k₁ (s.map ci.outputAlphabet.invFun)) (emptyS cf.tm))) =
      some (auxCfg ci cf .loadM2 v' [] [] [] [] y (s.reverse ++ acc)
        (emptyS ci.tm) (emptyS cf.tm)) := by
  induction s generalizing acc v with
  | nil =>
    refine ⟨(v.1, v.2.1, v.2.2.1, (none, v.2.2.2.2)), iterate_one ?_⟩
    simp only [List.map_nil, List.reverse_nil, List.nil_append,
      compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
      singleS_self, List.head?_nil, List.tail_nil, Option.map_none,
      Option.isSome_none, Bool.cond_false, update_mkStk_m1, update_singleS]
    rw [singleS_nil]
    rfl
  | cons b bs ih =>
    have hstep : (compTM ci cf).step
        (auxCfg ci cf .revOut1 v [] [] [] [] y acc
          (singleS ci.tm ci.tm.k₁ ((b :: bs).map ci.outputAlphabet.invFun)) (emptyS cf.tm)) =
        some (auxCfg ci cf .revOut1 (v.1, v.2.1, v.2.2.1, (some b, v.2.2.2.2))
          [] [] [] [] y (b :: acc)
          (singleS ci.tm ci.tm.k₁ (bs.map ci.outputAlphabet.invFun)) (emptyS cf.tm)) := by
      simp only [List.map_cons, compTM_step_aux, auxCfg, auxStmt, TM2.stepAux,
        mkStk, singleS_self, List.head?_cons, List.tail_cons, Option.map_some,
        ci.outputAlphabet.right_inv b, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_mkStk_m1, update_singleS, update_mkStk_kRev]
      rfl
    obtain ⟨v', hv'⟩ := ih (b :: acc) (v.1, v.2.1, v.2.2.1, (some b, v.2.2.2.2))
    refine ⟨v', ?_⟩
    rw [show (b :: bs).length + 1 = (bs.length + 1) + 1 by simp]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using hv'

private lemma run_loadM2 {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f)
    (s : List Bool) (y : List Bool) (acc : List (cf.tm.Γ cf.tm.k₀)) (v : Compσ ci.tm cf.tm) :
    (flip bind (compTM ci cf).step)^[s.length + 1]
      (some (auxCfg ci cf .loadM2 v [] [] [] [] y s
        (emptyS ci.tm) (singleS cf.tm cf.tm.k₀ acc))) =
      some (liftCfg2 ci cf y (initList cf.tm (s.reverse.map cf.inputAlphabet.invFun ++ acc))) := by
  induction s generalizing acc v with
  | nil =>
    refine iterate_one ?_
    simp only [List.reverse_nil, List.map_nil, List.nil_append,
      compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkStk_kRev,
      liftCfg2, initVar, singleS_eq_initList_stk]
    rfl
  | cons b bs ih =>
    have hstep : (compTM ci cf).step
        (auxCfg ci cf .loadM2 v [] [] [] [] y (b :: bs)
          (emptyS ci.tm) (singleS cf.tm cf.tm.k₀ acc)) =
        some (auxCfg ci cf .loadM2 (v.1, v.2.1, v.2.2.1, (some b, v.2.2.2.2))
          [] [] [] [] y bs
          (emptyS ci.tm) (singleS cf.tm cf.tm.k₀ (cf.inputAlphabet.invFun b :: acc))) := by
      simp only [compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_mkStk_kRev, update_mkStk_m2, singleS_self, update_singleS]
      rfl
    rw [show (b :: bs).length + 1 = (bs.length + 1) + 1 by simp]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using
      ih (cf.inputAlphabet.invFun b :: acc) (v.1, v.2.1, v.2.2.1, (some b, v.2.2.2.2))

private lemma run_drainY {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f)
    (s : List Bool) (v : Compσ ci.tm cf.tm) :
    (flip bind (compTM ci cf).step)^[s.length + 1]
      (some (auxCfg ci cf .drainY v [] [] [] [] s [] (emptyS ci.tm) (emptyS cf.tm))) =
      some (haltList (compTM ci cf) [false]) := by
  induction s generalizing v with
  | nil =>
    refine iterate_one ?_
    simp only [compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_kY, update_mkStk_kOut, haltList_compTM]
    rfl
  | cons b bs ih =>
    have hstep : (compTM ci cf).step
        (auxCfg ci cf .drainY v [] [] [] [] (b :: bs) [] (emptyS ci.tm) (emptyS cf.tm)) =
        some (auxCfg ci cf .drainY (v.1, v.2.1, v.2.2.1, (some b, v.2.2.2.2))
          [] [] [] [] bs [] (emptyS ci.tm) (emptyS cf.tm)) := by
      simp only [compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, update_mkStk_kY]
      rfl
    rw [show (b :: bs).length + 1 = (bs.length + 1) + 1 by simp]
    exact iterate_succ_of_step hstep (ih (v.1, v.2.1, v.2.2.1, (some b, v.2.2.2.2)))

private lemma run_drainM2 {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f)
    (s : List (cf.tm.Γ cf.tm.k₁)) (y : List Bool) (v : Compσ ci.tm cf.tm) :
    ∃ v', (flip bind (compTM ci cf).step)^[s.length + 1]
      (some (auxCfg ci cf .drainM2 v [] [] [] [] y []
        (emptyS ci.tm) (singleS cf.tm cf.tm.k₁ s))) =
      some (auxCfg ci cf .drainY v' [] [] [] [] y [] (emptyS ci.tm) (emptyS cf.tm)) := by
  induction s generalizing v with
  | nil =>
    refine ⟨(v.1, v.2.1, v.2.2.1, (none, v.2.2.2.2)), iterate_one ?_⟩
    simp only [compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
      singleS_self, List.head?_nil, List.tail_nil, Option.map_none,
      Option.isSome_none, Bool.cond_false, update_mkStk_m2, update_singleS]
    rw [singleS_nil]
    rfl
  | cons x xs ih =>
    have hstep : (compTM ci cf).step
        (auxCfg ci cf .drainM2 v [] [] [] [] y []
          (emptyS ci.tm) (singleS cf.tm cf.tm.k₁ (x :: xs))) =
        some (auxCfg ci cf .drainM2
          (v.1, v.2.1, v.2.2.1, (some (cf.outputAlphabet.toFun x), v.2.2.2.2))
          [] [] [] [] y [] (emptyS ci.tm) (singleS cf.tm cf.tm.k₁ xs)) := by
      simp only [compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
        singleS_self, List.head?_cons, List.tail_cons, Option.map_some,
        Option.isSome_some, Bool.cond_true, update_mkStk_m2, update_singleS]
      rfl
    obtain ⟨v', hv'⟩ := ih (v.1, v.2.1, v.2.2.1, (some (cf.outputAlphabet.toFun x), v.2.2.2.2))
    refine ⟨v', ?_⟩
    rw [show (x :: xs).length + 1 = (xs.length + 1) + 1 by simp]
    exact iterate_succ_of_step hstep hv'

private lemma run_cmp {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f) :
    ∀ (s1 s2 : List Bool) (v : Compσ ci.tm cf.tm),
      ∃ t, t ≤ s1.length + s2.length + 3 ∧
        (flip bind (compTM ci cf).step)^[t]
          (some (auxCfg ci cf .cmp v [] [] [] [] s2 []
            (emptyS ci.tm) (singleS cf.tm cf.tm.k₁ (s1.map cf.outputAlphabet.invFun)))) =
          some (haltList (compTM ci cf) [decide (s1 = s2)])
  | [], [], v => by
    refine ⟨1, by omega, iterate_one ?_⟩
    simp only [List.map_nil, decide_true,
      compTM_step_aux, auxCfg, auxStmt, TM2.stepAux, mkStk,
      singleS_self, List.head?_nil, List.tail_nil, Option.map_none,
      beq_self_eq_true, Bool.cond_true, Option.isNone_none,
      update_mkStk_m2, update_singleS, update_mkStk_kY, update_mkStk_kOut,
      haltList_compTM]
    rw [singleS_nil]
    rfl
  | [], b :: bs, v => by
    have hstep : (compTM ci cf).step
        (auxCfg ci cf .cmp v [] [] [] [] (b :: bs) []
          (emptyS ci.tm) (singleS cf.tm cf.tm.k₁ (([] : List Bool).map cf.outputAlphabet.invFun))) =
        some (auxCfg ci cf .drainM2 (v.1, v.2.1, v.2.2.1, (none, some b))
          [] [] [] [] bs [] (emptyS ci.tm) (singleS cf.tm cf.tm.k₁ [])) := by
      simp only [List.map_nil, compTM_step_aux, auxCfg, auxStmt, TM2.stepAux,
        mkStk, singleS_self, List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons,
        Option.map_none, update_mkStk_m2, update_singleS, update_mkStk_kY]
      rfl
    obtain ⟨v', hv'⟩ := run_drainM2 ci cf [] bs (v.1, v.2.1, v.2.2.1, (none, some b))
    have hd := run_drainY ci cf bs v'
    refine ⟨1 + (0 + 1) + (bs.length + 1), by simp; omega, ?_⟩
    have hdec : decide (([] : List Bool) = b :: bs) = false := by simp
    rw [hdec]
    exact iterate_trans (iterate_trans (iterate_one hstep) (by simpa using hv')) hd
  | a :: as, [], v => by
    have hstep : (compTM ci cf).step
        (auxCfg ci cf .cmp v [] [] [] [] [] []
          (emptyS ci.tm) (singleS cf.tm cf.tm.k₁ ((a :: as).map cf.outputAlphabet.invFun))) =
        some (auxCfg ci cf .drainM2 (v.1, v.2.1, v.2.2.1, (some a, none))
          [] [] [] [] [] [] (emptyS ci.tm)
          (singleS cf.tm cf.tm.k₁ (as.map cf.outputAlphabet.invFun))) := by
      simp only [List.map_cons, compTM_step_aux, auxCfg, auxStmt, TM2.stepAux,
        mkStk, singleS_self, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
        Option.map_some, cf.outputAlphabet.right_inv a, update_mkStk_m2, update_singleS, update_mkStk_kY]
      rfl
    obtain ⟨v', hv'⟩ := run_drainM2 ci cf (as.map cf.outputAlphabet.invFun) []
      (v.1, v.2.1, v.2.2.1, (some a, none))
    have hd := run_drainY ci cf [] v'
    refine ⟨1 + (as.length + 1) + 1, by simp; omega, ?_⟩
    have hdec : decide (a :: as = ([] : List Bool)) = false := by simp
    rw [hdec]
    rw [List.length_map] at hv'
    exact iterate_trans (iterate_trans (iterate_one hstep) hv') hd
  | a :: as, b :: bs, v => by
    by_cases hab : a = b
    · subst hab
      have hstep : (compTM ci cf).step
          (auxCfg ci cf .cmp v [] [] [] [] (a :: bs) []
            (emptyS ci.tm) (singleS cf.tm cf.tm.k₁ ((a :: as).map cf.outputAlphabet.invFun))) =
          some (auxCfg ci cf .cmp (v.1, v.2.1, v.2.2.1, (some a, some a))
            [] [] [] [] bs [] (emptyS ci.tm)
            (singleS cf.tm cf.tm.k₁ (as.map cf.outputAlphabet.invFun))) := by
        simp only [List.map_cons, compTM_step_aux, auxCfg, auxStmt, TM2.stepAux,
          mkStk, singleS_self, List.head?_cons, List.tail_cons, Option.map_some,
          cf.outputAlphabet.right_inv a, beq_self_eq_true, Bool.cond_true, Option.isNone_some,
          Bool.cond_false, update_mkStk_m2, update_singleS, update_mkStk_kY]
        rfl
      obtain ⟨t, ht, hrec⟩ := run_cmp ci cf as bs (v.1, v.2.1, v.2.2.1, (some a, some a))
      refine ⟨t + 1, by simp; omega, ?_⟩
      have hdec : decide (a :: as = a :: bs) = decide (as = bs) := by simp
      rw [hdec]
      exact iterate_succ_of_step hstep hrec
    · have hbeq : (some a == some b) = false := by
        cases a <;> cases b <;> simp_all
      have hstep : (compTM ci cf).step
          (auxCfg ci cf .cmp v [] [] [] [] (b :: bs) []
            (emptyS ci.tm) (singleS cf.tm cf.tm.k₁ ((a :: as).map cf.outputAlphabet.invFun))) =
          some (auxCfg ci cf .drainM2 (v.1, v.2.1, v.2.2.1, (some a, some b))
            [] [] [] [] bs [] (emptyS ci.tm)
            (singleS cf.tm cf.tm.k₁ (as.map cf.outputAlphabet.invFun))) := by
        simp only [List.map_cons, compTM_step_aux, auxCfg, auxStmt, TM2.stepAux,
          mkStk, singleS_self, List.head?_cons, List.tail_cons, Option.map_some,
          cf.outputAlphabet.right_inv a, hbeq, Bool.cond_false,
          update_mkStk_m2, update_singleS, update_mkStk_kY]
        rfl
      obtain ⟨v', hv'⟩ := run_drainM2 ci cf (as.map cf.outputAlphabet.invFun) bs
        (v.1, v.2.1, v.2.2.1, (some a, some b))
      have hd := run_drainY ci cf bs v'
      refine ⟨1 + (as.length + 1) + (bs.length + 1), by simp; omega, ?_⟩
      have hdec : decide (a :: as = b :: bs) = false := by simp [hab]
      rw [hdec]
      rw [List.length_map] at hv'
      exact iterate_trans (iterate_trans (iterate_one hstep) hv') hd

/- ### Part 7: Polynomial time bound assembly -/

private noncomputable def lenPoly1 {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (maxPushes ci.tm) * ci.time

private noncomputable def timePoly {f : List Bool → List Bool}
    {invert : ℕ × List Bool × List Bool → List Bool}
    (ci : TM2ComputableInPolyTime enc id invert)
    (cf : TM2ComputableInPolyTime id id f) : Polynomial ℕ :=
  4 * Polynomial.X + Polynomial.C 12 + ci.time +
    3 * lenPoly1 ci +
    Polynomial.C (maxPushes cf.tm + 1) * (cf.time.comp (lenPoly1 ci))

private lemma enc_length (p : ℕ × List Bool × List Bool) :
    (enc p).length = p.1 + p.2.1.length + p.2.2.length + 2 := by
  simp only [enc, List.length_append, List.length_replicate, List.length_singleton,
    List.length_map]
  omega

private lemma enc_reverse_eq (p : ℕ × List Bool × List Bool) :
    (p.2.2.map some).reverse ++
      (none :: (p.2.1.map some).reverse ++
        none :: (List.replicate p.1 (some true)).reverse) =
      (enc p).reverse := by
  simp [enc]

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2.H2Proof

open Turing OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2.H2Proof in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2.H2 := by
  intro f invert ⟨cf⟩ ⟨ci⟩
  refine ⟨{
    tm := compTM ci cf
    inputAlphabet := Equiv.refl (Option Bool)
    outputAlphabet := Equiv.refl Bool
    time := timePoly ci cf
    outputsFun := fun p => ?_
  }⟩
  let L := (enc p).length
  let w := invert p
  let z := f w
  let hrun1 := ci.outputsFun p
  let hrun2 := cf.outputsFun w
  have hcmp := run_cmp ci cf z p.2.1 (initVar ci.tm cf.tm)
  let tCmp := Classical.choose hcmp
  refine {
    steps := (((((((((p.1 + 1) + (p.2.1.length + 1)) + (p.2.2.length + 1)) +
      (L + 1)) + (p.2.1.length + 1)) + hrun1.steps) + (w.length + 1)) +
      (w.length + 1)) + hrun2.steps) + tCmp
    evals_in_steps := ?_
    steps_le_m := ?_
  }
  · obtain ⟨_, hv10⟩ := Classical.choose_spec hcmp
    -- Phase 1: scan0, scan1, scan2
    obtain ⟨v1, hv1⟩ := run_scan0 ci cf p.1 (p.2.1.map some ++ none :: p.2.2.map some) []
      (initVar ci.tm cf.tm)
    have henc_split :
        List.replicate p.1 (some true) ++ none :: (p.2.1.map some ++ none :: p.2.2.map some) =
          enc p := by
      simp [enc, List.append_assoc]
    rw [henc_split, ← initList_compTM ci cf (enc p), List.append_nil] at hv1
    obtain ⟨v2, hv2⟩ := run_scan1 ci cf p.2.1 (p.2.2.map some)
      (none :: (List.replicate p.1 (some true)).reverse) [] v1
    rw [List.append_nil] at hv2
    obtain ⟨v3, hv3⟩ := run_scan2 ci cf (p.2.2.map some)
      (none :: (p.2.1.map some).reverse ++
        none :: (List.replicate p.1 (some true)).reverse)
      p.2.1.reverse v2
    rw [enc_reverse_eq p, List.length_map] at hv3
    -- Phase 2: restoreIn
    obtain ⟨v4, hv4⟩ := run_restoreIn ci cf (enc p).reverse [] p.2.1.reverse v3
    rw [singleS_nil, List.length_reverse, List.reverse_reverse, List.append_nil] at hv4
    -- Phase 3: revY
    have hv5 := run_revY ci cf p.2.1.reverse [] ((enc p).map ci.inputAlphabet.invFun) v4
    rw [List.length_reverse, List.reverse_reverse, List.append_nil] at hv5
    -- Phase 4: M_invert simulation
    have hv6 :
        (flip bind (compTM ci cf).step)^[hrun1.steps]
          (some (liftCfg1 ci cf p.2.1 (initList ci.tm ((enc p).map ci.inputAlphabet.invFun)))) =
          some (liftCfg1 ci cf p.2.1 (haltList ci.tm (w.map ci.outputAlphabet.invFun))) :=
      iterate_liftCfg1 ci cf p.2.1 hrun1.steps hrun1.evals_in_steps
    -- Phase 5: revOut1
    have hlift1_halt :
        liftCfg1 ci cf p.2.1 (haltList ci.tm (w.map ci.outputAlphabet.invFun)) =
          auxCfg ci cf .revOut1 (initVar ci.tm cf.tm) [] [] [] [] p.2.1 []
            (singleS ci.tm ci.tm.k₁ (w.map ci.outputAlphabet.invFun)) (emptyS cf.tm) := by
      rw [singleS_eq_haltList_stk]
      rfl
    rw [hlift1_halt] at hv6
    obtain ⟨v7, hv7⟩ := run_revOut1 ci cf w p.2.1 [] (initVar ci.tm cf.tm)
    rw [List.append_nil] at hv7
    -- Phase 6: loadM2
    have hv8 := run_loadM2 ci cf w.reverse p.2.1 [] v7
    rw [singleS_nil, List.length_reverse, List.reverse_reverse, List.append_nil] at hv8
    -- Phase 7: M_f simulation
    have hv9 :
        (flip bind (compTM ci cf).step)^[hrun2.steps]
          (some (liftCfg2 ci cf p.2.1 (initList cf.tm (w.map cf.inputAlphabet.invFun)))) =
          some (liftCfg2 ci cf p.2.1 (haltList cf.tm (z.map cf.outputAlphabet.invFun))) :=
      iterate_liftCfg2 ci cf p.2.1 hrun2.steps hrun2.evals_in_steps
    -- Phase 8: cmp + drain
    have hlift2_halt :
        liftCfg2 ci cf p.2.1 (haltList cf.tm (z.map cf.outputAlphabet.invFun)) =
          auxCfg ci cf .cmp (initVar ci.tm cf.tm) [] [] [] [] p.2.1 []
            (emptyS ci.tm) (singleS cf.tm cf.tm.k₁ (z.map cf.outputAlphabet.invFun)) := by
      rw [singleS_eq_haltList_stk]
      rfl
    rw [hlift2_halt] at hv9
    -- Combine all phases
    have hall :=
      iterate_trans
        (iterate_trans
          (iterate_trans
            (iterate_trans
              (iterate_trans
                (iterate_trans
                  (iterate_trans
                    (iterate_trans
                      (iterate_trans hv1 hv2) hv3) hv4) hv5) hv6) hv7) hv8) hv9) hv10
    have hinit : initList (compTM ci cf) (List.map (Equiv.refl (Option Bool)).invFun (enc p)) =
        initList (compTM ci cf) (enc p) :=
      congrArg (initList (compTM ci cf)) (List.map_id _)
    have hhalt : haltList (compTM ci cf) (List.map (Equiv.refl Bool).invFun [decide (z = p.2.1)]) =
        haltList (compTM ci cf) [decide (z = p.2.1)] :=
      congrArg (haltList (compTM ci cf)) (List.map_id _)
    change (flip bind (compTM ci cf).step)^[_]
        (some (initList (compTM ci cf) (List.map (Equiv.refl (Option Bool)).invFun (enc p)))) =
      some (haltList (compTM ci cf) (List.map (Equiv.refl Bool).invFun [decide (z = p.2.1)]))
    rw [hinit, hhalt]
    exact hall
  · obtain ⟨htCmp, _⟩ := Classical.choose_spec hcmp
    have hL : L = p.1 + p.2.1.length + p.2.2.length + 2 := enc_length p
    have hsteps1 : hrun1.steps ≤ ci.time.eval L := hrun1.steps_le_m
    have hw_len : w.length ≤ (lenPoly1 ci).eval L := by
      have h1 := output_length_le ci p
      have hmul : maxPushes ci.tm * hrun1.steps ≤ maxPushes ci.tm * ci.time.eval L :=
        Nat.mul_le_mul_left _ hsteps1
      have hpe : (lenPoly1 ci).eval L = L + maxPushes ci.tm * ci.time.eval L := by
        simp [lenPoly1]
      change w.length ≤ (enc p).length + maxPushes ci.tm * hrun1.steps at h1
      omega
    have hsteps2 : hrun2.steps ≤ (cf.time.comp (lenPoly1 ci)).eval L := by
      have h1 : hrun2.steps ≤ cf.time.eval w.length := hrun2.steps_le_m
      have h2 : cf.time.eval w.length ≤ cf.time.eval ((lenPoly1 ci).eval L) :=
        poly_eval_mono cf.time hw_len
      rw [Polynomial.eval_comp]
      exact h1.trans h2
    have hz_len : z.length ≤ (lenPoly1 ci).eval L +
        maxPushes cf.tm * (cf.time.comp (lenPoly1 ci)).eval L := by
      have h1 := output_length_le cf w
      have hmul : maxPushes cf.tm * hrun2.steps ≤
          maxPushes cf.tm * (cf.time.comp (lenPoly1 ci)).eval L :=
        Nat.mul_le_mul_left _ hsteps2
      change z.length ≤ w.length + maxPushes cf.tm * hrun2.steps at h1
      omega
    have hpoly : (timePoly ci cf).eval L =
        4 * L + 12 + ci.time.eval L + 3 * (lenPoly1 ci).eval L +
          (maxPushes cf.tm + 1) * (cf.time.comp (lenPoly1 ci)).eval L := by
      simp [timePoly]
    have hmul_dist :
        (maxPushes cf.tm + 1) * (cf.time.comp (lenPoly1 ci)).eval L =
          maxPushes cf.tm * (cf.time.comp (lenPoly1 ci)).eval L +
            (cf.time.comp (lenPoly1 ci)).eval L := by
      ring
    change (((((((((p.1 + 1) + (p.2.1.length + 1)) + (p.2.2.length + 1)) +
      (L + 1)) + (p.2.1.length + 1)) + hrun1.steps) + (w.length + 1)) +
      (w.length + 1)) + hrun2.steps) + tCmp ≤ (timePoly ci cf).eval L
    rw [hpoly, hmul_dist]
    have htCmp' : tCmp ≤ z.length + p.2.1.length + 3 := htCmp
    omega
