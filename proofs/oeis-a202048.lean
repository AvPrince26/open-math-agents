import OMAStatements.S_oeis_a202048
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-
# Compact transfer-matrix proof of OEIS A202048

Only 12 binary rows of length 6 avoid `001` and `110`. Indexing valid `(n + 2) × 6` grids by
their top two valid rows `(i, j) : Fin 12 × Fin 12` yields a 144-state linear transfer
operator `T`. One kernel check verifies `(I - T)^7 v_0 = 0` on all 144 states along with
`a 1..7`; linearity induction then proves the order-7 recurrence for all `n ≥ 8`, from which
both the generating function and the order-8 recurrence follow directly.
-/

namespace OMA.P_oeis_a202048

open OMA.S_oeis_a202048 PowerSeries

private instance (b0 b1 b2 : Fin 2) : Decidable (avoids3 b0 b1 b2) := by
  unfold avoids3; infer_instance

private def validRow (r : Fin 6 → Fin 2) : Prop :=
  ∀ c : Fin 4, avoids3 (r ⟨c.1, by omega⟩) (r ⟨c.1 + 1, by omega⟩) (r ⟨c.1 + 2, by omega⟩)

private instance (r : Fin 6 → Fin 2) : Decidable (validRow r) := by
  unfold validRow; infer_instance

private def rowMasks : List ℕ := [0, 1, 2, 5, 10, 21, 42, 53, 58, 61, 62, 63]

private def rowVec (i : Fin 12) (c : Fin 6) : Fin 2 :=
  ⟨((rowMasks.getD i.1 0) >>> c.1) % 2, Nat.mod_lt _ (by decide)⟩

private def rowCode (r : Fin 6 → Fin 2) : ℕ :=
  ∑ c : Fin 6, (r c).1 * 2 ^ c.1

private def compat (i j k : Fin 12) : Bool :=
  (List.finRange 6).all fun c => decide (avoids3 (rowVec i c) (rowVec j c) (rowVec k c))

private def rowEquiv : {r : Fin 6 → Fin 2 // validRow r} ≃ Fin 12 where
  toFun r := ⟨(rowMasks.idxOf (rowCode r.1)) % 12, Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨rowVec i, by
    revert i; decide +kernel⟩
  left_inv := by
    rintro ⟨r, hr⟩
    apply Subtype.ext
    revert r hr
    decide +kernel
  right_inv := by
    intro i
    revert i
    decide +kernel

private lemma compat_iff (i j k : Fin 12) :
    compat i j k = true ↔ ∀ c : Fin 6, avoids3 (rowVec i c) (rowVec j c) (rowVec k c) := by
  unfold compat
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]

private def dp : ℕ → Fin 12 → Fin 12 → ℤ
  | 0, _, _ => 1
  | n + 1, i, j => ∑ k : Fin 12, if compat i j k then dp n j k else 0

private def nextL (adj : List (List ℕ)) (v : List ℤ) : List ℤ :=
  adj.map fun ks => (ks.map fun idx => v.getD idx 0).sum

private def adjL : List (List ℕ) :=
  (List.finRange 12).flatMap fun i =>
    (List.finRange 12).map fun j =>
      (List.finRange 12).filterMap fun k =>
        if compat i j k then some (j.1 * 12 + k.1) else none

private def vecL : ℕ → List ℤ
  | 0 => List.replicate 144 1
  | n + 1 => nextL adjL (vecL n)

private def checkVecs (v0 v1 v2 v3 v4 v5 v6 v7 : List ℤ) : Bool :=
  decide (v1.sum = 636) &&
  decide (v2.sum = 1968) &&
  decide (v3.sum = 4980) &&
  decide (v4.sum = 11016) &&
  decide (v5.sum = 22092) &&
  decide (v6.sum = 41088) &&
  decide (v7.sum = 71964) &&
  (List.range 144).all fun idx =>
    decide (v7.getD idx 0 - 7 * v6.getD idx 0 + 21 * v5.getD idx 0 - 35 * v4.getD idx 0 +
      35 * v3.getD idx 0 - 21 * v2.getD idx 0 + 7 * v1.getD idx 0 - v0.getD idx 0 = 0)

private def checkKernel : Bool :=
  let a := adjL
  let v0 := List.replicate 144 (1 : ℤ)
  let v1 := nextL a v0
  let v2 := nextL a v1
  let v3 := nextL a v2
  let v4 := nextL a v3
  let v5 := nextL a v4
  let v6 := nextL a v5
  let v7 := nextL a v6
  checkVecs v0 v1 v2 v3 v4 v5 v6 v7

private lemma hkernel : checkKernel = true := by decide +kernel

private lemma vecL_eq_dp (n : ℕ) :
    ∀ i j : Fin 12, (vecL n).getD (i.1 * 12 + j.1) 0 = dp n i j := by
  induction n with
  | zero =>
    decide +kernel
  | succ n ih =>
    intro i j
    have hidx : adjL.getD (i.1 * 12 + j.1) [] =
        (List.finRange 12).filterMap fun k =>
          if compat i j k then some (j.1 * 12 + k.1) else none := by
      revert i j; decide +kernel
    have hlen : i.1 * 12 + j.1 < adjL.length := by
      have : adjL.length = 144 := by decide +kernel
      omega
    have hget : (nextL adjL (vecL n)).getD (i.1 * 12 + j.1) 0 =
        ((adjL.getD (i.1 * 12 + j.1) []).map fun idx => (vecL n).getD idx 0).sum := by
      unfold nextL
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
        Option.map_some, Option.getD_some]
    change (nextL adjL (vecL n)).getD (i.1 * 12 + j.1) 0 =
      ∑ k : Fin 12, if compat i j k then dp n j k else 0
    rw [hget, hidx, Fin.sum_univ_def]
    have hfm : ∀ l : List (Fin 12),
        ((l.filterMap fun k => if compat i j k then some (j.1 * 12 + k.1) else none).map
          fun idx => (vecL n).getD idx 0).sum =
        (l.map fun k => if compat i j k then dp n j k else 0).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons k ks ihk =>
        by_cases hc : compat i j k = true
        · simp only [List.filterMap_cons, hc, ↓reduceIte, List.map_cons, List.sum_cons,
            ih j k, ihk]
        · simp only [List.filterMap_cons, hc, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons, ihk, zero_add]
    exact hfm (List.finRange 12)

private lemma sum_dp_eq_vecL (n : ℕ) :
    (∑ i : Fin 12, ∑ j : Fin 12, dp n i j) = (vecL n).sum := by
  have hlen : (vecL n).length = 144 := by
    induction n with
    | zero => rfl
    | succ n _ =>
      change (adjL.map _).length = 144
      rw [List.length_map]
      decide +kernel
  have hsum : (vecL n).sum = ((List.range 144).map fun idx => (vecL n).getD idx 0).sum := by
    have : List.map (fun idx => (vecL n).getD idx 0) (List.range 144) = vecL n := by
      apply List.ext_getElem
      · simp [hlen]
      · intro idx h1 h2
        simp [List.getD_eq_getElem?_getD, h2]
    rw [this]
  rw [hsum]
  have hr : List.range 144 = (List.finRange 12).flatMap fun i =>
      (List.finRange 12).map fun j => i.1 * 12 + j.1 := by decide +kernel
  have hsf : ∀ (l : List (Fin 12)) (g : Fin 12 → List ℤ),
      (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
    intro l g
    induction l with
    | nil => rfl
    | cons a as ih => simp [ih]
  rw [hr, List.map_flatMap, hsf, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [List.map_map, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro j _
  exact (vecL_eq_dp n i j).symm

private lemma card_valid_with_top (n : ℕ) (i j : Fin 12) :
    (Fintype.card {A : Fin (n + 2) → Fin 6 → Fin 2 //
      isValid n A ∧ A 0 = rowVec i ∧ A 1 = rowVec j} : ℤ) = dp n i j := by
  induction n generalizing i j with
  | zero =>
    have huniq : Fintype.card {A : Fin 2 → Fin 6 → Fin 2 //
        isValid 0 A ∧ A 0 = rowVec i ∧ A 1 = rowVec j} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨fun r => if r.1 = 0 then rowVec i else rowVec j, ⟨?_, rfl, rfl⟩⟩, ?_⟩
      · refine ⟨fun r => ?_, fun _ r => Fin.elim0 r⟩
        fin_cases r
        · exact (rowEquiv.symm i).2
        · exact (rowEquiv.symm j).2
      · rintro ⟨A, _, h0, h1⟩
        apply Subtype.ext; funext r
        fin_cases r
        · exact h0
        · exact h1
    simp [dp, huniq]
  | succ n ih =>
    have hsplit : Fintype.card {A : Fin (n + 3) → Fin 6 → Fin 2 //
        isValid (n + 1) A ∧ A 0 = rowVec i ∧ A 1 = rowVec j} =
      ∑ k : Fin 12, if compat i j k then
        Fintype.card {B : Fin (n + 2) → Fin 6 → Fin 2 //
          isValid n B ∧ B 0 = rowVec j ∧ B 1 = rowVec k} else 0 := by
      have heq : Fintype.card {A : Fin (n + 3) → Fin 6 → Fin 2 //
          isValid (n + 1) A ∧ A 0 = rowVec i ∧ A 1 = rowVec j} =
        Fintype.card (Σ k : {k : Fin 12 // compat i j k = true},
          {B : Fin (n + 2) → Fin 6 → Fin 2 //
            isValid n B ∧ B 0 = rowVec j ∧ B 1 = rowVec k.1}) := by
        apply Fintype.card_congr
        refine
          { toFun := fun ⟨A, hV, h0, h1⟩ =>
              let k : Fin 12 := rowEquiv ⟨A 2, hV.1 2⟩
              have hk : A 2 = rowVec k := by
                have := congrArg Subtype.val (rowEquiv.left_inv ⟨A 2, hV.1 2⟩)
                exact this.symm
              ⟨⟨k, (compat_iff i j k).mpr fun c => by
                  have h2 : (⟨2, by omega⟩ : Fin (n + 3)) = 2 :=
                    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 < n + 3)])
                  simpa [h0, h1, h2, hk] using hV.2 c 0⟩,
               ⟨fun r => A r.succ, ⟨⟨fun r => hV.1 r.succ, fun c r => hV.2 c r.succ⟩,
                 h1, hk⟩⟩⟩
            invFun := fun ⟨⟨k, hck⟩, ⟨B, hVB, hB0, hB1⟩⟩ =>
              ⟨Fin.cons (rowVec i) B, ⟨⟨fun r => by
                  refine Fin.cases ?_ (fun r' => hVB.1 r') r
                  exact (rowEquiv.symm i).2,
                fun c r => by
                  refine Fin.cases ?_ (fun r' => hVB.2 c r') r
                  have hc := (compat_iff i j k).mp hck c
                  have h2 : (Fin.cons (rowVec i) B : Fin (n + 3) → Fin 6 → Fin 2)
                      (⟨2, by omega⟩ : Fin (n + 3)) = B 1 := by
                    have hidx : (⟨2, by omega⟩ : Fin (n + 3)) = (1 : Fin (n + 2)).succ :=
                      Fin.ext (by
                        change 2 = (1 : Fin (n + 2)).val + 1
                        simp [Nat.mod_eq_of_lt (by omega : 1 < n + 2)])
                    rw [hidx, Fin.cons_succ]
                  simpa [h2, hB0, hB1] using hc⟩, rfl, hB0⟩⟩
            left_inv := fun ⟨A, _, h0, _⟩ => by
              apply Subtype.ext; funext r
              refine Fin.cases ?_ (fun _ => rfl) r
              exact h0.symm
            right_inv := fun ⟨⟨k, hck⟩, ⟨B, hVB, hB0, hB1⟩⟩ => by
              have hk : rowEquiv ⟨B 1, hVB.1 1⟩ = k := by
                have : (⟨B 1, hVB.1 1⟩ : {r : Fin 6 → Fin 2 // validRow r}) = rowEquiv.symm k :=
                  Subtype.ext hB1
                rw [this, rowEquiv.apply_symm_apply]
              have hsig : ∀ {a b : {k : Fin 12 // compat i j k = true}} (hab : a = b)
                  {x : {C : Fin (n + 2) → Fin 6 → Fin 2 // isValid n C ∧ C 0 = rowVec j ∧ C 1 = rowVec a.1}}
                  {y : {C : Fin (n + 2) → Fin 6 → Fin 2 // isValid n C ∧ C 0 = rowVec j ∧ C 1 = rowVec b.1}},
                  x.1 = y.1 → (⟨a, x⟩ : Σ c : {k : Fin 12 // compat i j k = true},
                    {C : Fin (n + 2) → Fin 6 → Fin 2 // isValid n C ∧ C 0 = rowVec j ∧ C 1 = rowVec c.1}) =
                  ⟨b, y⟩ := by
                rintro a _ rfl ⟨x, _⟩ ⟨y, _⟩ hxy; subst hxy; rfl
              exact hsig (Subtype.ext hk) rfl }
      rw [heq, Fintype.card_sigma]
      rw [← Finset.sum_subtype (Finset.univ.filter fun k : Fin 12 => compat i j k = true)
        (p := fun k : Fin 12 => compat i j k = true) (fun k => by simp)
        (fun k => Fintype.card {B : Fin (n + 2) → Fin 6 → Fin 2 //
          isValid n B ∧ B 0 = rowVec j ∧ B 1 = rowVec k})]
      rw [Finset.sum_filter]
    rw [hsplit]
    push_cast
    congr 1; funext k
    by_cases hc : compat i j k = true
    · simp [hc, ih j k]
    · simp [hc]

private lemma a_eq_sum_dp (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℤ) = ∑ i : Fin 12, ∑ j : Fin 12, dp n i j := by
  unfold a
  rw [if_neg (by omega)]
  have hpart : Fintype.card {A : Fin (n + 2) → Fin 6 → Fin 2 // isValid n A} =
      ∑ i : Fin 12, ∑ j : Fin 12,
        Fintype.card {A : Fin (n + 2) → Fin 6 → Fin 2 //
          isValid n A ∧ A 0 = rowVec i ∧ A 1 = rowVec j} := by
    have heq : Fintype.card {A : Fin (n + 2) → Fin 6 → Fin 2 // isValid n A} =
        Fintype.card (Σ p : Fin 12 × Fin 12,
          {A : Fin (n + 2) → Fin 6 → Fin 2 //
            isValid n A ∧ A 0 = rowVec p.1 ∧ A 1 = rowVec p.2}) := by
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨A, hV⟩ =>
            let i := rowEquiv ⟨A 0, hV.1 0⟩
            let j := rowEquiv ⟨A 1, hV.1 1⟩
            ⟨(i, j), ⟨A, hV,
              (congrArg Subtype.val (rowEquiv.left_inv ⟨A 0, hV.1 0⟩)).symm,
              (congrArg Subtype.val (rowEquiv.left_inv ⟨A 1, hV.1 1⟩)).symm⟩⟩
          invFun := fun ⟨_, ⟨A, hV, _, _⟩⟩ => ⟨A, hV⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨i, j⟩, ⟨A, hV, h0, h1⟩⟩ => by
            have hi : rowEquiv ⟨A 0, hV.1 0⟩ = i := by
              have : (⟨A 0, hV.1 0⟩ : {r : Fin 6 → Fin 2 // validRow r}) = rowEquiv.symm i :=
                Subtype.ext h0
              rw [this, rowEquiv.apply_symm_apply]
            have hj : rowEquiv ⟨A 1, hV.1 1⟩ = j := by
              have : (⟨A 1, hV.1 1⟩ : {r : Fin 6 → Fin 2 // validRow r}) = rowEquiv.symm j :=
                Subtype.ext h1
              rw [this, rowEquiv.apply_symm_apply]
            have hsig : ∀ {a b : Fin 12 × Fin 12} (hab : a = b)
                {x : {B : Fin (n + 2) → Fin 6 → Fin 2 // isValid n B ∧ B 0 = rowVec a.1 ∧ B 1 = rowVec a.2}}
                {y : {B : Fin (n + 2) → Fin 6 → Fin 2 // isValid n B ∧ B 0 = rowVec b.1 ∧ B 1 = rowVec b.2}},
                x.1 = y.1 → (⟨a, x⟩ : Σ p : Fin 12 × Fin 12,
                  {B : Fin (n + 2) → Fin 6 → Fin 2 // isValid n B ∧ B 0 = rowVec p.1 ∧ B 1 = rowVec p.2}) =
                ⟨b, y⟩ := by
              rintro a _ rfl ⟨x, _⟩ ⟨y, _⟩ hxy; subst hxy; rfl
            exact hsig (Prod.ext hi hj) rfl }
    rw [heq, Fintype.card_sigma, Fintype.sum_prod_type]
  rw [hpart]
  push_cast
  congr 1; funext i; congr 1; funext j
  exact card_valid_with_top n i j

private lemma main_aux :
    (PowerSeries.mk fun n => (a n : ℚ)) * (1 - PowerSeries.X) ^ 7 =
      12 * PowerSeries.X * (53 - 207 * PowerSeries.X + 380 * PowerSeries.X ^ 2 -
        398 * PowerSeries.X ^ 3 + 245 * PowerSeries.X ^ 4 - 83 * PowerSeries.X ^ 5 +
        12 * PowerSeries.X ^ 6) ∧
    ∀ n : ℕ, 8 < n →
      (a n : ℤ) = 8 * (a (n - 1) : ℤ) - 28 * (a (n - 2) : ℤ) + 56 * (a (n - 3) : ℤ) -
        70 * (a (n - 4) : ℤ) + 56 * (a (n - 5) : ℤ) - 28 * (a (n - 6) : ℤ) +
        8 * (a (n - 7) : ℤ) - (a (n - 8) : ℤ) := by
  have hk : checkVecs (vecL 0) (vecL 1) (vecL 2) (vecL 3) (vecL 4) (vecL 5) (vecL 6) (vecL 7) = true :=
    hkernel
  unfold checkVecs at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hk
  rcases hk with ⟨⟨⟨⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩, hv5⟩, hv6⟩, hv7⟩, hrec0⟩
  have hdp_rec : ∀ m i j,
      dp (m + 7) i j - 7 * dp (m + 6) i j + 21 * dp (m + 5) i j - 35 * dp (m + 4) i j +
        35 * dp (m + 3) i j - 21 * dp (m + 2) i j + 7 * dp (m + 1) i j - dp m i j = 0 := by
    intro m
    induction m with
    | zero =>
      intro i j
      have hlt : i.1 * 12 + j.1 < 144 := by omega
      have h0 := hrec0 (i.1 * 12 + j.1) hlt
      simpa only [vecL_eq_dp] using h0
    | succ m ih =>
      intro i j
      simp only [dp]
      have hlin : ∀ k : Fin 12,
          (if compat i j k then dp (m + 7) j k else 0) -
            7 * (if compat i j k then dp (m + 6) j k else 0) +
            21 * (if compat i j k then dp (m + 5) j k else 0) -
            35 * (if compat i j k then dp (m + 4) j k else 0) +
            35 * (if compat i j k then dp (m + 3) j k else 0) -
            21 * (if compat i j k then dp (m + 2) j k else 0) +
            7 * (if compat i j k then dp (m + 1) j k else 0) -
            (if compat i j k then dp m j k else 0) = 0 := by
        intro k
        by_cases hc : compat i j k = true
        · simp only [hc, ↓reduceIte]; exact ih j k
        · simp [hc]
      have hsum0 : ∑ k : Fin 12,
          ((if compat i j k then dp (m + 7) j k else 0) -
            7 * (if compat i j k then dp (m + 6) j k else 0) +
            21 * (if compat i j k then dp (m + 5) j k else 0) -
            35 * (if compat i j k then dp (m + 4) j k else 0) +
            35 * (if compat i j k then dp (m + 3) j k else 0) -
            21 * (if compat i j k then dp (m + 2) j k else 0) +
            7 * (if compat i j k then dp (m + 1) j k else 0) -
            (if compat i j k then dp m j k else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ => hlin k
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum0
      exact hsum0
  have ha_rec7 : ∀ n : ℕ, 8 ≤ n →
      (a n : ℤ) - 7 * a (n - 1) + 21 * a (n - 2) - 35 * a (n - 3) +
        35 * a (n - 4) - 21 * a (n - 5) + 7 * a (n - 6) - a (n - 7) = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have hm1 : 1 ≤ m := by omega
    rw [a_eq_sum_dp (m + 7) (by omega), a_eq_sum_dp (m + 7 - 1) (by omega),
      a_eq_sum_dp (m + 7 - 2) (by omega), a_eq_sum_dp (m + 7 - 3) (by omega),
      a_eq_sum_dp (m + 7 - 4) (by omega), a_eq_sum_dp (m + 7 - 5) (by omega),
      a_eq_sum_dp (m + 7 - 6) (by omega), a_eq_sum_dp (m + 7 - 7) (by omega)]
    have hsum0 : ∑ i : Fin 12, ∑ j : Fin 12,
        (dp (m + 7) i j - 7 * dp (m + 6) i j + 21 * dp (m + 5) i j - 35 * dp (m + 4) i j +
          35 * dp (m + 3) i j - 21 * dp (m + 2) i j + 7 * dp (m + 1) i j - dp m i j) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hdp_rec m i j
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum0
    simpa [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
      show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega,
      show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega,
      show m + 7 - 7 = m by omega] using hsum0
  have ha_rec8 : ∀ n : ℕ, 8 < n →
      (a n : ℤ) = 8 * (a (n - 1) : ℤ) - 28 * (a (n - 2) : ℤ) + 56 * (a (n - 3) : ℤ) -
        70 * (a (n - 4) : ℤ) + 56 * (a (n - 5) : ℤ) - 28 * (a (n - 6) : ℤ) +
        8 * (a (n - 7) : ℤ) - (a (n - 8) : ℤ) := by
    intro n hn
    have h1 := ha_rec7 n (by omega)
    have h2 := ha_rec7 (n - 1) (by omega)
    simp only [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
      show n - 1 - 3 = n - 4 by omega, show n - 1 - 4 = n - 5 by omega,
      show n - 1 - 5 = n - 6 by omega, show n - 1 - 6 = n - 7 by omega,
      show n - 1 - 7 = n - 8 by omega] at h2
    linarith
  refine ⟨?_, ha_rec8⟩
  have ha0 : (a 0 : ℤ) = 0 := rfl
  have ha1 : (a 1 : ℤ) = 636 := by rw [a_eq_sum_dp 1 (by omega), sum_dp_eq_vecL]; exact hv1
  have ha2 : (a 2 : ℤ) = 1968 := by rw [a_eq_sum_dp 2 (by omega), sum_dp_eq_vecL]; exact hv2
  have ha3 : (a 3 : ℤ) = 4980 := by rw [a_eq_sum_dp 3 (by omega), sum_dp_eq_vecL]; exact hv3
  have ha4 : (a 4 : ℤ) = 11016 := by rw [a_eq_sum_dp 4 (by omega), sum_dp_eq_vecL]; exact hv4
  have ha5 : (a 5 : ℤ) = 22092 := by rw [a_eq_sum_dp 5 (by omega), sum_dp_eq_vecL]; exact hv5
  have ha6 : (a 6 : ℤ) = 41088 := by rw [a_eq_sum_dp 6 (by omega), sum_dp_eq_vecL]; exact hv6
  have ha7 : (a 7 : ℤ) = 71964 := by rw [a_eq_sum_dp 7 (by omega), sum_dp_eq_vecL]; exact hv7
  let f : ℚ⟦X⟧ := mk fun n => (a n : ℚ)
  have hL : f * (1 - X) ^ 7 =
      f - C (7 : ℚ) * (X ^ 1 * f) + C (21 : ℚ) * (X ^ 2 * f) - C (35 : ℚ) * (X ^ 3 * f) +
        C (35 : ℚ) * (X ^ 4 * f) - C (21 : ℚ) * (X ^ 5 * f) + C (7 : ℚ) * (X ^ 6 * f) -
        X ^ 7 * f := by
    simp only [map_ofNat]; ring
  have hR : (12 * X * (53 - 207 * X + 380 * X ^ 2 - 398 * X ^ 3 + 245 * X ^ 4 -
        83 * X ^ 5 + 12 * X ^ 6) : ℚ⟦X⟧) =
      C (636 : ℚ) * X ^ 1 - C (2484 : ℚ) * X ^ 2 + C (4560 : ℚ) * X ^ 3 -
        C (4776 : ℚ) * X ^ 4 + C (2940 : ℚ) * X ^ 5 - C (996 : ℚ) * X ^ 6 +
        C (144 : ℚ) * X ^ 7 := by
    simp only [map_ofNat]; ring
  change f * (1 - X) ^ 7 = _
  rw [hL, hR]
  ext n
  simp only [f, map_add, map_sub, coeff_C_mul, coeff_mk, coeff_X_pow_mul', coeff_X_pow]
  have hq0 : (a 0 : ℚ) = 0 := by exact_mod_cast ha0
  have hq1 : (a 1 : ℚ) = 636 := by exact_mod_cast ha1
  have hq2 : (a 2 : ℚ) = 1968 := by exact_mod_cast ha2
  have hq3 : (a 3 : ℚ) = 4980 := by exact_mod_cast ha3
  have hq4 : (a 4 : ℚ) = 11016 := by exact_mod_cast ha4
  have hq5 : (a 5 : ℚ) = 22092 := by exact_mod_cast ha5
  have hq6 : (a 6 : ℚ) = 41088 := by exact_mod_cast ha6
  have hq7 : (a 7 : ℚ) = 71964 := by exact_mod_cast ha7
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n
    · simp only [hq0]; norm_num
    · simp only [hq0, hq1]; norm_num
    · simp only [hq0, hq1, hq2]; norm_num
    · simp only [hq0, hq1, hq2, hq3]; norm_num
    · simp only [hq0, hq1, hq2, hq3, hq4]; norm_num
    · simp only [hq0, hq1, hq2, hq3, hq4, hq5]; norm_num
    · simp only [hq0, hq1, hq2, hq3, hq4, hq5, hq6]; norm_num
    · simp only [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7]; norm_num
  · have hq : (a n : ℚ) - 7 * a (n - 1) + 21 * a (n - 2) - 35 * a (n - 3) +
        35 * a (n - 4) - 21 * a (n - 5) + 7 * a (n - 6) - a (n - 7) = 0 := by
      exact_mod_cast ha_rec7 n h
    simp [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
      show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega,
      show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
      show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega]
    linarith

end OMA.P_oeis_a202048

theorem OMA.solution : type_of% @OMA.S_oeis_a202048.main := OMA.P_oeis_a202048.main_aux
