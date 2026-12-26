import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H3_R1

/-!
# Dicke-subspace reduction for `minimum-symmetric-qubit-code-three-errors.R1.H2.R1.H3.R1.H1` (`n = 34`)

Adapted from Chucheng Xiang's MIT-licensed `pi-qec-t3-exact` v1.0.0
(https://doi.org/10.5281/zenodo.25003938, `lean/PIQEC/Defs.lean`, `PauliDicke.lean`,
and `Lower/SpinCasimir.lean`).
Copyright (c) 2026 Chucheng Xiang (MIT License).
-/

namespace DickeH1

open OMA.S_minimum_symmetric_qubit_code_three_errors

private def hw {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i = true)).card

private lemma hw_le {n : ℕ} (x : Fin n → Bool) : hw x ≤ n := by
  calc hw x
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

private lemma eq_of_isSymmetric_of_hw_eq {n : ℕ} {c : (Fin n → Bool) → ℂ}
    (hc : IsSymmetric c) {x y : Fin n → Bool} (hxy : hw x = hw y) : c x = c y := by
  let Sx : Finset (Fin n) := Finset.univ.filter (fun i => x i = true)
  let Sy : Finset (Fin n) := Finset.univ.filter (fun i => y i = true)
  have hcardT : Fintype.card {i : Fin n // i ∈ Sx} = Fintype.card {i : Fin n // i ∈ Sy} := by
    rw [Fintype.card_coe, Fintype.card_coe]; exact hxy
  have hcardF : Fintype.card {i : Fin n // i ∉ Sx} = Fintype.card {i : Fin n // i ∉ Sy} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    have : Sx.card = Sy.card := hxy
    omega
  let eT : {i : Fin n // i ∈ Sx} ≃ {i : Fin n // i ∈ Sy} := Fintype.equivOfCardEq hcardT
  let eF : {i : Fin n // i ∉ Sx} ≃ {i : Fin n // i ∉ Sy} := Fintype.equivOfCardEq hcardF
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i => if h : i ∈ Sx then (eT ⟨i, h⟩).1 else (eF ⟨i, h⟩).1
      invFun := fun j => if h : j ∈ Sy then (eT.symm ⟨j, h⟩).1 else (eF.symm ⟨j, h⟩).1
      left_inv := fun i => by
        by_cases h : i ∈ Sx
        · simp only [h, ↓reduceDIte, (eT ⟨i, h⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · simp only [h, ↓reduceDIte, (eF ⟨i, h⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun j => by
        by_cases h : j ∈ Sy
        · simp only [h, ↓reduceDIte, (eT.symm ⟨j, h⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
        · simp only [h, ↓reduceDIte, (eF.symm ⟨j, h⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply] }
  have hcomp : y ∘ σ = x := by
    funext i
    by_cases h : i ∈ Sx
    · have hy : y (σ i) = true := by
        have hm : σ i ∈ Sy := by
          change (if h : i ∈ Sx then (eT ⟨i, h⟩).1 else (eF ⟨i, h⟩).1) ∈ Sy
          rw [dif_pos h]; exact (eT ⟨i, h⟩).2
        exact (Finset.mem_filter.mp hm).2
      have hx : x i = true := (Finset.mem_filter.mp h).2
      simp [hy, hx]
    · have hy : y (σ i) = false := by
        have hm : σ i ∉ Sy := by
          change (if h : i ∈ Sx then (eT ⟨i, h⟩).1 else (eF ⟨i, h⟩).1) ∉ Sy
          rw [dif_neg h]; exact (eF ⟨i, h⟩).2
        cases hyb : y (σ i)
        · rfl
        · exfalso; exact hm (by simp [Sy, hyb])
      have hx : x i = false := by
        cases hxb : x i
        · rfl
        · exfalso; exact h (by simp [Sx, hxb])
      simp [hy, hx]
  rw [← hcomp, hc σ y]

private lemma exists_dickeFun_of_isSymmetric {n : ℕ} {c : (Fin n → Bool) → ℂ}
    (hc : IsSymmetric c) :
    ∃ f : ℕ → ℂ, ∀ x : Fin n → Bool, c x = f (hw x) := by
  let stdVec : ℕ → (Fin n → Bool) := fun k i => decide (i.1 < k)
  have hstd_hw : ∀ k : ℕ, k ≤ n → hw (stdVec k) = k := by
    intro k hk
    unfold hw stdVec
    have him : (Finset.univ.filter (fun i : Fin n => decide (i.1 < k) = true)).image Fin.val =
        Finset.range k := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]
  refine ⟨fun k => c (stdVec k), fun x => ?_⟩
  exact eq_of_isSymmetric_of_hw_eq hc (hstd_hw (hw x) (hw_le x)).symm

private lemma innerProd_hw {n : ℕ} (U V : ℕ → ℂ) :
    innerProd (fun x : Fin n → Bool => U (hw x))
              (fun x : Fin n → Bool => V (hw x)) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (star (U k) * V k) := by
  unfold innerProd hw
  let f : ℕ → ℂ := fun k => star (U k) * V k
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun x => Finset.univ.filter (fun i => x i = true)
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun x => by
        funext i
        by_cases h : x i = true <;> simp [h]
      right_inv := fun s => by
        ext i
        simp }
  have h1 : (∑ x : Fin n → Bool, f (Finset.univ.filter (fun i : Fin n => x i = true)).card) =
      ∑ s : Finset (Fin n), f s.card :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  change (∑ x : Fin n → Bool, f (Finset.univ.filter (fun i : Fin n => x i = true)).card) = _
  rw [h1]
  have hpart : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.range (n + 1)).biUnion
        (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin n))) := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, true_iff]
    exact ⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s), rfl⟩
  have hdisj : Set.PairwiseDisjoint
      (Finset.range (n + 1) : Set ℕ)
      (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin n))) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [Finset.mem_powersetCard] at hs₁ hs₂
    exact hne (hs₁.2.symm.trans hs₂.2)
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hconst : ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), f s.card =
      ∑ _s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), f k := by
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [(Finset.mem_powersetCard.mp hs).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

lemma h1_of_admissible {n : ℕ} (hadm : Admissible n) :
    ∃ U : Fin 2 → ℕ → ℂ,
      (∀ a b : Fin 2,
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (star (U a k) * U b k)) =
          if a = b then 1 else 0) ∧
      (∀ P : Fin n → Pauli, pauliWeight P ≤ 6 →
        ∃ lam : ℂ, ∀ a b : Fin 2,
          innerProd
            (fun x => U a (Finset.univ.filter (fun i : Fin n => x i = true)).card)
            (applyPauli P (fun x => U b (Finset.univ.filter (fun i : Fin n => x i = true)).card)) =
              if a = b then lam else 0) := by
  rcases hadm with ⟨c, horth, hsym, hkl⟩
  obtain ⟨U₀, hU₀⟩ := exists_dickeFun_of_isSymmetric (hsym 0)
  obtain ⟨U₁, hU₁⟩ := exists_dickeFun_of_isSymmetric (hsym 1)
  let U : Fin 2 → ℕ → ℂ := fun a => if a = 0 then U₀ else U₁
  have hceq : ∀ a : Fin 2, c a = fun x => U a (hw x) := by
    intro a
    funext x
    fin_cases a
    · simpa [U] using hU₀ x
    · simpa [U] using hU₁ x
  refine ⟨U, ?_, ?_⟩
  · intro a b
    rw [← innerProd_hw (U a) (U b), ← hceq a, ← hceq b]
    exact horth a b
  · intro P hwt
    rcases hkl P hwt with ⟨lam, hlam⟩
    refine ⟨lam, fun a b => ?_⟩
    change innerProd (fun x => U a (hw x)) (applyPauli P (fun x => U b (hw x))) = _
    rw [← hceq a, ← hceq b]
    exact hlam a b

end DickeH1

theorem OMA.solution : OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H3_R1.H1 :=
  fun hadm => DickeH1.h1_of_admissible hadm
