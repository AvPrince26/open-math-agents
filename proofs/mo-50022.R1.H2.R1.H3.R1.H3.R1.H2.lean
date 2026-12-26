import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Step mo-50022.R1.H2.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction mo-50022.R1.H2.R1.H3.R1.H3.R1
-- Credit: @benfavre

open Polynomial Finset

namespace OMA_mo_50022_H2_Helper

private noncomputable def l1C (q : Polynomial ℂ) : ℝ :=
  ∑ i ∈ q.support, ‖q.coeff i‖

private lemma l1C_nonneg (q : Polynomial ℂ) : 0 ≤ l1C q :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma l1C_zero : l1C 0 = 0 := by
  simp [l1C]

private lemma l1C_eq_sum_of_subset {q : Polynomial ℂ} {s : Finset ℕ} (hs : q.support ⊆ s) :
    l1C q = ∑ i ∈ s, ‖q.coeff i‖ := by
  unfold l1C
  apply Finset.sum_subset hs
  intro i _ hi
  rw [Polynomial.notMem_support_iff.mp hi, norm_zero]

private lemma l1C_monomial (k : ℕ) (c : ℂ) : l1C (Polynomial.monomial k c) = ‖c‖ := by
  by_cases hc : c = 0
  · subst hc; simp [l1C]
  · simp [l1C, Polynomial.support_monomial k hc]

private lemma l1C_C (c : ℂ) : l1C (C c) = ‖c‖ := by
  rw [← Polynomial.monomial_zero_left]
  exact l1C_monomial 0 c

private lemma l1C_X_pow (k : ℕ) : l1C ((X : Polynomial ℂ) ^ k) = 1 := by
  rw [Polynomial.X_pow_eq_monomial, l1C_monomial, norm_one]

private lemma l1C_neg (q : Polynomial ℂ) : l1C (-q) = l1C q := by
  unfold l1C
  rw [Polynomial.support_neg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_neg, norm_neg]

private lemma l1C_add_le (u v : Polynomial ℂ) : l1C (u + v) ≤ l1C u + l1C v := by
  classical
  let s := u.support ∪ v.support
  have hu : u.support ⊆ s := Finset.subset_union_left
  have hv : v.support ⊆ s := Finset.subset_union_right
  have huv : (u + v).support ⊆ s := Polynomial.support_add
  rw [l1C_eq_sum_of_subset huv, l1C_eq_sum_of_subset hu, l1C_eq_sum_of_subset hv,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_add]
  exact norm_add_le _ _

private lemma l1C_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    l1C (∑ x ∈ s, f x) ≤ ∑ x ∈ s, l1C (f x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [l1C_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1C_add_le _ _).trans (add_le_add (le_refl _) ih)

private lemma l1C_mul_le (u v : Polynomial ℂ) : l1C (u * v) ≤ l1C u * l1C v := by
  have hmul : u * v = ∑ i ∈ u.support, ∑ j ∈ v.support,
      Polynomial.monomial (i + j) (u.coeff i * v.coeff j) := by
    conv_lhs => rw [u.as_sum_support, v.as_sum_support]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.monomial_mul_monomial]
  rw [hmul]
  calc l1C (∑ i ∈ u.support, ∑ j ∈ v.support, Polynomial.monomial (i + j) (u.coeff i * v.coeff j))
      ≤ ∑ i ∈ u.support, l1C (∑ j ∈ v.support, Polynomial.monomial (i + j) (u.coeff i * v.coeff j)) :=
        l1C_sum_le _ _
    _ ≤ ∑ i ∈ u.support, ∑ j ∈ v.support, l1C (Polynomial.monomial (i + j) (u.coeff i * v.coeff j)) :=
        Finset.sum_le_sum fun i _ => l1C_sum_le _ _
    _ = ∑ i ∈ u.support, ∑ j ∈ v.support, ‖u.coeff i‖ * ‖v.coeff j‖ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [l1C_monomial, norm_mul]
    _ = l1C u * l1C v := by
        unfold l1C
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]

private lemma exists_mul_sub_pow (α : ℂ) (K : ℕ) :
    ∃ q : Polynomial ℂ, (X - C α) * q = X ^ K - C (α ^ K) := by
  induction K with
  | zero => exact ⟨0, by simp⟩
  | succ K ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨X * q + C (α ^ K), ?_⟩
    calc (X - C α) * (X * q + C (α ^ K))
        = X * ((X - C α) * q) + C (α ^ K) * (X - C α) := by ring
      _ = X * (X ^ K - C (α ^ K)) + C (α ^ K) * (X - C α) := by rw [hq]
      _ = X ^ (K + 1) - C (α ^ K) * C α := by rw [pow_succ']; ring
      _ = X ^ (K + 1) - C (α ^ (K + 1)) := by rw [← C_mul, ← pow_succ]

private lemma exists_mul_one_sub_inv_pow {α : ℂ} (hα : α ≠ 0) (K : ℕ) :
    ∃ q : Polynomial ℂ, (X - C α) * q = 1 - C (α⁻¹ ^ K) * X ^ K := by
  induction K with
  | zero => exact ⟨0, by simp⟩
  | succ K ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨q - C (α⁻¹ ^ (K + 1)) * X ^ K, ?_⟩
    have hmul : C (α⁻¹ ^ (K + 1)) * C α = C (α⁻¹ ^ K) := by
      rw [← C_mul, pow_succ, mul_assoc, inv_mul_cancel₀ hα, mul_one]
    calc (X - C α) * (q - C (α⁻¹ ^ (K + 1)) * X ^ K)
        = (X - C α) * q - C (α⁻¹ ^ (K + 1)) * X ^ (K + 1) +
            (C (α⁻¹ ^ (K + 1)) * C α) * X ^ K := by rw [pow_succ]; ring
      _ = (1 - C (α⁻¹ ^ K) * X ^ K) - C (α⁻¹ ^ (K + 1)) * X ^ (K + 1) +
            C (α⁻¹ ^ K) * X ^ K := by rw [hq, hmul]
      _ = 1 - C (α⁻¹ ^ (K + 1)) * X ^ (K + 1) := by ring

private lemma exists_approx_linear {α : ℂ} (hα : ‖α‖ ≠ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q : Polynomial ℂ) (k : ℕ), l1C ((X - C α) * q - X ^ k) < δ := by
  rcases lt_or_gt_of_ne hα with hlt | hgt
  · obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ hlt
    obtain ⟨q, hq⟩ := exists_mul_sub_pow α K
    refine ⟨q, K, ?_⟩
    rw [hq, show X ^ K - C (α ^ K) - X ^ K = -C (α ^ K) by ring, l1C_neg, l1C_C, norm_pow]
    exact hK
  · have hα_ne : α ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hgt
      linarith
    have hinv_lt : ‖α⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hgt
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ hinv_lt
    obtain ⟨q, hq⟩ := exists_mul_one_sub_inv_pow hα_ne K
    refine ⟨q, 0, ?_⟩
    rw [hq, pow_zero,
      show (1 : Polynomial ℂ) - C (α⁻¹ ^ K) * X ^ K - 1 = -(C (α⁻¹ ^ K) * X ^ K) by ring,
      l1C_neg, ← Polynomial.monomial_zero_left, Polynomial.X_pow_eq_monomial,
      Polynomial.monomial_mul_monomial, zero_add, mul_one, l1C_monomial, norm_pow]
    exact hK

private lemma poly_prod_err (a b u v : Polynomial ℂ) :
    a * b - u * v = u * (b - v) + (a - u) * v + (a - u) * (b - v) := by
  ring

private lemma exists_approx_prod_linear (m : Multiset ℂ) (hm : ∀ α ∈ m, ‖α‖ ≠ 1) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (q : Polynomial ℂ) (k : ℕ),
        l1C ((m.map (fun α => X - C α)).prod * q - X ^ k) < ε := by
  induction m using Multiset.induction with
  | empty =>
    intro ε hε
    refine ⟨1, 0, ?_⟩
    simpa [l1C_zero] using hε
  | cons α s ih =>
    intro ε hε
    have hα : ‖α‖ ≠ 1 := hm α (Multiset.mem_cons_self α s)
    have hs : ∀ β ∈ s, ‖β‖ ≠ 1 := fun β hβ => hm β (Multiset.mem_cons_of_mem hβ)
    let δ : ℝ := min (ε / 3) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_le1 : δ ≤ ε / 3 := min_le_left _ _
    have hδ_le2 : δ ≤ 1 / 2 := min_le_right _ _
    obtain ⟨q₁, k₁, hq₁⟩ := exists_approx_linear hα hδ_pos
    obtain ⟨q₂, k₂, hq₂⟩ := ih hs δ hδ_pos
    set P : Polynomial ℂ := (s.map (fun β => X - C β)).prod
    set A : Polynomial ℂ := (X - C α) * q₁
    set B : Polynomial ℂ := P * q₂
    set E₁ : Polynomial ℂ := A - X ^ k₁
    set E₂ : Polynomial ℂ := B - X ^ k₂
    refine ⟨q₁ * q₂, k₁ + k₂, ?_⟩
    have hid : ((α ::ₘ s).map (fun β => X - C β)).prod * (q₁ * q₂) - X ^ (k₁ + k₂) =
        X ^ k₁ * E₂ + E₁ * X ^ k₂ + E₁ * E₂ := by
      rw [Multiset.map_cons, Multiset.prod_cons, pow_add]
      have hmul : (X - C α) * P * (q₁ * q₂) = A * B := by
        dsimp only [A, B]; ring
      rw [hmul]
      exact poly_prod_err A B (X ^ k₁) (X ^ k₂)
    rw [hid]
    have h1 : l1C (X ^ k₁ * E₂) ≤ l1C E₂ := by
      simpa [l1C_X_pow] using l1C_mul_le (X ^ k₁) E₂
    have h2 : l1C (E₁ * X ^ k₂) ≤ l1C E₁ := by
      simpa [l1C_X_pow] using l1C_mul_le E₁ (X ^ k₂)
    have h3 : l1C (E₁ * E₂) ≤ l1C E₁ * l1C E₂ := l1C_mul_le E₁ E₂
    have h123 : l1C (X ^ k₁ * E₂ + E₁ * X ^ k₂ + E₁ * E₂) ≤
        l1C E₂ + l1C E₁ + l1C E₁ * l1C E₂ := by
      calc l1C (X ^ k₁ * E₂ + E₁ * X ^ k₂ + E₁ * E₂)
          ≤ l1C (X ^ k₁ * E₂ + E₁ * X ^ k₂) + l1C (E₁ * E₂) := l1C_add_le _ _
        _ ≤ l1C (X ^ k₁ * E₂) + l1C (E₁ * X ^ k₂) + l1C (E₁ * E₂) :=
            add_le_add (l1C_add_le _ _) (le_refl _)
        _ ≤ l1C E₂ + l1C E₁ + l1C E₁ * l1C E₂ := by linarith
    have hprod_lt : l1C E₁ * l1C E₂ < δ * δ :=
      mul_lt_mul_of_nonneg hq₁ hq₂ (l1C_nonneg E₁) (l1C_nonneg E₂)
    have hsq : δ * δ ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left hδ_le2 hδ_pos.le
    linarith

private noncomputable def polyReC (q : Polynomial ℂ) : Polynomial ℂ :=
  ∑ i ∈ q.support, Polynomial.monomial i (((q.coeff i).re : ℝ) : ℂ)

private lemma coeff_polyReC (q : Polynomial ℂ) (n : ℕ) :
    (polyReC q).coeff n = (((q.coeff n).re : ℝ) : ℂ) := by
  unfold polyReC
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hn : n ∈ q.support
  · rw [Finset.sum_ite_eq' q.support n]
    simp [hn]
  · rw [Finset.sum_ite_eq' q.support n]
    simp [hn, Polynomial.notMem_support_iff.mp hn]

private lemma coeff_mul_polyReC (p : Polynomial ℤ) (q : Polynomial ℂ) (n : ℕ) :
    ((p.map (Int.castRingHom ℂ) * polyReC q).coeff n) =
      ((((p.map (Int.castRingHom ℂ) * q).coeff n).re : ℝ) : ℂ) := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Complex.re_sum]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_polyReC, Polynomial.coeff_map]
  change ((p.coeff x.1 : ℤ) : ℂ) * ((q.coeff x.2).re : ℂ) =
    ((((((p.coeff x.1 : ℤ) : ℂ) * q.coeff x.2).re : ℝ) : ℂ))
  have hre : (((p.coeff x.1 : ℤ) : ℂ) * q.coeff x.2).re = (p.coeff x.1 : ℝ) * (q.coeff x.2).re := by
    rw [show ((p.coeff x.1 : ℤ) : ℂ) = ((p.coeff x.1 : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul]
  rw [hre]
  push_cast
  rfl

private lemma l1C_re_le (p : Polynomial ℤ) (q : Polynomial ℂ) (k : ℕ) :
    l1C (p.map (Int.castRingHom ℂ) * polyReC q - X ^ k) ≤
      l1C (p.map (Int.castRingHom ℂ) * q - X ^ k) := by
  let u := p.map (Int.castRingHom ℂ) * polyReC q - X ^ k
  let v := p.map (Int.castRingHom ℂ) * q - X ^ k
  have hcoeff : ∀ n : ℕ, u.coeff n = (((v.coeff n).re : ℝ) : ℂ) := by
    intro n
    simp only [u, v, Polynomial.coeff_sub, coeff_mul_polyReC, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  have hsub : u.support ⊆ v.support := by
    intro n hn
    rw [Polynomial.mem_support_iff] at hn ⊢
    intro hv0
    apply hn
    rw [hcoeff n, hv0, Complex.zero_re, Complex.ofReal_zero]
  rw [l1C_eq_sum_of_subset hsub]
  unfold l1C
  refine Finset.sum_le_sum fun n _ => ?_
  rw [hcoeff n, Complex.norm_real]
  exact Complex.abs_re_le_norm (v.coeff n)

private lemma dominates_of_no_unitRoot (p : Polynomial ℤ)
    (hno : ¬ ∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0) :
    ∃ t : Polynomial ℤ, ∃ k : ℕ,
      (∑ i ∈ (p * t).support.erase k, |(p * t).coeff i|) < |(p * t).coeff k| := by
  let pC : Polynomial ℂ := p.map (Int.castRingHom ℂ)
  have hp_ne : p ≠ 0 := by
    intro hp0
    apply hno
    refine ⟨1, norm_one, ?_⟩
    simp [hp0]
  have hpC_ne : pC ≠ 0 := by
    intro h0
    apply hp_ne
    ext n
    have := congrArg (fun f => f.coeff n) h0
    simp only [pC, Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast, Int.cast_eq_zero] at this
    exact this
  have hsplit : pC.Splits := IsAlgClosed.splits pC
  have hfac : pC = C pC.leadingCoeff * (pC.roots.map fun α => X - C α).prod :=
    hsplit.eq_prod_roots
  have hroots_norm : ∀ α ∈ pC.roots, ‖α‖ ≠ 1 := by
    intro α hmem h1
    have hroot : pC.IsRoot α := (Polynomial.mem_roots hpC_ne).mp hmem
    apply hno
    refine ⟨α, h1, ?_⟩
    rw [← Polynomial.eval_map]
    exact hroot
  obtain ⟨q₀, k, hq₀⟩ := exists_approx_prod_linear pC.roots hroots_norm (1 / 4) (by norm_num)
  have hlead_ne : pC.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpC_ne
  let q : Polynomial ℂ := C pC.leadingCoeff⁻¹ * q₀
  have hpq : pC * q = (pC.roots.map fun α => X - C α).prod * q₀ := by
    set R := (pC.roots.map fun α => X - C α).prod
    set c := pC.leadingCoeff
    change pC * (C c⁻¹ * q₀) = R * q₀
    conv_lhs => arg 1; rw [hfac]
    have h1 : C c * R * (C c⁻¹ * q₀) = (C c * C c⁻¹) * (R * q₀) := by ring
    rw [h1, ← C_mul, mul_inv_cancel₀ hlead_ne, map_one, one_mul]
  have hre_lt : l1C (pC * polyReC q - X ^ k) < 1 / 4 := by
    calc l1C (pC * polyReC q - X ^ k)
        ≤ l1C (pC * q - X ^ k) := l1C_re_le p q k
      _ = l1C ((pC.roots.map fun α => X - C α).prod * q₀ - X ^ k) := by rw [hpq]
      _ < 1 / 4 := hq₀
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * l1C pC * (q.support.card : ℝ))
  let t : Polynomial ℤ := ∑ i ∈ q.support, Polynomial.monomial i ⌊(M : ℝ) * (q.coeff i).re⌋
  let tC : Polynomial ℂ := t.map (Int.castRingHom ℂ)
  have htC_coeff : ∀ i : ℕ, tC.coeff i =
      if i ∈ q.support then ((⌊(M : ℝ) * (q.coeff i).re⌋ : ℤ) : ℂ) else 0 := by
    intro i
    simp only [tC, t, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hi : i ∈ q.support
    · rw [Finset.sum_ite_eq' q.support i]
      simp [hi]
    · rw [Finset.sum_ite_eq' q.support i]
      simp [hi]
  have hdiff_supp : (tC - C (M : ℂ) * polyReC q).support ⊆ q.support := by
    intro i hi
    by_contra hnot
    apply Polynomial.mem_support_iff.mp hi
    rw [Polynomial.coeff_sub, htC_coeff i, if_neg hnot, Polynomial.coeff_C_mul, coeff_polyReC,
      Polynomial.notMem_support_iff.mp hnot]
    simp
  have hdiff_l1 : l1C (tC - C (M : ℂ) * polyReC q) ≤ (q.support.card : ℝ) := by
    rw [l1C_eq_sum_of_subset hdiff_supp]
    calc ∑ i ∈ q.support, ‖(tC - C (M : ℂ) * polyReC q).coeff i‖
        ≤ ∑ _i ∈ q.support, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Polynomial.coeff_sub, htC_coeff i, if_pos hi,
            show (C (M : ℂ) * polyReC q).coeff i = (M : ℂ) * ((q.coeff i).re : ℂ) by
              rw [Polynomial.coeff_C_mul, coeff_polyReC]]
          have hsub : (((⌊(M : ℝ) * (q.coeff i).re⌋ : ℤ) : ℂ) -
              (M : ℂ) * ((q.coeff i).re : ℂ)) =
              (((⌊(M : ℝ) * (q.coeff i).re⌋ : ℝ) - (M : ℝ) * (q.coeff i).re : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hsub, Complex.norm_real, Real.norm_eq_abs]
          have h1 := Int.floor_le ((M : ℝ) * (q.coeff i).re)
          have h2 := Int.lt_floor_add_one ((M : ℝ) * (q.coeff i).re)
          rw [abs_le]
          constructor <;> linarith
      _ = (q.support.card : ℝ) := by simp
  have hmain_id : pC * tC - C (M : ℂ) * X ^ k =
      pC * (tC - C (M : ℂ) * polyReC q) + C (M : ℂ) * (pC * polyReC q - X ^ k) := by
    ring
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hmain_lt : l1C (pC * tC - C (M : ℂ) * X ^ k) < (M : ℝ) / 2 := by
    rw [hmain_id]
    calc l1C (pC * (tC - C (M : ℂ) * polyReC q) + C (M : ℂ) * (pC * polyReC q - X ^ k))
        ≤ l1C (pC * (tC - C (M : ℂ) * polyReC q)) +
            l1C (C (M : ℂ) * (pC * polyReC q - X ^ k)) := l1C_add_le _ _
      _ ≤ l1C pC * l1C (tC - C (M : ℂ) * polyReC q) +
            l1C (C (M : ℂ)) * l1C (pC * polyReC q - X ^ k) :=
          add_le_add (l1C_mul_le _ _) (l1C_mul_le _ _)
      _ ≤ l1C pC * (q.support.card : ℝ) + (M : ℝ) * l1C (pC * polyReC q - X ^ k) := by
          have hC : l1C (C (M : ℂ)) = (M : ℝ) := by
            rw [l1C_C, Complex.norm_natCast]
          rw [hC]
          exact add_le_add (mul_le_mul_of_nonneg_left hdiff_l1 (l1C_nonneg pC)) (le_refl _)
      _ ≤ l1C pC * (q.support.card : ℝ) + (M : ℝ) * (1 / 4) := by
          exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hre_lt.le hM_nonneg)
      _ < (M : ℝ) / 2 := by linarith
  refine ⟨t, k, ?_⟩
  let r : Polynomial ℤ := p * t
  have hrC : r.map (Int.castRingHom ℂ) = pC * tC := by
    simp [r, pC, tC, Polynomial.map_mul]
  let D : Polynomial ℂ := pC * tC - C (M : ℂ) * X ^ k
  have hD_supp : D.support ⊆ insert k (r.support.erase k) := by
    intro i hi
    by_cases hik : i = k
    · exact Finset.mem_insert.mpr (Or.inl hik)
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hik, ?_⟩))
      rw [Polynomial.mem_support_iff] at hi ⊢
      intro hr0
      apply hi
      simp only [D, ← hrC, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, if_neg hik, hr0, map_zero, mul_zero, sub_zero]
  have hD_eq : l1C D = ∑ i ∈ insert k (r.support.erase k), ‖D.coeff i‖ :=
    l1C_eq_sum_of_subset hD_supp
  rw [Finset.sum_insert (Finset.notMem_erase k r.support)] at hD_eq
  have hterm_k : ‖D.coeff k‖ = |(r.coeff k : ℝ) - (M : ℝ)| := by
    simp only [D, ← hrC, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ↓reduceIte, mul_one, eq_intCast]
    have hsub : (((r.coeff k : ℤ) : ℂ) - (M : ℂ)) = (((r.coeff k : ℝ) - (M : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have hterm_ne : ∑ i ∈ r.support.erase k, ‖D.coeff i‖ =
      ∑ i ∈ r.support.erase k, |(r.coeff i : ℝ)| := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    simp only [D, ← hrC, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, if_neg hik, mul_zero, sub_zero, eq_intCast]
    rw [show ((r.coeff i : ℤ) : ℂ) = ((r.coeff i : ℝ) : ℂ) by norm_cast,
      Complex.norm_real, Real.norm_eq_abs]
  have hsum_lt : |(r.coeff k : ℝ) - (M : ℝ)| + ∑ i ∈ r.support.erase k, |(r.coeff i : ℝ)| <
      (M : ℝ) / 2 := by
    rw [← hterm_k, ← hterm_ne, ← hD_eq]
    exact hmain_lt
  have htri : (M : ℝ) - |(r.coeff k : ℝ)| ≤ |(r.coeff k : ℝ) - (M : ℝ)| := by
    have h1 := abs_sub_abs_le_abs_sub (M : ℝ) (r.coeff k : ℝ)
    rw [abs_of_nonneg hM_nonneg, abs_sub_comm] at h1
    exact h1
  have hreal : (∑ i ∈ r.support.erase k, |(r.coeff i : ℝ)|) < |(r.coeff k : ℝ)| := by
    have hsum_nonneg : 0 ≤ ∑ i ∈ r.support.erase k, |(r.coeff i : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  exact_mod_cast hreal

private lemma not_dominates_of_unitRoot (p : Polynomial ℤ)
    (hunit : ∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0) :
    ¬ ∃ t : Polynomial ℤ, ∃ k : ℕ,
      (∑ i ∈ (p * t).support.erase k, |(p * t).coeff i|) < |(p * t).coeff k| := by
  rintro ⟨t, k, hdom⟩
  rcases hunit with ⟨z, hz1, hpz⟩
  let r : Polynomial ℤ := p * t
  have hrz : r.eval₂ (Int.castRingHom ℂ) z = 0 := by
    simp [r, Polynomial.eval₂_mul, hpz]
  have hsum_zero : ∑ i ∈ r.support, ((r.coeff i : ℤ) : ℂ) * z ^ i = 0 := by
    simpa [Polynomial.eval₂_eq_sum, Polynomial.sum_def] using hrz
  have hk_mem : k ∈ r.support := by
    rw [Polynomial.mem_support_iff]
    intro hk0
    change (∑ i ∈ r.support.erase k, |r.coeff i|) < |r.coeff k| at hdom
    rw [hk0, abs_zero] at hdom
    have hnn : 0 ≤ ∑ i ∈ r.support.erase k, |r.coeff i| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    omega
  rw [← Finset.add_sum_erase _ _ hk_mem] at hsum_zero
  have hterm : ((r.coeff k : ℤ) : ℂ) * z ^ k =
      -(∑ i ∈ r.support.erase k, ((r.coeff i : ℤ) : ℂ) * z ^ i) :=
    eq_neg_of_add_eq_zero_left hsum_zero
  have hnorm_lhs : ‖((r.coeff k : ℤ) : ℂ) * z ^ k‖ = |(r.coeff k : ℝ)| := by
    rw [norm_mul, norm_pow, hz1, one_pow, mul_one,
      show ((r.coeff k : ℤ) : ℂ) = ((r.coeff k : ℝ) : ℂ) by norm_cast,
      Complex.norm_real, Real.norm_eq_abs]
  have hnorm_rhs : ‖-(∑ i ∈ r.support.erase k, ((r.coeff i : ℤ) : ℂ) * z ^ i)‖ ≤
      ∑ i ∈ r.support.erase k, |(r.coeff i : ℝ)| := by
    rw [norm_neg]
    calc ‖∑ i ∈ r.support.erase k, ((r.coeff i : ℤ) : ℂ) * z ^ i‖
        ≤ ∑ i ∈ r.support.erase k, ‖((r.coeff i : ℤ) : ℂ) * z ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ r.support.erase k, |(r.coeff i : ℝ)| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_pow, hz1, one_pow, mul_one,
            show ((r.coeff i : ℤ) : ℂ) = ((r.coeff i : ℝ) : ℂ) by norm_cast,
            Complex.norm_real, Real.norm_eq_abs]
  have hle : |(r.coeff k : ℝ)| ≤ ∑ i ∈ r.support.erase k, |(r.coeff i : ℝ)| := by
    rw [← hnorm_lhs, hterm]
    exact hnorm_rhs
  have hlt : (∑ i ∈ r.support.erase k, |(r.coeff i : ℝ)|) < |(r.coeff k : ℝ)| := by
    exact_mod_cast hdom
  linarith

end OMA_mo_50022_H2_Helper

open OMA_mo_50022_H2_Helper in
theorem OMA.solution : OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro p
  constructor
  · intro hnd
    by_contra hno
    exact hnd (dominates_of_no_unitRoot p hno)
  · intro hunit
    exact not_dominates_of_unitRoot p hunit
