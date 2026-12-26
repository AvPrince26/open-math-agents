import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H2_R1_H2_R1

open OMA.S_minimum_symmetric_qubit_code_three_errors
open OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H2_R1_H2_R1

private lemma psd_re_nonneg_of_three_copy {n : ℕ}
    (M : (Fin n × Fin n × Fin n) → (Fin n × Fin n × Fin n) → ℂ)
    (hM : ∀ x : (Fin n × Fin n × Fin n) → ℂ, 0 ≤ (∑ i, ∑ j, star (x i) * M i j * x j).re)
    (v w : Fin 2 → Fin n → ℂ) :
    0 ≤ ∑ i : Fin n × Fin n × Fin n, ∑ j : Fin n × Fin n × Fin n,
      (M i j *
        ((v 0 j.1 * star (v 0 i.1) + v 1 j.1 * star (v 1 i.1)) *
         (v 0 j.2.1 * star (v 0 i.2.1) + v 1 j.2.1 * star (v 1 i.2.1)) *
         (w 0 j.2.2 * star (w 0 i.2.2) + w 1 j.2.2 * star (w 1 i.2.2)))).re := by
  let T := Fin n × Fin n × Fin n
  let x : (Fin 2 × Fin 2 × Fin 2) → T → ℂ := fun a k => v a.1 k.1 * v a.2.1 k.2.1 * w a.2.2 k.2.2
  have hexp : ∀ i j : T,
      M i j *
        ((v 0 j.1 * star (v 0 i.1) + v 1 j.1 * star (v 1 i.1)) *
         (v 0 j.2.1 * star (v 0 i.2.1) + v 1 j.2.1 * star (v 1 i.2.1)) *
         (w 0 j.2.2 * star (w 0 i.2.2) + w 1 j.2.2 * star (w 1 i.2.2))) =
      ∑ a : Fin 2 × Fin 2 × Fin 2, star (x a i) * M i j * x a j := by
    intro i j
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, x, star_mul]
    ring
  have hre :
      (∑ i : T, ∑ j : T,
        (M i j *
          ((v 0 j.1 * star (v 0 i.1) + v 1 j.1 * star (v 1 i.1)) *
           (v 0 j.2.1 * star (v 0 i.2.1) + v 1 j.2.1 * star (v 1 i.2.1)) *
           (w 0 j.2.2 * star (w 0 i.2.2) + w 1 j.2.2 * star (w 1 i.2.2)))).re) =
      ∑ a : Fin 2 × Fin 2 × Fin 2, (∑ i : T, ∑ j : T, star (x a i) * M i j * x a j).re := by
    simp_rw [hexp, Complex.re_sum]
    trans (∑ i : T, ∑ a : Fin 2 × Fin 2 × Fin 2, ∑ j : T, (star (x a i) * M i j * x a j).re)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hre]
  exact Finset.sum_nonneg fun a _ => hM (x a)

theorem OMA.solution : OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨y0, S, Q, hy0, hS, hQ, hineq⟩ ⟨v, horth, hkl⟩
  let P : Fin 34 → Fin 34 → ℂ := fun i j => v 0 i * star (v 0 j) + v 1 i * star (v 1 j)
  have hbound :
      (∑ i : Fin 34 × Fin 34 × Fin 34, ∑ j : Fin 34 × Fin 34 × Fin 34,
        (S i j * (P j.1 i.1 * P j.2.1 i.2.1 * P j.2.2 i.2.2) +
         Q i j * (P j.1 i.1 * P j.2.1 i.2.1 * P i.2.2 j.2.2)).re) ≤
        (y0 : ℝ) * (∑ i : Fin 34 × Fin 34 × Fin 34,
          (P i.1 i.1 * P i.2.1 i.2.1 * P i.2.2 i.2.2).re) := hineq v horth hkl
  have hS_nonneg :
      0 ≤ ∑ i : Fin 34 × Fin 34 × Fin 34, ∑ j : Fin 34 × Fin 34 × Fin 34,
        (S i j * (P j.1 i.1 * P j.2.1 i.2.1 * P j.2.2 i.2.2)).re :=
    psd_re_nonneg_of_three_copy S hS v v
  have hQ_nonneg :
      0 ≤ ∑ i : Fin 34 × Fin 34 × Fin 34, ∑ j : Fin 34 × Fin 34 × Fin 34,
        (Q i j * (P j.1 i.1 * P j.2.1 i.2.1 * P i.2.2 j.2.2)).re := by
    have h := psd_re_nonneg_of_three_copy Q hQ v (fun a k => star (v a k))
    refine le_trans h (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [P, star_star]
    ring
  have hlhs_nonneg :
      0 ≤ ∑ i : Fin 34 × Fin 34 × Fin 34, ∑ j : Fin 34 × Fin 34 × Fin 34,
        (S i j * (P j.1 i.1 * P j.2.1 i.2.1 * P j.2.2 i.2.2) +
         Q i j * (P j.1 i.1 * P j.2.1 i.2.1 * P i.2.2 j.2.2)).re := by
    simp_rw [Complex.add_re, Finset.sum_add_distrib]
    exact add_nonneg hS_nonneg hQ_nonneg
  have htrP : ∑ k : Fin 34, P k k = 2 := by
    have h0 := horth 0 0
    have h1 := horth 1 1
    simp only [↓reduceIte] at h0 h1
    have h0' : ∑ k : Fin 34, v 0 k * star (v 0 k) = 1 := by
      simpa only [mul_comm] using h0
    have h1' : ∑ k : Fin 34, v 1 k * star (v 1 k) = 1 := by
      simpa only [mul_comm] using h1
    simp only [P, Finset.sum_add_distrib, h0', h1']
    norm_num
  have htr3 :
      (∑ i : Fin 34 × Fin 34 × Fin 34,
        (P i.1 i.1 * P i.2.1 i.2.1 * P i.2.2 i.2.2).re) = 8 := by
    rw [← Complex.re_sum]
    have hprod :
        (∑ i : Fin 34 × Fin 34 × Fin 34,
          P i.1 i.1 * P i.2.1 i.2.1 * P i.2.2 i.2.2) =
        (∑ k : Fin 34, P k k) * (∑ k : Fin 34, P k k) * (∑ k : Fin 34, P k k) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hprod, htrP]
    norm_num
  have hy0_real : (y0 : ℝ) < 0 := by exact_mod_cast hy0
  rw [htr3] at hbound
  linarith
