import OMAReductions.R_oeis_a373308_R1

open Polynomial OMA.S_oeis_a373308

private lemma a0_eq : a 0 = 1 := by
  unfold a truncation
  rw [Finset.prod_range_one]
  have hp : (1 - (X : Polynomial ℤ) ^ (2 ^ 0)) ^ 3 = 1 - 3 * X + 3 * X ^ 2 - X ^ 3 := by
    ring
  rw [hp]
  simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow_mul']

private lemma a1_eq : a 1 = -3 := by
  unfold a truncation
  rw [Finset.prod_range_succ, Finset.prod_range_one]
  have hp : ((1 - (X : Polynomial ℤ) ^ (2 ^ 0)) ^ 3 * (1 - X ^ (2 ^ 1)) ^ 3) =
      1 - 3 * X + X ^ 3 * (8 - 6 * X - 6 * X ^ 2 + 8 * X ^ 3 - 3 * X ^ 5 + X ^ 6) := by
    ring
  rw [hp]
  simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow_mul']

private lemma a2_eq : a 2 = 0 := by
  unfold a truncation
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  have hp : ((1 - (X : Polynomial ℤ) ^ (2 ^ 0)) ^ 3 * (1 - X ^ (2 ^ 1)) ^ 3 * (1 - X ^ (2 ^ 2)) ^ 3) =
      1 - 3 * X + X ^ 3 * (8 - 9 * X + 3 * X ^ 2 + 8 * X ^ 3 - 24 * X ^ 4 + 18 * X ^ 5 +
        10 * X ^ 6 - 24 * X ^ 7 + 24 * X ^ 8 - 10 * X ^ 9 - 18 * X ^ 10 + 24 * X ^ 11 -
        8 * X ^ 12 - 3 * X ^ 13 + 9 * X ^ 14 - 8 * X ^ 15 + 3 * X ^ 17 - X ^ 18) := by
    ring
  rw [hp]
  simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow_mul']

theorem OMA.solution : OMA.R_oeis_a373308_R1.H1 := by
  have hth0 : thue 0 = 1 := by unfold thue; simp
  refine ⟨⟨?_, ?_, ?_⟩, fun n hn => ?_⟩
  · rw [a0_eq, hth0]
  · rw [a1_eq]; exact ⟨-1, by norm_num⟩
  · rw [a2_eq]; exact ⟨0, by norm_num⟩
  · have hc : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hc with rfl | rfl | rfl
    · rw [a0_eq]
      constructor
      · intro h; norm_num at h
      · rintro ⟨b, hb, _⟩; omega
    · rw [a1_eq]
      constructor
      · intro h; norm_num at h
      · rintro ⟨b, hb, _⟩; omega
    · rw [a2_eq]
      constructor
      · intro _
        refine ⟨1, by norm_num, ?_⟩
        decide
      · intro _; rfl
