import OMAReductions.R_oeis_a296179_R1_H2_R1_H2_R1

-- Step oeis-a296179.R1.H2.R1.H2.R1.H2: angular step defect bound for the Theodorus spiral
-- H2 := ∀ k : ℕ, 1 ≤ k → 2 * (k : ℝ) * Real.sqrt k * (alpha k - alpha (k+1)) ≤ 1

private lemma arctan_sub_le {a b : ℝ} (hab : b ≤ a) :
    Real.arctan a - Real.arctan b ≤ a - b := by
  have hderiv : ∀ x : ℝ, deriv Real.arctan x ≤ 1 := by
    intro x
    rw [(Real.hasDerivAt_arctan x).deriv]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg x]) (by positivity)
  have h := image_sub_le_mul_sub_of_deriv_le Real.differentiable_arctan hderiv hab
  linarith

private lemma sqrt_diff_algebra {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u ≤ v) (hdiff : v ^ 2 - u ^ 2 = 1) :
    2 * u ^ 2 * u * (1 / u - 1 / v) ≤ 1 := by
  have hu_ne : u ≠ 0 := hu.ne'
  have hv_ne : v ≠ 0 := hv.ne'
  have h1 : 2 * u ^ 2 * u * (1 / u - 1 / v) * v = 2 * u ^ 2 * (v - u) := by
    have hmul : u * (1 / u - 1 / v) * v = v - u := by
      rw [mul_sub, sub_mul, mul_one_div_cancel hu_ne, one_mul, mul_assoc,
        one_div_mul_cancel hv_ne, mul_one]
    calc
      2 * u ^ 2 * u * (1 / u - 1 / v) * v
          = 2 * u ^ 2 * (u * (1 / u - 1 / v) * v) := by ring
      _ = 2 * u ^ 2 * (v - u) := by rw [hmul]
  have h2 : 2 * u ^ 2 * (v - u) * (v + u) ≤ v * (v + u) := by
    have hprod : 2 * u ^ 2 * (v - u) * (v + u) = 2 * u ^ 2 * (v ^ 2 - u ^ 2) := by ring
    have hmul_le : u * u ≤ u * v := mul_le_mul_of_nonneg_left huv hu.le
    have hu2 : u ^ 2 = u * u := by ring
    have hv2 : v * (v + u) = v ^ 2 + u * v := by ring
    rw [hprod, hdiff, mul_one]
    linarith
  have h3 : 2 * u ^ 2 * (v - u) ≤ v :=
    le_of_mul_le_mul_right h2 (by linarith)
  have h4 : 2 * u ^ 2 * u * (1 / u - 1 / v) * v ≤ 1 * v := by
    rw [h1, one_mul]
    exact h3
  exact le_of_mul_le_mul_right h4 hv

theorem OMA.solution : OMA.R_oeis_a296179_R1_H2_R1_H2_R1.H2 := by
  intro k hk
  dsimp only [OMA.S_oeis_a296179.alpha]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hv : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
  have hle_cast : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have huv : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt hle_cast
  have hinv : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 1 / Real.sqrt (k : ℝ) :=
    one_div_le_one_div_of_le hu huv
  have harctan :
      Real.arctan (1 / Real.sqrt (k : ℝ)) - Real.arctan (1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
        1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) :=
    arctan_sub_le hinv
  have hsq_u : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
  have hsq_v : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt hk1_pos.le
  have hdiff : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (k : ℝ) ^ 2 = 1 := by
    rw [hsq_v, hsq_u, Nat.cast_add, Nat.cast_one]
    ring
  have halg : 2 * (k : ℝ) * Real.sqrt (k : ℝ) *
      (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
    have h := sqrt_diff_algebra hu hv huv hdiff
    rwa [hsq_u] at h
  have hcoeff : 0 ≤ 2 * (k : ℝ) * Real.sqrt (k : ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_left harctan hcoeff).trans halg
