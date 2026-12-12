import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R3_H1_R1

open Filter

theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_gallagher_R3_H1_R1.H3 := by
  unfold OMA.R_Erdos10_erdos_10_variants_gallagher_R3_H1_R1.H3
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hhalf : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))]
