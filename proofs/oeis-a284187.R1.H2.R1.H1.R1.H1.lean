import OMAReductions.R_oeis_a284187_R1_H2_R1_H1_R1
open Finset

theorem oma_leaf_oeis_a284187_R1_H2_R1_H1_R1_H1 : ∀ (w : ℕ → ℕ) (x : ℕ) (t : ℝ), 0 < t →
    |(((range (x+1)).filter (fun m => 0 < w m)).card : ℝ) -
      (∑ m ∈ range (x+1), (w m:ℝ) / ((w m:ℝ) + t))| ≤ ((x:ℝ)+1)*t := by
  intro w x t ht
  rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  have key : ∀ m ∈ range (x+1),
      |((if 0 < w m then 1 else 0 : ℕ) : ℝ) - (w m:ℝ) / ((w m:ℝ) + t)| ≤ t := by
    intro m _
    rcases Nat.eq_zero_or_pos (w m) with h | h
    · simp [h, ht.le]
    · have hw : (1:ℝ) ≤ w m := by exact_mod_cast h
      have hpos : 0 < (w m:ℝ) + t := by linarith
      have e : ((if 0 < w m then 1 else 0 : ℕ) : ℝ) - (w m:ℝ) / ((w m:ℝ) + t)
          = t / ((w m:ℝ) + t) := by
        rw [if_pos h, Nat.cast_one]; field_simp; ring
      rw [e, abs_of_nonneg (div_nonneg ht.le hpos.le)]
      exact div_le_self ht.le (by linarith)
  calc _ ≤ ∑ m ∈ range (x+1),
        |((if 0 < w m then 1 else 0 : ℕ) : ℝ) - (w m:ℝ) / ((w m:ℝ) + t)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ range (x+1), t := sum_le_sum key
    _ = ((x:ℝ)+1)*t := by simp
theorem OMA.solution : OMA.R_oeis_a284187_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a284187_R1_H2_R1_H1_R1.H1
  exact oma_leaf_oeis_a284187_R1_H2_R1_H1_R1_H1
