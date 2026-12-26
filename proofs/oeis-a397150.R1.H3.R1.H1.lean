import OMAReductions.R_oeis_a397150_R1_H3_R1
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_oeis_a397150_R1_H3_R1.H1 := by
  intro F k c hk hF hnn hlo hhi
  have hex : ∀ n : ℕ, ∃ j : ℕ, n < k (j + 1) :=
    fun n => ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hk.id_le (n + 1))⟩
  let r : ℕ → ℕ := fun n => Nat.find (hex n)
  have hr_top : Tendsto r atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun R => ⟨k R, fun n hn => ?_⟩
    by_contra hlt
    have hlt' : r n < R := Nat.lt_of_not_ge hlt
    have hspec : n < k (r n + 1) := Nat.find_spec (hex n)
    have hle : k (r n + 1) ≤ k R := hk.monotone (Nat.succ_le_of_lt hlt')
    omega
  have hr_bounds : ∀ᶠ n : ℕ in atTop,
      k (r n) ≤ n ∧ n < k (r n + 1) ∧ 0 < k (r n) := by
    filter_upwards [eventually_ge_atTop (k 1)] with n hn
    have hlt : n < k (r n + 1) := Nat.find_spec (hex n)
    have hr_pos : 1 ≤ r n := by
      by_contra h0
      have hr0 : r n = 0 := by omega
      have hlt' : n < k 1 := by simpa [hr0] using hlt
      exact (Nat.not_lt_of_ge hn) hlt'
    have hpred : r n - 1 < Nat.find (hex n) := Nat.sub_lt hr_pos Nat.one_pos
    have hmin : ¬ n < k (r n - 1 + 1) := Nat.find_min (hex n) hpred
    have hle : k (r n) ≤ n := by
      have heq : r n - 1 + 1 = r n := by omega
      rw [heq] at hmin
      exact Nat.le_of_not_lt hmin
    have hk_pos : 0 < k (r n) := lt_of_lt_of_le hr_pos (hk.id_le (r n))
    exact ⟨hle, hlt, hk_pos⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo.comp hr_top) (hhi.comp hr_top) ?_ ?_
  · filter_upwards [hr_bounds] with n ⟨hle, hlt, hk_pos⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le hk_pos hle
    have hkr1_le : (n : ℝ) ≤ (k (r n + 1) : ℝ) := by exact_mod_cast hlt.le
    calc
      F (k (r n)) / (k (r n + 1) : ℝ) ≤ F (k (r n)) / (n : ℝ) :=
        div_le_div_of_nonneg_left (hnn _) hn_pos hkr1_le
      _ ≤ F n / (n : ℝ) :=
        div_le_div_of_nonneg_right (hF hle) hn_pos.le
  · filter_upwards [hr_bounds] with n ⟨hle, hlt, hk_pos⟩
    have hkr_pos : (0 : ℝ) < (k (r n) : ℝ) := by exact_mod_cast hk_pos
    have hkr_le : (k (r n) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    calc
      F n / (n : ℝ) ≤ F (k (r n + 1)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (hF hlt.le) (lt_of_lt_of_le hkr_pos hkr_le).le
      _ ≤ F (k (r n + 1)) / (k (r n) : ℝ) :=
        div_le_div_of_nonneg_left (hnn _) hkr_pos hkr_le
