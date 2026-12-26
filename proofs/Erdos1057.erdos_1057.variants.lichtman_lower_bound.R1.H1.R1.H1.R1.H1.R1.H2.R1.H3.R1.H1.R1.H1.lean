import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators Classical

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1

section Helpers

private lemma log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

private lemma log_four_lt : Real.log 4 < (7 / 5 : ℝ) := by
  have h4 : (4 : ℝ) < Real.exp (7 / 5 : ℝ) := by
    have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hpow : (4 : ℝ) ^ 5 < (Real.exp 1) ^ 7 := by
      have h1 : (2.7182818283 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      norm_num at h1 ⊢
      linarith
    have hexp7 : (Real.exp (7 / 5 : ℝ)) ^ 5 = (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; ring
    rw [← hexp7] at hpow
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (Real.exp_pos _).le hle 5
    linarith
  rwa [Real.log_lt_iff_lt_exp (by norm_num)]

private lemma chebyshev_theta_le (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) ≤ (n : ℝ) * Real.log 4 := by
  have hfilt : (Finset.Icc 1 n).filter Nat.Prime = (Finset.range (n + 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hpn⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨hpn, hp⟩; exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
  have hprod_pos : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ) ≠ 0 := by
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  rw [← Real.log_prod hprod_pos]
  have hprim : (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ)) = ((primorial n : ℕ) : ℝ) := by
    rw [hfilt, primorial, Nat.cast_prod]
  rw [hprim]
  have hle : ((primorial n : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast primorial_le_four_pow n
  have hpos : (0 : ℝ) < ((primorial n : ℕ) : ℝ) := by
    exact_mod_cast primorial_pos n
  calc Real.log ((primorial n : ℕ) : ℝ)
      ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hpos hle
    _ = (n : ℝ) * Real.log 4 := Real.log_pow 4 n

private lemma abel_step_le (k : ℕ) (hk : 3 ≤ k) :
    let f (m : ℕ) : ℝ := (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ))
    0 ≤ f k - f (k + 1) ∧ (k : ℝ) * (f k - f (k + 1)) ≤ 2 * f k := by
  intro f
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
  have h3k : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_gt1 : 1 < Real.log (k : ℝ) := lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) h3k)
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hk_le_k1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ k)
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_le_log hk_pos hk_le_k1
  have hlogk1_gt1 : 1 < Real.log ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlogk_gt1 hlogk_le
  have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := by linarith
  have hmono : (k : ℝ) * Real.log (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) :=
    mul_le_mul hk_le_k1 hlogk_le hlogk_pos.le hk1_pos.le
  have hf_le : f (k + 1) ≤ f k := one_div_le_one_div_of_le (mul_pos hk_pos hlogk_pos) hmono
  refine ⟨by linarith, ?_⟩
  have hlog_diff : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
    rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    have hcast : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
      have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [this]; field_simp; ring
    linarith
  have hnum : ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ) ≤
      2 * Real.log ((k + 1 : ℕ) : ℝ) := by
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog_diff hk_pos.le
      have hsimp : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
      linarith
    nlinarith
  have hdiff_eq : (k : ℝ) * (f k - f (k + 1)) =
      (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ)) /
        (((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
    dsimp [f]
    field_simp
  rw [hdiff_eq]
  have hden1 : 0 < ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by positivity
  calc (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ)) /
        (((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))
      ≤ (2 * Real.log ((k + 1 : ℕ) : ℝ)) /
        (((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hnum hden1.le
    _ = 2 / (((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ)) := by
        field_simp
    _ ≤ 2 / ((k : ℝ) * Real.log (k : ℝ)) := by
        exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hk_pos hlogk_pos)
          (mul_le_mul_of_nonneg_right hk_le_k1 hlogk_pos.le)
    _ = 2 * f k := by dsimp [f]; ring

private lemma inv_k_log_k_le_loglog_diff (k : ℕ) (hk : 4 ≤ k) :
    (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) ≤
      Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have h3_le : (3 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k - 1)
  have hlogkm1_pos : 0 < Real.log ((k - 1 : ℕ) : ℝ) :=
    lt_trans (by norm_num) (lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) h3_le))
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    lt_of_lt_of_le hlogkm1_pos (Real.log_le_log hkm1_pos (by exact_mod_cast Nat.sub_le k 1))
  rw [← Real.log_div hlogk_pos.ne' hlogkm1_pos.ne']
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hlogk_pos hlogkm1_pos)
  have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hk_pos hkm1_pos)
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
  have hlog_step : (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    rw [← Real.log_div hk_pos.ne' hkm1_pos.ne']
    have heq : 1 - ((k : ℝ) / ((k - 1 : ℕ) : ℝ))⁻¹ = (1 : ℝ) / (k : ℝ) := by
      rw [inv_div]; field_simp; linarith
    linarith
  have heq2 : 1 - (Real.log (k : ℝ) / Real.log ((k - 1 : ℕ) : ℝ))⁻¹ =
      (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log (k : ℝ) := by
    rw [inv_div]; field_simp
  have hdiv : (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) ≤
      (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log (k : ℝ) := by
    rw [show (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) = ((1 : ℝ) / (k : ℝ)) / Real.log (k : ℝ) by ring]
    exact div_le_div_of_nonneg_right hlog_step hlogk_pos.le
  linarith

private lemma sum_inv_k_log_k_le (M : ℕ) (hM : 3 ≤ M) :
    ∑ k ∈ Finset.Icc 3 M, (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) ≤
      1 + Real.log (Real.log (M : ℝ)) := by
  have h3_le : (1 : ℝ) / ((3 : ℝ) * Real.log 3) ≤ 1 := by
    have hlog3 := log_three_gt_one
    rw [div_le_one (by positivity)]
    linarith
  have hloglog3_nn : 0 ≤ Real.log (Real.log (3 : ℝ)) :=
    Real.log_nonneg log_three_gt_one.le
  induction M, hM using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_ofNat]
    linarith
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 3 ≤ m + 1)]
    have hstep := inv_k_log_k_le_loglog_diff (m + 1) (by omega)
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub] at hstep
    linarith

private lemma mertens_upper_bound (V : ℕ) (hV : 3 ≤ V) :
    ∑ p ∈ (Finset.Icc 1 V).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      3 * Real.log (Real.log (V : ℝ)) + 6 := by
  let θ (k : ℕ) : ℝ := ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ)
  let f (k : ℕ) : ℝ := (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ))
  have hθ_step : ∀ k : ℕ, 3 ≤ k →
      (θ k - θ (k - 1)) * f k = if k.Prime then (1 : ℝ) / (k : ℝ) else 0 := by
    intro k hk
    have hIcc : (Finset.Icc 1 k).filter Nat.Prime =
        (if k.Prime then {k} else ∅) ∪ (Finset.Icc 1 (k - 1)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      split_ifs with hkp
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hp1, hpk⟩, hpp⟩
          by_cases hpeq : p = k
          · exact Or.inl hpeq
          · exact Or.inr ⟨⟨hp1, by omega⟩, hpp⟩
        · rintro (rfl | ⟨⟨hp1, hpk⟩, hpp⟩)
          · exact ⟨⟨by omega, le_rfl⟩, hkp⟩
          · exact ⟨⟨hp1, by omega⟩, hpp⟩
      · simp only [Finset.notMem_empty, false_or]
        constructor
        · rintro ⟨⟨hp1, hpk⟩, hpp⟩
          have hne : p ≠ k := fun h => hkp (h ▸ hpp)
          exact ⟨⟨hp1, by omega⟩, hpp⟩
        · rintro ⟨⟨hp1, hpk⟩, hpp⟩
          exact ⟨⟨hp1, by omega⟩, hpp⟩
    have hdiff : θ k - θ (k - 1) = if k.Prime then Real.log (k : ℝ) else 0 := by
      dsimp only [θ]
      rw [hIcc]
      split_ifs with hkp
      · rw [Finset.sum_union]
        · simp
        · rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_singleton] at hp1
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp2
          omega
      · simp
    rw [hdiff]
    split_ifs with hkp
    · dsimp [f]
      have hlogk : Real.log (k : ℝ) ≠ 0 := by
        have := lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) (by exact_mod_cast hk : (3 : ℝ) ≤ k))
        linarith
      field_simp
    · ring
  have hsum_eq : ∑ p ∈ (Finset.Icc 1 V).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      (1 / 2 : ℝ) + ∑ k ∈ Finset.Icc 3 V, (θ k - θ (k - 1)) * f k := by
    have hfilt_split : (Finset.Icc 1 V).filter Nat.Prime =
        {2} ∪ (Finset.Icc 3 V).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hp1, hpV⟩, hpp⟩
        by_cases hp2 : p = 2
        · exact Or.inl hp2
        · have := hpp.two_le
          exact Or.inr ⟨⟨by omega, hpV⟩, hpp⟩
      · rintro (rfl | ⟨⟨hp3, hpV⟩, hpp⟩)
        · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
        · exact ⟨⟨by omega, hpV⟩, hpp⟩
    rw [hfilt_split, Finset.sum_union]
    · simp only [Finset.sum_singleton, Nat.cast_ofNat]
      congr 1
      rw [Finset.sum_filter]
      exact (Finset.sum_congr rfl (fun k hk => hθ_step k (Finset.mem_Icc.mp hk).1)).symm
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_singleton] at hp1
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp2
      omega
  have habel : ∀ M : ℕ, 3 ≤ M →
      ∑ k ∈ Finset.Icc 3 M, (θ k - θ (k - 1)) * f k =
        θ M * f M - θ 2 * f 3 + ∑ k ∈ Finset.Icc 3 (M - 1), θ k * (f k - f (k + 1)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      have : Finset.Icc 3 (3 - 1) = ∅ := by decide
      rw [this, Finset.sum_empty]
      simp
      ring
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 3 ≤ m + 1), ih]
      have hsub1 : m + 1 - 1 = m := by omega
      rw [hsub1]
      have hIcc_m : Finset.Icc 3 m = insert m (Finset.Icc 3 (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_m, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      ring
  rw [hsum_eq, habel V hV]
  have hθ2_nn : 0 ≤ θ 2 * f 3 := by
    dsimp [θ, f]
    have hlog3 : 0 < Real.log 3 := lt_trans (by norm_num) log_three_gt_one
    refine mul_nonneg (Finset.sum_nonneg (fun p hp => Real.log_nonneg ?_)) (by positivity)
    exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
  have hV_term : θ V * f V ≤ Real.log 4 := by
    have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
    have hlogV_gt1 : 1 < Real.log (V : ℝ) :=
      lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) (by exact_mod_cast hV : (3 : ℝ) ≤ V))
    have hfV_nn : 0 ≤ f V := by dsimp [f]; positivity
    calc θ V * f V ≤ ((V : ℝ) * Real.log 4) * f V :=
          mul_le_mul_of_nonneg_right (chebyshev_theta_le V) hfV_nn
      _ = Real.log 4 / Real.log (V : ℝ) := by dsimp [f]; field_simp
      _ ≤ Real.log 4 / 1 := div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by norm_num) hlogV_gt1.le
      _ = Real.log 4 := by ring
  have hsum_term : ∑ k ∈ Finset.Icc 3 (V - 1), θ k * (f k - f (k + 1)) ≤
      2 * Real.log 4 * (1 + Real.log (Real.log (V : ℝ))) := by
    calc ∑ k ∈ Finset.Icc 3 (V - 1), θ k * (f k - f (k + 1))
        ≤ ∑ k ∈ Finset.Icc 3 (V - 1), ((k : ℝ) * Real.log 4) * (f k - f (k + 1)) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            exact mul_le_mul_of_nonneg_right (chebyshev_theta_le k) (abel_step_le k (Finset.mem_Icc.mp hk).1).1
      _ ≤ ∑ k ∈ Finset.Icc 3 (V - 1), Real.log 4 * (2 * f k) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            have hstep := (abel_step_le k (Finset.mem_Icc.mp hk).1).2
            have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            have h1 : ((k : ℝ) * Real.log 4) * (f k - f (k + 1)) = Real.log 4 * ((k : ℝ) * (f k - f (k + 1))) := by ring
            rw [h1]
            exact mul_le_mul_of_nonneg_left hstep hlog4_nn
      _ ≤ ∑ k ∈ Finset.Icc 3 V, Real.log 4 * (2 * f k) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le V 1)) ?_
            intro k hk _
            have hlogk_pos : 0 < Real.log (k : ℝ) :=
              lt_trans (by norm_num) (lt_of_lt_of_le log_three_gt_one
                (Real.log_le_log (by norm_num) (by exact_mod_cast (Finset.mem_Icc.mp hk).1 : (3 : ℝ) ≤ k)))
            have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            dsimp [f]; positivity
      _ = 2 * Real.log 4 * ∑ k ∈ Finset.Icc 3 V, f k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
      _ ≤ 2 * Real.log 4 * (1 + Real.log (Real.log (V : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_inv_k_log_k_le V hV) (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)])
  have hlog4 := log_four_lt
  have hllV_nn : 0 ≤ Real.log (Real.log (V : ℝ)) :=
    Real.log_nonneg (le_trans log_three_gt_one.le (Real.log_le_log (by norm_num) (by exact_mod_cast hV : (3 : ℝ) ≤ V)))
  nlinarith

private lemma euler_prod_rankin_le (N' V : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    let P := (Finset.Icc 1 V).filter Nat.Prime
    ∑ b ∈ (Finset.Icc 1 N').filter (fun b => ∀ p ∈ b.primeFactors, p ≤ V), (b : ℝ) ^ (-σ) ≤
      ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  intro P
  let S := (Finset.Icc 1 N').filter (fun b => ∀ p ∈ b.primeFactors, p ≤ V)
  let F : Finset ({p // p ∈ P} → ℕ) := Fintype.piFinset (fun _ : {p // p ∈ P} => Finset.range (N' + 1))
  have hprod_sum : ∑ f ∈ F, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p) =
      ∏ p : {p // p ∈ P}, ∑ e ∈ Finset.range (N' + 1), ((p.1 : ℝ) ^ (-σ)) ^ e :=
    (Finset.prod_univ_sum (t := fun _ : {p // p ∈ P} => Finset.range (N' + 1))
      (f := fun (p : {p // p ∈ P}) (e : ℕ) => ((p.1 : ℝ) ^ (-σ)) ^ e)).symm
  have hsub_sum : ∑ b ∈ S, (b : ℝ) ^ (-σ) ≤
      ∑ f ∈ F, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p) := by
    let g : ℕ → ({p // p ∈ P} → ℕ) := fun b p => b.factorization p.1
    have hmaps : ∀ b ∈ S, g b ∈ F := by
      intro b hb
      simp only [F, Fintype.mem_piFinset, Finset.mem_range]
      intro p
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb
      have hb0 : b ≠ 0 := by omega
      have hp2 : 2 ≤ p.1 := (Finset.mem_filter.mp p.2).2.two_le
      have hpow_dvd : p.1 ^ (b.factorization p.1) ∣ b := Nat.ordProj_dvd b p.1
      have hpow_le : p.1 ^ (b.factorization p.1) ≤ b := Nat.le_of_dvd (by omega) hpow_dvd
      have hlt : b.factorization p.1 < 2 ^ (b.factorization p.1) := Nat.lt_two_pow_self
      have h2le : 2 ^ (b.factorization p.1) ≤ p.1 ^ (b.factorization p.1) := Nat.pow_le_pow_left hp2 _
      dsimp only [g]
      omega
    have hinj : Set.InjOn g (S : Set ℕ) := by
      intro b₁ hb₁ b₂ hb₂ heq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hb₁ hb₂
      have hb₁0 : b₁ ≠ 0 := by omega
      have hb₂0 : b₂ ≠ 0 := by omega
      apply Nat.factorization_inj hb₁0 hb₂0
      ext p
      by_cases hpP : p ∈ P
      · exact congrFun heq ⟨p, hpP⟩
      · have hp1 : p ∉ b₁.primeFactors := by
          intro h
          apply hpP
          have hpr := Nat.prime_of_mem_primeFactors h
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hb₁.2 p h⟩, hpr⟩
        have hp2 : p ∉ b₂.primeFactors := by
          intro h
          apply hpP
          have hpr := Nat.prime_of_mem_primeFactors h
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hb₂.2 p h⟩, hpr⟩
        rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp1),
            Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp2)]
    have hterm : ∀ b ∈ S, (b : ℝ) ^ (-σ) = ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (g b p) := by
      intro b hb
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb
      have hb0 : b ≠ 0 := by omega
      have hpf_sub : b.primeFactors ⊆ P := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hb.2 p hp⟩, hpr⟩
      have hb_prod : b = ∏ p ∈ P, p ^ (b.factorization p) := by
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hb0]
        rw [Finsupp.prod, Nat.support_factorization]
        exact Finset.prod_subset hpf_sub (fun p _ hpnot => by
          rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpnot), pow_zero])
      have hb_cast : (b : ℝ) = ∏ p ∈ P, ((p : ℝ) ^ (b.factorization p)) := by
        conv_lhs => rw [hb_prod]
        push_cast; rfl
      rw [hb_cast, ← Real.finsetProd_rpow P _ (fun p _ => by positivity)]
      rw [← Finset.prod_attach P]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      dsimp only [g]
      have hp_nn : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_nn, mul_comm, Real.rpow_mul hp_nn, Real.rpow_natCast]
    have hsubF : S.image g ⊆ F := by
      intro f hf
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
      exact hmaps b hb
    have himg_eq : ∑ f ∈ S.image g, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p) =
        ∑ b ∈ S, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (g b p) :=
      Finset.sum_image (f := fun f : {p // p ∈ P} → ℕ => ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p))
        (fun a ha b hb h => hinj ha hb h)
    calc ∑ b ∈ S, (b : ℝ) ^ (-σ)
        = ∑ b ∈ S, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (g b p) :=
          Finset.sum_congr rfl hterm
      _ = ∑ f ∈ S.image g, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p) := himg_eq.symm
      _ ≤ ∑ f ∈ F, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubF
            (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
  have hgeom : ∏ p : {p // p ∈ P}, ∑ e ∈ Finset.range (N' + 1), ((p.1 : ℝ) ^ (-σ)) ^ e ≤
      ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    rw [← Finset.prod_attach P]
    refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg (fun _ _ => by positivity)) (fun p _ => ?_)
    set r : ℝ := (p.1 : ℝ) ^ (-σ)
    have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp p.2).2.two_le
    have hp1 : (1 : ℝ) < (p.1 : ℝ) := by linarith
    have hr_nn : 0 ≤ r := Real.rpow_nonneg (by linarith) _
    have hr_lt1 : r < 1 := by
      dsimp [r]
      rw [Real.rpow_neg (by linarith)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hσ)
    have h1mr : 0 < 1 - r := by linarith
    rw [geom_sum_eq hr_lt1.ne]
    rw [show (r ^ (N' + 1) - 1) / (r - 1) = (1 - r ^ (N' + 1)) / (1 - r) by
      have : r - 1 = -(1 - r) := by ring
      rw [this, div_neg]; ring]
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn (N' + 1)]) h1mr.le
  linarith

private lemma prod_inv_one_sub_rankin_le (V : ℕ) (hV : 16 ≤ V) :
    let P := (Finset.Icc 1 V).filter Nat.Prime
    let σ := 1 - 1 / (2 * Real.log (V : ℝ))
    ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 3 * Real.exp 24 * (Real.log (V : ℝ)) ^ 12 := by
  intro P σ
  have hV_real : (16 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV
  have hlog16 : 2 < Real.log (V : ℝ) := by
    have h16 : Real.exp 2 < (16 : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact lt_of_lt_of_le (Real.lt_log_iff_exp_lt (by norm_num) |>.mpr h16)
      (Real.log_le_log (by norm_num) hV_real)
  have hlogV_pos : 0 < Real.log (V : ℝ) := by linarith
  set α : ℝ := 1 / (2 * Real.log (V : ℝ))
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 4 := by
    dsimp [α]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hσ_ge : (3 / 4 : ℝ) ≤ σ := by dsimp [σ, α] at *; linarith
  have h2mem : 2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two⟩
  rw [← Finset.mul_prod_erase P _ h2mem]
  have h2_bound : (1 - (2 : ℝ) ^ (-σ))⁻¹ ≤ 3 := by
    have h2_le : (2 : ℝ) ^ (-σ) ≤ 2 / 3 := by
      have h1 : (2 : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / 3 := by
        have hpow : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ (2 / 3 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        by_contra hgt
        push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)
        linarith
      linarith
    have hpos : 0 < 1 - (2 : ℝ) ^ (-σ) := by linarith
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith
  have hge3_bound : ∀ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ Real.exp (4 / (p : ℝ)) := by
    intro p hp
    have hpP : p ∈ P := Finset.mem_of_mem_erase hp
    have hpne2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hpP).2
    have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
    have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp_le_V : (p : ℝ) ≤ (V : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2
    have ht_le_half : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
      have h1 : (p : ℝ) ^ (-σ) ≤ (3 : ℝ) ^ (-σ) := by
        rw [Real.rpow_neg hp_pos.le, Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) σ)
          (Real.rpow_le_rpow (by norm_num) hp3r (by linarith))
      have h2 : (3 : ℝ) ^ (-σ) ≤ (3 : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h3 : (3 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
        have hpow : ((3 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        by_contra hgt
        push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)
        linarith
      linarith
    have ht_nn : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg hp_pos.le _
    have hinv_le : (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ Real.exp (2 * (p : ℝ) ^ (-σ)) := by
      have h1 : (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 1 + 2 * (p : ℝ) ^ (-σ) := by
        rw [inv_le_iff_one_le_mul₀' (by linarith)]
        nlinarith
      linarith [Real.add_one_le_exp (2 * (p : ℝ) ^ (-σ))]
    have hp_sigma : (p : ℝ) ^ (-σ) ≤ 2 / (p : ℝ) := by
      have heq : (p : ℝ) ^ (-σ) = (p : ℝ) ^ (-1 : ℝ) * (p : ℝ) ^ α := by
        rw [← Real.rpow_add hp_pos]
        congr 1; dsimp [σ, α]; ring
      rw [heq, Real.rpow_neg_one]
      have hV_alpha : (V : ℝ) ^ α = Real.exp (1 / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < V)]
        congr 1; dsimp [α]; field_simp
      have hp_alpha : (p : ℝ) ^ α ≤ 2 := by
        calc (p : ℝ) ^ α ≤ (V : ℝ) ^ α := Real.rpow_le_rpow hp_pos.le hp_le_V hα_pos.le
          _ = Real.exp (1 / 2 : ℝ) := hV_alpha
          _ ≤ 2 := by
              have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
                rw [← Real.exp_nat_mul]; norm_num
              have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
              nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hp_alpha (by positivity)
    have h4p : 2 * (p : ℝ) ^ (-σ) ≤ 4 / (p : ℝ) := by
      have heq : 2 * (2 / (p : ℝ)) = 4 / (p : ℝ) := by ring
      linarith only [hp_sigma, heq]
    exact le_trans hinv_le (Real.exp_le_exp.mpr h4p)
  have hprod_ge3 : ∏ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      Real.exp 24 * (Real.log (V : ℝ)) ^ 12 := by
    calc ∏ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-σ))⁻¹
        ≤ ∏ p ∈ P.erase 2, Real.exp (4 / (p : ℝ)) :=
          Finset.prod_le_prod (fun p hp => by
            have hpP := Finset.mem_of_mem_erase hp
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpP).2.two_le
            have hlt : (p : ℝ) ^ (-σ) < 1 := by
              rw [Real.rpow_neg (by linarith)]
              exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
            exact inv_nonneg.mpr (by linarith)) hge3_bound
      _ = Real.exp (∑ p ∈ P.erase 2, 4 / (p : ℝ)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (4 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [Finset.mul_sum]
          have hsub : P.erase 2 ⊆ P := Finset.erase_subset 2 P
          calc ∑ p ∈ P.erase 2, 4 / (p : ℝ)
              = ∑ p ∈ P.erase 2, 4 * ((1 : ℝ) / (p : ℝ)) :=
                Finset.sum_congr rfl (fun p _ => by ring)
            _ ≤ ∑ p ∈ P, 4 * ((1 : ℝ) / (p : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ Real.exp (4 * (3 * Real.log (Real.log (V : ℝ)) + 6)) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left (mertens_upper_bound V (by omega)) (by norm_num)
      _ = Real.exp 24 * (Real.log (V : ℝ)) ^ 12 := by
          rw [show 4 * (3 * Real.log (Real.log (V : ℝ)) + 6) = 24 + 12 * Real.log (Real.log (V : ℝ)) by ring,
              Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hlogV_pos]
          congr 2; ring
  have hprod_nn : 0 ≤ ∏ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have hpP := Finset.mem_of_mem_erase hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpP).2.two_le
    have hlt : (p : ℝ) ^ (-σ) < 1 := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
    exact inv_nonneg.mpr (by linarith)
  calc (1 - (2 : ℝ) ^ (-σ))⁻¹ * ∏ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-σ))⁻¹
      ≤ 3 * (Real.exp 24 * (Real.log (V : ℝ)) ^ 12) :=
        mul_le_mul h2_bound hprod_ge3 hprod_nn (by norm_num)
    _ = 3 * Real.exp 24 * (Real.log (V : ℝ)) ^ 12 := by ring

end Helpers

theorem solution_rankin : OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro K hK
  set C_K : ℕ := 20 * K + 400
  have hCK_pos : (0 : ℝ) < (C_K : ℝ) := by exact_mod_cast (by omega : 0 < C_K)
  have hev_V16 : ∀ᶠ x : ℝ in atTop,
      (16 : ℝ) ≤ (⌊Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x)))⌋₊ : ℝ) := by
    have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)
    have hev_u : ∀ᶠ u : ℝ in atTop, (C_K : ℝ) * Real.log u ≤ u ^ ((1 : ℝ) / 2) := by
      have hbound := hlo.bound (show (0 : ℝ) < 1 / (C_K : ℝ) by positivity)
      filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with u hu hu1
      rw [Real.norm_of_nonneg (Real.log_nonneg hu1),
          Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hu
      have hmul := mul_le_mul_of_nonneg_left hu hCK_pos.le
      have hsimp : (C_K : ℝ) * (1 / (C_K : ℝ) * u ^ ((1 : ℝ) / 2)) = u ^ ((1 : ℝ) / 2) := by field_simp
      linarith
    have htend_sq : Tendsto (fun x : ℝ => (Real.log x) ^ ((1 : ℝ) / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
    filter_upwards [Real.tendsto_log_atTop.eventually hev_u,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 1)),
      htend_sq.eventually (eventually_ge_atTop (Real.log 17))] with x hu hloge hsq
    have hlog_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hloge
    have hll_pos : 0 < Real.log (Real.log x) := by
      have := Real.log_le_log (Real.exp_pos 1) hloge
      rw [Real.log_exp] at this; linarith
    have hdiv : (Real.log x) ^ ((1 : ℝ) / 2) ≤ Real.log x / ((C_K : ℝ) * Real.log (Real.log x)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq_eq : (Real.log x) ^ ((1 : ℝ) / 2) * (Real.log x) ^ ((1 : ℝ) / 2) = Real.log x := by
        rw [← Real.rpow_add hlog_pos]; norm_num
      have := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hlog_pos.le ((1 : ℝ) / 2))
      linarith only [this, hsq_eq]
    have hexp17 : (17 : ℝ) ≤ Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x))) := by
      calc (17 : ℝ) = Real.exp (Real.log 17) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp ((Real.log x) ^ ((1 : ℝ) / 2)) := Real.exp_le_exp.mpr hsq
        _ ≤ Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x))) := Real.exp_le_exp.mpr hdiv
    have hfl := Nat.lt_floor_add_one (Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x))))
    linarith
  have hev_log_big : ∀ᶠ x : ℝ in atTop,
      3 * Real.exp 24 ≤ Real.log x ^ 8 ∧ Real.exp 1 ≤ Real.log x := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max (3 * Real.exp 24) (Real.exp 1)))] with x hx
    have h1 : 3 * Real.exp 24 ≤ Real.log x := le_trans (le_max_left _ _) hx
    have h2 : Real.exp 1 ≤ Real.log x := le_trans (le_max_right _ _) hx
    have hge1 : 1 ≤ Real.log x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) h2
    have hpow : Real.log x ≤ Real.log x ^ 8 := by
      have := pow_le_pow_right₀ hge1 (by norm_num : 1 ≤ 8)
      simpa using this
    exact ⟨le_trans h1 hpow, h2⟩
  filter_upwards [hev_V16, hev_log_big, eventually_gt_atTop (1 : ℝ)] with x hV16r hlogbig hx1
  dsimp only
  set V : ℕ := ⌊Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x)))⌋₊
  have hV16 : 16 ≤ V := by exact_mod_cast hV16r
  have hV_pos : (0 : ℝ) < (V : ℝ) := by linarith
  have hlogx_ge_e : Real.exp 1 ≤ Real.log x := hlogbig.2
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hlogx_ge_e
  have hllx_ge1 : 1 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 1) hlogx_ge_e
    rwa [Real.log_exp] at this
  have hlogV_pos : 0 < Real.log (V : ℝ) := Real.log_pos (by linarith)
  have hlogV_le : Real.log (V : ℝ) ≤ Real.log x / ((C_K : ℝ) * Real.log (Real.log x)) := by
    have hfl : (V : ℝ) ≤ Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x))) :=
      Nat.floor_le (Real.exp_pos _).le
    have := Real.log_le_log hV_pos hfl
    rwa [Real.log_exp] at this
  have hlogV_le_logx : Real.log (V : ℝ) ≤ Real.log x := by
    have hden : 1 ≤ (C_K : ℝ) * Real.log (Real.log x) := by
      have : (1 : ℝ) ≤ (C_K : ℝ) := by exact_mod_cast (by omega : 1 ≤ C_K)
      nlinarith
    exact le_trans hlogV_le (div_le_self hlogx_pos.le hden)
  intro N' hN'_lo hN'_hi
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hN'_lo
  set α : ℝ := 1 / (2 * Real.log (V : ℝ))
  set σ : ℝ := 1 - α
  have hσ_pos : 0 < σ := by
    have hlog16 : 2 < Real.log (V : ℝ) := by
      have h16 : Real.exp 2 < (16 : ℝ) := by
        have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      exact lt_of_lt_of_le (Real.lt_log_iff_exp_lt (by norm_num) |>.mpr h16)
        (Real.log_le_log (by norm_num) hV16r)
    dsimp [σ, α]
    have : 1 / (2 * Real.log (V : ℝ)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  let S := (Finset.Icc 1 N').filter (fun b => ∀ p ∈ b.primeFactors, p ≤ V)
  have hcard_rankin : (S.card : ℝ) ≤ (N' : ℝ) ^ σ * ∑ b ∈ S, (b : ℝ) ^ (-σ) := by
    rw [Finset.mul_sum]
    have h1 : (S.card : ℝ) = ∑ _b ∈ S, (1 : ℝ) := by simp
    rw [h1]
    refine Finset.sum_le_sum (fun b hb => ?_)
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    have hbN' : b ≤ N' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hle : (b : ℝ) ^ σ ≤ (N' : ℝ) ^ σ := Real.rpow_le_rpow hb_pos.le (by exact_mod_cast hbN') hσ_pos.le
    rw [Real.rpow_neg hb_pos.le, ← div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos hb_pos σ)).mpr hle
  have hN'_sigma : (N' : ℝ) ^ σ ≤ (N' : ℝ) / Real.log x ^ (K + 20) := by
    have hlogN' : (1 / 10 : ℝ) * Real.log x ≤ Real.log (N' : ℝ) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hN'_lo
      rw [Real.log_rpow (by linarith)] at this
      linarith
    have hexp_ge : ((K + 20 : ℕ) : ℝ) * Real.log (Real.log x) ≤ α * Real.log (N' : ℝ) := by
      dsimp [α]
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have hmul : ((K + 20 : ℕ) : ℝ) * Real.log (Real.log x) * (2 * Real.log (V : ℝ)) ≤
          ((K + 20 : ℕ) : ℝ) * Real.log (Real.log x) * (2 * (Real.log x / ((C_K : ℝ) * Real.log (Real.log x)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogV_le (by norm_num)) (by positivity)
      have hsimp : ((K + 20 : ℕ) : ℝ) * Real.log (Real.log x) *
          (2 * (Real.log x / ((C_K : ℝ) * Real.log (Real.log x)))) = (1 / 10 : ℝ) * Real.log x := by
        have hCK_cast : (C_K : ℝ) = 20 * ((K + 20 : ℕ) : ℝ) := by
          dsimp [C_K]; push_cast; ring
        have hll_ne : Real.log (Real.log x) ≠ 0 := by linarith
        have hK20_ne : ((K + 20 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hCK_cast]
        field_simp
        ring
      linarith
    have hpow_le : (N' : ℝ) ^ (-α) ≤ 1 / Real.log x ^ (K + 20) := by
      rw [Real.rpow_def_of_pos hN'_pos, one_div]
      have hpow_eq : (Real.log x ^ (K + 20))⁻¹ = Real.exp (-(((K + 20 : ℕ) : ℝ) * Real.log (Real.log x))) := by
        rw [Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos hlogx_pos]
        congr 2; ring
      rw [hpow_eq]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsplit : (N' : ℝ) ^ σ = (N' : ℝ) * (N' : ℝ) ^ (-α) := by
      have : (N' : ℝ) ^ (1 : ℝ) * (N' : ℝ) ^ (-α) = (N' : ℝ) ^ (1 + -α) := (Real.rpow_add hN'_pos _ _).symm
      rw [Real.rpow_one] at this
      rw [this]
      exact congrArg ((N' : ℝ) ^ ·) (sub_eq_add_neg 1 α)
    rw [hsplit]
    calc (N' : ℝ) * (N' : ℝ) ^ (-α)
        ≤ (N' : ℝ) * (1 / Real.log x ^ (K + 20)) := mul_le_mul_of_nonneg_left hpow_le hN'_pos.le
      _ = (N' : ℝ) / Real.log x ^ (K + 20) := by ring
  have heuler := euler_prod_rankin_le N' V σ hσ_pos
  have hprod := prod_inv_one_sub_rankin_le V hV16
  have hsum_bound : ∑ b ∈ S, (b : ℝ) ^ (-σ) ≤ 3 * Real.exp 24 * (Real.log x) ^ 12 := by
    calc ∑ b ∈ S, (b : ℝ) ^ (-σ)
        ≤ ∏ p ∈ (Finset.Icc 1 V).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹ := heuler
      _ ≤ 3 * Real.exp 24 * (Real.log (V : ℝ)) ^ 12 := hprod
      _ ≤ 3 * Real.exp 24 * (Real.log x) ^ 12 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogV_pos.le hlogV_le_logx 12) (by positivity)
  calc (S.card : ℝ)
      ≤ (N' : ℝ) ^ σ * ∑ b ∈ S, (b : ℝ) ^ (-σ) := hcard_rankin
    _ ≤ ((N' : ℝ) / Real.log x ^ (K + 20)) * (3 * Real.exp 24 * (Real.log x) ^ 12) :=
        mul_le_mul hN'_sigma hsum_bound (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ = ((3 * Real.exp 24) / Real.log x ^ 8) * ((N' : ℝ) / Real.log x ^ K) := by
        have h20 : Real.log x ^ (K + 20) = Real.log x ^ K * Real.log x ^ 12 * Real.log x ^ 8 := by
          rw [← pow_add, ← pow_add]
        rw [h20]
        have hne1 : Real.log x ^ K ≠ 0 := (pow_pos hlogx_pos K).ne'
        have hne2 : Real.log x ^ 12 ≠ 0 := (pow_pos hlogx_pos 12).ne'
        have hne3 : Real.log x ^ 8 ≠ 0 := (pow_pos hlogx_pos 8).ne'
        field_simp
    _ ≤ 1 * ((N' : ℝ) / Real.log x ^ K) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (div_le_one (pow_pos hlogx_pos 8)).mpr hlogbig.1
    _ = (N' : ℝ) / Real.log x ^ K := one_mul _


end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1.solution_rankin
