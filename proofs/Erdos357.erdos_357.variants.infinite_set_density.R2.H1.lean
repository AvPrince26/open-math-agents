import OMAReductions.R_Erdos357_erdos_357_variants_infinite_set_density_R2
import Mathlib

namespace OMA.P_Erdos357_R2_H1

open Finset

lemma strictMono_add_le {a : ℕ → ℕ} (ha : StrictMono a) (i d : ℕ) :
    a i + d ≤ a (i + d) := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hlt : a (i + k) < a (i + k + 1) := ha (Nat.lt_succ_self (i + k))
    rw [← add_assoc i k 1]
    omega

lemma sqrt_jensen_nonneg {R : ℕ} (hR : 0 < R) (x : ℕ → ℝ) (hx : ∀ j < R, 0 ≤ x j)
    {s : ℝ} (hs : 0 < s) (havg : (∑ j ∈ range R, x j) / (R : ℝ) = s) :
    (∑ j ∈ range R, Real.sqrt (x j)) / (R : ℝ) ≤ Real.sqrt s := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hsum : ∑ j ∈ range R, x j = (R : ℝ) * s := by
    have := havg; field_simp [ne_of_gt hRpos] at this; linarith
  have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hpt : ∀ j ∈ range R,
      Real.sqrt (x j) ≤ Real.sqrt s + (x j - s) / (2 * Real.sqrt s) := by
    intro j hj
    have hxj : 0 ≤ x j := hx j (mem_range.mp hj)
    have hsq : 0 ≤ (Real.sqrt (x j) - Real.sqrt s) ^ 2 := sq_nonneg _
    have h1 : (Real.sqrt (x j)) ^ 2 = x j := Real.sq_sqrt hxj
    have h2 : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
    have hmul : 2 * Real.sqrt s * Real.sqrt (x j) ≤ 2 * Real.sqrt s * Real.sqrt s + (x j - s) := by
      nlinarith
    have hdiv : Real.sqrt (x j) ≤ (2 * Real.sqrt s * Real.sqrt s + (x j - s)) / (2 * Real.sqrt s) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have heq : (2 * Real.sqrt s * Real.sqrt s + (x j - s)) / (2 * Real.sqrt s) =
        Real.sqrt s + (x j - s) / (2 * Real.sqrt s) := by
      field_simp [ne_of_gt hsq_pos]
    linarith
  have hsum_le : ∑ j ∈ range R, Real.sqrt (x j) ≤
      ∑ j ∈ range R, (Real.sqrt s + (x j - s) / (2 * Real.sqrt s)) :=
    Finset.sum_le_sum hpt
  have hrhs : ∑ j ∈ range R, (Real.sqrt s + (x j - s) / (2 * Real.sqrt s)) =
      (R : ℝ) * Real.sqrt s := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hsum, sub_self, zero_div, add_zero]
  rw [hrhs] at hsum_le
  rwa [div_le_iff₀ hRpos, mul_comm]

lemma sqrt_jensen_gap {R : ℕ} (hR : 0 < R) (x : ℕ → ℝ) (hx : ∀ j < R, 0 ≤ x j)
    {s : ℝ} (hs : 0 < s) (havg : (∑ j ∈ range R, x j) / (R : ℝ) = s) :
    ((∑ j ∈ range R, |x j - s|) / (R : ℝ)) ^ 2 / (8 * s * Real.sqrt s) ≤
      Real.sqrt s - (∑ j ∈ range R, Real.sqrt (x j)) / (R : ℝ) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hsum : ∑ j ∈ range R, x j = (R : ℝ) * s := by
    have := havg; field_simp [ne_of_gt hRpos] at this; linarith
  have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  -- Exact identity for the Jensen gap
  have hgap : Real.sqrt s - (∑ j ∈ range R, Real.sqrt (x j)) / (R : ℝ) =
      (∑ j ∈ range R, (Real.sqrt (x j) - Real.sqrt s) ^ 2) / (2 * (R : ℝ) * Real.sqrt s) := by
    have hpt : ∀ j ∈ range R,
        Real.sqrt s - Real.sqrt (x j) + (x j - s) / (2 * Real.sqrt s) =
          (Real.sqrt (x j) - Real.sqrt s) ^ 2 / (2 * Real.sqrt s) := by
      intro j hj
      have h1 : (Real.sqrt (x j)) ^ 2 = x j := Real.sq_sqrt (hx j (mem_range.mp hj))
      have h2 : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
      field_simp [ne_of_gt hsq_pos]
      nlinarith
    have hsum_eq := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hsum, sub_self, zero_div, add_zero, ← Finset.sum_div] at hsum_eq
    have hdiv := congrArg (· / (R : ℝ)) hsum_eq
    rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hRpos), div_div] at hdiv
    rw [hdiv]
    ring
  -- Cauchy-Schwarz on |x j - s| = |√(x j) - √s| * (√(x j) + √s)
  have hcs : (∑ j ∈ range R, |x j - s|) ^ 2 ≤
      (∑ j ∈ range R, (Real.sqrt (x j) - Real.sqrt s) ^ 2) * (4 * (R : ℝ) * s) := by
    have hfac : ∑ j ∈ range R, |x j - s| =
        ∑ j ∈ range R, |Real.sqrt (x j) - Real.sqrt s| * (Real.sqrt (x j) + Real.sqrt s) := by
      apply Finset.sum_congr rfl
      intro j hj
      have h1 : (Real.sqrt (x j)) ^ 2 = x j := Real.sq_sqrt (hx j (mem_range.mp hj))
      have h2 : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
      have hdiff : x j - s = (Real.sqrt (x j) - Real.sqrt s) * (Real.sqrt (x j) + Real.sqrt s) := by
        nlinarith
      rw [hdiff, abs_mul, abs_of_nonneg (show 0 ≤ Real.sqrt (x j) + Real.sqrt s by positivity)]
    rw [hfac]
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (range R)
      (fun j => |Real.sqrt (x j) - Real.sqrt s|) (fun j => Real.sqrt (x j) + Real.sqrt s)
    have hsq1 : ∑ j ∈ range R, |Real.sqrt (x j) - Real.sqrt s| ^ 2 =
        ∑ j ∈ range R, (Real.sqrt (x j) - Real.sqrt s) ^ 2 := by
      apply Finset.sum_congr rfl; intro j _; exact sq_abs _
    have hsq2 : ∑ j ∈ range R, (Real.sqrt (x j) + Real.sqrt s) ^ 2 ≤ 4 * (R : ℝ) * s := by
      calc ∑ j ∈ range R, (Real.sqrt (x j) + Real.sqrt s) ^ 2
          ≤ ∑ j ∈ range R, (2 * x j + 2 * s) := by
            apply Finset.sum_le_sum; intro j hj
            have h1 : (Real.sqrt (x j)) ^ 2 = x j := Real.sq_sqrt (hx j (mem_range.mp hj))
            have h2 : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
            nlinarith [sq_nonneg (Real.sqrt (x j) - Real.sqrt s)]
        _ = 2 * (∑ j ∈ range R, x j) + 2 * ((R : ℝ) * s) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]; ring
        _ = 4 * (R : ℝ) * s := by rw [hsum]; ring
    rw [hsq1] at hcs0
    exact hcs0.trans (mul_le_mul_of_nonneg_left hsq2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [hgap]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hcs' : ((∑ j ∈ range R, |x j - s|) / (R : ℝ)) ^ 2 * (2 * (R : ℝ) * Real.sqrt s) ≤
      (∑ j ∈ range R, (Real.sqrt (x j) - Real.sqrt s) ^ 2) * (8 * s * Real.sqrt s) := by
    have hdiv : ((∑ j ∈ range R, |x j - s|) / (R : ℝ)) ^ 2 ≤
        (∑ j ∈ range R, (Real.sqrt (x j) - Real.sqrt s) ^ 2) * (4 * (R : ℝ) * s) / (R : ℝ) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right hcs (by positivity)
    calc ((∑ j ∈ range R, |x j - s|) / (R : ℝ)) ^ 2 * (2 * (R : ℝ) * Real.sqrt s)
        ≤ ((∑ j ∈ range R, (Real.sqrt (x j) - Real.sqrt s) ^ 2) * (4 * (R : ℝ) * s) / (R : ℝ) ^ 2) *
            (2 * (R : ℝ) * Real.sqrt s) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (∑ j ∈ range R, (Real.sqrt (x j) - Real.sqrt s) ^ 2) * (8 * s * Real.sqrt s) := by
          field_simp [ne_of_gt hRpos]; ring
  exact hcs'

end OMA.P_Erdos357_R2_H1

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R2.H1 := by
  classical
  intro C ε hε
  by_cases hC0 : C = 0
  · subst hC0
    refine ⟨1, 1, fun n hn a ha hle => ?_⟩
    exfalso
    have h1 : a 0 + n ≤ a (0 + n) := OMA.P_Erdos357_R2_H1.strictMono_add_le ha 0 n
    simp only [zero_add, zero_mul] at h1 hle
    omega
  have hC1 : 1 ≤ C := by omega
  have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  set R : ℕ := Nat.ceil (4 * (C : ℝ) / ε) + 2
  have hR2 : 2 ≤ R := by omega
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_bound : 2 * (C : ℝ) ≤ (ε / 2) * (R : ℝ) := by
    have h1 : 4 * (C : ℝ) / ε ≤ (R : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (4 * (C : ℝ) / ε) ≤ R by omega))
    have h2 : 4 * (C : ℝ) ≤ (R : ℝ) * ε := (div_le_iff₀ hε).mp h1
    linarith
  set M : ℕ := Nat.ceil (256 * ((2 * (C : ℝ)) ^ 3) / (3 * ε ^ 2)) + 1
  have hMpos : 0 < M := by omega
  have hM_bound : 2 * (C : ℝ) < (M : ℝ) * (3 * ε ^ 2 / (256 * (2 * (C : ℝ)) ^ 2)) := by
    have h1 : 256 * ((2 * (C : ℝ)) ^ 3) / (3 * ε ^ 2) < (M : ℝ) := by
      have hle : 256 * ((2 * (C : ℝ)) ^ 3) / (3 * ε ^ 2) ≤
          (Nat.ceil (256 * ((2 * (C : ℝ)) ^ 3) / (3 * ε ^ 2)) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil (256 * ((2 * (C : ℝ)) ^ 3) / (3 * ε ^ 2)) : ℝ) < (M : ℝ) := by
        exact_mod_cast (show Nat.ceil (256 * ((2 * (C : ℝ)) ^ 3) / (3 * ε ^ 2)) < M by omega)
      linarith
    have h2 : 256 * ((2 * (C : ℝ)) ^ 3) < (M : ℝ) * (3 * ε ^ 2) :=
      (div_lt_iff₀ (by positivity)).mp h1
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    have heq : 2 * (C : ℝ) * (256 * (2 * (C : ℝ)) ^ 2) = 256 * (2 * (C : ℝ)) ^ 3 := by ring
    linarith
  refine ⟨2 * R ^ M, 4 * R ^ M, fun n hn a ha hle => ?_⟩
  set L0 : ℕ := n / R ^ M
  have hRM_pos : 0 < R ^ M := Nat.pos_of_ne_zero (by positivity)
  have hL0_ge4 : 4 ≤ L0 := (Nat.le_div_iff_mul_le hRM_pos).mpr hn
  have hprefix_le : R ^ M * L0 ≤ n := by
    rw [mul_comm]; exact Nat.div_mul_le_self n (R ^ M)
  have hn_le_54 : 4 * n ≤ 5 * (R ^ M * L0) := by
    have hlt : n < R ^ M * (L0 + 1) := by
      have hdm := Nat.div_add_mod n (R ^ M)
      have hmod := Nat.mod_lt n hRM_pos
      dsimp [L0]; nlinarith
    nlinarith
  -- Level m block length L m = R ^ (M - m) * L0
  let L : ℕ → ℕ := fun m => R ^ (M - m) * L0
  have hL_pos : ∀ m, 0 < L m := fun m => Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (by omega)
  have hL_step : ∀ m < M, L m = R * L (m + 1) := by
    intro m hm
    dsimp [L]
    rw [show M - m = (M - (m + 1)) + 1 by omega, pow_succ', mul_assoc]
  have hL_tot : ∀ m ≤ M, R ^ m * L m = R ^ M * L0 := by
    intro m hm
    dsimp [L]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hm]
  -- Slope of block b at level m
  let sl : ℕ → ℕ → ℝ := fun m b =>
    ((a ((b + 1) * L m) : ℝ) - (a (b * L m) : ℝ)) / (L m : ℝ)
  have hsl_ge1 : ∀ m b, 1 ≤ sl m b := by
    intro m b
    dsimp [sl]
    have hLpos' : (0 : ℝ) < (L m : ℝ) := Nat.cast_pos.mpr (hL_pos m)
    rw [le_div_iff₀ hLpos', one_mul]
    have hnat : a (b * L m) + L m ≤ a ((b + 1) * L m) := by
      rw [show (b + 1) * L m = b * L m + L m by ring]
      exact OMA.P_Erdos357_R2_H1.strictMono_add_le ha (b * L m) (L m)
    have hr : (a (b * L m) : ℝ) + (L m : ℝ) ≤ (a ((b + 1) * L m) : ℝ) := by exact_mod_cast hnat
    linarith
  -- Average of child slopes equals parent slope
  have hsl_avg : ∀ m < M, ∀ b,
      (∑ j ∈ Finset.range R, sl (m + 1) (b * R + j)) / (R : ℝ) = sl m b := by
    intro m hm b
    have hLm : (L m : ℝ) = (R : ℝ) * (L (m + 1) : ℝ) := by exact_mod_cast hL_step m hm
    have hL1pos : (0 : ℝ) < (L (m + 1) : ℝ) := Nat.cast_pos.mpr (hL_pos (m + 1))
    have htele : ∑ j ∈ Finset.range R,
        ((a ((b * R + j + 1) * L (m + 1)) : ℝ) - (a ((b * R + j) * L (m + 1)) : ℝ)) =
        (a ((b + 1) * L m) : ℝ) - (a (b * L m) : ℝ) := by
      have ht := Finset.sum_range_sub (fun j => (a ((b * R + j) * L (m + 1)) : ℝ)) R
      simp only [add_zero, show (b * R + R) * L (m + 1) = (b + 1) * L m by
        rw [hL_step m hm]; ring,
        show b * R * L (m + 1) = b * L m by rw [hL_step m hm]; ring] at ht
      refine (Finset.sum_congr rfl fun j _ => ?_).trans ht
      rw [show b * R + (j + 1) = b * R + j + 1 by ring]
    dsimp [sl]
    rw [← Finset.sum_div, htele, div_div, mul_comm (L (m + 1) : ℝ), ← hLm]
  -- Global average slope at every level m ≤ M is ≤ 5/4 * C
  have hsl_global : ∀ m ≤ M,
      (∑ b ∈ Finset.range (R ^ m), sl m b) ≤ (5 / 4 : ℝ) * (C : ℝ) * ((R ^ m : ℕ) : ℝ) := by
    intro m hm
    have hLmpos : (0 : ℝ) < (L m : ℝ) := Nat.cast_pos.mpr (hL_pos m)
    have htele : ∑ b ∈ Finset.range (R ^ m),
        ((a ((b + 1) * L m) : ℝ) - (a (b * L m) : ℝ)) =
        (a (R ^ M * L0) : ℝ) - (a 0 : ℝ) := by
      have ht := Finset.sum_range_sub (fun b => (a (b * L m) : ℝ)) (R ^ m)
      simpa [hL_tot m hm] using ht
    have hsum : ∑ b ∈ Finset.range (R ^ m), sl m b =
        ((a (R ^ M * L0) : ℝ) - (a 0 : ℝ)) / (L m : ℝ) := by
      dsimp [sl]; rw [← Finset.sum_div, htele]
    rw [hsum, div_le_iff₀ hLmpos]
    have ha_le : (a (R ^ M * L0) : ℝ) ≤ (C : ℝ) * (n : ℝ) := by
      have h1 : a (R ^ M * L0) ≤ a n := ha.monotone hprefix_le
      exact_mod_cast h1.trans hle
    have hn_r : 4 * (n : ℝ) ≤ 5 * (((R ^ M * L0 : ℕ) : ℝ)) := by exact_mod_cast hn_le_54
    have htot_r : ((R ^ m : ℕ) : ℝ) * (L m : ℝ) = ((R ^ M * L0 : ℕ) : ℝ) := by
      exact_mod_cast hL_tot m hm
    have ha0 : (0 : ℝ) ≤ (a 0 : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Potential Φ m = (1 / R^m) * ∑ b < R^m, √(sl m b)
  let Φ : ℕ → ℝ := fun m =>
    (∑ b ∈ Finset.range (R ^ m), Real.sqrt (sl m b)) / ((R ^ m : ℕ) : ℝ)
  -- Suppose for contradiction that no level m < M and block b < R^m works
  by_contra hno
  push_neg at hno
  have hdrop : ∀ m < M,
      3 * ε ^ 2 / (256 * (2 * (C : ℝ)) ^ 2) ≤ Φ m - Φ (m + 1) := by
    intro m hm
    set G := (Finset.range (R ^ m)).filter (fun b => sl m b ≤ 2 * (C : ℝ))
    -- Markov: |G| ≥ (3 / 8) * R^m
    have hG_card : (3 / 8 : ℝ) * ((R ^ m : ℕ) : ℝ) ≤ (G.card : ℝ) := by
      set B := (Finset.range (R ^ m)).filter (fun b => ¬ sl m b ≤ 2 * (C : ℝ))
      have hB_le : (B.card : ℝ) * (2 * (C : ℝ)) ≤ ∑ b ∈ Finset.range (R ^ m), sl m b := by
        calc (B.card : ℝ) * (2 * (C : ℝ))
            = ∑ _b ∈ B, (2 * (C : ℝ)) := by simp
          _ ≤ ∑ b ∈ B, sl m b := Finset.sum_le_sum fun b hb => by
              have := (Finset.mem_filter.mp hb).2; linarith
          _ ≤ ∑ b ∈ Finset.range (R ^ m), sl m b :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun b _ _ => by linarith [hsl_ge1 m b])
      have hB_bound : (B.card : ℝ) ≤ (5 / 8 : ℝ) * ((R ^ m : ℕ) : ℝ) := by
        have := hsl_global m (le_of_lt hm)
        nlinarith
      have hpart : G.card + B.card = R ^ m := by
        simpa [G, B] using Finset.card_filter_add_card_filter_not
          (s := Finset.range (R ^ m)) (p := fun b => sl m b ≤ 2 * (C : ℝ))
      have hpart_r : (G.card : ℝ) + (B.card : ℝ) = ((R ^ m : ℕ) : ℝ) := by exact_mod_cast hpart
      linarith
    -- Every block b < R^m has nonnegative drop
    have hpt_nonneg : ∀ b ∈ Finset.range (R ^ m),
        0 ≤ Real.sqrt (sl m b) -
          (∑ j ∈ Finset.range R, Real.sqrt (sl (m + 1) (b * R + j))) / (R : ℝ) := by
      intro b _
      have h := OMA.P_Erdos357_R2_H1.sqrt_jensen_nonneg (by omega)
        (fun j => sl (m + 1) (b * R + j))
        (fun j _ => by linarith [hsl_ge1 (m + 1) (b * R + j)])
        (by linarith [hsl_ge1 m b]) (hsl_avg m hm b)
      linarith
    -- Every good block b ∈ G has drop ≥ ε^2 / (32 * (2*C)^2)
    have hpt_good : ∀ b ∈ G,
        ε ^ 2 / (32 * (2 * (C : ℝ)) ^ 2) ≤
          Real.sqrt (sl m b) -
            (∑ j ∈ Finset.range R, Real.sqrt (sl (m + 1) (b * R + j))) / (R : ℝ) := by
      intro b hb
      have hb_lt : b < R ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hsl_hi : sl m b ≤ 2 * (C : ℝ) := (Finset.mem_filter.mp hb).2
      have hsl_lo : 1 ≤ sl m b := hsl_ge1 m b
      -- Since block b failed hno, some i ≤ L m violates the ε * L m bound
      have hKL : n ≤ 2 * R ^ M * L m := by
        have h1 : n ≤ 2 * (R ^ M * L0) := by omega
        have h2 : L0 ≤ L m := Nat.le_mul_of_pos_left L0 (Nat.pos_of_ne_zero (by positivity))
        calc n ≤ 2 * (R ^ M * L0) := h1
          _ = 2 * R ^ M * L0 := by ring
          _ ≤ 2 * R ^ M * L m := Nat.mul_le_mul_left _ h2
      have hend : b * L m + L m ≤ n := by
        calc b * L m + L m = (b + 1) * L m := by ring
          _ ≤ R ^ m * L m := Nat.mul_le_mul_right _ (by omega)
          _ = R ^ M * L0 := hL_tot m (le_of_lt hm)
          _ ≤ n := hprefix_le
      obtain ⟨i, hi_le, hi_bad⟩ := hno (b * L m) (L m) (sl m b) hKL hend hsl_lo hsl_hi
      -- Deduce some sub-block endpoint r ≤ R violates ε/2 * L m
      have hsub_bad : ∃ r ≤ R,
          (ε / 2) * (L m : ℝ) <
            |(a (b * L m + r * L (m + 1)) : ℝ) - (a (b * L m) : ℝ) -
              sl m b * ((r * L (m + 1) : ℕ) : ℝ)| := by
        by_contra hall
        push_neg at hall
        have hL1pos : 0 < L (m + 1) := hL_pos (m + 1)
        by_cases hi_end : i = L m
        · subst hi_end
          have hR_eq : R * L (m + 1) = L m := (hL_step m hm).symm
          have := hall R (le_refl R)
          rw [hR_eq] at this
          have hLpos' : (0 : ℝ) < (L m : ℝ) := Nat.cast_pos.mpr (hL_pos m)
          nlinarith
        · set r := i / L (m + 1)
          have hr_lt : r < R := by
            have : i < R * L (m + 1) := by rw [← hL_step m hm]; omega
            exact (Nat.div_lt_iff_lt_mul hL1pos).mpr this
          have hlo_i : r * L (m + 1) ≤ i := Nat.div_mul_le_self i (L (m + 1))
          have hhi_i : i ≤ (r + 1) * L (m + 1) := by
            have hdm := Nat.div_add_mod i (L (m + 1))
            have hmod := Nat.mod_lt i hL1pos
            dsimp [r]; nlinarith
          have ha_lo : (a (b * L m + r * L (m + 1)) : ℝ) ≤ (a (b * L m + i) : ℝ) := by
            exact_mod_cast ha.monotone (by omega : b * L m + r * L (m + 1) ≤ b * L m + i)
          have ha_hi : (a (b * L m + i) : ℝ) ≤ (a (b * L m + (r + 1) * L (m + 1)) : ℝ) := by
            exact_mod_cast ha.monotone (by omega : b * L m + i ≤ b * L m + (r + 1) * L (m + 1))
          have h1 := abs_le.mp (hall r (by omega))
          have h2 := abs_le.mp (hall (r + 1) (by omega))
          have hstep_r : ((r + 1) * L (m + 1) : ℝ) - (r * L (m + 1) : ℝ) = (L (m + 1) : ℝ) := by ring
          have hLm_r : (L m : ℝ) = (R : ℝ) * (L (m + 1) : ℝ) := by exact_mod_cast hL_step m hm
          have h2C : sl m b * (L (m + 1) : ℝ) ≤ (ε / 2) * (L m : ℝ) := by
            rw [hLm_r]
            have hL1r : (0 : ℝ) ≤ (L (m + 1) : ℝ) := Nat.cast_nonneg _
            nlinarith
          have hi_lo_r : ((r * L (m + 1) : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hlo_i
          have hi_hi_r : (i : ℝ) ≤ (((r + 1) * L (m + 1) : ℕ) : ℝ) := by exact_mod_cast hhi_i
          have hcast_diff : (((r + 1) * L (m + 1) : ℕ) : ℝ) - ((r * L (m + 1) : ℕ) : ℝ) =
              (L (m + 1) : ℝ) := by push_cast; ring
          have hsi_lo : sl m b * ((r * L (m + 1) : ℕ) : ℝ) ≤ sl m b * (i : ℝ) :=
            mul_le_mul_of_nonneg_left hi_lo_r (by linarith)
          have hsi_hi : sl m b * (i : ℝ) ≤ sl m b * (((r + 1) * L (m + 1) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hi_hi_r (by linarith)
          have hsi_diff : sl m b * (((r + 1) * L (m + 1) : ℕ) : ℝ) -
              sl m b * ((r * L (m + 1) : ℕ) : ℝ) = sl m b * (L (m + 1) : ℝ) := by
            rw [← mul_sub, hcast_diff]
          have habs : |(a (b * L m + i) : ℝ) - (a (b * L m) : ℝ) - sl m b * (i : ℝ)| ≤
              ε * (L m : ℝ) := by
            rw [abs_le]
            constructor <;> linarith
          linarith
      obtain ⟨r, hrR, hr_bad⟩ := hsub_bad
      -- Bound L1 norm of (sl (m+1) (b*R + j) - sl m b) from below by ε/2
      have hL1 : ε / 2 ≤
          (∑ j ∈ Finset.range R, |sl (m + 1) (b * R + j) - sl m b|) / (R : ℝ) := by
        have htele : (a (b * L m + r * L (m + 1)) : ℝ) - (a (b * L m) : ℝ) -
            sl m b * ((r * L (m + 1) : ℕ) : ℝ) =
            (L (m + 1) : ℝ) * ∑ j ∈ Finset.range r, (sl (m + 1) (b * R + j) - sl m b) := by
          have hL1pos : (0 : ℝ) < (L (m + 1) : ℝ) := Nat.cast_pos.mpr (hL_pos (m + 1))
          have ht := Finset.sum_range_sub (fun j => (a ((b * R + j) * L (m + 1)) : ℝ)) r
          have hbm : b * R * L (m + 1) = b * L m := by rw [hL_step m hm]; ring
          have hbr : (b * R + r) * L (m + 1) = b * L m + r * L (m + 1) := by
            rw [add_mul, hbm]
          rw [add_zero, hbr, hbm] at ht
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp [sl]
          rw [← Finset.sum_div]
          have hsum_eq : ∑ j ∈ Finset.range r,
              ((a ((b * R + j + 1) * L (m + 1)) : ℝ) - (a ((b * R + j) * L (m + 1)) : ℝ)) =
              (a (b * L m + r * L (m + 1)) : ℝ) - (a (b * L m) : ℝ) := by
            refine (Finset.sum_congr rfl fun j _ => ?_).trans ht
            rw [show b * R + (j + 1) = b * R + j + 1 by ring]
          rw [hsum_eq]
          push_cast
          field_simp [ne_of_gt hL1pos]
        rw [htele, abs_mul, abs_of_pos (Nat.cast_pos.mpr (hL_pos (m + 1)))] at hr_bad
        have hLm_r : (L m : ℝ) = (R : ℝ) * (L (m + 1) : ℝ) := by exact_mod_cast hL_step m hm
        rw [hLm_r] at hr_bad
        have hL1pos : (0 : ℝ) < (L (m + 1) : ℝ) := Nat.cast_pos.mpr (hL_pos (m + 1))
        have htri : |∑ j ∈ Finset.range r, (sl (m + 1) (b * R + j) - sl m b)| ≤
            ∑ j ∈ Finset.range R, |sl (m + 1) (b * R + j) - sl m b| := by
          calc |∑ j ∈ Finset.range r, (sl (m + 1) (b * R + j) - sl m b)|
              ≤ ∑ j ∈ Finset.range r, |sl (m + 1) (b * R + j) - sl m b| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.range R, |sl (m + 1) (b * R + j) - sl m b| :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrR)
                  (fun _ _ _ => abs_nonneg _)
        rw [le_div_iff₀ hRpos]
        have hlt1 : (ε / 2 * (R : ℝ)) * (L (m + 1) : ℝ) <
            |∑ j ∈ Finset.range r, (sl (m + 1) (b * R + j) - sl m b)| * (L (m + 1) : ℝ) := by
          linarith
        have hlt2 : ε / 2 * (R : ℝ) <
            |∑ j ∈ Finset.range r, (sl (m + 1) (b * R + j) - sl m b)| :=
          lt_of_mul_lt_mul_right hlt1 (le_of_lt hL1pos)
        linarith
      have hgap := OMA.P_Erdos357_R2_H1.sqrt_jensen_gap (by omega)
        (fun j => sl (m + 1) (b * R + j))
        (fun j _ => by linarith [hsl_ge1 (m + 1) (b * R + j)])
        (by linarith) (hsl_avg m hm b)
      have hsq_le : Real.sqrt (sl m b) ≤ sl m b := by
        have h1 : (Real.sqrt (sl m b)) ^ 2 = sl m b := Real.sq_sqrt (by linarith)
        have h2 : 1 ≤ Real.sqrt (sl m b) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hsl_lo
        nlinarith [h1, h2]
      have hdenom : 8 * sl m b * Real.sqrt (sl m b) ≤ 8 * (2 * (C : ℝ)) ^ 2 := by
        have h1 : sl m b * Real.sqrt (sl m b) ≤ (2 * (C : ℝ)) * (2 * (C : ℝ)) :=
          mul_le_mul hsl_hi (hsq_le.trans hsl_hi) (Real.sqrt_nonneg _) (by positivity)
        linarith [show (2 * (C : ℝ)) * (2 * (C : ℝ)) = (2 * (C : ℝ)) ^ 2 by ring]
      have hnum : (ε / 2) ^ 2 ≤
          ((∑ j ∈ Finset.range R, |sl (m + 1) (b * R + j) - sl m b|) / (R : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hL1 2
      calc ε ^ 2 / (32 * (2 * (C : ℝ)) ^ 2)
          = (ε / 2) ^ 2 / (8 * (2 * (C : ℝ)) ^ 2) := by ring
        _ ≤ ((∑ j ∈ Finset.range R, |sl (m + 1) (b * R + j) - sl m b|) / (R : ℝ)) ^ 2 /
              (8 * (2 * (C : ℝ)) ^ 2) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ ((∑ j ∈ Finset.range R, |sl (m + 1) (b * R + j) - sl m b|) / (R : ℝ)) ^ 2 /
              (8 * sl m b * Real.sqrt (sl m b)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by
              have : 0 < Real.sqrt (sl m b) := Real.sqrt_pos.mpr (by linarith)
              positivity) hdenom
        _ ≤ Real.sqrt (sl m b) -
              (∑ j ∈ Finset.range R, Real.sqrt (sl (m + 1) (b * R + j))) / (R : ℝ) := hgap
    -- Rewrite Φ (m + 1) by grouping blocks b * R + j
    have hΦ_next : Φ (m + 1) =
        (∑ b ∈ Finset.range (R ^ m),
          (∑ j ∈ Finset.range R, Real.sqrt (sl (m + 1) (b * R + j))) / (R : ℝ)) /
            ((R ^ m : ℕ) : ℝ) := by
      dsimp [Φ]
      rw [← Finset.sum_div, div_div, mul_comm (R : ℝ), ← Nat.cast_mul, ← pow_succ]
      congr 1
      rw [pow_succ]
      -- Partition range (R^m * R) into blocks b * R + j
      have hbij : ∑ x ∈ Finset.range (R ^ m * R), Real.sqrt (sl (m + 1) x) =
          ∑ b ∈ Finset.range (R ^ m), ∑ j ∈ Finset.range R, Real.sqrt (sl (m + 1) (b * R + j)) := by
        rw [← Finset.sum_product']
        apply Finset.sum_nbij (fun x => (x / R, x % R))
        · intro x hx
          have hx' := Finset.mem_range.mp hx
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx'),
            Finset.mem_range.mpr (Nat.mod_lt x (by omega))⟩
        · intro x₁ _ x₂ _ h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          have hd1 := Nat.div_add_mod x₁ R
          have hd2 := Nat.div_add_mod x₂ R
          dsimp at h1 h2; nlinarith
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨hb, hj⟩
          have hb' := Finset.mem_range.mp hb
          have hj' := Finset.mem_range.mp hj
          refine ⟨p.1 * R + p.2, Finset.mem_range.mpr (by nlinarith), ?_⟩
          ext
          · dsimp; rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj', add_zero]
          · dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
        · intro x _
          dsimp
          rw [mul_comm, Nat.div_add_mod]
      exact hbij
    rw [hΦ_next]
    dsimp [Φ]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    have hRm_pos : (0 : ℝ) < ((R ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by positivity))
    rw [le_div_iff₀ hRm_pos]
    calc 3 * ε ^ 2 / (256 * (2 * (C : ℝ)) ^ 2) * ((R ^ m : ℕ) : ℝ)
        = (3 / 8 : ℝ) * ((R ^ m : ℕ) : ℝ) * (ε ^ 2 / (32 * (2 * (C : ℝ)) ^ 2)) := by ring
      _ ≤ (G.card : ℝ) * (ε ^ 2 / (32 * (2 * (C : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_right hG_card (by positivity)
      _ = ∑ _b ∈ G, (ε ^ 2 / (32 * (2 * (C : ℝ)) ^ 2)) := by simp
      _ ≤ ∑ b ∈ G, (Real.sqrt (sl m b) -
            (∑ j ∈ Finset.range R, Real.sqrt (sl (m + 1) (b * R + j))) / (R : ℝ)) :=
          Finset.sum_le_sum hpt_good
      _ ≤ ∑ b ∈ Finset.range (R ^ m), (Real.sqrt (sl m b) -
            (∑ j ∈ Finset.range R, Real.sqrt (sl (m + 1) (b * R + j))) / (R : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun b hb _ => hpt_nonneg b hb)
  -- Telescope Φ 0 - Φ M ≥ M * step > 2 * C ≥ Φ 0 - Φ M
  have htele_drop : (M : ℝ) * (3 * ε ^ 2 / (256 * (2 * (C : ℝ)) ^ 2)) ≤ Φ 0 - Φ M := by
    have hsum : ∑ m ∈ Finset.range M, (Φ m - Φ (m + 1)) = Φ 0 - Φ M := by
      have h := Finset.sum_range_sub' Φ M
      simpa using h
    rw [← hsum]
    calc (M : ℝ) * (3 * ε ^ 2 / (256 * (2 * (C : ℝ)) ^ 2))
        = ∑ _m ∈ Finset.range M, (3 * ε ^ 2 / (256 * (2 * (C : ℝ)) ^ 2)) := by simp
      _ ≤ ∑ m ∈ Finset.range M, (Φ m - Φ (m + 1)) :=
          Finset.sum_le_sum fun m hm => hdrop m (Finset.mem_range.mp hm)
  have hΦ0 : Φ 0 ≤ 2 * (C : ℝ) := by
    have h0 : sl 0 0 ≤ (5 / 4 : ℝ) * (C : ℝ) := by
      have := hsl_global 0 (Nat.zero_le M)
      simpa using this
    have hsq : Real.sqrt (sl 0 0) ≤ sl 0 0 := by
      have h1 : (Real.sqrt (sl 0 0)) ^ 2 = sl 0 0 := Real.sq_sqrt (by linarith [hsl_ge1 0 0])
      nlinarith [Real.sqrt_nonneg (sl 0 0), hsl_ge1 0 0]
    dsimp [Φ]
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.cast_one, div_one]
    linarith
  have hΦM : 0 ≤ Φ M := by
    dsimp [Φ]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  linarith
