import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R3

namespace OMA.R_Erdos10_erdos_10_variants_gallagher_R3_H1_R1

open Finset Filter
noncomputable section

-- Gallagher's Lemma 13, upper bound only. This counts all ordered pairs
-- of representations with the same sum, including even sums.
def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∑ n ∈ range (N + 1), ((((range (n + 1) ×ˢ Fintype.piFinset (fun _ : Fin k => Icc 1 (Nat.log 2 N))).filter
    (fun x => x.1.Prime ∧ n = x.1 + ∑ i : Fin k, 2 ^ (x.2 i))).card : ℝ)) ^ 2 ≤
      ((((range (N + 1)).filter Odd)).card : ℝ) * (2 * (Nat.log 2 N : ℝ) ^ k / Real.log (N : ℝ)) ^ 2 + C * (Real.log (2 * (k : ℝ)) ^ 2 / (k : ℝ)) * ((N : ℝ) * (Nat.log 2 N : ℝ) ^ (2 * k - 2))

-- First moment lower bound. For fixed k one can restrict all powers to
-- at most N / log N and count odd primes up to N - k N / log N by PNT.
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ((((range (N + 1)).filter Odd)).card : ℝ) * (2 * (Nat.log 2 N : ℝ) ^ k / Real.log (N : ℝ)) - ε * N * (Nat.log 2 N : ℝ) ^ (k - 1) ≤
      ∑ n ∈ ((range (N + 1)).filter Odd), ((((range (n + 1) ×ˢ Fintype.piFinset (fun _ : Fin k => Icc 1 (Nat.log 2 N))).filter
    (fun x => x.1.Prime ∧ n = x.1 + ∑ i : Fin k, 2 ^ (x.2 i))).card : ℝ))

-- Elementary change of base using 2 ^ (Nat.log 2 N) ≤ N.
def H3 : Prop :=
  ∀ᶠ N : ℕ in atTop, (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos10_erdos_10_variants_gallagher_R3.H1 := by
  rintro ⟨C, hC, hsecond⟩ hfirst hlog
  let oddSet (N : ℕ) := (range (N + 1)).filter Odd
  let reps (k N n : ℕ) : ℝ :=
    (((range (n + 1) ×ˢ Fintype.piFinset (fun _ : Fin k => Icc 1 (Nat.log 2 N))).filter
      (fun x => x.1.Prime ∧ n = x.1 + ∑ i : Fin k, 2 ^ (x.2 i))).card : ℝ)
  let mean (k N : ℕ) : ℝ := 2 * (Nat.log 2 N : ℝ) ^ k / Real.log (N : ℝ)
  let weight (k : ℕ) : ℝ := Real.log (2 * (k : ℝ)) ^ 2 / (k : ℝ)
  let scale (k N : ℕ) : ℝ := (N : ℝ) * (Nat.log 2 N : ℝ) ^ (2 * k - 2)
  refine ⟨C + 8, by positivity, ?_⟩
  intro k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hw : 0 < weight k := by
    unfold weight
    have := Real.log_pos (show 1 < 2 * (k : ℝ) by linarith)
    positivity
  apply eventually_atTop.1
  filter_upwards [hsecond k hk, hfirst k hk (weight k) hw, hlog, eventually_ge_atTop 2]
    with N h2 h1 hl hN
  change ∑ n ∈ range (N + 1), reps k N n ^ 2 ≤
    ((oddSet N).card : ℝ) * mean k N ^ 2 + C * weight k * scale k N at h2
  change ((oddSet N).card : ℝ) * mean k N - weight k * N * (Nat.log 2 N : ℝ) ^ (k - 1) ≤
    ∑ n ∈ oddSet N, reps k N n at h1
  have hp := Real.log_pos (show 1 < (N : ℝ) by exact_mod_cast (show 1 < N by omega))
  let t := (Nat.log 2 N : ℝ) ^ (k - 1)
  have ht : 0 ≤ t := by unfold t; positivity
  have hm : 0 ≤ mean k N := by unfold mean; positivity
  have hu : mean k N ≤ 4 * t := by
    unfold mean
    apply (div_le_iff₀ hp).2
    rw [show (Nat.log 2 N : ℝ) ^ k = t * Nat.log 2 N by
      unfold t; rw [← pow_succ, Nat.sub_add_cancel hk]]
    nlinarith [mul_le_mul_of_nonneg_left hl ht]
  have hs : scale k N = N * t ^ 2 := by
    unfold scale t
    rw [← pow_mul, show (k - 1) * 2 = 2 * k - 2 by omega]
  have hb := (sum_le_sum_of_subset_of_nonneg
    (show oddSet N ⊆ range (N + 1) from filter_subset _ _)
    (f := fun n => reps k N n ^ 2) (by intros; positivity)).trans h2
  have he := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ weight k * N * t by positivity)
  have hf := mul_le_mul_of_nonneg_left h1 hm
  change ∑ n ∈ oddSet N, (reps k N n - mean k N) ^ 2 ≤ _
  rw [show (C + 8) * Real.log (2 * (k : ℝ)) ^ 2 / k * N *
      (Nat.log 2 N : ℝ) ^ (2 * k - 2) = (C + 8) * weight k * scale k N by
        unfold weight scale; ring]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, nsmul_eq_mul]
  rw [hs] at hb ⊢
  change mean k N * (_ - weight k * N * t) ≤ _ at hf
  linarith only [hb, he, hf]

end
end OMA.R_Erdos10_erdos_10_variants_gallagher_R3_H1_R1
