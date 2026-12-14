import OMAReductions.R_Erdos1074_erdos_1074_parts_iii_R1

/-!
# Dyadic Precision Reduction (`K = 1` vs. `K = 2^r`) for `Erdos1074.erdos_1074.parts.iii.R1.H2`

Uses monotonicity `1 / (2 ^ K : ℝ) ≤ 1 / (K : ℝ)` for every `K ≥ 2` to reduce the reciprocal-precision
Cauchy criterion `OMA.R_Erdos1074_erdos_1074_parts_iii_R1.H2` cleanly into:
- `H1`: coarse precision `K = 1` (oscillation at most `1`);
- `H2`: dyadic precisions `K = 2 ^ r` (`1 ≤ r`, oscillation at most `1 / 2 ^ r`).
-/

namespace OMA.R_Erdos1074_erdos_1074_parts_iii_R1_H2_R1

open scoped Classical

/-- Coarse Cauchy oscillation bound (`K = 1`). -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
    |(((Finset.range m).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) /
        (((Finset.range m).filter Nat.Prime).card : ℝ) -
      (((Finset.range n).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) /
        (((Finset.range n).filter Nat.Prime).card : ℝ)| ≤ 1

/-- Dyadic-precision Cauchy oscillation bounds (`K = 2 ^ r`, `1 ≤ r`). -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
    |(((Finset.range m).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) /
        (((Finset.range m).filter Nat.Prime).card : ℝ) -
      (((Finset.range n).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) /
        (((Finset.range n).filter Nat.Prime).card : ℝ)| ≤ 1 / ((2 ^ r : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1074_erdos_1074_parts_iii_R1.H2 := by
  intro h1 hdyad K hK
  by_cases hK1 : K = 1
  · subst hK1
    obtain ⟨N, hN⟩ := h1
    refine ⟨N, fun m n hm hn => ?_⟩
    simpa only [Nat.cast_one, div_one] using hN m n hm hn
  · obtain ⟨N, hN⟩ := hdyad K (by omega)
    have hK_le : (K : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    have hinv : 1 / ((2 ^ K : ℕ) : ℝ) ≤ 1 / (K : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < K)) hK_le
    exact ⟨N, fun m n hm hn => le_trans (hN m n hm hn) hinv⟩

end OMA.R_Erdos1074_erdos_1074_parts_iii_R1_H2_R1
