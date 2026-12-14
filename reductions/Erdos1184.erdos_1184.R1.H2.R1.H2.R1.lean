import OMAReductions.R_Erdos1184_erdos_1184_R1_H2_R1

/-!
# Unconditional `M ≤ 1` Discharge, Dyadic Range/Precision Reduction, and Quadratic vs. Higher-Power Split for `Erdos1184.erdos_1184.R1.H2.R1.H2`

Unconditionally proves:
1. **`M ≤ 1` vacuous discharge**: for `k ≥ 1`, no `n` satisfies `k < n ≤ k ^ M ≤ k`.
2. **Monotonicity in `M` and `b`**: for `k ≥ 1`, `M ≤ 2 ^ M` gives `k ^ M ≤ k ^ (2 ^ M)`, and
   `b ≤ 2 ^ b` gives `1 / (2 ^ b : ℝ) ≤ 1 / (b : ℝ)`.

Splits the sole remaining open leaf `OMA.R_Erdos1184_erdos_1184_R1_H2_R1.H2` cleanly into:
- `H1`: quadratic range `k < n ≤ k ^ 2` (`M = 2`, dyadic precisions `1 / 2 ^ s`);
- `H2`: higher dyadic ranges `k < n ≤ k ^ (2 ^ r)` (`2 ≤ r`, dyadic precisions `1 / 2 ^ s`).
-/

namespace OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R1

open Filter

/-- Quadratic range (`M = 2`) at dyadic precisions `1 / 2 ^ s`. -/
def H1 : Prop :=
  ∀ ρ : ℝ → ℝ, Erdos1184.IsDickman ρ → ∀ s : ℕ,
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k < n → n ≤ k ^ 2 →
      |(Erdos1184.f n k : ℝ) / k - (1 - ρ (Real.log (n : ℝ) / Real.log (k : ℝ)))| ≤
        1 / ((2 ^ s : ℕ) : ℝ)

/-- Higher dyadic polynomial ranges (`M = 2 ^ r`, `2 ≤ r`) at dyadic precisions `1 / 2 ^ s`. -/
def H2 : Prop :=
  ∀ ρ : ℝ → ℝ, Erdos1184.IsDickman ρ → ∀ r s : ℕ, 2 ≤ r →
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k < n → n ≤ k ^ (2 ^ r) →
      |(Erdos1184.f n k : ℝ) / k - (1 - ρ (Real.log (n : ℝ) / Real.log (k : ℝ)))| ≤
        1 / ((2 ^ s : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1184_erdos_1184_R1_H2_R1.H2 := by
  intro hquad hdyad ρ hρ M b hb
  by_cases hM1 : M ≤ 1
  · filter_upwards [eventually_ge_atTop 1] with k hk n hkn hnle
    have hpow : k ^ M ≤ k := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hM1 with rfl | rfl
      · simpa using hk
      · simp
    omega
  · have hb_le : (b : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    have hinv : 1 / ((2 ^ b : ℕ) : ℝ) ≤ 1 / (b : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hb) hb_le
    by_cases hM2 : M = 2
    · subst hM2
      filter_upwards [hquad ρ hρ b] with k hk n hkn hnle
      exact le_trans (hk n hkn hnle) hinv
    · have hM_le : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
      filter_upwards [hdyad ρ hρ M b (by omega), eventually_ge_atTop 1] with k hk hk1 n hkn hnle
      have hpow : k ^ M ≤ k ^ (2 ^ M) := Nat.pow_le_pow_right hk1 hM_le
      exact le_trans (hk n hkn (le_trans hnle hpow)) hinv

end OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R1
