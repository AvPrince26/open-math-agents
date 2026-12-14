import OMAReductions.R_Erdos942_erdos_942_R3

/-!
# Integer-Exponent (`Real.rpow`-Free) and Interval-Parity Split for `Erdos942.erdos_942.R3.H1`

Eliminates the real exponent `C : ℝ` and `Real.rpow` in `OMA.R_Erdos942_erdos_942_R3.H1` in favor
of natural-number powers `(Real.log n) ^ k` using monotonicity on `1 ≤ Real.log n` and combines
separate exponents via `max k₁ k₂` across the parity of `n`:
- `H1`: even-endpoint intervals `[n², (n+1)²)` (`Even n`);
- `H2`: odd-endpoint intervals `[n², (n+1)²)` (`Odd n`).
-/

namespace OMA.R_Erdos942_erdos_942_R3_H1_R1

open Erdos942 Filter

/-- Polylogarithmic upper bound with natural exponent on even-endpoint intervals (`Even n`). -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, Even n → (erdos_942.h n : ℝ) ≤ (Real.log n) ^ k

/-- Polylogarithmic upper bound with natural exponent on odd-endpoint intervals (`Odd n`). -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, Odd n → (erdos_942.h n : ℝ) ≤ (Real.log n) ^ k

theorem main : H1 → H2 → OMA.R_Erdos942_erdos_942_R3.H1 := by
  rintro ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
  refine ⟨((max k₁ k₂ : ℕ) : ℝ), ?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [h₁, h₂, hlog] with n hn1 hn2 h1
  rw [Real.rpow_natCast]
  rcases Nat.even_or_odd n with hev | hodd
  · exact le_trans (hn1 hev) (pow_le_pow_right₀ h1 (le_max_left k₁ k₂))
  · exact le_trans (hn2 hodd) (pow_le_pow_right₀ h1 (le_max_right k₁ k₂))

end OMA.R_Erdos942_erdos_942_R3_H1_R1
