import OMAReductions.R_Erdos699_erdos_699_R3_H2_R1
import Mathlib

-- Reduction Erdos699.erdos_699.R3.H2.R1.H1.R1
-- Split the Dusart prime-gap bound at x = 500000.

namespace OMA.R_Erdos699_erdos_699_R3_H2_R1_H1_R1

def H1 : Prop := ∀ x : ℝ, 396738 ≤ x → x < 500000 →
  ∃ p : ℕ, p.Prime ∧ x < p ∧
    (p : ℝ) ≤ x * (1 + 1 / (25 * (Real.log x) ^ 2))

def H2 : Prop := ∀ x : ℝ, 500000 ≤ x →
  ∃ p : ℕ, p.Prime ∧ x < p ∧
    (p : ℝ) ≤ x * (1 + 1 / (25 * (Real.log x) ^ 2))

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R3_H2_R1.H1 := by
  intro h1 h2 x hx
  by_cases hlt : x < 500000
  · exact h1 x hx hlt
  · have hge : 500000 ≤ x := by linarith
    exact h2 x hge

end OMA.R_Erdos699_erdos_699_R3_H2_R1_H1_R1
