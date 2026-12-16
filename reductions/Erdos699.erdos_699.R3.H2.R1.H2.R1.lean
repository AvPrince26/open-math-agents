import OMAReductions.R_Erdos699_erdos_699_R3_H2_R1
import Mathlib

-- Reduction Erdos699.erdos_699.R3.H2.R1.H2.R1
-- Split the prime-counting upper bound at x = 2 versus x >= 2.

namespace OMA.R_Erdos699_erdos_699_R3_H2_R1_H2_R1

def H1 : Prop := ∀ x : ℝ, 1 < x → x < 2 →
  (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x / Real.log x * (1 + 1.2762 / Real.log x)

def H2 : Prop := ∀ x : ℝ, 2 ≤ x →
  (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x / Real.log x * (1 + 1.2762 / Real.log x)

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R3_H2_R1.H2 := by
  intro h1 h2 x hx
  by_cases hlt : x < 2
  · exact h1 x hx hlt
  · have hge : 2 ≤ x := by linarith
    exact h2 x hge

end OMA.R_Erdos699_erdos_699_R3_H2_R1_H2_R1
