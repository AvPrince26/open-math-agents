import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2_H2_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2_H2_R1_H1_R1

def H1 : Prop := ∀ a : ℕ, 3 < a → a = 4 → ∃ r : ℕ, r.Prime ∧ r ∣ 2 ^ a + 1 ∧ a ∣ r - 1
def H2 : Prop := ∀ a : ℕ, 3 < a → a ≠ 4 → ∃ r : ℕ, r.Prime ∧ r ∣ 2 ^ a + 1 ∧ a ∣ r - 1
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2_H2_R1.H1 := by
  intro hA hB a
  intro h1
  by_cases h : a = 4
  · exact hA a h1 h
  · exact hB a h1 h
end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2_H2_R1_H1_R1
