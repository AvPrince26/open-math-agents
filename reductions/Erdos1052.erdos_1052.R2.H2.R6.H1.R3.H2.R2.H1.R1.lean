import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H2_R2
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H2_R2_H1_R1

def H1 : Prop := ∀ a : ℕ, 5 ≤ a → a = 5 → ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ a + 1 ∧ a ∣ q - 1
def H2 : Prop := ∀ a : ℕ, 5 ≤ a → a ≠ 5 → ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ a + 1 ∧ a ∣ q - 1
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H2_R2.H1 := by
  intro hA hB a
  intro h1
  by_cases h : a = 5
  · exact hA a h1 h
  · exact hB a h1 h
end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H2_R2_H1_R1
