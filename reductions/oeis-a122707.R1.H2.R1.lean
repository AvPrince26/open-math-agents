import OMAReductions.R_oeis_a122707_R1
import Mathlib

open OMA.S_oeis_a122707

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a122707_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 16 < n → n = 17 → ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ n * p
def H2 : Prop := ∀ n : ℕ, 16 < n → n ≠ 17 → ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ n * p
theorem main : H1 → H2 → OMA.R_oeis_a122707_R1.H2 := by
  intro hA hB n
  intro h1
  by_cases h : n = 17
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_oeis_a122707_R1_H2_R1
