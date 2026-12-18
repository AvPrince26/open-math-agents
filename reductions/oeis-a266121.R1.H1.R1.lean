import OMAReductions.R_oeis_a266121_R1
import Mathlib

open OMA.S_oeis_a266121

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a266121_R1_H1_R1

def H1 : Prop := ∀ r : ℕ, 0 < r → r = 1 → ∀ N : ℕ, ∃ k : ℕ, N < k ∧ Fibbinary (1 + k * r)
def H2 : Prop := ∀ r : ℕ, 0 < r → r ≠ 1 → ∀ N : ℕ, ∃ k : ℕ, N < k ∧ Fibbinary (1 + k * r)
theorem main : H1 → H2 → OMA.R_oeis_a266121_R1.H1 := by
  intro hA hB r
  intro h1
  by_cases h : r = 1
  · exact hA r h1 h
  · exact hB r h1 h
end OMA.R_oeis_a266121_R1_H1_R1
