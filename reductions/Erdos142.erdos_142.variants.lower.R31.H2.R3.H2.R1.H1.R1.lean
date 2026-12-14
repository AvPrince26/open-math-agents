import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1
import Mathlib

open Erdos142 Filter
open scoped Topology

/-! Split at the least admissible value. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1_H1_R1

def H1 : Prop := ∀ k : ℕ, 3 ≤ k → k = 3 → ∀ j : ℕ, r k (2 ^ (j + 1)) ≤ 2 * r k (2 ^ j)
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → k ≠ 3 → ∀ j : ℕ, r k (2 ^ (j + 1)) ≤ 2 * r k (2 ^ j)
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1.H1 := by
  intro hA hB k
  intro h1
  by_cases h : k = 3
  · exact hA k h1 h
  · exact hB k h1 h
end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1_H1_R1
