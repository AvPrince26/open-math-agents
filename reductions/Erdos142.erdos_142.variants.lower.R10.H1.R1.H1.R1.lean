import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R1
import Mathlib

open Asymptotics Erdos142 Filter Real
open scoped Classical Topology

/-! Split at the least admissible value. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H1_R1

def H1 : Prop := ∀ N : ℕ, 1 ≤ N → N = 1 → ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N + 2
def H2 : Prop := ∀ N : ℕ, 1 ≤ N → N ≠ 1 → ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N + 2
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1.H1 := by
  intro hA hB N
  intro h1
  by_cases h : N = 1
  · exact hA N h1 h
  · exact hB N h1 h
end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H1_R1
