import OMAReductions.R_Erdos699_erdos_699_R3_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos699.erdos_699.R3.H1.R1.H2.R1.H1.R1
-- Split the explicit prime-gap leaf at N = 396738 into a finite range and an asymptotic range.

namespace OMA.R_Erdos699_erdos_699_R3_H1_R1_H2_R1_H1_R1

def H1 : Prop := ∀ N : ℕ, 8000 ≤ N → N < 396738 →
  ∃ p : ℕ, p.Prime ∧ N < p ∧ 11 * p ≤ 12 * N

def H2 : Prop := ∀ N : ℕ, 396738 ≤ N → N < 17592186044416 →
  ∃ p : ℕ, p.Prime ∧ N < p ∧ 11 * p ≤ 12 * N

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 N h8000 hN
  by_cases hsmall : N < 396738
  · exact h1 N h8000 hsmall
  · have hge : 396738 ≤ N := by omega
    exact h2 N hge hN

end OMA.R_Erdos699_erdos_699_R3_H1_R1_H2_R1_H1_R1
