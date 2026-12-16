import OMAReductions.R_Erdos699_erdos_699_R3_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos699.erdos_699.R3.H1.R1.H2.R1.H2.R1
-- Split the Chebyshev lower and upper bound conjunction.

namespace OMA.R_Erdos699_erdos_699_R3_H1_R1_H2_R1_H2_R1

def H1 : Prop := ∀ N : ℕ,
  (476721 : ℝ) / 500000 * N - 704 * Real.sqrt N ≤
    ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n

def H2 : Prop := ∀ N : ℕ,
  ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n ≤
    (32603 : ℝ) / 31250 * N + 995 * Real.sqrt N

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_Erdos699_erdos_699_R3_H1_R1_H2_R1_H2_R1
