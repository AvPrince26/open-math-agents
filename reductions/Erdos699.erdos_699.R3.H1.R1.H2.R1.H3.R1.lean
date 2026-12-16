import OMAReductions.R_Erdos699_erdos_699_R3_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos699.erdos_699.R3.H1.R1.H2.R1.H3.R1
-- Decompose the implication conclusion into lower and upper bound components.

namespace OMA.R_Erdos699_erdos_699_R3_H1_R1_H2_R1_H3_R1

def H1 : Prop := ((∀ N : ℕ, (476721 : ℝ) / 500000 * N - 704 * Real.sqrt N ≤ ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n) ∧
      (∀ N : ℕ, ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n ≤ (32603 : ℝ) / 31250 * N + 995 * Real.sqrt N)) → ∀ N : ℕ, (956797 : ℝ) / 1000000 * N - 2057 * Real.sqrt N ≤ ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n

def H2 : Prop := ((∀ N : ℕ, (476721 : ℝ) / 500000 * N - 704 * Real.sqrt N ≤ ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n) ∧
      (∀ N : ℕ, ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n ≤ (32603 : ℝ) / 31250 * N + 995 * Real.sqrt N)) → ∀ N : ℕ, ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n ≤ (130333 : ℝ) / 125000 * N + 2804 * Real.sqrt N

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R3_H1_R1_H2_R1.H3 := by
  intro h1 h2 hpre
  exact ⟨h1 hpre, h2 hpre⟩

end OMA.R_Erdos699_erdos_699_R3_H1_R1_H2_R1_H3_R1
