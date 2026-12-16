import OMAReductions.R_Erdos699_erdos_699_R1_H2_R2_H1_R1
import Mathlib

-- Reduction Erdos699.erdos_699.R1.H2.R2.H1.R1.H1.R1
-- Split the finite cutoff disjunction into its small-height and small-size branches.

namespace OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H1_R1

private def Common (h u j : ℕ) : Prop :=
  2 ≤ h ∧ Odd u ∧ 3 * u ^ 3 < 2 ^ h ∧ 3 < j ∧ 2 * j ≤ 2 ^ h * u

def H1 : Prop := ∀ h u j : ℕ, Common h u j → h ≤ 58 →
  let n := 2 ^ h * u
  ¬ (u * (n - 1) ∣ 3 * j * (n - j) ∧
    u * (n - 1) * (n - 2) ∣ j * (j - 1) * (j - 2))

def H2 : Prop := ∀ h u j : ℕ, Common h u j → 58 < h →
  let n := 2 ^ h * u
  n ≤ 10 ^ 23 →
  ¬ (u * (n - 1) ∣ 3 * j * (n - j) ∧
    u * (n - 1) * (n - 2) ∣ j * (j - 1) * (j - 2))

theorem main : H1 → H2 →
    OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 h u j hh hu hcube
  dsimp only
  intro hdis hj hjn
  have hcom : Common h u j := ⟨hh, hu, hcube, hj, hjn⟩
  by_cases hle : h ≤ 58
  · exact h1 h u j hcom hle
  · rcases hdis with hle' | hn
    · exact absurd hle' hle
    · have hgt : 58 < h := by omega
      exact h2 h u j hcom hgt hn

end OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H1_R1
