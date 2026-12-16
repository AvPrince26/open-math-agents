import OMAReductions.R_Erdos699_erdos_699_R2_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos699.erdos_699.R2.H2.R1.H2.R1.H2.R1
-- Split the second composite-neighbor contradiction branch at a = 2 versus a >= 3.

namespace OMA.R_Erdos699_erdos_699_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a A B C t : ℕ,
    let D := 2 ^ a
    let j := A * t
    2 ≤ a → ¬ 2 ∣ A → ¬ 3 ∣ A → ¬ 2 ∣ B → ¬ 3 ∣ B →
    ¬ 2 ∣ C → ¬ 3 ∣ C → C.primeFactors.card = 2 →
    D * A = 2 * C + 2 → D * A = 3 * B + 1 →
    4 ≤ j → j < C → 2 ≤ t → 2 * t < D →
    4 * B < D * D → B ∣ t * (D - t) →
    C ∣ j * (j - 1) * (j - 2) →
    ¬ (C ∣ j ∨ C ∣ j - 1 ∨ C ∣ j - 2) →
    a = 2 → False

def H2 : Prop :=
  ∀ a A B C t : ℕ,
    let D := 2 ^ a
    let j := A * t
    2 ≤ a → ¬ 2 ∣ A → ¬ 3 ∣ A → ¬ 2 ∣ B → ¬ 3 ∣ B →
    ¬ 2 ∣ C → ¬ 3 ∣ C → C.primeFactors.card = 2 →
    D * A = 2 * C + 2 → D * A = 3 * B + 1 →
    4 ≤ j → j < C → 2 ≤ t → 2 * t < D →
    4 * B < D * D → B ∣ t * (D - t) →
    C ∣ j * (j - 1) * (j - 2) →
    ¬ (C ∣ j ∨ C ∣ j - 1 ∨ C ∣ j - 2) →
    3 ≤ a → False

theorem main : H1 → H2 →
    OMA.R_Erdos699_erdos_699_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 a A B C t
  dsimp only
  intro h2a hn2A hn3A hn2B hn3B hn2C hn3C hcard hDA hDB hj4 hjC ht2 ht2D
    hineq hdvd hdiv hnot
  by_cases ha2 : a = 2
  · exact h1 a A B C t h2a hn2A hn3A hn2B hn3B hn2C hn3C hcard hDA hDB
      hj4 hjC ht2 ht2D hineq hdvd hdiv hnot ha2
  · have ha3 : 3 ≤ a := by omega
    exact h2 a A B C t h2a hn2A hn3A hn2B hn3B hn2C hn3C hcard hDA hDB
      hj4 hjC ht2 ht2D hineq hdvd hdiv hnot ha3

end OMA.R_Erdos699_erdos_699_R2_H2_R1_H2_R1_H2_R1
