import OMAReductions.R_Erdos699_erdos_699_R2_H2_R1
import Mathlib

-- Reduction Erdos699.erdos_699.R2.H2.R1.H4.R1
-- Split the (not divisible by three) neighbor case at three versus at least four prime factors of n/2 - 1.

namespace OMA.R_Erdos699_erdos_699_R2_H2_R1_H4_R1

def H1 : Prop := ∀ n j : ℕ, 4 ≤ j → j ≤ n / 2 →
  2 < (n / 2 - 1).primeFactors.card →
  (n / 2 - 1).primeFactors.card = 3 →
  ¬ 3 ∣ n.choose 3 →
  ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)

def H2 : Prop := ∀ n j : ℕ, 4 ≤ j → j ≤ n / 2 →
  2 < (n / 2 - 1).primeFactors.card →
  4 ≤ (n / 2 - 1).primeFactors.card →
  ¬ 3 ∣ n.choose 3 →
  ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R2_H2_R1.H4 := by
  intro h1 h2 n j hj hjn hcard hcond
  by_cases h3 : (n / 2 - 1).primeFactors.card = 3
  · exact h1 n j hj hjn hcard h3 hcond
  · have h4 : 4 ≤ (n / 2 - 1).primeFactors.card := by omega
    exact h2 n j hj hjn hcard h4 hcond

end OMA.R_Erdos699_erdos_699_R2_H2_R1_H4_R1
