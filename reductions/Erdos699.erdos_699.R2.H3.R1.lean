import OMAReductions.R_Erdos699_erdos_699_R2
import Mathlib

-- Reduction Erdos699.erdos_699.R2.H3.R1
-- Split the remaining lower-index range at i = 4 versus i >= 5.

namespace OMA.R_Erdos699_erdos_699_R2_H3_R1

def H1 : Prop :=
  ∀ n i j : ℕ, 4 ≤ i → i < j → j ≤ n / 2 → i = 4 →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

def H2 : Prop :=
  ∀ n i j : ℕ, 4 ≤ i → i < j → j ≤ n / 2 → 5 ≤ i →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R2.H3 := by
  intro h1 h2 n i j hi hij hjn
  by_cases h4 : i = 4
  · exact h1 n i j hi hij hjn h4
  · have h5 : 5 ≤ i := by omega
    exact h2 n i j hi hij hjn h5

end OMA.R_Erdos699_erdos_699_R2_H3_R1
