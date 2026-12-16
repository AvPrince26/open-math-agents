import OMAReductions.R_Erdos699_erdos_699_R3_H2_R1
import Mathlib

-- Reduction Erdos699.erdos_699.R3.H2.R1.H3.R1
-- Split the finite-bound conjunction into its prime-chain and bounded-band parts.

namespace OMA.R_Erdos699_erdos_699_R3_H2_R1_H3_R1

def H1 : Prop :=
  ∀ x : ℕ, 2 ≤ x → x < 396738 →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 112

def H2 : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → i ≤ 111 → i < j → j ≤ n / 2 →
    (j : ℝ) ≤ i * max 6 (Real.log i ^ 2) →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

theorem main : H1 → H2 →
    OMA.R_Erdos699_erdos_699_R3_H2_R1.H3 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_Erdos699_erdos_699_R3_H2_R1_H3_R1
