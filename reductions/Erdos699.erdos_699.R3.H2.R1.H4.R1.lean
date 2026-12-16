import OMAReductions.R_Erdos699_erdos_699_R3_H2_R1
import Mathlib

-- Reduction Erdos699.erdos_699.R3.H2.R1.H4.R1
-- Split the logarithmic window leaf at index 111 versus index at least 112.

namespace OMA.R_Erdos699_erdos_699_R3_H2_R1_H4_R1

def H1 : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → 4 * i < j → j ≤ n / 2 →
    (i : ℝ) * max 6 (Real.log i ^ 2) < j →
    i ≤ 111 →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

def H2 : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → 4 * i < j → j ≤ n / 2 →
    (i : ℝ) * max 6 (Real.log i ^ 2) < j →
    112 ≤ i →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

theorem main : H1 → H2 →
    OMA.R_Erdos699_erdos_699_R3_H2_R1.H4 := by
  intro h1 h2 n i j hi hij hjn hlog
  by_cases hle : i ≤ 111
  · exact h1 n i j hi hij hjn hlog hle
  · have hge : 112 ≤ i := by omega
    exact h2 n i j hi hij hjn hlog hge

end OMA.R_Erdos699_erdos_699_R3_H2_R1_H4_R1
