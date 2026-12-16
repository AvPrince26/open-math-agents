import OMAReductions.R_Erdos699_erdos_699_R1_H2_R1_H2_R2
import Mathlib

open scoped BigOperators

-- Reduction Erdos699.erdos_699.R1.H2.R1.H2.R2.H1.R1
-- Split the defective-index contradiction at i = 4 versus i >= 5.

namespace OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R2_H1_R1

def H1 : Prop := ∀ n i j : ℕ, 4 ≤ i → i = 4 → i ≤ 26 → j ≤ n / 2 → n ≤ j ^ 2 →
    j ^ 3 < n ^ 2 → n ^ (i - Nat.primeCounting' i) ≤ j ^ i →
    3 * i < 2 * j →
    (∀ u < i, ∀ p ∈ (n - u).primeFactors, i ≤ p →
      let q := p ^ (n - u).factorization p
      i < q → j % q + (n - j) % q = u ∧ ¬ p ∣ (n / q).choose (j / q)) →
    False

def H2 : Prop := ∀ n i j : ℕ, 4 ≤ i → 5 ≤ i → i ≤ 26 → j ≤ n / 2 → n ≤ j ^ 2 →
    j ^ 3 < n ^ 2 → n ^ (i - Nat.primeCounting' i) ≤ j ^ i →
    3 * i < 2 * j →
    (∀ u < i, ∀ p ∈ (n - u).primeFactors, i ≤ p →
      let q := p ^ (n - u).factorization p
      i < q → j % q + (n - j) % q = u ∧ ¬ p ∣ (n / q).choose (j / q)) →
    False

theorem main : H1 → H2 →
    OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 n i j hi hi26 hjn hsq hfar hle h3ij hdig
  by_cases h4 : i = 4
  · exact h1 n i j hi h4 hi26 hjn hsq hfar hle h3ij hdig
  · have h5 : 5 ≤ i := by omega
    exact h2 n i j hi h5 hi26 hjn hsq hfar hle h3ij hdig

end OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R2_H1_R1
