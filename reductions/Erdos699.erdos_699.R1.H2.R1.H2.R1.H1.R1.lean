import OMAReductions.R_Erdos699_erdos_699_R1_H2_R1_H2_R1
import Mathlib

open scoped BigOperators

-- Reduction Erdos699.erdos_699.R1.H2.R1.H2.R1.H1.R1
-- Split the finite-index prime-counting contradiction at i = 4 versus i >= 5.

namespace OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop := ∀ n i j : ℕ, 4 ≤ i → i = 4 → i ≤ 26 →
    (i < j ∧ j ≤ n/2 ∧ n ≤ j^2 ∧ j^3 < n^2 ∧ n^(i-Nat.primeCounting' i) ≤ j^i ∧
    3*i < 2*j ∧ (2*n+1-i)^i ≤ (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ (Nat.log p n - (if p^5 ∣ i then 5 else if p^4 ∣ i then 4 else if p^3 ∣ i then 3 else if p^2 ∣ i then 2 else if p ∣ i then 1 else 0))) * (2*j+1-i)^i ∧
    (i=23 → 2476099 ≤ n) ∧ (i=26 → 6131066257801 ≤ n)) →
    ∃ p a b : ℕ, p.Prime ∧ i ≤ p ∧ 0 < a ∧ 0 < b ∧
      n % p^a < i % p^a ∧ n % p^b < j % p^b

def H2 : Prop := ∀ n i j : ℕ, 4 ≤ i → 5 ≤ i → i ≤ 26 →
    (i < j ∧ j ≤ n/2 ∧ n ≤ j^2 ∧ j^3 < n^2 ∧ n^(i-Nat.primeCounting' i) ≤ j^i ∧
    3*i < 2*j ∧ (2*n+1-i)^i ≤ (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ (Nat.log p n - (if p^5 ∣ i then 5 else if p^4 ∣ i then 4 else if p^3 ∣ i then 3 else if p^2 ∣ i then 2 else if p ∣ i then 1 else 0))) * (2*j+1-i)^i ∧
    (i=23 → 2476099 ≤ n) ∧ (i=26 → 6131066257801 ≤ n)) →
    ∃ p a b : ℕ, p.Prime ∧ i ≤ p ∧ 0 < a ∧ 0 < b ∧
      n % p^a < i % p^a ∧ n % p^b < j % p^b

theorem main : H1 → H2 →
    OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n i j hi hi26 hcond
  by_cases h4 : i = 4
  · exact h1 n i j hi h4 hi26 hcond
  · have h5 : 5 ≤ i := by omega
    exact h2 n i j hi h5 hi26 hcond

end OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1
