import OMAReductions.R_Erdos699_erdos_699_R1_H2_R1_H2_R1
import Mathlib

open scoped BigOperators

-- Reduction Erdos699.erdos_699.R1.H2.R1.H2.R1.H2.R1
-- Split the fixed exponent-32 prime-counting contradiction at j = 33 versus j >= 34.

namespace OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n j : ℕ, 41426511213649 ≤ n →
    (32 < j ∧ j ≤ n/2 ∧ n ≤ j^2 ∧ j^3 < n^2 ∧ n^(32-Nat.primeCounting' 32) ≤ j^32 ∧
    3*32 < 2*j ∧ (2*n+1-32)^32 ≤ (∏ p ∈ (Finset.range 32).filter Nat.Prime, p ^ (Nat.log p n - (if p^5 ∣ (32 : ℕ) then 5 else if p^4 ∣ (32 : ℕ) then 4 else if p^3 ∣ (32 : ℕ) then 3 else if p^2 ∣ (32 : ℕ) then 2 else if p ∣ (32 : ℕ) then 1 else 0))) * (2*j+1-32)^32) →
    j = 33 →
    ∃ p a b : ℕ, p.Prime ∧ 32 ≤ p ∧ 0 < a ∧ 0 < b ∧
      n % p^a < 32 % p^a ∧ n % p^b < j % p^b

def H2 : Prop := ∀ n j : ℕ, 41426511213649 ≤ n →
    (32 < j ∧ j ≤ n/2 ∧ n ≤ j^2 ∧ j^3 < n^2 ∧ n^(32-Nat.primeCounting' 32) ≤ j^32 ∧
    3*32 < 2*j ∧ (2*n+1-32)^32 ≤ (∏ p ∈ (Finset.range 32).filter Nat.Prime, p ^ (Nat.log p n - (if p^5 ∣ (32 : ℕ) then 5 else if p^4 ∣ (32 : ℕ) then 4 else if p^3 ∣ (32 : ℕ) then 3 else if p^2 ∣ (32 : ℕ) then 2 else if p ∣ (32 : ℕ) then 1 else 0))) * (2*j+1-32)^32) →
    34 ≤ j →
    ∃ p a b : ℕ, p.Prime ∧ 32 ≤ p ∧ 0 < a ∧ 0 < b ∧
      n % p^a < 32 % p^a ∧ n % p^b < j % p^b

theorem main : H1 → H2 →
    OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n j hn hcond
  by_cases hj33 : j = 33
  · exact h1 n j hn hcond hj33
  · have h34 : 34 ≤ j := by
      have := hcond.1
      omega
    exact h2 n j hn hcond h34

end OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H2_R1
