import OMAReductions.R_Erdos699_erdos_szekeres_strengthening_R1
import Mathlib

open Filter Finset

-- Reduction Erdos699.erdos_szekeres_strengthening.R1.H1.R1
-- Split the fixed lower-index prime-gap step at i = 2 versus i >= 3.

namespace OMA.R_Erdos699_erdos_szekeres_strengthening_R1_H1_R1

def H1 : Prop := ∀ i : ℕ, 2 ≤ i → i = 2 → ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, i < j → j ≤ n/2 → n ≤ j^3 →
    n^i ≤ n^(Nat.primeCounting i)*j^i →
    Nat.primesLE n = Nat.primesLE (n-i) →
    ∃ p a b : ℕ, p.Prime ∧ i < p ∧ 0 < a ∧ 0 < b ∧
      n % p^a < i % p^a ∧ n % p^b < j % p^b

def H2 : Prop := ∀ i : ℕ, 2 ≤ i → 3 ≤ i → ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, i < j → j ≤ n/2 → n ≤ j^3 →
    n^i ≤ n^(Nat.primeCounting i)*j^i →
    Nat.primesLE n = Nat.primesLE (n-i) →
    ∃ p a b : ℕ, p.Prime ∧ i < p ∧ 0 < a ∧ 0 < b ∧
      n % p^a < i % p^a ∧ n % p^b < j % p^b

theorem main : H1 → H2 →
    OMA.R_Erdos699_erdos_szekeres_strengthening_R1.H1 := by
  intro h1 h2 i hi
  by_cases hi2 : i = 2
  · exact h1 i hi hi2
  · have hi3 : 3 ≤ i := by omega
    exact h2 i hi hi3

end OMA.R_Erdos699_erdos_szekeres_strengthening_R1_H1_R1
