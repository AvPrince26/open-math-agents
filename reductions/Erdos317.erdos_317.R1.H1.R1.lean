import OMAReductions.R_Erdos317_erdos_317_R1
import Mathlib

open scoped BigOperators

-- Reduction Erdos317.erdos_317.R1.H1.R1
-- Split the lcm-plateau critical-magnitude construction by parity of n.

namespace OMA.R_Erdos317_erdos_317_R1_H1_R1

def H1 : Prop := ∃ C N : ℕ, ∀ n ≥ N, Even n →
    let L := Nat.lcmUpto n
    let B := Nat.lcmUpto n.sqrt
    let P := L / B
    let Q := fun p : ℕ => p ^ P.factorization p
    ∃ a : ℕ, 0 < a ∧ a ≤ L ∧ 2^n * a ≤ C * L ∧
      ∀ p ∈ P.primeFactors, ∃ d : Fin n → ℤ,
        (∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1) ∧
        (∀ i, d i ≠ 0 → ¬(i.val+1) ∣ B ∧ ¬Q p ∣ L/(i.val+1) ∧
          ∀ q ∈ P.primeFactors, q ≠ p → Q q ∣ L/(i.val+1)) ∧
        (Q p : ℤ) ∣ (a : ℤ) - ∑ i, d i * (L/(i.val+1) : ℕ)

def H2 : Prop := ∃ C N : ℕ, ∀ n ≥ N, Odd n →
    let L := Nat.lcmUpto n
    let B := Nat.lcmUpto n.sqrt
    let P := L / B
    let Q := fun p : ℕ => p ^ P.factorization p
    ∃ a : ℕ, 0 < a ∧ a ≤ L ∧ 2^n * a ≤ C * L ∧
      ∀ p ∈ P.primeFactors, ∃ d : Fin n → ℤ,
        (∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1) ∧
        (∀ i, d i ≠ 0 → ¬(i.val+1) ∣ B ∧ ¬Q p ∣ L/(i.val+1) ∧
          ∀ q ∈ P.primeFactors, q ≠ p → Q q ∣ L/(i.val+1)) ∧
        (Q p : ℤ) ∣ (a : ℤ) - ∑ i, d i * (L/(i.val+1) : ℕ)

theorem main : H1 → H2 → OMA.R_Erdos317_erdos_317_R1.H1 := by
  intro h1 h2
  obtain ⟨C1, N1, h1⟩ := h1
  obtain ⟨C2, N2, h2⟩ := h2
  refine ⟨max C1 C2, max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
  by_cases he : Even n
  · dsimp only
    obtain ⟨a, ha1, ha2, ha3, ha4⟩ := h1 n hn1 he
    refine ⟨a, ha1, ha2, ?_, ha4⟩
    exact le_trans ha3 (Nat.mul_le_mul_right _ (le_max_left _ _))
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    dsimp only
    obtain ⟨a, ha1, ha2, ha3, ha4⟩ := h2 n hn2 ho
    refine ⟨a, ha1, ha2, ?_, ha4⟩
    exact le_trans ha3 (Nat.mul_le_mul_right _ (le_max_right _ _))

end OMA.R_Erdos317_erdos_317_R1_H1_R1
