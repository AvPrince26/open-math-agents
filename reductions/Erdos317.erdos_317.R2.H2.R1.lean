import OMAReductions.R_Erdos317_erdos_317_R2
import Mathlib

-- Reduction Erdos317.erdos_317.R2.H2.R1
-- Split the rational witness statement by parity of n.

namespace OMA.R_Erdos317_erdos_317_R2_H2_R1

def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Even n → ∃ δ : Fin n → ℚ,
      Set.range δ ⊆ {-1, 0, 1} ∧
      0 < |∑ k, (δ k) / ((k : ℚ) + 1)| ∧
      2 ^ n * |∑ k, (δ k) / ((k : ℚ) + 1)| < C

def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Odd n → ∃ δ : Fin n → ℚ,
      Set.range δ ⊆ {-1, 0, 1} ∧
      0 < |∑ k, (δ k) / ((k : ℚ) + 1)| ∧
      2 ^ n * |∑ k, (δ k) / ((k : ℚ) + 1)| < C

theorem main : H1 → H2 → OMA.R_Erdos317_erdos_317_R2.H2 := by
  intro hEven hOdd
  obtain ⟨Ce, hCe⟩ := hEven
  obtain ⟨Co, hCo⟩ := hOdd
  refine ⟨max Ce Co + 1, fun n hn => ?_⟩
  by_cases he : Even n
  · obtain ⟨δ, hδ, hpos, hlt⟩ := hCe n hn he
    refine ⟨δ, hδ, hpos, ?_⟩
    have hle : (Ce : ℚ) ≤ ((max Ce Co + 1 : ℕ) : ℚ) := by
      exact_mod_cast (show Ce ≤ max Ce Co + 1 by omega)
    exact lt_of_lt_of_le hlt hle
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    obtain ⟨δ, hδ, hpos, hlt⟩ := hCo n hn ho
    refine ⟨δ, hδ, hpos, ?_⟩
    have hle : (Co : ℚ) ≤ ((max Ce Co + 1 : ℕ) : ℚ) := by
      exact_mod_cast (show Co ≤ max Ce Co + 1 by omega)
    exact lt_of_lt_of_le hlt hle

end OMA.R_Erdos317_erdos_317_R2_H2_R1
