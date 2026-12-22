import OMAReductions.R_oeis_a144743_R1_H2_R1

namespace OMA.R_oeis_a144743_R1_H2_R1_H2_R1

open OMA.S_oeis_a144743

/-- Modulo-7 fixed-point quadratic-nonresidue elimination: `a(n) % 7 = 5` for every `n ≥ 1`, forcing `((a(n)^2 - 1) * (c^2 - 1) + 1) % 7 ∈ {3, 5}` whenever `c % 7 ∈ {0, 2, 5}`, eliminating `3 / 7` of all parameters `c` (including `c = 2`) across all `n ≥ 11`. -/
def H1 : Prop :=
  ∀ n : ℕ, 11 ≤ n → ∀ c : ℤ, 2 ≤ c → 2 * c ^ 2 ≤ a n →
    c % 7 ∈ ({0, 2, 5} : Finset ℤ) →
    ¬ ∃ s : ℤ, s ^ 2 = (a n ^ 2 - 1) * (c ^ 2 - 1) + 1

/-- Remaining short-range Pell parameters `c % 7 ∈ {1, 3, 4, 6}` for `11 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → ∀ c : ℤ, 2 ≤ c → 2 * c ^ 2 ≤ a n →
    c % 7 ∈ ({1, 3, 4, 6} : Finset ℤ) →
    ¬ ∃ s : ℤ, s ^ 2 = (a n ^ 2 - 1) * (c ^ 2 - 1) + 1

theorem main : H1 → H2 → OMA.R_oeis_a144743_R1_H2_R1.H2 := by
  intro h1 h2 n hn c hc hb
  have hmod : c % 7 ∈ ({0, 2, 5} : Finset ℤ) ∨ c % 7 ∈ ({1, 3, 4, 6} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rcases hmod with hm1 | hm2
  · exact h1 n hn c hc hb hm1
  · exact h2 n hn c hc hb hm2

end OMA.R_oeis_a144743_R1_H2_R1_H2_R1
