import OMAReductions.R_oeis_a257639_R1

/-!
# Reduction of oeis-a257639.R1.H2 by eliminating small part counts `j ≤ 2`

For every `n ≥ 22`, any index `j` in the window `n ≤ 2 * j * (j + 1)` automatically satisfies
`3 ≤ j` (since `2 * j * (j + 1) ≤ 12` for `j ≤ 2`), eliminating `j = 0, 1, 2` and truncated-subtraction degeneracy.
-/

namespace OMA.R_oeis_a257639_R1_H2_R1

open OMA.S_oeis_a257639

/-- Window lower bound `3 ≤ j` whenever `22 ≤ n` and `n ≤ 2 * j * (j + 1)`. -/
def H1 : Prop :=
  ∀ n j : ℕ, 22 ≤ n → n ≤ 2 * j * (j + 1) → 3 ≤ j

/-- Strict unimodal peak uniqueness inside the `k, j ≥ 3` window for `n ≥ 22`. -/
def H2 : Prop :=
  ∀ n : ℕ, 22 ≤ n → ∃ k : ℕ,
    3 ≤ k ∧ n ≤ 2 * k * (k + 1) ∧ 8 * (k - 1) ^ 2 < 9 * n ∧
    ∀ j : ℕ, 3 ≤ j → n ≤ 2 * j * (j + 1) → 8 * (j - 1) ^ 2 < 9 * n → j ≠ k → Q n j < Q n k

theorem main : H1 → H2 → OMA.R_oeis_a257639_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨k, _, hkn, hk9, huniq⟩ := h2 n hn
  refine ⟨k, hkn, hk9, fun j hjn hj9 hjne => ?_⟩
  exact huniq j (h1 n j hn hjn) hjn hj9 hjne

end OMA.R_oeis_a257639_R1_H2_R1
