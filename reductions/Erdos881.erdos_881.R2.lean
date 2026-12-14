import FormalConjectures.ErdosProblems.«881»

/-!
# Low-Order (`k ≤ 2`) vs. Higher-Order (`3 ≤ k`) Split for Erdős Problem 881 (`R2`)

Splits `Erdos881.erdos_881` across the basis order `k`:
- `H1`: Low-order minimal asymptotic additive bases (`k ≤ 2`).
- `H2`: Higher-order minimal asymptotic additive bases (`3 ≤ k`).
-/

namespace OMA.R_Erdos881_erdos_881_R2

open Erdos881

/-- Low-order regime (`k ≤ 2`) of Erdős Problem 881. -/
def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 2 → ∀ (A : Set ℕ),
    IsMinimalAsymptoticAddBasisOfOrder k A →
      ∃ (B : Set ℕ), B ⊆ A ∧ B.Infinite ∧
        (A \ B).IsAsymptoticAddBasisOfOrder (k + 1)

/-- Higher-order regime (`3 ≤ k`) of Erdős Problem 881. -/
def H2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (A : Set ℕ),
    IsMinimalAsymptoticAddBasisOfOrder k A →
      ∃ (B : Set ℕ), B ⊆ A ∧ B.Infinite ∧
        (A \ B).IsAsymptoticAddBasisOfOrder (k + 1)

theorem main : H1 → H2 → type_of% @Erdos881.erdos_881 := by
  intro h1 h2 k A hA
  by_cases hk : k ≤ 2
  · exact h1 k hk A hA
  · exact h2 k (by omega) A hA

end OMA.R_Erdos881_erdos_881_R2
