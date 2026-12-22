import OMAReductions.R_oeis_a273278_R1

namespace OMA.R_oeis_a273278_R1_H2_R1

/-- Initial `7 mod 8` residue values `m ≤ 167`, certified by explicit four-square representations with square `x^2 y^2 + 3 y^2 z^2 + 2 z^2 w^2`. -/
def H1 : Prop :=
  ∀ m : ℕ, m ≤ 167 → m % 8 = 7 → ∃ x y z w : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare (x ^ 2 * y ^ 2 + 3 * y ^ 2 * z ^ 2 + 2 * z ^ 2 * w ^ 2)

/-- Remaining `7 mod 8` values `167 < m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 167 < m → m % 8 = 7 → ∃ x y z w : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare (x ^ 2 * y ^ 2 + 3 * y ^ 2 * z ^ 2 + 2 * z ^ 2 * w ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a273278_R1.H2 := by
  intro h1 h2 m hmod
  by_cases hle : m ≤ 167
  · exact h1 m hle hmod
  · exact h2 m (by omega) hmod

end OMA.R_oeis_a273278_R1_H2_R1
