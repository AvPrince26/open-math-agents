import OMAReductions.R_oeis_a260625_R1

namespace OMA.R_oeis_a260625_R1_H2_R1

/-- Initial `7 mod 8` residue values `m ≤ 167`, certified by explicit four-square representations with square `(x + 3y + 13z)xyz`. -/
def H1 : Prop :=
  ∀ m : ℕ, m ≤ 167 → m % 8 = 7 → ∃ x y z w : ℕ, 0 < x ∧ z ≤ y ∧
    m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((x + 3 * y + 13 * z) * x * y * z)

/-- Remaining `7 mod 8` values `167 < m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 167 < m → m % 8 = 7 → ∃ x y z w : ℕ, 0 < x ∧ z ≤ y ∧
    m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((x + 3 * y + 13 * z) * x * y * z)

theorem main : H1 → H2 → OMA.R_oeis_a260625_R1.H2 := by
  intro h1 h2 m hmod
  by_cases hle : m ≤ 167
  · exact h1 m hle hmod
  · exact h2 m (by omega) hmod

end OMA.R_oeis_a260625_R1_H2_R1
