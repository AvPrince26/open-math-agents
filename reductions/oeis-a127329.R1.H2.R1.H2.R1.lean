import OMAReductions.R_oeis_a127329_R1_H2_R1

namespace OMA.R_oeis_a127329_R1_H2_R1_H2_R1

/-- Discharges all primes `q ≡ 5 (mod 6)` in `23999 < q ≤ 24197` via explicit symmetric prime-progression witnesses `q ± d`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q → 23999 < q → q ≤ 24197 → q % 6 = 5 →
    ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime

/-- Remaining open primes `q ≡ 5 (mod 6)` with `24197 < q`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q → 24197 < q → q % 6 = 5 →
    ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime

theorem main : H1 → H2 → OMA.R_oeis_a127329_R1_H2_R1.H2 := by
  intro h1 h2 q hq h5 hgt hmod
  by_cases hle : q ≤ 24197
  · exact h1 q hq h5 hgt hle hmod
  · exact h2 q hq h5 (by omega) hmod

end OMA.R_oeis_a127329_R1_H2_R1_H2_R1
