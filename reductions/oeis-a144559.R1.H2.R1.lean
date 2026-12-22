import OMAReductions.R_oeis_a144559_R1

namespace OMA.R_oeis_a144559_R1_H2_R1

/-- Certifies Zhi-Wei Sun's representation `p + fib(a) + fib(b) = n` (`p` odd prime, `fib(a)` odd, `fib(b) > 0`) across `1004 < n ≤ 1030`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → 1004 < n → n ≤ 1030 →
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧
      p + Nat.fib a + Nat.fib b = n

/-- Remaining open tail `1030 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → 1030 < n →
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧
      p + Nat.fib a + Nat.fib b = n

theorem main : H1 → H2 → OMA.R_oeis_a144559_R1.H2 := by
  intro h1 h2 n h4 hgt
  by_cases hle : n ≤ 1030
  · exact h1 n h4 hgt hle
  · exact h2 n h4 (by omega)

end OMA.R_oeis_a144559_R1_H2_R1
