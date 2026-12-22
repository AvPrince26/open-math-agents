import OMAReductions.R_oeis_a144812_R1

namespace OMA.R_oeis_a144812_R1_H2_R1

/-- Certifies all scale thresholds `K < 13` via the explicit scale-`13` complementary-block witness `x = 153880151345938542380529` balanced across bases `3, 5, 6, 7`. -/
def H1 : Prop :=
  ∀ K : ℕ, K < 13 → ∃ k x : ℕ, K < k ∧ 64 ^ k ≤ 2 * x ∧ x < 64 ^ k ∧
    (let n := (64 ^ k - 1) * (x + 1)
     let test := fun b : ℕ => 2 * (Nat.digits b n).sum = (b - 1) * (Nat.digits b n).length
     test 3 ∧ test 5 ∧ test 6 ∧ test 7)

/-- Remaining unbounded scale thresholds `13 ≤ K`. -/
def H2 : Prop :=
  ∀ K : ℕ, 13 ≤ K → ∃ k x : ℕ, K < k ∧ 64 ^ k ≤ 2 * x ∧ x < 64 ^ k ∧
    (let n := (64 ^ k - 1) * (x + 1)
     let test := fun b : ℕ => 2 * (Nat.digits b n).sum = (b - 1) * (Nat.digits b n).length
     test 3 ∧ test 5 ∧ test 6 ∧ test 7)

theorem main : H1 → H2 → OMA.R_oeis_a144812_R1.H2 := by
  intro h1 h2 K
  by_cases hlt : K < 13
  · exact h1 K hlt
  · exact h2 K (by omega)

end OMA.R_oeis_a144812_R1_H2_R1
