import OMAStatements.S_mo_278179

/-!
# Elimination of `σ(q^k)` via `4 * σ(q^k) < 5 * q^k` for Euler-Prime Odd Perfect Numbers (mo-278179)

Every prime `q ≡ 1 (mod 4)` satisfies `5 ≤ q`, so `4 * σ(q^k) < 5 * q^k`; together with `1 ≤ k` and
`Odd n`, this eliminates `ArithmeticFunction.sigma 1 (q ^ k)` and reduces `mo-278179` strictly to
bounding `q^k / n + σ(n) / q^k`.
-/

namespace OMA.R_mo_278179_R1

/-- Bound `5 ≤ q`, `1 ≤ k`, `Odd n`, and `4 * σ(q^k) < 5 * q^k` for Euler primes `q ≡ k ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ q k n : ℕ, Nat.Prime q → q % 4 = 1 → k % 4 = 1 → Odd (q ^ k * n ^ 2) →
    5 ≤ q ∧ 1 ≤ k ∧ Odd n ∧ 4 * ArithmeticFunction.sigma 1 (q ^ k) < 5 * q ^ k

/-- Upper bound on `(q^k : ℝ) / n + (σ(n) : ℝ) / q^k` across odd perfect numbers `q^k n^2`. -/
def H2 : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ q k n : ℕ,
    Nat.Prime q → 5 ≤ q → q % 4 = 1 → 1 ≤ k → k % 4 = 1 → 0 < n → Odd n →
    Nat.Coprime q n → Odd (q ^ k * n ^ 2) → Nat.Perfect (q ^ k * n ^ 2) →
    ((q : ℝ) ^ k) / n + (ArithmeticFunction.sigma 1 n : ℝ) / (q : ℝ) ^ k < C₀

theorem main : H1 → H2 → type_of% @OMA.S_mo_278179.main := by
  rintro h1 ⟨C₀, hC₀, h2⟩
  refine ⟨(5 / 4 : ℝ) * C₀, fun q k n hq hq4 hk4 hn hcop hodd hperf => ?_⟩
  obtain ⟨hq5, hk1, hodd_n, hsig⟩ := h1 q k n hq hq4 hk4 hodd
  have hbase := h2 q k n hq hq5 hq4 hk1 hk4 hn hodd_n hcop hodd hperf
  have hsig_r : (ArithmeticFunction.sigma 1 (q ^ k) : ℝ) < (5 / 4 : ℝ) * (q : ℝ) ^ k := by
    have h4 : (4 : ℝ) * (ArithmeticFunction.sigma 1 (q ^ k) : ℝ) < (5 : ℝ) * (q : ℝ) ^ k := by
      exact_mod_cast hsig
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiv1 : (ArithmeticFunction.sigma 1 (q ^ k) : ℝ) / (n : ℝ) <
      (5 / 4 : ℝ) * (((q : ℝ) ^ k) / (n : ℝ)) := by
    calc (ArithmeticFunction.sigma 1 (q ^ k) : ℝ) / (n : ℝ)
        < ((5 / 4 : ℝ) * (q : ℝ) ^ k) / (n : ℝ) := div_lt_div_of_pos_right hsig_r hn_pos
      _ = (5 / 4 : ℝ) * (((q : ℝ) ^ k) / (n : ℝ)) := by ring
  have hdiv2_nn : (0 : ℝ) ≤ (ArithmeticFunction.sigma 1 n : ℝ) / (q : ℝ) ^ k := by positivity
  linarith

end OMA.R_mo_278179_R1
