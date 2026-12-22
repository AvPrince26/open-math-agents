import OMAReductions.R_mo_121719_R1

/-!
# Reduction of mo-121719.R1.H2 using the cyclic lower bound `n ≤ f(n)` and settling `d = 0`

Applying `Admissible p n m` to the cyclic group `Multiplicative (ZMod (p ^ n))` of order `p ^ n`
yields `p ^ n ≤ p ^ m`, hence `n ≤ m` for every prime `p`. Consequently `n ≤ f(n)` for all `n`,
which settles `d = 0` at `N = 2` and restricts `H2` to positive degrees `1 ≤ d`.
-/

namespace OMA.R_mo_121719_R1_H2_R1

/-- Lower bound `n ≤ m` for every admissible exponent `m` at `(p, n)`. -/
def H1 : Prop :=
  ∀ p n m : ℕ, p.Prime → OMA.S_mo_121719.Admissible p n m → n ≤ m

/-- Superpolynomial growth of `f(n)` for positive exponents `1 ≤ d` given `∀ n, n ≤ f n`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
    ∀ f : ℕ → ℕ,
      (∀ n : ℕ, IsLeast {m : ℕ | OMA.S_mo_121719.Admissible p n m} (f n)) →
      (∀ n : ℕ, n ≤ f n) →
      ∀ d : ℕ, 1 ≤ d → ∃ N : ℕ, ∀ n ≥ N, n ^ d < f n

theorem main : H1 → H2 → OMA.R_mo_121719_R1.H2 := by
  intro h1 h2 p hp f hf d
  have hle : ∀ n : ℕ, n ≤ f n := fun n => h1 p n (f n) hp (hf n).1
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · refine ⟨2, fun n hn => ?_⟩
    have hfn : n ≤ f n := hle n
    simp only [pow_zero]
    omega
  · exact h2 p hp f hf hle d hd1

end OMA.R_mo_121719_R1_H2_R1
