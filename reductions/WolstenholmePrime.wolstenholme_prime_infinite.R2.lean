import FormalConjectures.Wikipedia.WolstenholmePrime

/-!
# Bernoulli-Numerator Divisibility Reduction for Infinitude of Wolstenholme Primes (`R2`)

Reduces `WolstenholmePrime.wolstenholme_prime_infinite` to:
- `H1`: Bernoulli characterization: every prime `p > 7` dividing `(bernoulli' (p - 3)).num` is a
  Wolstenholme prime.
- `H2`: Infinitely many primes `p > 7` divide `(bernoulli' (p - 3)).num`.
-/

namespace OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R2

open WolstenholmePrime

/-- Bernoulli-number characterization of Wolstenholme primes. -/
def H1 : Prop :=
  ∀ p : ℕ, 7 < p → p.Prime → (p : ℤ) ∣ (bernoulli' (p - 3)).num → IsWolstenholmePrime p

/-- Arbitrarily large primes `p > 7` dividing the numerator of `bernoulli' (p - 3)`. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ p > N, 7 < p ∧ p.Prime ∧ (p : ℤ) ∣ (bernoulli' (p - 3)).num

theorem main : H1 → H2 → type_of% @WolstenholmePrime.wolstenholme_prime_infinite := by
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro N
  rcases h2 N with ⟨p, hpN, hp7, hp, hdvd⟩
  exact ⟨p, h1 p hp7 hp hdvd, hpN⟩

end OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R2
