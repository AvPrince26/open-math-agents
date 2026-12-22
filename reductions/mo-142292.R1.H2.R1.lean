import OMAReductions.R_mo_142292_R1

/-!
# Reduction of mo-142292.R1.H2 via the Euler–Lucas `1 (mod 2^(k + 1))` square-root primality test

Every composite Fermat number `F_k = 2^(2^k) + 1` (`k ≥ 1`) has a minimal prime factor `p` with
`p * p ≤ F_k` and `p ≡ 1 [MOD 2^(k + 1)]`. Thus testing primes `p ≡ 1 [MOD 2^(k + 1)]` up to
`√F_k` is sufficient for primality of `F_k`.
-/

namespace OMA.R_mo_142292_R1_H2_R1

/-- Square-root Euler–Lucas primality criterion for Fermat numbers `F_k` (`k ≥ 1`). -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∀ p : ℕ, p.Prime → p * p ≤ Nat.fermatNumber k →
      p ≡ 1 [MOD 2 ^ (k + 1)] → ¬ (p ∣ Nat.fermatNumber k)) →
    (Nat.fermatNumber k).Prime

/-- Arbitrarily large Fermat indices `k ≥ 1` have no prime factor `p ≤ √F_k` with `p ≡ 1 [MOD 2^(k+1)]`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k ≥ max K 1,
    ∀ p : ℕ, p.Prime → p * p ≤ Nat.fermatNumber k →
      p ≡ 1 [MOD 2 ^ (k + 1)] → ¬ (p ∣ Nat.fermatNumber k)

theorem main : H1 → H2 → OMA.R_mo_142292_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hk, htest⟩ := h2 K
  exact ⟨k, le_trans (le_max_left K 1) hk, h1 k (le_trans (le_max_right K 1) hk) htest⟩

end OMA.R_mo_142292_R1_H2_R1
