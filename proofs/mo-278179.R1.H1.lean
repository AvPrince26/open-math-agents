import OMAReductions.R_mo_278179_R1

open scoped BigOperators

private lemma geom_sum_identity (q : ℕ) (hq : 1 ≤ q) :
    ∀ k : ℕ, (q - 1) * (∑ i ∈ Finset.range (k + 1), q ^ i) + 1 = q ^ (k + 1)
  | 0 => by simp; omega
  | k + 1 => by
    rw [Finset.sum_range_succ, mul_add]
    have ih := geom_sum_identity q hq k
    calc (q - 1) * (∑ i ∈ Finset.range (k + 1), q ^ i) + (q - 1) * q ^ (k + 1) + 1
        = ((q - 1) * (∑ i ∈ Finset.range (k + 1), q ^ i) + 1) + (q - 1) * q ^ (k + 1) := by ring
      _ = q ^ (k + 1) + (q - 1) * q ^ (k + 1) := by rw [ih]
      _ = (1 + (q - 1)) * q ^ (k + 1) := by ring
      _ = q * q ^ (k + 1) := by rw [Nat.add_sub_of_le hq]
      _ = q ^ (k + 2) := by ring

theorem OMA.solution : OMA.R_mo_278179_R1.H1 := by
  intro q k n hq hq4 hk4 hodd
  have hq2 : 2 ≤ q := hq.two_le
  have hq5 : 5 ≤ q := by omega
  have hk1 : 1 ≤ k := by omega
  have hodd_n : Odd n := by
    by_contra hnot
    rcases Nat.not_odd_iff_even.mp hnot with ⟨r, rfl⟩
    rcases hodd with ⟨m, hm⟩
    have : (q ^ k * (r + r) ^ 2) % 2 = 0 := by
      have : (r + r) ^ 2 = 2 * (2 * r ^ 2) := by ring
      rw [this, ← mul_assoc, mul_comm (q ^ k) 2, mul_assoc]
      simp
    omega
  refine ⟨hq5, hk1, hodd_n, ?_⟩
  have hsig : ArithmeticFunction.sigma 1 (q ^ k) = ∑ i ∈ Finset.range (k + 1), q ^ i := by
    rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hq, Finset.sum_map]
    simp
  rw [hsig]
  have hid := geom_sum_identity q (by omega) k
  have hstep : 4 * ((q - 1) * (∑ i ∈ Finset.range (k + 1), q ^ i)) < 5 * ((q - 1) * q ^ k) := by
    have hlt1 : (q - 1) * (∑ i ∈ Finset.range (k + 1), q ^ i) < q ^ (k + 1) := by omega
    have h45 : 4 * q ≤ 5 * (q - 1) := by omega
    calc 4 * ((q - 1) * (∑ i ∈ Finset.range (k + 1), q ^ i))
        < 4 * q ^ (k + 1) := by omega
      _ = (4 * q) * q ^ k := by rw [pow_succ']; ring
      _ ≤ (5 * (q - 1)) * q ^ k := Nat.mul_le_mul_right (q ^ k) h45
      _ = 5 * ((q - 1) * q ^ k) := by ring
  have hrew : (q - 1) * (4 * ∑ i ∈ Finset.range (k + 1), q ^ i) < (q - 1) * (5 * q ^ k) := by
    linarith
  exact Nat.lt_of_mul_lt_mul_left hrew
