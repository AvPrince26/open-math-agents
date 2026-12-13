import OMAReductions.R_Erdos929_erdos_929_parts_ii_R2

namespace OMA.R_Erdos929_erdos_929_parts_ii_R2_H2_R1

open Filter Erdos929

open scoped Classical

/-- Attainment and extraction of one translate from positive density.
The class 1 modulo (k+1)! supplies a finite admissible cutoff. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, AllHaveSmallPrimeFactor (S k) k n

/-- Fixed sieve initialization. For fixed t the period is fixed, and the
Mertens product at t^m eventually exceeds 1/t as t grows. -/
def H2 : Prop :=
  let survivors := fun x k n : ℕ => (Finset.Icc 1 k).filter fun i =>
    ¬ ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ p ∣ n + i
  ∀ m : ℕ, 0 < m → ∀ᶠ t : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
    ∀ n : ℕ, k ≤ t * (survivors (t ^ m) k n).card

/-- Local sieve loss. When the current survivor count is at least k/t
and the interval has length at least t times the cutoff, primes in
(t^m, (2t)^m] remove at most half of those survivors. -/
def H3 : Prop :=
  let survivors := fun x k n : ℕ => (Finset.Icc 1 k).filter fun i =>
    ¬ ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ p ∣ n + i
  ∀ m : ℕ, 0 < m → ∀ᶠ t : ℕ in atTop, ∀ k n : ℕ,
    t ^ (m + 1) ≤ k → k ≤ t * (survivors (t ^ m) k n).card →
    (survivors (t ^ m) k n).card ≤ 2 * (survivors ((2 * t) ^ m) k n).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos929_erdos_929_parts_ii_R2.H2 := by
  intro ha hb hc m hm
  let survivors := fun x k n : ℕ => (Finset.Icc 1 k).filter fun i =>
    ¬ ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ p ∣ n + i
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hc m hm)
  obtain ⟨a, hbase, haT, ha1⟩ :=
    ((hb m hm).and ((eventually_ge_atTop T).and (eventually_ge_atTop 1))).exists
  filter_upwards [hbase, eventually_ge_atTop 1] with k hk hk1
  obtain ⟨n, hn⟩ := ha k
  by_contra! hbad
  have step : ∀ j : ℕ, k ≤ (2 ^ j * a) * (survivors ((2 ^ j * a) ^ m) k n).card := by
    intro j
    induction j with
    | zero => rw [pow_zero, one_mul]; exact hk n
    | succ j ih =>
      let t := 2 ^ j * a
      have ht : a ≤ t := Nat.le_mul_of_pos_left _ (by positivity)
      have hsmall : t ^ m < S k := by
        by_contra! h
        have he : survivors (t ^ m) k n = ∅ := by
          classical
          apply Finset.eq_empty_of_forall_notMem
          intro i hi
          obtain ⟨hi', hp⟩ := Finset.mem_filter.mp hi
          obtain ⟨p, hpr, hle, hd⟩ := hn i hi'
          exact hp ⟨p, hpr, hle.trans h, hd⟩
        change k ≤ t * (survivors (t ^ m) k n).card at ih
        rw [he, Finset.card_empty, mul_zero] at ih
        omega
      have hlen : t ^ (m + 1) ≤ k := by
        apply le_of_pow_le_pow_left₀ hm.ne' (Nat.zero_le k)
        calc
          (t ^ (m + 1)) ^ m = (t ^ m) ^ (m + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (S k ^ m) * S k := by rw [← pow_succ]; gcongr
          _ ≤ k ^ (m - 1) * k := by
            have hs : S k ≤ k := by
              apply le_of_pow_le_pow_left₀ hm.ne' (Nat.zero_le k)
              exact hbad.le.trans (Nat.pow_le_pow_right hk1 (by omega))
            gcongr
          _ = k ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
      have hl := hT t (haT.trans ht) k n hlen ih
      rw [pow_succ', mul_assoc 2 (2 ^ j) a]
      change k ≤ 2 * t * (survivors ((2 * t) ^ m) k n).card
      rw [mul_assoc, mul_left_comm 2 t]
      exact ih.trans (Nat.mul_le_mul_left t hl)
  have hlarge : S k ≤ (2 ^ S k * a) ^ m := by
    exact (Nat.lt_two_pow_self (n := S k)).le.trans
      ((Nat.le_mul_of_pos_right _ ha1).trans (Nat.le_self_pow hm.ne' _))
  have hs := step (S k)
  have he : survivors ((2 ^ S k * a) ^ m) k n = ∅ := by
    classical
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi', hp⟩ := Finset.mem_filter.mp hi
    obtain ⟨p, hpr, hle, hd⟩ := hn i hi'
    exact hp ⟨p, hpr, hle.trans hlarge, hd⟩
  rw [he, Finset.card_empty, mul_zero] at hs
  omega

end OMA.R_Erdos929_erdos_929_parts_ii_R2_H2_R1
