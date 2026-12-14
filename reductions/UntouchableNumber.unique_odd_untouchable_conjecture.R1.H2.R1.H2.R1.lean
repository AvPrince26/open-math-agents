import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1
import Mathlib

/-!
# A fourth-root sieve and a parity estimate for distinct prime sums

Take a prime p strictly below the midpoint and put q = n - p. Keep q
with least prime factor above the fourth root of n. For each least
factor r up to the cube root, switch from p to the cofactor m via
p = n - r*m. The condition minFac m ≥ r singles out this factorization
even when r occurs repeatedly.

Above the cube root every composite survivor has exactly two prime
factors with multiplicity. Thus in the absence of a prime pair its
parity sign is positive. The switched count bounds the entire loss
from the other survivors, each of which costs at most two units.
The two estimates below are open. The range through 500 is checked
directly using only four possible first summands.
-/

namespace OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1_H2_R1

open Finset ArithmeticFunction

private def eligible (n : ℕ) : Prop :=
  500 < n ∧ n % 4 = 2 ∧ ¬ (n - 3).Prime ∧ ¬ (n - 5).Prime ∧
    ¬ (n - 7).Prime ∧ ¬ (n - 11).Prime

private def sifted (n : ℕ) : Finset ℕ :=
  (Icc 13 (n / 2)).filter fun p =>
    p.Prime ∧ 2 * p < n ∧ n < (n - p).minFac ^ 4

private def factors (n : ℕ) : Finset ℕ :=
  (Icc 2 n.sqrt).filter fun r => r.Prime ∧ n < r ^ 4 ∧ r ^ 3 ≤ n

private def cofactors (n r : ℕ) : Finset ℕ :=
  (Icc r (n / r)).filter fun m =>
    r ≤ m.minFac ∧ n < 2 * (r * m) ∧ r * m + 13 ≤ n ∧ (n - r * m).Prime

private lemma quotient (q : ℕ) (hq : 1 < q) (hc : ¬ q.Prime) :
    q.minFac ≤ q / q.minFac ∧ q.minFac ≤ (q / q.minFac).minFac := by
  have h := Nat.minFac_le_div (by omega : 0 < q) hc
  have hr := (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
  exact ⟨h, Nat.minFac_le_of_dvd
    (Nat.minFac_prime (show q / q.minFac ≠ 1 by omega)).two_le
    (dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd (Nat.minFac_dvd q)))⟩

private lemma switched (n : ℕ) (hn : 500 < n)
    (bad : ∀ p ∈ sifted n, ¬ (n - p).Prime) :
    ((sifted n).filter fun p => (n - p).minFac ^ 3 ≤ n).card ≤
      ∑ r ∈ factors n, (cofactors n r).card := by
  let f : ℕ → (Σ _ : ℕ, ℕ) := fun p => ⟨(n-p).minFac, (n-p) / (n-p).minFac⟩
  have recover (p : ℕ) : (f p).1 * (f p).2 = n - p :=
    Nat.mul_div_cancel' (Nat.minFac_dvd _)
  rw [← card_sigma (σ := fun _ => ℕ)]
  refine card_le_card_of_injOn f ?_ ?_
  · intro p hp
    obtain ⟨hs, hcube⟩ := mem_filter.mp hp
    have hc := bad p hs
    obtain ⟨hi, hprime, hlt, hrough⟩ := mem_filter.mp hs
    have hlo := (mem_Icc.mp hi).1
    have hq : 1 < n - p := by omega
    have hr := Nat.minFac_prime (show n - p ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n - p) hc
    rw [pow_two] at hsq
    obtain ⟨hdiv, hmin⟩ := quotient (n - p) hq hc
    have he := recover p
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.two_le,
      Nat.le_sqrt.mpr (hsq.trans (Nat.sub_le _ _))⟩, hr, hrough, hcube⟩, ?_⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hdiv, Nat.div_le_div_right (Nat.sub_le _ _)⟩,
      hmin, ?_, ?_, ?_⟩
    · rw [he]; omega
    · rw [he]; omega
    · rwa [he, Nat.sub_sub_self (by omega : p ≤ n)]
  · intro a ha b hb h
    have ha' := (mem_filter.mp (mem_filter.mp ha).1).2.2.1
    have hb' := (mem_filter.mp (mem_filter.mp hb).1).2.2.1
    have he := recover a
    rw [h, recover] at he
    omega

private lemma two_factors (q : ℕ) (hq : 1 < q) (hc : ¬ q.Prime)
    (hlarge : q < q.minFac ^ 3) : cardFactors q = 2 := by
  have hr := Nat.minFac_prime (show q ≠ 1 by omega)
  obtain ⟨hd, hm⟩ := quotient q hq hc
  have hpos := hr.two_le
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd q)
  have hp : (q / q.minFac).Prime := by
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < q / q.minFac) hn
    have h : q.minFac ^ 3 ≤ q := calc
      _ = q.minFac * q.minFac ^ 2 := by ring
      _ ≤ q.minFac * (q / q.minFac) :=
        Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hm 2).trans hsq)
      _ = q := he
    omega
  calc
    _ = cardFactors (q.minFac * (q / q.minFac)) := by rw [he]
    _ = 2 := by rw [cardFactors_mul hr.ne_zero hp.ne_zero,
      cardFactors_apply_prime hr, cardFactors_apply_prime hp]

private lemma parity_bound (n : ℕ) (hn : 500 < n)
    (bad : ∀ p ∈ sifted n, ¬ (n - p).Prime) :
    ((sifted n).card : ℤ) - 2 * (∑ r ∈ factors n, (cofactors n r).card : ℕ) ≤
      ∑ p ∈ sifted n, (-1 : ℤ) ^ cardFactors (n - p) := by
  have point (p : ℕ) (hp : p ∈ sifted n) :
      1 - 2 * (if (n - p).minFac ^ 3 ≤ n then (1 : ℤ) else 0) ≤
        (-1 : ℤ) ^ cardFactors (n - p) := by
    split_ifs with h
    · rcases Nat.even_or_odd (cardFactors (n - p)) with h' | h'
      · rw [h'.neg_one_pow]; norm_num
      · rw [h'.neg_one_pow]; norm_num
    · have := (mem_filter.mp hp).2.2.1
      rw [two_factors (n - p) (by omega) (bad p hp) (by omega)]
      norm_num
  have hs := sum_le_sum point
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at hs
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr (switched n hn bad)) (by decide : (0 : ℤ) ≤ 2)) _) hs

private def trial (m : ℕ) : Bool :=
  decide (2 ≤ m ∧ m ≤ 500) &&
    (List.range 23).all fun d => decide (2 ≤ d → d < m → m % d ≠ 0)

private lemma trial_prime {m : ℕ} (h : trial m = true) : m.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hm, hu⟩, hs⟩ := h
  by_contra hc
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hc
  have hsmall : m.minFac < 23 := by
    by_contra! hge
    have := Nat.pow_le_pow_left hge 2
    omega
  exact hs m.minFac (List.mem_range.mpr hsmall)
    (Nat.minFac_prime (by omega : m ≠ 1)).two_le ((Nat.not_prime_iff_minFac_lt hm).mp hc)
    (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))

private def passes (n : ℕ) : Bool :=
  decide (n < 30) || trial (n - 3) || trial (n - 5) || trial (n - 7) || trial (n - 11) ||
    [13, 17, 19, 29].any fun p => trial (n - p) && decide (13 ≤ p ∧ 2 * p < n)

set_option maxRecDepth 4096 in
private lemma small : (List.range 126).all (fun k => passes (4 * k + 2)) = true := by
  decide +kernel

/-- The intermediate least factors remove fewer than two fifths of the sifted set. -/
def H1 : Prop :=
  ∀ n : ℕ, eligible n →
    5 * (∑ r ∈ factors n, (cofactors n r).card) < 2 * (sifted n).card

/-- One-sided bound on the parity bias over the full fourth-root sieve. -/
def H2 : Prop :=
  ∀ n : ℕ, eligible n →
    5 * (∑ p ∈ sifted n, (-1 : ℤ) ^ cardFactors (n - p)) ≤ ((sifted n).card : ℤ)

theorem main : H1 → H2 → OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hn hn4 h3 h5 h7 h11
  by_cases h : n ≤ 500
  · have hs : passes (4 * (n / 4) + 2) = true :=
      List.all_eq_true.mp small (n / 4) (List.mem_range.mpr (by omega))
    rw [show 4 * (n / 4) + 2 = n by omega] at hs
    simp only [passes, Bool.or_eq_true, decide_eq_true_eq, not_lt.mpr hn, false_or,
      List.any_eq_true, Bool.and_eq_true] at hs
    rcases hs with (((hh | hh) | hh) | hh) | ⟨p, hp, hq, hlo, hlt⟩
    · exact (h3 (trial_prime hh)).elim
    · exact (h5 (trial_prime hh)).elim
    · exact (h7 (trial_prime hh)).elim
    · exact (h11 (trial_prime hh)).elim
    · have prime : ∀ a ∈ [13, 17, 19, 29], Nat.Prime a := by decide
      exact ⟨p, n - p, prime p hp, trial_prime hq, hlo, by omega, by omega⟩
  have he : eligible n := ⟨by omega, hn4, h3, h5, h7, h11⟩
  by_contra hno
  have bad : ∀ p ∈ sifted n, ¬ (n - p).Prime := by
    intro p hp hq
    obtain ⟨hi, hprime, hlt, _⟩ := mem_filter.mp hp
    exact hno ⟨p, n - p, hprime, hq, (mem_Icc.mp hi).1, by omega, by omega⟩
  have hlo := parity_bound n he.1 bad
  have hup := h2 n he
  have hcount := h1 n he
  omega

end OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1_H2_R1
