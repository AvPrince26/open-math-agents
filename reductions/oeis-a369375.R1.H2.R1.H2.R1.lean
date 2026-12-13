import OMAReductions.R_oeis_a369375_R1_H2_R1

/-!
# Two moving tests for the large exponents of A369375

Credit: @AvPrince26

Put T = 2^n, a = T-1, m = Tk-1 and P = 2^m - (2^a-1).
The first test computes the full gcd with 2^m-1 by taking a gcd of
the exponents. The second rules out a return to 1 of the powers of two
modulo P through exponent km. Indeed, write r = jm-t with 1 ≤ j ≤ k
and 0 ≤ t < m. A return forces (2^a-1)^j and 2^t to agree modulo P.
Both lie strictly below P and only the former is odd and greater than 1.

Hence if P is prime it is coprime to every 2^r-1 in that range.
The two remaining questions concern the first row and all higher rows.
Source: https://oeis.org/A369375
-/

namespace OMA.R_oeis_a369375_R1_H2_R1_H2_R1

open OMA.S_oeis_a369375

private theorem shape (T k : ℕ) (hT : 4 ≤ T) (hk : 2 ≤ k) :
    2 ^ (T - 1) - 1 + (2 ^ (T * k - 1) - (2 ^ (T - 1) - 1)) = (2 : ℕ) ^ (T * k - 1) := by
  have he := Nat.mul_le_mul_left T hk
  have h : (2 : ℕ) ^ (T - 1) ≤ 2 ^ (T * k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.add_sub_of_le ((Nat.sub_le _ _).trans h)

theorem row (n k : ℕ) (hn : 5 < n) (hk : 2 ≤ k) :
    D n (2 ^ n * k - 1) = 2 ^ (2 ^ n * k - 1) - (2 ^ (2 ^ n - 1) - 1) := by
  have ht : 4 ≤ 2 ^ n := by have := Nat.lt_two_pow_self (n := n); omega
  have he := shape _ _ ht hk
  have ha := Nat.two_pow_pos (2 ^ n - 1)
  unfold D
  rw [show (2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ (2 ^ n * k - 1) =
      -((2 ^ (2 ^ n * k - 1) - (2 ^ (2 ^ n - 1) - 1) : ℕ) : ℤ) by
        rw [← show ((2 : ℕ) : ℤ) = 2 from rfl, ← Int.natCast_pow, ← Int.natCast_pow]
        omega, Int.natAbs_neg, Int.natAbs_natCast]

/-- An exact gcd requiring no search for prime factors. -/
theorem row_gcd (n k : ℕ) (hn : 5 < n) (hk : 2 ≤ k) :
    Nat.gcd (D n (2 ^ n * k - 1)) (2 ^ (2 ^ n * k - 1) - 1) =
      2 ^ Nat.gcd (2 ^ n - 2) (2 * k - 1) - 1 := by
  rw [row n k hn hk]
  set T := 2 ^ n
  have ht : 4 ≤ T := by have := Nat.lt_two_pow_self (n := n); omega
  have htk := Nat.mul_le_mul_left T hk
  set m := T * k - 1
  have hu : 2 ^ (T - 1) = 2 * (2 : ℕ) ^ (T - 2) := by
    rw [show T - 1 = T - 2 + 1 by omega, pow_succ']
  have hg : Nat.gcd (T - 2) m = Nat.gcd (T - 2) (2 * k - 1) := by
    have eq : m = (T - 2) * k + (2 * k - 1) := by
      have hl : 2 * k ≤ T * k := Nat.mul_le_mul_right k (by omega)
      unfold m
      rw [Nat.sub_mul]
      omega
    rw [eq, Nat.gcd_mul_left_add_right]
  have hle : (2 : ℕ) ^ (T - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have he := Nat.two_pow_pos (T - 2)
  have hh : 2 * (2 ^ (T - 2) - 1) ≤ 2 ^ m - 1 := by omega
  have hodd : Nat.Coprime 2 (2 ^ m - 1) := by
    have hm : 2 ^ m = 2 * (2 : ℕ) ^ (m - 1) := by
      conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ']
    rw [Nat.coprime_two_left]
    exact ⟨2 ^ (m - 1) - 1, by have := Nat.two_pow_pos (m - 1); omega⟩
  rw [show (2 : ℕ) ^ m - (2 ^ (T - 1) - 1) =
      (2 ^ m - 1) - 2 * (2 ^ (T - 2) - 1) by omega,
    Nat.gcd_self_sub_left hh, hodd.gcd_mul_left_cancel, Nat.pow_sub_one_gcd_pow_sub_one, hg]

/-- A lower bound for the first return, valid even for a composite modulus. -/
theorem no_short_return (a m k r : ℕ) (ha : 2 ≤ a) (hk : 2 ≤ k)
    (hsize : a * k < m) (hr : 0 < r) (hrk : r ≤ m * k) :
    ¬ 2 ^ r ≡ 1 [MOD 2 ^ m - (2 ^ a - 1)] := by
  intro ret
  let h := 2 ^ a - 1
  let P := 2 ^ m - h
  have h2a : 4 ≤ 2 ^ a := Nat.pow_le_pow_right (n := 2) (by decide) ha
  have hak := Nat.mul_le_mul_left a hk
  have ha2 : 2 ^ a ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hP : 2 ^ (m - 1) < P := by
    have he : 2 ^ m = 2 * (2 : ℕ) ^ (m - 1) := by
      conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ']
    unfold P h
    omega
  have ex : ∃ j : ℕ, r ≤ m * j := ⟨k, hrk⟩
  let j := Nat.find ex
  have hj : r ≤ m * j := Nat.find_spec ex
  have hjk : j ≤ k := Nat.find_min' ex hrk
  have hjp : 0 < j := by
    by_contra! h0
    rw [show j = 0 by omega, Nat.mul_zero] at hj
    omega
  let t := m * j - r
  have ht : t < m := by
    have lower : ¬ r ≤ m * (j - 1) := Nat.find_min ex (show j - 1 < j by omega)
    rw [Nat.mul_sub_one] at lower
    unfold t
    omega
  have base : 2 ^ m ≡ h [MOD P] := by
    have he : h ≤ 2 ^ m := by unfold h; exact le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) (by omega))
    exact ((Nat.modEq_iff_dvd' he).mpr (dvd_refl _)).symm
  have heq : h ^ j ≡ 2 ^ t [MOD P] := by
    have hh := (base.pow j).symm
    rw [← pow_mul, show m * j = r + t by unfold t; omega, pow_add] at hh
    exact hh.trans (by simpa only [one_mul] using ret.mul_right (2 ^ t))
  have small : h ^ j < P := by
    apply lt_of_le_of_lt _ hP
    have hjm := Nat.mul_le_mul_left a hjk
    calc
      _ ≤ (2 ^ a) ^ j := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ = 2 ^ (a * j) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have eq := heq.eq_of_lt_of_lt small
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show t ≤ m - 1 by omega)) hP)
  have hodd : Odd h := by
    have ha' : 2 ^ a = 2 * (2 : ℕ) ^ (a - 1) := by
      conv_lhs => rw [show a = a - 1 + 1 by omega, pow_succ']
    exact ⟨2 ^ (a - 1) - 1, by unfold h; omega⟩
  have big : 1 < h ^ j := Nat.one_lt_pow (by omega) (by unfold h; omega)
  rcases Nat.eq_zero_or_pos t with ht0 | ht0
  · rw [ht0, pow_zero] at eq
    omega
  · obtain ⟨v,hv⟩ := hodd.pow (n := j)
    have ht' : 2 ^ t = 2 * (2 : ℕ) ^ (t - 1) := by
      conv_lhs => rw [show t = t - 1 + 1 by omega, pow_succ']
    omega

/-- Primality forces the whole short-period sieve, including odd factors
whose numerical size is much larger than the tested periods. -/
theorem period_sieve (n k : ℕ) (hn : 5 < n) (hk : 2 ≤ k)
    (hp : (D n (2 ^ n * k - 1)).Prime) :
    ∀ r : ℕ, 0 < r → r ≤ (2 ^ n * k - 1) * k →
      (D n (2 ^ n * k - 1)).Coprime (2 ^ r - 1) := by
  intro r hr hrk
  rw [hp.coprime_iff_not_dvd, row n k hn hk]
  intro hd
  have ha : 2 ≤ 2 ^ n - 1 := by have := Nat.lt_two_pow_self (n := n); omega
  have hm : (2 ^ n - 1) * k < 2 ^ n * k - 1 := by
    have := Nat.mul_le_mul_right k (show 1 ≤ 2 ^ n from Nat.two_pow_pos n)
    rw [Nat.sub_mul]
    omega
  exact no_short_return _ _ _ _ ha hk hm hr hrk
    ((Nat.modEq_iff_dvd' (Nat.two_pow_pos r)).mpr hd).symm

/-- This cheaper first test needs only numbers with O(n + log k) bits. -/
theorem index_sieve (n k : ℕ) (hn : 5 < n) (hk : 2 ≤ k)
    (hp : (D n (2 ^ n * k - 1)).Prime) :
    Nat.Coprime (2 ^ n - 2) (2 * k - 1) := by
  have ht := Nat.lt_two_pow_self (n := n)
  have he := Nat.mul_le_mul_left (2 ^ n) hk
  have hm : 0 < 2 ^ n * k - 1 := by omega
  have h := (period_sieve n k hn hk hp _ hm (Nat.le_mul_of_pos_right _ (by omega))).gcd_eq_one
  rw [row_gcd n k hn hk] at h
  unfold Nat.Coprime
  by_contra hne
  have hp0 := Nat.gcd_pos_of_pos_left (2 * k - 1) (show 0 < 2 ^ n - 2 by omega)
  have hge : 4 ≤ 2 ^ Nat.gcd (2 ^ n - 2) (2 * k - 1) :=
    Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 2 ≤ Nat.gcd (2 ^ n - 2) (2 * k - 1))
  omega

/-- No fixed finite list of Mersenne moduli covers this branch.
Take k = 1 + 15 times a positive common multiple of the periods. -/
theorem miss_period (n k s : ℕ) (hn : 5 < n) (hk : 2 ≤ k) (hd : s ∣ k - 1) :
    D n (2 ^ n * k - 1) ≡ 1 [MOD 2 ^ s - 1] := by
  have ht : 4 ≤ 2 ^ n := by have := Nat.lt_two_pow_self (n := n); omega
  have he : 2 ^ n * k - 1 = 2 ^ n - 1 + 2 ^ n * (k - 1) := by
    have := Nat.mul_le_mul_left (2 ^ n) hk
    rw [Nat.mul_sub_one]
    omega
  obtain ⟨j, hj⟩ := hd
  have base : 2 ^ s ≡ 1 [MOD 2 ^ s - 1] :=
    ((Nat.modEq_iff_dvd' (Nat.two_pow_pos s)).mpr (dvd_refl _)).symm
  have ret : 2 ^ (2 ^ n * (k - 1)) ≡ 1 [MOD 2 ^ s - 1] := by
    rw [hj, Nat.mul_left_comm, pow_mul]
    simpa using base.pow (2 ^ n * j)
  rw [row n k hn hk]
  apply Nat.ModEq.add_left_cancel' (2 ^ (2 ^ n - 1) - 1)
  rw [shape _ _ ht hk, Nat.sub_add_cancel (Nat.two_pow_pos _), he, pow_add]
  simpa using ret.mul_left (2 ^ (2 ^ n - 1))

/-- Choose a multiplier beyond any given bound which misses all tests
from a bounded list of periods, while retaining both residue conditions. -/
theorem no_fixed_cutoff (n B : ℕ) (hn : 5 < n) :
    ∃ k : ℕ, B < k ∧ 2 ≤ k ∧ k % 3 ≠ 2 ∧ k % 5 ≠ 0 ∧
      ∀ s : ℕ, 0 < s → s ≤ B →
        D n (2 ^ n * k - 1) ≡ 1 [MOD 2 ^ s - 1] := by
  have hpos := Nat.factorial_pos B
  have hle := Nat.self_le_factorial B
  refine ⟨15 * B.factorial + 1, by omega, by omega, by omega, by omega, ?_⟩
  intro s hs hsB
  apply miss_period n _ s hn (by omega)
  rw [Nat.add_sub_cancel]
  exact dvd_mul_of_dvd_right (Nat.dvd_factorial hs hsB) _

private theorem first_7 (k : ℕ) (hk : 2 ≤ k) (hi : k < 19) (h3 : k % 3 ≠ 2) (h5 : k % 5 ≠ 0) :
    ¬ (D 7 (2 ^ 7 * k - 1)).Prime := by
  have cases : k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 9 ∨ k = 12 ∨ k = 13 ∨ k = 16 ∨ k = 18 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.not_prime_of_dvd_of_lt (m := 29) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 127) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 1553) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5347) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 463) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 101) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 907) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 107) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 127) (by decide +kernel) (by decide) (by decide +kernel)

private theorem first_11 (k : ℕ) (hk : 2 ≤ k) (hi : k < 18) (h3 : k % 3 ≠ 2) (h5 : k % 5 ≠ 0) :
    ¬ (D 11 (2 ^ 11 * k - 1)).Prime := by
  have cases : k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 9 ∨ k = 12 ∨ k = 13 ∨ k = 16 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.not_prime_of_dvd_of_lt (m := 887) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2047) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 359) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 1511) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 439) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2147483647) (by decide +kernel) (by decide) (by decide +kernel)

/-- The first row, starting after the explicit divisor certificates above. -/
def H1 : Prop :=
  ∀ k : ℕ, 19 ≤ k → k % 3 ≠ 2 → k % 5 ≠ 0 →
    Nat.Coprime 126 (2 * k - 1) →
    let m := 128 * k - 1
    let P := D 7 m
    (∀ r : ℕ, 0 < r → r ≤ m * k → P.Coprime (2 ^ r - 1)) →
    2 ^ (P - 1) ≡ 1 [MOD P] → ¬ P.Prime

/-- All higher rows, restricted to survivors of the index and period tests. -/
def H2 : Prop :=
  ∀ n k : ℕ, 11 ≤ n → n % 4 = 3 → 2 ≤ k → k % 3 ≠ 2 → k % 5 ≠ 0 →
    (n = 11 → 18 ≤ k) → Nat.Coprime (2 ^ n - 2) (2 * k - 1) →
    let m := 2 ^ n * k - 1
    let P := D n m
    (∀ r : ℕ, 0 < r → r ≤ m * k → P.Coprime (2 ^ r - 1)) →
    2 ^ (P - 1) ≡ 1 [MOD P] → ¬ P.Prime

theorem main : H1 → H2 → OMA.R_oeis_a369375_R1_H2_R1.H2 := by
  intro low high n k hn h4 hk h3 h5 hp
  have hc := index_sieve n k hn hk hp
  have hs := period_sieve n k hn hk hp
  have hbig := OMA.R_oeis_a369375_R1_H2_R1.big n k hn hk
  have hcop : Nat.Coprime 2 (D n (2 ^ n * k - 1)) := by
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  by_cases hn7 : n = 7
  · subst n
    by_cases h : k < 19
    · exact first_7 k hk h h3 h5 hp
    · exact low k (by omega) h3 h5 hc hs hf hp
  · have hb : n = 11 → 18 ≤ k := by
      intro he
      subst n
      by_contra! h
      exact first_11 k hk h h3 h5 hp
    exact high n k (by omega) h4 hk h3 h5 hb hc hs hf hp

end OMA.R_oeis_a369375_R1_H2_R1_H2_R1
