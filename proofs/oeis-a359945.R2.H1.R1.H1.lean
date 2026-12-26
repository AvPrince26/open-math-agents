import OMAReductions.R_oeis_a359945_R2_H1_R1

/-!
Proof of `OMA.R_oeis_a359945_R2_H1_R1.H1`.

Suppose `n! = k! * m!` with `n ≤ 300`, `2 ≤ k`, `k + 1 < m < n`, `n ≠ 10`, and `n` not a
factorial. Any prime `p ≤ n` divides `n! = k! * m!`, hence `p ≤ k` or `p ≤ m`; since `k < m`,
every prime `p ≤ n` must satisfy `p ≤ m`. Letting `p` be the largest prime `≤ n`, we have
`p ≤ m < n` and `(m + 1).ascFactorial (n - m) = k!`. The case `m = n - 1` gives `n = k!`,
contradicting the hypothesis that `n` is not a factorial. For the remaining range
`p ≤ m ≤ n - 2`, a fast kernel check confirms for all `5 ≤ n ≤ 300` (`n ≠ 10`) that
`(m + 1).ascFactorial (n - m)` is strictly between consecutive factorials and hence cannot
equal `k!` for any `k ≥ 2`.
-/

namespace OMA.P_oeis_a359945_R2_H1_R1_H1

open OMA.S_oeis_a359945

private def noDivUpTo (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if n < d * d then true
    else decide (n % d ≠ 0) && noDivUpTo n (d + 1) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivUpTo n 2 n

private def prevPrime : ℕ → ℕ
  | 0 => 0
  | n + 1 => if isPrimeFast (n + 1) then n + 1 else prevPrime n

private def ascProd (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => (a + d) * ascProd a d

private def notFacFrom (val k fk : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if val < fk then true
    else if val = fk then false
    else notFacFrom val (k + 1) (fk * (k + 1)) fuel

private def checkM (n m : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
    notFacFrom (ascProd (m + 1) (n - m)) 2 2 40 && checkM n (m + 1) rem

private def checkN (n : ℕ) : Bool :=
  if n = 10 then true
  else
    let p := prevPrime n
    isPrimeFast p && decide (p ≤ n) &&
      (if n ≤ p + 1 then true else checkM n p (n - 1 - p))

private def checkAllN : ℕ → ℕ → Bool
  | _, 0 => true
  | n, rem + 1 => checkN n && checkAllN (n + 1) rem

private theorem checkAllN_ok : checkAllN 5 296 = true := by decide +kernel

private theorem noDivUpTo_sound (n : ℕ) :
    ∀ (fuel d : ℕ), 2 ≤ d → n ≤ d + fuel → noDivUpTo n d fuel = true →
      ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n)
  | 0, d, hd, hle, _, k, hk1, hk2 => by
    have : k * k ≥ 2 * k := Nat.mul_le_mul_right k (by omega)
    omega
  | fuel + 1, d, hd, hle, h, k, hk1, hk2 => by
    simp only [noDivUpTo] at h
    split_ifs at h with hlt
    · have hdk : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases eq_or_lt_of_le hk1 with rfl | hgt
      · intro hdvd
        exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact noDivUpTo_sound n fuel (d + 1) (by omega) (by omega) h.2 k
          (Nat.succ_le_of_lt hgt) hk2

private theorem isPrimeFast_sound (n : ℕ) (h : isPrimeFast n = true) : n.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : n.minFac * n.minFac ≤ n := by simpa [sq] using hsq
  have hge2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  exact noDivUpTo_sound n n 2 (le_refl 2) (by omega) h.2 n.minFac hge2 hsq' (Nat.minFac_dvd n)

private theorem ascProd_eq (a d : ℕ) : ascProd a d = a.ascFactorial d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [ascProd, Nat.ascFactorial_succ, ih]

private theorem fac_mul_ascFactorial (m d : ℕ) :
    m.factorial * (m + 1).ascFactorial d = (m + d).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.ascFactorial_succ, show m + (d + 1) = (m + d) + 1 by omega, Nat.factorial_succ]
    calc
      m.factorial * ((m + 1 + d) * (m + 1).ascFactorial d)
          = (m + d + 1) * (m.factorial * (m + 1).ascFactorial d) := by ring
      _ = (m + d + 1) * (m + d).factorial := by rw [ih]

private theorem notFacFrom_sound (val : ℕ) :
    ∀ (fuel k fk : ℕ), fk = k.factorial → notFacFrom val k fk fuel = true →
      ∀ j, k ≤ j → j.factorial ≠ val
  | 0, _, _, _, h, _, _ => by cases h
  | fuel + 1, k, fk, hfk, h, j, hkj => by
    simp only [notFacFrom] at h
    by_cases hlt : val < fk
    · have hmono : k.factorial ≤ j.factorial := Nat.factorial_le hkj
      omega
    · rw [if_neg hlt] at h
      by_cases heq : val = fk
      · rw [if_pos heq] at h
        cases h
      · rw [if_neg heq] at h
        rcases eq_or_lt_of_le hkj with rfl | hjgt
        · omega
        · have hfk' : fk * (k + 1) = (k + 1).factorial := by
            rw [hfk, Nat.factorial_succ, mul_comm]
          exact notFacFrom_sound val fuel (k + 1) (fk * (k + 1)) hfk' h j
            (Nat.succ_le_of_lt hjgt)

private theorem checkM_sound (n : ℕ) :
    ∀ (rem m : ℕ), checkM n m rem = true →
      ∀ x, m ≤ x → x < m + rem →
        notFacFrom (ascProd (x + 1) (n - x)) 2 2 40 = true
  | 0, m, _, x, h1, h2 => by omega
  | rem + 1, m, h, x, h1, h2 => by
    simp only [checkM, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact h.1
    · exact checkM_sound n rem (m + 1) h.2 x (by omega) (by omega)

private theorem checkAllN_sound :
    ∀ (rem start : ℕ), checkAllN start rem = true →
      ∀ n, start ≤ n → n < start + rem → checkN n = true
  | 0, start, _, n, h1, h2 => by omega
  | rem + 1, start, h, n, h1, h2 => by
    simp only [checkAllN, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact h.1
    · exact checkAllN_sound rem (start + 1) h.2 n (by omega) (by omega)

private theorem H1_proof : OMA.R_oeis_a359945_R2_H1_R1.H1 := by
  intro n k m hn300 hk2 hkm hmn hn10 hnotfac heq
  have hn5 : 5 ≤ n := by omega
  have hcn := checkAllN_sound 296 5 checkAllN_ok n hn5 (by omega)
  unfold checkN at hcn
  rw [if_neg hn10] at hcn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcn
  obtain ⟨⟨hpf, hple⟩, hrest⟩ := hcn
  set p := prevPrime n
  have hp : p.Prime := isPrimeFast_sound p hpf
  have hp_dvd_n : p ∣ n.factorial := hp.dvd_factorial.mpr hple
  rw [heq] at hp_dvd_n
  have hpm : p ≤ m := by
    rcases hp.dvd_mul.mp hp_dvd_n with hk_dvd | hm_dvd
    · have hpk : p ≤ k := hp.dvd_factorial.mp hk_dvd
      omega
    · exact hp.dvd_factorial.mp hm_dvd
  have hasc_eq : (m + 1).ascFactorial (n - m) = k.factorial := by
    have hmul : m.factorial * (m + 1).ascFactorial (n - m) = m.factorial * k.factorial := by
      rw [fac_mul_ascFactorial, Nat.add_sub_cancel' (le_of_lt hmn), heq, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) hmul
  by_cases hlast : m = n - 1
  · have hnm : n - m = 1 := by omega
    rw [hnm, Nat.ascFactorial_succ, Nat.ascFactorial_zero] at hasc_eq
    have hn_eq : n = k.factorial := by omega
    exact hnotfac ⟨k, hn_eq⟩
  · have hlt_m : m < n - 1 := by omega
    have hnot_le : ¬ (n ≤ p + 1) := by omega
    rw [if_neg hnot_le] at hrest
    have hnf := checkM_sound n (n - 1 - p) p hrest m hpm (by omega)
    rw [ascProd_eq, hasc_eq] at hnf
    exact notFacFrom_sound k.factorial 40 2 2 rfl hnf k hk2 rfl

end OMA.P_oeis_a359945_R2_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a359945_R2_H1_R1.H1 :=
  OMA.P_oeis_a359945_R2_H1_R1_H1.H1_proof
