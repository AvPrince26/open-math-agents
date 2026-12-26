import OMAReductions.R_oeis_a062730_R2_H1_R1_H1_R1

/-!
Proof of `OMA.R_oeis_a062730_R2_H1_R1_H1_R1.H1`.

Multiplying `2 * r.choose (i + d) = r.choose i + r.choose (i + 2 * d)` by
`(i + 1).ascFactorial (2 * d)` and cancelling `r.choose i > 0` yields the polynomial identity
`2 * (i + d + 1).ascFactorial d * (r - i - d + 1).ascFactorial d = (i + 1).ascFactorial (2 * d) + (r - i - 2 * d + 1).ascFactorial (2 * d)`.
For `24 ≤ r ≤ 300`, `7 ≤ d`, `Even d`, `2 * (i + 2 * d) ≤ r`, and
`d * (r - (i + d) - (i + 2 * d)) < i + 2 * d`, the index `i` is confined to a narrow window of
length at most 2 for each `(r, d)` (626 valid triples in total). Evaluating both sides modulo
`P = 1000003` via `decide +kernel` rules out every triple.
-/

namespace OMA.P_oeis_a062730_R2_H1_R1_H1_R1_H1

open OMA.S_oeis_a062730

private def P : ℕ := 1000003

private def ascMod (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => ((a + m) * ascMod a m) % P

private def checkOne (r d i : ℕ) : Bool :=
  if d * (r - (i + d) - (i + 2 * d)) < i + 2 * d then
    let lhs := (2 * ascMod (i + d + 1) d * ascMod (r - i - d + 1) d) % P
    let rhs := (ascMod (i + 1) (2 * d) + ascMod (r - i - 2 * d + 1) (2 * d)) % P
    decide (lhs ≠ rhs)
  else
    true

private def checkIRange (r d i : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 => checkOne r d i && checkIRange r d (i + 1) rem

private def checkEvenD (r d : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
    let ok :=
      if 4 * d ≤ r then
        let lo := (d * r - 3 * d * d - 2 * d) / (2 * d + 1)
        let hi := (r - 4 * d) / 2
        checkIRange r d lo (hi + 1 - lo)
      else
        true
    ok && checkEvenD r (d + 2) rem

private def checkAllR : ℕ → ℕ → Bool
  | _, 0 => true
  | r, rem + 1 => checkEvenD r 8 34 && checkAllR (r + 1) rem

private theorem checkAllR_ok : checkAllR 24 277 = true := by decide +kernel

private theorem ascMod_eq (a m : ℕ) :
    ascMod a m = a.ascFactorial m % P := by
  induction m with
  | zero => simp [ascMod, P]
  | succ m ih =>
    simp only [ascMod, Nat.ascFactorial_succ, ih]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem ascFactorial_succ_left (a m : ℕ) :
    a.ascFactorial (m + 1) = a * (a + 1).ascFactorial m := by
  induction m with
  | zero => simp [Nat.ascFactorial_succ]
  | succ m ih =>
    rw [Nat.ascFactorial_succ, ih, Nat.ascFactorial_succ]
    ring

private theorem ascFactorial_add (a m n : ℕ) :
    a.ascFactorial (m + n) = a.ascFactorial m * (a + m).ascFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, Nat.ascFactorial_succ, ih, Nat.ascFactorial_succ]
    ring

private theorem choose_step (r k : ℕ) (hk : k < r) :
    (k + 1) * r.choose (k + 1) = (r - k) * r.choose k := by
  have hpos : 0 < k.factorial * (r - k - 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (r - k - 1))
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : (k + 1) * r.choose (k + 1) * (k.factorial * (r - k - 1).factorial) = r.factorial := by
    have hrk : r - (k + 1) = r - k - 1 := by omega
    calc
      (k + 1) * r.choose (k + 1) * (k.factorial * (r - k - 1).factorial)
          = r.choose (k + 1) * ((k + 1) * k.factorial) * (r - (k + 1)).factorial := by
            rw [hrk]; ring
      _ = r.choose (k + 1) * (k + 1).factorial * (r - (k + 1)).factorial := by
            rw [Nat.factorial_succ]
      _ = r.factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : (r - k) * r.choose k * (k.factorial * (r - k - 1).factorial) = r.factorial := by
    have hrk : r - k = (r - k - 1) + 1 := by omega
    calc
      (r - k) * r.choose k * (k.factorial * (r - k - 1).factorial)
          = r.choose k * k.factorial * ((r - k) * (r - k - 1).factorial) := by ring
      _ = r.choose k * k.factorial * (r - k).factorial := by
            conv_rhs => rw [hrk, Nat.factorial_succ]
            rw [← hrk]
      _ = r.factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
  rw [h1, h2]

private theorem ascFactorial_mul_choose (r i : ℕ) :
    ∀ m, i + m ≤ r →
      (i + 1).ascFactorial m * r.choose (i + m) =
        (r - i - m + 1).ascFactorial m * r.choose i
  | 0, _ => by simp
  | m + 1, h => by
    have ih := ascFactorial_mul_choose r i m (by omega)
    have hstep := choose_step r (i + m) (by omega)
    have hr1 : r - i - (m + 1) + 1 = r - (i + m) := by omega
    have hr2 : r - (i + m) + 1 = r - i - m + 1 := by omega
    calc
      (i + 1).ascFactorial (m + 1) * r.choose (i + (m + 1))
          = (i + 1).ascFactorial m * ((i + m + 1) * r.choose (i + m + 1)) := by
            rw [Nat.ascFactorial_succ, show i + (m + 1) = i + m + 1 by omega]; ring
      _ = (i + 1).ascFactorial m * ((r - (i + m)) * r.choose (i + m)) := by rw [hstep]
      _ = (r - (i + m)) * ((i + 1).ascFactorial m * r.choose (i + m)) := by ring
      _ = (r - (i + m)) * ((r - i - m + 1).ascFactorial m * r.choose i) := by rw [ih]
      _ = ((r - (i + m)) * (r - (i + m) + 1).ascFactorial m) * r.choose i := by
            rw [hr2]; ring
      _ = (r - (i + m)).ascFactorial (m + 1) * r.choose i := by
            rw [← ascFactorial_succ_left]
      _ = (r - i - (m + 1) + 1).ascFactorial (m + 1) * r.choose i := by rw [hr1]

private theorem choose_ap_poly (r i d : ℕ) (h : i + 2 * d ≤ r)
    (heq : 2 * r.choose (i + d) = r.choose i + r.choose (i + 2 * d)) :
    2 * (i + d + 1).ascFactorial d * (r - i - d + 1).ascFactorial d =
      (i + 1).ascFactorial (2 * d) + (r - i - 2 * d + 1).ascFactorial (2 * d) := by
  have hpos : 0 < r.choose i := Nat.choose_pos (by omega)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 := ascFactorial_mul_choose r i d (by omega)
  have h2 := ascFactorial_mul_choose r i (2 * d) (by omega)
  have hmul : (i + 1).ascFactorial (2 * d) * (2 * r.choose (i + d)) =
      (i + 1).ascFactorial (2 * d) * (r.choose i + r.choose (i + 2 * d)) :=
    congrArg ((i + 1).ascFactorial (2 * d) * ·) heq
  have hsplit : (i + 1).ascFactorial (2 * d) =
      (i + 1).ascFactorial d * (i + d + 1).ascFactorial d := by
    rw [show 2 * d = d + d by omega, ascFactorial_add, show i + 1 + d = i + d + 1 by omega]
  calc
    2 * (i + d + 1).ascFactorial d * (r - i - d + 1).ascFactorial d * r.choose i
        = 2 * (i + d + 1).ascFactorial d * ((r - i - d + 1).ascFactorial d * r.choose i) := by ring
    _ = 2 * (i + d + 1).ascFactorial d * ((i + 1).ascFactorial d * r.choose (i + d)) := by rw [← h1]
    _ = (i + 1).ascFactorial (2 * d) * (2 * r.choose (i + d)) := by rw [hsplit]; ring
    _ = (i + 1).ascFactorial (2 * d) * (r.choose i + r.choose (i + 2 * d)) := hmul
    _ = (i + 1).ascFactorial (2 * d) * r.choose i +
          (i + 1).ascFactorial (2 * d) * r.choose (i + 2 * d) := by ring
    _ = (i + 1).ascFactorial (2 * d) * r.choose i +
          (r - i - 2 * d + 1).ascFactorial (2 * d) * r.choose i := by rw [h2]
    _ = ((i + 1).ascFactorial (2 * d) + (r - i - 2 * d + 1).ascFactorial (2 * d)) * r.choose i := by
          ring

private theorem checkIRange_sound (r d : ℕ) :
    ∀ (rem start : ℕ), checkIRange r d start rem = true →
      ∀ i, start ≤ i → i < start + rem → checkOne r d i = true
  | 0, start, _, i, h1, h2 => by omega
  | rem + 1, start, h, i, h1, h2 => by
    simp only [checkIRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact h.1
    · exact checkIRange_sound r d rem (start + 1) h.2 i (by omega) (by omega)

private theorem checkEvenD_sound (r : ℕ) :
    ∀ (rem start : ℕ), checkEvenD r start rem = true →
      ∀ k < rem, 4 * (start + 2 * k) ≤ r →
        let d := start + 2 * k
        let lo := (d * r - 3 * d * d - 2 * d) / (2 * d + 1)
        let hi := (r - 4 * d) / 2
        ∀ i, lo ≤ i → i ≤ hi → checkOne r d i = true
  | 0, _, _, _, hk, _ => by omega
  | rem + 1, start, h, k, hk, h4d => by
    simp only [checkEvenD, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [mul_zero, add_zero] at h4d ⊢
      have h1 := h.1
      rw [if_pos h4d] at h1
      intro i hi1 hi2
      exact checkIRange_sound r start _ _ h1 i hi1 (by omega)
    | succ k' =>
      have ih := checkEvenD_sound r rem (start + 2) h.2 k' (by omega)
        (by rw [show start + 2 + 2 * k' = start + 2 * (k' + 1) by omega]; exact h4d)
      simpa only [show start + 2 + 2 * k' = start + 2 * (k' + 1) by omega] using ih

private theorem checkAllR_sound :
    ∀ (rem start : ℕ), checkAllR start rem = true →
      ∀ r, start ≤ r → r < start + rem → checkEvenD r 8 34 = true
  | 0, start, _, r, h1, h2 => by omega
  | rem + 1, start, h, r, h1, h2 => by
    simp only [checkAllR, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact h.1
    · exact checkAllR_sound rem (start + 1) h.2 r (by omega) (by omega)

private theorem H1_proof : OMA.R_oeis_a062730_R2_H1_R1_H1_R1.H1 := by
  intro r i d hr300 hr24 hd7 heven h2id hlt heq
  obtain ⟨m, rfl⟩ := heven
  have hd_ge8 : 8 ≤ m + m := by omega
  have h4d : 4 * (m + m) ≤ r := by omega
  have hk_lt : m - 4 < 34 := by omega
  have hd_eq : 8 + 2 * (m - 4) = m + m := by omega
  have hcr := checkAllR_sound 277 24 checkAllR_ok r hr24 (by omega)
  have hhi : i ≤ (r - 4 * (m + m)) / 2 := by omega
  have hlo : ((m + m) * r - 3 * (m + m) * (m + m) - 2 * (m + m)) / (2 * (m + m) + 1) ≤ i := by
    apply Nat.div_le_of_le_mul
    have hmul : (m + m) * r ≤ (m + m) * (2 * i + 3 * (m + m)) + (i + 2 * (m + m)) := by
      have hsub : r - (i + (m + m)) - (i + 2 * (m + m)) + (2 * i + 3 * (m + m)) = r := by omega
      nlinarith
    have hmul2 : (m + m) * r ≤ 3 * (m + m) * (m + m) + 2 * (m + m) + (2 * (m + m) + 1) * i := by
      nlinarith
    omega
  have hco := checkEvenD_sound r 34 8 hcr (m - 4) hk_lt (by rw [hd_eq]; exact h4d) i
    (by rw [hd_eq]; exact hlo) (by rw [hd_eq]; exact hhi)
  rw [hd_eq] at hco
  unfold checkOne at hco
  rw [if_pos hlt] at hco
  have hneq := of_decide_eq_true hco
  have hpoly := choose_ap_poly r i (m + m) (by omega) heq
  have hmod : (2 * ascMod (i + (m + m) + 1) (m + m) * ascMod (r - i - (m + m) + 1) (m + m)) % P =
      (ascMod (i + 1) (2 * (m + m)) + ascMod (r - i - 2 * (m + m) + 1) (2 * (m + m))) % P := by
    simp only [ascMod_eq]
    have hL : (2 * ((i + (m + m) + 1).ascFactorial (m + m) % P) *
        ((r - i - (m + m) + 1).ascFactorial (m + m) % P)) % P =
        (2 * (i + (m + m) + 1).ascFactorial (m + m) *
          (r - i - (m + m) + 1).ascFactorial (m + m)) % P := by
      rw [Nat.mul_mod, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod]
    have hR : ((i + 1).ascFactorial (2 * (m + m)) % P +
        (r - i - 2 * (m + m) + 1).ascFactorial (2 * (m + m)) % P) % P =
        ((i + 1).ascFactorial (2 * (m + m)) +
          (r - i - 2 * (m + m) + 1).ascFactorial (2 * (m + m))) % P := by
      rw [← Nat.add_mod]
    rw [hL, hR, hpoly]
  exact False.elim (hneq hmod)

end OMA.P_oeis_a062730_R2_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a062730_R2_H1_R1_H1_R1.H1 :=
  OMA.P_oeis_a062730_R2_H1_R1_H1_R1_H1.H1_proof
