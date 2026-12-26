import OMAReductions.R_mo_268590_R2_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_268590_R2_H1_R1_H2_R1.H1 := by
  intro N b k hN hb hk hlen _
  have h1 : (Nat.digits (b + 1) N).length = 2 * k + 1 := hlen 1 (by omega)
  have hN0 : N ≠ 0 := by
    intro h0
    subst h0
    simp at h1
  have hle : (b + 1) ^ (2 * k) ≤ N := by
    have h := Nat.base_pow_length_digits_le (b + 1) N (by omega) hN0
    rw [h1, pow_succ'] at h
    exact Nat.le_of_mul_le_mul_left h (by omega)
  have hpow : 3 ^ 8 ≤ (b + 1) ^ (2 * k) := by
    calc 3 ^ 8 ≤ (b + 1) ^ 8 := Nat.pow_le_pow_left (by omega) 8
      _ ≤ (b + 1) ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  omega
