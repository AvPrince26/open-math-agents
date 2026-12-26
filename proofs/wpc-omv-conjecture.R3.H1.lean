-- Credit: @ZenimXD
-- Source: https://en.wikipedia.org/wiki/Online_matrix-vector_multiplication_problem

import OMAReductions.R_wpc_omv_conjecture_R3
open Finset
private theorem sample
    (X R : Type) [Fintype X] [Fintype R] [Nonempty R]
    (p : X → R → Bool) (k : ℕ)
    (hk : Fintype.card X * 8^k < 9^k)
    (hp : ∀ x, 2 * Fintype.card R ≤ 3 * (univ.filter fun r => p x r = true).card) :
    ∃ u : Fin (2*k) → R, ∀ x, (univ.filter fun i => p x (u i) = false).card < k := by
  classical
  let w (x : X) (r : R) : ℚ := if p x r = false then 2 else 1
  have wn x r : 0 ≤ w x r := by dsimp [w]; split <;> norm_num
  have ws (x : X) : (∑ r, w x r) ≤ (4 / 3 : ℚ) * Fintype.card R := by
    have eqw (r) : w x r = 2 - (if p x r = true then 1 else 0) := by
      cases h : p x r <;> simp [w, h] ; norm_num
    simp_rw [eqw, Finset.sum_sub_distrib]
    rw [← Finset.sum_filter]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hh : (2 : ℚ) * Fintype.card R ≤ 3 * (univ.filter fun r => p x r = true).card := by
      exact_mod_cast hp x
    linarith
  let W (x : X) (u : Fin (2*k) → R) : ℚ := ∏ i, w x (u i)
  have Wn x u : 0 ≤ W x u := Finset.prod_nonneg (fun i _ => wn x (u i))
  have Wbad x u (h : k ≤ (univ.filter fun i => p x (u i) = false).card) :
      (2 : ℚ)^k ≤ W x u := by
    have eqw (i) : w x (u i) = if p x (u i) = false then (2 : ℚ) else 1 := rfl
    simp only [W, eqw, Finset.prod_ite, prod_const, one_pow, mul_one]
    exact pow_le_pow_right₀ (by norm_num) h
  have Wsum x : (∑ u, W x u) ≤ ((4 / 3 : ℚ) * Fintype.card R)^(2*k) := by
    rw [show (∑ u, W x u) = (∑ r, w x r)^(2*k) by
      simp [W, ← Fintype.prod_sum]]
    exact pow_le_pow_left₀ (Finset.sum_nonneg (fun r _ => wn x r)) (ws x) _
  by_contra! h
  have low : (Fintype.card (Fin (2*k) → R) : ℚ) * 2^k ≤ ∑ u, ∑ x, W x u := by
    calc
      _ = ∑ _u : Fin (2*k) → R, (2 : ℚ)^k := by simp
      _ ≤ _ := Finset.sum_le_sum (by
        intro u _
        obtain ⟨x, hx⟩ := h u
        exact (Wbad x u hx).trans (Finset.single_le_sum (fun y _ => Wn y u) (mem_univ x)))
  rw [Finset.sum_comm] at low
  have up : (∑ x, ∑ u, W x u) ≤ (Fintype.card X : ℚ) *
      ((4 / 3 : ℚ) * Fintype.card R)^(2*k) := by
    calc
      _ ≤ ∑ _x : X, ((4 / 3 : ℚ) * Fintype.card R)^(2*k) :=
        Finset.sum_le_sum (fun x _ => Wsum x)
      _ = _ := by simp
  have hh := low.trans up
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hh
  have hr : (0 : ℚ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hk' : (Fintype.card X : ℚ) * 8^k < 9^k := by exact_mod_cast hk
  exfalso
  have : (Fintype.card X : ℚ) * ((4 / 3 : ℚ) * Fintype.card R)^(2*k) <
      (Fintype.card R : ℚ)^(2*k) * 2^k := by
    have hh' : (Fintype.card X : ℚ) * (16 / 9 : ℚ)^k < 2^k := by
      rw [div_pow]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℚ) < 9^k)]
      rw [show (16 : ℚ)^k = 2^k * 8^k by rw [← mul_pow]; norm_num]
      nlinarith [mul_lt_mul_of_pos_left hk' (by positivity : (0 : ℚ) < 2^k)]
    have := mul_lt_mul_of_pos_right hh' (pow_pos hr (2*k))
    calc
      _ = (Fintype.card X : ℚ) * (16/9 : ℚ)^k * (Fintype.card R : ℚ)^(2*k) := by
        rw [mul_pow, pow_mul (4 / 3 : ℚ), show (4 / 3 : ℚ)^2 = 16/9 by norm_num]
        ring
      _ < _ := by simpa [mul_comm, mul_left_comm, mul_assoc] using this
  exact (not_lt_of_ge hh) this

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R3.H1 := sample
