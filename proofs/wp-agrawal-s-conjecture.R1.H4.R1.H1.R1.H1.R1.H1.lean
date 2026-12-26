import OMAReductions.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1_H1_R1

open Polynomial

private theorem residueCheck : ∀ p : Fin 301, p.val.Prime → p.val ≠ 2 →
    ¬ p.val ^ 2 ∣ 2 ^ p.val - 2 := by
  decide +kernel

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro p j hp prime htwo hj he
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  have ev := congrArg (fun P : Polynomial (ZMod (p ^ 2)) => P.eval (-1)) hf
  have even : Even (2 ^ j) := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact ⟨2^i, by rw [pow_succ, mul_two]⟩
  have odd := prime.odd_of_ne_two htwo
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, even.neg_one_pow, odd.neg_one_pow,
    sub_self, zero_mul] at ev
  rw [show (-1 : ZMod (p^2)) - 1 = -2 by ring, odd.neg_pow] at ev
  have hp2 : 2 ≤ 2 ^ p := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) prime.one_lt.le
  apply residueCheck ⟨p, Nat.lt_succ_of_le hp⟩ prime htwo
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub hp2, Nat.cast_pow]
  push_cast
  linear_combination -ev
