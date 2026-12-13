import OMAStatements.S_oeis_a203231

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a203231.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a203232.lean
-- Use the two parities as in A203232, retaining the coefficient
-- argument of the existing A203231 proof.
open OMA.S_oeis_a203231 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a203231.main := by
  have h (n : ℕ) : a (n+4) = 6 * a (n+2) - 9 * a n := by
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n <;>
      simp [a, products, digit, show ∀ c, (2*i+c)%2 = c%2 by omega] <;> ring
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h (k+1)
  · rw [mul_comm]
    ext (_ | _ | _ | _ | n) <;>
      simp [pow_succ, mul_sub, sub_mul, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_C, coeff_mul_C,
        -eq_intCast] <;>
      first | linarith [h n] | simp [a, products, digit]
