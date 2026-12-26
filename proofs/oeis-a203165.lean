import OMAStatements.S_oeis_a203165
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a203165.lean (via LTS Wiki)
-- Based on the existing coefficient argument, with the phase split used in
-- https://github.com/lefttosolve2/open-math-agents/pull/284729 (A203234).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a203234.lean (via LTS Wiki)
-- Work directly from products n and split only on the current phase of the period.
open OMA.S_oeis_a203165 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a203165.main := by
  have h (n : ℕ) : a (n+8) = 48 * a (n+4) - 576 * a n := by
    have : n % 4 < 4 := by omega
    generalize hr : n % 4 = r at *
    rcases hp : products n with ⟨p, e⟩
    interval_cases r <;> simp [a, products, digit, hp, Nat.add_mod, hr] <;> ring
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h (k+1)
  · rw [mul_comm]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;>
      simp [pow_succ, mul_sub, sub_mul, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_C, coeff_mul_C,
        -eq_intCast] <;>
      first | linarith [h n] | simp [a, products, digit]
