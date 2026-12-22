import OMAStatements.S_oeis_a373308
import Mathlib

/-!
# Base Block Discharge (`n = 0` and `n ≤ 2`) for Cubed Thue–Morse Coefficients (oeis-a373308)

Evaluates `a 0 = 1`, `a 1 = -3`, `a 2 = 0`, `thue 0 = 1`, `¬ zeroIndex 1`, `¬ zeroIndex 2`, and
`zeroIndex 3`, discharging `n = 0` of the mod-`3` clause and `n ≤ 2` of the zero-locus characterization,
reducing `oeis-a373308` strictly to `1 ≤ n` and `3 ≤ n`.
-/

namespace OMA.R_oeis_a373308_R1

open OMA.S_oeis_a373308

/-- Base block `n = 0` (`a 0 = 1, a 1 = -3, a 2 = 0`) and `zeroIndex` equivalence across `n ≤ 2`. -/
def H1 : Prop :=
  (a 0 ≡ thue 0 [ZMOD 3] ∧ 3 ∣ a 1 ∧ 3 ∣ a 2) ∧
  ∀ n : ℕ, n ≤ 2 → (a n = 0 ↔ zeroIndex (n + 1))

/-- Cubed Thue–Morse mod-`3` periodicity for `1 ≤ n` and zero-locus equivalence for `3 ≤ n`. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → a (3 * n) ≡ thue n [ZMOD 3] ∧ 3 ∣ a (3 * n + 1) ∧ 3 ∣ a (3 * n + 2)) ∧
  ∀ n : ℕ, 3 ≤ n → (a n = 0 ↔ zeroIndex (n + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373308.main := by
  rintro ⟨hb0, hz0⟩ ⟨hmod, hz⟩
  refine ⟨fun n => ?_, fun n => ?_⟩
  · by_cases hn0 : n = 0
    · subst hn0; simpa using hb0
    · exact hmod n (by omega)
  · by_cases hle : n ≤ 2
    · exact hz0 n hle
    · exact hz n (by omega)

end OMA.R_oeis_a373308_R1
