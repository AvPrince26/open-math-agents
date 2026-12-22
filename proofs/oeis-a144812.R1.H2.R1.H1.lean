import OMAReductions.R_oeis_a144812_R1_H2_R1
import Mathlib

set_option maxRecDepth 8192 in
private lemma scale13_witness :
    let k := 13
    let x := 153880151345938542380529
    64 ^ k ≤ 2 * x ∧ x < 64 ^ k ∧
    (let n := (64 ^ k - 1) * (x + 1)
     let test := fun b : ℕ => 2 * (Nat.digits b n).sum = (b - 1) * (Nat.digits b n).length
     test 3 ∧ test 5 ∧ test 6 ∧ test 7) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a144812_R1_H2_R1.H1 := by
  intro K hK
  obtain ⟨hlo, hhi, ht⟩ := scale13_witness
  exact ⟨13, 153880151345938542380529, hK, hlo, hhi, ht⟩
