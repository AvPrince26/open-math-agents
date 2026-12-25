import OMAReductions.R_oeis_a084562_R2_H3_R1

-- Step oeis-a084562.R2.H3.R1.H1: vacuous window; n ≤ 300 contradicts the hypothesis 20000 < n.

theorem OMA.solution : OMA.R_oeis_a084562_R2_H3_R1.H1 := by
  intro n h1 _ hk
  exfalso
  omega
