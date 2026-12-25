import OMAReductions.R_mo_194216_R1_H2_R1_H2_R1

-- Step mo-194216.R1.H2.R1.H2.R1.H1: vacuous window; p ≤ 300 contradicts the hypothesis 200000 ≤ p.

theorem OMA.solution : OMA.R_mo_194216_R1_H2_R1_H2_R1.H1 := by
  intro p h1 _ _ _ hk
  exfalso
  omega
