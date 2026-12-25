import OMAReductions.R_oeis_a269363_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a269363.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1: vacuous window; p ≤ 300 contradicts the hypothesis 100000 < p.

theorem OMA.solution : OMA.R_oeis_a269363_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p h1 _ hk
  exfalso
  omega
