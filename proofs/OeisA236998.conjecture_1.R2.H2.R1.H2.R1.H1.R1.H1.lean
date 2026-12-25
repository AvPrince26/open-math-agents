import OMAReductions.R_OeisA236998_conjecture_1_R2_H2_R1_H2_R1_H1_R1

-- Step OeisA236998.conjecture_1.R2.H2.R1.H2.R1.H1.R1.H1: vacuous window; p ≤ 300 contradicts the hypothesis 997 < p.

theorem OMA.solution : OMA.R_OeisA236998_conjecture_1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro p h1 _ hk
  exfalso
  omega
