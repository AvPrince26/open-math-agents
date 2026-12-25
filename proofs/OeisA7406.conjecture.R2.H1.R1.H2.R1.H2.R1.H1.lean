import OMAReductions.R_OeisA7406_conjecture_R2_H1_R1_H2_R1_H2_R1

-- Step OeisA7406.conjecture.R2.H1.R1.H2.R1.H2.R1.H1: vacuous window; p ≤ 300 contradicts the hypothesis 2047 < p.

theorem OMA.solution : OMA.R_OeisA7406_conjecture_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro p h1 _ hk
  exfalso
  omega
