import OMAReductions.R_OeisA236998_conjecture_3_R1_H2_R2_H1_R1

-- Step OeisA236998.conjecture_3.R1.H2.R2.H1.R1.H1: vacuous window: prime <= 300 contradicts the lower bound 401 on (a multiple of) prime.

theorem OMA.solution : OMA.R_OeisA236998_conjecture_3_R1_H2_R2_H1_R1.H1 := by
  intro prime h0
  intros
  exfalso
  have hb : (300 : ℕ) < 401 := by decide +kernel
  omega
