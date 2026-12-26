import OMAReductions.R_OeisA7406_conjecture_R1_H2_R2_H1_R1

-- Step OeisA7406.conjecture.R1.H2.R2.H1.R1.H1: vacuous window: p <= 300 contradicts the lower bound 10000 on (a multiple of) p.

theorem OMA.solution : OMA.R_OeisA7406_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro p h0
  intros
  exfalso
  have hb : (300 : ℕ) < 10000 := by decide +kernel
  omega
