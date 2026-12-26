import OMAReductions.R_oeis_a268112_R1_H2_R1_H3_R1_H2_R1

-- Step oeis-a268112.R1.H2.R1.H3.R1.H2.R1.H1: vacuous window: p <= 300 contradicts the lower bound 3511 on (a multiple of) p.

theorem OMA.solution : OMA.R_oeis_a268112_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro p h0
  intros
  exfalso
  have hb : (300 : ℕ) < 3511 := by decide +kernel
  omega
