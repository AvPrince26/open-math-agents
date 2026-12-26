import OMAReductions.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1

-- Step oeis-a246133.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H1: vacuous window: p <= 300 contradicts the lower bound 2457600 on (a multiple of) p.

theorem OMA.solution : OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro p h0
  intros
  exfalso
  have hb : (300 : ℕ) < 2457600 := by decide +kernel
  omega
