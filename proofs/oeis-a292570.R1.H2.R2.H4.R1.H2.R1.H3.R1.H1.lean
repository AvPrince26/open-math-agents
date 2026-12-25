import OMAReductions.R_oeis_a292570_R1_H2_R2_H4_R1_H2_R1_H3_R1

-- Step oeis-a292570.R1.H2.R2.H4.R1.H2.R1.H3.R1.H1: vacuous window; N ≤ 300 contradicts the hypothesis 10^10 ≤ N.

theorem OMA.solution : OMA.R_oeis_a292570_R1_H2_R2_H4_R1_H2_R1_H3_R1.H1 := by
  intro N h1 hk
  exfalso
  norm_num at hk
  omega
