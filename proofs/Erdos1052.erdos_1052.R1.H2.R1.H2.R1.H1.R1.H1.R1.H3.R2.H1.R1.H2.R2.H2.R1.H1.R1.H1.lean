import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H2.R2.H2.R1.H1.R1.H1: vacuous window: r <= 300 contradicts the lower bound 1899 on (a multiple of) r.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro r h0
  intros
  exfalso
  have hb : (300 : ℕ) < 1899 := by decide +kernel
  omega
