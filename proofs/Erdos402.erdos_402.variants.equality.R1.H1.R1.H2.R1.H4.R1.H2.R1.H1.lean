import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1_H2_R1

-- Step Erdos402.erdos_402.variants.equality.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1: vacuous window; p ≤ 300 contradicts the hypothesis 18460727000 ≤ p.

theorem OMA.solution : OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro p h1 _ hk
  exfalso
  omega
