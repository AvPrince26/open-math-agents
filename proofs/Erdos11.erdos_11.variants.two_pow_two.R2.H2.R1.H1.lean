import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R2_H2_R1

-- Step Erdos11.erdos_11.variants.two_pow_two.R2.H2.R1.H1: vacuous window; n ≤ 300 contradicts the hypothesis 1000 ≤ n.

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_two_pow_two_R2_H2_R1.H1 := by
  intro n h1 _ hk
  exfalso
  omega
