import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1

-- Step RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H2.R1.H2.R1.H3.R2.H1.R1.H1: vacuous window; p ≤ 300 contradicts the hypothesis 3316799 ≤ p.

theorem OMA.solution : OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1.H1 := by
  intro p h1 _ hk
  exfalso
  omega
