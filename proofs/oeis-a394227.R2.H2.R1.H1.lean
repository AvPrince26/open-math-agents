import OMAReductions.R_oeis_a394227_R2_H2_R1

-- Step oeis-a394227.R2.H2.R1.H1: vacuous window: m <= 300 < 10^65 < m.

theorem OMA.solution : OMA.R_oeis_a394227_R2_H2_R1.H1 := by
  intro m h0 h1
  exfalso
  have hb : (300 : ℕ) < 10 ^ 65 := by norm_num
  omega
