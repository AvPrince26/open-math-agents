import OMAReductions.R_oeis_a257639_R1_H2_R1


theorem OMA.solution : OMA.R_oeis_a257639_R1_H2_R1.H1 := by
  intro n j hn hjn
  by_contra hlt3
  have hle2 : j ≤ 2 := by omega
  interval_cases j <;> omega
