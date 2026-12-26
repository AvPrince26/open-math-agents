import OMAReductions.R_oeis_a356037_R2_H2_R1

theorem OMA.solution : OMA.R_oeis_a356037_R2_H2_R1.H1 := by
  intro k n hk hlarge
  exact (Nat.not_le_of_gt (Nat.lt_of_le_of_lt hk (by decide)) hlarge).elim
