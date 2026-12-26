import OMAReductions.R_oeis_a024451_R1_H3_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a024451_R1_H3_R1_H1_R1.H1 :=
  fun _ _ hr _ h => (Nat.not_lt_of_ge (hr.trans (by decide : 300 ≤ 1200)) h).elim
