import OMAReductions.R_oeis_a237768_R1_H1_R1

-- Step oeis-a237768.R1.H1.R1.H1: witness p = 79: pi(82 - 79) = pi(3) = 2, and 2 is a Sophie Germain prime (5 is prime).

theorem OMA.solution : OMA.R_oeis_a237768_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a237768_R1_H1_R1.H1
  intro n _ hn
  subst hn
  unfold OMA.S_oeis_a237768.a
  apply Finset.card_pos.mpr
  refine ⟨79, ?_⟩
  have h3 : Nat.primeCounting (82 - 79) = 2 := by decide
  simp only [Finset.mem_filter, Finset.mem_range, h3]
  norm_num [OMA.S_oeis_a237768.IsSophieGermain]
