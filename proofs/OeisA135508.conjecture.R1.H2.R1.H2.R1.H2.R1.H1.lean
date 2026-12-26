import OMAReductions.R_OeisA135508_conjecture_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun _ _ hq _ h => ((by decide : ¬ 1000001 ≤ 300) (Nat.le_trans h hq)).elim
