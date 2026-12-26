import OMAReductions.R_OeisA1146_conjecture_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R2_H1_R1_H1_R1.H1 := by
  intro k _ upper lower multiple dvd
  obtain ⟨i, rfl⟩ := multiple
  have check : ∀ j : Fin 26, 4 ≤ j.val →
      ¬ ((12 * j.val) ^ 4 - 1 ∣ 2 ^ (12 * j.val) - 1) := by
    decide +kernel
  have hi : 4 ≤ i := by omega
  exact (check ⟨i, by omega⟩ hi dvd).elim
