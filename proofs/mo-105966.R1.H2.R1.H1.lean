import OMAReductions.R_mo_105966_R1_H2_R1


theorem OMA.solution : OMA.R_mo_105966_R1_H2_R1.H1 := by
  rintro K _ g ⟨F, hFne, hdeg0, heval⟩
  have hFC : F = Polynomial.C (F.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg0)
  have hc0_ne : F.coeff 0 ≠ 0 := by
    intro h0
    apply hFne
    rw [hFC, h0, map_zero]
  rw [hFC, Polynomial.map_C, Polynomial.eval_C] at heval
  apply hc0_ne
  ext n
  have hcoeff := congrArg (PowerSeries.coeff n) heval
  simpa using hcoeff
