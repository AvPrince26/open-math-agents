import OMAReductions.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H1_R1.H1 := by
  rintro m w hm _ ⟨s, rfl⟩ _ h3 h5 _ hc _ _
  have h3s := (by decide : Nat.Prime 3).dvd_of_dvd_pow (n := 2) (by rwa [sq])
  have h5s := (by decide : Nat.Prime 5).dvd_of_dvd_pow (n := 2) (by rwa [sq])
  have hs : s < 18 := by
    by_contra! h
    exact (show ¬ 18 * 18 ≤ 300 by decide) ((Nat.mul_le_mul h h).trans hm)
  rcases show s = 0 ∨ s = 15 by omega with rfl | rfl
  · simp at hc
  · rw [← sq, Nat.primeFactors_pow _ (by decide), show 15 = 3 * 5 by rfl,
      Nat.primeFactors_mul (by decide) (by decide),
      (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 5).primeFactors] at hc
    exact (by decide : ¬ 3 ≤ (({3} : Finset ℕ) ∪ {5}).card) hc
