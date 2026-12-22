import OMAReductions.R_mo_203667_R1_H2_R1


theorem OMA.solution : OMA.R_mo_203667_R1_H2_R1.H1 := by
  intro G _ K _ a b hmon hab
  rcases hmon with ⟨g, c, rfl⟩ | ⟨g, c, rfl⟩
  · by_cases hc : c = 0
    · subst hc; exact Or.inl (by simp)
    · have hinv : MonoidAlgebra.single g⁻¹ c⁻¹ * MonoidAlgebra.single g c =
          (1 : MonoidAlgebra K G) := by
        rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, inv_mul_cancel₀ hc,
          MonoidAlgebra.one_def]
      have hb0 : b = 0 := by
        calc b = (1 : MonoidAlgebra K G) * b := (one_mul b).symm
          _ = (MonoidAlgebra.single g⁻¹ c⁻¹ * MonoidAlgebra.single g c) * b := by rw [hinv]
          _ = MonoidAlgebra.single g⁻¹ c⁻¹ * (MonoidAlgebra.single g c * b) := by rw [mul_assoc]
          _ = 0 := by rw [hab, mul_zero]
      exact Or.inr hb0
  · by_cases hc : c = 0
    · subst hc; exact Or.inr (by simp)
    · have hinv : MonoidAlgebra.single g c * MonoidAlgebra.single g⁻¹ c⁻¹ =
          (1 : MonoidAlgebra K G) := by
        rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_inv_cancel₀ hc,
          MonoidAlgebra.one_def]
      have ha0 : a = 0 := by
        calc a = a * (1 : MonoidAlgebra K G) := (mul_one a).symm
          _ = a * (MonoidAlgebra.single g c * MonoidAlgebra.single g⁻¹ c⁻¹) := by rw [hinv]
          _ = (a * MonoidAlgebra.single g c) * MonoidAlgebra.single g⁻¹ c⁻¹ := by rw [mul_assoc]
          _ = 0 := by rw [hab, zero_mul]
      exact Or.inl ha0
