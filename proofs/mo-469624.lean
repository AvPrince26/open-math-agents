import OMAStatements.S_mo_469624

theorem OMA.solution : type_of% @OMA.S_mo_469624.main := by
  intro E _ _ _ _ _ _ _ G _ _ ρ x y hxy
  have := Fintype.ofFinite G
  have act : ∀ (g h : G) (z : E), ρ g (ρ h z) = ρ (g * h) z := by
    intro g h z
    rw [map_mul]
    rfl
  have one : ∀ z : E, ρ 1 z = z := by
    intro z
    rw [map_one]
    rfl
  have sep : ∀ p : G × G, ∃ l : E →L[ℝ] ℝ, l (ρ p.1 x - ρ p.2 y) ≠ 0 := by
    intro p
    apply SeparatingDual.exists_ne_zero
    intro h
    have h' : ρ p.1 x = ρ p.2 y := sub_eq_zero.mp h
    have := congrArg (ρ p.1⁻¹) h'
    rw [act, act, inv_mul_cancel, one] at this
    exact hxy _ this.symm
  choose l hl using sep
  let L : E →L[ℝ] (G × (G × G) → ℝ) :=
    ContinuousLinearMap.pi (fun j => (l j.2).comp (ρ j.1))
  let φ : (G × (G × G) → ℝ) → ℝ := fun v =>
    ∑ h : G, ∏ g : G, ∑ p : G × G, (v (h, p) - l p (ρ g y)) ^ 2
  let F : E → ℝ := fun z => ∏ g : G, ∑ p : G × G, (l p z - l p (ρ g y)) ^ 2
  have hφ : ∀ z, φ (L z) = ∑ h : G, F (ρ h z) := fun z => rfl
  have F0 : ∀ z, 0 ≤ F z := fun z =>
    Finset.prod_nonneg fun g _ => Finset.sum_nonneg fun p _ => sq_nonneg _
  refine ⟨G × (G × G), inferInstance, L, φ, ?_, ?_, ?_, ?_, ?_⟩
  · refine ContDiff.sum fun h _ => contDiff_prod fun g _ => ContDiff.sum fun p _ => ?_
    exact ((contDiff_apply ℝ ℝ (h, p)).sub contDiff_const).pow 2
  · intro g z
    rw [hφ, hφ]
    have e : ∀ h, F (ρ h (ρ g z)) = F (ρ (Equiv.mulRight g h) z) := fun h => by
      rw [act]
      rfl
    simp only [e]
    exact Equiv.sum_comp (Equiv.mulRight g) (fun h => F (ρ h z))
  · intro z
    rw [hφ]
    exact Finset.sum_nonneg fun h _ => F0 _
  · rw [hφ]
    refine Finset.sum_eq_zero fun h _ => ?_
    refine Finset.prod_eq_zero (Finset.mem_univ h) ?_
    simp
  · rw [hφ]
    refine Finset.sum_pos (fun h _ => ?_) ⟨1, Finset.mem_univ _⟩
    refine Finset.prod_pos fun g _ => ?_
    refine Finset.sum_pos' (fun p _ => sq_nonneg _) ⟨(h, g), Finset.mem_univ _, ?_⟩
    have := hl (h, g)
    rw [map_sub] at this
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 this))
