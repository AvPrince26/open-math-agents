import OMAStatements.S_mo_497924

open OMA.S_mo_497924

lemma chart_rel_add (R : Type) [CommRing R] (e d : ℕ)
    (u v : Fin e ⊕ Fin d → R) (i : Fin e) :
    evalRel (u + v) i = evalRel u i + evalRel v i := by
  unfold evalRel
  simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  abel

lemma chart_rel_smul (R : Type) [CommRing R] (e d : ℕ)
    (a : R) (u : Fin e ⊕ Fin d → R) (i : Fin e) :
    evalRel (a • u) i = MvPolynomial.C a * evalRel u i := by
  unfold evalRel
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma chart_fg (R : Type) [CommRing R] (e d : ℕ)
    (K : Submodule R (Fin e ⊕ Fin d → R)) (h : K.FG) :
    (grassIdeal R e d K).FG := by
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h
  let f : Fin n × Fin e → MvPolynomial (Fin e × Fin d) R :=
    fun q => evalRel (g q.1) q.2
  let J := Ideal.span (Set.range f)
  have heq : grassIdeal R e d K = J := by
    unfold grassIdeal
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro p ⟨w, hw, i, rfl⟩
      rw [← hg] at hw
      refine Submodule.span_induction (p := fun x _ => evalRel x i ∈ J) ?_ ?_ ?_ ?_ hw
      · rintro x ⟨k, rfl⟩
        exact Ideal.subset_span ⟨(k, i), rfl⟩
      · simpa [evalRel] using (J.zero_mem : (0 : MvPolynomial (Fin e × Fin d) R) ∈ J)
      · intro x y _ _ hx hy
        rw [chart_rel_add]
        exact J.add_mem hx hy
      · intro a x _ hx
        rw [chart_rel_smul]
        exact J.mul_mem_left _ hx
    · change Ideal.span (Set.range f) ≤ _
      rw [Ideal.span_le]
      rintro p ⟨⟨k, i⟩, rfl⟩
      exact Ideal.subset_span ⟨g k, hg ▸ Submodule.subset_span (Set.mem_range_self k), i, rfl⟩
  rw [heq]
  exact Submodule.fg_def.mpr ⟨Set.range f, Set.finite_range f, rfl⟩

lemma chart_fp (R : Type) [CommRing R] (e d : ℕ)
    (K : Submodule R (Fin e ⊕ Fin d → R)) (h : (grassIdeal R e d K).FG) :
    Algebra.FinitePresentation R (MvPolynomial (Fin e × Fin d) R ⧸ grassIdeal R e d K) := by
  exact Algebra.FinitePresentation.quotient h

lemma chart_eval (R : Type) [CommRing R] (e d : ℕ)
    (K : Submodule R (Fin e ⊕ Fin d → R))
    (B : Type) [CommRing B] [Algebra R B]
    (φ : MvPolynomial (Fin e × Fin d) R →ₐ[R] B) :
    grassIdeal R e d K ≤ RingHom.ker φ.toRingHom ↔
      ∀ w ∈ K, ∀ i : Fin e,
        algebraMap R B (w (Sum.inl i)) +
          ∑ j : Fin d, φ (MvPolynomial.X (i, j)) * algebraMap R B (w (Sum.inr j)) = 0 := by
  have ev (w : Fin e ⊕ Fin d → R) (i : Fin e) :
      φ (evalRel w i) = algebraMap R B (w (Sum.inl i)) +
        ∑ j : Fin d, φ (MvPolynomial.X (i, j)) * algebraMap R B (w (Sum.inr j)) := by
    simp [evalRel]
  rw [grassIdeal, Ideal.span_le]
  constructor
  · intro h w hw i
    rw [← ev]
    exact h ⟨w, hw, i, rfl⟩
  · rintro h p ⟨w, hw, i, rfl⟩
    change φ (evalRel w i) = 0
    rw [ev]
    exact h w hw i

theorem OMA.solution : type_of% @OMA.S_mo_497924.main := by
  intro R _ e d K h
  have hfg := chart_fg R e d K h
  exact ⟨hfg, chart_fp R e d K hfg, chart_eval R e d K⟩
