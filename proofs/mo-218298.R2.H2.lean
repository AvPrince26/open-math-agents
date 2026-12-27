import OMAReductions.R_mo_218298_R2

/-!
# Proof of `mo-218298.R2.H2`: countability of `AlgebraicClosure ℚ`

The algebraic closure of `ℚ` is countable because every element is a root of a nonzero
polynomial in the countable ring `ℚ[X]`, and each nonzero polynomial has finitely many roots.
-/

theorem OMA.solution : OMA.R_mo_218298_R2.H2 := by
  classical
  unfold OMA.R_mo_218298_R2.H2
  have hc : Countable (AlgebraicClosure ℚ) := by
    have hpoly : Countable (Polynomial ℚ) := by
      let f : Polynomial ℚ → List (ℕ × ℚ) :=
        fun p => (List.range (p.natDegree + 1)).map fun n => (n, p.coeff n)
      have hfinj : Function.Injective f := by
        intro p q hpq
        ext n
        by_cases hp : n < p.natDegree + 1
        · by_cases hq : n < q.natDegree + 1
          · have hlen : p.natDegree + 1 = q.natDegree + 1 := by
              have := congrArg List.length hpq
              simpa [f] using this
            have hget := congrArg (fun l : List (ℕ × ℚ) => l[n]?) hpq
            simp [f, hp, hq] at hget
            exact hget
          · have hlen : p.natDegree + 1 = q.natDegree + 1 := by
              have := congrArg List.length hpq
              simpa [f] using this
            omega
        · by_cases hq : n < q.natDegree + 1
          · have hlen : p.natDegree + 1 = q.natDegree + 1 := by
              have := congrArg List.length hpq
              simpa [f] using this
            omega
          · have h1 : p.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have h2 : q.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [h1, h2]
      exact hfinj.countable
    have : Countable (Polynomial ℚ) := hpoly
    have : Countable {q : Polynomial ℚ // q ≠ 0} := Subtype.countable
    have hsub : Set.univ ⊆ ⋃ p : {q : Polynomial ℚ // q ≠ 0},
        ((p.1.aroots (AlgebraicClosure ℚ)).toFinset : Set (AlgebraicClosure ℚ)) := by
      intro x _
      have hint : IsIntegral ℚ x := ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
      have hne : minpoly ℚ x ≠ 0 := minpoly.ne_zero hint
      refine Set.mem_iUnion.mpr ⟨⟨minpoly ℚ x, hne⟩, ?_⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_aroots]
      exact ⟨hne, minpoly.aeval ℚ x⟩
    have hunion : (⋃ p : {q : Polynomial ℚ // q ≠ 0},
        ((p.1.aroots (AlgebraicClosure ℚ)).toFinset : Set (AlgebraicClosure ℚ))).Countable :=
      Set.countable_iUnion fun p => Finset.countable_toSet _
    exact Set.countable_univ_iff.mp (hunion.mono hsub)
  exact exists_surjective_nat (AlgebraicClosure ℚ)
