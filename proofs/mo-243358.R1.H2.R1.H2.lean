import OMAReductions.R_mo_243358_R1_H2_R1

/-!
The one-cross condition makes the three projections injective and rules
out any unintended triangle in the graph of the three projections.
-/

open Finset SimpleGraph.TripartiteFromTriangles

theorem OMA.solution : OMA.R_mo_243358_R1_H2_R1.H2 := by
  classical
  intro A E _ _ x y z h
  let f (i : E) := (x i, y i, z i)
  let t := univ.image f
  have get {a b c : A} (m : (a, b, c) ∈ t) :
      ∃ i : E, x i = a ∧ y i = b ∧ z i = c := by
    obtain ⟨i, _, eq⟩ := mem_image.mp m
    exact ⟨i, by simpa only [f, Prod.mk.injEq] using eq⟩
  have inj : Function.Injective f := by
    intro i j eq
    have xy : x i = x j ∧ y i = y j ∧ z i = z j := by
      simpa only [f, Prod.mk.injEq] using eq
    exact (h i i j rfl xy.1 xy.2.1).2
  have count : t.card = Fintype.card E :=
    (card_image_of_injective univ inj).trans card_univ
  letI : ExplicitDisjoint t :=
    { inj₀ := by
        intro a b c a' m m'
        obtain ⟨i, xi, yi, zi⟩ := get m
        obtain ⟨j, xj, yj, zj⟩ := get m'
        have ij := (h i j i (zi.trans zj.symm) rfl (yj.trans yi.symm)).1
        exact xi.symm.trans ((congrArg x ij).trans xj)
      inj₁ := by
        intro a b c b' m m'
        obtain ⟨i, xi, yi, zi⟩ := get m
        obtain ⟨j, xj, yj, zj⟩ := get m'
        have ij := (h i j j (zi.trans zj.symm) (xi.trans xj.symm) rfl).1
        exact yi.symm.trans ((congrArg y ij).trans yj)
      inj₂ := by
        intro a b c c' m m'
        obtain ⟨i, xi, yi, zi⟩ := get m
        obtain ⟨j, xj, yj, zj⟩ := get m'
        have ij := (h i i j rfl (xi.trans xj.symm) (yi.trans yj.symm)).2
        exact zi.symm.trans ((congrArg z ij).trans zj) }
  letI : NoAccidental t :=
    { eq_or_eq_or_eq := by
        intro a a' b b' c c' m₁ m₂ m₃
        obtain ⟨j, xj, yj, zj⟩ := get m₁
        obtain ⟨i, xi, yi, zi⟩ := get m₂
        obtain ⟨k, xk, yk, zk⟩ := get m₃
        have ij := (h i j k (zi.trans zj.symm) (xi.trans xk.symm) (yj.trans yk.symm)).1
        exact Or.inl (xi.symm.trans ((congrArg x ij).trans xj)) }
  have size : Fintype.card (A ⊕ A ⊕ A) = 3 * Fintype.card A := by
    simp only [Fintype.card_sum]
    omega
  calc
    Fintype.card E = t.card := count.symm
    _ = ((graph t).cliqueFinset 3).card := (card_triangles t).symm
    _ ≤ ruzsaSzemerediNumber (A ⊕ A ⊕ A) := (locallyLinear t).le_ruzsaSzemerediNumber
    _ = ruzsaSzemerediNumberNat (3 * Fintype.card A) := by
      rw [← size, ruzsaSzemerediNumberNat_card]
