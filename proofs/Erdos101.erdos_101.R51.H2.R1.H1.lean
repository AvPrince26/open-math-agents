import OMAReductions.R_Erdos101_erdos_101_R51_H2_R1

open EuclideanGeometry SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R51_H2_R1.H1 := by
  intro ε hε
  have hb := triangleRemovalBound_pos (half_pos hε)
  refine ⟨triangleRemovalBound (ε / 2) / 2, half_pos hb, 1, ?_⟩
  intro S E hs sym irr ht
  let G : SimpleGraph S :=
    { Adj := fun x y => E x y
      symm := ⟨fun x y => sym x y⟩
      loopless := ⟨fun x => irr x⟩ }
  let T := (S ×ˢ (S ×ˢ S)).filter fun t =>
    E t.1 t.2.1 ∧ E t.2.1 t.2.2 ∧ E t.2.2 t.1
  have hc : (G.cliqueFinset 3).card ≤ T.card := by
    apply Finset.card_le_card_of_surjOn (fun t : ℝ² × ℝ² × ℝ² =>
      S.attach.filter fun v => v.val = t.1 ∨ v.val = t.2.1 ∨ v.val = t.2.2)
    intro s h
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ :=
      is3Clique_iff.mp (mem_cliqueFinset_iff.mp h)
    refine ⟨(a.val,b.val,c.val), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨a.property, Finset.mem_product.mpr
        ⟨b.property,c.property⟩⟩, hab,hbc,hac.symm⟩, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff]
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card from hs)
  have hsmall : ((G.cliqueFinset 3).card : ℝ) <
      triangleRemovalBound (ε / 2) * (Fintype.card S : ℝ) ^ 3 := by
    rw [Fintype.card_coe]
    exact lt_of_le_of_lt ((Nat.cast_le.mpr hc).trans ht)
      (mul_lt_mul_of_pos_right (half_lt_self hb) (pow_pos hp 3))
  obtain ⟨H,hHG,inst,hcost,hfree⟩ := triangle_removal hsmall
  let f : (G \ H).Dart → ℝ² × ℝ² := fun d => (d.fst.val,d.snd.val)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · have hsub := edgeFinset_mono hHG
    have bound : (Finset.univ.image f).card ≤ 2 * (G.edgeFinset.card - H.edgeFinset.card) := by
      apply Finset.card_image_le.trans
      rw [Finset.card_univ, dart_card_eq_twice_card_edges]
      rw [← Finset.card_sdiff_of_subset hsub]
      apply Nat.mul_le_mul_left
      apply Finset.card_le_card
      intro e he
      rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset]
      have liftMem (A : Set (Sym2 S)) [Fintype A] (ha : e ∈ A.toFinset) : e ∈ A :=
        Set.mem_toFinset.mp ha
      have hm := @liftMem (G \ H).edgeSet ((G \ H).fintypeEdgeSet) he
      rw [edgeSet_sdiff] at hm
      exact hm
    apply (Nat.cast_le (α := ℝ) |>.mpr bound).trans
    rw [Nat.cast_mul, Nat.cast_sub (Finset.card_le_card hsub)]
    rw [Fintype.card_coe, Nat.cast_pow] at hcost
    norm_num
    linarith
  · intro x hx y hy z hz hxy hyz hzx
    have hit (a b : S) (hab : G.Adj a b) (hn : ¬ H.Adj a b) :
        (a.val,b.val) ∈ Finset.univ.image f :=
      Finset.mem_image.mpr ⟨⟨(a,b),hab,hn⟩, Finset.mem_univ _, rfl⟩
    let a : S := ⟨x,hx⟩
    let b : S := ⟨y,hy⟩
    let c : S := ⟨z,hz⟩
    by_cases h : H.Adj a b
    · by_cases k : H.Adj b c
      · by_cases l : H.Adj c a
        · exact (hfree {a,b,c} (is3Clique_triple_iff.mpr ⟨h,l.symm,k⟩)).elim
        · exact Or.inr (Or.inr (hit c a hzx l))
      · exact Or.inr (Or.inl (hit b c hyz k))
    · exact Or.inl (hit a b hxy h)
