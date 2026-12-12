import OMAReductions.R_Erdos273_erdos_273_R3

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R3.H1 := by
  classical
  intro s k B h
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun i : (q : ↥s) × Fin (k q.val) => B i.1.val)).mp
  intro t
  let u := t.image Sigma.fst
  have hu : u.image Subtype.val ⊆ s := by
    intro q hq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq
    exact a.property
  -- Completing each represented label's fiber can only increase the slot count.
  calc
    t.card ≤ (u.sigma fun q => Finset.univ : Finset ((q : ↥s) × Fin (k q.val))).card := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hi, Finset.mem_univ _⟩
    _ = ∑ q ∈ u.image Subtype.val, k q := by
      rw [Finset.card_sigma, Finset.sum_image Subtype.val_injective.injOn]
      simp
    _ ≤ _ := h _ hu
    _ ≤ _ := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_biUnion.mpr ⟨i, hi, hxq⟩
