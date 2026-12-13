import OMAReductions.R_Erdos813_erdos_813_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos813_erdos_813_R1_H2_R1.H2 := by
  classical
  intro n B hB hne
  let pick : ↥B → Fin (2 * n) := fun S => (hne S.val S.property).choose
  let removed := B.attach.image pick
  let survivors := Finset.univ \ removed
  have hr : removed.card ≤ n := by
    exact Finset.card_image_le.trans (by simpa using hB)
  have hs : Fintype.card (Fin n) ≤ Fintype.card ↥survivors := by
    rw [Fintype.card_fin, Fintype.card_coe]
    unfold survivors
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
  let f := e.trans (Function.Embedding.subtype fun x => x ∈ survivors)
  refine ⟨f, ?_⟩
  intro A hA
  let S : ↥B := ⟨A.map f, hA⟩
  have hp : pick S ∈ A.map f := (hne _ hA).choose_spec
  have hd : pick S ∈ removed := Finset.mem_image_of_mem pick (Finset.mem_attach B S)
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hp
  exact (Finset.mem_sdiff.mp (e i).property).2 (hi.symm ▸ hd : f i ∈ removed)
