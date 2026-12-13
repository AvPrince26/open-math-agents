import OMAReductions.R_Erdos640_erdos_640_R2_H2_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos640_erdos_640_R2_H2_R1.H1 := by
  intro k hk n G t ht
  let m := 2 * k - 2
  have hm : m + 3 = 2 * k + 1 := by unfold m; omega
  let e : Fin (m + 3) ≃ ↥t := (Fintype.equivFinOfCardEq
    (show Fintype.card ↥t = m + 3 by rw [Fintype.card_coe, ht.card_eq, hm])).symm
  let f : cycleGraph (m + 3) →g G :=
    ⟨fun i => (e i).val, fun {i j} h => ht.isClique (e i).property (e j).property
      (fun he => h.ne (e.injective (Subtype.ext he)))⟩
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let p := (cycleGraph.cycle m).map f
  have hp : p.IsCycle :=
    (Walk.isCycle_map_iff_of_injective hf).mpr cycleGraph.isCycle_cycle
  have hl : p.length = 2 * k + 1 := by simp [p, hm]
  refine ⟨_, p, hp, ⟨k, hl⟩, ?_⟩
  have hsub : ∀ x ∈ p.support, x ∈ t := by
    intro x hx
    simp only [p, Walk.support_map] at hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact (e i).property
  let s := p.support.tail.toFinset
  have hs : ∀ x : ↥s, x.val ∈ p.support :=
    fun x => List.mem_of_mem_tail (List.mem_toFinset.mp x.property)
  refine le_chromaticNumber_of_pairwise_adj ?_ (fun x : ↥s => ⟨x.val, hs x⟩) ?_
  · rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    unfold s
    rw [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, Walk.length_support, hl]
    omega
  · intro x y h
    exact ht.isClique (hsub _ (hs x)) (hsub _ (hs y)) (fun he => h (Subtype.ext he))
