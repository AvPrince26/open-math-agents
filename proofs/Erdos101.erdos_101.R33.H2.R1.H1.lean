import OMAReductions.R_Erdos101_erdos_101_R33_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R33_H2_R1.H1 := by
  classical
  intro X I E f hf
  let U := E.biUnion f
  let C := (univ : Finset (↥U → Fin 4))
  let extend := fun (c : ↥U → Fin 4) (x : X) => if h : x ∈ U then c ⟨x,h⟩ else 0
  let good := fun c i => Set.InjOn (extend c) (f i : Set X)
  have bound : ∀ i ∈ E, C.card ≤ 16 * (C.filter fun c => good c i).card := by
    intro i hi
    have sub : f i ⊆ U := fun x hx => mem_biUnion.mpr ⟨i, hi, hx⟩
    let D := U \ f i
    let P := (↥(f i) ≃ Fin 4) × (↥D → Fin 4)
    let paint := fun (p : P) (x : ↥U) =>
      if h : x.val ∈ f i then p.1 ⟨x.val,h⟩ else p.2 ⟨x.val,mem_sdiff.mpr ⟨x.property,h⟩⟩
    have count : (univ : Finset P).card ≤ (C.filter fun c => good c i).card := by
      apply card_le_card_of_injOn paint
      · intro p _
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        intro x hx y hy he
        change x ∈ f i at hx
        change y ∈ f i at hy
        simp only [extend, dif_pos (sub hx), dif_pos (sub hy), paint, dif_pos hx,
          dif_pos hy] at he
        exact congrArg Subtype.val (p.1.injective he)
      · intro p _ q _ he
        apply Prod.ext
        · apply Equiv.ext
          intro x
          have hh := congrFun he ⟨x.val, sub x.property⟩
          simpa only [paint, dif_pos x.property] using hh
        · funext x
          obtain ⟨hu,hn⟩ := mem_sdiff.mp x.property
          have hh := congrFun he ⟨x.val, hu⟩
          simpa only [paint, dif_neg hn] using hh
    refine le_trans ?_ (Nat.mul_le_mul_left 16 count)
    have e : ↥(f i) ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [hf i hi])
    have hu : U.card = D.card + 4 := by
      simpa only [hf i hi] using (card_sdiff_add_card_eq_card sub).symm
    unfold C P
    rw [card_univ, card_univ, Fintype.card_prod, Fintype.card_equiv e,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_coe, hu, pow_add]
    norm_num [hf i hi, Nat.factorial]
    <;> omega
  let A := fun c => E.filter (good c)
  obtain ⟨c, _, hm⟩ := exists_max_image C (fun d => (A d).card)
    ⟨fun _ => 0, mem_univ _⟩
  refine ⟨extend c, A c, filter_subset _ _, ?_, fun i hi => (mem_filter.mp hi).2⟩
  have swap : (∑ i ∈ E, (C.filter fun d => good d i).card) =
      ∑ d ∈ C, (A d).card := by
    unfold A
    simp only [Finset.card_filter]
    exact sum_comm
  have hp : 0 < C.card := card_pos.mpr ⟨fun _ => 0, mem_univ _⟩
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    E.card * C.card = ∑ _i ∈ E, C.card := by simp
    _ ≤ ∑ i ∈ E, 16 * (C.filter fun d => good d i).card := sum_le_sum bound
    _ = 16 * ∑ d ∈ C, (A d).card := by rw [← mul_sum, swap]
    _ ≤ 16 * ∑ _d ∈ C, (A c).card := Nat.mul_le_mul_left _ (sum_le_sum hm)
    _ = 16 * (A c).card * C.card := by rw [sum_const, smul_eq_mul]; ring
