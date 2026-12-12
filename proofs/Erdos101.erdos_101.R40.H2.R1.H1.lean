import OMAReductions.R_Erdos101_erdos_101_R40_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R40_H2_R1.H1 := by
  classical
  intro α β E edge four
  let S := E.biUnion edge
  let C := (↥S → Fin 4)
  let extend := fun (c : C) (x : α) => if h : x ∈ S then c ⟨x,h⟩ else 0
  let good := fun (c : C) (e : β) => Set.InjOn (extend c) (edge e : Set α)
  let A : Finset C := univ
  have localBound (e : β) (he : e ∈ E) :
      A.card ≤ 16 * (A.filter (fun c => good c e)).card := by
    let T := edge e
    have sub : T ⊆ S := fun x hx => mem_biUnion.mpr ⟨e, he, hx⟩
    have ht : T.card = 4 := four e he
    let R := S \ T
    let D := (↥T ≃ Fin 4) × (↥R → Fin 4)
    let paint := fun (d : D) (x : ↥S) =>
      if h : x.val ∈ T then d.1 ⟨x.val,h⟩ else d.2 ⟨x.val, mem_sdiff.mpr ⟨x.prop,h⟩⟩
    have ok (d : D) : good (paint d) e := by
      intro x hx y hy eq
      change x ∈ T at hx
      change y ∈ T at hy
      simp only [extend, dif_pos (sub hx), dif_pos (sub hy), paint, dif_pos hx,
        dif_pos hy] at eq
      exact congrArg Subtype.val (d.1.injective eq)
    let f : D → {c : C // good c e} := fun d => ⟨paint d, ok d⟩
    have inj : Function.Injective f := by
      intro a b h
      have eq : paint a = paint b := congrArg Subtype.val h
      apply Prod.ext
      · apply Equiv.ext
        intro x
        simpa only [paint, dif_pos x.prop] using congrFun eq ⟨x.val, sub x.prop⟩
      · funext x
        obtain ⟨hs, hn⟩ := mem_sdiff.mp x.prop
        simpa only [paint, dif_neg hn] using congrFun eq ⟨x.val, hs⟩
    have bound := Fintype.card_le_of_injective f inj
    have equiv : ↥T ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [ht])
    rw [Fintype.card_subtype] at bound
    apply le_trans _ (Nat.mul_le_mul_left 16 bound)
    change (univ : Finset (↥S → Fin 4)).card ≤
      16 * Fintype.card ((↥T ≃ Fin 4) × (↥R → Fin 4))
    rw [card_univ, Fintype.card_prod, Fintype.card_equiv equiv,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, ht]
    have size : S.card = R.card + 4 := by
      have le := card_le_card sub
      unfold R
      rw [card_sdiff_of_subset sub]
      omega
    rw [size, pow_add]
    norm_num [Nat.factorial]
    omega
  let F := fun c => E.filter (good c)
  obtain ⟨c, _, best⟩ := exists_max_image A (fun c => (F c).card)
    (show (univ : Finset C).Nonempty from univ_nonempty)
  refine ⟨extend c, F c, filter_subset _ _, ?_, fun e he => (mem_filter.mp he).2⟩
  have pos : 0 < A.card := card_pos.mpr univ_nonempty
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    E.card * A.card = ∑ _e ∈ E, A.card := by simp
    _ ≤ ∑ e ∈ E, 16 * (A.filter (fun d => good d e)).card := sum_le_sum localBound
    _ = 16 * ∑ d ∈ A, (F d).card := by
      rw [← mul_sum]
      have count {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
          (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by simp
      simp only [F, count]
      rw [sum_comm]
    _ ≤ 16 * ∑ _d ∈ A, (F c).card := Nat.mul_le_mul_left _ (sum_le_sum best)
    _ = 16 * (F c).card * A.card := by simp [mul_comm, mul_assoc, mul_left_comm]
