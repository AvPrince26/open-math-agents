import OMAReductions.R_Erdos101_erdos_101_R56_H2_R1

open scoped Classical
open Finset

private theorem averageFour {α β : Type} (B : Finset β) (E : β → Finset α)
    (h : ∀ b ∈ B, (E b).card = 4) :
    ∃ c : α → Fin 4, B.card ≤ 16 * (B.filter fun b => Set.InjOn c (E b)).card := by
  let S := B.biUnion E
  let C := (univ : Finset (↥S → Fin 4))
  let extend := fun (c : ↥S → Fin 4) (x : α) => if hx : x ∈ S then c ⟨x,hx⟩ else 0
  let good := fun (c : ↥S → Fin 4) (b : β) => Set.InjOn (extend c) (E b)
  have bound : ∀ b ∈ B, C.card ≤ 16 * (C.filter fun c => good c b).card := by
    intro b hb
    let A := E b
    have ha : A.card = 4 := h b hb
    have sub : A ⊆ S := fun x hx => mem_biUnion.mpr ⟨b,hb,hx⟩
    let D := (↥A ≃ Fin 4) × (↥(S \ A) → Fin 4)
    let paint := fun (d : D) (x : ↥S) =>
      if hx : x.val ∈ A then d.1 ⟨x.val,hx⟩
      else d.2 ⟨x.val,mem_sdiff.mpr ⟨x.property,hx⟩⟩
    have onA (d : D) (x : α) (hx : x ∈ A) :
        extend (paint d) x = d.1 ⟨x,hx⟩ := by
      simp [extend, paint, sub hx, hx]
    have count : (univ : Finset D).card ≤ (C.filter fun c => good c b).card := by
      apply card_le_card_of_injOn paint
      · intro d _
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        intro x hx y hy he
        rw [onA d x hx, onA d y hy] at he
        exact congrArg Subtype.val (d.1.injective he)
      · intro d _ e _ he
        apply Prod.ext
        · apply Equiv.ext
          intro x
          exact (onA d x x.property).symm.trans (he ▸ onA e x x.property)
        · funext x
          obtain ⟨hs,hn⟩ := mem_sdiff.mp x.property
          simpa [paint,hn] using congrFun he ⟨x.val,hs⟩
    have eqv : ↥A ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using ha)
    simp only [D, card_univ, Fintype.card_prod, Fintype.card_equiv eqv,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ha] at count
    have size : S.card = 4 + (S \ A).card := by
      have := card_le_card sub
      rw [card_sdiff_of_subset sub]
      omega
    simp only [C, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      size, pow_add]
    norm_num [Nat.factorial, C] at count ⊢
    omega
  by_contra! bad
  have lt : (∑ c ∈ C, 16 * (B.filter (good c)).card) < ∑ _c ∈ C, B.card :=
    sum_lt_sum_of_nonempty (show C.Nonempty from univ_nonempty) fun c _ => bad (extend c)
  have le := sum_le_sum bound
  have indicator {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by simp
  simp only [indicator, ← mul_sum] at lt le
  rw [sum_comm] at lt
  simp only [sum_const, smul_eq_mul] at lt le
  exact lt.not_ge (by simpa [mul_comm] using le)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R56_H2_R1.H1 := by
  intro B E h
  exact averageFour B E h
