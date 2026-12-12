import OMAReductions.R_Erdos101_erdos_101_R58_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R58_H2_R1.H1 := by
  classical
  intro α β I E four
  let S := I.biUnion E
  let C := ↥S → Fin 4
  let extend (c : C) (x : α) : Fin 4 := if h : x ∈ S then c ⟨x, h⟩ else 0
  let good (c : C) (i : β) := Set.InjOn (extend c) (E i : Set α)
  have count (i : β) (hi : i ∈ I) :
      3 * Fintype.card C ≤ 32 * (univ.filter fun c => good c i).card := by
    have sub : E i ⊆ S := fun x hx => mem_biUnion.mpr ⟨i, hi, hx⟩
    -- Assign distinct colours on the edge and arbitrary colours elsewhere.
    let D := (↥(E i) ↪ Fin 4) × (↥(S \ E i) → Fin 4)
    let paint (d : D) (x : ↥S) : Fin 4 :=
      if h : x.val ∈ E i then d.1 ⟨x, h⟩ else d.2 ⟨x, mem_sdiff.mpr ⟨x.property, h⟩⟩
    have onEdge (d : D) (x : α) (hx : x ∈ E i) :
        extend (paint d) x = d.1 ⟨x, hx⟩ := by
      simp [extend, paint, sub hx, hx]
    have bound : (univ : Finset D).card ≤ (univ.filter fun c => good c i).card := by
      apply card_le_card_of_injOn paint
      · intro d _
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        intro x hx y hy eq
        rw [onEdge d x hx, onEdge d y hy] at eq
        exact congrArg Subtype.val (d.1.injective eq)
      · intro d _ e _ eq
        apply Prod.ext
        · ext x : 1
          simpa [paint, x.property] using congrFun eq ⟨x, sub x.property⟩
        · funext x
          obtain ⟨hs, hn⟩ := mem_sdiff.mp x.property
          simpa [paint, hn] using congrFun eq ⟨x, hs⟩
    apply le_trans _ (Nat.mul_le_mul_left 32 bound)
    simp only [C, D, card_univ, Fintype.card_prod, Fintype.card_embedding_eq,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_sdiff_of_subset sub, four i hi]
    have h := card_le_card sub
    rw [four i hi] at h
    have pow : 4 ^ S.card = (4 : ℕ) ^ (S.card - 4) * 4 ^ 4 := by
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [pow]
    norm_num [Nat.descFactorial]
    <;> omega
  let J (c : C) := I.filter (good c)
  have avg : ∑ _c : C, 3 * I.card ≤ ∑ c : C, 32 * (J c).card := by
    calc
      _ = ∑ _i ∈ I, 3 * Fintype.card C := by simp only [sum_const, smul_eq_mul, card_univ]; ring
      _ ≤ ∑ i ∈ I, 32 * (univ.filter fun c => good c i).card := sum_le_sum count
      _ = _ := by
        simp only [J,  card_eq_sum_ones, sum_filter, mul_sum]
        rw [sum_comm]
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty avg
  exact ⟨extend c, J c, filter_subset _ _, fun i hi => (mem_filter.mp hi).2, hc⟩
