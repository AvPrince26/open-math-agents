import OMAReductions.R_Erdos101_erdos_101_R60_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R60_H2_R1.H1 := by
  classical
  intro V I E block size
  let S := E.biUnion block
  let C := (univ : Finset (S → Fin 4))
  let extend (c : S → Fin 4) (x : V) := if h : x ∈ S then c ⟨x, h⟩ else 0
  let good (c : S → Fin 4) (i : I) := Set.InjOn (extend c) (block i : Set V)
  have count : ∀ i ∈ E, 3 * C.card ≤ 32 * (C.filter fun c => good c i).card := by
    intro i hi
    have sub : block i ⊆ S := fun x hx => mem_biUnion.mpr ⟨i, hi, hx⟩
    let A := (↥(block i) ≃ Fin 4) × (↥(S \ block i) → Fin 4)
    let paint (a : A) (x : S) : Fin 4 :=
      if h : x.val ∈ block i then a.1 ⟨x, h⟩
      else a.2 ⟨x, mem_sdiff.mpr ⟨x.property, h⟩⟩
    have onBlock (a : A) (x : V) (hx : x ∈ block i) :
        extend (paint a) x = a.1 ⟨x, hx⟩ := by
      simp [extend, paint, sub hx, hx]
    have bound : (univ : Finset A).card ≤ (C.filter fun c => good c i).card := by
      apply card_le_card_of_injOn paint
      · intro a _
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        intro x hx y hy eq
        rw [onBlock a x hx, onBlock a y hy] at eq
        exact congrArg Subtype.val (a.1.injective eq)
      · intro a _ b _ eq
        apply Prod.ext
        · apply Equiv.ext
          intro x
          simpa [paint, x.property] using congrFun eq ⟨x, sub x.property⟩
        · funext x
          obtain ⟨hx, hn⟩ := mem_sdiff.mp x.property
          simpa [paint, hn] using congrFun eq ⟨x, hx⟩
    have e : ↥(block i) ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [size i hi])
    refine le_trans ?_ (Nat.mul_le_mul_left 32 bound)
    have split : S.card = (S \ block i).card + 4 := by
      rw [card_sdiff_of_subset sub, ← size i hi, Nat.sub_add_cancel (card_le_card sub)]
    simp only [C, A, card_univ, Fintype.card_prod, Fintype.card_equiv e,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, size i hi, split, pow_add]
    norm_num [Nat.factorial]
    <;> omega
  by_contra fail
  have small : ∀ c ∈ C, 32 * (E.filter (good c)).card < 3 * E.card := by
    intro c _
    exact lt_of_not_ge fun h => fail ⟨extend c, E.filter (good c), filter_subset _ _, h,
      fun i hi => (mem_filter.mp hi).2⟩
  have lt := sum_lt_sum_of_nonempty (show C.Nonempty from ⟨fun _ => 0, mem_univ _⟩) small
  have le := sum_le_sum count
  have swap : (∑ c ∈ C, (E.filter (good c)).card) =
      ∑ i ∈ E, (C.filter fun c => good c i).card := by
    simp only [Finset.card_filter]
    exact sum_comm
  rw [← mul_sum _ _ 32, swap, sum_const, smul_eq_mul] at lt
  rw [← mul_sum _ _ 32, sum_const, smul_eq_mul] at le
  apply lt.not_ge
  exact (show _ = E.card * (3 * C.card) by ring).trans_le le
