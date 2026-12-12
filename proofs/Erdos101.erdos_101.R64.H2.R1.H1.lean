import OMAReductions.R_Erdos101_erdos_101_R64_H2_R1

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R64_H2_R1.H1 := by
  intro B E four
  let S := B.biUnion E
  let extend (f : S → Fin 4) (x : ℝ²) := if h : x ∈ S then f ⟨x, h⟩ else 0
  let good (f : S → Fin 4) (L : AffineSubspace ℝ ℝ²) :=
    ∀ i : Fin 4, ∃ p ∈ E L, extend f p = i
  let U := (univ : Finset (S → Fin 4))
  have count : ∀ L ∈ B, 3 * U.card ≤ 32 * (U.filter fun f => good f L).card := by
    intro L hL
    let P (x : S) := x.val ∈ E L
    let A := {x : S // P x}
    let D := {x : S // ¬ P x} → Fin 4
    have sub : E L ⊆ S := fun _ hx => mem_biUnion.mpr ⟨L, hL, hx⟩
    let e : A ≃ ↥(E L) := Equiv.subtypeSubtypeEquivSubtype
      (p := fun x => x ∈ S) (q := fun x => x ∈ E L) (fun hx => sub hx)
    have ha : Fintype.card A = 4 := by
      rw [Fintype.card_congr e, Fintype.card_coe, four L hL]
    let split : (S → Fin 4) ≃ (A → Fin 4) × D :=
      Equiv.piEquivPiSubtypeProd P (fun _ => Fin 4)
    let F (z : (A ≃ Fin 4) × D) := split.symm (z.1, z.2)
    have inj : Function.Injective F := by
      intro z w h
      have eq := split.symm.injective h
      exact Prod.ext (Equiv.ext (congrFun (congrArg Prod.fst eq))) (congrArg (fun p : (A → Fin 4) × D => p.2) eq)
    have incl : univ.image F ⊆ U.filter (fun f => good f L) := by
      intro f hf
      obtain ⟨z, _, rfl⟩ := mem_image.mp hf
      refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
      obtain ⟨x, hx⟩ := z.1.surjective i
      refine ⟨x.val.val, x.property, ?_⟩
      have res : split (F z) = (⇑z.1, z.2) := split.apply_symm_apply _
      have val : F z x.val = z.1 x := congrFun (congrArg Prod.fst res) x
      simpa only [extend, dif_pos x.val.property] using val.trans hx
    have lower := card_le_card incl
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_prod,
      Fintype.card_equiv (Fintype.equivOfCardEq (by simp [ha]) : A ≃ Fin 4), ha] at lower
    apply le_trans _ (Nat.mul_le_mul_left 32 lower)
    unfold U
    rw [card_univ, Fintype.card_congr split, Fintype.card_prod, Fintype.card_fun,
      ha, Fintype.card_fin]
    norm_num [Nat.factorial, ← mul_assoc]
  by_contra fail
  have small : ∀ f ∈ U, 32 * (B.filter (good f)).card < 3 * B.card := by
    intro f _
    exact lt_of_not_ge fun h => fail ⟨extend f, B.filter (good f), filter_subset _ _,
      h, fun _ hL => (mem_filter.mp hL).2⟩
  have lt := sum_lt_sum_of_nonempty (show U.Nonempty from univ_nonempty) small
  have le := sum_le_sum count
  have swap : (∑ f ∈ U, (B.filter (good f)).card) =
      ∑ L ∈ B, (U.filter fun f => good f L).card := by
    have ind {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
        (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    simp only [ind]
    exact sum_comm
  rw [← mul_sum, swap, sum_const, smul_eq_mul] at lt
  rw [sum_const, smul_eq_mul, ← mul_sum] at le
  rw [show U.card * (3 * B.card) = B.card * (3 * U.card) by ring] at lt
  exact (not_lt_of_ge le) lt
