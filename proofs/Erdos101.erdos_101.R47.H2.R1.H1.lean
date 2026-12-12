import OMAReductions.R_Erdos101_erdos_101_R47_H2_R1

open scoped Classical
open Finset
open EuclideanGeometry

private theorem countRainbow {α : Type} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (four : Fintype.card {x // P x} = 4) :
    Fintype.card (α → Fin 4) ≤ 16 *
      (univ.filter (fun c : α → Fin 4 => ∀ i, ∃ x, P x ∧ c x = i)).card := by
  let A := ({x // P x} ≃ Fin 4) × ({x // ¬ P x} → Fin 4)
  let f : A → α → Fin 4 := fun a x =>
    if h : P x then a.1 ⟨x, h⟩ else a.2 ⟨x, h⟩
  have inj : Function.Injective f := by
    intro a b h
    apply Prod.ext
    · apply Equiv.ext
      intro x
      simpa [f, x.property] using congrFun h x.val
    · funext x
      simpa [f, x.property] using congrFun h x.val
  apply le_trans _ (Nat.mul_le_mul_left 16
    (card_le_card_of_injOn (s := (univ : Finset A)) f (by
      intro a _
      refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
      let x := a.1.symm i
      exact ⟨x.val, x.property, by simp [f, x.property, x]⟩) inj.injOn))
  have e := Fintype.equivFinOfCardEq four
  have sz := Fintype.card_subtype_le P
  rw [four] at sz
  unfold A
  rw [card_univ, Fintype.card_prod, Fintype.card_equiv e, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_subtype_compl, four, Fintype.card_fin]
  calc
    _ = 4 ^ 4 * 4 ^ (Fintype.card α - 4) := by
      rw [← pow_add, Nat.add_sub_of_le sz]
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)

private theorem averageRainbow {α β : Type} [Fintype α] [Nonempty α]
    (B : Finset β) (R : α → β → Prop)
    (bound : ∀ L ∈ B, Fintype.card α ≤ 16 *
      (univ.filter (fun c => R c L)).card) :
    ∃ c, B.card ≤ 16 * (B.filter (R c)).card := by
  let C := (univ : Finset α)
  have avg : C.card * B.card ≤ ∑ c ∈ C, 16 * (B.filter (R c)).card := by
    rw [← Finset.mul_sum]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.mul_sum, mul_comm C.card, ← smul_eq_mul,
      ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro L hl
    simpa only [C, card_univ, card_filter] using bound L hl
  by_contra! bad
  have lt := Finset.sum_lt_sum_of_nonempty (s := C) univ_nonempty
    (fun c _ => bad c)
  exact (not_lt_of_ge avg) (by simpa using lt)

private theorem colorIncidence {X Y : Type} (S : Finset X) (B : Finset Y)
    (I : X → Y → Prop) [∀ y, DecidablePred (fun x => I x y)]
    (h : ∀ L ∈ B, (S.filter (fun x => I x L)).card = 4) :
    ∃ (c : X → Fin 4) (D : Finset Y), D ⊆ B ∧ B.card ≤ 16 * D.card ∧
      ∀ L ∈ D, ∀ i, ∃ p ∈ S, I p L ∧ c p = i := by
  let R := fun (c : S → Fin 4) (L : Y) =>
    ∀ i, ∃ x : S, I x.val L ∧ c x = i
  obtain ⟨c, hc⟩ := averageRainbow B R (by
    intro L hl
    have four : Fintype.card {x : S // I x.val L} = 4 := by
      rw [Fintype.card_subtype, univ_eq_attach, filter_attach (fun p => I p L),
        card_map, card_attach, h L hl]
    convert! countRainbow (fun x : S => I x.val L) four using 1
    all_goals try rfl
    apply congrArg (fun t : Finset (S → Fin 4) => 16 * t.card)
    ext g
    simp [R])
  letI : DecidablePred (R c) := fun a => Classical.propDecidable (R c a)
  refine ⟨fun p => if hp : p ∈ S then c ⟨p, hp⟩ else 0,
    B.filter (R c), filter_subset _ _, hc, ?_⟩
  intro L hl i
  obtain ⟨x, hx, hi⟩ := (mem_filter.mp hl).2 i
  exact ⟨x.val, x.property, hx, by simpa [x.property] using hi⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R47_H2_R1.H1 := by
  intro S B h
  exact colorIncidence S B (fun p L => p ∈ L) h
