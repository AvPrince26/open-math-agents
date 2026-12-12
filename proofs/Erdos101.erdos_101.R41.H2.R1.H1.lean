import OMAReductions.R_Erdos101_erdos_101_R41_H2_R1

/-! Count rainbow colorings by choosing a bijection on the trace and
an arbitrary coloring on its complement. -/

open EuclideanGeometry
open scoped Classical

private theorem countRainbow {α : Type} [DecidableEq α] [Fintype α] (P : α → Prop)
    (h : Fintype.card (Subtype P) = 4) :
    3 * Fintype.card (α → Fin 4) ≤
      32 * (Finset.univ.filter fun c : α → Fin 4 => Set.InjOn c {x | P x}).card := by
  let D := (Subtype P ≃ Fin 4) × ({x // ¬ P x} → Fin 4)
  let f (d : D) (x : α) := if hx : P x then d.1 ⟨x, hx⟩ else d.2 ⟨x, hx⟩
  have inj : Function.Injective f := by
    intro a b e
    apply Prod.ext
    · apply Equiv.ext
      intro x
      simpa [f, x.property] using congrFun e x.val
    · funext x
      simpa [f, x.property] using congrFun e x.val
  have bound : (Finset.univ : Finset D).card ≤
      (Finset.univ.filter fun c : α → Fin 4 => Set.InjOn c {x | P x}).card := by
    apply Finset.card_le_card_of_injOn f _ inj.injOn
    intro d _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro x hx y hy e
    change P x at hx
    change P y at hy
    simp only [f, dif_pos hx, dif_pos hy] at e
    exact congrArg Subtype.val (d.1.injective e)
  apply le_trans _ (Nat.mul_le_mul_left 32 bound)
  have hn : 4 ≤ Fintype.card α := h ▸ Fintype.card_le_of_injective
    (Subtype.val : Subtype P → α) Subtype.val_injective
  unfold D
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_equiv
    (Fintype.equivOfCardEq (by rw [h, Fintype.card_fin])),
    Fintype.card_fun, Fintype.card_fun, Fintype.card_subtype_compl, h, Fintype.card_fin]
  conv_lhs => rw [← Nat.add_sub_of_le hn, pow_add]
  norm_num [Nat.factorial, ← mul_assoc]

private theorem extractColors {X Y : Type} [DecidableEq X] (S : Finset X) (B : Finset Y)
    (R : Y → X → Prop) (four : ∀ L ∈ B, (S.filter (R L)).card = 4) :
    ∃ (c : X → Fin 4) (C : Finset Y), C ⊆ B ∧ 3 * B.card ≤ 32 * C.card ∧
      ∀ L ∈ C, Set.InjOn c ({x | R L x} ∩ S) := by
  let P (L : Y) (x : S) := R L x.val
  let good (c : S → Fin 4) (L : Y) := Set.InjOn c {x | P L x}
  have each (L) (hl : L ∈ B) : 3 * Fintype.card (S → Fin 4) ≤
      32 * (Finset.univ.filter fun c => good c L).card := by
    refine countRainbow (P L) ?_
    let e : Subtype (P L) ≃ ↥(S.filter (R L)) :=
      { toFun := fun x => ⟨x.val.val, Finset.mem_filter.mpr ⟨x.val.property, x.property⟩⟩
        invFun := fun x => ⟨⟨x.val, (Finset.mem_filter.mp x.property).1⟩,
          (Finset.mem_filter.mp x.property).2⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, four L hl]
  have avg : (∑ _c : S → Fin 4, 3 * B.card) ≤
      ∑ c : S → Fin 4, 32 * (B.filter (good c)).card := by
    have h := Finset.sum_le_sum each
    simp only [Finset.card_filter, ← Finset.mul_sum] at h ⊢
    rw [Finset.sum_comm (s := B)] at h
    simpa only [Finset.sum_const, smul_eq_mul, Finset.card_univ, mul_comm,
      mul_left_comm, mul_assoc] using h
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty avg
  refine ⟨fun x => if hx : x ∈ S then c ⟨x, hx⟩ else 0, B.filter (good c),
    Finset.filter_subset _ _, hc, ?_⟩
  intro L hl x hx y hy eq
  have g := (Finset.mem_filter.mp hl).2
  simp only [dif_pos (show x ∈ S from hx.2), dif_pos (show y ∈ S from hy.2)] at eq
  exact congrArg Subtype.val (@g ⟨x, hx.2⟩ hx.1 ⟨y, hy.2⟩ hy.1 eq)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R41_H2_R1.H1 := by
  intro S B four
  exact extractColors S B (fun L x => x ∈ L) four
