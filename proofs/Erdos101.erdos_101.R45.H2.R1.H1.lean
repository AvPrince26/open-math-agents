import OMAReductions.R_Erdos101_erdos_101_R45_H2_R1

/-!
# Four-coloring the points of an arrangement

Each line admits 24 bijective assignments among the 256 colorings of its four points.
Counting pairs of lines and colorings gives a coloring that is injective on at least
one sixteenth of the lines.
-/

open EuclideanGeometry Finset
open scoped Classical

/-- On four specified points, at least one coloring in sixteen is injective. -/
private lemma four_color_count {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] (hp : Fintype.card (Subtype p) = 4) :
    Fintype.card (α → Fin 4) ≤ 16 *
      (univ.filter fun c : α → Fin 4 => Function.Injective fun x : Subtype p => c x).card := by
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => Fin 4)
  let T := {x : α // ¬ p x} → Fin 4
  -- Combine a bijection on the four points with arbitrary colors off them.
  have lower : Fintype.card ((Subtype p ≃ Fin 4) × T) ≤
      (univ.filter fun c : α → Fin 4 => Function.Injective fun x : Subtype p => c x).card := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun z => e.symm (z.1, z.2)) ?_ ?_
    · intro z _
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change Function.Injective (e (e.symm (z.1, z.2))).1
      rw [e.apply_symm_apply]
      exact z.1.injective
    · intro z _ w _ h
      obtain ⟨hf, hg⟩ := Prod.mk.inj (e.symm.injective h)
      exact Prod.ext (Equiv.ext (congrFun hf)) hg
  refine le_trans ?_ (Nat.mul_le_mul_left 16 lower)
  have eqv := Fintype.equivFinOfCardEq hp
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_equiv eqv,
    Fintype.card_fun, Fintype.card_fin, hp, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R45_H2_R1.H1 := by
  intro S B hB
  let good (L : AffineSubspace ℝ ℝ²) (c : S → Fin 4) :=
    Function.Injective fun x : {p : S // p.val ∈ L} => c x.val
  let A := (univ : Finset (S → Fin 4))
  have count : ∀ L ∈ B, A.card ≤ 16 * (A.bipartiteAbove good L).card := by
    intro L hL
    apply four_color_count (fun p : S => p.val ∈ L)
    rw [Fintype.card_subtype, univ_eq_attach, filter_attach (fun p : ℝ² => p ∈ L),
      card_map, card_attach, hB L hL]
  -- Count the pairs (line, coloring) in both orders.
  have avg : ∃ c : S → Fin 4, B.card ≤ 16 * (B.bipartiteBelow good c).card := by
    by_contra! h
    have impossible : B.card * A.card < B.card * A.card := calc
      B.card * A.card = ∑ _L ∈ B, A.card := by simp
      _ ≤ ∑ L ∈ B, 16 * (A.bipartiteAbove good L).card := sum_le_sum count
      _ = ∑ c ∈ A, 16 * (B.bipartiteBelow good c).card := by
        rw [← mul_sum, ← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
      _ < ∑ _c ∈ A, B.card := sum_lt_sum_of_nonempty univ_nonempty (fun c _ => h c)
      _ = B.card * A.card := by simp [Nat.mul_comm]
    exact (lt_irrefl _ impossible)
  obtain ⟨c, hc⟩ := avg
  refine ⟨fun p => if h : p ∈ S then c ⟨p, h⟩ else 0, B.bipartiteBelow good c,
    filter_subset _ _, hc, ?_⟩
  intro L hL x hx y hy hxy
  have inj : good L c := (mem_bipartiteBelow good).mp hL |>.2
  have hxS : x ∈ S := hx.2
  have hyS : y ∈ S := hy.2
  simp only [dif_pos hxS, dif_pos hyS] at hxy
  have eq := inj (a₁ := ⟨⟨x, hxS⟩, hx.1⟩) (a₂ := ⟨⟨y, hyS⟩, hy.1⟩) hxy
  exact congrArg (fun z => z.val.val) eq
