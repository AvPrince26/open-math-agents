import OMAReductions.R_Erdos101_erdos_101_R40

namespace OMA.R_Erdos101_erdos_101_R40_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Four independent uniform colours give probability 24/256 of an injective
restriction to any given edge. The weaker constant 1/16 suffices. -/
def H1 : Prop :=
  ∀ (α β : Type) (E : Finset β) (edge : β → Finset α),
    (∀ e ∈ E, (edge e).card = 4) →
    ∃ (c : α → Fin 4) (F : Finset β), F ⊆ E ∧ E.card ≤ 16 * F.card ∧
      ∀ e ∈ F, Set.InjOn c (edge e : Set α)

/-- Geometric obstruction to expansion. Some nonempty group of active
points must meet few selected lines, counting each line only once. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (S T : Finset ℝ²)
    (D : Finset (AffineSubspace ℝ ℝ²)) (c : ℝ² → Fin 4),
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → T ⊆ S → T.Nonempty →
    (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (S.filter (fun p => p ∈ L)) ⊆ T ∧
      Set.InjOn c (↑(S.filter (fun p => p ∈ L)) : Set ℝ²)) →
    ∃ U : Finset ℝ², U ⊆ T ∧ U.Nonempty ∧
      ((D.filter (fun L => ∃ p ∈ U, p ∈ L)).card : ℝ) <
        δ * S.card * U.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R40.H2 := by
  intro color sparse ε ep _
  obtain ⟨N, hN⟩ := sparse (ε / 16) (by positivity)
  refine ⟨N, ?_⟩
  intro S B _ _ _ large cap memB _ dense _ _ _
  let edge := fun L : AffineSubspace ℝ ℝ² => S.filter (fun p => p ∈ L)
  obtain ⟨c, F, sub, many, rainbow⟩ := color _ _ B edge
    (fun L h => OMA.R_Erdos101_erdos_101_R40.four_points ((memB L).mp h))
  let inside := fun T : Finset ℝ² => F.filter (fun L => edge L ⊆ T)
  let cost : ℝ := ε / 16 * S.card
  let score := fun T : Finset ℝ² => ((inside T).card : ℝ) - cost * T.card
  obtain ⟨T, ht, best⟩ := Finset.exists_max_image S.powerset score
    ⟨S, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  have full : inside S = F := Finset.filter_true_of_mem fun L _ =>
    Finset.filter_subset _ _
  have pos : 0 < score T := by
    apply lt_of_lt_of_le _ (best S (Finset.mem_powerset.mpr (Finset.Subset.refl _)))
    have bound : (B.card : ℝ) ≤ 16 * F.card := by exact_mod_cast many
    dsimp only [score, cost]
    rw [full]
    linarith
  have ne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at pos
    have empty : inside ∅ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro L hl
      obtain ⟨hf, he⟩ := Finset.mem_filter.mp hl
      have z := Finset.card_le_card he
      have four : (edge L).card = 4 :=
        OMA.R_Erdos101_erdos_101_R40.four_points ((memB L).mp (sub hf))
      rw [four, Finset.card_empty] at z
      omega
    simp [score, empty] at pos
  have ts := Finset.mem_powerset.mp ht
  obtain ⟨U, ut, _, few⟩ := hN S T (inside T) c large cap ts ne (by
    intro L hl
    obtain ⟨hf, he⟩ := Finset.mem_filter.mp hl
    exact ⟨(memB L).mp (sub hf), he, rainbow L hf⟩)
  have opt := best (T \ U) (Finset.mem_powerset.mpr
    (Finset.Subset.trans Finset.sdiff_subset ts))
  let hit := fun L : AffineSubspace ℝ ℝ² => ∃ p ∈ U, p ∈ L
  have cover : inside T ⊆ inside (T \ U) ∪ (inside T).filter hit := by
    intro L hl
    by_cases h : hit L
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, h⟩)
    obtain ⟨hf, he⟩ := Finset.mem_filter.mp hl
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, ?_⟩)
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨he hp, fun hu => h ⟨p, hu, (Finset.mem_filter.mp hp).2⟩⟩
  have count : ((inside T).card : ℝ) ≤ ((inside (T \ U)).card : ℝ) +
      ((inside T).filter hit).card := by
    exact_mod_cast (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  dsimp only [score] at opt
  rw [Finset.card_sdiff_of_subset ut, Nat.cast_sub (Finset.card_le_card ut), mul_sub] at opt
  change (((inside T).filter hit).card : ℝ) < cost * U.card at few
  linarith

end OMA.R_Erdos101_erdos_101_R40_H2_R1
