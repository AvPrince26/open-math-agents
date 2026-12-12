import OMAReductions.R_Erdos101_erdos_101_R27_H2_R1

open EuclideanGeometry SimpleGraph OMA.R_Erdos101_erdos_101_R27
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R27_H2_R1.H1 := by
  intro S G _
  let B := (four_lines_finite S).toFinset
  have hb : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun _ h => (four_lines_finite S).mem_toFinset.mp h
  let triples := fun L : AffineSubspace ℝ ℝ² =>
    ((S.filter (fun p => p ∈ L)).subtype (· ∈ S)).powersetCard 3
  have hc : ∀ L ∈ B, (triples L).card = 4 := by
    intro L hl
    unfold triples
    rw [Finset.card_powersetCard, Finset.card_subtype,
      Finset.filter_true_of_mem (fun _ h => (Finset.mem_filter.mp h).1), four_points (hb L hl)]
    decide
  refine le_trans (Finset.card_le_card (t := B.biUnion triples) ?_) ?_
  · intro t ht
    obtain ⟨ht, L, hl, hm⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_biUnion.mpr ⟨L, (four_lines_finite S).mem_toFinset.mpr hl,
      Finset.mem_powersetCard.mpr ⟨?_, (mem_cliqueFinset_iff.mp ht).2⟩⟩
    intro x hx
    exact Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨x.property, hm x hx⟩)
  · calc
      (B.biUnion triples).card ≤ ∑ L ∈ B, (triples L).card := Finset.card_biUnion_le
      _ = B.card * 4 := by rw [Finset.sum_congr rfl hc]; simp
      _ ≤ 12 * B.card := by omega
      _ ≤ S.card * (S.card - 1) := pair_bound hb
      _ ≤ S.card ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
