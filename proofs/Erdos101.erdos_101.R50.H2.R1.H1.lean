import OMAReductions.R_Erdos101_erdos_101_R50_H2_R1

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R50
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R50_H2_R1.H1 := by
  intro S B valid p hp
  let pencil := B.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have three : ∀ L ∈ pencil, (others L).card = 3 := by
    intro L hL
    obtain ⟨hB, hmem⟩ := Finset.mem_filter.mp hL
    dsimp [others]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hmem⟩),
      four_points (valid L hB)]
  have disj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL K hK hne
    refine Finset.disjoint_left.mpr fun q hqL hqK => ?_
    obtain ⟨hl, hpl⟩ := Finset.mem_filter.mp hL
    obtain ⟨hk, hpk⟩ := Finset.mem_filter.mp hK
    obtain ⟨hqp, hq⟩ := Finset.mem_erase.mp hqL
    have eL := line_through (valid L hl) (Finset.mem_filter.mp hq).2 hpl hqp
    have eK := line_through (valid K hk)
      (Finset.mem_filter.mp (Finset.mem_erase.mp hqK).2).2 hpk hqp
    exact hne (eL.symm.trans eK)
  have sub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hL
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hm).1⟩
  calc
    3 * pencil.card = ∑ L ∈ pencil, (others L).card := by
      rw [Finset.sum_congr rfl three, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (pencil.biUnion others).card := (Finset.card_biUnion disj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card sub
    _ = S.card - 1 := Finset.card_erase_of_mem hp
