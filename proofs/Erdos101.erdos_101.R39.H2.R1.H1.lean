import OMAReductions.R_Erdos101_erdos_101_R39_H2_R1

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R39
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R39_H2_R1.H1 := by
  intro S B p hp hB
  let C := B.filter (fun L => p ∈ L)
  let partners := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have size : ∀ L ∈ C, (partners L).card = 3 := by
    intro L hL
    obtain ⟨hb, hl⟩ := Finset.mem_filter.mp hL
    dsimp [partners]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hl⟩), four_points (hB L hb)]
  have disj : (C : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint partners := by
    intro L hL K hK hne
    obtain ⟨bl, pl⟩ := Finset.mem_filter.mp hL
    obtain ⟨bk, pk⟩ := Finset.mem_filter.mp hK
    refine Finset.disjoint_left.mpr fun q hqL hqK => ?_
    obtain ⟨ne, hl⟩ := Finset.mem_erase.mp hqL
    have hk := (Finset.mem_erase.mp hqK).2
    exact hne ((line_through (hB L bl) (Finset.mem_filter.mp hl).2 pl ne).symm.trans
      (line_through (hB K bk) (Finset.mem_filter.mp hk).2 pk ne))
  have sub : C.biUnion partners ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, h⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨ne, hl⟩ := Finset.mem_erase.mp h
    exact Finset.mem_erase.mpr ⟨ne, (Finset.mem_filter.mp hl).1⟩
  calc
    3 * C.card = ∑ L ∈ C, (partners L).card := by
      rw [Finset.sum_congr rfl size, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (C.biUnion partners).card := (Finset.card_biUnion disj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card sub
    _ = S.card - 1 := Finset.card_erase_of_mem hp
