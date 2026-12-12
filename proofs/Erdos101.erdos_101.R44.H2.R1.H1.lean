import OMAReductions.R_Erdos101_erdos_101_R44_H2_R1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R44_H2_R1.H1 := by
  intro S B good T _
  let C := B.filter fun L => ∀ p ∈ S, p ∈ L → p ∈ T
  let pts := fun L : AffineSubspace ℝ ℝ² => S.filter fun p => p ∈ L
  let pairs := fun L => (pts L).offDiag
  have through : ∀ L ∈ C, ∀ z ∈ pairs L, line[ℝ, z.1, z.2] = L := by
    intro L hL z hz
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hz
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := good L (Finset.mem_filter.mp hL).1
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hne
  have disj : (C : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro L hL K hK ne
    exact Finset.disjoint_left.mpr fun z hz hk =>
      ne ((through L hL z hz).symm.trans (through K hK z hk))
  have count : ∀ L ∈ C, (pairs L).card = 12 := by
    intro L hL
    have he : (pts L : Set ℝ²) = (L : Set ℝ²) ∩ S := by
      ext p
      simp [pts, and_comm]
    have four : (pts L).card = 4 := by
      rw [← Set.ncard_coe_finset, he]
      exact (good L (Finset.mem_filter.mp hL).1).2
    unfold pairs
    rw [Finset.offDiag_card, four]
  have sub : C.biUnion pairs ⊆ T.offDiag := by
    intro z hz
    obtain ⟨L, hL, h⟩ := Finset.mem_biUnion.mp hz
    refine Finset.offDiag_mono (show pts L ⊆ T from ?_) h
    intro p hp
    exact (Finset.mem_filter.mp hL).2 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  calc
    12 * C.card = ∑ L ∈ C, (pairs L).card := by
      rw [Finset.sum_congr rfl count, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (C.biUnion pairs).card := (Finset.card_biUnion disj).symm
    _ ≤ T.offDiag.card := Finset.card_le_card sub
    _ = T.card * (T.card - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_one]
