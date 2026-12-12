import OMAReductions.R_Erdos101_erdos_101_R24_H2_R1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R24_H2_R1.H1 := by
  intro X T D E F d hTX htwo hdeg hcover hE
  let B := D ∩ (E ∪ F)
  have count : T.card • d ≤ B.card • (2 : ℝ) := by
    apply Finset.card_nsmul_le_card_nsmul
      (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L)
    · intro p hp
      apply (hdeg p hp).trans
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro L hL
      obtain ⟨hl, hpl⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hl, hcover L hl p hp hpl⟩, hpl⟩
    · intro L hL
      have bound : (T.filter (fun p => p ∈ L)).card ≤ 2 := by
        exact (Finset.card_le_card (Finset.filter_subset_filter (fun p => p ∈ L) hTX)).trans_eq
          (htwo L (Finset.mem_inter.mp hL).1)
      change ((T.filter (fun p => p ∈ L)).card : ℝ) ≤ 2
      exact_mod_cast bound
  have size : B.card ≤ 3 + F.card :=
    (Finset.card_le_card (show B ⊆ E ∪ F from fun _ h => (Finset.mem_inter.mp h).2)).trans
      ((Finset.card_union_le E F).trans (Nat.add_le_add_right hE _))
  have sizeR : (B.card : ℝ) ≤ 3 + F.card := by exact_mod_cast size
  simp only [nsmul_eq_mul] at count
  linarith
