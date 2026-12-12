import OMAReductions.R_Erdos101_erdos_101_R35_H2_R1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R35_H2_R1.H1 := by
  intro S p _ cap
  refine ⟨cap.subset (Finset.coe_subset.mpr (Finset.erase_subset p S)), ?_⟩
  rintro L ⟨⟨a, ha, b, hb, hab, he⟩, hc⟩ hp
  have keep (x : ℝ²) (hx : x ∈ L) (hs : x ∈ S) : x ∈ S.erase p :=
    Finset.mem_erase.mpr ⟨fun h => hp (h ▸ hx), hs⟩
  have haL : a ∈ L := he ▸ left_mem_affineSpan_pair ℝ a b
  have hbL : b ∈ L := he ▸ right_mem_affineSpan_pair ℝ a b
  refine ⟨⟨a, keep a haL ha, b, keep b hbL hb, hab, he⟩, ?_⟩
  have eq : (L : Set ℝ²) ∩ ↑(S.erase p) = (L : Set ℝ²) ∩ ↑S := by
    ext x
    exact ⟨fun h => ⟨h.1, Finset.mem_of_mem_erase h.2⟩,
      fun h => ⟨h.1, keep x h.1 h.2⟩⟩
  exact eq.symm ▸ hc
