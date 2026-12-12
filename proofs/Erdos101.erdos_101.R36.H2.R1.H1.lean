import OMAReductions.R_Erdos101_erdos_101_R36_H2_R1

open EuclideanGeometry
open scoped Classical Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R36_H2_R1.H1 := by
  intro S p _ hf
  refine ⟨NonCollinearFor.subset (Finset.coe_subset.mpr (Finset.erase_subset p S)) hf, ?_⟩
  intro L hL hp
  have keep (x : ℝ²) (hx : x ∈ L) : x ∈ S.erase p ↔ x ∈ S := by
    have hne : x ≠ p := fun e => hp (e ▸ hx)
    simp [hne]
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha, b, hb, hab, rfl⟩ := hL.1
    exact ⟨a, (keep a (left_mem_affineSpan_pair ℝ a b)).mpr ha,
      b, (keep b (right_mem_affineSpan_pair ℝ a b)).mpr hb, hab, rfl⟩
  · have he : (L : Set ℝ²) ∩ ↑(S.erase p) = (L : Set ℝ²) ∩ ↑S := by
      ext x
      exact and_congr_right (keep x)
    change ((L : Set ℝ²) ∩ ↑(S.erase p)).ncard = 4
    rw [he]
    exact hL.2
