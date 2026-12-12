import OMAReductions.R_Erdos101_erdos_101_R52_H2_R1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R52_H2_R1.H1 := by
  intro S B cap lines p _
  refine ⟨cap.subset (Finset.erase_subset p S), ?_⟩
  intro L hL hp
  have keep : ∀ x ∈ L, x ∈ S → x ∈ S.erase p := by
    intro x hx hs
    exact Finset.mem_erase.mpr ⟨fun e => hp (e ▸ hx), hs⟩
  have same : (L : Set ℝ²) ∩ ↑(S.erase p) = (L : Set ℝ²) ∩ ↑S := by
    ext x
    exact ⟨fun h => ⟨h.1, Finset.mem_of_mem_erase h.2⟩,
      fun h => ⟨h.1, keep x h.1 h.2⟩⟩
  obtain ⟨⟨a, ha, b, hb, hab, e⟩, count⟩ := lines L hL
  refine ⟨⟨a, keep a ?_ ha, b, keep b ?_ hb, hab, e⟩, ?_⟩
  · rw [← e]
    exact left_mem_affineSpan_pair ℝ a b
  · rw [← e]
    exact right_mem_affineSpan_pair ℝ a b
  · rw [same]
    exact count
