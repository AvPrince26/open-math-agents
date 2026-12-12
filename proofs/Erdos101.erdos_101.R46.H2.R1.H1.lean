import OMAReductions.R_Erdos101_erdos_101_R46_H2_R1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R46_H2_R1.H1 := by
  intro S hc p hp
  have sub : (↑(S.erase p) : Set ℝ²) ⊆ S := Finset.erase_subset p S
  refine ⟨hc.subset sub, ?_⟩
  let A := linesWithPointsFor 4 (S : Set ℝ²)
  let B := {L ∈ A | p ∈ L}
  have eq : linesWithPointsFor 4 (↑(S.erase p) : Set ℝ²) = A \ B := by
    ext L
    have same (h : p ∉ L) :
        (L : Set ℝ²) ∩ ↑(S.erase p) = (L : Set ℝ²) ∩ ↑S := by
      ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase]
      exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx =>
        ⟨hx.1, fun e => h (e ▸ hx.1), hx.2⟩⟩
    constructor
    · rintro ⟨⟨a, ha, b, hb, hab, he⟩, hn⟩
      have miss : p ∉ L := by
        intro h
        let T := (L : Set ℝ²) ∩ ↑(S.erase p)
        have ft : T.Finite := (S.erase p).finite_toSet.inter_of_right _
        have col : Collinear ℝ (L : Set ℝ²) := by
          rw [← he]
          unfold Collinear
          rw [← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
          exact collinear_pair ℝ a b
        apply hc (insert p T) (Set.insert_subset hp (Set.inter_subset_right.trans sub))
          (ft.insert p) _ (col.subset (Set.insert_subset h Set.inter_subset_left))
        rw [Set.ncard_insert_of_notMem (by simp [T]) ft]
        exact congrArg Nat.succ hn
      rw [same miss] at hn
      exact ⟨⟨⟨a, sub ha, b, sub hb, hab, he⟩, hn⟩, fun hl => miss hl.2⟩
    · rintro ⟨hl, hB⟩
      have miss : p ∉ L := fun h => hB ⟨hl, h⟩
      obtain ⟨⟨a, ha, b, hb, hab, he⟩, hn⟩ := hl
      rw [← same miss] at hn
      rw [← he] at miss
      exact ⟨⟨a, Finset.mem_erase.mpr ⟨fun e => miss (e ▸ left_mem_affineSpan_pair ℝ a b), ha⟩,
        b, Finset.mem_erase.mpr ⟨fun e => miss (e ▸ right_mem_affineSpan_pair ℝ a b), hb⟩,
        hab, he⟩, hn⟩
  rw [eq]
  exact (Set.ncard_sdiff_add_ncard_of_subset (show B ⊆ A from fun _ h => h.1)
    (OMA.R_Erdos101_erdos_101_R46.four_lines_finite S)).symm
