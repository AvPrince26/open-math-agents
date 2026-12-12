import OMAReductions.R_Erdos101_erdos_101_R53_H2_R1

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R53
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R53_H2_R1.H1 := by
  intro T cap p hp
  have survivors : (four_lines_finite (T.erase p)).toFinset =
      (four_lines_finite T).toFinset.filter (fun L => p ∉ L) := by
    ext L
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    have same (h : p ∉ L) :
        (L : Set ℝ²) ∩ ↑(T.erase p) = (L : Set ℝ²) ∩ ↑T := by
      ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase]
      exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx =>
        ⟨hx.1, fun e => h (e ▸ hx.1), hx.2⟩⟩
    constructor
    · rintro ⟨⟨a, ha, b, hb, hab, rfl⟩, hc⟩
      have avoid : p ∉ line[ℝ,a,b] := by
        intro h
        let A := (line[ℝ,a,b] : Set ℝ²) ∩ ↑(T.erase p)
        have fin : A.Finite := (T.erase p).finite_toSet.inter_of_right _
        have out : p ∉ A := fun hx => Finset.notMem_erase _ _ hx.2
        apply cap (insert p A) (Set.insert_subset hp
          (fun x hx => Finset.erase_subset p T hx.2)) (fin.insert p)
        · rw [Set.ncard_insert_of_notMem out fin, show A.ncard = 4 from hc]
        · have col : Collinear ℝ (line[ℝ,a,b] : Set ℝ²) := by
            rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
            refine ⟨b -ᵥ a, fun x hx => ?_⟩
            obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
            exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
          exact col.subset (Set.insert_subset h (fun _ hx => hx.1))
      exact ⟨⟨⟨a, Finset.erase_subset p T ha, b, Finset.erase_subset p T hb,
        hab, rfl⟩, (same avoid) ▸ hc⟩, avoid⟩
    · rintro ⟨⟨⟨a, ha, b, hb, hab, rfl⟩, hc⟩, avoid⟩
      have keep (x : ℝ²) (hx : x ∈ T) (hl : x ∈ line[ℝ,a,b]) : x ∈ T.erase p :=
        Finset.mem_erase.mpr ⟨fun e => avoid (e ▸ hl), hx⟩
      exact ⟨⟨a, keep a ha (left_mem_affineSpan_pair ℝ a b),
        b, keep b hb (right_mem_affineSpan_pair ℝ a b), hab, rfl⟩,
        (same avoid).symm ▸ hc⟩
  rw [survivors, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not (fun L : AffineSubspace ℝ ℝ² => p ∈ L)
