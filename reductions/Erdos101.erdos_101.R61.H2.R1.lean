import OMAReductions.R_Erdos101_erdos_101_R61

namespace OMA.R_Erdos101_erdos_101_R61_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Pencil packing. The other three points of each line form disjoint triples. -/
def H1 : Prop :=
  ∀ (T : Finset ℝ²) (C : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ C, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    ∀ p ∈ T, 3 * (C.filter (fun L => p ∈ L)).card ≤ T.card - 1

/-- Local geometric problem. Find just one sparse pencil in each large set. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ (T : Finset ℝ²) (C : Finset (AffineSubspace ℝ ℝ²)),
    M ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (∀ L ∈ C, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    ∃ p ∈ T, ((C.filter (fun L => p ∈ L)).card : ℝ) ≤ δ * T.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R61.H2 := by
  intro pack sparse ε hε _
  let δ := ε / 2
  have hd : 0 < δ := half_pos hε
  obtain ⟨M, hm⟩ := sparse δ hd
  obtain ⟨N, hn⟩ := exists_nat_gt ((M : ℝ) / δ)
  refine ⟨N, ?_⟩
  intro S B hs hnc hb _ dense _
  have hM : (M : ℝ) ≤ δ * S.card := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hd).mp hn).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hd.le)
  -- Charge each line to the first of its points deleted.
  have bound : ∀ (T : Finset ℝ²), T ⊆ S →
      ∀ C : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ C, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
      (C.card : ℝ) ≤ δ * S.card * T.card := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro ht C hc
      by_cases h : T.Nonempty
      · have pick : ∃ p ∈ T, ((C.filter (fun L => p ∈ L)).card : ℝ) ≤ δ * S.card := by
          by_cases big : M ≤ T.card
          · obtain ⟨p, hp, low⟩ := hm T C big
              (NonCollinearFor.subset (Finset.coe_subset.mpr ht) hnc) hc
            exact ⟨p, hp, low.trans (mul_le_mul_of_nonneg_left
              (by exact_mod_cast Finset.card_le_card ht) hd.le)⟩
          · obtain ⟨p, hp⟩ := h
            have hpck := pack T C hc p hp
            refine ⟨p, hp, le_trans ?_ hM⟩
            exact_mod_cast (show (C.filter (fun L => p ∈ L)).card ≤ M by omega)
        obtain ⟨p, hp, low⟩ := pick
        have rest := ih (T.erase p) (Finset.erase_ssubset hp)
          ((Finset.erase_subset p T).trans ht) (C.filter (fun L => p ∉ L)) (by
            intro L hl
            obtain ⟨hlc, hpl⟩ := Finset.mem_filter.mp hl
            obtain ⟨⟨a, ha, b, hb', hab, he⟩, hcard⟩ := hc L hlc
            have eq : (L : Set ℝ²) ∩ (T.erase p : Set ℝ²) = (L : Set ℝ²) ∩ T := by
              ext x
              simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase]
              exact ⟨fun u => ⟨u.1, u.2.2⟩, fun u =>
                ⟨u.1, fun e => hpl (e ▸ u.1), u.2⟩⟩
            refine ⟨⟨a, Finset.mem_erase.mpr ⟨?_, ha⟩, b,
              Finset.mem_erase.mpr ⟨?_, hb'⟩, hab, he⟩, eq.symm ▸ hcard⟩
            · rintro rfl
              exact hpl (he ▸ left_mem_affineSpan_pair ℝ a b)
            · rintro rfl
              exact hpl (he ▸ right_mem_affineSpan_pair ℝ a b))
        rw [← Finset.card_filter_add_card_filter_not (s := C) (fun L => p ∈ L), Nat.cast_add]
        have size : (T.card : ℝ) = (T.erase p).card + (1 : ℝ) := by
          exact_mod_cast (Finset.card_erase_add_one hp).symm
        rw [size, mul_add, mul_one, add_comm _ (δ * S.card)]
        exact add_le_add low rest
      · have hp := R_Erdos101_erdos_101_R61.pair_bound hc
        rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty] at hp ⊢
        have hz : C.card = 0 := by omega
        simp [hz]
  have upper := bound S (by rfl) B (fun L hl => (hb L).mp hl)
  dsimp [δ] at upper
  nlinarith [show 0 ≤ ε * (S.card : ℝ) ^ 2 by positivity]

end OMA.R_Erdos101_erdos_101_R61_H2_R1
