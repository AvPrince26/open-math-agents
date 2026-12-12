import OMAReductions.R_Erdos101_erdos_101_R39

namespace OMA.R_Erdos101_erdos_101_R39_H2_R1

open EuclideanGeometry
open scoped Classical

/-- A pencil of four-point lines uses three distinct partners per line. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (p : ℝ²), p ∈ S →
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    3 * (B.filter (fun L => p ∈ L)).card ≤ S.card - 1

/-- Local obstruction: some vertex has sublinear degree in the four-point incidence system. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ S : Finset ℝ², M ≤ S.card → S.Nonempty →
    NonCollinearFor 5 (S : Set ℝ²) →
    ∃ p ∈ S, ∀ B : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ δ * S.card

/-- Charge a fixed additive cost per deletion below the local threshold. -/
lemma peel (h : H1) (δ : ℝ) (hd : 0 < δ) (M : ℕ)
    (localBound : ∀ S : Finset ℝ², M ≤ S.card → S.Nonempty →
      NonCollinearFor 5 (S : Set ℝ²) →
      ∃ p ∈ S, ∀ B : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ δ * S.card)
    (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (cap : NonCollinearFor 5 (S : Set ℝ²))
    (hb : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (B.card : ℝ) ≤ δ * (S.card : ℝ)^2 + M * (S.card : ℝ) := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨p, hp, cost⟩ : ∃ p ∈ S,
          ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ δ * S.card + M := by
        by_cases hm : M ≤ S.card
        · obtain ⟨p, hp, ht⟩ := localBound S hm hs cap
          exact ⟨p, hp, (ht B hb).trans (le_add_of_nonneg_right (by positivity))⟩
        · obtain ⟨p, hp⟩ := hs
          refine ⟨p, hp, le_add_of_nonneg_of_le (by positivity) ?_⟩
          have := h S B p hp hb
          exact_mod_cast (show (B.filter (fun L => p ∈ L)).card ≤ M by omega)
      let C := B.filter (fun L => p ∉ L)
      have sub : (↑(S.erase p) : Set ℝ²) ⊆ ↑S := Finset.coe_subset.mpr (Finset.erase_subset _ _)
      have hc : ∀ L ∈ C, L ∈ linesWithPointsFor 4 (↑(S.erase p) : Set ℝ²) := by
        intro L hl
        obtain ⟨hlb, hn⟩ := Finset.mem_filter.mp hl
        obtain ⟨⟨a, ha, b, hb', ne, eq⟩, count⟩ := hb L hlb
        have keep : ∀ x : ℝ², x ∈ L → x ∈ S → x ∈ S.erase p := by
          intro x hx hxs
          exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hx), hxs⟩
        have same : (L : Set ℝ²) ∩ ↑(S.erase p) = (L : Set ℝ²) ∩ ↑S :=
          Set.Subset.antisymm (Set.inter_subset_inter_right _ sub)
            (fun x hx => ⟨hx.1, keep x hx.1 hx.2⟩)
        refine ⟨⟨a, keep a ?_ ha, b, keep b ?_ hb', ne, eq⟩, same ▸ count⟩
        · rw [← eq]; exact left_mem_affineSpan_pair _ _ _
        · rw [← eq]; exact right_mem_affineSpan_pair _ _ _
      have recBound := ih _ (Finset.erase_ssubset hp) C
        (NonCollinearFor.subset sub cap) hc
      have size : ((S.erase p).card : ℝ) + 1 = S.card := by
        exact_mod_cast Finset.card_erase_add_one hp
      have split : ((B.filter (fun L => p ∈ L)).card : ℝ) + C.card = B.card := by
        have e : (B.filter (fun L => p ∈ L)).card + C.card = B.card :=
          Finset.card_filter_add_card_filter_not (fun L => p ∈ L)
        exact_mod_cast e
      rw [← size] at cost ⊢
      linarith only [split, recBound, cost, mul_nonneg hd.le
        (Nat.cast_nonneg (α := ℝ) (S.erase p).card)]
    · have empty : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun L hl => by
        obtain ⟨⟨a, ha, _⟩, _⟩ := hb L hl
        exact hs ⟨a, ha⟩
      simp [empty, Finset.not_nonempty_iff_eq_empty.mp hs]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R39.H2 := by
  intro h localLaw ε he _
  have hd : 0 < ε / 2 := by positivity
  obtain ⟨M, hm⟩ := localLaw _ hd
  obtain ⟨N, hn⟩ := exists_nat_gt ((M : ℝ) / (ε / 2))
  refine ⟨N, ?_⟩
  intro S B _ _ _ _ _ large cap lines _ dense _ _
  have small := (div_lt_iff₀ hd).mp (hn.trans_le (Nat.cast_le.mpr large))
  have bound := peel h _ hd M hm S B cap (fun L hl => (lines L).mp hl)
  linarith only [dense, bound, mul_le_mul_of_nonneg_right small.le
    (Nat.cast_nonneg (α := ℝ) S.card)]

end OMA.R_Erdos101_erdos_101_R39_H2_R1
