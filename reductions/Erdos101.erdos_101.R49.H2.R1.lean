import OMAReductions.R_Erdos101_erdos_101_R49

namespace OMA.R_Erdos101_erdos_101_R49_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Deleting a point preserves every four-point line avoiding it. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (x : ℝ²) (L : AffineSubspace ℝ ℝ²),
    L ∈ linesWithPointsFor 4 (S : Set ℝ²) → x ∉ L →
    L ∈ linesWithPointsFor 4 (S.erase x : Set ℝ²)

theorem deletion : H1 := by
  rintro S x L ⟨⟨p, hp, q, hq, hne, rfl⟩, hc⟩ hx
  have hp' : p ≠ x := by
    rintro rfl
    exact hx (left_mem_affineSpan_pair ℝ _ _)
  have hq' : q ≠ x := by
    rintro rfl
    exact hx (right_mem_affineSpan_pair ℝ _ _)
  refine ⟨⟨p, Finset.mem_erase.mpr ⟨hp', hp⟩, q, Finset.mem_erase.mpr ⟨hq', hq⟩, hne, rfl⟩, ?_⟩
  have he : (line[ℝ, p, q] : Set ℝ²) ∩ (S.erase x : Set ℝ²) =
      (line[ℝ, p, q] : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext y
    constructor
    · exact fun h => ⟨h.1, (Finset.mem_erase.mp h.2).2⟩
    · intro h
      exact ⟨h.1, Finset.mem_erase.mpr ⟨fun e => hx (e ▸ h.1), h.2⟩⟩
  rw [he]
  exact hc

/-- Local geometric problem. Some point has sublinear four-line degree.
The additive constant covers small configurations uniformly. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      S.Nonempty → NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ x ∈ S, ((B.filter (fun L => x ∈ L)).card : ℝ) ≤ δ * S.card + C

/-- Charge each line to its first deleted point. -/
lemma peel (hd : H1) (δ : ℝ) (hδ : 0 < δ) (C : ℕ)
    (low : ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      S.Nonempty → NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ x ∈ S, ((B.filter (fun L => x ∈ L)).card : ℝ) ≤ δ * S.card + C)
    (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (cap : NonCollinearFor 5 (S : Set ℝ²))
    (rich : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (B.card : ℝ) ≤ δ * S.card ^ 2 + C * (S.card : ℝ) := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · have hb := OMA.R_Erdos101_erdos_101_R49.pair_bound rich
      simp at hb
      simp [hb]
    obtain ⟨x, hx, small⟩ := low S B hs cap rich
    have sub := Finset.erase_subset x S
    have recBound := ih (S.erase x) (Finset.erase_ssubset hx)
      (B.filter (fun L => x ∉ L))
      (NonCollinearFor.subset (Finset.coe_subset.mpr sub) cap)
      (by
        intro L hL
        obtain ⟨h, hn⟩ := Finset.mem_filter.mp hL
        exact hd S x L (rich L h) hn)
    have split := B.card_filter_add_card_filter_not (fun L => x ∈ L)
    have size : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
    have castSize : ((S.erase x).card : ℝ) + 1 = S.card := by exact_mod_cast size
    rw [← split, Nat.cast_add]
    refine (add_le_add small recBound).trans ?_
    rw [← castSize]
    nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) (S.erase x).card)]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R49.H2 := by
  intro hd hl ε he _
  have hp : 0 < ε / 2 := half_pos he
  obtain ⟨C, low⟩ := hl (ε / 2) hp
  obtain ⟨N, hn⟩ := exists_nat_gt ((C : ℝ) / (ε / 2))
  refine ⟨N, ?_⟩
  intro S B big cap rich _ dense _
  have bound := peel hd _ hp C low S B cap (fun L h => (rich L).mp h)
  have hc := (div_lt_iff₀ hp).mp (hn.trans_le (Nat.cast_le.mpr big))
  exact dense.not_ge (bound.trans (by
    nlinarith [mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg (α := ℝ) S.card)]))

end OMA.R_Erdos101_erdos_101_R49_H2_R1
