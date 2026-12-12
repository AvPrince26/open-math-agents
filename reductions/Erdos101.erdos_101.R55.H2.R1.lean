import OMAReductions.R_Erdos101_erdos_101_R55

namespace OMA.R_Erdos101_erdos_101_R55_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Deleting a point preserves all four-point lines missing it. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (p : ℝ²) (L : AffineSubspace ℝ ℝ²),
    L ∈ linesWithPointsFor 4 (S : Set ℝ²) → p ∉ L →
    L ∈ linesWithPointsFor 4 (S.erase p : Set ℝ²)

theorem survival : H1 := by
  rintro S p L ⟨⟨a, ha, b, hb, hab, rfl⟩, hc⟩ hp
  have ha' : a ≠ p := by
    rintro rfl
    exact hp (left_mem_affineSpan_pair ℝ a b)
  have hb' : b ≠ p := by
    rintro rfl
    exact hp (right_mem_affineSpan_pair ℝ a b)
  refine ⟨⟨a, Finset.mem_erase.mpr ⟨ha', ha⟩, b, Finset.mem_erase.mpr ⟨hb', hb⟩,
    hab, rfl⟩, ?_⟩
  have he : (↑(line[ℝ, a, b]) : Set ℝ²) ∩ ↑(S.erase p) =
      (↑(line[ℝ, a, b]) : Set ℝ²) ∩ ↑S := by
    ext x
    by_cases hx : x = p
    · subst x
      simp [hp]
    · simp [hx]
  rw [he]
  exact hc

/-- A single sparse pencil suffices. The additive constant covers small sets. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ (S : Finset ℝ²),
    S.Nonempty → NonCollinearFor 5 (S : Set ℝ²) →
    ∃ p ∈ S, ∀ (B : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ p ∈ L) →
      (B.card : ℝ) ≤ δ * S.card + K

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R55.H2 := by
  intro keep sparse ε he _
  obtain ⟨K, hk⟩ := sparse (ε / 2) (by positivity)
  obtain ⟨N, hn⟩ := exists_nat_gt ((K : ℝ) / (ε / 2))
  refine ⟨N, ?_⟩
  intro S B hs cap allLines _ dense _
  have bound : ∀ (T : Finset ℝ²), NonCollinearFor 5 (T : Set ℝ²) →
      ∀ (C : Finset (AffineSubspace ℝ ℝ²)),
        (∀ L ∈ C, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
        (C.card : ℝ) ≤ ε / 2 * (T.card : ℝ) ^ 2 + K * (T.card : ℝ) := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro ht C hc
      rcases T.eq_empty_or_nonempty with rfl | hne
      · have hz : C = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro L hL
          obtain ⟨a, ha, _⟩ := (hc L hL).1
          simp at ha
        simp [hz]
      obtain ⟨p, hp, small⟩ := hk T hne ht
      have lo := small (C.filter fun L => p ∈ L) (by
        intro L hL
        exact ⟨hc L (Finset.mem_filter.mp hL).1, (Finset.mem_filter.mp hL).2⟩)
      have rest := ih (T.erase p) (Finset.erase_ssubset hp)
        (NonCollinearFor.subset (Finset.coe_subset.mpr (Finset.erase_subset p T)) ht)
        (C.filter fun L => p ∉ L) (by
          intro L hL
          exact keep T p L (hc L (Finset.mem_filter.mp hL).1) (Finset.mem_filter.mp hL).2)
      have split := Finset.card_filter_add_card_filter_not (s := C) (fun L => p ∈ L)
      have size : (T.card : ℝ) = (T.erase p).card + (1 : ℝ) := by
        exact_mod_cast (Finset.card_erase_add_one hp).symm
      rw [size] at lo ⊢
      rw [← split, Nat.cast_add]
      nlinarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) (T.erase p).card)]
  have hK : (K : ℝ) ≤ S.card * (ε / 2) :=
    (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hn |>.le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity))
  have upper := bound S cap B (fun L hL => (allLines L).mp hL)
  nlinarith [mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) S.card)]

end OMA.R_Erdos101_erdos_101_R55_H2_R1
