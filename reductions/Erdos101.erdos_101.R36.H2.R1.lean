import OMAReductions.R_Erdos101_erdos_101_R36

namespace OMA.R_Erdos101_erdos_101_R36_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Deleting a point preserves the five-point exclusion and every four-point
line missing the deleted point. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (p : ℝ²), p ∈ S → NonCollinearFor 5 (S : Set ℝ²) →
    NonCollinearFor 5 (↑(S.erase p) : Set ℝ²) ∧
    ∀ L ∈ linesWithPointsFor 4 (S : Set ℝ²), p ∉ L →
      L ∈ linesWithPointsFor 4 (↑(S.erase p) : Set ℝ²)

/-- A single sparse pencil suffices. The additive constant absorbs small sets. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℕ, ∀ S : Finset ℝ², S.Nonempty →
    NonCollinearFor 5 (S : Set ℝ²) → ∃ p ∈ S,
      (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | p ∈ L}).ncard : ℝ) ≤
        δ * S.card + C

/-- Charge each line to its first deleted point. Allowing arbitrary subfamilies
avoids any need to account for newly created lines. -/
lemma charge (hdel : H1) (δ : ℝ) (hd : 0 < δ) (C : ℕ)
    (hsparse : ∀ S : Finset ℝ², S.Nonempty →
      NonCollinearFor 5 (S : Set ℝ²) → ∃ p ∈ S,
        (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | p ∈ L}).ncard : ℝ) ≤
          δ * S.card + C)
    (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (hf : NonCollinearFor 5 (S : Set ℝ²))
    (hb : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (B.card : ℝ) ≤ δ * (S.card : ℝ)^2 + C * (S.card : ℝ) := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · have he : B = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro L hL
        have := R_Erdos101_erdos_101_R36.four_points (hb L hL)
        simp at this
      simp [he]
    obtain ⟨p, hp, hdeg⟩ := hsparse S hn hf
    obtain ⟨hf', hkeep⟩ := hdel S p hp hf
    have hr := ih (S.erase p) (Finset.erase_ssubset hp)
      (B.filter fun L => p ∉ L) hf' (by
        intro L hL
        obtain ⟨hl, hnp⟩ := Finset.mem_filter.mp hL
        exact hkeep L (hb L hl) hnp)
    have ht : ((B.filter fun L => p ∈ L).card : ℝ) ≤ δ * S.card + C := by
      refine le_trans ?_ hdeg
      norm_cast
      rw [← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard _ ((R_Erdos101_erdos_101_R36.four_lines_finite S).subset
        (Set.sep_subset _ _))
      intro L hL
      obtain ⟨hl, hpl⟩ := Finset.mem_filter.mp hL
      exact ⟨hb L hl, hpl⟩
    have he : (S.card : ℝ) = (S.erase p).card + (1 : ℝ) := by
      exact_mod_cast (Finset.card_erase_add_one hp).symm
    have hb' : (B.card : ℝ) = ((B.filter fun L => p ∈ L).card : ℝ) +
        (B.filter fun L => p ∉ L).card := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := B) (fun L => p ∈ L)).symm
    rw [hb', he]
    rw [he] at ht
    nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) (S.erase p).card)]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R36.H2 := by
  intro hdel hs ε he _
  obtain ⟨C, hc⟩ := hs (ε / 2) (by positivity)
  obtain ⟨N, hn⟩ := exists_nat_gt ((C : ℝ) / (ε / 2))
  refine ⟨N, ?_⟩
  intro S _ B hN hf hb _ hd _ _ _ _
  have hu := charge hdel (ε / 2) (by positivity) C hc S B hf
    (fun L hL => (hb L).mp hL)
  have ht := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp
    (hn.trans_le (Nat.cast_le.mpr hN))
  nlinarith [mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α := ℝ) S.card)]

end OMA.R_Erdos101_erdos_101_R36_H2_R1
