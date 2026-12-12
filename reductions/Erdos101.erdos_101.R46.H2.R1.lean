import OMAReductions.R_Erdos101_erdos_101_R46

namespace OMA.R_Erdos101_erdos_101_R46_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R46

/-- Deleting a point preserves the cap and loses precisely its incident four-point
lines. A new four-point line would have contained five points before deletion. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²), NonCollinearFor 5 (S : Set ℝ²) →
    ∀ p ∈ S, NonCollinearFor 5 (↑(S.erase p) : Set ℝ²) ∧
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard =
        (linesWithPointsFor 4 (↑(S.erase p) : Set ℝ²)).ncard +
        {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | p ∈ L}.ncard

/-- Local problem. Rule out uniformly large pencils at every point of a large cap. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ S : Finset ℝ², M ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    ∃ p ∈ S, ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | p ∈ L}.ncard : ℝ) ≤
      δ * S.card

/-- Charge each line to the first of its points deleted. The final small
configuration contributes a bounded error independent of the initial size. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R46.H2 := by
  intro deletion sparse ε he _ 
  obtain ⟨M, hm⟩ := sparse (ε / 2) (by positivity)
  have bound (S : Finset ℝ²) (hc : NonCollinearFor 5 (S : Set ℝ²)) :
      ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤
        (M : ℝ)^2 + ε / 2 * (S.card : ℝ)^2 := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases h : M ≤ S.card
      · obtain ⟨p, hp, hd⟩ := hm S h hc
        obtain ⟨hc', eq⟩ := deletion S hc p hp
        have hi := ih (S.erase p) (Finset.erase_ssubset hp) hc'
        have ec : (S.card : ℝ) = ((S.erase p).card : ℝ) + 1 := by
          exact_mod_cast (Finset.card_erase_add_one hp).symm
        rw [eq, Nat.cast_add, ec]
        rw [ec] at hd
        nlinarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) (S.erase p).card)]
      · let f := four_lines_finite S
        have hb := pair_bound (S := S) (B := f.toFinset)
          (fun _ hl => f.mem_toFinset.mp hl)
        have small : f.toFinset.card ≤ M^2 := by
          have hh : S.card * (S.card - 1) ≤ M^2 := by
            rw [sq]
            exact Nat.mul_le_mul (by omega) (by omega)
          omega
        rw [Set.ncard_eq_toFinset_card _ f]
        exact le_add_of_le_of_nonneg (by exact_mod_cast small) (by positivity)
  obtain ⟨N, hn⟩ := exists_nat_gt ((M : ℝ)^2 / (ε / 2))
  refine ⟨N, ?_⟩
  intro S B hs hc hb _ dense _
  have eq : linesWithPointsFor 4 (S : Set ℝ²) = (B : Set (AffineSubspace ℝ ℝ²)) :=
    Set.ext fun L => (hb L).symm
  have hu := bound S hc
  rw [eq, Set.ncard_coe_finset] at hu
  have hn2 : (N : ℝ) ≤ (S.card : ℝ)^2 := by
    exact_mod_cast hs.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have herr := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp (hn.trans_le hn2)
  linarith

end OMA.R_Erdos101_erdos_101_R46_H2_R1
