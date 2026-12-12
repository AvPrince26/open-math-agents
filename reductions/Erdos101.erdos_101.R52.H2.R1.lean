import OMAReductions.R_Erdos101_erdos_101_R52

namespace OMA.R_Erdos101_erdos_101_R52_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Deleting a point preserves the cap and all four-point lines avoiding it. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    NonCollinearFor 5 (S : Set ℝ²) →
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ p ∈ S, NonCollinearFor 5 (↑(S.erase p) : Set ℝ²) ∧
      ∀ L ∈ B, p ∉ L → L ∈ linesWithPointsFor 4 (↑(S.erase p) : Set ℝ²)

/-- Local obstruction. In every sufficiently large five-free configuration
some point lies on at most δ n four-point lines, even counting an arbitrary
selected family. Only the minimum degree needs to be controlled. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      M ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ p ∈ S, ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ δ * S.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R52.H2 := by
  intro erase low ε he _
  let δ := ε / 2
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨M, hM⟩ := low δ hd
  have bound : ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (B.card : ℝ) ≤ (M : ℝ)^2 + δ * S.card ^ 2 := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro B cap lines
      by_cases h : M ≤ S.card
      · obtain ⟨p, hp, deg⟩ := hM S B h cap lines
        obtain ⟨cap', keep⟩ := erase S B cap lines p hp
        have recB := ih (S.erase p) (Finset.erase_ssubset hp)
          (B.filter (fun L => p ∉ L)) cap' (by
            intro L hL
            obtain ⟨a,b⟩ := Finset.mem_filter.mp hL
            exact keep L a b)
        have sizes : ((S.erase p).card : ℝ) + 1 = S.card := by
          exact_mod_cast Finset.card_erase_add_one hp
        have split : ((B.filter (fun L => p ∈ L)).card : ℝ) +
            ((B.filter (fun L => p ∉ L)).card : ℝ) = B.card := by
          exact_mod_cast B.card_filter_add_card_filter_not (fun L => p ∈ L)
        rw [← split, ← sizes]
        rw [← sizes] at deg
        nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) (S.erase p).card)]
      · have pair := OMA.R_Erdos101_erdos_101_R52.pair_bound lines
        have small : B.card ≤ M^2 := by
          rw [sq]
          exact le_trans (by omega : B.card ≤ S.card * (S.card - 1))
            (Nat.mul_le_mul (by omega) (by omega))
        exact le_add_of_le_of_nonneg (by exact_mod_cast small) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ)^2 / δ)
  refine ⟨N, ?_⟩
  intro S B hn cap lines _ dense _
  have big : (M : ℝ)^2 < (S.card : ℝ) * δ :=
    (div_lt_iff₀ hd).mp (hN.trans_le (by exact_mod_cast hn))
  have sqle : (S.card : ℝ) ≤ (S.card : ℝ)^2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) S.card
  have upper := bound S B cap (fun L hL => (lines L).mp hL)
  have extra := mul_le_mul_of_nonneg_left sqle hd.le
  unfold δ at *
  linarith

end OMA.R_Erdos101_erdos_101_R52_H2_R1
