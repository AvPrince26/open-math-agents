import OMAReductions.R_Erdos101_erdos_101_R35

namespace OMA.R_Erdos101_erdos_101_R35_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Deleting one point preserves the cap and every four-point line missing it. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (p : ℝ²), p ∈ S → NonCollinearFor 5 (S : Set ℝ²) →
    NonCollinearFor 5 (S.erase p : Set ℝ²) ∧
    ∀ L ∈ linesWithPointsFor 4 (S : Set ℝ²), p ∉ L →
      L ∈ linesWithPointsFor 4 (S.erase p : Set ℝ²)

/-- Local problem: find a point with a sublinear number of four-point secants. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∀ S : Finset ℝ², m ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    ∃ p ∈ S, (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | p ∈ L}).ncard : ℝ)
      ≤ δ * S.card

/-- Sum the deletion costs, charging small terminal sets to a fixed reserve. -/
lemma peel (del : H1) (δ : ℝ) (hd : 0 < δ) (m : ℕ)
    (localBound : ∀ S : Finset ℝ², m ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      ∃ p ∈ S, (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | p ∈ L}).ncard : ℝ)
        ≤ δ * S.card)
    (n : ℕ) (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (size : S.card = n) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (lines : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (B.card : ℝ) ≤ δ * (n : ℝ)^2 + (m : ℝ)^2 := by
  induction n using Nat.strong_induction_on generalizing S B with
  | h n ih =>
    by_cases small : n < m
    · have pair := R_Erdos101_erdos_101_R35.pair_bound lines
      have ub : B.card ≤ m^2 := by
        rw [sq]
        refine le_trans (show B.card ≤ S.card * (S.card - 1) by omega) ?_
        exact Nat.mul_le_mul (by omega) (by omega)
      exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast ub)
    obtain ⟨p, hp, deg⟩ := localBound S (by omega) cap
    obtain ⟨cap', keep⟩ := del S p hp cap
    have pos : 0 < S.card := Finset.card_pos.mpr ⟨p, hp⟩
    have step := ih (n-1) (by omega) (S.erase p) (B.filter (fun L => p ∉ L))
      (by rw [Finset.card_erase_of_mem hp, size]) cap' (by
        intro L hL
        exact keep L (lines L (Finset.mem_filter.mp hL).1) (Finset.mem_filter.mp hL).2)
    have cost : ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ δ * n := by
      rw [size] at deg
      apply le_trans _ deg
      apply Nat.cast_le.mpr
      rw [← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard _ ((R_Erdos101_erdos_101_R35.four_lines_finite S).subset
        (Set.sep_subset _ _))
      intro L hL
      exact ⟨lines L (Finset.mem_filter.mp hL).1, (Finset.mem_filter.mp hL).2⟩
    have partition := B.card_filter_add_card_filter_not (fun L => p ∈ L)
    have total := add_le_add cost step
    rw [← Nat.cast_add, partition, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at total
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linear_combination total + mul_le_mul_of_nonneg_left hn hd.le

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R35.H2 := by
  intro del sparse ε ep _
  obtain ⟨m, hm⟩ := sparse (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ)^2 / (ε / 2))
  refine ⟨N, ?_⟩
  intro S B o A D C large cap lines _ dense _ _ _
  have bound := peel del (ε / 2) (by positivity) m hm S.card S B rfl cap
    (fun L hL => (lines L).mp hL)
  have reserve := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp
    (hN.trans_le (Nat.cast_le.mpr large))
  have sq : (S.card : ℝ) ≤ (S.card : ℝ)^2 := by
    exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) S.card)
  nlinarith [mul_le_mul_of_nonneg_right sq (show 0 ≤ ε / 2 by positivity)]

end OMA.R_Erdos101_erdos_101_R35_H2_R1
