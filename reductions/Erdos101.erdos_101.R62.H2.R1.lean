import OMAReductions.R_Erdos101_erdos_101_R62

namespace OMA.R_Erdos101_erdos_101_R62_H2_R1

open EuclideanGeometry
open scoped Classical

/-- A finite extremal principle for arbitrary weights. A minimal set exceeding
a quadratic plus linear budget has large loss across every proper split. -/
def H1 : Prop :=
  ∀ (w : Finset ℝ² → ℝ) (d m : ℝ) (S : Finset ℝ²),
    d * (S.card : ℝ)^2 + m * S.card < w S →
    ∃ T ⊆ S, d * (T.card : ℝ)^2 + m * T.card < w T ∧
      ∀ A B : Finset ℝ², A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B = T →
        2 * d * A.card * B.card < w T - w A - w B

/-- Sparse cut conjecture. In a five-free set the loss on splitting is exactly
the number of four-point lines meeting both parts. Only one cut is needed,
and its sides may be arbitrarily unbalanced. -/
def H2 : Prop :=
  let count := fun S : Finset ℝ² => ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ)
  ∀ d : ℝ, 0 < d → ∃ M : ℕ, ∀ T : Finset ℝ², M ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    ∃ A B : Finset ℝ², A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = T ∧
      count T - count A - count B ≤ d * A.card * B.card

lemma extraction : H1 := by
  intro w d m S hS
  let F := S.powerset.filter fun U => d * (U.card : ℝ)^2 + m * U.card < w U
  have hs : S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by exact le_rfl), hS⟩
  obtain ⟨T, ht, hmin⟩ := Finset.exists_min_image F Finset.card ⟨S, hs⟩
  obtain ⟨hts, hwt⟩ := Finset.mem_filter.mp ht
  have sub := Finset.mem_powerset.mp hts
  refine ⟨T, sub, hwt, ?_⟩
  intro A B ha hb hd he
  have small (U : Finset ℝ²) (hu : U ⊆ T) (hlt : U.card < T.card) :
      w U ≤ d * (U.card : ℝ)^2 + m * U.card := by
    by_contra! h
    exact hlt.not_ge (hmin U (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hu.trans sub), h⟩))
  have hc : T.card = A.card + B.card := by rw [← he, Finset.card_union_of_disjoint hd]
  have hA := small A (by rw [← he]; exact Finset.subset_union_left)
    (by have := Finset.card_pos.mpr hb; omega)
  have hB := small B (by rw [← he]; exact Finset.subset_union_right)
    (by have := Finset.card_pos.mpr ha; omega)
  rw [hc, Nat.cast_add] at hwt
  linarith

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R62.H2 := by
  intro extract cut ε hp _
  let count := fun S : Finset ℝ² => ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ)
  obtain ⟨M, hM⟩ := cut ε hp
  obtain ⟨N, hn⟩ := exists_nat_gt ((M : ℝ) / (ε / 2))
  refine ⟨N, ?_⟩
  intro S B hs cap hB _ dense _
  have hsize : (M : ℝ) < S.card * (ε / 2) :=
    (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp
      (hn.trans_le (by exact_mod_cast hs))
  have eq : linesWithPointsFor 4 (S : Set ℝ²) = (B : Set (AffineSubspace ℝ ℝ²)) :=
    Set.ext fun L => (hB L).symm
  have big : ε / 2 * (S.card : ℝ)^2 + M * (S.card : ℝ) < count S := by
    unfold count
    rw [eq, Set.ncard_coe_finset]
    nlinarith [mul_le_mul_of_nonneg_right hsize.le (Nat.cast_nonneg (α := ℝ) S.card)]
  obtain ⟨T, sub, ht, expand⟩ := extract count (ε / 2) M S big
  have upper : count T ≤ (T.card : ℝ)^2 := by
    let fin := R_Erdos101_erdos_101_R62.four_lines_finite T
    have bound := R_Erdos101_erdos_101_R62.pair_bound (S := T) (B := fin.toFinset)
      (fun _ h => fin.mem_toFinset.mp h)
    unfold count
    rw [Set.ncard_eq_toFinset_card _ fin]
    have hh := Nat.mul_le_mul_left T.card (Nat.sub_le T.card 1)
    have hh' : fin.toFinset.card ≤ T.card ^ 2 := by rw [sq]; omega
    exact_mod_cast hh'
  have large : M ≤ T.card := by
    by_contra! h
    have hh : (T.card : ℝ) ≤ M := by exact_mod_cast h.le
    nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) T.card),
      mul_nonneg hp.le (sq_nonneg (T.card : ℝ))]
  obtain ⟨A, C, ha, hc, hd, he, loss⟩ := hM T large
    (NonCollinearFor.subset (show (T : Set ℝ²) ⊆ S from sub) cap)
  linarith [expand A C ha hc hd he]

end OMA.R_Erdos101_erdos_101_R62_H2_R1
