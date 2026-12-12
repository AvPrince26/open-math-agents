import OMAReductions.R_Erdos101_erdos_101_R44

namespace OMA.R_Erdos101_erdos_101_R44_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Local pair packing. Each surviving line uses twelve distinct ordered pairs
in T, disjoint from those of every other surviving line. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ T : Finset ℝ², T ⊆ S →
      12 * (B.filter fun L => ∀ p ∈ S, p ∈ L → p ∈ T).card ≤ T.card * (T.card - 1)

/-- Sparse deletion problem. In any sufficiently large active set T one can
delete a nonempty block at a cost of at most δ times the active population
per deleted point. The ambient set may be larger than T. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ T : Finset ℝ², T ⊆ S → M ≤ T.card →
        ∃ U : Finset ℝ², U ⊆ T ∧ U.card < T.card ∧ T.card ≤ 2 * U.card ∧
          ((B.filter fun L => ∀ p ∈ S, p ∈ L → p ∈ T).card : ℝ) - (B.filter fun L => ∀ p ∈ S, p ∈ L → p ∈ U).card ≤
            δ * T.card * ((T.card : ℝ) - U.card)

/-- A dense arrangement has a large active set on which every nonempty
deletion costs more than the sparse deletion bound. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R44.H2 := by
  intro pack sparse ε ep _
  obtain ⟨M, hm⟩ := sparse (ε / 4) (by positivity)
  obtain ⟨N, hn⟩ := exists_nat_gt ((M : ℝ) / (ε / 2))
  refine ⟨N, ?_⟩
  intro S B large cap hb _ dense _
  have good : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L h => (hb L).mp h
  let c : ℝ := ε / 2 * S.card
  have mc : (M : ℝ) < c := by
    unfold c
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp
      (hn.trans_le (Nat.cast_le.mpr large))
  let kept := fun (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (T : Finset ℝ²) =>
    B.filter fun L => ∀ p ∈ S, p ∈ L → p ∈ T
  let score : Finset ℝ² → ℝ := fun T => (kept S B T).card - c * T.card
  obtain ⟨T, ht, best⟩ := Finset.exists_max_image S.powerset score
    ⟨S, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  have sub := Finset.mem_powerset.mp ht
  have pos : 0 < score T := by
    apply lt_of_lt_of_le _ (best S (Finset.mem_powerset.mpr (Finset.Subset.refl _)))
    have allS : kept S B S = B := by
      exact Finset.filter_true_of_mem (fun _ _ _ hp _ => hp)
    unfold score c
    rw [allS]
    nlinarith [mul_nonneg ep.le (sq_nonneg (S.card : ℝ))]
  have big : M ≤ T.card := by
    by_contra! small
    have tc := (Nat.cast_lt.mpr small).trans mc
    have bound : (kept S B T).card ≤ T.card * T.card := by
      have h := pack S B good T sub
      have h' := Nat.mul_le_mul_left T.card (Nat.sub_le T.card 1)
      change 12 * (kept S B T).card ≤ _ at h
      omega
    have br : ((kept S B T).card : ℝ) ≤ (T.card : ℝ) * T.card := by
      exact_mod_cast bound
    unfold score at pos
    linarith [mul_le_mul_of_nonneg_right tc.le (Nat.cast_nonneg T.card)]
  obtain ⟨U, hu, lt, _, cost⟩ := hm S B cap good T sub big
  change ((kept S B T).card : ℝ) - (kept S B U).card ≤ ε / 4 * T.card * ((T.card : ℝ) - U.card) at cost
  have opt := best U (Finset.mem_powerset.mpr (hu.trans sub))
  have le : ε / 2 * T.card ≤ c :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card sub)) (by positivity)
  have diff : 0 < (T.card : ℝ) - U.card := sub_pos.mpr (Nat.cast_lt.mpr lt)
  unfold score at opt
  have tp : 0 < (T.card : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) U.card]
  have strict : ε / 4 * (T.card : ℝ) < c := by nlinarith [mul_pos ep tp]
  nlinarith [mul_lt_mul_of_pos_right strict diff]

end OMA.R_Erdos101_erdos_101_R44_H2_R1
