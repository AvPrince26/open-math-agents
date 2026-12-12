import OMAReductions.R_Erdos101_erdos_101_R64

namespace OMA.R_Erdos101_erdos_101_R64_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Random colouring lemma for indexed four-element sets. Each edge sees
all colours with probability 4! / 4^4 = 3 / 32. -/
def H1 : Prop :=
  ∀ (B : Finset (AffineSubspace ℝ ℝ²)) (E : AffineSubspace ℝ ℝ² → Finset ℝ²),
    (∀ L ∈ B, (E L).card = 4) →
    ∃ (c : ℝ² → Fin 4) (C : Finset (AffineSubspace ℝ ℝ²)),
      C ⊆ B ∧ 3 * B.card ≤ 32 * C.card ∧
      ∀ L ∈ C, ∀ i : Fin 4, ∃ p ∈ E L, c p = i

/-- Geometric core. In a four-coloured five-free configuration, a family
of transversal lines has a point of small degree. The additive constant
allows arbitrary bounded configurations. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ,
    ∀ (S T : Finset ℝ²) (c : ℝ² → Fin 4) (C : Finset (AffineSubspace ℝ ℝ²)),
      NonCollinearFor 5 (S : Set ℝ²) → T ⊆ S → T.Nonempty →
      (∀ L ∈ C, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ L ∈ C, ∀ i : Fin 4, ∃ p ∈ T, p ∈ L ∧ c p = i) →
      ∃ p ∈ T, ((C.filter (fun L => p ∈ L)).card : ℝ) ≤ M + δ * T.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R64.H2 := by
  intro color sparse ε he _
  let δ := ε / 32
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨M, low⟩ := sparse δ hd
  obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / δ)
  refine ⟨N, ?_⟩
  intro S B large cap lines _ dense _
  have hm : (M : ℝ) ≤ δ * S.card := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (hN.le.trans (Nat.cast_le.mpr large))
  obtain ⟨c, C, sub, size, rainbow⟩ := color B
    (fun L => S.filter (fun p => p ∈ L))
    (fun L h => R_Erdos101_erdos_101_R64.four_points ((lines L).mp h))
  let d := 2 * δ * S.card
  have peel : ∀ T : Finset ℝ², T ⊆ S →
      ∀ F : Finset (AffineSubspace ℝ ℝ²), F ⊆ B →
      (∀ L ∈ F, ∀ i : Fin 4, ∃ p ∈ T, p ∈ L ∧ c p = i) →
      (F.card : ℝ) ≤ d * T.card := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro ts F fb good
      by_cases ht : T.Nonempty
      · obtain ⟨p, hp, deg⟩ := low S T c F cap ts ht
          (fun L h => (lines L).mp (fb h)) good
        have small : ((F.filter (fun L => p ∈ L)).card : ℝ) ≤ d := by
          have le : (T.card : ℝ) ≤ S.card := Nat.cast_le.mpr (Finset.card_le_card ts)
          unfold d
          linarith [mul_le_mul_of_nonneg_left le hd.le]
        have rest := ih (T.erase p) (Finset.erase_ssubset hp)
          ((Finset.erase_subset p T).trans ts) (F.filter (fun L => ¬ p ∈ L))
          ((Finset.filter_subset _ _).trans fb) (by
            intro L h i
            obtain ⟨hl, hn⟩ := Finset.mem_filter.mp h
            obtain ⟨q, hq, ql, ci⟩ := good L hl i
            exact ⟨q, Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, hq⟩, ql, ci⟩)
        have split := Finset.card_filter_add_card_filter_not (s := F) (fun L => p ∈ L)
        have count : ((T.erase p).card : ℝ) + 1 = T.card := by
          exact_mod_cast Finset.card_erase_add_one hp
        rw [← split, Nat.cast_add, ← count, mul_add, mul_one, add_comm _ d]
        exact add_le_add small rest
      · have empty : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
          intro L h
          obtain ⟨p, hp, _⟩ := good L h 0
          exact ht ⟨p, hp⟩)
        rw [Finset.not_nonempty_iff_eq_empty.mp ht, empty]
        simp
  have bound := peel S (Finset.Subset.refl _) C sub (by
    intro L h i
    obtain ⟨p, hp, ci⟩ := rainbow L h i
    exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, ci⟩)
  have ratio : 3 * (B.card : ℝ) ≤ 32 * C.card := by exact_mod_cast size
  unfold d δ at bound
  linarith [mul_nonneg he.le (sq_nonneg (S.card : ℝ))]

end OMA.R_Erdos101_erdos_101_R64_H2_R1
