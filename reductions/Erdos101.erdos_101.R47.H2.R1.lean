import OMAReductions.R_Erdos101_erdos_101_R47

namespace OMA.R_Erdos101_erdos_101_R47_H2_R1

open EuclideanGeometry
open scoped Classical

/- A uniform random four-coloring makes each four-element edge rainbow with
probability 24/256. We only need the weaker fraction 1/16. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, (S.filter (fun p => p ∈ L)).card = 4) →
    ∃ (c : ℝ² → Fin 4) (D : Finset (AffineSubspace ℝ ℝ²)),
      D ⊆ B ∧ B.card ≤ 16 * D.card ∧
      ∀ L ∈ D, ∀ i : Fin 4, ∃ p ∈ S, p ∈ L ∧ c p = i

/-- The geometric problem is confined to four-partite systems. Find one point
of small degree in every sufficiently large induced subsystem. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ,
    ∀ (S T : Finset ℝ²) (c : ℝ² → Fin 4) (D : Finset (AffineSubspace ℝ ℝ²)),
      NonCollinearFor 5 (S : Set ℝ²) → T ⊆ S → K ≤ T.card → T.Nonempty →
      (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ L ∈ D, ∀ i : Fin 4, ∃ p ∈ T, p ∈ L ∧ c p = i) →
      ∃ p ∈ T, ((D.filter (fun L => p ∈ L)).card : ℝ) ≤ δ * T.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R47.H2 := by
  intro color sparse ε he _
  let δ := ε / 32
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K, hk⟩ := sparse δ hd
  obtain ⟨N, hn⟩ := exists_nat_gt ((K : ℝ) ^ 2 / δ)
  refine ⟨N + 1, ?_⟩
  intro S B large cap memB _ dense _
  obtain ⟨c, D, sub, size, rainbow⟩ := color S B fun L h =>
    R_Erdos101_erdos_101_R47.four_points ((memB L).mp h)
  have bound : ∀ (T : Finset ℝ²) (E : Finset (AffineSubspace ℝ ℝ²)),
      T ⊆ S → E ⊆ B →
      (∀ L ∈ E, ∀ i : Fin 4, ∃ p ∈ T, p ∈ L ∧ c p = i) →
      (E.card : ℝ) ≤ δ * T.card ^ 2 + (K : ℝ) ^ 2 := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro E ts eb rain
      have lines := fun L (h : L ∈ E) => (memB L).mp (eb h)
      by_cases small : T.card ≤ K
      · have localLines : ∀ L ∈ E, L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
          intro L hl
          have four := R_Erdos101_erdos_101_R47.four_points (lines L hl)
          have eq : T.filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) := by
            apply Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ ts)
            rw [four]
            have all : (T.filter (fun p => p ∈ L)).image c = Finset.univ := by
              apply Finset.eq_univ_of_forall
              intro i
              obtain ⟨p, hp, pl, ci⟩ := rain L hl i
              exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, pl⟩, ci⟩
            simpa [all] using (Finset.card_image_le (s := T.filter (fun p => p ∈ L)) (f := c))
          have inter : (L : Set ℝ²) ∩ T = (L : Set ℝ²) ∩ S := by
            ext p
            simpa [and_comm] using congrArg (fun U : Finset ℝ² => p ∈ U) eq
          obtain ⟨p, hp, pl, cp⟩ := rain L hl 0
          obtain ⟨q, hq, ql, cq⟩ := rain L hl 1
          have ne : p ≠ q := by intro e; subst q; simp [cp] at cq
          refine ⟨⟨p, hp, q, hq, ne, ?_⟩, ?_⟩
          · exact R_Erdos101_erdos_101_R47.line_through (lines L hl) pl ql ne
          · rw [inter]; exact (lines L hl).2
        have pair := R_Erdos101_erdos_101_R47.pair_bound localLines
        have le : E.card ≤ K ^ 2 := by
          rw [sq]
          exact le_trans (by omega : E.card ≤ T.card * (T.card - 1))
            (Nat.mul_le_mul small (by omega))
        exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast le)
      obtain ⟨p, hp, deg⟩ := hk S T c E cap ts (by omega)
        (Finset.card_pos.mp (by omega)) lines rain
      have recBound := ih (T.erase p) (Finset.erase_ssubset hp)
        (E.filter (fun L => p ∉ L)) ((Finset.erase_subset _ _).trans ts)
        ((Finset.filter_subset _ _).trans eb) (by
          intro L hl i
          obtain ⟨h, no⟩ := Finset.mem_filter.mp hl
          obtain ⟨q, hq, ql, ci⟩ := rain L h i
          exact ⟨q, Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, hq⟩, ql, ci⟩)
      have split := Finset.card_filter_add_card_filter_not (s := E) (fun L => p ∈ L)
      have step : (T.card : ℝ) = (T.erase p).card + (1 : ℝ) := by
        exact_mod_cast (Finset.card_erase_add_one hp).symm
      rw [← split, Nat.cast_add]
      apply (add_le_add deg recBound).trans
      rw [step]
      nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) (T.erase p).card)]
  have b := bound S D (Finset.Subset.refl _) sub rainbow
  have ns : (N : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    exact_mod_cast (show N ≤ S.card ^ 2 by nlinarith)
  have k := (div_lt_iff₀ hd).mp (hn.trans_le ns)
  have sz : (B.card : ℝ) ≤ 16 * D.card := by exact_mod_cast size
  unfold δ at b k
  linarith

end OMA.R_Erdos101_erdos_101_R47_H2_R1
