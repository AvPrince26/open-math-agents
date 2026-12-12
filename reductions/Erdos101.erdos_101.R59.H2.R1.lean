import OMAReductions.R_Erdos101_erdos_101_R59

namespace OMA.R_Erdos101_erdos_101_R59_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Random colouring lemma. Even prescribing a single bijection on each
four-point trace gives probability 1/256 by independent uniform colours. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, (S.filter (fun x => x ∈ L)).card = 4) →
    ∃ (c : ℝ² → Fin 4) (D : Finset (AffineSubspace ℝ ℝ²)), D ⊆ B ∧
      B.card ≤ 256 * D.card ∧
      ∀ L ∈ D, ∀ i : Fin 4, ∃ x ∈ S, x ∈ L ∧ c x = i

/-- Local geometric problem. In any nonempty active subset, some point
lies on few lines carrying all four colours inside that subset.
The additive constant allows small active sets. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ,
    ∀ (S T : Finset ℝ²) (c : ℝ² → Fin 4) (D : Finset (AffineSubspace ℝ ℝ²)),
      NonCollinearFor 5 (S : Set ℝ²) → T ⊆ S → T.Nonempty →
      (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ L ∈ D, ∀ i : Fin 4, ∃ x ∈ T, x ∈ L ∧ c x = i) →
      ∃ x ∈ T, ((D.filter (fun L => x ∈ L)).card : ℝ) ≤ K + δ * T.card

/-- Peel one point and discard precisely its incident lines. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R59.H2 := by
  intro colour localBound ε pos _
  let δ := ε / 512
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K, sparse⟩ := localBound δ hd
  obtain ⟨N, hn⟩ := exists_nat_gt ((K : ℝ) / δ)
  refine ⟨N, ?_⟩
  intro S B large cap lines _ dense _
  have hk : (K : ℝ) ≤ δ * S.card := by
    rw [mul_comm]
    exact (div_lt_iff₀ hd |>.mp (hn.trans_le (Nat.cast_le.mpr large))).le
  obtain ⟨c, D, sub, many, rainbow⟩ := colour S B fun L h =>
    OMA.R_Erdos101_erdos_101_R59.four_points ((lines L).mp h)
  let cost := δ * S.card + δ * S.card
  have peel (T : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
      (ht : T ⊆ S) (hf : F ⊆ B)
      (hr : ∀ L ∈ F, ∀ i : Fin 4, ∃ x ∈ T, x ∈ L ∧ c x = i) :
      (F.card : ℝ) ≤ cost * T.card := by
    induction T using Finset.strongInductionOn generalizing F
    rename_i T ih
    rcases T.eq_empty_or_nonempty with rfl | ne
    · have hem : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun L h => by
        obtain ⟨x, hx, _⟩ := hr L h 0
        simp at hx
      simp [hem]
    obtain ⟨x, hx, deg⟩ := sparse S T c F cap ht ne
      (fun L h => (lines L).mp (hf h)) hr
    have low : ((F.filter (fun L => x ∈ L)).card : ℝ) ≤ cost :=
      deg.trans (add_le_add hk (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_le_card ht)) hd.le))
    have rest := ih (T.erase x) (Finset.erase_ssubset hx)
      (F.filter (fun L => x ∉ L)) ((Finset.erase_subset x T).trans ht)
      ((Finset.filter_subset _ _).trans hf) (by
        intro L h i
        obtain ⟨hl, miss⟩ := Finset.mem_filter.mp h
        obtain ⟨y, hy, yl, yc⟩ := hr L hl i
        exact ⟨y, Finset.mem_erase.mpr ⟨fun e => miss (e ▸ yl), hy⟩, yl, yc⟩)
    have split := Finset.card_filter_add_card_filter_not (s := F) (fun L => x ∈ L)
    rw [← split, Nat.cast_add]
    apply (add_le_add low rest).trans
    have size : ((T.erase x).card : ℝ) + 1 = T.card := by
      exact_mod_cast Finset.card_erase_add_one hx
    rw [← size]
    exact le_of_eq (by ring)
  have bound := peel S D (Finset.Subset.refl _) sub rainbow
  have count : (B.card : ℝ) ≤ 256 * D.card := by exact_mod_cast many
  unfold cost δ at bound
  linarith

end OMA.R_Erdos101_erdos_101_R59_H2_R1
