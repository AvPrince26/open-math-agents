import OMAReductions.R_Erdos101_erdos_101_R45

namespace OMA.R_Erdos101_erdos_101_R45_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Random four-coloring retains 4! / 4^4 of the lines in expectation.
We only need the weaker fraction 1/16. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, (S.filter fun p => p ∈ L).card = 4) →
    ∃ (c : ℝ² → Fin 4) (C : Finset (AffineSubspace ℝ ℝ²)), C ⊆ B ∧
      B.card ≤ 16 * C.card ∧
      ∀ L ∈ C, Set.InjOn c ((L : Set ℝ²) ∩ S)

/-- Local problem for a four-partite arrangement. Find one point incident
to few selected transversals, allowing any choice of the four color classes. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (c : ℝ² → Fin 4) (C : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L ∈ C, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ L ∈ C, Set.InjOn c ((L : Set ℝ²) ∩ S)) →
      ∃ p ∈ S, ((C.filter fun L => p ∈ L).card : ℝ) ≤ δ * S.card

lemma survives {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p : ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hp : p ∉ L) :
    L ∈ linesWithPointsFor 4 (S.erase p : Set ℝ²) := by
  obtain ⟨⟨a, ha, b, hb, hab, e⟩, hc⟩ := h
  have haL : a ∈ L := e ▸ left_mem_affineSpan_pair ℝ a b
  have hbL : b ∈ L := e ▸ right_mem_affineSpan_pair ℝ a b
  refine ⟨⟨a, Finset.mem_erase.mpr ⟨fun he => hp (he ▸ haL), ha⟩,
    b, Finset.mem_erase.mpr ⟨fun he => hp (he ▸ hbL), hb⟩, hab, e⟩, ?_⟩
  have eq : (L : Set ℝ²) ∩ ↑(S.erase p) = (L : Set ℝ²) ∩ ↑S := by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun he => hp (he ▸ h.1), h.2⟩⟩
  rw [eq, hc]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R45.H2 := by
  intro color sparse ε pos _
  let δ := ε / 32
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨N, low⟩ := sparse δ hd
  obtain ⟨M, hm⟩ := exists_nat_gt ((N : ℝ)^2 / δ)
  refine ⟨M + 1, ?_⟩
  intro S B large cap full _ dense _
  have lines : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L h => (full L).mp h
  obtain ⟨c, C, sub, count, rainbow⟩ := color S B
    (fun L h => R_Erdos101_erdos_101_R45.four_points (lines L h))
  have bound : ∀ (T : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²)),
      NonCollinearFor 5 (T : Set ℝ²) →
      (∀ L ∈ D, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
      (∀ L ∈ D, Set.InjOn c ((L : Set ℝ²) ∩ T)) →
      (D.card : ℝ) ≤ δ * (T.card : ℝ)^2 + (N : ℝ)^2 := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro D ht hl hr
      by_cases big : N ≤ T.card
      · obtain ⟨p, hp, deg⟩ := low T c D big ht hl hr
        have ss := Finset.erase_ssubset hp
        have recB := ih (T.erase p) ss (D.filter fun L => p ∉ L)
          (NonCollinearFor.subset (Finset.coe_subset.mpr ss.1) ht)
          (fun L h => survives (hl L (Finset.mem_filter.mp h).1) (Finset.mem_filter.mp h).2)
          (fun L h => (hr L (Finset.mem_filter.mp h).1).mono
            (Set.inter_subset_inter_right _ (Finset.coe_subset.mpr ss.1)))
        have sum : ((D.filter fun L => p ∈ L).card : ℝ) +
            (D.filter fun L => p ∉ L).card = D.card := by
          exact_mod_cast Finset.card_filter_add_card_filter_not (s := D) (fun L => p ∈ L)
        have one : 1 ≤ T.card := Finset.card_pos.mpr ⟨p, hp⟩
        rw [Finset.card_erase_of_mem hp, Nat.cast_sub one, Nat.cast_one] at recB
        have oneR : (1 : ℝ) ≤ T.card := by exact_mod_cast one
        nlinarith [mul_nonneg hd.le (sub_nonneg.mpr oneR)]
      · have small : D.card ≤ N^2 := calc
          D.card ≤ 12 * D.card := by omega
          _ ≤ T.card * (T.card - 1) := R_Erdos101_erdos_101_R45.pair_bound hl
          _ ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast small)
  have bc := bound S C cap (fun L h => lines L (sub h)) rainbow
  have cnt : (B.card : ℝ) ≤ 16 * C.card := by exact_mod_cast count
  have ms : (M : ℝ) ≤ (S.card : ℝ)^2 := by
    exact_mod_cast (show M ≤ S.card^2 by nlinarith)
  have hn := (div_lt_iff₀ hd).mp (hm.trans_le ms)
  unfold δ at hn bc
  linarith

end OMA.R_Erdos101_erdos_101_R45_H2_R1
