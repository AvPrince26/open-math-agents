import OMAReductions.R_Erdos101_erdos_101_R63

namespace OMA.R_Erdos101_erdos_101_R63_H2_R1

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R63
open scoped Classical

/-- A finite optimization lemma for arbitrary quadratically bounded scores.
Maximize f(T) - d |S| |T| over the powerset of S. -/
def H1 : Prop :=
  ∀ (α : Type) [DecidableEq α] (S : Finset α) (f : Finset α → ℝ) (d : ℝ),
    0 < d → (∀ T ⊆ S, f T ≤ (T.card : ℝ)^2) →
    d * (S.card : ℝ)^2 < f S →
    ∃ T ⊆ S, d * S.card < (T.card : ℝ) ∧
      ∀ x ∈ T, d * S.card ≤ f T - f (T.erase x)

/-- A sparse pencil at a single point suffices. Only lines through that
point need to be counted, with no condition on the other degrees. -/
def H2 : Prop :=
  ∀ d : ℝ, 0 < d → ∃ M : ℕ, ∀ T : Finset ℝ², M ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    ∃ x ∈ T, (({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | x ∈ L}).ncard : ℝ)
      < d * T.card


lemma mem_family (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    L ∈ (four_lines_finite T).toFinset ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
  Set.Finite.mem_toFinset _

lemma survives (T : Finset ℝ²) (x : ℝ²) (L : AffineSubspace ℝ ℝ²)
    (h : L ∈ (four_lines_finite T).toFinset) (hx : x ∉ L) : L ∈ (four_lines_finite (T.erase x)).toFinset := by
  obtain ⟨⟨a, ha, b, hb, hab, he⟩, hc⟩ := (mem_family T L).mp h
  have haL : a ∈ L := he ▸ left_mem_affineSpan_pair ℝ a b
  have hbL : b ∈ L := he ▸ right_mem_affineSpan_pair ℝ a b
  refine (mem_family _ _).mpr ⟨⟨a, Finset.mem_erase.mpr ⟨?_, ha⟩,
    b, Finset.mem_erase.mpr ⟨?_, hb⟩, hab, he⟩, ?_⟩
  · exact fun e => hx (e ▸ haL)
  · exact fun e => hx (e ▸ hbL)
  · have eq : (L : Set ℝ²) ∩ (↑(T.erase x) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
      ext y
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase]
      exact ⟨fun p => ⟨p.1, p.2.2⟩, fun p => ⟨p.1, fun e => hx (e ▸ p.1), p.2⟩⟩
    rw [eq]
    exact hc

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R63.H2 := by
  intro selectCore sparse ε hε _
  obtain ⟨M, hm⟩ := sparse ε hε
  obtain ⟨N, hn⟩ := exists_nat_gt ((M : ℝ) / ε)
  refine ⟨N, ?_⟩
  intro S B hN hS hB _ hd _
  have eqB : B = (four_lines_finite S).toFinset := Finset.ext fun L => (hB L).trans (mem_family S L).symm
  rw [eqB] at hd
  have bound : ∀ T : Finset ℝ², T ⊆ S → (((four_lines_finite T).toFinset).card : ℝ) ≤ (T.card : ℝ)^2 := by
    intro T _
    have h := pair_bound (S := T) (B := (four_lines_finite T).toFinset) fun L hL => (mem_family T L).mp hL
    have ht := Nat.mul_le_mul_left T.card (Nat.sub_le T.card 1)
    rw [sq]
    exact_mod_cast (show ((four_lines_finite T).toFinset).card ≤ T.card * T.card by omega)
  obtain ⟨T, ht, hsize, loss⟩ := selectCore ℝ² S (fun U => (((four_lines_finite U).toFinset).card : ℝ)) ε hε bound hd
  have hM : M ≤ T.card := by
    have h := (div_lt_iff₀ hε).mp (hn.trans_le (Nat.cast_le.mpr hN))
    rw [mul_comm] at h
    exact_mod_cast (h.trans hsize).le
  obtain ⟨x, hx, hs⟩ := hm T hM (NonCollinearFor.subset (Finset.coe_subset.mpr ht) hS)
  let P := ((four_lines_finite T).toFinset).filter fun L => x ∈ L
  have ep : {L ∈ linesWithPointsFor 4 (T : Set ℝ²) | x ∈ L} = (P : Set (AffineSubspace ℝ ℝ²)) := by
    ext L
    simp [P, mem_family]
  rw [ep, Set.ncard_coe_finset] at hs
  have sub : (four_lines_finite T).toFinset ⊆ P ∪ (four_lines_finite (T.erase x)).toFinset := by
    intro L hL
    by_cases h : x ∈ L
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, h⟩)
    · exact Finset.mem_union_right _ (survives T x L hL h)
  have count : (((four_lines_finite T).toFinset).card : ℝ) ≤ P.card + (((four_lines_finite (T.erase x)).toFinset).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have le := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card ht)) hε.le
  exact (hs.trans_le le).not_ge ((loss x hx).trans (sub_le_iff_le_add.mpr count))

end OMA.R_Erdos101_erdos_101_R63_H2_R1
