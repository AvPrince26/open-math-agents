import OMAReductions.R_Erdos101_erdos_101_R38

namespace OMA.R_Erdos101_erdos_101_R38_H2_R1

open EuclideanGeometry
open scoped Classical Finset BigOperators

/- Randomly coloring vertices retains an expected 3/32 of the edges.
Peeling vertices of degree below ε n / 16 then loses at most ε n² / 16
edges. Linearity bounds the degree of a surviving vertex by (|T|-1)/3. -/

/-- Extract a large four-partite subsystem of high minimum degree
from an arbitrary linear four-uniform hypergraph. -/
def H1 : Prop :=
  ∀ (α β : Type) (V : Finset α) (E : Finset β) (A : β → Finset α) (ε : ℝ),
    0 < ε →
    (∀ i ∈ E, A i ⊆ V ∧ (A i).card = 4) →
    (∀ i ∈ E, ∀ j ∈ E, ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y →
      x ∈ A j → y ∈ A j → i = j) →
    ε * (V.card : ℝ) ^ 2 < (E.card : ℝ) →
    ∃ (T : Finset α) (D : Finset β) (c : α → Fin 4),
      T ⊆ V ∧ D ⊆ E ∧ ε / 16 * V.card ≤ (T.card : ℝ) ∧
      (∀ i ∈ D, A i ⊆ T ∧ (A i).image c = Finset.univ) ∧
      ∀ x ∈ T, ε / 16 * V.card ≤ ((D.filter fun i => x ∈ A i).card : ℝ)

/-- In a large five-free colored configuration some point lies on few
lines carrying all four colors. Only the minimum degree is at issue. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ,
    ∀ (T : Finset ℝ²) (c : ℝ² → Fin 4) (D : Finset (AffineSubspace ℝ ℝ²)),
      M ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      (∀ L ∈ D, (T.filter fun p => p ∈ L).image c = Finset.univ) →
      ∃ p ∈ T, ((D.filter fun L => p ∈ L).card : ℝ) < δ * T.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R38.H2 := by
  intro extract sparse ε he _
  have hd : 0 < ε / 16 := by positivity
  obtain ⟨M, hM⟩ := sparse (ε / 16) hd
  obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / (ε / 16))
  refine ⟨N, ?_⟩
  intro S B _ _ _ _ _ _ _ _ hn hfree hB _ hdense _ _
  let A := fun L : AffineSubspace ℝ ℝ² => S.filter fun p => p ∈ L
  have hu : ∀ L ∈ B, A L ⊆ S ∧ (A L).card = 4 := by
    intro L hL
    exact ⟨Finset.filter_subset _ _, R_Erdos101_erdos_101_R38.four_points ((hB L).mp hL)⟩
  have hl : ∀ i ∈ B, ∀ j ∈ B, ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y →
      x ∈ A j → y ∈ A j → i = j := by
    intro i hi j hj x hxi y hyi hxy hxj hyj
    exact (R_Erdos101_erdos_101_R38.line_through ((hB i).mp hi)
      (Finset.mem_filter.mp hxi).2 (Finset.mem_filter.mp hyi).2 hxy).symm.trans
      (R_Erdos101_erdos_101_R38.line_through ((hB j).mp hj)
        (Finset.mem_filter.mp hxj).2 (Finset.mem_filter.mp hyj).2 hxy)
  obtain ⟨T, D, c, ht, _, hsize, hall, hdeg⟩ := extract _ _ S B A ε he hu hl hdense
  have hm : M ≤ T.card := by
    have h : (M : ℝ) ≤ T.card := calc
      _ ≤ ε / 16 * N := by rw [mul_comm]; exact (div_lt_iff₀ hd |>.mp hN).le
      _ ≤ ε / 16 * S.card := mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hd.le
      _ ≤ _ := hsize
    exact_mod_cast h
  have hf : NonCollinearFor 5 (T : Set ℝ²) := by
    intro U hU
    exact hfree U (Set.Subset.trans hU (Finset.coe_subset.mpr ht))
  have hc : ∀ L ∈ D, (T.filter fun p => p ∈ L).image c = Finset.univ := by
    intro L hL
    have eq : (T.filter fun p => p ∈ L) = A L := by
      apply Finset.Subset.antisymm
      · exact Finset.filter_subset_filter _ ht
      · intro p hp
        exact Finset.mem_filter.mpr ⟨(hall L hL).1 hp, (Finset.mem_filter.mp hp).2⟩
    rw [eq, (hall L hL).2]
  obtain ⟨p, hp, hlow⟩ := hM T c D hm hf hc
  have h := hdeg p hp
  simp only [A, Finset.mem_filter, ht hp, true_and] at h
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left
    (show (T.card : ℝ) ≤ S.card by exact_mod_cast Finset.card_le_card ht) hd.le).trans h)) hlow

end OMA.R_Erdos101_erdos_101_R38_H2_R1
