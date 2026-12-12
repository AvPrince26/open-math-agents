import OMAReductions.R_Erdos101_erdos_101_R48

namespace OMA.R_Erdos101_erdos_101_R48_H2_R1

open EuclideanGeometry
open scoped Classical

/-- A finite incidence system with four vertices per edge has a nonempty
four-partite subsystem of minimum degree at least m/(16n), for m edges
on n vertices. A random four-coloring keeps 3/32 of the edges in
expectation. Deleting vertices below the threshold then costs at most
m/16 edges in total. Edge labels may repeat the same vertex set. -/
def H1 : Prop :=
  ∀ (V E : Type) (S : Finset V) (B : Finset E) (F : E → Finset V),
    B.Nonempty →
    (∀ e ∈ B, F e ⊆ S ∧ (F e).card = 4) →
    ∃ (T : Finset V) (D : Finset E) (c : V → Fin 4),
      T ⊆ S ∧ T.Nonempty ∧ D ⊆ B ∧
      (∀ e ∈ D, F e ⊆ T ∧ (F e).image c = Finset.univ) ∧
      ∀ x ∈ T, B.card ≤ 16 * S.card * (D.filter fun e => x ∈ F e).card

/-- In a five-free configuration with four color classes, some point
lies on few transversal lines. Each selected line is required to meet
every color, and the additive constant covers small configurations. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ,
    ∀ (T : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²)) (c : ℝ² → Fin 4),
      T.Nonempty → NonCollinearFor 5 (T : Set ℝ²) →
      (∀ L ∈ D, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (T.filter fun p => p ∈ L).image c = Finset.univ) →
      ∃ x ∈ T, ((D.filter fun L => x ∈ L).card : ℝ) ≤ δ * T.card + K

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R48.H2 := by
  intro extract sparse ε hε _
  obtain ⟨K, hK⟩ := sparse (ε / 32) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ) / (ε / 32))
  refine ⟨N, ?_⟩
  intro S B hn hfree hB _ hdense _
  have hpos : 0 < (B.card : ℝ) := lt_of_le_of_lt (by positivity) hdense
  have hb : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  let F := fun L : AffineSubspace ℝ ℝ² => S.filter fun p => p ∈ L
  obtain ⟨T, D, c, hTS, ht, hDB, hD, hdeg⟩ :=
    extract _ _ S B F hb fun L hL =>
      ⟨Finset.filter_subset _ _, OMA.R_Erdos101_erdos_101_R48.four_points ((hB L).mp hL)⟩
  have hf : NonCollinearFor 5 (T : Set ℝ²) := by
    exact fun A hA => hfree A (fun p hp => hTS (hA hp))
  have good : ∀ L ∈ D, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (T.filter fun p => p ∈ L).image c = Finset.univ := by
    intro L hL
    have he : (T.filter fun p => p ∈ L) = F L := by
      exact Finset.Subset.antisymm (Finset.filter_subset_filter _ hTS)
        fun p hp => Finset.mem_filter.mpr ⟨(hD L hL).1 hp, (Finset.mem_filter.mp hp).2⟩
    rw [he]
    refine ⟨?_, (hD L hL).2⟩
    obtain ⟨⟨a, ha, b, hb', hab, rfl⟩, hc⟩ := (hB L).mp (hDB hL)
    have sub := (hD _ hL).1
    refine ⟨⟨a, sub (Finset.mem_filter.mpr ⟨ha, left_mem_affineSpan_pair _ _ _⟩),
      b, sub (Finset.mem_filter.mpr ⟨hb', right_mem_affineSpan_pair _ _ _⟩), hab, rfl⟩, ?_⟩
    convert hc using 2
    ext p
    exact ⟨fun h => ⟨h.1, hTS h.2⟩, fun h => ⟨h.1, sub (Finset.mem_filter.mpr ⟨h.2, h.1⟩)⟩⟩
  obtain ⟨x, hx, low⟩ := hK T D c ht hf good
  have high := hdeg x hx
  simp only [F, Finset.mem_filter, hTS hx, true_and] at high
  have bound : (B.card : ℝ) ≤ 16 * S.card * ((D.filter fun L => x ∈ L).card : ℝ) := by
    exact_mod_cast high
  have small := (div_lt_iff₀ (by positivity : 0 < ε / 32)).mp
    (hN.trans_le (show (N : ℝ) ≤ S.card by exact_mod_cast hn))
  have ts : (T.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hTS
  apply hdense.not_ge
  calc
    _ ≤ _ := bound
    _ ≤ 16 * (S.card : ℝ) * (ε / 32 * S.card + S.card * (ε / 32)) := by
      gcongr
      exact low.trans (add_le_add (mul_le_mul_of_nonneg_left ts (by positivity)) small.le)
    _ = _ := by ring

end OMA.R_Erdos101_erdos_101_R48_H2_R1
