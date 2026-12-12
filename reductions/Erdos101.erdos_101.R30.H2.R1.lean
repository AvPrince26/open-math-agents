import OMAReductions.R_Erdos101_erdos_101_R30

/-!
# Four-colour transversal cores

Random independent four-colouring makes each block rainbow with probability
24/256. The geometric question is local: can every rainbow subfamily be
peeled at a vertex of small degree? Maximising a penalised edge count
produces a counterexample to peeling if the original family is dense.
-/

namespace OMA.R_Erdos101_erdos_101_R30_H2_R1

open EuclideanGeometry
open scoped Classical Finset BigOperators

/-- Finite averaging over colourings, allowing repeated indexed blocks. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (E : AffineSubspace ℝ ℝ² → Finset ℝ²),
    (∀ L ∈ B, E L ⊆ S ∧ (E L).card = 4) →
    ∃ (c : ℝ² → Fin 4) (F : Finset (AffineSubspace ℝ ℝ²)),
      F ⊆ B ∧ B.card ≤ 11 * F.card ∧
      ∀ L ∈ F, Set.InjOn c (E L : Set ℝ²)

/-- A nonempty subset of a five-free configuration supporting rainbow
blocks has a point of sublinear degree, with uniform additive error. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℕ,
    ∀ (S T : Finset ℝ²) (c : ℝ² → Fin 4) (F : Finset (AffineSubspace ℝ ℝ²)),
      NonCollinearFor 5 (S : Set ℝ²) → T ⊆ S → T.Nonempty →
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (S.filter (fun p => p ∈ L)) ⊆ T ∧
        Set.InjOn c ((S.filter (fun p => p ∈ L)) : Set ℝ²)) →
      ∃ p ∈ T, ((F.filter (fun L => p ∈ L)).card : ℝ) ≤ δ * T.card + C

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R30.H2 := by
  intro colour peel ε he _
  obtain ⟨C, hC⟩ := peel (ε / 22) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) / (ε / 22))
  refine ⟨N, ?_⟩
  intro S Ghost B Cross g hn hS hB _ hd _ _ _ _ _ _ _ _
  let E := fun L : AffineSubspace ℝ ℝ² => S.filter (fun p => p ∈ L)
  have hE : ∀ L ∈ B, E L ⊆ S ∧ (E L).card = 4 := by
    intro L hL
    exact ⟨Finset.filter_subset _ _, OMA.R_Erdos101_erdos_101_R30.four_points
      ((hB L).mp hL)⟩
  obtain ⟨c, F, hf, hsize, hr⟩ := colour S B E hE
  let A := fun T : Finset ℝ² => F.filter (fun L => E L ⊆ T)
  let d : ℝ := ε / 11 * S.card
  let score := fun T : Finset ℝ² => ((A T).card : ℝ) - d * T.card
  have hfull : A S = F := Finset.filter_true_of_mem fun L hL => (hE L (hf hL)).1
  have hpos : 0 < score S := by
    dsimp [score, d]
    rw [hfull]
    have hs : (B.card : ℝ) ≤ 11 * F.card := by exact_mod_cast hsize
    nlinarith
  obtain ⟨T, ht, hm⟩ := Finset.exists_max_image S.powerset score
    ⟨S, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  have hts := Finset.mem_powerset.mp ht
  have hp := hpos.trans_le (hm S (Finset.mem_powerset.mpr (Finset.Subset.refl _)))
  have hne : T.Nonempty := by
    by_contra hem
    have hz : A T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro L hl
      obtain ⟨hlf, hlt⟩ := Finset.mem_filter.mp hl
      have hu := Finset.card_le_card hlt
      rw [(hE L (hf hlf)).2] at hu
      exact hem (Finset.card_pos.mp (by omega))
    dsimp [score] at hp
    rw [hz, Finset.not_nonempty_iff_eq_empty.mp hem] at hp
    simp at hp
  obtain ⟨p, hpt, hdeg⟩ := hC S T c (A T) hS hts hne (by
    intro L hl
    obtain ⟨hlf, hlt⟩ := Finset.mem_filter.mp hl
    exact ⟨(hB L).mp (hf hlf), hlt, hr L hlf⟩)
  have hcost : (((A T).filter (fun L => p ∈ L)).card : ℝ) < d := by
    have hc := (div_lt_iff₀ (by positivity : 0 < ε / 22)).mp
      (hN.trans_le (Nat.cast_le.mpr hn))
    have hu : (T.card : ℝ) ≤ S.card := Nat.cast_le.mpr (Finset.card_le_card hts)
    dsimp [d]
    nlinarith [mul_le_mul_of_nonneg_left hu he.le]
  have hcover : A T ⊆ A (T.erase p) ∪ (A T).filter (fun L => p ∈ L) := by
    intro L hl
    by_cases h : p ∈ L
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, h⟩)
    obtain ⟨hlf, hlt⟩ := Finset.mem_filter.mp hl
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hlf, ?_⟩)
    intro q hq
    exact Finset.mem_erase.mpr ⟨fun e => h (e ▸ (Finset.mem_filter.mp hq).2), hlt hq⟩
  have hcount : ((A T).card : ℝ) ≤ (A (T.erase p)).card +
      ((A T).filter (fun L => p ∈ L)).card := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have her : ((T.erase p).card : ℝ) + 1 = T.card := by
    exact_mod_cast Finset.card_erase_add_one hpt
  have hmax := hm (T.erase p) (Finset.mem_powerset.mpr
    ((Finset.erase_subset p T).trans hts))
  dsimp [score] at hmax
  linarith only [hmax, hcount, hcost, congrArg (fun x : ℝ => d * x) her]

end OMA.R_Erdos101_erdos_101_R30_H2_R1
