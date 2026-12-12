import OMAReductions.R_Erdos101_erdos_101_R42

namespace OMA.R_Erdos101_erdos_101_R42_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Random coloring lemma. Each four-element edge is rainbow with probability
24/256, so averaging should give even more than the requested fraction. -/
def H1 : Prop :=
  ∀ (B : Finset (AffineSubspace ℝ ℝ²)) (e : AffineSubspace ℝ ℝ² → Finset ℝ²),
    (∀ L ∈ B, (e L).card = 4) →
    ∃ (c : ℝ² → Fin 4) (C : Finset (AffineSubspace ℝ ℝ²)), C ⊆ B ∧
      B.card ≤ 16 * C.card ∧ ∀ L ∈ C, Set.InjOn c (e L : Set ℝ²)

/-- A four-partite family supported on T inside a five-free set S must
have a point of small degree, measured on the ambient scale. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ (S T : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²)) (c : ℝ² → Fin 4),
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → T ⊆ S → T.Nonempty →
      (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (S.filter (fun p => p ∈ L)) ⊆ T ∧
        Set.InjOn c ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²)) →
      ∃ p ∈ T, ((D.filter (fun L => p ∈ L)).card : ℝ) ≤ δ * S.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R42.H2 := by
  intro color sparse ε he _
  obtain ⟨N, hN⟩ := sparse (ε / 32) (by positivity)
  refine ⟨N, ?_⟩
  intro S B large cap memB _ dense _ _ _
  let e : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun p => p ∈ L)
  have four : ∀ L ∈ B, (e L).card = 4 := fun L hL =>
    OMA.R_Erdos101_erdos_101_R42.four_points ((memB L).mp hL)
  obtain ⟨c, C, sub, size, rainbow⟩ := color B e four
  -- Maximize the number of surviving edges minus a linear vertex cost.
  let live := fun T : Finset ℝ² => C.filter (fun L => e L ⊆ T)
  let cost := ε / 16 * S.card
  let score := fun T : Finset ℝ² => ((live T).card : ℝ) - cost * T.card
  obtain ⟨T, hT, best⟩ := Finset.exists_max_image S.powerset score
    ⟨S, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  have ts := Finset.mem_powerset.mp hT
  have allLive : live S = C := Finset.filter_true_of_mem fun L _ => Finset.filter_subset _ _
  have pos : 0 < score T := by
    apply lt_of_lt_of_le _ (best S (Finset.mem_powerset.mpr (Finset.Subset.refl _)))
    dsimp only [score, cost]
    rw [allLive]
    have hs : (B.card : ℝ) ≤ 16 * C.card := by exact_mod_cast size
    nlinarith
  have good : ∀ L ∈ live T, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      e L ⊆ T ∧ Set.InjOn c (e L : Set ℝ²) := by
    intro L hL
    obtain ⟨hc, ht⟩ := Finset.mem_filter.mp hL
    exact ⟨(memB L).mp (sub hc), ht, rainbow L hc⟩
  have tn : T.Nonempty := by
    have hp : 0 < ((live T).card : ℝ) := by
      have hn : 0 ≤ cost * T.card := by unfold cost; positivity
      unfold score at pos
      linarith
    obtain ⟨L, hl⟩ := Finset.card_pos.mp (show 0 < (live T).card by exact_mod_cast hp)
    have h4 := four L (sub (Finset.mem_filter.mp hl).1)
    exact (Finset.card_pos.mp (show 0 < (e L).card by omega)).mono (good L hl).2.1
  -- Use half the cost as the degree threshold for strict improvement.
  obtain ⟨p, hp, low⟩ := hN S T (live T) c large cap ts tn good
  have bound := best (T.erase p) (Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans ts))
  have keep : (live T).filter (fun L => p ∉ L) ⊆ live (T.erase p) := by
    intro L hL
    obtain ⟨hl, hn⟩ := Finset.mem_filter.mp hL
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).1, ?_⟩
    intro q hq
    refine Finset.mem_erase.mpr ⟨?_, (good L hl).2.1 hq⟩
    rintro rfl
    exact hn (Finset.mem_filter.mp hq).2
  have cnt : ((live T).card : ℝ) ≤ ((live T).filter (fun L => p ∈ L)).card +
      ((live (T.erase p)).card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := live T)
      (fun L => p ∈ L)).symm.le.trans (Nat.add_le_add_left (Finset.card_le_card keep) _)
  have er : ((T.erase p).card : ℝ) + 1 = T.card := by
    exact_mod_cast Finset.card_erase_add_one hp
  unfold score at bound
  unfold cost at bound
  have spos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr (tn.mono ts)
  have mulpos := mul_pos he spos
  nlinarith [congrArg (fun x : ℝ => ε / 16 * S.card * x) er]

end OMA.R_Erdos101_erdos_101_R42_H2_R1
