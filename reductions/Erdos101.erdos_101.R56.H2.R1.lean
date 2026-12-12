import OMAReductions.R_Erdos101_erdos_101_R56

namespace OMA.R_Erdos101_erdos_101_R56_H2_R1

open EuclideanGeometry
open scoped Classical

/-! Random colouring keeps a positive fraction of the lines. Maximizing the number
of surviving lines minus a linear vertex cost then forces large minimum degree. -/


/-- A finite averaging problem. Each four-element support receives all four
colours in 24 out of 256 assignments, so a sixteenth suffices. -/
def H1 : Prop :=
  ∀ (B : Finset (AffineSubspace ℝ ℝ²)) (E : (AffineSubspace ℝ ℝ²) → Finset ℝ²),
    (∀ L ∈ B, (E L).card = 4) →
    ∃ c : ℝ² → Fin 4,
      B.card ≤ 16 * (B.filter fun L => Set.InjOn c (E L : Set ℝ²)).card

/-- Local geometric problem. In a family of transversal lines, some point
has small degree. The additive constant accommodates small configurations. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ,
    ∀ (T : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)) (c : ℝ² → Fin 4),
      T.Nonempty → NonCollinearFor 5 (T : Set ℝ²) →
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        Set.InjOn c ((L : Set ℝ²) ∩ T)) →
      ∃ p ∈ T, ((F.filter fun L => p ∈ L).card : ℝ) ≤ δ * T.card + K

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R56.H2 := by
  intro colour localBound ε hε _
  obtain ⟨K, hK⟩ := localBound (ε / 32) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ) / (ε / 32))
  refine ⟨N, ?_⟩
  intro S B hNS hS hB _ hd _
  let E := fun L : (AffineSubspace ℝ ℝ²) => S.filter fun p => p ∈ L
  obtain ⟨c, hc⟩ := colour B E fun L hL =>
    R_Erdos101_erdos_101_R56.four_points ((hB L).mp hL)
  let G := B.filter fun L => Set.InjOn c (E L : Set ℝ²)
  let F := fun T : Finset ℝ² => G.filter fun L => E L ⊆ T
  let cost : ℝ := ε / 16 * S.card
  let score := fun T : Finset ℝ² => ((F T).card : ℝ) - cost * T.card
  have hGS : F S = G := Finset.filter_true_of_mem fun L _ => Finset.filter_subset _ _
  have hpos : 0 < score S := by
    dsimp only [score]
    rw [hGS]
    have h : (B.card : ℝ) ≤ 16 * (G.card : ℝ) := by exact_mod_cast hc
    unfold cost
    linarith
  obtain ⟨T, ht, hm⟩ := Finset.exists_max_image S.powerset score
    ⟨S, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  have htS := Finset.mem_powerset.mp ht
  have hlines : ∀ L ∈ F T, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      Set.InjOn c ((L : Set ℝ²) ∩ T) := by
    intro L hl
    obtain ⟨hg, he⟩ := Finset.mem_filter.mp hl
    obtain ⟨hb, hi⟩ := Finset.mem_filter.mp hg
    obtain ⟨⟨a, ha, b, hb', hab, eq⟩, hn⟩ := (hB L).mp hb
    have hEq : (L : Set ℝ²) ∩ T = (L : Set ℝ²) ∩ S :=
      Set.Subset.antisymm (fun _ h => ⟨h.1, htS h.2⟩)
        (fun _ h => ⟨h.1, he (Finset.mem_filter.mpr ⟨h.2, h.1⟩)⟩)
    refine ⟨⟨⟨a, he (Finset.mem_filter.mpr ⟨ha, ?_⟩), b,
      he (Finset.mem_filter.mpr ⟨hb', ?_⟩), hab, eq⟩, hEq ▸ hn⟩, ?_⟩
    · rw [← eq]; exact left_mem_affineSpan_pair ℝ a b
    · rw [← eq]; exact right_mem_affineSpan_pair ℝ a b
    · exact hi.mono fun _ h => Finset.mem_filter.mpr ⟨htS h.2, h.1⟩
  have hne : T.Nonempty := by
    have hp := hpos.trans_le (hm S (Finset.mem_powerset.mpr (Finset.Subset.refl _)))
    have hf : (F T).Nonempty := by
      by_contra! hz
      simp [score, hz] at hp
      unfold cost at hp
      nlinarith [show 0 ≤ ε / 16 * (S.card : ℝ) * T.card by positivity]
    obtain ⟨L, hl⟩ := hf
    obtain ⟨a, ha, _⟩ := (hlines L hl).1.1
    exact ⟨a, ha⟩
  obtain ⟨p, hp, hdeg⟩ := hK T (F T) c hne
    (NonCollinearFor.subset (show (T : Set ℝ²) ⊆ S from htS) hS) hlines
  have hmax := hm (T.erase p) (Finset.mem_powerset.mpr
    ((Finset.erase_subset _ _).trans htS))
  have hsub : F T ⊆ F (T.erase p) ∪ ((F T).filter fun L => p ∈ L) := by
    intro L hl
    by_cases h : p ∈ L
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, h⟩)
    obtain ⟨hg, he⟩ := Finset.mem_filter.mp hl
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg, fun q hq =>
      Finset.mem_erase.mpr ⟨?_, he hq⟩⟩)
    exact fun e => h (e ▸ (Finset.mem_filter.mp hq).2)
  have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcard := Finset.card_erase_add_one hp
  have hsize := Finset.card_le_card htS
  have hk := (div_lt_iff₀ (by positivity : 0 < ε / 32)).mp hN
  have hs : (N : ℝ) ≤ S.card := by exact_mod_cast hNS
  dsimp only [score, cost] at hmax
  have hc' : ((F T).card : ℝ) ≤ (F (T.erase p)).card +
      (((F T).filter fun L => p ∈ L).card : ℝ) := by exact_mod_cast hcount
  have he' : ((T.erase p).card : ℝ) + 1 = T.card := by exact_mod_cast hcard
  have ht' : (T.card : ℝ) ≤ S.card := by exact_mod_cast hsize
  linarith only [hc', hmax, hdeg, hk, mul_le_mul_of_nonneg_left hs hε.le,
    mul_le_mul_of_nonneg_left ht' hε.le, congrArg (fun x : ℝ => ε * S.card * x) he']

end OMA.R_Erdos101_erdos_101_R56_H2_R1
