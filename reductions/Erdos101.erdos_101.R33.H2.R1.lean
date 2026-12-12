import OMAReductions.R_Erdos101_erdos_101_R33

namespace OMA.R_Erdos101_erdos_101_R33_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R33

/-- Random four-coloring gives a rainbow probability of 24/256 per edge.
We only need the weaker bound 1/16. -/
def H1 : Prop :=
  ∀ (X I : Type) (E : Finset I) (f : I → Finset X),
    (∀ i ∈ E, (f i).card = 4) →
    ∃ (c : X → Fin 4) (A : Finset I), A ⊆ E ∧ E.card ≤ 16 * A.card ∧
      ∀ i ∈ A, Set.InjOn c (f i : Set X)

/-- Local geometric problem. A rainbow family with linear minimum degree
has bounded minimum degree, uniformly in the ambient five-free set. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ,
    ∀ (S T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (c : ℝ² → Fin 4),
      NonCollinearFor 5 (S : Set ℝ²) → T ⊆ S → T.Nonempty →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        S.filter (fun p => p ∈ L) ⊆ T ∧
        Set.InjOn c (↑(S.filter (fun p => p ∈ L)) : Set ℝ²)) →
      (∀ p ∈ T, δ * (T.card : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)) →
      ∃ p ∈ T, (A.filter (fun L => p ∈ L)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R33.H2 := by
  intro color localBound ε hε _
  let δ := ε / 32
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K, hk⟩ := localBound δ hd
  refine ⟨⌈((K : ℝ) + 1) / δ⌉₊, ?_⟩
  intro S B D v₀ v₁ v₂ w₀ w₁ w₂ β γ hn hS hB _ hlarge
    _ _ _ _ _ _ _ _ _ _ _ _
  have hK : (K : ℝ) + 1 ≤ (S.card : ℝ) * δ :=
    (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  let f := fun L : AffineSubspace ℝ ℝ² => S.filter (fun p => p ∈ L)
  obtain ⟨c, A, hAB, hsize, hc⟩ := color ℝ² _ B f
    (fun L h => four_points ((hB L).mp h))
  let F := fun T : Finset ℝ² => A.filter (fun L => f L ⊆ T)
  let d := δ * (S.card : ℝ)
  let score := fun T : Finset ℝ² => ((F T).card : ℝ) - d * T.card
  obtain ⟨T, ht, hmax⟩ := Finset.exists_max_image S.powerset score
    ⟨S, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  have sub := Finset.mem_powerset.mp ht
  have pos : 0 < score T := by
    apply lt_of_lt_of_le _ (hmax S (Finset.mem_powerset.mpr (Finset.Subset.refl _)))
    have eq : F S = A := Finset.filter_true_of_mem (fun L _ => Finset.filter_subset _ _)
    have hs : (B.card : ℝ) ≤ 16 * (A.card : ℝ) := by exact_mod_cast hsize
    unfold score d δ
    rw [eq]
    linarith only [hlarge, hs, show (0 : ℝ) ≤ A.card by positivity]
  have good : ∀ L ∈ F T, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      f L ⊆ T ∧ Set.InjOn c (f L : Set ℝ²) := by
    intro L h
    obtain ⟨ha, hs⟩ := Finset.mem_filter.mp h
    exact ⟨(hB L).mp (hAB ha), hs, hc L ha⟩
  have ne : T.Nonempty := by
    have hp : 0 < ((F T).card : ℝ) := by
      unfold score at pos
      exact lt_of_le_of_lt (mul_nonneg (mul_nonneg hd.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sub_pos.mp pos)
    obtain ⟨L, hL⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hp)
    have hh := Finset.card_le_card (good L hL).2.1
    unfold f at hh
    rw [four_points (good L hL).1] at hh
    exact Finset.card_pos.mp (by omega)
  have deg : ∀ p ∈ T, d ≤ (((F T).filter (fun L => p ∈ L)).card : ℝ) := by
    intro p hp
    have hm := hmax (T.erase p) (Finset.mem_powerset.mpr
      ((Finset.erase_subset p T).trans sub))
    have cover : F T ⊆ F (T.erase p) ∪ (F T).filter (fun L => p ∈ L) := by
      intro L hL
      by_cases h : p ∈ L
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, h⟩)
      apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hL).1, ?_⟩
      intro q hq
      exact Finset.mem_erase.mpr ⟨fun e => h (e ▸ (Finset.mem_filter.mp hq).2),
        (good L hL).2.1 hq⟩
    have count := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have ce := Finset.card_erase_add_one hp
    unfold score at hm
    have er : (T.card : ℝ) = ((T.erase p).card : ℝ) + 1 := by exact_mod_cast ce.symm
    rw [er] at hm
    have cr : ((F T).card : ℝ) ≤ ((F (T.erase p)).card : ℝ) +
        (((F T).filter (fun L => p ∈ L)).card : ℝ) := by exact_mod_cast count
    linarith only [hm, cr]
  obtain ⟨p, hp, low⟩ := hk S T (F T) c hS sub ne good (fun p hp =>
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card sub)) hd.le).trans (deg p hp))
  have hi := (deg p hp).trans (Nat.cast_le.mpr low)
  unfold d at hi
  linarith only [hi, hK]

end OMA.R_Erdos101_erdos_101_R33_H2_R1
