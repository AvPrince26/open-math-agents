import OMAReductions.R_Erdos101_erdos_101_R60

namespace OMA.R_Erdos101_erdos_101_R60_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Randomly coloring vertices retains a 4!/4^4 fraction of the indexed edges
in expectation. Edges need not be distinct. -/
def H1 : Prop :=
  ∀ (V I : Type) (E : Finset I) (block : I → Finset V),
    (∀ i ∈ E, (block i).card = 4) →
    ∃ (c : V → Fin 4) (F : Finset I), F ⊆ E ∧
      3 * E.card ≤ 32 * F.card ∧
      ∀ i ∈ F, Set.InjOn c (block i : Set V)

/-- Delete vertices of degree at most d and all incident edges.
The total deletion budget is d times the original number of vertices. -/
def H2 : Prop :=
  ∀ (V I : Type) [DecidableEq V] (S : Finset V) (F : Finset I) (block : I → Finset V) (d : ℝ),
    0 ≤ d →
    (∀ i ∈ F, (block i).Nonempty ∧ block i ⊆ S) →
    d * S.card < (F.card : ℝ) →
    ∃ (T : Finset V) (D : Finset I), T ⊆ S ∧ T.Nonempty ∧ D ⊆ F ∧
      (∀ i ∈ D, block i ⊆ T) ∧
      ∀ p ∈ T, d < ((D.filter fun i => p ∈ block i).card : ℝ)

/-- Geometric core. In a four-partite family of four-point lines some
point has degree bounded by a constant or by an arbitrarily small
fraction of the current population. Only the selected lines count. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ,
    ∀ (S T : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²)) (c : ℝ² → Fin 4),
      NonCollinearFor 5 (S : Set ℝ²) → T ⊆ S → T.Nonempty →
      (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        S.filter (fun p => p ∈ L) ⊆ T ∧
        Set.InjOn c (↑(S.filter (fun p => p ∈ L)) : Set ℝ²)) →
      ∃ p ∈ T, ((D.filter fun L => p ∈ L).card : ℝ) ≤ max (K : ℝ) (δ * T.card)

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R60.H2 := by
  intro color prune sparse ε hε _
  let δ : ℝ := 3 * ε / 32
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K, hk⟩ := sparse δ hd
  obtain ⟨N, hn⟩ := exists_nat_gt ((K : ℝ) / δ)
  refine ⟨N, ?_⟩
  intro S B hs cap hb _ dense _
  let block : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter fun p => p ∈ L
  have size : ∀ L ∈ B, (block L).card = 4 := fun L hL =>
    OMA.R_Erdos101_erdos_101_R60.four_points ((hb L).mp hL)
  obtain ⟨c, F, sub, many, rainbow⟩ := color _ _ B block size
  have budget : δ * S.card * S.card < (F.card : ℝ) := by
    have hm : 3 * (B.card : ℝ) ≤ 32 * (F.card : ℝ) := by exact_mod_cast many
    unfold δ
    linarith
  have valid : ∀ L ∈ F, (block L).Nonempty ∧ block L ⊆ S := by
    intro L hL
    refine ⟨Finset.card_pos.mp ?_, Finset.filter_subset _ _⟩
    rw [size L (sub hL)]
    decide
  obtain ⟨T, D, ts, ne, df, inside, high⟩ :=
    prune ℝ² _ S F block (δ * S.card) (by positivity) valid budget
  obtain ⟨p, hp, low⟩ := hk S T D c cap ts ne fun L hL =>
    ⟨(hb L).mp (sub (df hL)), inside L hL, rainbow L (df hL)⟩
  have bound : (K : ℝ) ≤ δ * S.card := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hd).mp hn).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hd.le)
  have eq : D.filter (fun L => p ∈ block L) = D.filter (fun L => p ∈ L) := by
    ext L
    simp [block, ts hp]
  have gt := high p hp
  rw [eq] at gt
  exact gt.not_ge (low.trans (max_le bound
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card ts)) hd.le)))

end OMA.R_Erdos101_erdos_101_R60_H2_R1
