import OMAReductions.R_Erdos101_erdos_101_R34

namespace OMA.R_Erdos101_erdos_101_R34_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R34

/-- Pruning a finite family of blocks at a fixed real degree threshold. -/
def H1 : Prop :=
  ∀ (X Y : Type) (S : Finset X) (B : Finset Y) (F : Y → Finset X) (d : ℝ),
    (∀ y ∈ B, F y ⊆ S) → (∀ y ∈ B, (F y).Nonempty) → 0 ≤ d → d * S.card < B.card →
    ∃ T : Finset X, T ⊆ S ∧ T.Nonempty ∧
      ∀ x ∈ T, d ≤ ((B.filter fun y => F y ⊆ T ∧ x ∈ F y).card : ℝ)

/-- Geometric residual problem. Find a point with a sparse pencil in every
sufficiently large five-free set, even when only a subfamily is marked. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ (T : Finset ℝ²) (C : Finset (AffineSubspace ℝ ℝ²)),
    M ≤ T.card → T.Nonempty → NonCollinearFor 5 (T : Set ℝ²) →
    (∀ L ∈ C, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    ∃ p ∈ T, ((C.filter fun L => p ∈ L).card : ℝ) < δ * T.card

/-- Maximize the number of surviving blocks minus the cost of their vertices. -/
theorem pruning : H1 := by
  intro X Y S B F d hF hne _hd h
  let A := fun T : Finset X => B.filter fun y => F y ⊆ T
  let score := fun T : Finset X => ((A T).card : ℝ) - d * T.card
  obtain ⟨T, ht, hmax⟩ := Finset.exists_max_image S.powerset score
    ⟨S, Finset.mem_powerset.mpr (by exact subset_rfl)⟩
  have hT := Finset.mem_powerset.mp ht
  have pos : 0 < score T := by
    apply lt_of_lt_of_le _ (hmax S (Finset.mem_powerset.mpr (by exact subset_rfl)))
    have e : A S = B := Finset.filter_true_of_mem hF
    simp only [score, e, sub_pos, h]
  refine ⟨T, hT, ?_, ?_⟩
  · by_contra hn
    have e := Finset.not_nonempty_iff_eq_empty.mp hn
    subst T
    have e0 : A ∅ = ∅ := by
      ext y
      simp only [A, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hy, hs⟩
      obtain ⟨x,hx⟩ := hne y hy
      exact Finset.notMem_empty x (hs hx)
    simp [score, e0] at pos
  · intro x hx
    have hm := hmax (T.erase x) (Finset.mem_powerset.mpr
      ((Finset.erase_subset x T).trans hT))
    have e : (A T).filter (fun y => x ∉ F y) = A (T.erase x) := by
      ext y
      simp only [A, Finset.mem_filter, Finset.subset_erase]
      tauto
    have k := Finset.card_filter_add_card_filter_not (s := A T) (fun y => x ∈ F y)
    rw [e] at k
    have u : (A T).filter (fun y => x ∈ F y) =
        B.filter (fun y => F y ⊆ T ∧ x ∈ F y) := by
      ext y
      simp [A, and_assoc]
    rw [u] at k
    have k' := congrArg Nat.cast (α := ℕ) (β := ℝ) k
    rw [Nat.cast_add] at k'
    dsimp only [score] at hm
    rw [Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.mpr ⟨x,hx⟩),
      Nat.cast_one] at hm
    linarith

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R34.H2 := by
  intro prune sparse ε he _hu
  obtain ⟨M, hM⟩ := sparse ε he
  obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / ε)
  refine ⟨N, ?_⟩
  intro S B _D hn h5 hB _hp hd _ _ _ _
  let F := fun L : AffineSubspace ℝ ℝ² => S.filter fun p => p ∈ L
  have hsize : ∀ L ∈ B, (F L).card = 4 :=
    fun L hL => four_points ((hB L).mp hL)
  obtain ⟨T, ht, hne, hdeg⟩ := prune ℝ² (AffineSubspace ℝ ℝ²) S B F (ε * S.card)
    (fun _ _ => Finset.filter_subset _ _)
    (fun L hL => Finset.card_pos.mp (by rw [hsize L hL]; decide))
    (by positivity) (by rw [mul_assoc, ← sq]; exact hd)
  let C := B.filter fun L => F L ⊆ T
  have hc : ∀ L ∈ C, L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
    intro L hl
    obtain ⟨hb, hs⟩ := Finset.mem_filter.mp hl
    obtain ⟨⟨a, ha, b, hbb, hab, eq⟩, hcard⟩ := (hB L).mp hb
    have keep : ∀ p : ℝ², p ∈ S → p ∈ L → p ∈ T :=
      fun p hp hlp => hs (Finset.mem_filter.mpr ⟨hp, hlp⟩)
    have e : (L : Set ℝ²) ∩ T = (L : Set ℝ²) ∩ S :=
      Set.ext fun p => ⟨fun h => ⟨h.1, ht h.2⟩, fun h => ⟨h.1, keep p h.2 h.1⟩⟩
    subst L
    exact ⟨⟨a, keep a ha (left_mem_affineSpan_pair ℝ a b),
      b, keep b hbb (right_mem_affineSpan_pair ℝ a b), hab, rfl⟩, by rw [e]; exact hcard⟩
  have lower : ∀ p ∈ T, ε * S.card ≤ ((C.filter fun L => p ∈ L).card : ℝ) := by
    intro p hp
    apply (hdeg p hp).trans
    exact Nat.cast_le.mpr (Finset.card_le_card (by
      intro L hl
      have unpack {P : AffineSubspace ℝ ℝ² → Prop} {dec : DecidablePred P}
          (h : L ∈ @Finset.filter _ P dec B) : L ∈ B ∧ P L := by
        letI := dec
        exact Finset.mem_filter.mp h
      obtain ⟨hb, hs, hm⟩ := unpack hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb, hs⟩,
        (Finset.mem_filter.mp hm).2⟩))
  have big : M ≤ T.card := by
    obtain ⟨p,hp⟩ := hne
    have k := pencil_bound hc hp
    have l : (C.filter fun L => p ∈ L).card ≤ T.card := by omega
    have m := (div_lt_iff₀ he).mp (hN.trans_le (Nat.cast_le.mpr hn))
    rw [mul_comm] at m
    exact Nat.cast_le.mp (m.le.trans ((lower p hp).trans (Nat.cast_le.mpr l)))
  obtain ⟨p,hp,hlt⟩ := hM T C big hne
    (NonCollinearFor.subset (Finset.coe_subset.mpr ht) h5) hc
  exact hlt.not_ge ((mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card ht)) he.le).trans (lower p hp))

end OMA.R_Erdos101_erdos_101_R34_H2_R1
