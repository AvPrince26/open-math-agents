import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R3

/-!
Separate the correlation and density steps of Davies, Appendix B, from
the additional Borel regularity needed for the ambient measurable space.
-/

namespace OMA.R_Erdos704_erdos_704_variants_davies_lower_R3_H1_R1

open Filter MeasureTheory Set

/-- Fractional allocation with vanishing same-label products. The exceptional
set may depend on the displacement. -/
def H1 : Prop :=
  ∀ (d : ℕ), 5 ≤ d → ∀ (k : ℕ), (Erdos704.unitDistanceGraph d).Colorable k →
    ∃ p : Fin k → (Fin d → ℝ) → ℝ, (∀ i, Measurable (p i)) ∧
      (∀ᵐ x ∂volume, ∑ i, p i x = 1) ∧
      ∀ (v : Fin d → ℝ), dist (WithLp.toLp 2 0) (WithLp.toLp 2 v) = 1 →
        ∀ i, ∀ᵐ x ∂volume, p i x * p i (x + v) = 0

/-- Density-one representatives. Two density points admit simultaneous
translations back into their sets even with a prescribed conull constraint
on the first translated point. -/
def H2 : Prop :=
  ∀ (d : ℕ), ∃ D : Set (Fin d → ℝ) → Set (Fin d → ℝ),
    (∀ A, MeasurableSet A → MeasurableSet (D A) ∧
      (∀ᵐ x ∂volume, x ∈ A → x ∈ D A)) ∧
    ∀ A B, MeasurableSet A → MeasurableSet B →
      ∀ x ∈ D A, ∀ y ∈ D B, ∀ P : (Fin d → ℝ) → Prop,
        (∀ᵐ z ∂volume, P z) → ∃ z ∈ A, z + (y - x) ∈ B ∧ P z

/-- Removal of a null hole in a Borel independent cover. The new sets
may differ globally. Arbitrary completion on the hole would only ensure
Lebesgue measurability. -/
def H3 : Prop :=
  ∀ (d : ℕ), 5 ≤ d → ∀ (k : ℕ) (A : Fin k → Set (Fin d → ℝ)),
    (∀ i, MeasurableSet (A i)) →
    (∀ᵐ x ∂volume, ∃ i, x ∈ A i) →
    (∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ≠ 1) →
    ∃ B : Fin k → Set (Fin d → ℝ), (∀ i, MeasurableSet (B i)) ∧
      (∀ x, ∃ i, x ∈ B i) ∧
      ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ≠ 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos704_erdos_704_variants_davies_lower_R3.H1 := by
  classical
  intro hp hdens hr d hd k hc
  obtain ⟨p, hm, hs, hz⟩ := hp d hd k hc
  obtain ⟨D, hD, hpair⟩ := hdens d
  let A := fun i : Fin k => {x | p i x ≠ 0}
  have ma (i : Fin k) : MeasurableSet (A i) :=
    ((hm i) (measurableSet_singleton (0 : ℝ))).compl
  have cover : ∀ᵐ x ∂volume, ∃ i, x ∈ D (A i) := by
    have hall : ∀ᵐ x ∂volume, ∀ i, x ∈ A i → x ∈ D (A i) :=
      ae_all_iff.mpr fun i => (hD _ (ma i)).2
    filter_upwards [hs, hall] with x hsum hx
    by_contra! hn
    have he (i : Fin k) : p i x = 0 := by
      by_contra h
      exact hn i (hx i h)
    simp [he] at hsum
  have avoid : ∀ i, ∀ x ∈ D (A i), ∀ y ∈ D (A i),
      dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ≠ 1 := by
    intro i x hx y hy hxy
    have hv : dist (WithLp.toLp 2 (0 : Fin d → ℝ)) (WithLp.toLp 2 (y - x)) = 1 := by
      rw [WithLp.toLp_zero, WithLp.toLp_sub, dist_zero_left, ← dist_eq_norm, dist_comm]
      exact hxy
    obtain ⟨z, ha, hb, he⟩ := hpair _ _ (ma i) (ma i) x hx y hy _ (hz _ hv i)
    exact mul_ne_zero (show p i z ≠ 0 from ha) (show p i (z + (y - x)) ≠ 0 from hb) he
  obtain ⟨B, mb, cov, ind⟩ := hr d hd k (fun i => D (A i))
    (fun i => (hD _ (ma i)).1) cover avoid
  have least (x : Fin d → ℝ) : ∃ i, x ∈ B i ∧ ∀ j, x ∈ B j → i ≤ j := by
    let s := Finset.univ.filter fun i => x ∈ B i
    have h : s.Nonempty := by simpa [s, Finset.Nonempty] using cov x
    exact ⟨s.min' h, (Finset.mem_filter.mp (s.min'_mem h)).2,
      fun j hj => s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
  choose f hf hmin using least
  refine ⟨f, ?_, ?_⟩
  · intro i
    have eq : f ⁻¹' {i} = B i \ ⋃ j : Fin k, ⋃ (_ : j < i), B j := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, Set.mem_iUnion]
      constructor
      · rintro rfl
        exact ⟨hf x, fun ⟨j, hj, hx⟩ => hj.not_ge (hmin x j hx)⟩
      · rintro ⟨hi, hn⟩
        exact le_antisymm (hmin x i hi) (le_of_not_gt fun h => hn ⟨_, h, hf x⟩)
    rw [eq]
    exact (mb i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => mb j)
  · intro x y hxy he
    exact ind _ x (hf x) y (he.symm ▸ hf y) hxy

end OMA.R_Erdos704_erdos_704_variants_davies_lower_R3_H1_R1
