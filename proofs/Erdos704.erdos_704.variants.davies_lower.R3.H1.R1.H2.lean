import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R3_H1_R1

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal

theorem OMA.solution : OMA.R_Erdos704_erdos_704_variants_davies_lower_R3_H1_R1.H2 := by
  classical
  intro d
  let μ : Measure (Fin d → ℝ) := volume
  let denseAt := fun (A : Set (Fin d → ℝ)) (x : Fin d → ℝ) =>
    Tendsto (fun r : ℝ => μ (A ∩ closedBall x r) / μ (closedBall x r))
      (𝓝[>] 0) (𝓝 1)
  let bad := fun A => {x | ¬ (x ∈ A → denseAt A x)}
  let D := fun A => A \ toMeasurable μ (bad A)
  refine ⟨D, ?_, ?_⟩
  · intro A hA
    refine ⟨hA.diff (measurableSet_toMeasurable _ _), ?_⟩
    have h : μ (bad A) = 0 := by
      suffices ∀ᵐ x ∂μ.restrict A, denseAt A x from
        ae_iff.mp ((ae_restrict_iff' hA).mp this)
      filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ A 0]
        with x hx
      exact hx (fun _ : ℝ => x) id tendsto_id (Eventually.of_forall fun r => by simp)
    have hn : ∀ᵐ x ∂μ, x ∉ toMeasurable μ (bad A) := by
      simp only [ae_iff, not_not, setOf_mem_eq, measure_toMeasurable, h]
    filter_upwards [hn] with x hx ha using ⟨ha, hx⟩
  · have hd (A : Set (Fin d → ℝ)) (x : Fin d → ℝ) (hx : x ∈ D A) : denseAt A x :=
      (not_not.mp (show ¬ ¬ (x ∈ A → denseAt A x) from
        fun h => hx.2 (subset_toMeasurable μ (bad A) h))) hx.1
    intro A B _ hB x hx y hy P hP
    by_contra hn
    have lim := (hd A x hx).add (hd B y hy)
    have impossible : (1 : ℝ≥0∞) + 1 ≤ 1 := by
      apply le_of_tendsto lim
      apply Eventually.of_forall
      intro r
      let T := fun z => z + (y - x)
      have ball : T ⁻¹' closedBall y r = closedBall x r := by
        ext z
        simp only [mem_preimage, mem_closedBall, T, dist_eq_norm]
        rw [show z + (y - x) - y = z - x by abel]
      let U := A ∩ closedBall x r
      let V := T ⁻¹' (B ∩ closedBall y r)
      have dis : AEDisjoint μ U V := by
        change μ (U ∩ V) = 0
        apply measure_mono_null _ (ae_iff.mp hP)
        exact fun z hz hp => hn ⟨z, hz.1.1, hz.2.1, hp⟩
      have mv : MeasurableSet V :=
        (hB.inter measurableSet_closedBall).preimage (measurable_id.add measurable_const)
      have sub : U ∪ V ⊆ closedBall x r := by
        apply union_subset inter_subset_right
        exact (preimage_mono inter_subset_right).trans ball.subset
      have bound := measure_mono (μ := μ) sub
      rw [measure_union₀ mv.nullMeasurableSet dis] at bound
      have ev : μ V = μ (B ∩ closedBall y r) := measure_preimage_add_right μ _ _
      have eb : μ (closedBall y r) = μ (closedBall x r) := by
        rw [← ball]
        exact (measure_preimage_add_right μ (y - x) _).symm
      rw [ev] at bound
      change μ U / μ (closedBall x r) + μ (B ∩ closedBall y r) / μ (closedBall y r) ≤ 1
      rw [eb, ← ENNReal.add_div]
      exact (ENNReal.div_le_div_right bound _).trans ENNReal.div_self_le_one
    norm_num at impossible
