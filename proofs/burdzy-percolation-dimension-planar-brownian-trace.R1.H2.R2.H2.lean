import OMAReductions.R_burdzy_percolation_dimension_planar_brownian_trace_R1_H2_R2

/-!
Proof of `OMA.R_burdzy_percolation_dimension_planar_brownian_trace_R1_H2_R2.H2`:
For each `m : ℕ`, let `F m` be the set of `γ ∈ K` such that
`Metric.infDist (γ t) (Set.range w) ≤ 1 / (m + 1)` for every `t : Icc 0 1`.
Each `F m` is nonempty (from the hypothesis), antitone, and closed inside the compact set `K`
because evaluation and `Metric.infDist` are continuous. By compactness (`IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed`),
some `γ ∈ ⋂ m, F m` lies in `K` and has `Metric.infDist (γ t) (Set.range w) = 0` for all `t`,
hence `γ t ∈ closure (Set.range w)`.
-/

theorem OMA.solution : OMA.R_burdzy_percolation_dimension_planar_brownian_trace_R1_H2_R2.H2 := by
  intro K w hK hcov
  have hne_w : (Set.range w).Nonempty := by
    obtain ⟨γ₀, _, hγ₀⟩ := hcov 0
    obtain ⟨r₀, _⟩ := hγ₀ ⟨0, by norm_num⟩
    exact ⟨w r₀, r₀, rfl⟩
  let G : ℕ → Set (Set.Icc (0 : ℝ) 1 → (ℝ × ℝ)) := fun m =>
    ⋂ t : Set.Icc (0 : ℝ) 1,
      {γ | Metric.infDist (γ t) (Set.range w) ≤ 1 / ((m : ℝ) + 1)}
  let F : ℕ → Set (Set.Icc (0 : ℝ) 1 → (ℝ × ℝ)) := fun m => K ∩ G m
  have hclosed : ∀ m, IsClosed (G m) := fun m =>
    isClosed_iInter fun t =>
      isClosed_le ((Metric.continuous_infDist_pt (Set.range w)).comp (continuous_apply t))
        continuous_const
  have hne : ∀ m, (F m).Nonempty := by
    intro m
    obtain ⟨γ, hγK, hγ⟩ := hcov m
    refine ⟨γ, hγK, Set.mem_iInter.mpr fun t => ?_⟩
    obtain ⟨r, hr⟩ := hγ t
    exact (Metric.infDist_le_dist_of_mem (Set.mem_range_self r)).trans hr
  have hanti : ∀ m, F (m + 1) ⊆ F m := by
    intro m γ ⟨hγK, hγG⟩
    refine ⟨hγK, Set.mem_iInter.mpr fun t => ?_⟩
    have ht := Set.mem_iInter.mp hγG t
    have hle : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      gcongr
      norm_num
    exact ht.trans hle
  have hcomp : ∀ m, IsCompact (F m) := fun m => hK.inter_right (hclosed m)
  obtain ⟨γ, hγ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F hanti hne (hcomp 0) (fun m => hK.isClosed.inter (hclosed m))
  refine ⟨γ, ?_, ?_⟩
  · exact (Set.mem_iInter.mp hγ 0).1
  · rintro _ ⟨t, rfl⟩
    rw [Metric.mem_closure_iff_infDist_zero hne_w]
    have hnonneg : 0 ≤ Metric.infDist (γ t) (Set.range w) := Metric.infDist_nonneg
    have hle : ∀ m : ℕ, Metric.infDist (γ t) (Set.range w) ≤ 1 / ((m : ℝ) + 1) := fun m =>
      Set.mem_iInter.mp (Set.mem_iInter.mp hγ m).2 t
    exact le_antisymm (le_of_forall_pos_le_add fun ε hε => by
      rw [zero_add]
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      exact (hle m).trans hm.le) hnonneg
