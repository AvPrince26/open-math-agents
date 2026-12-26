import OMAReductions.R_aist_ovals_problem_benguria_loss_R2

/-!
# Step Proof for the Benguria-Loss Ovals Conjecture (H3)

Source: https://arxiv.org/abs/2609.10775 (problem statement)
Proof follows:
- Durvudkhan Suragan, *A Proof of the Ovals Conjecture*, arXiv:2611.31665 (2026)
- Jochen Denzler, *Existence and Regularity for a Curvature Dependent Variational Problem*,
  arXiv:1301.6322 (2013) / Trans. Amer. Math. Soc. 367 (2015), 3829-3845

Self-contained Lean 4 / Mathlib proof of `H3`.
-/
open scoped BigOperators Real
open Filter Topology MeasureTheory Set intervalIntegral
namespace OvalsProof
lemma linear_ode_unique_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ t₁ : ℝ} (_hle : t₀ ≤ t₁) (A : ℝ → E →L[ℝ] E) (g : ℝ → E) {x y : ℝ → E}
    (hA : ContinuousOn A (Icc t₀ t₁))
    (hx : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (A t (x t) + g t) (Icc t₀ t₁) t)
    (hy : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (A t (y t) + g t) (Icc t₀ t₁) t)
    (h0 : x t₀ = y t₀) : EqOn x y (Icc t₀ t₁) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  set K : NNReal := ⟨max M 0, le_max_right M 0⟩
  let f : ℝ → E := fun t => x t - y t
  have hf_cont : ContinuousOn f (Icc t₀ t₁) := fun t ht =>
    ((hx t ht).sub (hy t ht)).continuousWithinAt
  have hf_deriv : ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt f (A t (f t)) (Ici t) t := by
    intro t ht
    have hd := (hx t ⟨ht.1, ht.2.le⟩).sub (hy t ⟨ht.1, ht.2.le⟩)
    have hsub_eq : (A t (x t) + g t) - (A t (y t) + g t) = A t (f t) := by
      simp [f, map_sub]
    rw [hsub_eq] at hd
    exact hd.mono_of_mem_nhdsWithin (by
      have : Icc t t₁ ∈ 𝓝[≥] t := Icc_mem_nhdsGE ht.2
      exact Filter.mem_of_superset this (Icc_subset_Icc_left ht.1))
  have hbd : ∀ t ∈ Ico t₀ t₁, ‖A t (f t)‖ ≤ (K : ℝ) * ‖f t‖ := by
    intro t ht
    calc ‖A t (f t)‖ ≤ ‖A t‖ * ‖f t‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K : ℝ) * ‖f t‖ := mul_le_mul_of_nonneg_right
          ((hM t ⟨ht.1, ht.2.le⟩).trans (le_max_left M 0)) (norm_nonneg _)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := K) (ε := 0)
    hf_cont hf_deriv (by simp [f, h0]) (fun t ht => by simpa using hbd t ht)
  intro t ht
  have := hgron t ht
  simp only [gronwallBound_ε0_δ0, norm_le_zero_iff] at this
  exact sub_eq_zero.mp this
lemma hda_neg {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun u => -f u) (-f') s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  refine hf.neg.congr fun t => ?_
  simp only [smul_eq_mul]; ring
section RelaxedVar
lemma clm_comp_memLp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ}
    (L : E →L[ℝ] F) {f : ℝ → E} (hf : MemLp f 2 μ) : MemLp (fun x => L (f x)) 2 μ :=
  (hf.norm.const_mul ‖L‖).mono' (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => L.le_opNorm (f x))
lemma memLp_inner_int {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ℝ} {f g : ℝ → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun s => inner ℝ (f s) (g s)) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
    (Eventually.of_forall fun s => norm_inner_le_norm (f s) (g s))
lemma memLp_union_set {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    {s t : Set ℝ} (hs_m : MeasurableSet s) (ht_m : MeasurableSet t) {f : ℝ → E}
    (hs : MemLp f 2 (μ.restrict s)) (ht : MemLp f 2 (μ.restrict t)) :
    MemLp f 2 (μ.restrict (s ∪ t)) := by
  have h1 : MemLp (Set.indicator s f) 2 (μ.restrict (s ∪ t)) := by
    rw [memLp_indicator_iff_restrict hs_m, Measure.restrict_restrict hs_m,
      Set.inter_eq_self_of_subset_left Set.subset_union_left]
    exact hs
  have h2 : MemLp (Set.indicator sᶜ f) 2 (μ.restrict (s ∪ t)) := by
    rw [memLp_indicator_iff_restrict hs_m.compl, Measure.restrict_restrict hs_m.compl]
    exact ht.mono_measure (Measure.restrict_mono (show sᶜ ∩ (s ∪ t) ⊆ t from fun x ⟨hx2, hx1⟩ => hx1.resolve_left hx2) le_rfl)
  exact (h1.add h2).ae_eq (Eventually.of_forall fun x => by
    by_cases hxs : x ∈ s <;> simp [Set.indicator, hxs])
lemma continuousOn_memLp_Ioc {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (volume.restrict (Ioc a b)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hM x (Ioc_subset_Icc_self hx)
lemma memLp_smul_const_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 μ) (v : E) : MemLp (fun x => f x • v) 2 μ :=
  (hf.norm.const_mul ‖v‖).mono' (hf.aestronglyMeasurable.smul_const v)
    (Eventually.of_forall fun x => by rw [norm_smul, mul_comm])
lemma diagonal_bounded_complex {R : ℝ} (c : ℕ → ℕ → ℂ) (hbd : ∀ k n, ‖c k n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (clim : ℕ → ℂ), StrictMono φ ∧
      ∀ n, Tendsto (fun k => c (φ k) n) atTop (𝓝 (clim n)) := by
  have hstep : ∀ (n : ℕ) (s : ℕ → ℕ), StrictMono s →
      ∃ (τ : ℕ → ℕ) (lim : ℂ), StrictMono τ ∧
        Tendsto (fun k => c (s (τ k)) n) atTop (𝓝 lim) := fun n s _ => by
    obtain ⟨lim, _, τ, hτ, ht⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq
      (x := fun k => c (s k) n) (fun k => by simp [Metric.mem_closedBall, dist_zero_right, hbd])
    exact ⟨τ, lim, hτ, ht⟩
  let build : ℕ → {s : ℕ → ℕ // StrictMono s} := fun n =>
    Nat.rec ⟨id, strictMono_id⟩
      (fun m p =>
        let τ := (hstep m p.1 p.2).choose
        have hτ : StrictMono τ := (hstep m p.1 p.2).choose_spec.choose_spec.1
        ⟨p.1 ∘ τ, p.2.comp hτ⟩) n
  let clim : ℕ → ℂ := fun n => (hstep n (build n).1 (build n).2).choose_spec.choose
  let φ : ℕ → ℕ := fun k => (build (k + 1)).1 k
  have hstrict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    change (build (k + 1)).1 k < (build (k + 2)).1 (k + 1)
    let τ := (hstep (k + 1) (build (k + 1)).1 (build (k + 1)).2).choose
    have hτ : StrictMono τ := (hstep (k + 1) (build (k + 1)).1 (build (k + 1)).2).choose_spec.choose_spec.1
    change (build (k + 1)).1 k < (build (k + 1)).1 (τ (k + 1))
    exact (build (k + 1)).2 (lt_of_lt_of_le (Nat.lt_succ_self k) (hτ.id_le (k + 1)))
  have hsub : ∀ n m, n ≤ m → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (build m).1 = (build n).1 ∘ ρ := by
    intro n m hnm
    induction hnm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨ρ, hρ, heq⟩ := ih
      let τ := (hstep m (build m).1 (build m).2).choose
      have hτ : StrictMono τ := (hstep m (build m).1 (build m).2).choose_spec.choose_spec.1
      refine ⟨ρ ∘ τ, hρ.comp hτ, ?_⟩
      change (build m).1 ∘ τ = (build n).1 ∘ (ρ ∘ τ)
      rw [heq]; rfl
  refine ⟨φ, clim, hstrict, fun n => ?_⟩
  have hlim_n : Tendsto (fun k => c ((build (n + 1)).1 k) n) atTop (𝓝 (clim n)) :=
    (hstep n (build n).1 (build n).2).choose_spec.choose_spec.2
  rw [Metric.tendsto_atTop] at hlim_n ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim_n ε hε
  refine ⟨max N n, fun k hk => ?_⟩
  have hkn : n ≤ k := (le_max_right N n).trans hk
  obtain ⟨ρ, hρ, heq⟩ := hsub (n + 1) (k + 1) (Nat.succ_le_succ hkn)
  have hφ_eq : φ k = (build (n + 1)).1 (ρ k) := by
    change (build (k + 1)).1 k = _; rw [heq]; rfl
  rw [hφ_eq]
  exact hN (ρ k) (((le_max_left N n).trans hk).trans (hρ.id_le k))
lemma weak_seq_compact_L2_Ioc01 {B : ℝ} (hB : 0 ≤ B)
    (g : ℕ → ℝ → ℝ)
    (hmem : ∀ k, MemLp (g k) 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hbd : ∀ k, ∫ s in (0 : ℝ)..1, (g k s) ^ 2 ≤ B) :
    ∃ (φ : ℕ → ℕ) (glim : ℝ → ℝ), StrictMono φ ∧
      MemLp glim 2 (volume.restrict (Ioc (0 : ℝ) 1)) ∧
      (∀ (h : ℝ → ℝ), MemLp h 2 (volume.restrict (Ioc (0 : ℝ) 1)) →
        Tendsto (fun k => ∫ s in (0 : ℝ)..1, g (φ k) s * h s) atTop
          (𝓝 (∫ s in (0 : ℝ)..1, glim s * h s))) := by
  let μ01 : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hmp : MeasurePreserving ((↑) : ℝ → UnitAddCircle) μ01 volume := by
    simpa [μ01, zero_add] using UnitAddCircle.measurePreserving_mk (0 : ℝ)
  have hhaar : (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) = (volume : Measure UnitAddCircle) := by
    have hv := @AddCircle.volume_eq_smul_haarAddCircle 1 ⟨one_pos⟩
    simpa using hv.symm
  let mkLp : ∀ (f : ℝ → ℝ), MemLp f 2 μ01 → Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
    fun f hf =>
      have hf' : MemLp f 2 (volume.restrict (Ioc 0 (0 + 1))) := by simpa [zero_add, μ01] using hf
      have hfC : MemLp (fun s => (f s : ℂ)) 2 (volume.restrict (Ioc 0 (0 + 1))) :=
        clm_comp_memLp Complex.ofRealCLM hf'
      have hlift : MemLp (AddCircle.liftIoc 1 0 (fun s => (f s : ℂ))) 2 volume :=
        hfC.memLp_liftIoc
      (hhaar ▸ hlift).toLp _
  let F : ℕ → Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) := fun k => mkLp (g k) (hmem k)
  let e : ℕ ≃ ℤ := (Denumerable.eqv ℤ).symm
  have hF_norm_sq : ∀ k, ‖F k‖ ^ 2 ≤ B := by
    intro k
    have hre := congrArg RCLike.re (@MeasureTheory.L2.inner_def UnitAddCircle ℂ ℂ _ _ _ _ _ (F k) (F k))
    have hre' : (∫ t : UnitAddCircle, inner ℂ ((F k) t) ((F k) t) ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩)).re =
        ∫ t : UnitAddCircle, (inner ℂ ((F k) t) ((F k) t)).re ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
      (Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner (F k) (F k))).symm
    change (inner ℂ (F k) (F k)).re = _ at hre
    have hre_eq : ∫ t : UnitAddCircle, (inner ℂ ((F k) t) ((F k) t)).re ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) =
        (inner ℂ (F k) (F k)).re := hre'.symm.trans hre.symm
    have hnorm_eq : ‖F k‖ ^ 2 = ∫ t : UnitAddCircle, ‖(F k) t‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) := by
      have h1 : ‖F k‖ ^ 2 = (inner ℂ (F k) (F k)).re := by
        simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) (F k)).symm
      rw [h1, ← hre_eq]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => by
        simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) ((F k) t))
    have hnorm_vol : ‖F k‖ ^ 2 = ∫ t : UnitAddCircle, ‖(F k) t‖ ^ 2 ∂volume := by
      rw [hnorm_eq]; congr 1
    rw [hnorm_vol, ← UnitAddCircle.integral_preimage 0]
    have hcongr : ∫ s in Ioc (0 : ℝ) (0 + 1), ‖(F k) (s : UnitAddCircle)‖ ^ 2 =
        ∫ s in (0 : ℝ)..1, (g k s) ^ 2 := by
      rw [zero_add, intervalIntegral.integral_of_le zero_le_one]
      refine MeasureTheory.integral_congr_ae ?_
      have hgk' : MemLp (g k) 2 (volume.restrict (Ioc 0 (0 + 1))) := by simpa [zero_add, μ01] using hmem k
      have hlift_m : MemLp (AddCircle.liftIoc 1 0 (fun t => (g k t : ℂ))) 2 volume :=
        (clm_comp_memLp Complex.ofRealCLM hgk').memLp_liftIoc
      have hcoe : (F k : UnitAddCircle → ℂ) =ᵐ[volume] AddCircle.liftIoc 1 0 (fun t => (g k t : ℂ)) := by
        have hc := (hhaar ▸ hlift_m).coeFn_toLp
        change (F k : UnitAddCircle → ℂ) =ᵐ[@AddCircle.haarAddCircle 1 ⟨one_pos⟩] _ at hc
        exact hhaar ▸ hc
      have hpull := hmp.quasiMeasurePreserving.ae hcoe
      filter_upwards [hpull, ae_restrict_mem measurableSet_Ioc] with s hs hsm
      change ‖(F k) (s : UnitAddCircle)‖ ^ 2 = (g k s) ^ 2
      rw [show (F k) (s : UnitAddCircle) = AddCircle.liftIoc 1 0 (fun t => (g k t : ℂ)) (s : UnitAddCircle) from hs]
      rw [AddCircle.liftIoc_coe_apply (by simpa [zero_add] using hsm)]
      simp [sq_abs]
    rw [hcongr]; exact hbd k
  have hcoef_bd : ∀ k n, ‖(@fourierBasis 1 ⟨one_pos⟩).repr (F k) (e n)‖ ≤ Real.sqrt B := by
    intro k n
    have h1 := (@fourierBasis 1 ⟨one_pos⟩).repr.norm_map (F k)
    have h2 : ‖(@fourierBasis 1 ⟨one_pos⟩).repr (F k) (e n)‖ ≤ ‖(@fourierBasis 1 ⟨one_pos⟩).repr (F k)‖ :=
      lp.norm_apply_le_norm (by norm_num) _ (e n)
    rw [h1] at h2
    refine h2.trans ?_
    exact (Real.le_sqrt (norm_nonneg _) hB).mpr (hF_norm_sq k)
  obtain ⟨φ, climN, hφ_mono, hclimN⟩ := diagonal_bounded_complex
    (fun k n => (@fourierBasis 1 ⟨one_pos⟩).repr (F k) (e n)) hcoef_bd
  let clim : ℤ → ℂ := fun i => climN (e.symm i)
  have hclim : ∀ i : ℤ, Tendsto (fun k => (@fourierBasis 1 ⟨one_pos⟩).repr (F (φ k)) i) atTop (𝓝 (clim i)) := by
    intro i; simpa [clim] using hclimN (e.symm i)
  have hfin_sum : ∀ s : Finset ℤ, ∑ i ∈ s, ‖clim i‖ ^ 2 ≤ B := by
    intro s
    have ht : Tendsto (fun k => ∑ i ∈ s, ‖(@fourierBasis 1 ⟨one_pos⟩).repr (F (φ k)) i‖ ^ 2)
        atTop (𝓝 (∑ i ∈ s, ‖clim i‖ ^ 2)) :=
      tendsto_finset_sum s fun i _ => ((hclim i).norm).pow 2
    refine le_of_tendsto ht (Eventually.of_forall fun k => ?_)
    have hhs := @hasSum_sq_fourierCoeff 1 ⟨one_pos⟩ (F (φ k))
    have hre := congrArg RCLike.re (@MeasureTheory.L2.inner_def UnitAddCircle ℂ ℂ _ _ _ _ _ (F (φ k)) (F (φ k)))
    have hre' : (∫ t : UnitAddCircle, inner ℂ ((F (φ k)) t) ((F (φ k)) t) ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩)).re =
        ∫ t : UnitAddCircle, (inner ℂ ((F (φ k)) t) ((F (φ k)) t)).re ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
      (Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner (F (φ k)) (F (φ k)))).symm
    change (inner ℂ (F (φ k)) (F (φ k))).re = _ at hre
    have hre_eq : ∫ t : UnitAddCircle, ‖(F (φ k)) t‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) = ‖F (φ k)‖ ^ 2 := by
      have h1 : ‖F (φ k)‖ ^ 2 = (inner ℂ (F (φ k)) (F (φ k))).re := by
        simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) (F (φ k))).symm
      have h2 : (inner ℂ (F (φ k)) (F (φ k))).re =
          ∫ t : UnitAddCircle, (inner ℂ ((F (φ k)) t) ((F (φ k)) t)).re ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
        hre.trans hre'
      rw [h1, h2]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun t =>
        (by simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) ((F (φ k)) t)).symm :
          ‖(F (φ k)) t‖ ^ 2 = (inner ℂ ((F (φ k)) t) ((F (φ k)) t)).re))
    calc ∑ i ∈ s, ‖(@fourierBasis 1 ⟨one_pos⟩).repr (F (φ k)) i‖ ^ 2
        = ∑ i ∈ s, ‖@fourierCoeff 1 ⟨one_pos⟩ ℂ _ _ (F (φ k)) i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_; rw [fourierBasis_repr]
      _ ≤ ∫ t : UnitAddCircle, ‖(F (φ k)) t‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
            hhs.summable.sum_le_tsum s (fun _ _ => sq_nonneg _) |>.trans_eq hhs.tsum_eq
      _ = ‖F (φ k)‖ ^ 2 := hre_eq
      _ ≤ B := hF_norm_sq (φ k)
  have hmemℓ : Memℓp clim 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    exact summable_of_sum_le (fun _ => by positivity) (fun s => by simpa using hfin_sum s)
  let G : Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
    (@fourierBasis 1 ⟨one_pos⟩).repr.symm ⟨clim, hmemℓ⟩
  have hG_norm : ‖G‖ ≤ Real.sqrt B := by
    have h1 : ‖G‖ = ‖(⟨clim, hmemℓ⟩ : lp (fun _ : ℤ => ℂ) 2)‖ := by
      simp [G]
    rw [h1]
    have hhs := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (⟨clim, hmemℓ⟩ : lp (fun _ : ℤ => ℂ) 2)
    have hsq : ‖(⟨clim, hmemℓ⟩ : lp (fun _ : ℤ => ℂ) 2)‖ ^ 2 ≤ B := by
      have : ‖(⟨clim, hmemℓ⟩ : lp (fun _ : ℤ => ℂ) 2)‖ ^ 2 = ∑' i : ℤ, ‖clim i‖ ^ 2 := by
        simpa using hhs.tsum_eq.symm
      rw [this]
      exact (summable_of_sum_le (fun _ => by positivity) (fun s => by simpa using hfin_sum s)).tsum_le_of_sum_le
        (fun s => by simpa using hfin_sum s)
    exact (Real.le_sqrt (norm_nonneg _) hB).mpr hsq
  have hweak : ∀ H : Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨one_pos⟩),
      Tendsto (fun k => inner ℂ H (F (φ k))) atTop (𝓝 (inner ℂ H G)) := by
    intro H
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsum := (@fourierBasis 1 ⟨one_pos⟩).hasSum_repr H
    have hev := Metric.tendsto_nhds.mp hsum (ε / (4 * (Real.sqrt B + 1))) (by positivity)
    obtain ⟨s, hs⟩ := hev.exists
    let P := ∑ i ∈ s, (@fourierBasis 1 ⟨one_pos⟩).repr H i • (@fourierBasis 1 ⟨one_pos⟩) i
    have hHP : ‖H - P‖ < ε / (4 * (Real.sqrt B + 1)) := by
      simpa [dist_eq_norm, norm_sub_rev, P] using hs
    have hP_lim : Tendsto (fun k => inner ℂ P (F (φ k))) atTop (𝓝 (inner ℂ P G)) := by
      rw [show (fun k => inner ℂ P (F (φ k))) = fun k => ∑ i ∈ s,
          (starRingEnd ℂ) ((@fourierBasis 1 ⟨one_pos⟩).repr H i) * inner ℂ ((@fourierBasis 1 ⟨one_pos⟩) i) (F (φ k)) from
        funext fun k => by simp only [P, sum_inner, inner_smul_left]]
      rw [show inner ℂ P G = ∑ i ∈ s,
          (starRingEnd ℂ) ((@fourierBasis 1 ⟨one_pos⟩).repr H i) * inner ℂ ((@fourierBasis 1 ⟨one_pos⟩) i) G by
        simp only [P, sum_inner, inner_smul_left]]
      refine tendsto_finset_sum s fun i _ => ?_
      refine Tendsto.const_mul _ ?_
      have h1 := hclim i
      have hG_i : (@fourierBasis 1 ⟨one_pos⟩).repr G i = clim i := by simp [G]
      rw [← hG_i] at h1
      simpa [HilbertBasis.repr_apply_apply] using h1
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hP_lim) (ε / 2) (by linarith)
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have htri : inner ℂ H (F (φ k)) - inner ℂ H G =
        inner ℂ (H - P) (F (φ k) - G) + (inner ℂ P (F (φ k)) - inner ℂ P G) := by
      simp only [inner_sub_left, inner_sub_right]; ring
    rw [htri]
    have hFG_bd : ‖F (φ k) - G‖ ≤ 2 * Real.sqrt B := by
      calc ‖F (φ k) - G‖ ≤ ‖F (φ k)‖ + ‖G‖ := norm_sub_le _ _
        _ ≤ Real.sqrt B + Real.sqrt B := add_le_add ((Real.le_sqrt (norm_nonneg _) hB).mpr (hF_norm_sq (φ k))) hG_norm
        _ = 2 * Real.sqrt B := by ring
    have h1 : ‖inner ℂ (H - P) (F (φ k) - G)‖ < ε / 2 := by
      calc ‖inner ℂ (H - P) (F (φ k) - G)‖
          ≤ ‖H - P‖ * ‖F (φ k) - G‖ := norm_inner_le_norm _ _
        _ ≤ ‖H - P‖ * (2 * (Real.sqrt B + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (4 * (Real.sqrt B + 1))) * (2 * (Real.sqrt B + 1)) :=
            mul_lt_mul_of_pos_right hHP (by positivity)
        _ = ε / 2 := by field_simp [(by positivity : (0 : ℝ) < Real.sqrt B + 1).ne']; ring
    have h2 : ‖inner ℂ P (F (φ k)) - inner ℂ P G‖ < ε / 2 := by simpa [dist_eq_norm] using hN k hk
    exact (norm_add_le _ _).trans_lt (by linarith)
  let glim : ℝ → ℝ := fun s => (G (s : UnitAddCircle)).re
  have hG_mem : MemLp (fun s : ℝ => G (s : UnitAddCircle)) 2 μ01 := by
    have hG_vol : MemLp (G : UnitAddCircle → ℂ) 2 volume := by rw [← hhaar]; exact Lp.memLp G
    exact hG_vol.comp_measurePreserving hmp
  have hglim_mem : MemLp glim 2 μ01 := clm_comp_memLp Complex.reCLM hG_mem
  refine ⟨φ, glim, hφ_mono, hglim_mem, fun h hh => ?_⟩
  let H := mkLp h hh
  have hlim_re := Complex.continuous_re.continuousAt.tendsto.comp (hweak H)
  have hlhs : ∀ k, (inner ℂ H (F (φ k))).re = ∫ s in (0 : ℝ)..1, g (φ k) s * h s := by
    intro k
    have hre' : (∫ t : UnitAddCircle, inner ℂ (H t) ((F (φ k)) t) ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩)).re =
        ∫ t : UnitAddCircle, (inner ℂ (H t) ((F (φ k)) t)).re ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
      (Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner H (F (φ k)))).symm
    change (∫ t : UnitAddCircle, inner ℂ (H t) ((F (φ k)) t) ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩)).re = _
    rw [hre']
    have hvol : ∫ t : UnitAddCircle, (inner ℂ (H t) ((F (φ k)) t)).re ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) =
        ∫ t : UnitAddCircle, (inner ℂ (H t) ((F (φ k)) t)).re ∂volume := by congr 1
    rw [hvol, ← UnitAddCircle.integral_preimage 0, zero_add, intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.integral_congr_ae ?_
    have hh' : MemLp h 2 (volume.restrict (Ioc 0 (0 + 1))) := by simpa [zero_add, μ01] using hh
    have hgk' : MemLp (g (φ k)) 2 (volume.restrict (Ioc 0 (0 + 1))) := by simpa [zero_add, μ01] using hmem (φ k)
    have hc1 := hmp.quasiMeasurePreserving.ae (by rw [← hhaar]; exact (hhaar ▸ (clm_comp_memLp Complex.ofRealCLM hh').memLp_liftIoc).coeFn_toLp :
      ∀ᵐ t ∂volume, H t = AddCircle.liftIoc 1 0 (fun s => (h s : ℂ)) t)
    have hc2 := hmp.quasiMeasurePreserving.ae (by rw [← hhaar]; exact (hhaar ▸ (clm_comp_memLp Complex.ofRealCLM hgk').memLp_liftIoc).coeFn_toLp :
      ∀ᵐ t ∂volume, (F (φ k)) t = AddCircle.liftIoc 1 0 (fun s => (g (φ k) s : ℂ)) t)
    filter_upwards [hc1, hc2, ae_restrict_mem measurableSet_Ioc] with s hs1 hs2 hsm
    change (inner ℂ (H (s : UnitAddCircle)) ((F (φ k)) (s : UnitAddCircle))).re = g (φ k) s * h s
    rw [show H (s : UnitAddCircle) = (h s : ℂ) by rw [hs1]; exact AddCircle.liftIoc_coe_apply (by simpa [zero_add] using hsm),
      show (F (φ k)) (s : UnitAddCircle) = (g (φ k) s : ℂ) by rw [hs2]; exact AddCircle.liftIoc_coe_apply (by simpa [zero_add] using hsm)]
    simp [RCLike.inner_apply, mul_comm]
  have hrhs : (inner ℂ H G).re = ∫ s in (0 : ℝ)..1, glim s * h s := by
    have hre' : (∫ t : UnitAddCircle, inner ℂ (H t) (G t) ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩)).re =
        ∫ t : UnitAddCircle, (inner ℂ (H t) (G t)).re ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
      (Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner H G)).symm
    change (∫ t : UnitAddCircle, inner ℂ (H t) (G t) ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩)).re = _
    rw [hre']
    have hvol : ∫ t : UnitAddCircle, (inner ℂ (H t) (G t)).re ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) =
        ∫ t : UnitAddCircle, (inner ℂ (H t) (G t)).re ∂volume := by congr 1
    rw [hvol, ← UnitAddCircle.integral_preimage 0, zero_add, intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.integral_congr_ae ?_
    have hh' : MemLp h 2 (volume.restrict (Ioc 0 (0 + 1))) := by simpa [zero_add, μ01] using hh
    have hlift_h : MemLp (AddCircle.liftIoc 1 0 (fun s => (h s : ℂ))) 2 volume :=
      (clm_comp_memLp Complex.ofRealCLM hh').memLp_liftIoc
    have hc1_v : (H : UnitAddCircle → ℂ) =ᵐ[volume] AddCircle.liftIoc 1 0 (fun s => (h s : ℂ)) := by
      have hc := (hhaar ▸ hlift_h).coeFn_toLp
      change (H : UnitAddCircle → ℂ) =ᵐ[@AddCircle.haarAddCircle 1 ⟨one_pos⟩] _ at hc
      exact hhaar ▸ hc
    have hc1 := hmp.quasiMeasurePreserving.ae hc1_v
    filter_upwards [hc1, ae_restrict_mem measurableSet_Ioc] with s hs1 hsm
    change (inner ℂ (H (s : UnitAddCircle)) (G (s : UnitAddCircle))).re = glim s * h s
    rw [show H (s : UnitAddCircle) = (h s : ℂ) by rw [show H (s : UnitAddCircle) = _ from hs1]; exact AddCircle.liftIoc_coe_apply (by simpa [zero_add] using hsm)]
    simp [RCLike.inner_apply, glim, mul_comm]
  simpa [Function.comp_def, hlhs, hrhs] using hlim_re
end RelaxedVar
section RelaxedVarB
lemma h1_ibp {a b : ℝ} (hab : a ≤ b) {g h h' : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc a b))
    (hh : ∀ s ∈ Icc a b, HasDerivAt h (h' s) s)
    (hh' : ContinuousOn h' (Icc a b)) :
    ∫ s in a..b, h' s * (∫ t in a..s, g t) =
      h b * (∫ t in a..b, g t) - ∫ t in a..b, h t * g t := by
  let μI : Measure ℝ := volume.restrict (Ioc a b)
  let K : ℝ → ℝ → ℝ := fun s t => if t ≤ s then h' s * g t else 0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh'
  set M' : ℝ := max M 0
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μI.prod μI) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => h' p.1) (μI.prod μI) :=
      (hh'.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self).comp_fst
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2) (μI.prod μI) :=
      hg.aestronglyMeasurable.comp_snd
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      isClosed_le continuous_snd continuous_fst |>.measurableSet
    exact (h1.mul h2).indicator hset |>.congr (Eventually.of_forall fun p => by
      simp [Function.uncurry, K, Set.indicator])
  have hK_int : Integrable (Function.uncurry K) (μI.prod μI) := by
    have hdom : Integrable (fun p : ℝ × ℝ => M' * ‖g p.2‖) (μI.prod μI) :=
      (integrable_const M').mul_prod hg.norm
    refine hdom.mono' hK_meas ?_
    have hmem1 : ∀ᵐ p ∂(μI.prod μI), p.1 ∈ Ioc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hmem1] with p hp
    simp only [Function.uncurry, K]
    split_ifs
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hM p.1 (Ioc_subset_Icc_self hp)).trans (le_max_left M 0)) (norm_nonneg _)
    · rw [norm_zero]; positivity
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hlhs : ∫ s, ∫ t, K s t ∂μI ∂μI = ∫ s in a..b, h' s * (∫ t in a..s, g t) := by
    rw [intervalIntegral.integral_of_le hab]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsub : ∫ t, K s t ∂μI = ∫ t in Ioc a s, h' s * g t := by
      have : ∫ t, K s t ∂μI = ∫ t, Set.indicator (Iic s) (fun t => h' s * g t) t ∂μI := by
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
        by_cases ht : t ≤ s <;> simp [K, Set.indicator, ht]
      rw [this, MeasureTheory.integral_indicator measurableSet_Iic]
      congr 1; simp only [μI, Measure.restrict_restrict measurableSet_Iic]
      congr 1; ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [hsub, MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hs.1.le]
  have hrhs : ∫ t, ∫ s, K s t ∂μI ∂μI = h b * (∫ t in a..b, g t) - ∫ t in a..b, h t * g t := by
    have hinner : ∫ t, ∫ s, K s t ∂μI ∂μI = ∫ t in Ioc a b, (h b - h t) * g t := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hsub : ∫ s, K s t ∂μI = ∫ s in Ioc t b, h' s * g t := by
        have h1 : ∫ s, K s t ∂μI = ∫ s, Set.indicator (Ici t) (fun s => h' s * g t) s ∂μI := by
          refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s => ?_)
          by_cases hs : t ≤ s <;> simp [K, Set.indicator, hs]
        rw [h1, MeasureTheory.integral_indicator measurableSet_Ici]
        have hset_eq : Ici t ∩ Ioc a b = Ico t b ∪ {b} := by
          ext s; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_union, mem_Ico, mem_singleton_iff]
          constructor
          · rintro ⟨h1, _, h3⟩
            rcases h3.eq_or_lt with rfl | hlt
            · exact Or.inr rfl
            · exact Or.inl ⟨h1, hlt⟩
          · rintro (⟨h1, h2⟩ | rfl)
            · exact ⟨h1, lt_of_lt_of_le ht.1 h1, h2.le⟩
            · exact ⟨ht.2, lt_of_lt_of_le ht.1 ht.2, le_rfl⟩
        have hvol_eq : (volume.restrict (Ici t ∩ Ioc a b)) = volume.restrict (Ioc t b) := by
          rw [show volume.restrict (Ici t ∩ Ioc a b) = volume.restrict (Icc t b) by
            congr 1; ext s; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
            exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, lt_of_lt_of_le ht.1 h1, h2⟩⟩]
          exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
        simp only [μI, Measure.restrict_restrict measurableSet_Ici, hvol_eq]
      rw [hsub, MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le ht.2]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
        (fun s hs => (hh s ⟨ht.1.le.trans hs.1, hs.2⟩).continuousAt.continuousWithinAt)
        (fun s hs => hh s ⟨ht.1.le.trans hs.1.le, hs.2.le⟩)
        ((hh'.mono (Icc_subset_Icc_left ht.1.le)).intervalIntegrable_of_Icc ht.2)
      rw [hftc]
    rw [hinner]
    have h1 : IntegrableOn (fun t => h b * g t) (Ioc a b) := hg.const_mul (h b)
    have hhc : ContinuousOn h (Icc a b) := fun s hs => (hh s hs).continuousAt.continuousWithinAt
    have h2 : IntegrableOn (fun t => h t * g t) (Ioc a b) := by
      obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn hhc
      refine (hg.norm.const_mul (max H 0)).mono'
        ((hhc.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self).mul hg.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hH t (Ioc_subset_Icc_self ht)).trans (le_max_left H 0)) (norm_nonneg _)
    have heq : (fun t => (h b - h t) * g t) = fun t => h b * g t - h t * g t := by ext t; ring
    rw [heq, MeasureTheory.integral_sub h1 h2, MeasureTheory.integral_const_mul,
      intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  rw [← hlhs, ← hrhs]
  exact hswap
lemma h1_sq_eq {m : ℕ} {a b : ℝ} (hab : a ≤ b)
    (ψ₀ : EuclideanSpace ℝ (Fin m)) (g : ℝ → EuclideanSpace ℝ (Fin m))
    (hg : MemLp g 2 (volume.restrict (Ioc a b))) :
    ‖ψ₀ + ∫ t in a..b, g t‖ ^ 2 - ‖ψ₀‖ ^ 2 =
      2 * ∫ t in a..b, inner ℝ (ψ₀ + ∫ u in a..t, g u) (g t) := by
  let μI : Measure ℝ := volume.restrict (Ioc a b)
  have hL1 : IntegrableOn g (Ioc a b) := hg.integrable one_le_two
  let v := ∫ t in a..b, g t
  have hsq_exp : ‖ψ₀ + v‖ ^ 2 - ‖ψ₀‖ ^ 2 = 2 * inner ℝ ψ₀ v + ‖v‖ ^ 2 := by
    rw [norm_add_sq_real]; ring
  have hlin : ∫ t in a..b, inner ℝ ψ₀ (g t) = inner ℝ ψ₀ v := by
    have hclm := (innerSL ℝ ψ₀).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hL1)
    simpa [innerSL_apply_apply, v] using hclm
  have hF_int : Integrable (fun p : ℝ × ℝ => inner ℝ (g p.1) (g p.2)) (μI.prod μI) := by
    have hdom : Integrable (fun p : ℝ × ℝ => ‖g p.1‖ * ‖g p.2‖) (μI.prod μI) :=
      hL1.norm.mul_prod hL1.norm
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => inner ℝ (g p.1) (g p.2)) (μI.prod μI) :=
      (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
        (hL1.aestronglyMeasurable.comp_fst.prodMk hL1.aestronglyMeasurable.comp_snd)
    exact hdom.mono' hmeas (Eventually.of_forall fun p => norm_inner_le_norm _ _)
  have hnorm_v : ‖v‖ ^ 2 = 2 * ∫ t in a..b, inner ℝ (∫ u in a..t, g u) (g t) := by
    have hprod_eq : ‖v‖ ^ 2 = ∫ t, ∫ u, inner ℝ (g u) (g t) ∂μI ∂μI := by
      rw [← real_inner_self_eq_norm_sq, show v = ∫ u, g u ∂μI from intervalIntegral.integral_of_le hab]
      have h1 : inner ℝ (∫ u, g u ∂μI) (∫ t, g t ∂μI) = ∫ t, inner ℝ (∫ u, g u ∂μI) (g t) ∂μI := by
        have hcc := (innerSL ℝ (∫ u, g u ∂μI)).integral_comp_comm hL1
        simp only [innerSL_apply_apply] at hcc
        exact hcc.symm
      rw [h1]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
      have h2 := (innerSL ℝ (g t)).integral_comp_comm hL1
      simpa [innerSL_apply_apply, real_inner_comm] using h2.symm
    let S₁ : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
    let S₂ : Set (ℝ × ℝ) := {p | p.2 < p.1}
    have hS1m : MeasurableSet S₁ := (isClosed_le continuous_fst continuous_snd).measurableSet
    have hS2m : MeasurableSet S₂ := (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hsplit : ∫ p, inner ℝ (g p.1) (g p.2) ∂(μI.prod μI) =
        (∫ p in S₁, inner ℝ (g p.1) (g p.2) ∂(μI.prod μI)) +
        (∫ p in S₂, inner ℝ (g p.1) (g p.2) ∂(μI.prod μI)) := by
      have hu := MeasureTheory.setIntegral_union (μ := μI.prod μI) (f := fun p : ℝ × ℝ => inner ℝ (g p.1) (g p.2))
        (s := S₁) (t := S₂) (disjoint_left.mpr fun p h1 h2 => not_lt_of_ge h1 (show p.2 < p.1 from h2)) hS2m hF_int.integrableOn hF_int.integrableOn
      have huniv : S₁ ∪ S₂ = Set.univ := by ext p; exact le_or_gt p.1 p.2 |> fun h => by simp [S₁, S₂, h]
      rw [huniv, MeasureTheory.setIntegral_univ] at hu
      exact hu
    have hsymm : ∫ p in S₂, inner ℝ (g p.1) (g p.2) ∂(μI.prod μI) =
        ∫ p in S₁, inner ℝ (g p.1) (g p.2) ∂(μI.prod μI) := by
      have hswap_mp := Measure.measurePreserving_swap (μ := μI) (ν := μI)
      have h1 : ∫ p in S₂, inner ℝ (g p.1) (g p.2) ∂(μI.prod μI) =
          ∫ p, Set.indicator {q : ℝ × ℝ | q.1 < q.2} (fun q => inner ℝ (g q.1) (g q.2)) p ∂(μI.prod μI) := by
        rw [← MeasureTheory.integral_indicator hS2m]
        have hcomp : ∫ p, Set.indicator S₂ (fun q => inner ℝ (g q.1) (g q.2)) (Prod.swap p) ∂(μI.prod μI) =
            ∫ p, Set.indicator S₂ (fun q => inner ℝ (g q.1) (g q.2)) p ∂(μI.prod μI) :=
          hswap_mp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding (Set.indicator S₂ (fun q => inner ℝ (g q.1) (g q.2)))
        rw [← hcomp]
        congr 1; ext p; simp [S₂, Set.indicator, real_inner_comm]
      rw [h1, MeasureTheory.integral_indicator (isOpen_lt continuous_fst continuous_snd).measurableSet]
      refine MeasureTheory.setIntegral_congr_set ?_
      have hdiag : (μI.prod μI) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
        rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
        rw [lintegral_eq_zero_iff' (Measurable.aemeasurable (measurable_measure_prodMk_left (isClosed_eq continuous_fst continuous_snd).measurableSet))]
        refine Eventually.of_forall fun x => ?_
        have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
        change μI (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
        rw [hpre]; simp [μI]
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun p ⟨h1, h2⟩ => ?_) hdiag, measure_mono_null (fun p ⟨h1, h2⟩ => ?_) hdiag⟩
      · exact absurd (show p.1 ≤ p.2 from h1.le) h2
      · exact le_antisymm h1 (not_lt.mp h2)
    have hS1_eq : ∫ p in S₁, inner ℝ (g p.1) (g p.2) ∂(μI.prod μI) =
        ∫ t in a..b, inner ℝ (∫ u in a..t, g u) (g t) := by
      rw [← MeasureTheory.integral_indicator hS1m, MeasureTheory.integral_prod_symm _ (hF_int.indicator hS1m),
        intervalIntegral.integral_of_le hab]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h1 : ∫ u, Set.indicator S₁ (fun p => inner ℝ (g p.1) (g p.2)) (u, t) ∂μI =
          ∫ u in Ioc a t, inner ℝ (g u) (g t) := by
        have heq : (fun u => Set.indicator S₁ (fun p => inner ℝ (g p.1) (g p.2)) (u, t)) =
            Set.indicator (Iic t) (fun u => inner ℝ (g u) (g t)) := by ext u; simp [S₁, Set.indicator]
        rw [heq, MeasureTheory.integral_indicator measurableSet_Iic]
        simp only [μI, Measure.restrict_restrict measurableSet_Iic]
        have hset : Iic t ∩ Ioc a b = Ioc a t := by
          ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans ht.2⟩⟩
        rw [hset]
      rw [h1, ← intervalIntegral.integral_of_le ht.1.le]
      have hclm := (innerSL ℝ (g t)).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr (hL1.mono_set (Ioc_subset_Ioc_right ht.2)))
      simpa [innerSL_apply_apply, real_inner_comm] using hclm
    rw [hprod_eq, ← MeasureTheory.integral_prod_symm _ hF_int, hsplit, hsymm, ← two_mul, hS1_eq]
  rw [hsq_exp, hnorm_v]
  have hi1 : IntervalIntegrable (fun t => inner ℝ ψ₀ (g t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hL1.norm.const_mul ‖ψ₀‖ |>.mono'
      ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
        (aestronglyMeasurable_const.prodMk hL1.aestronglyMeasurable))
      (Eventually.of_forall fun t => norm_inner_le_norm _ _))
  have hi2 : IntervalIntegrable (fun t => inner ℝ (∫ u in a..t, g u) (g t)) volume a b := by
    have hcont : ContinuousOn (fun t => ∫ u in a..t, g u) (Icc a b) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (by rw [uIcc_of_le hab]; exact hL1.congr_set_ae Ioc_ae_eq_Icc.symm)
      rwa [uIcc_of_le hab] at this
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ((hL1.norm.const_mul (max M 0)).mono'
      ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
        ((hcont.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self).prodMk hL1.aestronglyMeasurable))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((hM t (Ioc_subset_Icc_self ht)).trans (le_max_left M 0)) (norm_nonneg _))))
  have hadd : ∫ t in a..b, inner ℝ (ψ₀ + ∫ u in a..t, g u) (g t) =
      (∫ t in a..b, inner ℝ ψ₀ (g t)) + ∫ t in a..b, inner ℝ (∫ u in a..t, g u) (g t) := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun t _ => inner_add_left _ _ _
  rw [hadd, hlin]; ring
lemma wirtinger_H1 {m : ℕ} {a b : ℝ} (hab : a < b)
    (g : ℝ → EuclideanSpace ℝ (Fin m))
    (hg : MemLp g 2 (volume.restrict (Ioc a b)))
    (hb : ∫ t in a..b, g t = 0) :
    (Real.pi / (b - a)) ^ 2 * ∫ s in a..b, ‖∫ t in a..s, g t‖ ^ 2 ≤
      ∫ s in a..b, ‖g s‖ ^ 2 := by
  let ψ : ℝ → EuclideanSpace ℝ (Fin m) := fun s => ∫ t in a..s, g t
  set ω : ℝ := Real.pi / (b - a)
  have hω_pos : 0 < ω := div_pos Real.pi_pos (sub_pos.mpr hab)
  have hL1 : IntegrableOn g (Ioc a b) := hg.integrable one_le_two
  have hψ_cont : ContinuousOn ψ (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [uIcc_of_le hab.le]; exact hL1.congr_set_ae Ioc_ae_eq_Icc.symm)
    rwa [uIcc_of_le hab.le] at this
  have hψ_b : ψ b = 0 := hb
  have hψ_sq_int : IntegrableOn (fun s => ‖ψ s‖ ^ 2) (Ioc a b) :=
    ((hψ_cont.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hg_sq_int : IntegrableOn (fun s => ‖g s‖ ^ 2) (Ioc a b) := hg.integrable_norm_pow two_ne_zero
  have hstep : ∀ δ : ℝ, 0 < δ →
      ω ^ 2 * ∫ s in Ioc a b, (Real.sin (ω * (s - a)) / (Real.sin (ω * (s - a)) + δ)) * ‖ψ s‖ ^ 2 ≤
        ∫ s in a..b, ‖g s‖ ^ 2 := by
    intro δ hδ
    let w : ℝ → ℝ := fun s => Real.sin (ω * (s - a)) + δ
    let w' : ℝ → ℝ := fun s => ω * Real.cos (ω * (s - a))
    let φ : ℝ → ℝ := fun s => w' s / w s
    let φ' : ℝ → ℝ := fun s => -(ω ^ 2) * Real.sin (ω * (s - a)) / w s - (φ s) ^ 2
    have hw_pos : ∀ s ∈ Icc a b, 0 < w s := fun s hs => by
      have harg : 0 ≤ ω * (s - a) ∧ ω * (s - a) ≤ Real.pi :=
        ⟨mul_nonneg hω_pos.le (sub_nonneg.mpr hs.1),
         by calc ω * (s - a) ≤ ω * (b - a) := mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) hω_pos.le
              _ = Real.pi := div_mul_cancel₀ Real.pi (sub_pos.mpr hab).ne'⟩
      have hsin_nn : 0 ≤ Real.sin (ω * (s - a)) := Real.sin_nonneg_of_nonneg_of_le_pi harg.1 harg.2
      dsimp only [w]; linarith
    have hφ_d : ∀ s ∈ Icc a b, HasDerivAt φ (φ' s) s := fun s hs => by
      have hlin : HasDerivAt (fun x : ℝ => ω * (x - a)) ω s := by
        simpa [mul_one] using ((hasDerivAt_id s).sub_const a).const_mul ω
      have hwd : HasDerivAt w (w' s) s := by
        have h1 := (Real.hasDerivAt_sin (ω * (s - a))).comp s hlin
        refine (h1.add_const δ).congr_deriv ?_; dsimp only [w']; ring
      have hw'd : HasDerivAt w' (-(ω ^ 2) * Real.sin (ω * (s - a))) s := by
        have h1 := (Real.hasDerivAt_cos (ω * (s - a))).comp s hlin
        refine (h1.const_mul ω).congr_deriv ?_; ring
      refine (hw'd.div hwd (hw_pos s hs).ne').congr_deriv ?_
      dsimp only [φ', φ]; field_simp [(hw_pos s hs).ne']
    have hφ_cont : ContinuousOn φ (Icc a b) := fun s hs => (hφ_d s hs).continuousAt.continuousWithinAt
    have hφ'_cont : ContinuousOn φ' (Icc a b) := by
      have hwc : ContinuousOn w (Icc a b) := by fun_prop
      exact ((continuousOn_const.mul (by fun_prop)).div hwc (fun s hs => (hw_pos s hs).ne')).sub (hφ_cont.pow 2)
    have hgsq_int : IntegrableOn (fun t => 2 * inner ℝ (ψ t) (g t)) (Ioc a b) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont
      exact (hL1.norm.const_mul (2 * max M 0)).mono'
        (aestronglyMeasurable_const.mul ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
          ((hψ_cont.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self).prodMk hL1.aestronglyMeasurable)))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [norm_mul, Real.norm_of_nonneg two_pos.le]
          calc 2 * ‖inner ℝ (ψ t) (g t)‖ ≤ 2 * (‖ψ t‖ * ‖g t‖) :=
                mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) two_pos.le
            _ ≤ 2 * (max M 0 * ‖g t‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  ((hM t (Ioc_subset_Icc_self ht)).trans (le_max_left M 0)) (norm_nonneg _)) two_pos.le
            _ = 2 * max M 0 * ‖g t‖ := by ring)
    have hibp := h1_ibp hab.le hgsq_int hφ_d hφ'_cont
    have hsq_at : ∀ s ∈ Icc a b, ∫ t in a..s, 2 * inner ℝ (ψ t) (g t) = ‖ψ s‖ ^ 2 := fun s hs => by
      have := h1_sq_eq hs.1 0 g (hg.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl))
      rw [zero_add, norm_zero, zero_pow two_ne_zero, sub_zero] at this
      rw [intervalIntegral.integral_const_mul]
      simpa [ψ] using this.symm
    have h1 : ∫ s in a..b, φ' s * ‖ψ s‖ ^ 2 = -(∫ s in a..b, φ s * (2 * inner ℝ (ψ s) (g s))) := by
      have hc : ∫ s in a..b, φ' s * (∫ t in a..s, 2 * inner ℝ (ψ t) (g t)) =
          ∫ s in a..b, φ' s * ‖ψ s‖ ^ 2 :=
        intervalIntegral.integral_congr fun s hs => by
          rw [uIcc_of_le hab.le] at hs; rw [hsq_at s hs]
      rw [← hc, hibp, hsq_at b ⟨hab.le, le_rfl⟩, hψ_b, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub]
    have hnn : 0 ≤ ∫ s in a..b, ‖g s - φ s • ψ s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
    have hexp_eq : ∀ s, ‖g s - φ s • ψ s‖ ^ 2 =
        ‖g s‖ ^ 2 - φ s * (2 * inner ℝ (ψ s) (g s)) + (φ s) ^ 2 * ‖ψ s‖ ^ 2 := fun s => by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm (g s) (ψ s)]
      ring
    have hi_mid : IntervalIntegrable (fun s => φ s * (2 * inner ℝ (ψ s) (g s))) volume a b := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr ((hgsq_int.norm.const_mul (max M 0)).mono'
        ((hφ_cont.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self).mul hgsq_int.aestronglyMeasurable) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM s (Ioc_subset_Icc_self hs)).trans (le_max_left M 0)) (norm_nonneg _)
    have hi_g : IntervalIntegrable (fun s => ‖g s‖ ^ 2) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hg_sq_int
    have hi_φ2 : IntervalIntegrable (fun s => (φ s) ^ 2 * ‖ψ s‖ ^ 2) volume a b :=
      ((hφ_cont.pow 2).mul (hψ_cont.norm.pow 2)).intervalIntegrable_of_Icc hab.le
    have hi_φ' : IntervalIntegrable (fun s => φ' s * ‖ψ s‖ ^ 2) volume a b :=
      (hφ'_cont.mul (hψ_cont.norm.pow 2)).intervalIntegrable_of_Icc hab.le
    have hge : 0 ≤ (∫ s in a..b, ‖g s‖ ^ 2) + ∫ s in a..b, (φ' s + (φ s) ^ 2) * ‖ψ s‖ ^ 2 := by
      have : ∫ s in a..b, ‖g s - φ s • ψ s‖ ^ 2 =
          (∫ s in a..b, ‖g s‖ ^ 2) - (∫ s in a..b, φ s * (2 * inner ℝ (ψ s) (g s))) +
          ∫ s in a..b, (φ s) ^ 2 * ‖ψ s‖ ^ 2 := by
        rw [intervalIntegral.integral_congr (fun s _ => hexp_eq s),
          intervalIntegral.integral_add (hi_g.sub hi_mid) hi_φ2,
          intervalIntegral.integral_sub hi_g hi_mid]
      have h1' : ∫ s in a..b, φ' s * ‖ψ s‖ ^ 2 = -(∫ s in a..b, φ s * (2 * inner ℝ (ψ s) (g s))) := h1
      have hring : (∫ s in a..b, ‖g s‖ ^ 2) + (∫ s in a..b, φ' s * ‖ψ s‖ ^ 2) + ∫ s in a..b, (φ s) ^ 2 * ‖ψ s‖ ^ 2 =
          (∫ s in a..b, ‖g s‖ ^ 2) + ∫ s in a..b, (φ' s + (φ s) ^ 2) * ‖ψ s‖ ^ 2 := by
        rw [add_assoc, ← intervalIntegral.integral_add hi_φ' hi_φ2]
        congr 1; exact intervalIntegral.integral_congr fun s _ => by ring
      linarith [hnn, this, h1', hring]
    have hrhs_eq : ∫ s in a..b, (φ' s + (φ s) ^ 2) * ‖ψ s‖ ^ 2 =
        -(ω ^ 2 * ∫ s in Ioc a b, (Real.sin (ω * (s - a)) / (Real.sin (ω * (s - a)) + δ)) * ‖ψ s‖ ^ 2) := by
      rw [← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ => ?_
      dsimp only [φ', w]; ring
    linarith only [hge, hrhs_eq]
  let fn : ℕ → ℝ → ℝ := fun k s =>
    (Real.sin (ω * (s - a)) / (Real.sin (ω * (s - a)) + 1 / ((k : ℝ) + 1))) * ‖ψ s‖ ^ 2
  have hdct : Tendsto (fun k => ∫ s in Ioc a b, fn k s) atTop (𝓝 (∫ s in Ioc a b, ‖ψ s‖ ^ 2)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun s => ‖ψ s‖ ^ 2)
      (fun k => ?_) hψ_sq_int (fun k => ?_) ?_
    · have hcont : ContinuousOn (fn k) (Icc a b) := by
        have hden : ContinuousOn (fun s => Real.sin (ω * (s - a)) + 1 / ((k : ℝ) + 1)) (Icc a b) := by fun_prop
        have hpos : ∀ s ∈ Icc a b, 0 < Real.sin (ω * (s - a)) + 1 / ((k : ℝ) + 1) := fun s hs => by
          have harg : 0 ≤ ω * (s - a) ∧ ω * (s - a) ≤ Real.pi :=
            ⟨mul_nonneg hω_pos.le (sub_nonneg.mpr hs.1),
             by calc ω * (s - a) ≤ ω * (b - a) := mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) hω_pos.le
                  _ = Real.pi := div_mul_cancel₀ Real.pi (sub_pos.mpr hab).ne'⟩
          linarith [Real.sin_nonneg_of_nonneg_of_le_pi harg.1 harg.2, (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)]
        exact ((by fun_prop : ContinuousOn _ _).div hden (fun s hs => (hpos s hs).ne')).mul (hψ_cont.norm.pow 2)
      exact hcont.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have harg : 0 ≤ ω * (s - a) ∧ ω * (s - a) ≤ Real.pi :=
        ⟨mul_nonneg hω_pos.le (sub_nonneg.mpr hs.1.le),
         by calc ω * (s - a) ≤ ω * (b - a) := mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) hω_pos.le
              _ = Real.pi := div_mul_cancel₀ Real.pi (sub_pos.mpr hab).ne'⟩
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi harg.1 harg.2
      have hδp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hfrac_nn : 0 ≤ Real.sin (ω * (s - a)) / (Real.sin (ω * (s - a)) + 1 / ((k : ℝ) + 1)) :=
        div_nonneg hsn (by linarith)
      have hfrac_le : Real.sin (ω * (s - a)) / (Real.sin (ω * (s - a)) + 1 / ((k : ℝ) + 1)) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg hfrac_nn (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) hfrac_le
    · have hae : ∀ᵐ s ∂(volume.restrict (Ioc a b)), s ∈ Ioo a b := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hae] with s hs
      have hsin_p : 0 < Real.sin (ω * (s - a)) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos hω_pos (sub_pos.mpr hs.1))
          (by calc ω * (s - a) < ω * (b - a) := mul_lt_mul_of_pos_left (sub_lt_sub_right hs.2 a) hω_pos
                _ = Real.pi := div_mul_cancel₀ Real.pi (sub_pos.mpr hab).ne')
      have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hdiv : Tendsto (fun k : ℕ => Real.sin (ω * (s - a)) / (Real.sin (ω * (s - a)) + (1 : ℝ) / ((k : ℝ) + 1)))
          atTop (𝓝 (Real.sin (ω * (s - a)) / (Real.sin (ω * (s - a)) + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add hinv) (by linarith : Real.sin (ω * (s - a)) + 0 ≠ 0)
      rw [add_zero, div_self hsin_p.ne'] at hdiv
      simpa [fn, one_mul] using hdiv.mul_const (‖ψ s‖ ^ 2)
  rw [intervalIntegral.integral_of_le hab.le]
  exact le_of_tendsto (hdct.const_mul (ω ^ 2)) (Eventually.of_forall fun k => hstep _ (by positivity))
end RelaxedVarB
section RelaxedVarC
lemma weak_seq_compact_L2 {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (g : ℕ → ℝ → EuclideanSpace ℝ (Fin m))
    (hmem : ∀ k, MemLp (g k) 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))))
    (hbd : ∀ k, ∫ s in (0 : ℝ)..2 * Real.pi, ‖g k s‖ ^ 2 ≤ B) :
    ∃ (φ : ℕ → ℕ) (glim : ℝ → EuclideanSpace ℝ (Fin m)), StrictMono φ ∧
      MemLp glim 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) ∧
      (∀ (h : ℝ → EuclideanSpace ℝ (Fin m)),
        MemLp h 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) →
        Tendsto (fun k => ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (g (φ k) s) (h s)) atTop
          (𝓝 (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (glim s) (h s)))) ∧
      ∫ s in (0 : ℝ)..2 * Real.pi, ‖glim s‖ ^ 2 ≤ B := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hcoord : ∀ (S : Finset (Fin m)),
      ∃ (φ : ℕ → ℕ) (c : Fin m → ℝ → ℝ), StrictMono φ ∧
        (∀ i ∈ S, MemLp (c i) 2 (volume.restrict (Ioc (0 : ℝ) 1))) ∧
        (∀ i ∈ S, ∀ (f : ℝ → ℝ), MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) →
          Tendsto (fun k => ∫ t in (0 : ℝ)..1, g (φ k) (2 * Real.pi * t) i * f t) atTop
            (𝓝 (∫ t in (0 : ℝ)..1, c i t * f t))) := by
    intro S
    have hqmp_mul : MeasurePreserving (fun t : ℝ => 2 * Real.pi * t)
        (volume.restrict (Ioc (0 : ℝ) 1))
        ((ENNReal.ofReal (2 * Real.pi)⁻¹) • volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
      refine ⟨by fun_prop, ?_⟩
      have hmap : Measure.map (fun t : ℝ => 2 * Real.pi * t) (volume.restrict (Ioc 0 1)) =
          (Measure.map (fun t : ℝ => 2 * Real.pi * t) volume).restrict (Ioc 0 (2 * Real.pi)) := by
        rw [Measure.restrict_map (by fun_prop) measurableSet_Ioc]
        have hpre : (fun t : ℝ => 2 * Real.pi * t) ⁻¹' Ioc 0 (2 * Real.pi) = Ioc 0 1 := by
          ext x; simp only [mem_preimage, mem_Ioc]; constructor
          · rintro ⟨h1, h2⟩; exact ⟨(mul_pos_iff_of_pos_left h2pi).mp h1, by nlinarith⟩
          · rintro ⟨h1, h2⟩; exact ⟨mul_pos h2pi h1, mul_le_of_le_one_right h2pi.le h2⟩
        rw [hpre]
      rw [hmap, Real.map_volume_mul_left h2pi.ne', Measure.restrict_smul, abs_inv, abs_of_pos h2pi]
    have hcomp_m : ∀ (f : ℝ → EuclideanSpace ℝ (Fin m)),
        MemLp f 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) →
        MemLp (fun t : ℝ => f (2 * Real.pi * t)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := fun f hf =>
      (hf.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hqmp_mul
    induction S using Finset.induction_on with
    | empty => exact ⟨id, fun _ _ => 0, strictMono_id, by simp, by simp⟩
    | @insert a S ha ih =>
      obtain ⟨φ₁, c₁, hφ₁, hmem₁, hlim₁⟩ := ih
      have hg_a_mem : ∀ k, MemLp (fun t => g (φ₁ k) (2 * Real.pi * t) a) 2
          (volume.restrict (Ioc (0 : ℝ) 1)) := fun k =>
        clm_comp_memLp (EuclideanSpace.proj a) (hcomp_m _ (hmem (φ₁ k)))
      have hg_a_bd : ∀ k, ∫ t in (0 : ℝ)..1, (g (φ₁ k) (2 * Real.pi * t) a) ^ 2 ≤ B / (2 * Real.pi) := by
        intro k
        have hch := intervalIntegral.integral_comp_mul_left (fun s => (g (φ₁ k) s a) ^ 2) h2pi.ne' (a := (0 : ℝ)) (b := 1)
        simp only [mul_zero, mul_one, smul_eq_mul] at hch
        rw [hch]
        have hle : ∫ s in (0 : ℝ)..2 * Real.pi, (g (φ₁ k) s a) ^ 2 ≤ B := by
          refine (intervalIntegral.integral_mono_on h2pi.le ?_ ?_ fun s _ => ?_).trans (hbd (φ₁ k))
          · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
              (((clm_comp_memLp (EuclideanSpace.proj a) (hmem (φ₁ k))).integrable_norm_pow two_ne_zero).congr
                (Eventually.of_forall fun s => by simp [sq_abs]))
          · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
              ((hmem (φ₁ k)).integrable_norm_pow two_ne_zero)
          · rw [EuclideanSpace.norm_sq_eq]
            exact Finset.single_le_sum (fun i _ => sq_nonneg ‖g (φ₁ k) s i‖) (Finset.mem_univ a)
              |>.trans_eq' (by simp [sq_abs])
        rw [show B / (2 * Real.pi) = (2 * Real.pi)⁻¹ * B by ring]
        exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h2pi.le)
      obtain ⟨φ₂, ca, hφ₂, hca_mem, hca_lim⟩ :=
        weak_seq_compact_L2_Ioc01 (div_nonneg hB h2pi.le)
          (fun k t => g (φ₁ k) (2 * Real.pi * t) a) hg_a_mem hg_a_bd
      refine ⟨φ₁ ∘ φ₂, Function.update c₁ a ca, hφ₁.comp hφ₂, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hmemS
        · simpa using hca_mem
        · have hne : i ≠ a := fun h => ha (h ▸ hmemS)
          simpa [hne] using hmem₁ i hmemS
      · intro i hi f hf
        rcases Finset.mem_insert.mp hi with rfl | hmemS
        · simpa [Function.comp_def] using hca_lim f hf
        · have hne : i ≠ a := fun h => ha (h ▸ hmemS)
          simpa [hne, Function.comp_def] using (hlim₁ i hmemS f hf).comp hφ₂.tendsto_atTop
  obtain ⟨φ, c, hφ, hcmem, hclim⟩ := hcoord Finset.univ
  let glim : ℝ → EuclideanSpace ℝ (Fin m) := fun s =>
    WithLp.toLp 2 (fun i => c i (s / (2 * Real.pi)))
  have hglim_mem : MemLp glim 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
    have hqmp : MeasurePreserving (fun s : ℝ => s / (2 * Real.pi))
        (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))
        ((ENNReal.ofReal (2 * Real.pi)) • volume.restrict (Ioc (0 : ℝ) 1)) := by
      refine ⟨by fun_prop, ?_⟩
      have hdiv_eq : (fun s : ℝ => s / (2 * Real.pi)) = fun s => (2 * Real.pi)⁻¹ * s := by
        ext s; ring
      rw [hdiv_eq]
      have hmap : Measure.map (fun s : ℝ => (2 * Real.pi)⁻¹ * s)
          (volume.restrict (Ioc 0 (2 * Real.pi))) =
          (Measure.map (fun s : ℝ => (2 * Real.pi)⁻¹ * s) volume).restrict (Ioc 0 1) := by
        rw [Measure.restrict_map (by fun_prop) measurableSet_Ioc]
        have hpre : (fun s : ℝ => (2 * Real.pi)⁻¹ * s) ⁻¹' Ioc 0 1 = Ioc 0 (2 * Real.pi) := by
          ext s; simp only [mem_preimage, mem_Ioc]; constructor
          · rintro ⟨h1, h2⟩; exact ⟨(mul_pos_iff_of_pos_left (inv_pos.mpr h2pi)).mp h1, by nlinarith [mul_inv_cancel₀ h2pi.ne']⟩
          · rintro ⟨h1, h2⟩; exact ⟨mul_pos (inv_pos.mpr h2pi) h1,
              by calc (2 * Real.pi)⁻¹ * s ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr h2pi.le)
                    _ = 1 := inv_mul_cancel₀ h2pi.ne'⟩
        rw [hpre]
      rw [hmap, Real.map_volume_mul_left (inv_ne_zero h2pi.ne'), Measure.restrict_smul, abs_inv, abs_inv, inv_inv, abs_of_pos h2pi]
    have hc_pull : ∀ i : Fin m, MemLp (fun s => c i (s / (2 * Real.pi))) 2
        (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := fun i =>
      ((hcmem i (Finset.mem_univ i)).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hqmp
    have hsum_eq : glim = fun s => ∑ i : Fin m, c i (s / (2 * Real.pi)) • EuclideanSpace.single i (1 : ℝ) := by
      funext s; ext j; simp only [glim]
      rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]
    rw [hsum_eq]
    refine memLp_finset_sum Finset.univ fun i _ => memLp_smul_const_vec (hc_pull i) _
  have hweak : ∀ h : ℝ → EuclideanSpace ℝ (Fin m),
      MemLp h 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) →
      Tendsto (fun k => ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (g (φ k) s) (h s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (glim s) (h s))) := by
    intro h hh
    have hqmp_mul : MeasurePreserving (fun t : ℝ => 2 * Real.pi * t)
        (volume.restrict (Ioc (0 : ℝ) 1))
        ((ENNReal.ofReal (2 * Real.pi)⁻¹) • volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
      refine ⟨by fun_prop, ?_⟩
      have hmap : Measure.map (fun t : ℝ => 2 * Real.pi * t) (volume.restrict (Ioc 0 1)) =
          (Measure.map (fun t : ℝ => 2 * Real.pi * t) volume).restrict (Ioc 0 (2 * Real.pi)) := by
        rw [Measure.restrict_map (by fun_prop) measurableSet_Ioc]
        have hpre : (fun t : ℝ => 2 * Real.pi * t) ⁻¹' Ioc 0 (2 * Real.pi) = Ioc 0 1 := by
          ext x; simp only [mem_preimage, mem_Ioc]; constructor
          · rintro ⟨h1, h2⟩; exact ⟨(mul_pos_iff_of_pos_left h2pi).mp h1, by nlinarith⟩
          · rintro ⟨h1, h2⟩; exact ⟨mul_pos h2pi h1, mul_le_of_le_one_right h2pi.le h2⟩
        rw [hpre]
      rw [hmap, Real.map_volume_mul_left h2pi.ne', Measure.restrict_smul, abs_inv, abs_of_pos h2pi]
    have hh_comp : ∀ i : Fin m, MemLp (fun t => h (2 * Real.pi * t) i) 2
        (volume.restrict (Ioc (0 : ℝ) 1)) := fun i =>
      clm_comp_memLp (EuclideanSpace.proj i) ((hh.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hqmp_mul)
    have hsplit_inner : ∀ (f : ℝ → EuclideanSpace ℝ (Fin m)),
        MemLp f 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) →
        ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (f s) (h s) =
          (2 * Real.pi) * ∑ i : Fin m, ∫ t in (0 : ℝ)..1, f (2 * Real.pi * t) i * h (2 * Real.pi * t) i := by
      intro f hf
      have hch := intervalIntegral.integral_comp_mul_left
        (fun s => inner ℝ (f s) (h s)) h2pi.ne' (a := (0 : ℝ)) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hch
      have heq_sum : ∀ t, inner ℝ (f (2 * Real.pi * t)) (h (2 * Real.pi * t)) =
          ∑ i : Fin m, f (2 * Real.pi * t) i * h (2 * Real.pi * t) i := by
        intro t; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      have hterm_int : ∀ i : Fin m,
          IntervalIntegrable (fun t => f (2 * Real.pi * t) i * h (2 * Real.pi * t) i) volume 0 1 := fun i =>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
          ((clm_comp_memLp (EuclideanSpace.proj i) ((hf.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hqmp_mul)).integrable_mul (hh_comp i))
      have hi : ∫ t in (0 : ℝ)..1, inner ℝ (f (2 * Real.pi * t)) (h (2 * Real.pi * t)) =
          ∑ i : Fin m, ∫ t in (0 : ℝ)..1, f (2 * Real.pi * t) i * h (2 * Real.pi * t) i := by
        rw [intervalIntegral.integral_congr (fun t _ => heq_sum t),
          intervalIntegral.integral_finset_sum fun i _ => hterm_int i]
      rw [hi] at hch
      have hne : (2 * Real.pi) ≠ 0 := h2pi.ne'
      field_simp [hne] at hch ⊢
      linarith
    have hlim_sum : Tendsto (fun k =>
        (2 * Real.pi) * ∑ i : Fin m, ∫ t in (0 : ℝ)..1, g (φ k) (2 * Real.pi * t) i * h (2 * Real.pi * t) i)
        atTop (𝓝 ((2 * Real.pi) * ∑ i : Fin m, ∫ t in (0 : ℝ)..1, c i t * h (2 * Real.pi * t) i)) :=
      Tendsto.const_mul (2 * Real.pi) <|
        tendsto_finset_sum Finset.univ fun i _ => hclim i (Finset.mem_univ i) _ (hh_comp i)
    simpa [hsplit_inner _ (hmem _), hsplit_inner glim hglim_mem, glim,
      mul_div_cancel_left₀ _ h2pi.ne'] using hlim_sum
  have hlsc : ∫ s in (0 : ℝ)..2 * Real.pi, ‖glim s‖ ^ 2 ≤ B := by
    have hnn : ∀ k, 0 ≤ ∫ s in (0 : ℝ)..2 * Real.pi, ‖g (φ k) s - glim s‖ ^ 2 :=
      fun k => intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _
    have hlim_cross := hweak glim hglim_mem
    have hlim_rhs : Tendsto (fun k => B - 2 * (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (g (φ k) s) (glim s)) +
        ∫ s in (0 : ℝ)..2 * Real.pi, ‖glim s‖ ^ 2)
        atTop (𝓝 (B - ∫ s in (0 : ℝ)..2 * Real.pi, ‖glim s‖ ^ 2)) := by
      have hself : ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (glim s) (glim s) =
          ∫ s in (0 : ℝ)..2 * Real.pi, ‖glim s‖ ^ 2 :=
        intervalIntegral.integral_congr fun s _ => real_inner_self_eq_norm_sq _
      convert (tendsto_const_nhds.sub (hlim_cross.const_mul 2)).add tendsto_const_nhds using 1
      rw [hself]; ring
    have hge : ∀ k, 0 ≤ B - 2 * (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (g (φ k) s) (glim s)) +
        ∫ s in (0 : ℝ)..2 * Real.pi, ‖glim s‖ ^ 2 := by
      intro k
      have hi1 : IntervalIntegrable (fun s => ‖g (φ k) s‖ ^ 2) volume 0 (2 * Real.pi) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((hmem (φ k)).integrable_norm_pow two_ne_zero)
      have hi2 : IntervalIntegrable (fun s => 2 * inner ℝ (g (φ k) s) (glim s)) volume 0 (2 * Real.pi) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
          (((memLp_inner_int (hmem (φ k)) hglim_mem).const_mul 2))
      have hi3 : IntervalIntegrable (fun s => ‖glim s‖ ^ 2) volume 0 (2 * Real.pi) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (hglim_mem.integrable_norm_pow two_ne_zero)
      have hexp : ∫ s in (0 : ℝ)..2 * Real.pi, ‖g (φ k) s - glim s‖ ^ 2 =
          (∫ s in (0 : ℝ)..2 * Real.pi, ‖g (φ k) s‖ ^ 2) -
          2 * (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (g (φ k) s) (glim s)) +
          ∫ s in (0 : ℝ)..2 * Real.pi, ‖glim s‖ ^ 2 := by
        rw [intervalIntegral.integral_congr (fun s _ => norm_sub_sq_real (g (φ k) s) (glim s)),
          intervalIntegral.integral_add (hi1.sub hi2) hi3,
          intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul]
      linarith [hnn k, hexp, hbd (φ k)]
    linarith [ge_of_tendsto hlim_rhs (Eventually.of_forall hge)]
  exact ⟨φ, glim, hφ, hglim_mem, hweak, hlsc⟩
structure H1Per (m : ℕ) where
  ψ₀ : EuclideanSpace ℝ (Fin m)
  g : ℝ → EuclideanSpace ℝ (Fin m)
  hg_per : Function.Periodic g (2 * Real.pi)
  hg_mem : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))
  hmean : ∫ t in (0 : ℝ)..2 * Real.pi, g t = 0
noncomputable def perWrap {E : Type*} (g : ℝ → E) (s : ℝ) : E :=
  g (toIcoMod Real.two_pi_pos 0 s)
lemma perWrap_periodic {E : Type*} (g : ℝ → E) : Function.Periodic (perWrap g) (2 * Real.pi) := by
  intro s
  simp only [perWrap, toIcoMod_add_right]
lemma perWrap_eq_on_Ico {E : Type*} (g : ℝ → E) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) (2 * Real.pi)) :
    perWrap g s = g s := by
  have hs' : s ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by simpa [zero_add] using hs
  simp only [perWrap, (toIcoMod_eq_self Real.two_pi_pos).mpr hs']
lemma perWrap_ae_eq {E : Type*} (g : ℝ → E) :
    perWrap g =ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))] g := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact perWrap_eq_on_Ico g ⟨hs.1.le, hs.2⟩
namespace H1Per
variable {m : ℕ}
noncomputable def eval (ψ : H1Per m) (s : ℝ) : EuclideanSpace ℝ (Fin m) :=
  ψ.ψ₀ + ∫ t in (0 : ℝ)..s, ψ.g t
lemma hg_int_Ioc (ψ : H1Per m) : IntegrableOn ψ.g (Ioc (0 : ℝ) (2 * Real.pi)) :=
  ψ.hg_mem.integrable one_le_two
lemma hg_int_any (ψ : H1Per m) (a b : ℝ) : IntervalIntegrable ψ.g volume a b := by
  have hint_per : ∀ k : ℤ, IntervalIntegrable ψ.g volume (k * (2 * Real.pi)) ((k + 1) * (2 * Real.pi)) := by
    intro k
    have h0 : IntervalIntegrable ψ.g volume 0 (2 * Real.pi) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr ψ.hg_int_Ioc
    have hshift := h0.comp_sub_right (k * (2 * Real.pi))
    have heq : (fun t => ψ.g (t - (k : ℝ) * (2 * Real.pi))) = ψ.g := funext fun t => by
      have hp := ψ.hg_per.int_mul (-k) t
      simpa [zsmul_eq_mul, sub_eq_add_neg] using hp
    rw [heq] at hshift
    simpa [add_mul, one_mul, zero_add, add_comm] using hshift
  have hint_floor : ∀ n : ℕ, IntervalIntegrable ψ.g volume (-(n : ℝ) * (2 * Real.pi)) ((n : ℝ) * (2 * Real.pi)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hL : IntervalIntegrable ψ.g volume (-((n : ℝ) + 1) * (2 * Real.pi)) (-(n : ℝ) * (2 * Real.pi)) := by
        have hp := hint_per (-(n : ℤ) - 1)
        push_cast at hp
        convert hp using 2 <;> ring
      have hR : IntervalIntegrable ψ.g volume ((n : ℝ) * (2 * Real.pi)) (((n : ℝ) + 1) * (2 * Real.pi)) := by
        have hp := hint_per (n : ℤ)
        push_cast at hp
        exact hp
      have hcat := (hL.trans ih).trans hR
      simpa [Nat.cast_succ] using hcat
  obtain ⟨N, hN⟩ := exists_nat_ge (max |a| |b| / (2 * Real.pi))
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have ha_mem : a ∈ uIcc (-(N : ℝ) * (2 * Real.pi)) ((N : ℝ) * (2 * Real.pi)) := by
    rw [uIcc_of_le (by nlinarith)]
    have habs : |a| ≤ (N : ℝ) * (2 * Real.pi) := by
      have := (div_le_iff₀ h2pi).mp ((div_le_div_of_nonneg_right (le_max_left |a| |b|) h2pi.le).trans hN)
      linarith
    exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
  have hb_mem : b ∈ uIcc (-(N : ℝ) * (2 * Real.pi)) ((N : ℝ) * (2 * Real.pi)) := by
    rw [uIcc_of_le (by nlinarith)]
    have habs : |b| ≤ (N : ℝ) * (2 * Real.pi) := by
      have := (div_le_iff₀ h2pi).mp ((div_le_div_of_nonneg_right (le_max_right |a| |b|) h2pi.le).trans hN)
      linarith
    exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
  exact (hint_floor N).mono_set (uIcc_subset_uIcc ha_mem hb_mem)
lemma eval_sub (ψ : H1Per m) (a b : ℝ) : ψ.eval b - ψ.eval a = ∫ t in a..b, ψ.g t := by
  dsimp only [eval]
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_add_adjacent_intervals
    (ψ.hg_int_any 0 a) (ψ.hg_int_any a b), add_sub_cancel_left]
lemma eval_periodic (ψ : H1Per m) : Function.Periodic ψ.eval (2 * Real.pi) := by
  intro s
  have hdiff : ψ.eval (s + 2 * Real.pi) - ψ.eval s = ∫ t in s..s + 2 * Real.pi, ψ.g t :=
    ψ.eval_sub s (s + 2 * Real.pi)
  have hper := ψ.hg_per.intervalIntegral_add_eq s 0
  rw [zero_add, ψ.hmean] at hper
  exact sub_eq_zero.mp (hdiff.trans hper)
lemma eval_continuous (ψ : H1Per m) : Continuous ψ.eval := by
  rw [continuous_iff_continuousAt]
  intro s
  have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (a := s - 1) (b := s + 1)
    (by
      rw [uIcc_of_le (by linarith)]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (ψ.hg_int_any (s - 1) (s + 1))).congr_set_ae Ioc_ae_eq_Icc.symm)
  have hcont : ContinuousAt (fun x => ψ.eval (s - 1) + ∫ t in (s - 1)..x, ψ.g t) s :=
    continuousAt_const.add ((hprim.continuousAt (by
      rw [uIcc_of_le (by linarith)]
      exact Icc_mem_nhds (by linarith) (by linarith))))
  have heq' : ψ.eval = fun x => ψ.eval (s - 1) + ∫ t in (s - 1)..x, ψ.g t :=
    funext fun x => eq_add_of_sub_eq' (ψ.eval_sub (s - 1) x)
  rw [heq']; exact hcont
noncomputable def energy (ψ : H1Per m) : ℝ :=
  ∫ s in (0 : ℝ)..2 * Real.pi, ‖ψ.g s‖ ^ 2
noncomputable def mass (ψ : H1Per m) : ℝ :=
  ∫ s in (0 : ℝ)..2 * Real.pi, ‖ψ.eval s‖ ^ 2
lemma H1Per.hg_mem_Ioc {m : ℕ} (ψ : H1Per m) (a b : ℝ) :
    MemLp ψ.g 2 (volume.restrict (Ioc a b)) := by
  have h2pi := Real.two_pi_pos
  have hcov : ∀ k : ℤ, MemLp ψ.g 2 (volume.restrict (Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)))) := by
    intro k
    have hmp := (measurePreserving_add_right volume (-(k : ℝ) * (2 * Real.pi))).restrict_preimage_emb
      (measurableEmbedding_addRight _)
    have hset : (fun x : ℝ => x + -(k : ℝ) * (2 * Real.pi)) ⁻¹' Ioc (0 : ℝ) (2 * Real.pi) =
        Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)) := by
      ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp' : MeasurePreserving (fun x : ℝ => x + -(k : ℝ) * (2 * Real.pi))
        (volume.restrict (Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi))))
        (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
      have h0 := (measurePreserving_add_right volume (-(k : ℝ) * (2 * Real.pi))).restrict_preimage_emb
        (measurableEmbedding_addRight (-(k : ℝ) * (2 * Real.pi))) (Ioc (0 : ℝ) (2 * Real.pi))
      rw [show (· + -(k : ℝ) * (2 * Real.pi)) ⁻¹' Ioc (0 : ℝ) (2 * Real.pi) =
        Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)) from hset] at h0
      exact h0
    have hpull : MemLp (fun x => ψ.g (x + -(k : ℝ) * (2 * Real.pi))) 2
        (volume.restrict (Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)))) :=
      ψ.hg_mem.comp_measurePreserving hmp'
    exact hpull.ae_eq (Eventually.of_forall fun x => by
      have hp := ψ.hg_per.int_mul (-k) x
      simpa [zsmul_eq_mul, neg_mul] using hp)
  obtain ⟨N, hN⟩ := exists_nat_ge (max |a| |b| / (2 * Real.pi))
  have hfin : ∀ n : ℕ, MemLp ψ.g 2 (volume.restrict (Ioc (-(n : ℝ) * (2 * Real.pi)) ((n : ℝ) * (2 * Real.pi)))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hL : MemLp ψ.g 2 (volume.restrict (Ioc (-((n : ℝ) + 1) * (2 * Real.pi)) (-(n : ℝ) * (2 * Real.pi)))) := by
        have hp := hcov (-(n : ℤ) - 1); push_cast at hp
        have h1 : (-(n : ℝ) - 1) * (2 * Real.pi) = -((n : ℝ) + 1) * (2 * Real.pi) := by ring
        have h2 : (-(n : ℝ) - 1 + 1) * (2 * Real.pi) = -(n : ℝ) * (2 * Real.pi) := by ring
        rwa [h1, h2] at hp
      have hR : MemLp ψ.g 2 (volume.restrict (Ioc ((n : ℝ) * (2 * Real.pi)) (((n : ℝ) + 1) * (2 * Real.pi)))) := by
        have hp := hcov (n : ℤ); push_cast at hp; exact hp
      have hU := memLp_union_set measurableSet_Ioc (measurableSet_Ioc.union measurableSet_Ioc) hL
        (memLp_union_set measurableSet_Ioc measurableSet_Ioc ih hR)
      refine hU.mono_measure (Measure.restrict_mono (show Ioc (-((n : ℕ).succ : ℝ) * (2 * Real.pi)) (((n : ℕ).succ : ℝ) * (2 * Real.pi)) ⊆ _ from fun x ⟨hx1, hx2⟩ => ?_) le_rfl)
      push_cast at hx1 hx2
      by_cases h1 : x ≤ -(n : ℝ) * (2 * Real.pi)
      · exact Or.inl ⟨by linarith, h1⟩
      · by_cases h2 : x ≤ (n : ℝ) * (2 * Real.pi)
        · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h2⟩)
        · exact Or.inr (Or.inr ⟨lt_of_not_ge h2, by linarith⟩)
  refine (hfin N).mono_measure (Measure.restrict_mono (show Ioc a b ⊆ Ioc (-(N : ℝ) * (2 * Real.pi)) ((N : ℝ) * (2 * Real.pi)) from fun x ⟨hx1, hx2⟩ => ?_) le_rfl)
  have ha_bd : |a| ≤ (N : ℝ) * (2 * Real.pi) :=
    (div_le_iff₀ h2pi).mp ((div_le_div_of_nonneg_right (le_max_left |a| |b|) h2pi.le).trans hN)
  have hb_bd : |b| ≤ (N : ℝ) * (2 * Real.pi) :=
    (div_le_iff₀ h2pi).mp ((div_le_div_of_nonneg_right (le_max_right |a| |b|) h2pi.le).trans hN)
  exact ⟨by linarith [(abs_le.mp ha_bd).1], by linarith [(abs_le.mp hb_bd).2]⟩
noncomputable def shift (ψ : H1Per m) (t₀ : ℝ) : H1Per m where
  ψ₀ := ψ.eval t₀
  g := fun s => ψ.g (s + t₀)
  hg_per := fun s => by simpa [add_assoc, add_comm, add_left_comm] using ψ.hg_per (s + t₀)
  hg_mem := by
    have hmp := (measurePreserving_add_right volume t₀).restrict_preimage_emb (measurableEmbedding_addRight t₀)
    have hset : (fun s : ℝ => s + t₀) ⁻¹' Ioc t₀ (t₀ + 2 * Real.pi) = Ioc 0 (2 * Real.pi) := by
      ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp' : MeasurePreserving (fun s : ℝ => s + t₀)
        (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) (volume.restrict (Ioc t₀ (t₀ + 2 * Real.pi))) := by
      have h0 := (measurePreserving_add_right volume t₀).restrict_preimage_emb
        (measurableEmbedding_addRight t₀) (Ioc t₀ (t₀ + 2 * Real.pi))
      rw [show (· + t₀) ⁻¹' Ioc t₀ (t₀ + 2 * Real.pi) = Ioc (0 : ℝ) (2 * Real.pi) from hset] at h0
      exact h0
    exact (H1Per.hg_mem_Ioc ψ t₀ (t₀ + 2 * Real.pi)).comp_measurePreserving hmp'
  hmean := by
    have h := intervalIntegral.integral_comp_add_right ψ.g t₀ (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [zero_add, add_comm (2 * Real.pi) t₀, ψ.hg_per.intervalIntegral_add_eq t₀ 0, zero_add, ψ.hmean] at h
    exact h
lemma shift_eval (ψ : H1Per m) (t₀ s : ℝ) : (ψ.shift t₀).eval s = ψ.eval (s + t₀) := by
  have h := intervalIntegral.integral_comp_add_right ψ.g t₀ (a := (0 : ℝ)) (b := s)
  rw [zero_add] at h
  have hsub := ψ.eval_sub t₀ (s + t₀)
  change ψ.eval t₀ + ∫ t in (0 : ℝ)..s, ψ.g (t + t₀) = ψ.eval (s + t₀)
  rw [h, ← hsub, add_sub_cancel]
lemma shift_energy (ψ : H1Per m) (t₀ : ℝ) : (ψ.shift t₀).energy = ψ.energy := by
  have h := intervalIntegral.integral_comp_add_right (fun s => ‖ψ.g s‖ ^ 2) t₀ (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hper : Function.Periodic (fun s => ‖ψ.g s‖ ^ 2) (2 * Real.pi) := fun s => by simp [ψ.hg_per s]
  rw [zero_add, add_comm (2 * Real.pi) t₀, hper.intervalIntegral_add_eq t₀ 0, zero_add] at h
  exact h
lemma shift_mass (ψ : H1Per m) (t₀ : ℝ) : (ψ.shift t₀).mass = ψ.mass := by
  have hper : Function.Periodic (fun s => ‖ψ.eval s‖ ^ 2) (2 * Real.pi) := fun s => by simp [ψ.eval_periodic s]
  dsimp only [mass]
  simp_rw [shift_eval]
  have h := intervalIntegral.integral_comp_add_right (fun s => ‖ψ.eval s‖ ^ 2) t₀ (a := (0 : ℝ)) (b := 2 * Real.pi)
  rw [zero_add, add_comm (2 * Real.pi) t₀, hper.intervalIntegral_add_eq t₀ 0, zero_add] at h
  exact h
noncomputable def signVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : E :=
  open Classical in if v = 0 then 0 else ‖v‖⁻¹ • v
def Admissible (ψ : H1Per m) : Prop :=
  ψ.mass = 1 ∧ ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
    AEStronglyMeasurable u (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) ∧
    (∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))), ‖u s‖ ≤ 1) ∧
    (∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))), ψ.eval s ≠ 0 → u s = signVec (ψ.eval s)) ∧
    ∫ s in (0 : ℝ)..2 * Real.pi, u s = 0
lemma Admissible.shift {ψ : H1Per m} (hψ : ψ.Admissible) (t₀ : ℝ) : (ψ.shift t₀).Admissible := by
  obtain ⟨hmass, u, hum, hubd, husgn, huint⟩ := hψ
  let uExt := perWrap u
  refine ⟨by rw [shift_mass]; exact hmass, fun s => uExt (s + t₀), ?_, ?_, ?_, ?_⟩
  ·
    have hqmp : MeasurePreserving (fun s : ℝ => s + t₀)
        (volume.restrict (Ioc 0 (2 * Real.pi))) (volume.restrict (Ioc t₀ (t₀ + 2 * Real.pi))) := by
      have hm := (measurePreserving_add_right volume t₀).restrict_preimage_emb
        (measurableEmbedding_addRight t₀) (Ioc t₀ (t₀ + 2 * Real.pi))
      rw [show (· + t₀) ⁻¹' Ioc t₀ (t₀ + 2 * Real.pi) = Ioc (0 : ℝ) (2 * Real.pi) from by
        ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at hm
      exact hm
    have h2pi := Real.two_pi_pos
    have hu_per : Function.Periodic uExt (2 * Real.pi) := perWrap_periodic u
    have hu_ae : uExt =ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))] u := perWrap_ae_eq u
    have hu_meas : AEStronglyMeasurable uExt (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := hum.congr hu_ae.symm
    have hcov : ∀ k : ℤ, AEStronglyMeasurable uExt
        (volume.restrict (Ioc ((k : ℝ) * (2 * Real.pi)) ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi))) := by
      intro k
      have hm : MeasurePreserving (fun x : ℝ => x + -(k : ℝ) * (2 * Real.pi))
          (volume.restrict (Ioc ((k : ℝ) * (2 * Real.pi)) ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi)))
          (volume.restrict (Ioc 0 (2 * Real.pi))) := by
        have h0 := (measurePreserving_add_right volume (-(k : ℝ) * (2 * Real.pi))).restrict_preimage_emb
          (measurableEmbedding_addRight (-(k : ℝ) * (2 * Real.pi))) (Ioc (0 : ℝ) (2 * Real.pi))
        rw [show (· + -(k : ℝ) * (2 * Real.pi)) ⁻¹' Ioc (0 : ℝ) (2 * Real.pi) =
          Ioc ((k : ℝ) * (2 * Real.pi)) ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi) from by
          ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
        exact h0
      have h := hu_meas.comp_quasiMeasurePreserving hm.quasiMeasurePreserving
      exact h.congr (Eventually.of_forall fun x => by
        have hp := hu_per.int_mul (-k) x; simpa [zsmul_eq_mul, neg_mul] using hp)
    let k : ℤ := ⌊t₀ / (2 * Real.pi)⌋
    have hk_le : (k : ℝ) * (2 * Real.pi) ≤ t₀ := (le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hk_gt : t₀ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    have hsub_u : Ioc t₀ (t₀ + 2 * Real.pi) ⊆
        Ioc ((k : ℝ) * (2 * Real.pi)) ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi) ∪
        Ioc (((k : ℝ) + 1) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi) + 2 * Real.pi) := by
      intro x ⟨hx1, hx2⟩
      by_cases hx : x ≤ ((k : ℝ) + 1) * (2 * Real.pi)
      · exact Or.inl ⟨lt_of_le_of_lt hk_le hx1, by linarith⟩
      · exact Or.inr ⟨lt_of_not_ge hx, by linarith⟩
    have hm_t0 : AEStronglyMeasurable uExt (volume.restrict (Ioc t₀ (t₀ + 2 * Real.pi))) := by
      let s1 := Ioc ((k : ℝ) * (2 * Real.pi)) ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi)
      let s2 := Ioc (((k : ℝ) + 1) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi) + 2 * Real.pi)
      have h1 : AEStronglyMeasurable (Set.indicator s1 uExt) (volume.restrict (s1 ∪ s2)) := by
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_self_of_subset_left Set.subset_union_left]
        exact hcov k
      have h2 : AEStronglyMeasurable (Set.indicator s1ᶜ uExt) (volume.restrict (s1 ∪ s2)) := by
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc.compl, Measure.restrict_restrict measurableSet_Ioc.compl]
        exact (by simpa [Int.cast_add, Int.cast_one] using hcov (k + 1) : AEStronglyMeasurable uExt (volume.restrict s2)).mono_measure
          (Measure.restrict_mono (show s1ᶜ ∩ (s1 ∪ s2) ⊆ s2 from fun x ⟨hx2, hx1⟩ => hx1.resolve_left hx2) le_rfl)
      have hu := (h1.add h2).congr (Eventually.of_forall fun x => by
        by_cases hx : x ∈ s1
        · change Set.indicator s1 uExt x + Set.indicator s1ᶜ uExt x = uExt x
          rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (by simp [hx]), add_zero]
        · change Set.indicator s1 uExt x + Set.indicator s1ᶜ uExt x = uExt x
          rw [Set.indicator_of_notMem hx, Set.indicator_of_mem (by simp [hx]), zero_add])
      exact hu.mono_measure (Measure.restrict_mono hsub_u le_rfl)
    exact hm_t0.comp_quasiMeasurePreserving hqmp.quasiMeasurePreserving
  ·
    have h2pi := Real.two_pi_pos
    have hu_per : Function.Periodic uExt (2 * Real.pi) := perWrap_periodic u
    have hbd0 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))), ‖uExt s‖ ≤ 1 := by
      filter_upwards [perWrap_ae_eq u, hubd] with s hs hb; change ‖perWrap u s‖ ≤ 1; rwa [hs]
    have hcov : ∀ k : ℤ, ∀ᵐ s ∂(volume.restrict (Ioc ((k : ℝ) * (2 * Real.pi)) ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi))),
        ‖uExt s‖ ≤ 1 := by
      intro k
      have hm : MeasurePreserving (fun x : ℝ => x + -(k : ℝ) * (2 * Real.pi))
          (volume.restrict (Ioc ((k : ℝ) * (2 * Real.pi)) ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi)))
          (volume.restrict (Ioc 0 (2 * Real.pi))) := by
        have h0 := (measurePreserving_add_right volume (-(k : ℝ) * (2 * Real.pi))).restrict_preimage_emb
          (measurableEmbedding_addRight (-(k : ℝ) * (2 * Real.pi))) (Ioc (0 : ℝ) (2 * Real.pi))
        rw [show (· + -(k : ℝ) * (2 * Real.pi)) ⁻¹' Ioc (0 : ℝ) (2 * Real.pi) =
          Ioc ((k : ℝ) * (2 * Real.pi)) ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi) from by
          ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
        exact h0
      filter_upwards [hm.quasiMeasurePreserving.ae hbd0] with x hx
      have hp : uExt (x + -(k : ℝ) * (2 * Real.pi)) = uExt x := by
        have := hu_per.int_mul (-k) x; simpa [zsmul_eq_mul, neg_mul] using this
      rwa [hp] at hx
    let k : ℤ := ⌊t₀ / (2 * Real.pi)⌋
    have hk_le : (k : ℝ) * (2 * Real.pi) ≤ t₀ := (le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hk_gt : t₀ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    have hsub_u : Ioc t₀ (t₀ + 2 * Real.pi) ⊆
        Ioc ((k : ℝ) * (2 * Real.pi)) ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi) ∪
        Ioc (((k : ℝ) + 1) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi) + 2 * Real.pi) := by
      intro x ⟨hx1, hx2⟩
      by_cases hx : x ≤ ((k : ℝ) + 1) * (2 * Real.pi)
      · exact Or.inl ⟨lt_of_le_of_lt hk_le hx1, by linarith⟩
      · exact Or.inr ⟨lt_of_not_ge hx, by linarith⟩
    have h_u : ∀ᵐ x ∂(volume.restrict (Ioc ((k : ℝ) * (2 * Real.pi)) ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi) ∪
        Ioc (((k : ℝ) + 1) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi) + 2 * Real.pi))), ‖uExt x‖ ≤ 1 := by
      rw [ae_restrict_union_iff]; exact ⟨hcov k, by simpa [Int.cast_add, Int.cast_one] using hcov (k + 1)⟩
    have h_t0 : ∀ᵐ x ∂(volume.restrict (Ioc t₀ (t₀ + 2 * Real.pi))), ‖uExt x‖ ≤ 1 :=
      ae_mono (Measure.restrict_mono hsub_u le_rfl) h_u
    have hmp : MeasurePreserving (fun s : ℝ => s + t₀)
        (volume.restrict (Ioc 0 (2 * Real.pi))) (volume.restrict (Ioc t₀ (t₀ + 2 * Real.pi))) := by
      have h0 := (measurePreserving_add_right volume t₀).restrict_preimage_emb
        (measurableEmbedding_addRight t₀) (Ioc t₀ (t₀ + 2 * Real.pi))
      rw [show (· + t₀) ⁻¹' Ioc t₀ (t₀ + 2 * Real.pi) = Ioc (0 : ℝ) (2 * Real.pi) from by
        ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
      exact h0
    exact hmp.quasiMeasurePreserving.ae h_t0
  ·
    have h2pi := Real.two_pi_pos
    have hu_per : Function.Periodic uExt (2 * Real.pi) := perWrap_periodic u
    have hsgn0 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))), ψ.eval s ≠ 0 → uExt s = signVec (ψ.eval s) := by
      filter_upwards [perWrap_ae_eq u, husgn] with s hs hsg hne; change perWrap u s = _; rw [hs]; exact hsg hne
    have hcov : ∀ k : ℤ, ∀ᵐ s ∂(volume.restrict (Ioc ((k : ℝ) * (2 * Real.pi)) ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi))),
        ψ.eval s ≠ 0 → uExt s = signVec (ψ.eval s) := by
      intro k
      have hm : MeasurePreserving (fun x : ℝ => x + -(k : ℝ) * (2 * Real.pi))
          (volume.restrict (Ioc ((k : ℝ) * (2 * Real.pi)) ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi)))
          (volume.restrict (Ioc 0 (2 * Real.pi))) := by
        have h0 := (measurePreserving_add_right volume (-(k : ℝ) * (2 * Real.pi))).restrict_preimage_emb
          (measurableEmbedding_addRight (-(k : ℝ) * (2 * Real.pi))) (Ioc (0 : ℝ) (2 * Real.pi))
        rw [show (· + -(k : ℝ) * (2 * Real.pi)) ⁻¹' Ioc (0 : ℝ) (2 * Real.pi) =
          Ioc ((k : ℝ) * (2 * Real.pi)) ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi) from by
          ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
        exact h0
      filter_upwards [hm.quasiMeasurePreserving.ae hsgn0] with x hx
      have h1 : uExt (x + -(k : ℝ) * (2 * Real.pi)) = uExt x := by
        have := hu_per.int_mul (-k) x; simpa [zsmul_eq_mul, neg_mul] using this
      have h2 : ψ.eval (x + -(k : ℝ) * (2 * Real.pi)) = ψ.eval x := by
        have := ψ.eval_periodic.int_mul (-k) x; simpa [zsmul_eq_mul, neg_mul] using this
      rwa [h1, h2] at hx
    let k : ℤ := ⌊t₀ / (2 * Real.pi)⌋
    have hk_le : (k : ℝ) * (2 * Real.pi) ≤ t₀ := (le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hk_gt : t₀ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    have hsub_u : Ioc t₀ (t₀ + 2 * Real.pi) ⊆
        Ioc ((k : ℝ) * (2 * Real.pi)) ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi) ∪
        Ioc (((k : ℝ) + 1) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi) + 2 * Real.pi) := by
      intro x ⟨hx1, hx2⟩
      by_cases hx : x ≤ ((k : ℝ) + 1) * (2 * Real.pi)
      · exact Or.inl ⟨lt_of_le_of_lt hk_le hx1, by linarith⟩
      · exact Or.inr ⟨lt_of_not_ge hx, by linarith⟩
    have h_u : ∀ᵐ x ∂(volume.restrict (Ioc ((k : ℝ) * (2 * Real.pi)) ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi) ∪
        Ioc (((k : ℝ) + 1) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi) + 2 * Real.pi))),
        ψ.eval x ≠ 0 → uExt x = signVec (ψ.eval x) := by
      rw [ae_restrict_union_iff]; exact ⟨hcov k, by simpa [Int.cast_add, Int.cast_one] using hcov (k + 1)⟩
    have h_t0 : ∀ᵐ x ∂(volume.restrict (Ioc t₀ (t₀ + 2 * Real.pi))), ψ.eval x ≠ 0 → uExt x = signVec (ψ.eval x) :=
      ae_mono (Measure.restrict_mono hsub_u le_rfl) h_u
    have hmp : MeasurePreserving (fun s : ℝ => s + t₀)
        (volume.restrict (Ioc 0 (2 * Real.pi))) (volume.restrict (Ioc t₀ (t₀ + 2 * Real.pi))) := by
      have h0 := (measurePreserving_add_right volume t₀).restrict_preimage_emb
        (measurableEmbedding_addRight t₀) (Ioc t₀ (t₀ + 2 * Real.pi))
      rw [show (· + t₀) ⁻¹' Ioc t₀ (t₀ + 2 * Real.pi) = Ioc (0 : ℝ) (2 * Real.pi) from by
        ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
      exact h0
    have h := hmp.quasiMeasurePreserving.ae h_t0
    filter_upwards [h] with s hs; simpa [shift_eval] using hs
  ·
    have h := intervalIntegral.integral_comp_add_right uExt t₀ (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [zero_add, add_comm (2 * Real.pi) t₀, (perWrap_periodic u).intervalIntegral_add_eq t₀ 0, zero_add] at h
    rw [h, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      MeasureTheory.integral_congr_ae (perWrap_ae_eq u),
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le, huint]
end H1Per
end RelaxedVarC
section RelaxedVarD
lemma H1Per.signVec_norm_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ‖H1Per.signVec v‖ ≤ 1 := by
  classical
  unfold H1Per.signVec
  split_ifs with h
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
lemma H1Per.signVec_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E} (hv : v ≠ 0) :
    H1Per.signVec v = ‖v‖⁻¹ • v := by
  classical
  simp [H1Per.signVec, hv]
lemma H1Per.signVec_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) (v : E) :
    H1Per.signVec (c • v) = H1Per.signVec v := by
  classical
  unfold H1Per.signVec
  by_cases hv : v = 0
  · simp [hv]
  · have hcv : c • v ≠ 0 := smul_ne_zero hc.ne' hv
    simp only [hv, hcv, ↓reduceIte, norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev, smul_smul]
    congr 1; field_simp [hc.ne']
noncomputable def H1Per.smul {m : ℕ} (c : ℝ) (ψ : H1Per m) : H1Per m where
  ψ₀ := c • ψ.ψ₀
  g := fun s => c • ψ.g s
  hg_per := fun s => by simp [ψ.hg_per s]
  hg_mem := ψ.hg_mem.const_smul c
  hmean := by rw [intervalIntegral.integral_smul, ψ.hmean, smul_zero]
lemma H1Per.smul_eval {m : ℕ} (c : ℝ) (ψ : H1Per m) (s : ℝ) :
    (ψ.smul c).eval s = c • ψ.eval s := by
  simp only [H1Per.eval, H1Per.smul, intervalIntegral.integral_smul, smul_add]
lemma H1Per.smul_mass {m : ℕ} (c : ℝ) (ψ : H1Per m) :
    (ψ.smul c).mass = c ^ 2 * ψ.mass := by
  simp only [H1Per.mass, H1Per.smul_eval, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    intervalIntegral.integral_const_mul]
lemma H1Per.smul_energy {m : ℕ} (c : ℝ) (ψ : H1Per m) :
    (ψ.smul c).energy = c ^ 2 * ψ.energy := by
  simp only [H1Per.energy, H1Per.smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    intervalIntegral.integral_const_mul]
lemma H1Per.Admissible.smul_pos {m : ℕ} {ψ : H1Per m} {c : ℝ} (hc : 0 < c)
    (hm : (ψ.smul c).mass = 1)
    (hu : ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
      AEStronglyMeasurable u (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) ∧
      (∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))), ‖u s‖ ≤ 1) ∧
      (∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))), ψ.eval s ≠ 0 → u s = H1Per.signVec (ψ.eval s)) ∧
      ∫ s in (0 : ℝ)..2 * Real.pi, u s = 0) :
    (ψ.smul c).Admissible := by
  obtain ⟨u, hum, hubd, husgn, huint⟩ := hu
  refine ⟨hm, u, hum, hubd, ?_, huint⟩
  filter_upwards [husgn] with s hs hne
  rw [H1Per.smul_eval] at hne ⊢
  have hv : ψ.eval s ≠ 0 := fun h => hne (by simp [h])
  rw [hs hv, H1Per.signVec_smul_pos hc]
end RelaxedVarD
section EulerLagrange
lemma du_bois_reymond_Icc {m : ℕ} {c d : ℝ} (hcd : c < d)
    {g f : ℝ → EuclideanSpace ℝ (Fin m)}
    (hg : MemLp g 2 (volume.restrict (Ioc c d)))
    (hf : ContinuousOn f (Icc c d))
    (hvar : ∀ h : ℝ → EuclideanSpace ℝ (Fin m),
      MemLp h 2 (volume.restrict (Ioc c d)) →
      ∫ t in c..d, h t = 0 →
      ∫ s in c..d, inner ℝ (g s) (h s) = ∫ s in c..d, inner ℝ (f s) (∫ t in c..s, h t)) :
    ∃ avg : EuclideanSpace ℝ (Fin m),
      ∀ᵐ s ∂(volume.restrict (Ioc c d)), g s = avg - ∫ t in c..s, f t := by
  let F : ℝ → EuclideanSpace ℝ (Fin m) := fun s => ∫ t in c..s, f t
  have hF_d : ∀ s ∈ Icc c d, HasDerivWithinAt F (f s) (Icc c d) s := fun s hs => by
    let fExt : ℝ → EuclideanSpace ℝ (Fin m) := fun x => f (max c (min d x))
    have hclamp_cont : Continuous (fun x : ℝ => max c (min d x)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ x : ℝ, max c (min d x) ∈ Icc c d := fun x =>
      ⟨le_max_left c _, max_le hcd.le (min_le_left d x)⟩
    have hfExt_cont : Continuous fExt := hf.comp_continuous hclamp_cont hclamp_mem
    have hhd := intervalIntegral.integral_hasDerivAt_right (hfExt_cont.intervalIntegrable c s)
      (hfExt_cont.stronglyMeasurableAtFilter _ _) hfExt_cont.continuousAt
    have heq_s : fExt s = f s := by simp [fExt, min_eq_right hs.2, max_eq_right hs.1]
    have hhd' : HasDerivWithinAt (fun x => ∫ t in c..x, fExt t) (f s) (Icc c d) s := by
      rw [heq_s] at hhd; exact hhd.hasDerivWithinAt
    refine hhd'.congr (fun x hx => intervalIntegral.integral_congr fun t ht => ?_) ?_
    · rw [uIcc_of_le hx.1] at ht; simp [fExt, min_eq_right (ht.2.trans hx.2), max_eq_right ht.1]
    · exact intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hs.1] at ht; simp [fExt, min_eq_right (ht.2.trans hs.2), max_eq_right ht.1]
  have hF_cont : ContinuousOn F (Icc c d) := fun s hs => (hF_d s hs).continuousWithinAt
  have hF_mem : MemLp F 2 (volume.restrict (Ioc c d)) := continuousOn_memLp_Ioc hF_cont
  have hibp_vec : ∀ h : ℝ → EuclideanSpace ℝ (Fin m),
      MemLp h 2 (volume.restrict (Ioc c d)) →
      ∫ t in c..d, h t = 0 →
      ∫ s in c..d, inner ℝ (f s) (∫ t in c..s, h t) = -(∫ s in c..d, inner ℝ (F s) (h s)) := by
    intro h hh h0
    have hh_L1 : IntegrableOn h (Ioc c d) := hh.integrable one_le_two
    have hcoord_ibp : ∀ i : Fin m,
        ∫ s in c..d, f s i * (∫ t in c..s, h t i) = -(∫ s in c..d, F s i * h s i) := by
      intro i
      let fExt : ℝ → ℝ := fun x => f (max c (min d x)) i
      have hclamp_cont : Continuous (fun x : ℝ => max c (min d x)) :=
        continuous_const.max (continuous_const.min continuous_id)
      have hclamp_mem : ∀ x : ℝ, max c (min d x) ∈ Icc c d := fun x =>
        ⟨le_max_left c _, max_le hcd.le (min_le_left d x)⟩
      have hfExt_cont : Continuous fExt :=
        ((EuclideanSpace.proj i).continuous.comp_continuousOn hf).comp_continuous hclamp_cont hclamp_mem
      let FExt : ℝ → ℝ := fun x => ∫ t in c..x, fExt t
      have hFExt_d : ∀ s ∈ Icc c d, HasDerivAt FExt (f s i) s := fun s hs => by
        have hd := intervalIntegral.integral_hasDerivAt_right (hfExt_cont.intervalIntegrable c s)
          (hfExt_cont.stronglyMeasurableAtFilter _ _) hfExt_cont.continuousAt
        have heq : fExt s = f s i := by simp [fExt, min_eq_right hs.2, max_eq_right hs.1]
        rwa [heq] at hd
      have hFExt_eq : ∀ s ∈ Icc c d, FExt s = F s i := fun s hs => by
        have hc_eq : FExt s = ∫ t in c..s, f t i :=
          intervalIntegral.integral_congr fun t ht => by
            rw [uIcc_of_le hs.1] at ht
            simp [fExt, min_eq_right (ht.2.trans hs.2), max_eq_right ht.1]
        rw [hc_eq]
        exact ((EuclideanSpace.proj i).intervalIntegral_comp_comm
          ((hf.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable (μ := volume)))
      have hhi : IntegrableOn (fun t => h t i) (Ioc c d) :=
        (clm_comp_memLp (EuclideanSpace.proj i) hh).integrable one_le_two
      have hfi_c : ContinuousOn (fun s => f s i) (Icc c d) := (EuclideanSpace.proj i).continuous.comp_continuousOn hf
      have h_ibp := h1_ibp hcd.le hhi hFExt_d hfi_c
      have hhi0 : ∫ t in c..d, h t i = 0 := by
        have := (EuclideanSpace.proj i).intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr hh_L1)
        simpa [h0] using this
      rw [hhi0, mul_zero, zero_sub] at h_ibp
      have hcongr : ∫ s in c..d, FExt s * h s i = ∫ s in c..d, F s i * h s i :=
        intervalIntegral.integral_congr fun s hs => by rw [uIcc_of_le hcd.le] at hs; rw [hFExt_eq s hs]
      rwa [hcongr] at h_ibp
    have hi_L : ∀ i : Fin m, IntervalIntegrable (fun s => f s i * (∫ t in c..s, h t i)) volume c d := fun i => by
      have hprim_c : ContinuousOn (fun s => ∫ t in c..s, h t i) (Icc c d) := by
        have hi_i : IntegrableOn (fun t => h t i) (uIcc c d) volume := by
          rw [uIcc_of_le hcd.le]
          exact IntegrableOn.congr_set_ae ((clm_comp_memLp (EuclideanSpace.proj i) hh).integrable one_le_two) Ioc_ae_eq_Icc.symm
        have := intervalIntegral.continuousOn_primitive_interval (μ := volume) hi_i
        rwa [uIcc_of_le hcd.le] at this
      exact (((EuclideanSpace.proj i).continuous.comp_continuousOn hf).mul hprim_c).intervalIntegrable_of_Icc hcd.le
    have hi_R : ∀ i : Fin m, IntervalIntegrable (fun s => F s i * h s i) volume c d := fun i =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr
        ((clm_comp_memLp (EuclideanSpace.proj i) hF_mem).integrable_mul (clm_comp_memLp (EuclideanSpace.proj i) hh))
    have hL_sum : ∫ s in c..d, inner ℝ (f s) (∫ t in c..s, h t) =
        ∑ i : Fin m, ∫ s in c..d, f s i * (∫ t in c..s, h t i) := by
      rw [← intervalIntegral.integral_finset_sum fun i _ => hi_L i]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hcd.le] at hs
      have heq_coord : ∀ i : Fin m, (∫ t in c..s, h t) i = ∫ t in c..s, h t i := fun i =>
        ((EuclideanSpace.proj i).intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr (hh_L1.mono_set (Ioc_subset_Ioc_right hs.2)))).symm
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, heq_coord]
    have hR_sum : ∫ s in c..d, inner ℝ (F s) (h s) =
        ∑ i : Fin m, ∫ s in c..d, F s i * h s i := by
      rw [← intervalIntegral.integral_finset_sum fun i _ => hi_R i]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hL_sum, hR_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hcoord_ibp i
  let k : ℝ → EuclideanSpace ℝ (Fin m) := fun s => g s + F s
  have hk_mem : MemLp k 2 (volume.restrict (Ioc c d)) := hg.add hF_mem
  have hdc_pos : 0 < d - c := sub_pos.mpr hcd
  let avg : EuclideanSpace ℝ (Fin m) := (d - c)⁻¹ • ∫ t in c..d, k t
  let h : ℝ → EuclideanSpace ℝ (Fin m) := fun s => k s - avg
  have hh_mem : MemLp h 2 (volume.restrict (Ioc c d)) := hk_mem.sub (memLp_const avg)
  have hh_int0 : ∫ t in c..d, h t = 0 := by
    rw [intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (hk_mem.integrable one_le_two))
      intervalIntegrable_const, intervalIntegral.integral_const]
    dsimp only [avg]; rw [smul_smul, mul_inv_cancel₀ hdc_pos.ne', one_smul, sub_self]
  have h0_eq : ∫ s in c..d, inner ℝ (k s) (h s) = 0 := by
    have hv := hvar h hh_mem hh_int0
    rw [hibp_vec h hh_mem hh_int0] at hv
    have hi1 : IntervalIntegrable (fun s => inner ℝ (g s) (h s)) volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (memLp_inner_int hg hh_mem)
    have hi2 : IntervalIntegrable (fun s => inner ℝ (F s) (h s)) volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (memLp_inner_int hF_mem hh_mem)
    have hadd : ∫ s in c..d, inner ℝ (k s) (h s) =
        (∫ s in c..d, inner ℝ (g s) (h s)) + ∫ s in c..d, inner ℝ (F s) (h s) := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      exact intervalIntegral.integral_congr fun s _ => inner_add_left _ _ _
    linarith
  have havg_0 : ∫ s in c..d, inner ℝ avg (h s) = 0 := by
    have hclm := (innerSL ℝ avg).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (hh_mem.integrable one_le_two))
    have : ∫ s in c..d, inner ℝ avg (h s) = inner ℝ avg (∫ s in c..d, h s) := by
      simpa [innerSL_apply_apply] using hclm
    rw [this, hh_int0, inner_zero_right]
  have hnorm0 : ∫ s in Ioc c d, ‖h s‖ ^ 2 = 0 := by
    rw [← intervalIntegral.integral_of_le hcd.le]
    have hi1 : IntervalIntegrable (fun s => inner ℝ (k s) (h s)) volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (memLp_inner_int hk_mem hh_mem)
    have hi2 : IntervalIntegrable (fun s => inner ℝ avg (h s)) volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (memLp_inner_int (memLp_const avg) hh_mem)
    have hsub : ∫ s in c..d, (inner ℝ (k s) (h s) - inner ℝ avg (h s)) = 0 := by
      rw [intervalIntegral.integral_sub hi1 hi2, h0_eq, havg_0, sub_self]
    rw [← hsub]
    exact intervalIntegral.integral_congr fun s _ => by
      dsimp only [h]; rw [← inner_sub_left]; exact (real_inner_self_eq_norm_sq _).symm
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (hh_mem.integrable_norm_pow two_ne_zero)).mp hnorm0
  refine ⟨avg, hae.mono fun s hs => ?_⟩
  have h0 : k s - avg = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
  have hkeq : g s + F s = avg := sub_eq_zero.mp h0
  exact eq_sub_of_add_eq hkeq
noncomputable def forceTerm {m : ℕ} (μ v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ‖v‖⁻¹ • (μ - inner ℝ (H1Per.signVec v) μ • H1Per.signVec v)
noncomputable def dSign {m : ℕ} (v w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ‖v‖⁻¹ • (w - inner ℝ (H1Per.signVec v) w • H1Per.signVec v)
lemma continuousAt_signVec {m : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hf : ContinuousAt f s) (hne : f s ≠ 0) :
    ContinuousAt (fun t => H1Per.signVec (f t)) s :=
  ((hf.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul hf).congr
    ((hf.eventually_ne hne).mono fun t ht => (H1Per.signVec_of_ne_zero ht).symm)
lemma continuousAt_dSign {m : ℕ} {f g : ℝ → EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hf : ContinuousAt f s) (hg : ContinuousAt g s) (hne : f s ≠ 0) :
    ContinuousAt (fun t => dSign (f t) (g t)) s := by
  have hsgn : ContinuousAt (fun t => H1Per.signVec (f t)) s := continuousAt_signVec hf hne
  have hsc : ContinuousAt (fun t => inner ℝ (H1Per.signVec (f t)) (g t)) s := hsgn.inner hg
  exact (hf.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul (hg.sub (hsc.smul hsgn))
lemma continuousAt_forceTerm {m : ℕ} {μ : EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hf : ContinuousAt f s) (hne : f s ≠ 0) :
    ContinuousAt (fun t => forceTerm μ (f t)) s := by
  have hsgn : ContinuousAt (fun t => H1Per.signVec (f t)) s := continuousAt_signVec hf hne
  have hsc : ContinuousAt (fun t => inner ℝ (H1Per.signVec (f t)) μ) s := hsgn.inner continuousAt_const
  exact (hf.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul (continuousAt_const.sub (hsc.smul hsgn))
lemma dSign_self_adjoint {m : ℕ} (μ v w : EuclideanSpace ℝ (Fin m)) :
    inner ℝ μ (dSign v w) = inner ℝ (forceTerm μ v) w := by
  dsimp only [dSign, forceTerm]
  rw [real_inner_smul_right, real_inner_smul_left, inner_sub_right, inner_sub_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_comm μ (H1Per.signVec v)]
  ring
lemma hasDerivAt_signVec {m : ℕ} {v w : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0) :
    HasDerivAt (fun t : ℝ => H1Per.signVec (v + t • w)) (dSign v w) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsq : HasDerivAt (fun t : ℝ => ‖v + t • w‖ ^ 2) (2 * inner ℝ v w) 0 := by
    have heq : (fun t : ℝ => ‖v + t • w‖ ^ 2) = fun t => inner ℝ (v + t • w) (v + t • w) := by
      ext t; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    exact (hlin.inner ℝ hlin).congr_deriv (by
      simp only [zero_smul, add_zero, real_inner_comm w v]; ring)
  have hnorm : HasDerivAt (fun t : ℝ => ‖v + t • w‖) (inner ℝ v w / ‖v‖) 0 := by
    have heq : (fun t : ℝ => ‖v + t • w‖) = fun t => Real.sqrt (‖v + t • w‖ ^ 2) := by
      ext t; exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]
    exact (hsq.sqrt (by simpa [zero_smul, add_zero] using (sq_pos_of_pos hnorm_pos).ne')).congr_deriv (by
      simp only [zero_smul, add_zero, Real.sqrt_sq hnorm_pos.le]; field_simp [hnorm_pos.ne'])
  have hinv : HasDerivAt (fun t : ℝ => ‖v + t • w‖⁻¹) (-(inner ℝ v w / ‖v‖) / ‖v‖ ^ 2) 0 :=
    (hnorm.inv (by simp [hnorm_pos.ne'])).congr_deriv (by simp)
  have hsmul : HasDerivAt (fun t : ℝ => ‖v + t • w‖⁻¹ • (v + t • w)) (dSign v w) 0 := by
    refine (hinv.smul hlin).congr_deriv ?_
    simp only [zero_smul, add_zero, dSign, H1Per.signVec_of_ne_zero hv, smul_sub, smul_smul,
      real_inner_smul_left]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hnorm_pos.ne']
    ring
  have hev : (fun t : ℝ => H1Per.signVec (v + t • w)) =ᶠ[𝓝 0] (fun t : ℝ => ‖v + t • w‖⁻¹ • (v + t • w)) := by
    have hcont : ContinuousAt (fun t : ℝ => v + t • w) 0 := hlin.continuousAt
    have hne_ev : ∀ᶠ t in 𝓝 (0 : ℝ), v + t • w ≠ 0 :=
      (hcont.eventually_ne (by simp [hv]))
    exact hne_ev.mono fun t ht => H1Per.signVec_of_ne_zero ht
  exact hsmul.congr_of_eventuallyEq hev
lemma el_energy_const {m : ℕ} {a b lam : ℝ} {μ : EuclideanSpace ℝ (Fin m)}
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo a b, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo a b, HasDerivAt ψ' (-(lam • ψ s) - forceTerm μ (ψ s)) s)
    (hnz : ∀ s ∈ Ioo a b, ψ s ≠ 0) :
    ∃ E : ℝ, ∀ s ∈ Ioo a b,
      (1 / 2) * ‖ψ' s‖ ^ 2 + (lam / 2) * ‖ψ s‖ ^ 2 + inner ℝ μ (H1Per.signVec (ψ s)) = E := by
  let En : ℝ → ℝ := fun s => (1 / 2) * ‖ψ' s‖ ^ 2 + (lam / 2) * ‖ψ s‖ ^ 2 + inner ℝ μ (H1Per.signVec (ψ s))
  have hderiv : ∀ s ∈ Ioo a b, HasDerivAt En 0 s := fun s hs => by
    have h1 : HasDerivAt (fun t => (1 / 2) * ‖ψ' t‖ ^ 2) (inner ℝ (ψ' s) (-(lam • ψ s) - forceTerm μ (ψ s))) s := by
      have hsq : HasDerivAt (fun t => inner ℝ (ψ' t) (ψ' t)) (2 * inner ℝ (ψ' s) (-(lam • ψ s) - forceTerm μ (ψ s))) s :=
        ((hd2 s hs).inner ℝ (hd2 s hs)).congr_deriv (by rw [real_inner_comm (-(lam • ψ s) - forceTerm μ (ψ s))]; ring)
      have heq : (fun t => (1 / 2) * ‖ψ' t‖ ^ 2) = fun t => (1 / 2) * inner ℝ (ψ' t) (ψ' t) := by
        ext t; rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact (hsq.const_mul (1 / 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t => (lam / 2) * ‖ψ t‖ ^ 2) (lam * inner ℝ (ψ s) (ψ' s)) s := by
      have hsq : HasDerivAt (fun t => inner ℝ (ψ t) (ψ t)) (2 * inner ℝ (ψ s) (ψ' s)) s :=
        ((hd1 s hs).inner ℝ (hd1 s hs)).congr_deriv (by rw [real_inner_comm (ψ' s)]; ring)
      have heq : (fun t => (lam / 2) * ‖ψ t‖ ^ 2) = fun t => (lam / 2) * inner ℝ (ψ t) (ψ t) := by
        ext t; rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact (hsq.const_mul (lam / 2)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t => inner ℝ μ (H1Per.signVec (ψ t))) (inner ℝ (forceTerm μ (ψ s)) (ψ' s)) s := by
      have hnorm_p : 0 < ‖ψ s‖ := norm_pos_iff.mpr (hnz s hs)
      have hsq : HasDerivAt (fun t => ‖ψ t‖ ^ 2) (2 * inner ℝ (ψ s) (ψ' s)) s := by
        have heq : (fun t => ‖ψ t‖ ^ 2) = fun t => inner ℝ (ψ t) (ψ t) := by
          ext t; exact (real_inner_self_eq_norm_sq _).symm
        rw [heq]; exact ((hd1 s hs).inner ℝ (hd1 s hs)).congr_deriv (by rw [real_inner_comm (ψ' s)]; ring)
      have hn : HasDerivAt (fun t => ‖ψ t‖) (inner ℝ (ψ s) (ψ' s) / ‖ψ s‖) s := by
        have heq : (fun t => ‖ψ t‖) = fun t => Real.sqrt (‖ψ t‖ ^ 2) := by
          ext t; exact (Real.sqrt_sq (norm_nonneg _)).symm
        rw [heq]; exact (hsq.sqrt (by positivity : ‖ψ s‖ ^ 2 ≠ 0)).congr_deriv (by
          rw [Real.sqrt_sq hnorm_p.le]; field_simp [hnorm_p.ne'])
      have hsd : HasDerivAt (fun t => ‖ψ t‖⁻¹ • ψ t) (dSign (ψ s) (ψ' s)) s := by
        refine ((hn.inv hnorm_p.ne').smul (hd1 s hs)).congr_deriv ?_
        ext i
        have hne_s := hnz s hs
        simp only [dSign, H1Per.signVec_of_ne_zero hne_s,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_left]
        dsimp only [Pi.inv_apply]
        have : ‖ψ s‖ ≠ 0 := hnorm_p.ne'
        field_simp [this]
        ring
      have hev : (fun t => H1Per.signVec (ψ t)) =ᶠ[𝓝 s] (fun t => ‖ψ t‖⁻¹ • ψ t) :=
        ((hd1 s hs).continuousAt.eventually_ne (hnz s hs)).mono fun t ht => H1Per.signVec_of_ne_zero ht
      have hinner := (hasDerivAt_const s μ).inner ℝ (hsd.congr_of_eventuallyEq hev)
      refine hinner.congr_deriv ?_
      rw [inner_zero_left, add_zero, dSign_self_adjoint]
    refine ((h1.add h2).add h3).congr_deriv ?_
    rw [inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_comm (ψ' s) (ψ s), real_inner_comm (ψ' s) (forceTerm μ (ψ s))]
    ring
  by_cases hne : (Ioo a b).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    refine ⟨En s₀, fun s hs => ?_⟩
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hderiv t ht).deriv) hs hs₀
  · exact ⟨0, fun s hs => absurd ⟨s, hs⟩ hne⟩
lemma el_stays_in_span3 {m : ℕ} {a b lam : ℝ} {μ : EuclideanSpace ℝ (Fin m)}
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo a b, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo a b, HasDerivAt ψ' (-(lam • ψ s) - forceTerm μ (ψ s)) s)
    (hnz : ∀ s ∈ Ioo a b, ψ s ≠ 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {w : EuclideanSpace ℝ (Fin m)}
    (hw1 : inner ℝ w (ψ s₀) = 0)
    (hw2 : inner ℝ w (ψ' s₀) = 0)
    (hw3 : inner ℝ w μ = 0) :
    ∀ s ∈ Ioo a b, inner ℝ w (ψ s) = 0 := by
  have hode_dir_gen : ∀ {a' b' : ℝ} {φ φ' : ℝ → EuclideanSpace ℝ (Fin m)},
      (∀ t ∈ Ioo a' b', HasDerivAt φ (φ' t) t) →
      (∀ t ∈ Ioo a' b', HasDerivAt φ' (-(lam • φ t) - forceTerm μ (φ t)) t) →
      (∀ t ∈ Ioo a' b', φ t ≠ 0) →
      ∀ (c d : ℝ), c ≤ d → Icc c d ⊆ Ioo a' b' →
      (inner ℝ w (φ c) = 0 ∧ inner ℝ w (φ' c) = 0) →
      ∀ s ∈ Icc c d, inner ℝ w (φ s) = 0 ∧ inner ℝ w (φ' s) = 0 := by
    intro a' b' φ φ' hd1' hd2' hnz' c d hcd hsub ⟨h0, h0'⟩
    let q : ℝ → ℝ := fun t => -lam + (inner ℝ (H1Per.signVec (φ t)) μ) / ‖φ t‖ ^ 2
    have hq_cont : ContinuousOn q (Icc c d) := by
      intro t ht
      have hne : φ t ≠ 0 := hnz' t (hsub ht)
      have hn : ContinuousAt (fun x => ‖φ x‖) t := (hd1' t (hsub ht)).continuousAt.norm
      have hsgn : ContinuousAt (fun x => H1Per.signVec (φ x)) t :=
        ((hn.inv₀ (norm_ne_zero_iff.mpr hne)).smul (hd1' t (hsub ht)).continuousAt).congr
          (((hd1' t (hsub ht)).continuousAt.eventually_ne hne).mono fun x hx => (H1Per.signVec_of_ne_zero hx).symm)
      exact (continuousAt_const.add ((hsgn.inner continuousAt_const).div (hn.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)))).continuousWithinAt
    let A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun t =>
      { toFun := fun v => (v.2, q t * v.1)
        map_add' := fun u v => by ext <;> simp <;> ring
        map_smul' := fun r v => by ext <;> simp <;> ring
        cont := by fun_prop }
    have hA_cont : ContinuousOn (fun t => A (c + t)) (Icc 0 (d - c)) := by
      rw [Metric.continuousOn_iff]
      intro t ht ε hε
      have hqc : ContinuousOn (fun x => q (c + x)) (Icc 0 (d - c)) :=
        hq_cont.comp (continuous_const.add continuous_id).continuousOn (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      obtain ⟨δ, hδ, hqd⟩ := Metric.continuousOn_iff.mp hqc t ht ε hε
      refine ⟨δ, hδ, fun x hx hdx => ?_⟩
      have hdiff : ‖A (c + x) - A (c + t)‖ ≤ |q (c + x) - q (c + t)| :=
        ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => by
          have hv1 : ‖(A (c + x) - A (c + t)) v‖ = |q (c + x) - q (c + t)| * |v.1| := by
            show max ‖(v.2 - v.2 : ℝ)‖ ‖q (c + x) * v.1 - q (c + t) * v.1‖ = _
            rw [sub_self, norm_zero, show q (c + x) * v.1 - q (c + t) * v.1 = (q (c + x) - q (c + t)) * v.1 by ring,
              Real.norm_eq_abs, abs_mul, max_eq_right (by positivity)]
          rw [hv1]; exact mul_le_mul_of_nonneg_left (norm_fst_le v) (abs_nonneg _)
      rw [dist_eq_norm]; exact hdiff.trans_lt (by simpa [Real.dist_eq] using hqd x hx hdx)
    have hcomp_add : ∀ {f : ℝ → EuclideanSpace ℝ (Fin m)} {f' : EuclideanSpace ℝ (Fin m)} (t : ℝ),
        HasDerivAt f f' (c + t) → HasDerivAt (fun x => f (c + x)) f' t := fun t hf => by
      simpa [Function.comp_def, one_smul] using HasDerivAt.scomp (𝕜 := ℝ) t hf ((hasDerivAt_id t).const_add c)
    let X : ℝ → ℝ × ℝ := fun t => (inner ℝ w (φ (c + t)), inner ℝ w (φ' (c + t)))
    have hX_d : ∀ t ∈ Icc 0 (d - c), HasDerivWithinAt X (A (c + t) (X t) + 0) (Icc 0 (d - c)) t := by
      intro t ht
      have htm : c + t ∈ Icc c d := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1 : HasDerivAt (fun x => inner ℝ w (φ (c + x))) (inner ℝ w (φ' (c + t))) t := by
        simpa [inner_zero_left] using (hasDerivAt_const t w).inner ℝ (hcomp_add t (hd1' (c + t) (hsub htm)))
      have h2 : HasDerivAt (fun x => inner ℝ w (φ' (c + x))) (q (c + t) * inner ℝ w (φ (c + t))) t := by
        have hd := (hasDerivAt_const t w).inner ℝ (hcomp_add t (hd2' (c + t) (hsub htm)))
        refine hd.congr_deriv ?_
        have hne : φ (c + t) ≠ 0 := hnz' (c + t) (hsub htm)
        rw [inner_zero_left, add_zero, inner_sub_right, inner_neg_right, real_inner_smul_right]
        dsimp only [forceTerm, q]
        rw [real_inner_smul_right, inner_sub_right, hw3, zero_sub,
          real_inner_smul_right, H1Per.signVec_of_ne_zero hne, real_inner_smul_right]
        field_simp [norm_ne_zero_iff.mpr hne]; ring
      exact (h1.prodMk h2).hasDerivWithinAt.congr_deriv (by simp [A, X])
    have h0_sol : ∀ t ∈ Icc 0 (d - c), HasDerivWithinAt (fun _ : ℝ => ((0 : ℝ), (0 : ℝ)))
        (A (c + t) (0, 0) + 0) (Icc 0 (d - c)) t := fun t _ =>
      (hasDerivWithinAt_const t (Icc 0 (d - c)) ((0 : ℝ), (0 : ℝ))).congr_deriv (by ext <;> simp [A])
    have huniq := linear_ode_unique_Icc (sub_nonneg.mpr hcd) (fun t => A (c + t)) (fun _ => 0)
      hA_cont hX_d h0_sol (by simp [X, h0, h0'])
    intro s hs
    have heq := huniq (show s - c ∈ Icc (0 : ℝ) (d - c) from ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 c⟩)
    exact ⟨by simpa [X, add_sub_cancel] using congrArg Prod.fst heq,
           by simpa [X, add_sub_cancel] using congrArg Prod.snd heq⟩
  intro s hs
  by_cases hle : s₀ ≤ s
  · exact (hode_dir_gen hd1 hd2 hnz s₀ s hle (fun t ht => ⟨lt_of_lt_of_le hs₀.1 ht.1, lt_of_le_of_lt ht.2 hs.2⟩) ⟨hw1, hw2⟩
      s ⟨hle, le_rfl⟩).1
  · push_neg at hle
    have h := (hode_dir_gen (a' := -b) (b' := -a) (φ := fun t => ψ (-t)) (φ' := fun t => -ψ' (-t))
      (fun t ht => by
        have hd := HasDerivAt.scomp (𝕜 := ℝ) t (hd1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (hasDerivAt_id t).neg
        exact (by simpa [Function.comp_def, neg_one_smul] using hd : HasDerivAt (fun x => ψ (-x)) (-ψ' (-t)) t))
      (fun t ht => by
        have hd := HasDerivAt.scomp (𝕜 := ℝ) t (hd2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (hasDerivAt_id t).neg
        have hd' : HasDerivAt (fun x => ψ' (-x)) (-(-(lam • ψ (-t)) - forceTerm μ (ψ (-t)))) t := by
          simpa [Function.comp_def, neg_one_smul] using hd
        exact hd'.neg.congr_deriv (by rw [neg_neg]))
      (fun t ht => hnz (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (-s₀) (-s) (by linarith) (fun t ht => ⟨by linarith [ht.1, hs₀.2], by linarith [ht.2, hs.1]⟩)
      ⟨by simpa using hw1, by simp [hw2]⟩ (-s) ⟨by linarith, le_rfl⟩).1
    simpa using h
end EulerLagrange
section LagrangeMult
lemma norm_signVec_sub_le {m : ℕ} {r : ℝ} (hr : 0 < r) {u v : EuclideanSpace ℝ (Fin m)}
    (hu : r ≤ ‖u‖) (hv : r ≤ ‖v‖) :
    ‖H1Per.signVec u - H1Per.signVec v‖ ≤ 2 / r * ‖u - v‖ := by
  have hune : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hu)
  have hvne : v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hv)
  rw [H1Per.signVec_of_ne_zero hune, H1Per.signVec_of_ne_zero hvne]
  have hsplit : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have h1 : ‖‖u‖⁻¹ • (u - v)‖ ≤ (1 / r) * ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hr hu) (norm_nonneg _)
  have h2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ ≤ (1 / r) * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hinv : |‖u‖⁻¹ - ‖v‖⁻¹| = |‖v‖ - ‖u‖| / (‖u‖ * ‖v‖) := by
      rw [inv_sub_inv (norm_ne_zero_iff.mpr hune) (norm_ne_zero_iff.mpr hvne), abs_div,
        abs_of_pos (mul_pos (norm_pos_iff.mpr hune) (norm_pos_iff.mpr hvne))]
    rw [hinv, div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hvne), one_div]
    calc |‖v‖ - ‖u‖| / ‖u‖ ≤ ‖u - v‖ / ‖u‖ := by
          rw [abs_sub_comm]; exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le u v) (norm_nonneg u)
      _ ≤ ‖u - v‖ / r := div_le_div_of_nonneg_left (norm_nonneg _) hr hu
      _ = r⁻¹ * ‖u - v‖ := by ring
  calc ‖‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v‖
      ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := norm_add_le _ _
    _ ≤ (1 / r) * ‖u - v‖ + (1 / r) * ‖u - v‖ := add_le_add h1 h2
    _ = 2 / r * ‖u - v‖ := by ring
lemma norm_dSign_sub_le {m : ℕ} {r : ℝ} (hr : 0 < r) {u v w : EuclideanSpace ℝ (Fin m)}
    (hu : r ≤ ‖u‖) (hv : r ≤ ‖v‖) :
    ‖dSign u w - dSign v w‖ ≤ 6 / r ^ 2 * ‖u - v‖ * ‖w‖ := by
  have hune : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hu)
  have hvne : v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hv)
  set su := H1Per.signVec u
  set sv := H1Per.signVec v
  have hsu : ‖su‖ ≤ 1 := H1Per.signVec_norm_le_one u
  have hsv : ‖sv‖ ≤ 1 := H1Per.signVec_norm_le_one v
  have hsd : ‖su - sv‖ ≤ 2 / r * ‖u - v‖ := norm_signVec_sub_le hr hu hv
  have hinv_d : |‖u‖⁻¹ - ‖v‖⁻¹| ≤ 1 / r ^ 2 * ‖u - v‖ := by
    rw [inv_sub_inv (norm_ne_zero_iff.mpr hune) (norm_ne_zero_iff.mpr hvne), abs_div,
      abs_of_pos (mul_pos (norm_pos_iff.mpr hune) (norm_pos_iff.mpr hvne)), abs_sub_comm]
    calc |‖u‖ - ‖v‖| / (‖u‖ * ‖v‖)
        ≤ ‖u - v‖ / (‖u‖ * ‖v‖) := div_le_div_of_nonneg_right (abs_norm_sub_norm_le u v) (by positivity)
      _ ≤ ‖u - v‖ / (r * r) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (mul_le_mul hu hv hr.le (norm_nonneg u))
      _ = 1 / r ^ 2 * ‖u - v‖ := by ring
  let pu := w - inner ℝ su w • su
  let pv := w - inner ℝ sv w • sv
  have hpu_bd : ‖pu‖ ≤ 2 * ‖w‖ := by
    calc ‖w - inner ℝ su w • su‖ ≤ ‖w‖ + |inner ℝ su w| * ‖su‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le w (inner ℝ su w • su)
      _ ≤ ‖w‖ + (‖su‖ * ‖w‖) * ‖su‖ := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ ‖w‖ + (1 * ‖w‖) * 1 := by gcongr
      _ = 2 * ‖w‖ := by ring
  have hpdiff : ‖pu - pv‖ ≤ 4 / r * ‖u - v‖ * ‖w‖ := by
    have heq : pu - pv = -(inner ℝ (su - sv) w • su + inner ℝ sv w • (su - sv)) := by
      dsimp only [pu, pv]; rw [inner_sub_left, sub_smul, smul_sub]; abel
    rw [heq, norm_neg]
    have ht1 : ‖inner ℝ (su - sv) w • su‖ ≤ 2 / r * ‖u - v‖ * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |inner ℝ (su - sv) w| * ‖su‖ ≤ (‖su - sv‖ * ‖w‖) * 1 :=
            mul_le_mul (abs_real_inner_le_norm _ _) hsu (norm_nonneg _) (by positivity)
        _ ≤ (2 / r * ‖u - v‖ * ‖w‖) * 1 := by gcongr
        _ = _ := mul_one _
    have ht2 : ‖inner ℝ sv w • (su - sv)‖ ≤ 2 / r * ‖u - v‖ * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |inner ℝ sv w| * ‖su - sv‖ ≤ (1 * ‖w‖) * (2 / r * ‖u - v‖) :=
            mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hsv (norm_nonneg _)))
              hsd (norm_nonneg _) (by positivity)
        _ = 2 / r * ‖u - v‖ * ‖w‖ := by ring
    calc ‖inner ℝ (su - sv) w • su + inner ℝ sv w • (su - sv)‖
        ≤ ‖inner ℝ (su - sv) w • su‖ + ‖inner ℝ sv w • (su - sv)‖ := norm_add_le _ _
      _ ≤ 2 / r * ‖u - v‖ * ‖w‖ + 2 / r * ‖u - v‖ * ‖w‖ := add_le_add ht1 ht2
      _ = 4 / r * ‖u - v‖ * ‖w‖ := by ring
  have hsplit : dSign u w - dSign v w = (‖u‖⁻¹ - ‖v‖⁻¹) • pu + ‖v‖⁻¹ • (pu - pv) := by
    dsimp only [dSign, pu, pv, su, sv]; rw [sub_smul, smul_sub]; abel_nf; module
  rw [hsplit]
  have h1 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • pu‖ ≤ 2 / r ^ 2 * ‖u - v‖ * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |‖u‖⁻¹ - ‖v‖⁻¹| * ‖pu‖ ≤ (1 / r ^ 2 * ‖u - v‖) * (2 * ‖w‖) :=
          mul_le_mul hinv_d hpu_bd (norm_nonneg _) (by positivity)
      _ = 2 / r ^ 2 * ‖u - v‖ * ‖w‖ := by ring
  have h2 : ‖‖v‖⁻¹ • (pu - pv)‖ ≤ 4 / r ^ 2 * ‖u - v‖ * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
    calc ‖v‖⁻¹ * ‖pu - pv‖ ≤ r⁻¹ * (4 / r * ‖u - v‖ * ‖w‖) :=
          mul_le_mul (inv_anti₀ hr hv) hpdiff (norm_nonneg _) (inv_nonneg.mpr hr.le)
      _ = 4 / r ^ 2 * ‖u - v‖ * ‖w‖ := by ring
  calc ‖(‖u‖⁻¹ - ‖v‖⁻¹) • pu + ‖v‖⁻¹ • (pu - pv)‖
      ≤ ‖(‖u‖⁻¹ - ‖v‖⁻¹) • pu‖ + ‖‖v‖⁻¹ • (pu - pv)‖ := norm_add_le _ _
    _ ≤ 2 / r ^ 2 * ‖u - v‖ * ‖w‖ + 4 / r ^ 2 * ‖u - v‖ * ‖w‖ := add_le_add h1 h2
    _ = 6 / r ^ 2 * ‖u - v‖ * ‖w‖ := by ring
lemma norm_signVec_taylor_le {m : ℕ} {r : ℝ} (hr : 0 < r) {x h : EuclideanSpace ℝ (Fin m)}
    (hx : r ≤ ‖x‖) (hh : ‖h‖ ≤ r / 2) :
    ‖H1Per.signVec (x + h) - H1Per.signVec x - dSign x h‖ ≤ 12 / r ^ 2 * ‖h‖ ^ 2 := by
  have hball : ∀ s ∈ Icc (0 : ℝ) 1, r / 2 ≤ ‖x + s • h‖ := fun s hs => by
    have htri := norm_sub_norm_le x (-(s • h))
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg hs.1] at htri
    have hsh : s * ‖h‖ ≤ r / 2 := (mul_le_of_le_one_left (norm_nonneg h) hs.2).trans hh
    linarith
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => H1Per.signVec (x + t • h)) (dSign (x + s • h) h) s := by
    intro s hs
    have hne : x + s • h ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hball s hs))
    have h0 := hasDerivAt_signVec (v := x + s • h) (w := h) hne
    have hshift : HasDerivAt (fun t : ℝ => t - s) 1 s := by simpa using (hasDerivAt_id s).sub_const s
    have h0' : HasDerivAt (fun t : ℝ => H1Per.signVec (x + s • h + t • h)) (dSign (x + s • h) h) ((fun u : ℝ => u - s) s) := by
      simpa [sub_self] using h0
    have hcomp : HasDerivAt (fun t : ℝ => H1Per.signVec (x + s • h + (t - s) • h)) (dSign (x + s • h) h) s := by
      have hc := HasDerivAt.scomp (𝕜 := ℝ) (h := fun u : ℝ => u - s) s h0' hshift
      simpa [Function.comp_def, one_smul] using hc
    have heq : (fun t : ℝ => H1Per.signVec (x + s • h + (t - s) • h)) = fun t => H1Per.signVec (x + t • h) := by
      funext t; congr 1; rw [sub_smul]; abel
    rwa [heq] at hcomp
  have hcont : ContinuousOn (fun s : ℝ => dSign (x + s • h) h) (Icc 0 1) := by
    intro s hs
    have h1 := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) => norm_dSign_sub_le (r := r / 2) (by linarith) (hball t ht) (hball s hs) (w := h)
    refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
    set C := 6 / (r / 2) ^ 2 * ‖h‖ * ‖h‖ + 1
    refine ⟨ε / C, div_pos hε (by positivity), fun t ht hdt => ?_⟩
    rw [dist_eq_norm]
    have heq : x + t • h - (x + s • h) = (t - s) • h := by rw [sub_smul]; abel
    have hstep := h1 t ht
    rw [heq, norm_smul, Real.norm_eq_abs] at hstep
    rw [Real.dist_eq] at hdt
    calc ‖dSign (x + t • h) h - dSign (x + s • h) h‖
        ≤ (6 / (r / 2) ^ 2 * ‖h‖ * ‖h‖) * |t - s| := by linarith only [hstep]
      _ ≤ C * |t - s| := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (abs_nonneg _)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdt (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hd s (by rwa [uIcc_of_le zero_le_one] at hs))
    (hcont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  simp only [one_smul, zero_smul, add_zero] at hftc
  have hdiff : H1Per.signVec (x + h) - H1Per.signVec x - dSign x h =
      ∫ s in (0 : ℝ)..1, (dSign (x + s • h) h - dSign x h) := by
    rw [intervalIntegral.integral_sub (hcont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      intervalIntegrable_const, hftc, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hdiff]
  have hnb : ‖∫ s in (0 : ℝ)..1, (dSign (x + s • h) h - dSign x h)‖ ≤
      ∫ s in (0 : ℝ)..1, (24 / r ^ 2 * ‖h‖ ^ 2 * s) := by
    refine intervalIntegral.norm_integral_le_integral_norm zero_le_one |>.trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hcont.sub continuousOn_const).norm.intervalIntegrable_of_Icc zero_le_one)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun s hs => ?_
    have h1 := norm_dSign_sub_le (r := r / 2) (by linarith) (hball s hs) (show r / 2 ≤ ‖x‖ by linarith [hx, hr]) (w := h)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1] at h1
    calc ‖dSign (x + s • h) h - dSign x h‖
        ≤ 6 / (r / 2) ^ 2 * (s * ‖h‖) * ‖h‖ := h1
      _ = 24 / r ^ 2 * ‖h‖ ^ 2 * s := by ring
  have hint_s : ∫ s in (0 : ℝ)..1, (24 / r ^ 2 * ‖h‖ ^ 2 * s) = 12 / r ^ 2 * ‖h‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  linarith only [hnb, hint_s]
lemma exists_nonneg_multiplier {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L₁ L₂ : V →ₗ[ℝ] ℝ) (hne : L₁ ≠ 0) (himp : ∀ v, L₁ v < 0 → 0 ≤ L₂ v) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ v, L₂ v + c * L₁ v = 0 := by
  have hne_ex : ∃ w : V, L₁ w ≠ 0 := by
    by_contra hall; push_neg at hall; exact hne (LinearMap.ext hall)
  obtain ⟨w, hw⟩ := hne_ex
  let v₀ : V := (-(L₁ w)⁻¹) • w
  have hv₀ : L₁ v₀ = -1 := by simp [v₀, map_smul, inv_mul_cancel₀ hw]
  set c : ℝ := L₂ v₀
  have hc_nn : 0 ≤ c := himp v₀ (by linarith)
  have hge : ∀ v : V, 0 ≤ L₂ v + c * L₁ v := fun v => by
    by_contra hlt; push_neg at hlt
    set ε : ℝ := -(L₂ v + c * L₁ v) / (2 * (c + 1))
    have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
    have hv1 : L₁ (v + (L₁ v + ε) • v₀) < 0 := by
      simp [map_add, map_smul, hv₀]; linarith
    have hpos := himp _ hv1
    simp only [map_add, map_smul, smul_eq_mul] at hpos
    have hbad : ε * c < -(L₂ v + c * L₁ v) := by
      dsimp only [ε]
      calc (-(L₂ v + c * L₁ v) / (2 * (c + 1))) * c
          ≤ (-(L₂ v + c * L₁ v) / (2 * (c + 1))) * (c + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by positivity))
        _ = -(L₂ v + c * L₁ v) / 2 := by field_simp [(by positivity : (0 : ℝ) < c + 1).ne']
        _ < -(L₂ v + c * L₁ v) := by linarith
    linarith
  refine ⟨c, hc_nn, fun v => le_antisymm ?_ (hge v)⟩
  have := hge (-v); simp [map_neg] at this; linarith
lemma exists_multiplier_of_surj {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (L₂ : V →ₗ[ℝ] ℝ)
    (hsurj : Function.Surjective T) (hker : ∀ v, T v = 0 → L₂ v = 0) :
    ∃ μ : EuclideanSpace ℝ (Fin m), ∀ v, L₂ v + inner ℝ μ (T v) = 0 := by
  choose w hw using fun i : Fin m => hsurj (EuclideanSpace.single i (1 : ℝ))
  let μ : EuclideanSpace ℝ (Fin m) := ∑ i : Fin m, (-L₂ (w i)) • EuclideanSpace.single i (1 : ℝ)
  refine ⟨μ, fun v => ?_⟩
  have hker_v : T (v - ∑ i : Fin m, (T v i) • w i) = 0 := by
    rw [map_sub, map_sum]
    ext j
    rw [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp [map_smul, hw, PiLp.single_apply]
  have hLv := hker _ hker_v
  rw [map_sub, map_sum] at hLv
  have hsum_L : L₂ v = ∑ i : Fin m, (T v i) * L₂ (w i) := by
    have := sub_eq_zero.mp hLv; simpa [map_smul, smul_eq_mul] using this
  have hsum_in : inner ℝ μ (T v) = ∑ i : Fin m, (-L₂ (w i)) * (T v i) := by
    dsimp only [μ]
    simp [sum_inner, real_inner_smul_left, EuclideanSpace.inner_single_left]
  rw [hsum_L, hsum_in, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by ring
lemma exists_bump_H1Per {m : ℕ} {c d : ℝ} (hc0 : 0 ≤ c) (hcd : c < d) (hd2 : d ≤ 2 * Real.pi)
    (z : EuclideanSpace ℝ (Fin m)) :
    ∃ v : H1Per m,
      (∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), s ∉ Ioo c d → v.eval s = 0) ∧
      (∀ s ∈ Ioo c d, v.eval s = (Real.sin (Real.pi * (s - c) / (d - c))) • z) := by
  set ω : ℝ := Real.pi / (d - c)
  have hdc_pos : 0 < d - c := sub_pos.mpr hcd
  let g0 : ℝ → EuclideanSpace ℝ (Fin m) := fun s =>
    if s ∈ Ioo c d then (ω * Real.cos (ω * (s - c))) • z else 0
  let g : ℝ → EuclideanSpace ℝ (Fin m) := perWrap g0
  have hg0_bd : ∀ s, ‖g0 s‖ ≤ ω * ‖z‖ := fun s => by
    dsimp only [g0]; split_ifs
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos Real.pi_pos hdc_pos)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (div_pos Real.pi_pos hdc_pos).le (Real.abs_cos_le_one _)) (norm_nonneg z)
    · rw [norm_zero]; positivity
  have hg0_meas : AEStronglyMeasurable g0 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
    have heq : g0 = Set.indicator (Ioo c d) (fun s => (ω * Real.cos (ω * (s - c))) • z) := by
      ext s; simp [g0, Set.indicator]
    rw [heq]; exact ((by fun_prop : Continuous _).aestronglyMeasurable).indicator isOpen_Ioo.measurableSet
  have hg0_mem : MemLp g0 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
    MemLp.of_bound hg0_meas (ω * ‖z‖) (Eventually.of_forall hg0_bd)
  have hg_mem : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
    hg0_mem.ae_eq (perWrap_ae_eq g0).symm
  have hprim_eval : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      ∫ t in (0 : ℝ)..s, g t = if s ∈ Ioo c d then (Real.sin (ω * (s - c))) • z else 0 := by
    intro s hs
    rw [intervalIntegral.integral_of_le hs.1,
      MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) (perWrap_ae_eq g0)),
      ← intervalIntegral.integral_of_le hs.1]
    have hftc : ∀ u v : ℝ, c ≤ u → u ≤ v → v ≤ d →
        ∫ t in u..v, (ω * Real.cos (ω * (t - c))) • z =
          (Real.sin (ω * (v - c)) - Real.sin (ω * (u - c))) • z := fun u v _ _ _ => by
      rw [intervalIntegral.integral_smul_const]
      congr 1
      have hd : ∀ t ∈ uIcc u v, HasDerivAt (fun x => Real.sin (ω * (x - c))) (ω * Real.cos (ω * (t - c))) t := fun t _ => by
        have hl : HasDerivAt (fun x : ℝ => ω * (x - c)) ω t := by
          simpa [mul_one] using ((hasDerivAt_id t).sub_const c).const_mul ω
        exact ((Real.hasDerivAt_sin (ω * (t - c))).comp t hl).congr_deriv (mul_comm _ _)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable u v)
    by_cases h1 : s ≤ c
    · have hnot : s ∉ Ioo c d := fun h => not_lt_of_ge h1 h.1
      simp only [hnot, ↓reduceIte]
      rw [intervalIntegral.integral_of_le hs.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have : ∫ t in Ioo 0 s, g0 t = ∫ _ in Ioo 0 s, (0 : EuclideanSpace ℝ (Fin m)) :=
        MeasureTheory.setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
          dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.2, h.1, h1])]
      rw [this, MeasureTheory.integral_zero]
    · push_neg at h1
      by_cases h2 : s < d
      · have hin : s ∈ Ioo c d := ⟨h1, h2⟩
        simp only [hin, ↓reduceIte]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc0).mpr (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Ioc_subset_Ioc le_rfl (hcd.le.trans hd2))))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1.le).mpr (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Ioc_subset_Ioc hc0 (h2.le.trans hd2))))]
        have hL : ∫ t in (0 : ℝ)..c, g0 t = 0 := by
          rw [intervalIntegral.integral_of_le hc0, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo 0 c, g0 t = ∫ _ in Ioo 0 c, (0 : EuclideanSpace ℝ (Fin m)) :=
            MeasureTheory.setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.2, h.1])]
          rw [this, MeasureTheory.integral_zero]
        have hR : ∫ t in c..s, g0 t = ∫ t in c..s, (ω * Real.cos (ω * (t - c))) • z := by
          rw [intervalIntegral.integral_of_le h1.le, intervalIntegral.integral_of_le h1.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact MeasureTheory.setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
            dsimp only [g0]; rw [if_pos ⟨ht.1, ht.2.trans h2⟩]
        rw [hL, zero_add, hR, hftc c s le_rfl h1.le h2.le]; simp
      · push_neg at h2
        have hnot : s ∉ Ioo c d := fun h => not_lt_of_ge h2 h.2
        simp only [hnot, ↓reduceIte]
        have hi : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 2 * Real.pi → IntervalIntegrable g0 volume u v := fun u v hu huv hv =>
          (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Ioc_subset_Ioc hu hv))
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 c le_rfl hc0 (hcd.le.trans hd2)) (hi c s hc0 (hcd.le.trans h2) hs.2),
            ← intervalIntegral.integral_add_adjacent_intervals (hi c d hc0 hcd.le hd2) (hi d s (hc0.trans hcd.le) h2 hs.2)]
        have hL : ∫ t in (0 : ℝ)..c, g0 t = 0 := by
          rw [intervalIntegral.integral_of_le hc0, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo 0 c, g0 t = ∫ _ in Ioo 0 c, (0 : EuclideanSpace ℝ (Fin m)) :=
            MeasureTheory.setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.2, h.1])]
          rw [this, MeasureTheory.integral_zero]
        have hM : ∫ t in c..d, g0 t = 0 := by
          rw [intervalIntegral.integral_of_le hcd.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo c d, g0 t = ∫ t in Ioo c d, (ω * Real.cos (ω * (t - c))) • z :=
            MeasureTheory.setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by dsimp only [g0]; rw [if_pos ht]
          rw [this, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hcd.le,
            hftc c d le_rfl hcd.le le_rfl]
          have hωd : ω * (d - c) = Real.pi := div_mul_cancel₀ Real.pi hdc_pos.ne'
          simp [hωd]
        have hR : ∫ t in d..s, g0 t = 0 := by
          rw [intervalIntegral.integral_of_le h2, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo d s, g0 t = ∫ _ in Ioo d s, (0 : EuclideanSpace ℝ (Fin m)) :=
            MeasureTheory.setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.1, h.2])]
          rw [this, MeasureTheory.integral_zero]
        rw [hL, hM, hR, add_zero, add_zero]
  let v : H1Per m :=
    { ψ₀ := 0
      g := g
      hg_per := perWrap_periodic g0
      hg_mem := hg_mem
      hmean := by simpa [show ¬ (2 * Real.pi) ∈ Ioo c d from fun h => not_lt_of_ge hd2 h.2] using
        hprim_eval (2 * Real.pi) ⟨Real.two_pi_pos.le, le_rfl⟩ }
  refine ⟨v, fun s hs hnot => ?_, fun s hs => ?_⟩
  · change 0 + ∫ t in (0 : ℝ)..s, g t = 0; rw [zero_add, hprim_eval s hs, if_neg hnot]
  · change 0 + ∫ t in (0 : ℝ)..s, g t = _
    rw [zero_add, hprim_eval s ⟨hc0.trans hs.1.le, hs.2.le.trans hd2⟩, if_pos hs]
    congr 2; dsimp only [ω]; ring
lemma dSign_integral_surj {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL_pos : 0 < L) (hL_le : L ≤ 2 * Real.pi)
    (ψs : H1Per m) (hnz : ∀ s ∈ Ioo 0 L, ψs.eval s ≠ 0)
    (hmean : ∫ s in (0 : ℝ)..L, H1Per.signVec (ψs.eval s) = 0) :
    ∃ (w : Fin m → H1Per m) (c d : ℝ),
      0 < c ∧ c < d ∧ d < L ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), s ∉ Ioo c d → (w i).eval s = 0) ∧
      (∀ i, ∫ s in c..d, dSign (ψs.eval s) ((w i).eval s) = EuclideanSpace.single i (1 : ℝ)) := by
  let S : Set (EuclideanSpace ℝ (Fin m)) :=
    {y | ∃ (c d : ℝ) (v : H1Per m), 0 < c ∧ c < d ∧ d < L ∧
      (∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), s ∉ Ioo c d → v.eval s = 0) ∧
      ∫ s in c..d, dSign (ψs.eval s) (v.eval s) = y}
  let spanS : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ S
  have htop : spanS = ⊤ := by
    by_contra hne_top
    have horth_ne : ∃ η : EuclideanSpace ℝ (Fin m), η ≠ 0 ∧ ∀ y ∈ spanS, inner ℝ η y = 0 := by
      have hne_c : spanSᗮ ≠ ⊥ := by
        intro hbot
        exact hne_top (by rw [← Submodule.orthogonal_orthogonal spanS, hbot, Submodule.bot_orthogonal_eq_top])
      obtain ⟨η, hη_mem, hη_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_c
      exact ⟨η, hη_ne, fun y hy => by rw [real_inner_comm]; exact hη_mem y hy⟩
    obtain ⟨η, hη_ne, hη_orth⟩ := horth_ne
    have hpar : ∀ s ∈ Ioo 0 L, forceTerm η (ψs.eval s) = 0 := by
      intro s hs
      by_contra hfnz
      have hft_pos : 0 < ‖forceTerm η (ψs.eval s)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hfnz)
      have hft_cont : ContinuousAt (fun t => inner ℝ (forceTerm η (ψs.eval t)) (forceTerm η (ψs.eval s))) s := by
        have hne_s := hnz s hs
        have hn : ContinuousAt (fun t => ‖ψs.eval t‖) s := ψs.eval_continuous.norm.continuousAt
        have hsgn : ContinuousAt (fun t => H1Per.signVec (ψs.eval t)) s := by
          refine ((hn.inv₀ (norm_ne_zero_iff.mpr hne_s)).smul ψs.eval_continuous.continuousAt).congr ?_
          exact (ψs.eval_continuous.continuousAt.eventually_ne hne_s).mono fun t ht => (H1Per.signVec_of_ne_zero ht).symm
        have hft : ContinuousAt (fun t => forceTerm η (ψs.eval t)) s := by
          have hc_sc : ContinuousAt (fun t => inner ℝ (H1Per.signVec (ψs.eval t)) η) s := hsgn.inner continuousAt_const
          exact (hn.inv₀ (norm_ne_zero_iff.mpr hne_s)).smul (continuousAt_const.sub (hc_sc.smul hsgn))
        exact hft.inner continuousAt_const
      have hpos_val : 0 < inner ℝ (forceTerm η (ψs.eval s)) (forceTerm η (ψs.eval s)) := by
        rwa [real_inner_self_eq_norm_sq]
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hft_cont _ hpos_val
      set r := min δ (min (s / 2) ((L - s) / 2))
      have hr_pos : 0 < r := lt_min hδ_pos (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
      have hc_pos : 0 < s - r := by linarith [min_le_right δ (min (s / 2) ((L - s) / 2)), min_le_left (s / 2) ((L - s) / 2)]
      have hd_lt : s + r < L := by linarith [min_le_right δ (min (s / 2) ((L - s) / 2)), min_le_right (s / 2) ((L - s) / 2)]
      obtain ⟨v, hv_supp, hv_eq⟩ := exists_bump_H1Per hc_pos.le (by linarith : s - r < s + r) (hd_lt.le.trans hL_le)
        (forceTerm η (ψs.eval s))
      have hy_mem : (∫ t in (s - r)..(s + r), dSign (ψs.eval t) (v.eval t)) ∈ spanS :=
        Submodule.subset_span ⟨s - r, s + r, v, hc_pos, by linarith, hd_lt, hv_supp, rfl⟩
      have horth0 := hη_orth _ hy_mem
      have hcont_ds : ContinuousOn (fun t => dSign (ψs.eval t) (v.eval t)) (Icc (s - r) (s + r)) :=
        fun t ht => (continuousAt_dSign ψs.eval_continuous.continuousAt v.eval_continuous.continuousAt
          (hnz t ⟨lt_of_lt_of_le hc_pos ht.1, lt_of_le_of_lt ht.2 hd_lt⟩)).continuousWithinAt
      have hclm := (innerSL ℝ η).intervalIntegral_comp_comm
        (hcont_ds.intervalIntegrable_of_Icc (μ := volume) (by linarith))
      have hint_pos : 0 < ∫ t in (s - r)..(s + r), inner ℝ η (dSign (ψs.eval t) (v.eval t)) := by
        have hcont_in : ContinuousOn (fun t => inner ℝ η (dSign (ψs.eval t) (v.eval t))) (Icc (s - r) (s + r)) :=
          continuousOn_const.inner hcont_ds
        have hnn : ∀ t ∈ Icc (s - r) (s + r), 0 ≤ inner ℝ η (dSign (ψs.eval t) (v.eval t)) := fun t ht => by
          rcases ht.1.eq_or_lt with hL | hL
          · rw [← hL, hv_supp (s - r) ⟨hc_pos.le, by linarith [hd_lt, hL_le]⟩ (by simp)]
            simp [dSign]
          rcases ht.2.eq_or_lt with hR | hR
          · rw [hR, hv_supp (s + r) ⟨by linarith [hc_pos], hd_lt.le.trans hL_le⟩ (by simp)]
            simp [dSign]
          · rw [dSign_self_adjoint, hv_eq t ⟨hL, hR⟩, real_inner_smul_right]
            have hsin_nn : 0 ≤ Real.sin (Real.pi * (t - (s - r)) / (s + r - (s - r))) :=
              Real.sin_nonneg_of_nonneg_of_le_pi
                (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith [hL])) (by linarith))
                (by rw [div_le_iff₀ (by linarith)]; nlinarith [hR, Real.pi_pos])
            have hdt : dist t s < δ := by
              rw [Real.dist_eq, abs_lt]
              have hr_le : r ≤ δ := min_le_left _ _
              exact ⟨by linarith, by linarith⟩
            have := hδ hdt; rw [Real.dist_eq] at this
            exact mul_nonneg hsin_nn (by linarith [(abs_lt.mp this).1])
        have hpos_s : 0 < inner ℝ η (dSign (ψs.eval s) (v.eval s)) := by
          rw [dSign_self_adjoint, hv_eq s ⟨by linarith, by linarith⟩, real_inner_smul_right]
          have harg : Real.pi * (s - (s - r)) / (s + r - (s - r)) = Real.pi / 2 := by
            field_simp [hr_pos.ne']; ring
          rw [harg, Real.sin_pi_div_two, one_mul]; exact hpos_val
        have hge_half := hcont_in.continuousAt (Icc_mem_nhds (sub_lt_self s hr_pos) (lt_add_of_pos_right s hr_pos))
        obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hge_half (inner ℝ η (dSign (ψs.eval s) (v.eval s)) / 2) (by linarith)
        set ρ' := min (ρ / 2) (r / 2)
        have hρ'_pos : 0 < ρ' := lt_min (by linarith only [hρ_pos]) (by linarith only [hr_pos])
        have hρ'_le_ρ : ρ' ≤ ρ / 2 := min_le_left _ _
        have hρ'_le_r : ρ' ≤ r / 2 := min_le_right _ _
        have hρ'_lt_r : ρ' < r := by linarith only [hρ'_le_r, hr_pos]
        have hsub_i : Icc (s - ρ') (s + ρ') ⊆ Icc (s - r) (s + r) :=
          Icc_subset_Icc (by linarith only [hρ'_lt_r]) (by linarith only [hρ'_lt_r])
        have hmid_lb : ∀ t ∈ Icc (s - ρ') (s + ρ'),
            inner ℝ η (dSign (ψs.eval s) (v.eval s)) / 2 ≤ inner ℝ η (dSign (ψs.eval t) (v.eval t)) := fun t ht => by
          have hdist : dist t s ≤ ρ' := by
            rw [Real.dist_eq, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hd := hρ (lt_of_le_of_lt hdist (by linarith only [hρ'_le_ρ, hρ_pos]))
          rw [Real.dist_eq, abs_lt] at hd; linarith
        have hlo_int : ∫ _ in (s - ρ')..(s + ρ'), inner ℝ η (dSign (ψs.eval s) (v.eval s)) / 2 ≤
            ∫ t in (s - ρ')..(s + ρ'), inner ℝ η (dSign (ψs.eval t) (v.eval t)) :=
          intervalIntegral.integral_mono_on (by linarith only [hρ'_pos]) intervalIntegrable_const
            ((hcont_in.mono hsub_i).intervalIntegrable_of_Icc (by linarith only [hρ'_pos])) hmid_lb
        have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (a := s - r) (b := s - ρ') (c := s + r)
          ((hcont_in.mono (Icc_subset_Icc_right (by linarith only [hρ'_pos, hρ'_lt_r]))).intervalIntegrable_of_Icc (by linarith only [hρ'_lt_r]))
          ((hcont_in.mono (Icc_subset_Icc_left (by linarith only [hρ'_lt_r]))).intervalIntegrable_of_Icc (μ := volume) (by linarith only [hρ'_pos, hr_pos]))
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (a := s - ρ') (b := s + ρ') (c := s + r)
          ((hcont_in.mono hsub_i).intervalIntegrable_of_Icc (by linarith only [hρ'_pos]))
          ((hcont_in.mono (Icc_subset_Icc_left (by linarith only [hρ'_pos, hρ'_lt_r]))).intervalIntegrable_of_Icc (μ := volume) (by linarith only [hρ'_lt_r]))
        have hnnL : 0 ≤ ∫ t in (s - r)..(s - ρ'), inner ℝ η (dSign (ψs.eval t) (v.eval t)) :=
          intervalIntegral.integral_nonneg (by linarith only [hρ'_lt_r]) fun t ht =>
            hnn t ⟨ht.1, ht.2.trans (by linarith only [hρ'_pos, hr_pos])⟩
        have hnnR : 0 ≤ ∫ t in (s + ρ')..(s + r), inner ℝ η (dSign (ψs.eval t) (v.eval t)) :=
          intervalIntegral.integral_nonneg (by linarith only [hρ'_lt_r]) fun t ht =>
            hnn t ⟨le_trans (by linarith only [hρ'_pos, hr_pos]) ht.1, ht.2⟩
        rw [intervalIntegral.integral_const, smul_eq_mul] at hlo_int
        linarith [mul_pos (by linarith : (0 : ℝ) < (s + ρ') - (s - ρ')) (by linarith : 0 < inner ℝ η (dSign (ψs.eval s) (v.eval s)) / 2)]
      have : ∫ t in (s - r)..(s + r), inner ℝ η (dSign (ψs.eval t) (v.eval t)) = 0 := by
        simpa [innerSL_apply_apply, horth0] using hclm
      linarith
    let e : EuclideanSpace ℝ (Fin m) := H1Per.signVec η
    have hcoeff : ∀ s ∈ Ioo 0 L, H1Per.signVec (ψs.eval s) = (inner ℝ e (H1Per.signVec (ψs.eval s))) • e ∧
        |inner ℝ e (H1Per.signVec (ψs.eval s))| = 1 := fun s hs => by
      have hne_s := hnz s hs
      have hf0 := hpar s hs
      dsimp only [forceTerm] at hf0
      have hsub0 : η - inner ℝ (H1Per.signVec (ψs.eval s)) η • H1Per.signVec (ψs.eval s) = 0 :=
        (smul_eq_zero.mp hf0).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hne_s))
      have hη_eq : η = inner ℝ (H1Per.signVec (ψs.eval s)) η • H1Per.signVec (ψs.eval s) := sub_eq_zero.mp hsub0
      set α := inner ℝ (H1Per.signVec (ψs.eval s)) η
      have hα_ne : α ≠ 0 := fun h => hη_ne (by simpa [h] using hη_eq)
      have hsn : ‖H1Per.signVec (ψs.eval s)‖ = 1 := by
        rw [H1Per.signVec_of_ne_zero hne_s, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne_s)]
      have he_eq : e = (α / |α|) • H1Per.signVec (ψs.eval s) := by
        dsimp only [e]; rw [H1Per.signVec_of_ne_zero hη_ne, hη_eq, norm_smul, Real.norm_eq_abs, hsn, mul_one, smul_smul]
        congr 1; ring
      have hin : inner ℝ e (H1Per.signVec (ψs.eval s)) = α / |α| := by
        rw [he_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, hsn]; ring
      have habs : abs (α / |α|) = 1 := by rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr hα_ne)]
      refine ⟨?_, by rwa [hin]⟩
      rw [hin, he_eq, smul_smul, show (α / |α|) * (α / |α|) = 1 by
        have := congrArg (· ^ 2) habs; simpa [sq, sq_abs] using this, one_smul]
    let sc : ℝ → ℝ := fun s => inner ℝ e (H1Per.signVec (ψs.eval s))
    have hsc_cont : ContinuousOn sc (Ioo 0 L) := fun s hs => by
      have hne_s := hnz s hs
      have hn : ContinuousAt (fun t => ‖ψs.eval t‖) s := ψs.eval_continuous.norm.continuousAt
      have hsgn : ContinuousAt (fun t => H1Per.signVec (ψs.eval t)) s := by
        refine ((hn.inv₀ (norm_ne_zero_iff.mpr hne_s)).smul ψs.eval_continuous.continuousAt).congr ?_
        exact (ψs.eval_continuous.continuousAt.eventually_ne hne_s).mono fun t ht => (H1Per.signVec_of_ne_zero ht).symm
      exact (continuousAt_const.inner hsgn).continuousWithinAt
    have hsc_pm : ∀ s ∈ Ioo 0 L, sc s = 1 ∨ sc s = -1 := fun s hs => abs_eq one_pos.le |>.mp (hcoeff s hs).2
    have hconst : ∀ s ∈ Ioo 0 L, sc s = sc (L / 2) := by
      have hmid : L / 2 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
      intro s hs
      have hno0 : ∀ t ∈ Ioo 0 L, sc t ≠ 0 := fun t ht hz => by
        rcases hsc_pm t ht with h | h <;> linarith
      by_contra hne_sc
      have hord : (sc s < 0 ∧ 0 < sc (L / 2)) ∨ (sc (L / 2) < 0 ∧ 0 < sc s) := by
        rcases hsc_pm s hs with h1 | h1 <;> rcases hsc_pm (L / 2) hmid with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_sc
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact absurd (h1.trans h2.symm) hne_sc
      have hsub : Icc (min s (L / 2)) (max s (L / 2)) ⊆ Ioo 0 L :=
        fun x hx => ⟨lt_of_lt_of_le (lt_min hs.1 hmid.1) hx.1, lt_of_le_of_lt hx.2 (max_lt hs.2 hmid.2)⟩
      have hconn := isPreconnected_Icc.image sc (hsc_cont.mono hsub)
      have hs_mem : sc s ∈ sc '' Icc (min s (L / 2)) (max s (L / 2)) :=
        ⟨s, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
      have hm_mem : sc (L / 2) ∈ sc '' Icc (min s (L / 2)) (max s (L / 2)) :=
        ⟨L / 2, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
      have h0_mem : (0 : ℝ) ∈ sc '' Icc (min s (L / 2)) (max s (L / 2)) := by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hconn.Icc_subset hs_mem hm_mem ⟨h1.le, h2.le⟩
        · exact hconn.Icc_subset hm_mem hs_mem ⟨h1.le, h2.le⟩
      obtain ⟨t, ht, htz⟩ := h0_mem
      exact hno0 t (hsub ht) htz
    have hval : ∫ s in (0 : ℝ)..L, H1Per.signVec (ψs.eval s) = (L * sc (L / 2)) • e := by
      rw [intervalIntegral.integral_of_le hL_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have : ∫ s in Ioo 0 L, H1Per.signVec (ψs.eval s) = ∫ _ in Ioo 0 L, (sc (L / 2)) • e :=
        MeasureTheory.setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
          rw [(hcoeff s hs).1]; change sc s • e = _; rw [hconst s hs]
      rw [this, MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le hL_pos.le, sub_zero, smul_smul]
    rw [hmean] at hval
    have hn_val := congrArg norm hval.symm
    have he_n : ‖e‖ = 1 := by
      rw [show e = ‖η‖⁻¹ • η from H1Per.signVec_of_ne_zero hη_ne, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη_ne)]
    rw [norm_zero, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hL_pos,
      (hcoeff (L / 2) ⟨by linarith, by linarith⟩).2, mul_one, he_n, mul_one] at hn_val
    linarith
  have hmem_e : ∀ i : Fin m, ∃ (F : Finset (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m) → ℝ),
      (∀ y ∈ F, y ∈ S) ∧ ∑ y ∈ F, a y • y = EuclideanSpace.single i (1 : ℝ) := by
    intro i
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ Submodule.span ℝ S := by
      change EuclideanSpace.single i (1 : ℝ) ∈ spanS; rw [htop]; trivial
    classical
    rw [Finsupp.mem_span_iff_linearCombination] at hmem
    obtain ⟨l, hl_eq⟩ := hmem
    refine ⟨l.support.image Subtype.val, fun y => if h : y ∈ S then l ⟨y, h⟩ else 0, ?_, ?_⟩
    · intro y hy; obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy; exact z.2
    · rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
      rw [← hl_eq, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only; rw [dif_pos z.2]
  choose Fi ai hFi_mem hFi_sum using hmem_e
  let Fall : Finset (EuclideanSpace ℝ (Fin m)) := Finset.univ.biUnion Fi
  have hS_wit : ∀ y : EuclideanSpace ℝ (Fin m), y ∈ Fall →
      ∃ (cy dy : ℝ) (vy : H1Per m), 0 < cy ∧ cy < dy ∧ dy < L ∧
        (∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), s ∉ Ioo cy dy → vy.eval s = 0) ∧
        ∫ s in cy..dy, dSign (ψs.eval s) (vy.eval s) = y := by
    intro y hy
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hy
    exact hFi_mem i y hi
  choose cy dy vy hcy_pos hcd_y hdy_lt hvy_supp hvy_int using hS_wit
  have hm_ne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hFall_ne : Fall.Nonempty := by
    obtain ⟨i0⟩ := hm_ne
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hF0 : Fi i0 = ∅ := Finset.subset_empty.mp (by rw [← hempty]; exact Finset.subset_biUnion_of_mem Fi (Finset.mem_univ i0))
    have hbad := hFi_sum i0; rw [hF0, Finset.sum_empty] at hbad
    have := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i0) hbad
    simp [EuclideanSpace.single_apply] at this
  set c : ℝ := Fall.inf' hFall_ne (fun y => if h : y ∈ Fall then cy y h else L / 2)
  set d : ℝ := Fall.sup' hFall_ne (fun y => if h : y ∈ Fall then dy y h else L / 2)
  have hc_pos : 0 < c := by
    obtain ⟨y, hy, heq⟩ := Finset.exists_mem_eq_inf' hFall_ne (fun y => if h : y ∈ Fall then cy y h else L / 2)
    change 0 < Fall.inf' _ _; rw [heq, dif_pos hy]; exact hcy_pos y hy
  have hd_lt : d < L := by
    obtain ⟨y, hy, heq⟩ := Finset.exists_mem_eq_sup' hFall_ne (fun y => if h : y ∈ Fall then dy y h else L / 2)
    change Fall.sup' _ _ < L; rw [heq, dif_pos hy]; exact hdy_lt y hy
  have hcd : c < d := by
    obtain ⟨y, hy⟩ := hFall_ne
    have h1 : c ≤ cy y hy := by
      have := Finset.inf'_le (f := fun y => if h : y ∈ Fall then cy y h else L / 2) hy; simpa [hy] using this
    have h2 : dy y hy ≤ d := by
      have := Finset.le_sup' (f := fun y => if h : y ∈ Fall then dy y h else L / 2) hy; simpa [hy] using this
    linarith [hcd_y y hy]
  let mkSum : Finset (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m) → ℝ) → H1Per m :=
    fun F a =>
      { ψ₀ := ∑ y ∈ F, if h : y ∈ Fall then a y • (vy y h).ψ₀ else 0
        g := fun s => ∑ y ∈ F, if h : y ∈ Fall then a y • (vy y h).g s else 0
        hg_per := fun s => Finset.sum_congr rfl fun y _ => by split_ifs with h <;> [simp [(vy y h).hg_per s]; rfl]
        hg_mem := memLp_finset_sum F fun y _ => by
          split_ifs with h
          · exact (vy y h).hg_mem.const_smul (a y)
          · exact memLp_const 0
        hmean := by
          rw [intervalIntegral.integral_finset_sum fun y _ => by
            split_ifs with h
            · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
                (((vy y h).hg_int_Ioc).smul (a y))
            · exact intervalIntegrable_const]
          exact Finset.sum_eq_zero fun y _ => by
            split_ifs with h
            · rw [intervalIntegral.integral_smul, (vy y h).hmean, smul_zero]
            · exact intervalIntegral.integral_zero }
  let w : Fin m → H1Per m := fun i => mkSum (Fi i) (ai i)
  have hw_eval : ∀ i s, (w i).eval s = ∑ y ∈ Fi i, if h : y ∈ Fall then ai i y • (vy y h).eval s else 0 := by
    intro i s
    change (∑ y ∈ Fi i, _) + ∫ t in (0 : ℝ)..s, (∑ y ∈ Fi i, _) = _
    rw [intervalIntegral.integral_finset_sum fun y _ => by
      split_ifs with h
      · exact ((vy y h).hg_int_any 0 s).smul (ai i y)
      · exact intervalIntegrable_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rw [intervalIntegral.integral_smul, ← smul_add]; rfl
    · simp
  refine ⟨w, c, d, hc_pos, hcd, hd_lt, ?_, ?_⟩
  · intro i s hs hnot
    rw [hw_eval]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hyF : y ∈ Fall := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy⟩
    rw [dif_pos hyF]
    have h1 : c ≤ cy y hyF := by
      have := Finset.inf'_le (f := fun y => if h : y ∈ Fall then cy y h else L / 2) hyF; simpa [hyF] using this
    have h2 : dy y hyF ≤ d := by
      have := Finset.le_sup' (f := fun y => if h : y ∈ Fall then dy y h else L / 2) hyF; simpa [hyF] using this
    rw [hvy_supp y hyF s hs (fun hin => hnot ⟨lt_of_le_of_lt h1 hin.1, lt_of_lt_of_le hin.2 h2⟩), smul_zero]
  · intro i
    have hlin : ∀ s, dSign (ψs.eval s) ((w i).eval s) =
        ∑ y ∈ Fi i, if h : y ∈ Fall then ai i y • dSign (ψs.eval s) ((vy y h).eval s) else 0 := fun s => by
      rw [hw_eval]
      have hd_add : ∀ (F : Finset (EuclideanSpace ℝ (Fin m))) (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
          dSign (ψs.eval s) (∑ y ∈ F, f y) = ∑ y ∈ F, dSign (ψs.eval s) (f y) := by
        intro F f; classical
        induction F using Finset.induction_on with
        | empty => simp [dSign]
        | @insert x F hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
          ext j; simp only [dSign, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right]; ring
      rw [hd_add]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with h
      · ext j
        simp only [dSign, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]
        ring
      · simp [dSign]
    simp_rw [hlin]
    have hds_cont : ∀ y (hy : y ∈ Fall), ContinuousOn (fun s => dSign (ψs.eval s) ((vy y hy).eval s)) (Icc c d) :=
      fun y hy s hs => (continuousAt_dSign ψs.eval_continuous.continuousAt (vy y hy).eval_continuous.continuousAt
        (hnz s ⟨lt_of_lt_of_le hc_pos hs.1, lt_of_le_of_lt hs.2 hd_lt⟩)).continuousWithinAt
    rw [intervalIntegral.integral_finset_sum fun y _ => by
      split_ifs with h
      · exact ((hds_cont y h).const_smul (ai i y)).intervalIntegrable_of_Icc hcd.le
      · exact intervalIntegrable_const]
    rw [← hFi_sum i]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyF : y ∈ Fall := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy⟩
    simp only [dif_pos hyF]; rw [intervalIntegral.integral_smul]
    congr 1
    have h1 : c ≤ cy y hyF := by
      have := Finset.inf'_le (f := fun y => if h : y ∈ Fall then cy y h else L / 2) hyF; simpa [hyF] using this
    have h2 : dy y hyF ≤ d := by
      have := Finset.le_sup' (f := fun y => if h : y ∈ Fall then dy y h else L / 2) hyF; simpa [hyF] using this
    refine Eq.trans ?_ (hvy_int y hyF)
    have hi : ∀ u v, c ≤ u → u ≤ v → v ≤ d →
        IntervalIntegrable (fun s => dSign (ψs.eval s) ((vy y hyF).eval s)) volume u v := fun u v hu huv hv =>
      ((hds_cont y hyF).mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi c (cy y hyF) le_rfl h1 ((hcd_y y hyF).le.trans h2))
          (hi (cy y hyF) d h1 ((hcd_y y hyF).le.trans h2) le_rfl),
        ← intervalIntegral.integral_add_adjacent_intervals (hi (cy y hyF) (dy y hyF) h1 (hcd_y y hyF).le h2)
          (hi (dy y hyF) d (h1.trans (hcd_y y hyF).le) h2 le_rfl)]
    have hL0 : ∫ s in c..cy y hyF, dSign (ψs.eval s) ((vy y hyF).eval s) = 0 := by
      have : ∫ s in c..cy y hyF, dSign (ψs.eval s) ((vy y hyF).eval s) = ∫ _ in c..cy y hyF, (0 : EuclideanSpace ℝ (Fin m)) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [uIcc_of_le h1] at hs
          rw [hvy_supp y hyF s ⟨hc_pos.le.trans hs.1, (hs.2.trans ((hcd_y y hyF).le.trans (hdy_lt y hyF).le)).trans hL_le⟩
            (fun h => not_lt_of_ge hs.2 h.1)]; simp [dSign]
      rw [this, intervalIntegral.integral_zero]
    have hR0 : ∫ s in dy y hyF..d, dSign (ψs.eval s) ((vy y hyF).eval s) = 0 := by
      have : ∫ s in dy y hyF..d, dSign (ψs.eval s) ((vy y hyF).eval s) = ∫ _ in dy y hyF..d, (0 : EuclideanSpace ℝ (Fin m)) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [uIcc_of_le h2] at hs
          rw [hvy_supp y hyF s ⟨(hc_pos.le.trans (h1.trans (hcd_y y hyF).le)).trans hs.1, (hs.2.trans hd_lt.le).trans hL_le⟩
            (fun h => not_lt_of_ge hs.1 h.2)]; simp [dSign]
      rw [this, intervalIntegral.integral_zero]
    rw [hL0, hR0, zero_add, add_zero]
end LagrangeMult
section MultiplierRegularity
set_option maxHeartbeats 800000 in
lemma banach_multiplier_step {m : ℕ} {c d : ℝ} (hc0 : 0 ≤ c) (hcd : c < d) (hd2 : d ≤ 2 * Real.pi)
    {ψs : H1Per m} (hadm : ψs.Admissible)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    (hnz : ∀ s ∈ Icc c d, ψs.eval s ≠ 0)
    (w : Fin m → H1Per m)
    (hw_supp : ∀ i, ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), s ∉ Ioo c d → (w i).eval s = 0)
    (hw_int : ∀ i, ∫ s in c..d, dSign (ψs.eval s) ((w i).eval s) = EuclideanSpace.single i (1 : ℝ))
    (v₀ : H1Per m)
    (hv₀_supp : ∀ s ∈ Ioo (0 : ℝ) (2 * Real.pi), s ∉ Ioo c d → v₀.eval s = 0) :
    let lam := ψs.energy
    let L2 := fun v : H1Per m =>
      (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.g s) (v.g s)) -
      lam * (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.eval s) (v.eval s))
    let μ : EuclideanSpace ℝ (Fin m) := ∑ i : Fin m, L2 (w i) • EuclideanSpace.single i (1 : ℝ)
    L2 v₀ = inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v₀.eval s)) := by
  intro lam L2 μ
  have h2pi := Real.two_pi_pos
  have hdc_pos : 0 < d - c := sub_pos.mpr hcd
  obtain ⟨tm, htm, htm_min⟩ := isCompact_Icc.exists_isMinOn ⟨c, le_rfl, hcd.le⟩ ψs.eval_continuous.norm.continuousOn
  set r : ℝ := ‖ψs.eval tm‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (hnz tm htm)
  have hr_lb : ∀ s ∈ Icc c d, r ≤ ‖ψs.eval s‖ := fun s hs => htm_min hs
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn v₀.eval_continuous.continuousOn
  have hMi_ex : ∀ i : Fin m, ∃ Mi : ℝ, ∀ s ∈ Icc c d, ‖(w i).eval s‖ ≤ Mi := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn (w i).eval_continuous.continuousOn
  choose Mi hMi using hMi_ex
  set M : ℝ := max (max M0 0) (∑ i : Fin m, max (Mi i) 0) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin m, max (Mi i) 0 := Finset.sum_nonneg fun i _ => le_max_right _ _
    dsimp only [M]; linarith [le_max_right M0 0, le_max_left (max M0 0) (∑ i : Fin m, max (Mi i) 0)]
  have hv0_bd : ∀ s ∈ Icc c d, ‖v₀.eval s‖ ≤ M := fun s hs => by
    have h1 := (hM0 s hs).trans (le_max_left M0 0)
    exact h1.trans ((le_max_left _ _).trans (by linarith))
  have hsum_w_bd : ∀ (α : EuclideanSpace ℝ (Fin m)) (s : ℝ), s ∈ Icc c d →
      ‖∑ i : Fin m, α i • (w i).eval s‖ ≤ M * ‖α‖ := fun α s hs => by
    calc ‖∑ i : Fin m, α i • (w i).eval s‖
        ≤ ∑ i : Fin m, |α i| * ‖(w i).eval s‖ := (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ => by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ∑ i : Fin m, ‖α‖ * max (Mi i) 0 := Finset.sum_le_sum fun i _ =>
            mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le α i)
              ((hMi i s hs).trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg _)
      _ = (∑ i : Fin m, max (Mi i) 0) * ‖α‖ := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ M * ‖α‖ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by linarith)) (norm_nonneg _)
  let mkPert : ℝ → EuclideanSpace ℝ (Fin m) → H1Per m := fun t α =>
    { ψ₀ := ψs.ψ₀ + t • v₀.ψ₀ + ∑ i : Fin m, α i • (w i).ψ₀
      g := fun s => ψs.g s + t • v₀.g s + ∑ i : Fin m, α i • (w i).g s
      hg_per := fun s => by simp [ψs.hg_per s, v₀.hg_per s, fun i => (w i).hg_per s]
      hg_mem := (ψs.hg_mem.add (v₀.hg_mem.const_smul t)).add
        (memLp_finset_sum Finset.univ fun i _ => (w i).hg_mem.const_smul (α i))
      hmean := by
        have hi1 : IntervalIntegrable ψs.g volume 0 (2 * Real.pi) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ψs.hg_int_Ioc
        have hi2 : IntervalIntegrable (fun x => t • v₀.g x) volume 0 (2 * Real.pi) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (v₀.hg_int_Ioc.smul t)
        have hi12 : IntervalIntegrable (fun x => ψs.g x + t • v₀.g x) volume 0 (2 * Real.pi) := hi1.add hi2
        have hi_sum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
            IntervalIntegrable (fun s => α i • (w i).g s) volume 0 (2 * Real.pi) := fun i _ =>
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((w i).hg_int_Ioc.smul (α i))
        have hi3 : IntervalIntegrable (fun s => ∑ i : Fin m, α i • (w i).g s) volume 0 (2 * Real.pi) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
            (integrable_finset_sum Finset.univ fun i _ => (w i).hg_int_Ioc.smul (α i))
        change ∫ x in (0 : ℝ)..2 * Real.pi, ((ψs.g x + t • v₀.g x) + ∑ i : Fin m, α i • (w i).g x) = 0
        rw [intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
          ψs.hmean, intervalIntegral.integral_smul, v₀.hmean, smul_zero, add_zero, zero_add,
          intervalIntegral.integral_finset_sum hi_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [intervalIntegral.integral_smul, (w i).hmean, smul_zero] }
  have hpert_eval : ∀ t α s, (mkPert t α).eval s =
      ψs.eval s + t • v₀.eval s + ∑ i : Fin m, α i • (w i).eval s := by
    intro t α s
    change (ψs.ψ₀ + t • v₀.ψ₀ + ∑ i, α i • (w i).ψ₀) +
      ∫ x in (0 : ℝ)..s, ((ψs.g x + t • v₀.g x) + ∑ i, α i • (w i).g x) = _
    have hi1 : IntervalIntegrable ψs.g volume 0 s := ψs.hg_int_any 0 s
    have hi2 : IntervalIntegrable (fun x => t • v₀.g x) volume 0 s := (v₀.hg_int_any 0 s).smul t
    have hi12 : IntervalIntegrable (fun x => ψs.g x + t • v₀.g x) volume 0 s := hi1.add hi2
    have hi_sum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        IntervalIntegrable (fun x => α i • (w i).g x) volume 0 s := fun i _ => ((w i).hg_int_any 0 s).smul (α i)
    have hi3 : IntervalIntegrable (fun x => ∑ i : Fin m, α i • (w i).g x) volume 0 s := by
      have h := IntervalIntegrable.sum Finset.univ (f := fun i x => α i • (w i).g x) hi_sum
      have hfn : (∑ i : Fin m, fun x => α i • (w i).g x) = fun x => ∑ i : Fin m, α i • (w i).g x := by
        funext x; simp
      rwa [hfn] at h
    rw [intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_smul, intervalIntegral.integral_finset_sum hi_sum]
    simp_rw [intervalIntegral.integral_smul]
    simp only [H1Per.eval, smul_add, Finset.sum_add_distrib]
    abel
  let Φ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun t α =>
    ∫ s in c..d, (H1Per.signVec ((mkPert t α).eval s) - H1Per.signVec (ψs.eval s))
  set Tv₀ : EuclideanSpace ℝ (Fin m) := ∫ s in c..d, dSign (ψs.eval s) (v₀.eval s)
  set K_lip : ℝ := (d - c) * (6 / (r / 2) ^ 2) * (2 * M) * M
  have hK_nn : 0 ≤ K_lip := by positivity
  set rad : ℝ := min (r / (4 * M)) (1 / (2 * (K_lip + 1)))
  have hrad_pos : 0 < rad := lt_min (by positivity) (by positivity)
  have hpert_lb : ∀ t α, |t| ≤ rad → ‖α‖ ≤ rad → ∀ s ∈ Icc c d, r / 2 ≤ ‖(mkPert t α).eval s‖ := by
    intro t α ht hα s hs
    have hpert : ‖t • v₀.eval s + ∑ i : Fin m, α i • (w i).eval s‖ ≤ r / 2 := by
      have h1 : ‖t • v₀.eval s‖ ≤ rad * M := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul ht (hv0_bd s hs) (norm_nonneg _) hrad_pos.le
      have h2 : ‖∑ i : Fin m, α i • (w i).eval s‖ ≤ rad * M :=
        (hsum_w_bd α s hs).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hα hM_pos.le)
      have hradM : rad * M ≤ r / 4 := by
        calc rad * M ≤ (r / (4 * M)) * M := mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le
          _ = r / 4 := by field_simp [hM_pos.ne']
      exact (norm_add_le _ _).trans (by linarith)
    rw [hpert_eval, add_assoc]
    have := norm_sub_norm_le (ψs.eval s) (-(t • v₀.eval s + ∑ i : Fin m, α i • (w i).eval s))
    rw [sub_neg_eq_add, norm_neg] at this
    linarith [hr_lb s hs]
  have hds_cont_sum : ∀ (h : H1Per m), ContinuousOn (fun s => dSign (ψs.eval s) (h.eval s)) (Icc c d) :=
    fun h s hs => (continuousAt_dSign ψs.eval_continuous.continuousAt h.eval_continuous.continuousAt (hnz s hs)).continuousWithinAt
  have hΦ_diff : ∀ t α α', |t| ≤ rad → ‖α‖ ≤ rad → ‖α'‖ ≤ rad →
      ‖(Φ t α' - Φ t α) - (α' - α)‖ ≤ (1 / 2) * ‖α' - α‖ := by
    intro t α α' ht hα hα'
    let D : ℝ → EuclideanSpace ℝ (Fin m) := fun s => ∑ i : Fin m, (α' i - α i) • (w i).eval s
    have hD_bd : ∀ s ∈ Icc c d, ‖D s‖ ≤ M * ‖α' - α‖ := fun s hs => by
      have : D s = ∑ i : Fin m, (α' - α) i • (w i).eval s := by ext j; simp [D]
      rw [this]; exact hsum_w_bd (α' - α) s hs
    have hα_lin : ∫ s in c..d, dSign (ψs.eval s) (D s) = α' - α := by
      have hlin : ∀ s, dSign (ψs.eval s) (D s) = ∑ i : Fin m, (α' i - α i) • dSign (ψs.eval s) ((w i).eval s) := by
        intro s
        have hadd : ∀ (F : Finset (Fin m)) (f : Fin m → EuclideanSpace ℝ (Fin m)),
            dSign (ψs.eval s) (∑ i ∈ F, f i) = ∑ i ∈ F, dSign (ψs.eval s) (f i) := by
          intro F f; classical
          induction F using Finset.induction_on with
          | empty => simp [dSign]
          | @insert x F hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
            ext j; simp only [dSign, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right]; ring
        rw [hadd]; refine Finset.sum_congr rfl fun i _ => ?_
        ext j; simp only [dSign, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]; ring
      simp_rw [hlin]
      have hsum_int : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          IntervalIntegrable (fun s => (α' i - α i) • dSign (ψs.eval s) ((w i).eval s)) volume c d := fun i _ =>
        ((hds_cont_sum (w i)).const_smul (α' i - α i)).intervalIntegrable_of_Icc hcd.le
      rw [intervalIntegral.integral_finset_sum hsum_int]
      ext j
      simp_rw [intervalIntegral.integral_smul, hw_int]
      simp [Pi.single_apply]
    have hpt : ∀ s ∈ Icc c d,
        ‖(H1Per.signVec ((mkPert t α').eval s) - H1Per.signVec ((mkPert t α).eval s)) -
          dSign (ψs.eval s) (D s)‖ ≤ (6 / (r / 2) ^ 2) * (2 * M * rad) * (M * ‖α' - α‖) := by
      intro s hs
      have hseg : ∀ u ∈ Icc (0 : ℝ) 1, r / 2 ≤ ‖(mkPert t (α + u • (α' - α))).eval s‖ := fun u hu => by
        have hnorm_u : ‖α + u • (α' - α)‖ ≤ rad := by
          have : α + u • (α' - α) = (1 - u) • α + u • α' := by rw [sub_smul, one_smul, smul_sub]; abel
          rw [this]
          calc ‖(1 - u) • α + u • α'‖ ≤ (1 - u) * ‖α‖ + u * ‖α'‖ :=
                (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu.2), Real.norm_of_nonneg hu.1])
            _ ≤ (1 - u) * rad + u * rad := add_le_add (mul_le_mul_of_nonneg_left hα (sub_nonneg.mpr hu.2)) (mul_le_mul_of_nonneg_left hα' hu.1)
            _ = rad := by ring
        exact hpert_lb t _ ht hnorm_u s hs
      have hdiff_eq : (mkPert t α').eval s - (mkPert t α).eval s = D s := by
        rw [hpert_eval, hpert_eval]
        have : ∑ i : Fin m, α' i • (w i).eval s - ∑ i : Fin m, α i • (w i).eval s = D s := by
          dsimp only [D]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
        rw [← this]; abel
      have hseg_eq : ∀ u : ℝ, (mkPert t (α + u • (α' - α))).eval s = (mkPert t α).eval s + u • D s := fun u => by
        rw [hpert_eval, hpert_eval]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib, D,
          mul_smul, Finset.smul_sum]; abel
      have hcont_u : ContinuousOn (fun u : ℝ => dSign ((mkPert t α).eval s + u • D s) (D s)) (Icc 0 1) := by
        intro u hu
        have hne_u : (mkPert t α).eval s + u • D s ≠ 0 := by
          rw [← hseg_eq u]; exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hseg u hu))
        exact (continuousAt_dSign (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
          continuousAt_const hne_u).continuousWithinAt
      have hftc : H1Per.signVec ((mkPert t α').eval s) - H1Per.signVec ((mkPert t α).eval s) =
          ∫ u in (0 : ℝ)..1, dSign ((mkPert t α).eval s + u • D s) (D s) := by
        have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun x : ℝ => H1Per.signVec ((mkPert t α).eval s + x • D s))
              (dSign ((mkPert t α).eval s + u • D s) (D s)) u := fun u hu => by
          rw [uIcc_of_le zero_le_one] at hu
          have hne : (mkPert t α).eval s + u • D s ≠ 0 := by
            rw [← hseg_eq u]; exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hseg u hu))
          have h0 : HasDerivAt (fun x : ℝ => H1Per.signVec ((mkPert t α).eval s + u • D s + x • D s))
              (dSign ((mkPert t α).eval s + u • D s) (D s)) ((fun x : ℝ => x - u) u) := by
            simpa [sub_self] using hasDerivAt_signVec (v := (mkPert t α).eval s + u • D s) (w := D s) hne
          have hcomp := HasDerivAt.scomp (𝕜 := ℝ) (h := fun x : ℝ => x - u) u h0
            (by simpa using (hasDerivAt_id u).sub_const u)
          have heq : (fun x : ℝ => H1Per.signVec ((mkPert t α).eval s + u • D s + (x - u) • D s)) =
              fun x => H1Per.signVec ((mkPert t α).eval s + x • D s) := by
            funext x; congr 1; rw [sub_smul]; abel
          simpa [Function.comp_def, heq, one_smul] using hcomp
        have hcont_u : ContinuousOn (fun u : ℝ => dSign ((mkPert t α).eval s + u • D s) (D s)) (Icc 0 1) := by
          intro u hu
          refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
          set C := 6 / (r / 2) ^ 2 * ‖D s‖ * ‖D s‖ + 1
          refine ⟨ε / C, div_pos hε (by positivity), fun x hx hxd => ?_⟩
          have hx_lb : r / 2 ≤ ‖(mkPert t α).eval s + x • D s‖ := by rw [← hseg_eq x]; exact hseg x hx
          have hu_lb : r / 2 ≤ ‖(mkPert t α).eval s + u • D s‖ := by rw [← hseg_eq u]; exact hseg u hu
          have hstep := norm_dSign_sub_le (r := r / 2) (by linarith) hx_lb hu_lb (w := D s)
          have heq : (mkPert t α).eval s + x • D s - ((mkPert t α).eval s + u • D s) = (x - u) • D s := by
            rw [sub_smul]; abel
          rw [heq, norm_smul, Real.norm_eq_abs] at hstep
          rw [dist_eq_norm]; rw [Real.dist_eq] at hxd
          calc _ ≤ (6 / (r / 2) ^ 2 * ‖D s‖ * ‖D s‖) * |x - u| := by linarith only [hstep]
            _ ≤ C * |x - u| := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (abs_nonneg _)
            _ < C * (ε / C) := mul_lt_mul_of_pos_left hxd (by positivity)
            _ = ε := mul_div_cancel₀ ε (by positivity)
        have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (hcont_u.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
        simp only [one_smul, zero_smul, add_zero] at hf
        rw [← hdiff_eq, add_sub_cancel] at *
        exact hf.symm
      rw [hftc, show dSign (ψs.eval s) (D s) = ∫ _ in (0 : ℝ)..1, dSign (ψs.eval s) (D s) by simp,
        ← intervalIntegral.integral_sub]
      · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (6 / (r / 2) ^ 2) * (2 * M * rad) * (M * ‖α' - α‖)) fun u hu => ?_).trans (by simp)
        rw [uIoc_of_le zero_le_one] at hu
        have hu_lb : r / 2 ≤ ‖(mkPert t α).eval s + u • D s‖ := by rw [← hseg_eq u]; exact hseg u ⟨hu.1.le, hu.2⟩
        have hψ_lb : r / 2 ≤ ‖ψs.eval s‖ := by linarith [hr_lb s hs, hr_pos]
        have hstep := norm_dSign_sub_le (r := r / 2) (by linarith) hu_lb hψ_lb (w := D s)
        have hdist_u : ‖(mkPert t α).eval s + u • D s - ψs.eval s‖ ≤ 2 * M * rad := by
          rw [← hseg_eq u, hpert_eval, add_assoc, add_sub_cancel_left]
          have hnorm_u : ‖α + u • (α' - α)‖ ≤ rad := by
            have : α + u • (α' - α) = (1 - u) • α + u • α' := by rw [sub_smul, one_smul, smul_sub]; abel
            rw [this]
            exact (norm_add_le _ _).trans (by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu.2), Real.norm_of_nonneg hu.1.le]
              have ha1 := mul_le_mul_of_nonneg_left hα (sub_nonneg.mpr hu.2)
              have ha2 := mul_le_mul_of_nonneg_left hα' hu.1.le
              linarith only [ha1, ha2])
          have h1 : ‖t • v₀.eval s‖ ≤ M * rad := by
            rw [norm_smul, Real.norm_eq_abs, mul_comm]; exact mul_le_mul (hv0_bd s hs) ht (abs_nonneg _) hM_pos.le
          have h2 : ‖∑ i : Fin m, (α + u • (α' - α)) i • (w i).eval s‖ ≤ M * rad :=
            (hsum_w_bd _ s hs).trans (mul_le_mul_of_nonneg_left hnorm_u hM_pos.le)
          exact (norm_add_le _ _).trans (by linarith)
        exact hstep.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdist_u (by positivity)) (hD_bd s hs) (norm_nonneg _) (by positivity))
      · exact (hcont_u.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      · exact intervalIntegrable_const
    have hnb : ‖(Φ t α' - Φ t α) - (α' - α)‖ ≤ K_lip * rad * ‖α' - α‖ := by
      conv_lhs => rw [← hα_lin]
      have hsc_c : ∀ β, ‖β‖ ≤ rad → ContinuousOn (fun s => H1Per.signVec ((mkPert t β).eval s) - H1Per.signVec (ψs.eval s)) (Icc c d) := fun β hβ s hs => by
        have hne : (mkPert t β).eval s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb t β ht hβ s hs))
        exact ((continuousAt_signVec (mkPert t β).eval_continuous.continuousAt hne).sub
          (continuousAt_signVec ψs.eval_continuous.continuousAt (hnz s hs))).continuousWithinAt
      have hsc_diff : ContinuousOn (fun s => H1Per.signVec ((mkPert t α').eval s) - H1Per.signVec ((mkPert t α).eval s)) (Icc c d) :=
        fun s hs =>
          ((continuousAt_signVec (mkPert t α').eval_continuous.continuousAt
              (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb t α' ht hα' s hs)))).sub
           (continuousAt_signVec (mkPert t α).eval_continuous.continuousAt
              (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb t α ht hα s hs))))).continuousWithinAt
      have hiD : ContinuousOn (fun s => dSign (ψs.eval s) (D s)) (Icc c d) := fun s hs =>
        (continuousAt_dSign ψs.eval_continuous.continuousAt
          (continuous_finset_sum Finset.univ fun i _ => (w i).eval_continuous.const_smul (α' i - α i)).continuousAt
          (hnz s hs)).continuousWithinAt
      rw [show Φ t α' - Φ t α = ∫ s in c..d, (H1Per.signVec ((mkPert t α').eval s) - H1Per.signVec ((mkPert t α).eval s)) by
        dsimp only [Φ]; rw [← intervalIntegral.integral_sub ((hsc_c α' hα').intervalIntegrable_of_Icc hcd.le)
          ((hsc_c α hα).intervalIntegrable_of_Icc hcd.le)]
        exact intervalIntegral.integral_congr fun s _ => by abel,
        ← intervalIntegral.integral_sub (hsc_diff.intervalIntegrable_of_Icc hcd.le) (hiD.intervalIntegrable_of_Icc hcd.le)]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
        (C := (6 / (r / 2) ^ 2) * (2 * M * rad) * (M * ‖α' - α‖)) (fun s hs => by
          rw [uIoc_of_le hcd.le] at hs; exact hpt s ⟨hs.1.le, hs.2⟩)
      rw [abs_of_pos hdc_pos] at hbd
      calc _ ≤ _ := hbd
        _ = K_lip * rad * ‖α' - α‖ := by dsimp only [K_lip]; ring
    have hKrad : K_lip * rad ≤ 1 / 2 := by
      calc K_lip * rad ≤ K_lip * (1 / (2 * (K_lip + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK_nn
        _ ≤ (K_lip + 1) * (1 / (2 * (K_lip + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 1 / 2 := by field_simp [(by positivity : (0 : ℝ) < K_lip + 1).ne']
    exact hnb.trans (mul_le_mul_of_nonneg_right hKrad (norm_nonneg _))
  set δt : ℝ := min rad (rad / (2 * ((d - c) * (2 / (r / 2) * M) + 1)))
  have hδt_pos : 0 < δt := by positivity
  have hΦ_t0 : ∀ t, |t| ≤ rad → ‖Φ t 0‖ ≤ (d - c) * (2 / (r / 2) * M) * |t| := fun t ht => by
    dsimp only [Φ]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
      (C := 2 / (r / 2) * M * |t|) (fun s hs => by
        rw [uIoc_of_le hcd.le] at hs
        have hsI : s ∈ Icc c d := ⟨hs.1.le, hs.2⟩
        have hstep := norm_signVec_sub_le (r := r / 2) (v := ψs.eval s) (by linarith only [hr_pos])
          (hpert_lb t 0 ht (by simp [hrad_pos.le]) s hsI) (by linarith only [hr_lb s hsI, hr_pos])
        simp only [hpert_eval, PiLp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs] at hstep ⊢
        exact hstep.trans (by
          calc 2 / (r / 2) * (|t| * ‖v₀.eval s‖) ≤ 2 / (r / 2) * (|t| * M) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv0_bd s hsI) (abs_nonneg _)) (by positivity)
            _ = 2 / (r / 2) * M * |t| := by ring))
    rw [abs_of_pos hdc_pos] at hbd
    simpa [hpert_eval] using hbd.trans_eq (by ring)
  have hex_α : ∀ t, |t| ≤ δt → ∃ α : EuclideanSpace ℝ (Fin m), ‖α‖ ≤ rad ∧ Φ t α = 0 := by
    intro t ht
    have ht_rad : |t| ≤ rad := ht.trans (min_le_left _ _)
    let G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun α => α - Φ t α
    have hmaps : Set.MapsTo G (Metric.closedBall 0 rad) (Metric.closedBall 0 rad) := by
      intro α hα
      rw [Metric.mem_closedBall, dist_zero_right] at hα ⊢
      have h1 : ‖G α - G 0‖ ≤ (1 / 2) * ‖α‖ := by
        have := hΦ_diff t 0 α ht_rad (by simp [hrad_pos.le]) hα
        have heq : (Φ t α - Φ t 0) - (α - 0) = -(G α - G 0) := by dsimp only [G]; abel
        rw [heq, norm_neg, sub_zero] at this; exact this
      have h2 : ‖G 0‖ ≤ rad / 2 := by
        dsimp only [G]; rw [zero_sub, norm_neg]
        calc ‖Φ t 0‖ ≤ (d - c) * (2 / (r / 2) * M) * |t| := hΦ_t0 t ht_rad
          _ ≤ ((d - c) * (2 / (r / 2) * M) + 1) * (rad / (2 * ((d - c) * (2 / (r / 2) * M) + 1))) :=
              mul_le_mul (by linarith) (ht.trans (min_le_right _ _)) (abs_nonneg _) (by positivity)
          _ = rad / 2 := by field_simp [(by positivity : (0 : ℝ) < (d - c) * (2 / (r / 2) * M) + 1).ne']
      calc ‖G α‖ = ‖(G α - G 0) + G 0‖ := by abel_nf
        _ ≤ ‖G α - G 0‖ + ‖G 0‖ := norm_add_le _ _
        _ ≤ (1 / 2) * rad + rad / 2 := add_le_add (h1.trans (mul_le_mul_of_nonneg_left hα (by norm_num))) h2
        _ = rad := by ring
    have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict G _ _) := by
      refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun ⟨α, hα⟩ ⟨α', hα'⟩ => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hα hα'
      have := hΦ_diff t α α' ht_rad hα hα'
      have heq : (Φ t α' - Φ t α) - (α' - α) = -(G α' - G α) := by dsimp only [G]; abel
      rw [heq, norm_neg] at this
      show dist (G α) (G α') ≤ ((1 / 2 : NNReal) : ℝ) * dist α α'
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (G α), norm_sub_rev α]
      exact this
    obtain ⟨α, hα, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
      (Metric.isClosed_closedBall.isComplete) hmaps hcontr (x := 0) (by simp [Metric.mem_closedBall, hrad_pos.le])
      (by rw [edist_dist]; exact ENNReal.ofReal_ne_top)
    refine ⟨α, by rwa [Metric.mem_closedBall, dist_zero_right] at hα, ?_⟩
    exact sub_eq_self.mp hfix
  have hineq : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      0 ≤ sgn * (L2 v₀ - inner ℝ μ Tv₀) := by
    intro sgn hsgn
    have hdir : ∀ t : ℝ, 0 < t → t ≤ δt →
        ∃ α : EuclideanSpace ℝ (Fin m), ‖α‖ ≤ rad ∧ Φ (sgn * t) α = 0 := fun t ht htl =>
      hex_α (sgn * t) (by rwa [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos ht])
    choose αf hαf_bd hαf_zero using fun n : ℕ =>
      hdir (min δt (1 / ((n : ℝ) + 1))) (lt_min hδt_pos (by positivity)) (min_le_left _ _)
    let tn : ℕ → ℝ := fun n => min δt (1 / ((n : ℝ) + 1))
    have htn_pos : ∀ n, 0 < tn n := fun n => lt_min hδt_pos (by positivity)
    have htn_lim : Tendsto tn atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
        (fun n => (htn_pos n).le) (fun n => min_le_right _ _)
    set K0 : ℝ := (d - c) * (2 / (r / 2) * M)
    have hK0_nn : 0 ≤ K0 := by positivity
    have hα_O : ∀ n, ‖αf n‖ ≤ 2 * K0 * tn n := fun n => by
      have ht_rad : |sgn * tn n| ≤ rad := by
        rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
        exact (min_le_left _ _).trans (min_le_left _ _)
      have h1 := hΦ_diff (sgn * tn n) 0 (αf n) ht_rad (by simp [hrad_pos.le]) (hαf_bd n)
      rw [hαf_zero n, zero_sub, sub_zero] at h1
      have h2 := hΦ_t0 (sgn * tn n) ht_rad
      rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)] at h2
      have htri : ‖αf n‖ ≤ ‖-Φ (sgn * tn n) 0 - αf n‖ + ‖Φ (sgn * tn n) 0‖ := by
        have := norm_sub_le (-Φ (sgn * tn n) 0 - αf n) (-Φ (sgn * tn n) 0)
        have heq : (-Φ (sgn * tn n) 0 - αf n) - (-Φ (sgn * tn n) 0) = -αf n := by abel
        rw [heq, norm_neg, norm_neg] at this; exact this
      linarith
    set Ctay : ℝ := (d - c) * (12 / r ^ 2) * (M * (1 + 2 * K0)) ^ 2
    have hα_tay : ∀ n, ‖αf n + (sgn * tn n) • Tv₀‖ ≤ Ctay * (tn n) ^ 2 := fun n => by
      have ht_rad : |sgn * tn n| ≤ rad := by
        rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
        exact (min_le_left _ _).trans (min_le_left _ _)
      let hn_vec : ℝ → EuclideanSpace ℝ (Fin m) := fun s =>
        (sgn * tn n) • v₀.eval s + ∑ i : Fin m, (αf n i) • (w i).eval s
      have hhn_bd : ∀ s ∈ Icc c d, ‖hn_vec s‖ ≤ M * (1 + 2 * K0) * tn n := fun s hs => by
        have h1 : ‖(sgn * tn n) • v₀.eval s‖ ≤ M * tn n := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul,
            show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n), mul_comm]
          exact mul_le_mul_of_nonneg_right (hv0_bd s hs) (htn_pos n).le
        have h2 : ‖∑ i : Fin m, (αf n i) • (w i).eval s‖ ≤ M * (2 * K0 * tn n) :=
          (hsum_w_bd (αf n) s hs).trans (mul_le_mul_of_nonneg_left (hα_O n) hM_pos.le)
        exact (norm_add_le _ _).trans (by linarith)
      have hhn_half : ∀ s ∈ Icc c d, ‖hn_vec s‖ ≤ r / 2 := fun s hs => by
        have h1 : ‖(sgn * tn n) • v₀.eval s‖ ≤ rad * M := by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul ht_rad (hv0_bd s hs) (norm_nonneg _) hrad_pos.le
        have h2 : ‖∑ i : Fin m, (αf n i) • (w i).eval s‖ ≤ rad * M :=
          (hsum_w_bd (αf n) s hs).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hαf_bd n) hM_pos.le)
        have hradM : rad * M ≤ r / 4 := by
          calc rad * M ≤ (r / (4 * M)) * M := mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le
            _ = r / 4 := by field_simp [hM_pos.ne']
        exact (norm_add_le _ _).trans (by linarith)
      have hlin_int : ∫ s in c..d, dSign (ψs.eval s) (hn_vec s) = (sgn * tn n) • Tv₀ + αf n := by
        have hpt_l : ∀ s, dSign (ψs.eval s) (hn_vec s) =
            (sgn * tn n) • dSign (ψs.eval s) (v₀.eval s) + ∑ i : Fin m, (αf n i) • dSign (ψs.eval s) ((w i).eval s) := fun s => by
          have hd_add : ∀ (x y : EuclideanSpace ℝ (Fin m)), dSign (ψs.eval s) (x + y) = dSign (ψs.eval s) x + dSign (ψs.eval s) y := fun x y => by
            ext j; simp only [dSign, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right]; ring
          have hd_smul : ∀ (a : ℝ) (x : EuclideanSpace ℝ (Fin m)), dSign (ψs.eval s) (a • x) = a • dSign (ψs.eval s) x := fun a x => by
            ext j; simp only [dSign, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]; ring
          have hd_sum : ∀ (F : Finset (Fin m)) (f : Fin m → EuclideanSpace ℝ (Fin m)),
              dSign (ψs.eval s) (∑ i ∈ F, f i) = ∑ i ∈ F, dSign (ψs.eval s) (f i) := fun F f => by
            classical
            induction F using Finset.induction_on with
            | empty => simp [dSign]
            | @insert x F hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hd_add, ih]
          dsimp only [hn_vec]; rw [hd_add, hd_smul, hd_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => hd_smul _ _
        simp_rw [hpt_l]
        have hsum_i : ∀ i ∈ (Finset.univ : Finset (Fin m)),
            IntervalIntegrable (fun s => αf n i • dSign (ψs.eval s) ((w i).eval s)) volume c d := fun i _ =>
          ((hds_cont_sum (w i)).const_smul (αf n i)).intervalIntegrable_of_Icc hcd.le
        have hsum_tot : IntervalIntegrable (fun s => ∑ i : Fin m, αf n i • dSign (ψs.eval s) ((w i).eval s)) volume c d := by
          have h := IntervalIntegrable.sum Finset.univ hsum_i
          have hfn : (∑ i : Fin m, fun s => αf n i • dSign (ψs.eval s) ((w i).eval s)) =
              fun s => ∑ i : Fin m, αf n i • dSign (ψs.eval s) ((w i).eval s) := by funext s; simp
          rwa [hfn] at h
        have hv0_i : IntervalIntegrable (fun s => (sgn * tn n) • dSign (ψs.eval s) (v₀.eval s)) volume c d :=
          ((hds_cont_sum v₀).const_smul (sgn * tn n)).intervalIntegrable_of_Icc hcd.le
        rw [intervalIntegral.integral_add hv0_i hsum_tot,
          intervalIntegral.integral_smul, intervalIntegral.integral_finset_sum hsum_i]
        congr 1; ext j
        simp_rw [intervalIntegral.integral_smul, hw_int]
        simp [Pi.single_apply]
      have hdiff_eq : -((sgn * tn n) • Tv₀ + αf n) =
          ∫ s in c..d, (H1Per.signVec (ψs.eval s + hn_vec s) - H1Per.signVec (ψs.eval s) - dSign (ψs.eval s) (hn_vec s)) := by
        have h0 := hαf_zero n
        dsimp only [Φ] at h0
        have heq_f : ∀ s, (mkPert (sgn * tn n) (αf n)).eval s = ψs.eval s + hn_vec s := fun s => by
          rw [hpert_eval]; dsimp only [hn_vec]; abel
        have h0' : ∫ s in c..d, (H1Per.signVec (ψs.eval s + hn_vec s) - H1Per.signVec (ψs.eval s)) = 0 := by
          change ∫ s in c..d, (H1Per.signVec ((mkPert (sgn * tn n) (αf n)).eval s) - H1Per.signVec (ψs.eval s)) = 0 at h0
          simpa only [heq_f] using h0
        have hcs1 : ContinuousOn (fun s => H1Per.signVec (ψs.eval s + hn_vec s) - H1Per.signVec (ψs.eval s)) (Icc c d) := fun s hs => by
          have hne1 : ψs.eval s + hn_vec s ≠ 0 := by rw [← heq_f s]; exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb _ _ ht_rad (hαf_bd n) s hs))
          have hhn_c : ContinuousAt hn_vec s :=
            (v₀.eval_continuous.continuousAt.const_smul (sgn * tn n)).add
              (continuous_finset_sum Finset.univ fun i _ => (w i).eval_continuous.const_smul (αf n i)).continuousAt
          exact ((continuousAt_signVec (ψs.eval_continuous.continuousAt.add hhn_c) hne1).sub
            (continuousAt_signVec ψs.eval_continuous.continuousAt (hnz s hs))).continuousWithinAt
        have hcs2 : ContinuousOn (fun s => dSign (ψs.eval s) (hn_vec s)) (Icc c d) := fun s hs => by
          have hhn_c : ContinuousAt hn_vec s :=
            (v₀.eval_continuous.continuousAt.const_smul (sgn * tn n)).add
              (continuous_finset_sum Finset.univ fun i _ => (w i).eval_continuous.const_smul (αf n i)).continuousAt
          exact (continuousAt_dSign ψs.eval_continuous.continuousAt hhn_c (hnz s hs)).continuousWithinAt
        rw [intervalIntegral.integral_sub (hcs1.intervalIntegrable_of_Icc hcd.le) (hcs2.intervalIntegrable_of_Icc hcd.le),
          h0', zero_sub, hlin_int]
      rw [show αf n + (sgn * tn n) • Tv₀ = (sgn * tn n) • Tv₀ + αf n by abel, ← norm_neg, hdiff_eq]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
        (C := 12 / r ^ 2 * (M * (1 + 2 * K0) * tn n) ^ 2) (fun s hs => by
          rw [uIoc_of_le hcd.le] at hs
          have hsI : s ∈ Icc c d := ⟨hs.1.le, hs.2⟩
          exact (norm_signVec_taylor_le hr_pos (hr_lb s hsI) (hhn_half s hsI)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hhn_bd s hsI) 2) (by positivity)))
      rw [abs_of_pos hdc_pos] at hbd
      calc _ ≤ _ := hbd
        _ = Ctay * (tn n) ^ 2 := by dsimp only [Ctay]; ring
    have hα_lim : Tendsto (fun n => (tn n)⁻¹ • αf n) atTop (𝓝 (-(sgn • Tv₀))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hle : ∀ n, ‖(tn n)⁻¹ • αf n - (-(sgn • Tv₀))‖ ≤ Ctay * tn n := fun n => by
        rw [sub_neg_eq_add, show (tn n)⁻¹ • αf n + sgn • Tv₀ = (tn n)⁻¹ • (αf n + (sgn * tn n) • Tv₀) by
          rw [smul_add, smul_smul, show (tn n)⁻¹ * (sgn * tn n) = sgn by field_simp [(htn_pos n).ne']],
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (htn_pos n).le)]
        calc (tn n)⁻¹ * ‖αf n + (sgn * tn n) • Tv₀‖
            ≤ (tn n)⁻¹ * (Ctay * (tn n) ^ 2) := mul_le_mul_of_nonneg_left (hα_tay n) (inv_nonneg.mpr (htn_pos n).le)
          _ = Ctay * tn n := by field_simp [(htn_pos n).ne']
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [mul_zero] using htn_lim.const_mul Ctay) (fun _ => norm_nonneg _) hle
    have hge_n : ∀ n, 0 ≤ ((mkPert (sgn * tn n) (αf n)).energy - lam * (mkPert (sgn * tn n) (αf n)).mass) / tn n := by
      intro n
      let ψn := mkPert (sgn * tn n) (αf n)
      have hψn_out : ∀ s ∈ Ioo (0 : ℝ) (2 * Real.pi), s ∉ Ioo c d → ψn.eval s = ψs.eval s := fun s hs hnot => by
        rw [hpert_eval, hv₀_supp s hs hnot, smul_zero, add_zero]
        have : ∑ i : Fin m, αf n i • (w i).eval s = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hw_supp i s (Ioo_subset_Icc_self hs) hnot, smul_zero]
        rw [this, add_zero]
      have hmass_pos : 0 < ψn.mass := by
        have ht_rad : |sgn * tn n| ≤ rad := by
          rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
          exact (min_le_left _ _).trans (min_le_left _ _)
        have h1 : ∫ s in c..d, (r / 2) ^ 2 ≤ ∫ s in c..d, ‖ψn.eval s‖ ^ 2 :=
          intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
            ((ψn.eval_continuous.norm.pow 2).intervalIntegrable c d) fun s hs =>
              pow_le_pow_left₀ (by linarith) (hpert_lb _ _ ht_rad (hαf_bd n) s hs) 2
        have h2 : ∫ s in c..d, ‖ψn.eval s‖ ^ 2 ≤ ψn.mass := by
          dsimp only [H1Per.mass]
          rw [intervalIntegral.integral_of_le hcd.le, intervalIntegral.integral_of_le h2pi.le]
          exact MeasureTheory.setIntegral_mono_set
            (((ψn.eval_continuous.norm.pow 2).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
            (Eventually.of_forall fun _ => sq_nonneg _)
            (Ioc_subset_Ioc hc0 hd2).eventuallyLE
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        exact lt_of_lt_of_le (mul_pos hdc_pos (by positivity)) (h1.trans h2)
      obtain ⟨_, u, hum, hubd, husgn, huint⟩ := hadm
      let un : ℝ → EuclideanSpace ℝ (Fin m) := fun s => if s ∈ Ioo c d then H1Per.signVec (ψn.eval s) else u s
      have hψn_adm : (ψn.smul (Real.sqrt ψn.mass)⁻¹).Admissible := by
        refine H1Per.Admissible.smul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hmass_pos)) ?_ ⟨un, ?_, ?_, ?_, ?_⟩
        · rw [H1Per.smul_mass, inv_pow, Real.sq_sqrt hmass_pos.le, inv_mul_cancel₀ hmass_pos.ne']
        · have h1 : AEStronglyMeasurable (fun s => H1Per.signVec (ψn.eval s)) (volume.restrict (Ioo c d)) := by
            have ht_rad : |sgn * tn n| ≤ rad := by
              rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
              exact (min_le_left _ _).trans (min_le_left _ _)
            have hc_s : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Icc c d) := fun s hs =>
              (continuousAt_signVec ψn.eval_continuous.continuousAt
                (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb _ _ ht_rad (hαf_bd n) s hs)))).continuousWithinAt
            exact (hc_s.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
          have heq : un = Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s)) + Set.indicator (Ioo c d)ᶜ u := by
            ext s; dsimp only [un, Pi.add_apply]; by_cases hs : s ∈ Ioo c d
            · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (by simp [hs]), add_zero]
            · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (by simp [hs]), zero_add]
          rw [heq]
          have hsub_u : Ioo c d ⊆ Ioc (0 : ℝ) (2 * Real.pi) := fun s hs => ⟨lt_of_le_of_lt hc0 hs.1, hs.2.le.trans hd2⟩
          have h1' : AEStronglyMeasurable (Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s)))
              (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
            rw [aestronglyMeasurable_indicator_iff isOpen_Ioo.measurableSet,
              Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub_u]
            exact h1
          exact h1'.add (hum.indicator isOpen_Ioo.measurableSet.compl)
        · filter_upwards [hubd] with s hb
          dsimp only [un]; split_ifs
          · exact H1Per.signVec_norm_le_one _
          · exact hb
        · have hIoo : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))), s ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            exact ae_restrict_mem measurableSet_Ioo
          filter_upwards [husgn, hIoo] with s hs hsm hne
          dsimp only [un]; split_ifs with hin
          · rfl
          · rw [hψn_out s hsm hin] at hne ⊢; exact hs hne
        · have hdiff_0 : ∫ s in (0 : ℝ)..2 * Real.pi, (un s - u s) = 0 := by
            rw [intervalIntegral.integral_of_le h2pi.le]
            have hsupp : ∫ s in Ioc (0 : ℝ) (2 * Real.pi), (un s - u s) = ∫ s in Ioo c d, (H1Per.signVec (ψn.eval s) - H1Per.signVec (ψs.eval s)) := by
              have hsub_u : Ioo c d ⊆ Ioc (0 : ℝ) (2 * Real.pi) := fun s hs => ⟨lt_of_le_of_lt hc0 hs.1, hs.2.le.trans hd2⟩
              have heq_ae : (fun s => un s - u s) =ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))]
                  Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s) - H1Per.signVec (ψs.eval s)) := by
                filter_upwards [husgn, ae_restrict_mem measurableSet_Ioc] with s hs hsm
                by_cases hin : s ∈ Ioo c d
                · dsimp only [un]; rw [if_pos hin, Set.indicator_of_mem hin, hs (hnz s ⟨hin.1.le, hin.2.le⟩)]
                · dsimp only [un]; rw [if_neg hin, Set.indicator_of_notMem hin, sub_self]
              rw [MeasureTheory.integral_congr_ae heq_ae, MeasureTheory.integral_indicator isOpen_Ioo.measurableSet,
                Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub_u]
            rw [hsupp, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hcd.le]
            exact hαf_zero n
          have h1 : ∫ s in (0 : ℝ)..2 * Real.pi, un s = (∫ s in (0 : ℝ)..2 * Real.pi, (un s - u s)) + ∫ s in (0 : ℝ)..2 * Real.pi, u s := by
            have hu_int : IntervalIntegrable u volume 0 (2 * Real.pi) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
                (MemLp.of_bound hum 1 hubd |>.integrable one_le_two)
            have hun_int : IntervalIntegrable un volume 0 (2 * Real.pi) := by
              have hun_m : AEStronglyMeasurable un (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
                have ht_rad : |sgn * tn n| ≤ rad := by
                  rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
                  exact (min_le_left _ _).trans (min_le_left _ _)
                have hc_s : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Icc c d) := fun s hs =>
                  (continuousAt_signVec ψn.eval_continuous.continuousAt
                    (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb _ _ ht_rad (hαf_bd n) s hs)))).continuousWithinAt
                have hsub_u : Ioo c d ⊆ Ioc (0 : ℝ) (2 * Real.pi) := fun s hs => ⟨lt_of_le_of_lt hc0 hs.1, hs.2.le.trans hd2⟩
                have heq : un = Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s)) + Set.indicator (Ioo c d)ᶜ u := by
                  ext s; dsimp only [un, Pi.add_apply]; by_cases hs : s ∈ Ioo c d
                  · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (by simp [hs]), add_zero]
                  · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (by simp [hs]), zero_add]
                rw [heq]
                have h1' : AEStronglyMeasurable (Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s)))
                    (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
                  rw [aestronglyMeasurable_indicator_iff isOpen_Ioo.measurableSet,
                    Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub_u]
                  exact (hc_s.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
                exact h1'.add (hum.indicator isOpen_Ioo.measurableSet.compl)
              have hun_b : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))), ‖un s‖ ≤ 1 := by
                filter_upwards [hubd] with s hb; dsimp only [un]; split_ifs <;> [exact H1Per.signVec_norm_le_one _; exact hb]
              exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
                (MemLp.of_bound hun_m 1 hun_b |>.integrable one_le_two)
            rw [← intervalIntegral.integral_add (hun_int.sub hu_int) hu_int]
            exact intervalIntegral.integral_congr fun s _ => by abel
          rw [h1, hdiff_0, huint, add_zero]
      have hmin_n := hmin _ hψn_adm
      rw [H1Per.smul_energy, inv_pow, Real.sq_sqrt hmass_pos.le] at hmin_n
      have := (le_inv_mul_iff₀ hmass_pos).mp hmin_n
      exact div_nonneg (by linarith) (htn_pos n).le
    let βn : ℕ → EuclideanSpace ℝ (Fin m) := fun n => (tn n)⁻¹ • αf n
    have hβ_bd : ∀ n, ‖βn n‖ ≤ 2 * K0 := fun n => by
      dsimp only [βn]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (htn_pos n).le)]
      calc (tn n)⁻¹ * ‖αf n‖ ≤ (tn n)⁻¹ * (2 * K0 * tn n) := mul_le_mul_of_nonneg_left (hα_O n) (inv_nonneg.mpr (htn_pos n).le)
        _ = 2 * K0 := by field_simp [(htn_pos n).ne']
    have hbilin : ∀ (a b : ℝ → EuclideanSpace ℝ (Fin m)),
        MemLp a 2 (volume.restrict (Ioc 0 (2 * Real.pi))) →
        MemLp b 2 (volume.restrict (Ioc 0 (2 * Real.pi))) →
        ∀ t : ℝ, (∫ s in (0 : ℝ)..2 * Real.pi, ‖a s + t • b s‖ ^ 2) - (∫ s in (0 : ℝ)..2 * Real.pi, ‖a s‖ ^ 2) =
          2 * t * (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (a s) (b s)) + t ^ 2 * (∫ s in (0 : ℝ)..2 * Real.pi, ‖b s‖ ^ 2) := by
      intro a b ha hb t
      have hi1 : IntervalIntegrable (fun s => ‖a s‖ ^ 2) volume 0 (2 * Real.pi) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (ha.integrable_norm_pow two_ne_zero)
      have hi2 : IntervalIntegrable (fun s => 2 * t * inner ℝ (a s) (b s)) volume 0 (2 * Real.pi) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((memLp_inner_int ha hb).const_mul (2 * t))
      have hi3 : IntervalIntegrable (fun s => t ^ 2 * ‖b s‖ ^ 2) volume 0 (2 * Real.pi) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((hb.integrable_norm_pow two_ne_zero).const_mul (t ^ 2))
      have heq : ∫ s in (0 : ℝ)..2 * Real.pi, ‖a s + t • b s‖ ^ 2 =
          (∫ s in (0 : ℝ)..2 * Real.pi, ‖a s‖ ^ 2) +
          2 * t * (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (a s) (b s)) +
          t ^ 2 * (∫ s in (0 : ℝ)..2 * Real.pi, ‖b s‖ ^ 2) := by
        have hstep_c : ∀ s, ‖a s + t • b s‖ ^ 2 = (‖a s‖ ^ 2 + 2 * t * inner ℝ (a s) (b s)) + t ^ 2 * ‖b s‖ ^ 2 := fun s => by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring
        have hi12 : IntervalIntegrable (fun s => ‖a s‖ ^ 2 + 2 * t * inner ℝ (a s) (b s)) volume 0 (2 * Real.pi) := hi1.add hi2
        rw [intervalIntegral.integral_congr (fun s _ => hstep_c s),
          intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      linarith
    have hlim_val : Tendsto (fun n =>
        ((mkPert (sgn * tn n) (αf n)).energy - lam * (mkPert (sgn * tn n) (αf n)).mass) / tn n)
        atTop (𝓝 (2 * sgn * (L2 v₀ - inner ℝ μ Tv₀))) := by
      have hterm_eq : ∀ n,
          ((mkPert (sgn * tn n) (αf n)).energy - lam * (mkPert (sgn * tn n) (αf n)).mass) / tn n =
          2 * (sgn * L2 v₀ + ∑ i : Fin m, βn n i * L2 (w i)) +
          tn n * ((∫ s in (0 : ℝ)..2 * Real.pi, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2) -
            lam * (∫ s in (0 : ℝ)..2 * Real.pi, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2)) := by
        intro n
        let dg : ℝ → EuclideanSpace ℝ (Fin m) := fun s => sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s
        let dv : ℝ → EuclideanSpace ℝ (Fin m) := fun s => sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s
        have hdg_mem : MemLp dg 2 (volume.restrict (Ioc 0 (2 * Real.pi))) :=
          (v₀.hg_mem.const_smul sgn).add (memLp_finset_sum Finset.univ fun i _ => (w i).hg_mem.const_smul (βn n i))
        have hdv_cont : Continuous dv :=
          (v₀.eval_continuous.const_smul sgn).add (continuous_finset_sum Finset.univ fun i _ =>
            (w i).eval_continuous.const_smul (βn n i))
        have hdv_mem : MemLp dv 2 (volume.restrict (Ioc 0 (2 * Real.pi))) := by
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hdv_cont.continuousOn
          exact MemLp.of_bound hdv_cont.aestronglyMeasurable C
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hC s (Ioc_subset_Icc_self hs))
        have hψ_mem : MemLp ψs.eval 2 (volume.restrict (Ioc 0 (2 * Real.pi))) := by
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ψs.eval_continuous.continuousOn
          exact MemLp.of_bound ψs.eval_continuous.aestronglyMeasurable C
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hC s (Ioc_subset_Icc_self hs))
        have hg_eq : ∀ s, (mkPert (sgn * tn n) (αf n)).g s = ψs.g s + tn n • dg s := fun s => by
          change ψs.g s + (sgn * tn n) • v₀.g s + ∑ i, αf n i • (w i).g s = _
          simp only [dg, βn, smul_add, Finset.smul_sum, smul_smul, PiLp.smul_apply, smul_eq_mul]
          have h1 : tn n * sgn = sgn * tn n := mul_comm _ _
          have h2 : ∀ i, tn n * ((tn n)⁻¹ * αf n i) = αf n i := fun i => by field_simp [(htn_pos n).ne']
          simp_rw [h1, h2]; abel
        have hv_eq : ∀ s, (mkPert (sgn * tn n) (αf n)).eval s = ψs.eval s + tn n • dv s := fun s => by
          rw [hpert_eval]
          simp only [dv, βn, smul_add, Finset.smul_sum, smul_smul, PiLp.smul_apply, smul_eq_mul]
          have h1 : tn n * sgn = sgn * tn n := mul_comm _ _
          have h2 : ∀ i, tn n * ((tn n)⁻¹ * αf n i) = αf n i := fun i => by field_simp [(htn_pos n).ne']
          simp_rw [h1, h2]; abel
        have hE := hbilin ψs.g dg ψs.hg_mem hdg_mem (tn n)
        have hM := hbilin ψs.eval dv hψ_mem hdv_mem (tn n)
        have hE_eq : (mkPert (sgn * tn n) (αf n)).energy = ∫ s in (0 : ℝ)..2 * Real.pi, ‖ψs.g s + tn n • dg s‖ ^ 2 :=
          intervalIntegral.integral_congr fun s _ => by rw [hg_eq s]
        have hM_eq : (mkPert (sgn * tn n) (αf n)).mass = ∫ s in (0 : ℝ)..2 * Real.pi, ‖ψs.eval s + tn n • dv s‖ ^ 2 :=
          intervalIntegral.integral_congr fun s _ => by rw [hv_eq s]
        have hcross_g : ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.g s) (dg s) =
            sgn * (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.g s) (v₀.g s)) +
            ∑ i : Fin m, βn n i * (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.g s) ((w i).g s)) := by
          simp_rw [dg, inner_add_right, real_inner_smul_right, inner_sum, real_inner_smul_right]
          have hig_sum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              IntervalIntegrable (fun s => βn n i * inner ℝ (ψs.g s) ((w i).g s)) volume 0 (2 * Real.pi) := fun i _ =>
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((memLp_inner_int ψs.hg_mem (w i).hg_mem).const_mul (βn n i))
          have hig_tot : IntervalIntegrable (fun s => ∑ i : Fin m, βn n i * inner ℝ (ψs.g s) ((w i).g s)) volume 0 (2 * Real.pi) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
              (integrable_finset_sum Finset.univ fun i _ => (memLp_inner_int ψs.hg_mem (w i).hg_mem).const_mul (βn n i))
          have hig_v0 : IntervalIntegrable (fun s => sgn * inner ℝ (ψs.g s) (v₀.g s)) volume 0 (2 * Real.pi) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((memLp_inner_int ψs.hg_mem v₀.hg_mem).const_mul sgn)
          rw [intervalIntegral.integral_add hig_v0 hig_tot,
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finset_sum hig_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
        have hcross_v : ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.eval s) (dv s) =
            sgn * (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.eval s) (v₀.eval s)) +
            ∑ i : Fin m, βn n i * (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.eval s) ((w i).eval s)) := by
          simp_rw [dv, inner_add_right, real_inner_smul_right, inner_sum, real_inner_smul_right]
          have hiv_sum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              IntervalIntegrable (fun s => βn n i * inner ℝ (ψs.eval s) ((w i).eval s)) volume 0 (2 * Real.pi) := fun i _ =>
            (Continuous.mul continuous_const (ψs.eval_continuous.inner (w i).eval_continuous)).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
          have hiv_tot : IntervalIntegrable (fun s => ∑ i : Fin m, βn n i * inner ℝ (ψs.eval s) ((w i).eval s)) volume 0 (2 * Real.pi) :=
            (continuous_finset_sum Finset.univ fun i _ => Continuous.mul continuous_const (ψs.eval_continuous.inner (w i).eval_continuous)).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
          have hiv_v0 : IntervalIntegrable (fun s => sgn * inner ℝ (ψs.eval s) (v₀.eval s)) volume 0 (2 * Real.pi) :=
            (Continuous.mul continuous_const (ψs.eval_continuous.inner v₀.eval_continuous)).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
          rw [intervalIntegral.integral_add hiv_v0 hiv_tot,
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finset_sum hiv_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
        have hlam0 : ψs.energy - lam * ψs.mass = 0 := by rw [hadm.1, mul_one]; dsimp only [lam]; ring
        have hlin_comb : (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.g s) (dg s)) -
            lam * (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.eval s) (dv s)) =
            sgn * L2 v₀ + ∑ i : Fin m, βn n i * L2 (w i) := by
          rw [hcross_g, hcross_v]; dsimp only [L2]
          rw [mul_add, Finset.mul_sum]
          have : (∑ i : Fin m, βn n i * ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.g s) ((w i).g s)) -
              ∑ i : Fin m, lam * (βn n i * ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.eval s) ((w i).eval s)) =
              ∑ i : Fin m, βn n i * ((∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.g s) ((w i).g s)) -
                lam * ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.eval s) ((w i).eval s)) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
          linarith
        have hnum : (mkPert (sgn * tn n) (αf n)).energy - lam * (mkPert (sgn * tn n) (αf n)).mass =
            tn n * (2 * (sgn * L2 v₀ + ∑ i : Fin m, βn n i * L2 (w i)) +
              tn n * ((∫ s in (0 : ℝ)..2 * Real.pi, ‖dg s‖ ^ 2) -
                lam * (∫ s in (0 : ℝ)..2 * Real.pi, ‖dv s‖ ^ 2))) := by
          rw [hE_eq, hM_eq]
          dsimp only [H1Per.energy, H1Per.mass] at hlam0
          have hsub_em : ((∫ s in (0 : ℝ)..2 * Real.pi, ‖ψs.g s + tn n • dg s‖ ^ 2) -
              lam * (∫ s in (0 : ℝ)..2 * Real.pi, ‖ψs.eval s + tn n • dv s‖ ^ 2)) =
              2 * tn n * ((∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.g s) (dg s)) -
                lam * (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.eval s) (dv s))) +
              (tn n) ^ 2 * ((∫ s in (0 : ℝ)..2 * Real.pi, ‖dg s‖ ^ 2) -
                lam * (∫ s in (0 : ℝ)..2 * Real.pi, ‖dv s‖ ^ 2)) := by
            have := congrArg₂ (· - lam * ·) hE hM
            linarith only [this, hlam0]
          rw [hsub_em, hlin_comb]; ring
        rw [hnum, mul_div_cancel_left₀ _ (htn_pos n).ne']
      simp_rw [hterm_eq]
      have hquad_bd : ∃ Q : ℝ, ∀ n, |(∫ s in (0 : ℝ)..2 * Real.pi, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2) -
          lam * (∫ s in (0 : ℝ)..2 * Real.pi, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2)| ≤ Q := by
        have hvec_sq : ∀ (x : EuclideanSpace ℝ (Fin m)) (y : Fin m → EuclideanSpace ℝ (Fin m)) (β : EuclideanSpace ℝ (Fin m)),
            ‖β‖ ≤ 2 * K0 → ‖sgn • x + ∑ i : Fin m, β i • y i‖ ^ 2 ≤
              ((m : ℝ) + 1) * (‖x‖ ^ 2 + (2 * K0) ^ 2 * ∑ i : Fin m, ‖y i‖ ^ 2) := fun x y β hβ => by
          have hsgn1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          have h1 : ‖sgn • x + ∑ i : Fin m, β i • y i‖ ≤ ‖x‖ + ∑ i : Fin m, (2 * K0) * ‖y i‖ := by
            calc _ ≤ ‖sgn • x‖ + ∑ i : Fin m, ‖β i • y i‖ :=
                  (norm_add_le _ _).trans (by linarith only [norm_sum_le Finset.univ (fun i => β i • y i)])
              _ ≤ ‖x‖ + ∑ i : Fin m, (2 * K0) * ‖y i‖ := by
                  refine add_le_add (by rw [norm_smul, Real.norm_eq_abs, hsgn1, one_mul]) (Finset.sum_le_sum fun i _ => ?_)
                  rw [norm_smul, Real.norm_eq_abs]
                  have hbi : |β i| ≤ 2 * K0 :=
                    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le β i : |β i| ≤ ‖β‖).trans hβ
                  exact mul_le_mul_of_nonneg_right hbi (norm_nonneg _)
          have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Option (Fin m))))
            (f := fun o => match o with | none => ‖x‖ | some i => (2 * K0) * ‖y i‖)
          have hcard : (Finset.univ : Finset (Option (Fin m))).card = m + 1 := by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
          rw [hcard, Fintype.sum_option, Fintype.sum_option] at hcs
          refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (hcs.trans_eq ?_)
          simp only [Nat.cast_add, Nat.cast_one, mul_pow, ← Finset.mul_sum]
        set Qg : ℝ := ((m : ℝ) + 1) * (v₀.energy + (2 * K0) ^ 2 * ∑ i : Fin m, (w i).energy)
        set Qv : ℝ := ((m : ℝ) + 1) * (v₀.mass + (2 * K0) ^ 2 * ∑ i : Fin m, (w i).mass)
        have hlam_nn : 0 ≤ lam := intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _
        refine ⟨Qg + lam * Qv, fun n => ?_⟩
        have hQg : ∫ s in (0 : ℝ)..2 * Real.pi, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2 ≤ Qg := by
          have hlhs_lp : MemLp (fun s => sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s) 2 (volume.restrict (Ioc 0 (2 * Real.pi))) :=
            (v₀.hg_mem.const_smul sgn).add (memLp_finset_sum Finset.univ fun i _ => (w i).hg_mem.const_smul (βn n i))
          have hi_l : IntervalIntegrable (fun s => ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2) volume 0 (2 * Real.pi) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (hlhs_lp.integrable_norm_pow two_ne_zero)
          have hi_v0 : IntervalIntegrable (fun s => ‖v₀.g s‖ ^ 2) volume 0 (2 * Real.pi) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (v₀.hg_mem.integrable_norm_pow two_ne_zero)
          have hi_wi : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              IntervalIntegrable (fun s => ‖(w i).g s‖ ^ 2) volume 0 (2 * Real.pi) := fun i _ =>
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((w i).hg_mem.integrable_norm_pow two_ne_zero)
          have hi_wsum : IntervalIntegrable (fun s => (2 * K0) ^ 2 * ∑ i : Fin m, ‖(w i).g s‖ ^ 2) volume 0 (2 * Real.pi) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
              ((integrable_finset_sum Finset.univ fun i _ => (w i).hg_mem.integrable_norm_pow two_ne_zero).const_mul ((2 * K0) ^ 2))
          have hi_r : IntervalIntegrable (fun s => ((m : ℝ) + 1) * (‖v₀.g s‖ ^ 2 + (2 * K0) ^ 2 * ∑ i : Fin m, ‖(w i).g s‖ ^ 2)) volume 0 (2 * Real.pi) :=
            (hi_v0.add hi_wsum).const_mul ((m : ℝ) + 1)
          refine (intervalIntegral.integral_mono_on h2pi.le hi_l hi_r
            fun s _ => hvec_sq (v₀.g s) (fun i => (w i).g s) (βn n) (hβ_bd n)).trans_eq ?_
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_v0 hi_wsum,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum hi_wi]
          rfl
        have hQv : ∫ s in (0 : ℝ)..2 * Real.pi, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2 ≤ Qv := by
          have hc_l : Continuous (fun s => ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2) :=
            ((v₀.eval_continuous.const_smul sgn).add (continuous_finset_sum Finset.univ fun i _ =>
              (w i).eval_continuous.const_smul (βn n i))).norm.pow 2
          have hc_v0 : Continuous (fun s => ‖v₀.eval s‖ ^ 2) := v₀.eval_continuous.norm.pow 2
          have hc_wi : ∀ i : Fin m, Continuous (fun s => ‖(w i).eval s‖ ^ 2) := fun i => (w i).eval_continuous.norm.pow 2
          have hc_wsum : Continuous (fun s => (2 * K0) ^ 2 * ∑ i : Fin m, ‖(w i).eval s‖ ^ 2) :=
            continuous_const.mul (continuous_finset_sum Finset.univ fun i _ => hc_wi i)
          have hc_r : Continuous (fun s => ((m : ℝ) + 1) * (‖v₀.eval s‖ ^ 2 + (2 * K0) ^ 2 * ∑ i : Fin m, ‖(w i).eval s‖ ^ 2)) :=
            continuous_const.mul (hc_v0.add hc_wsum)
          refine (intervalIntegral.integral_mono_on h2pi.le
            (hc_l.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
            (hc_r.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
            fun s _ => hvec_sq (v₀.eval s) (fun i => (w i).eval s) (βn n) (hβ_bd n)).trans_eq ?_
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add (hc_v0.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
              (hc_wsum.intervalIntegrable (μ := volume) 0 (2 * Real.pi)),
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finset_sum fun i _ => (hc_wi i).intervalIntegrable (μ := volume) 0 (2 * Real.pi)]
          rfl
        have hg_nn : 0 ≤ ∫ s in (0 : ℝ)..2 * Real.pi, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2 :=
          intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _
        have hv_nn : 0 ≤ ∫ s in (0 : ℝ)..2 * Real.pi, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2 :=
          intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _
        rw [abs_le]; constructor <;> nlinarith [hQg, hQv]
      obtain ⟨Q, hQ⟩ := hquad_bd
      have hterm2 : Tendsto (fun n => tn n * ((∫ s in (0 : ℝ)..2 * Real.pi, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2) -
          lam * (∫ s in (0 : ℝ)..2 * Real.pi, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa [mul_zero] using htn_lim.mul_const Q) (fun _ => norm_nonneg _) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (htn_pos n)]
        exact mul_le_mul_of_nonneg_left (hQ n) (htn_pos n).le
      have hterm1 : Tendsto (fun n => 2 * (sgn * L2 v₀ + ∑ i : Fin m, βn n i * L2 (w i)))
          atTop (𝓝 (2 * sgn * (L2 v₀ - inner ℝ μ Tv₀))) := by
        have hβi : ∀ i : Fin m, Tendsto (fun n => βn n i) atTop (𝓝 (-(sgn * Tv₀ i))) := fun i => by
          simpa [Function.comp_def, βn] using (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hα_lim
        have hsum_lim := tendsto_finset_sum Finset.univ fun i _ => (hβi i).mul_const (L2 (w i))
        have hμ_eq : inner ℝ μ Tv₀ = ∑ i : Fin m, L2 (w i) * Tv₀ i := by
          dsimp only [μ]; simp [sum_inner, real_inner_smul_left, EuclideanSpace.inner_single_left]
        convert (tendsto_const_nhds.add hsum_lim).const_mul 2 using 1
        rw [hμ_eq]
        have : ∑ i : Fin m, -(sgn * Tv₀ i) * L2 (w i) = -sgn * ∑ i : Fin m, L2 (w i) * Tv₀ i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; ring
      simpa [add_zero] using hterm1.add hterm2
    linarith only [ge_of_tendsto hlim_val (Eventually.of_forall hge_n)]
  have h1 := hineq 1 (Or.inl rfl)
  have h2 := hineq (-1) (Or.inr rfl)
  linarith
end MultiplierRegularity
section ELComplete
lemma harmonic_vec_eq {m : ℕ} {a b lam : ℝ} (hlam : 0 < lam)
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo a b, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo a b, HasDerivAt ψ' (-(lam • ψ s)) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) :
    let ω := Real.sqrt lam
    ∀ s ∈ Ioo a b,
      ψ s = Real.cos (ω * (s - s₀)) • ψ s₀ + (Real.sin (ω * (s - s₀)) / ω) • ψ' s₀ := by
  intro ω s hs
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hlam
  have hω_sq : ω ^ 2 = lam := Real.sq_sqrt hlam.le
  let φ : ℝ → EuclideanSpace ℝ (Fin m) := fun t =>
    Real.cos (ω * (t - s₀)) • ψ s₀ + (Real.sin (ω * (t - s₀)) / ω) • ψ' s₀
  let φ' : ℝ → EuclideanSpace ℝ (Fin m) := fun t =>
    (-(ω * Real.sin (ω * (t - s₀)))) • ψ s₀ + Real.cos (ω * (t - s₀)) • ψ' s₀
  have hφ1 : ∀ t, HasDerivAt φ (φ' t) t := fun t => by
    have hl : HasDerivAt (fun x : ℝ => ω * (x - s₀)) ω t := by
      simpa [mul_one] using ((hasDerivAt_id t).sub_const s₀).const_mul ω
    have hc : HasDerivAt (fun x => Real.cos (ω * (x - s₀)) • ψ s₀) ((-(ω * Real.sin (ω * (t - s₀)))) • ψ s₀) t := by
      refine (((Real.hasDerivAt_cos (ω * (t - s₀))).comp t hl).smul_const (ψ s₀)).congr_deriv ?_
      congr 1; ring
    have hsn : HasDerivAt (fun x => (Real.sin (ω * (x - s₀)) / ω) • ψ' s₀) (Real.cos (ω * (t - s₀)) • ψ' s₀) t := by
      refine ((((Real.hasDerivAt_sin (ω * (t - s₀))).comp t hl).div_const ω).smul_const (ψ' s₀)).congr_deriv ?_
      congr 1; field_simp [hω_pos.ne']
    exact hc.add hsn
  have hφ2 : ∀ t, HasDerivAt φ' (-(lam • φ t)) t := fun t => by
    have hl : HasDerivAt (fun x : ℝ => ω * (x - s₀)) ω t := by
      simpa [mul_one] using ((hasDerivAt_id t).sub_const s₀).const_mul ω
    have h1 : HasDerivAt (fun x => (-(ω * Real.sin (ω * (x - s₀)))) • ψ s₀)
        ((-ω * (Real.cos (ω * (t - s₀)) * ω)) • ψ s₀) t :=
      ((((Real.hasDerivAt_sin (ω * (t - s₀))).comp t hl).const_mul (-ω)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by dsimp only [Function.comp_def]; ring)).smul_const (ψ s₀)
    have h2 : HasDerivAt (fun x => Real.cos (ω * (x - s₀)) • ψ' s₀)
        ((-Real.sin (ω * (t - s₀)) * ω) • ψ' s₀) t := by
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (ω * (x - s₀))) (-Real.sin (ω * (t - s₀)) * ω) t :=
        ((Real.hasDerivAt_cos (ω * (t - s₀))).comp t hl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      exact hcos.smul_const (ψ' s₀)
    refine (h1.add h2).congr_deriv ?_
    ext i
    simp only [φ, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← hω_sq]; field_simp [hω_pos.ne']; ring
  let δ : ℝ → EuclideanSpace ℝ (Fin m) := fun t => ψ t - φ t
  let δ' : ℝ → EuclideanSpace ℝ (Fin m) := fun t => ψ' t - φ' t
  let E : ℝ → ℝ := fun t => ‖δ' t‖ ^ 2 + lam * ‖δ t‖ ^ 2
  have hEd : ∀ t ∈ Ioo a b, HasDerivAt E 0 t := fun t ht => by
    have hδ1 : HasDerivAt δ (δ' t) t := (hd1 t ht).sub (hφ1 t)
    have hδ2 : HasDerivAt δ' (-(lam • δ t)) t :=
      ((hd2 t ht).sub (hφ2 t)).congr_deriv (by dsimp only [δ]; rw [smul_sub]; abel)
    have h1 : HasDerivAt (fun x => ‖δ' x‖ ^ 2) (2 * inner ℝ (δ' t) (-(lam • δ t))) t := by
      have heq : (fun x => ‖δ' x‖ ^ 2) = fun x => inner ℝ (δ' x) (δ' x) := by ext x; exact (real_inner_self_eq_norm_sq _).symm
      rw [heq]; exact (hδ2.inner ℝ hδ2).congr_deriv (by rw [real_inner_comm (-(lam • δ t))]; ring)
    have h2 : HasDerivAt (fun x => lam * ‖δ x‖ ^ 2) (2 * lam * inner ℝ (δ t) (δ' t)) t := by
      have heq : (fun x => lam * ‖δ x‖ ^ 2) = fun x => lam * inner ℝ (δ x) (δ x) := by ext x; rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact ((hδ1.inner ℝ hδ1).const_mul lam).congr_deriv (by rw [real_inner_comm (δ' t)]; ring)
    exact (h1.add h2).congr_deriv (by rw [inner_neg_right, real_inner_smul_right, real_inner_comm (δ' t)]; ring)
  have hEs := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hEd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hEd t ht).deriv) hs hs₀
  have hE0 : E s₀ = 0 := by simp [E, δ, δ', φ, φ']
  rw [hE0] at hEs
  have hδ_0 : ‖δ s‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖δ' s‖, sq_nonneg ‖δ s‖, hlam, hEs]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hδ_0))
lemma el_zero_force_periodic {m : ℕ} {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hper : Function.Periodic ψ (2 * Real.pi))
    (hd1 : ∀ s, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s, HasDerivAt ψ' (-(lam • ψ s)) s)
    (hne : ∃ s, ψ s ≠ 0) : False := by
  have hsol := harmonic_vec_eq (a := -(2 * Real.pi)) (b := 4 * Real.pi) hlam_pos
    (fun s _ => hd1 s) (fun s _ => hd2 s) (s₀ := 0) ⟨by linarith [Real.two_pi_pos], by linarith [Real.two_pi_pos]⟩
  set ω := Real.sqrt lam
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hlam_pos
  have hω_lt : ω < 1 := by
    have := Real.sqrt_lt_sqrt hlam_pos.le hlam_lt; simpa using this
  have hper' : Function.Periodic ψ' (2 * Real.pi) := fun s => by
    have h1 : deriv ψ (s + 2 * Real.pi) = deriv ψ s := by
      have := congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin m) => deriv f s) (funext hper)
      simpa [deriv_comp_add_const] using this
    rw [← (hd1 (s + 2 * Real.pi)).deriv, ← (hd1 s).deriv, h1]
  have h1 := hsol (2 * Real.pi) ⟨by linarith [Real.two_pi_pos], by linarith [Real.two_pi_pos]⟩
  rw [show ψ (2 * Real.pi) = ψ 0 by simpa using hper 0, sub_zero] at h1
  have hφd : deriv (fun s => Real.cos (ω * s) • ψ 0 + (Real.sin (ω * s) / ω) • ψ' 0) (2 * Real.pi) =
      (-(ω * Real.sin (ω * (2 * Real.pi)))) • ψ 0 + Real.cos (ω * (2 * Real.pi)) • ψ' 0 := by
    have hl : HasDerivAt (fun x : ℝ => ω * x) ω (2 * Real.pi) := by simpa [mul_one] using (hasDerivAt_id (2 * Real.pi)).const_mul ω
    exact ((((Real.hasDerivAt_cos _).comp _ hl).smul_const (ψ 0)).congr_deriv (by congr 1; ring) |>.add
      ((((Real.hasDerivAt_sin _).comp _ hl).div_const ω).smul_const (ψ' 0) |>.congr_deriv (by congr 1; field_simp [hω_pos.ne']))).deriv
  have hev : ψ =ᶠ[𝓝 (2 * Real.pi)] fun s => Real.cos (ω * s) • ψ 0 + (Real.sin (ω * s) / ω) • ψ' 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith [Real.two_pi_pos], by linarith [Real.two_pi_pos]⟩ : (2 * Real.pi) ∈ Ioo (-(2 * Real.pi)) (4 * Real.pi))] with s hs
    simpa [sub_zero] using hsol s hs
  have h2 : ψ' 0 = (-(ω * Real.sin (ω * (2 * Real.pi)))) • ψ 0 + Real.cos (ω * (2 * Real.pi)) • ψ' 0 := by
    have := (hd1 (2 * Real.pi)).deriv
    rw [hev.deriv_eq, hφd, show ψ' (2 * Real.pi) = ψ' 0 by simpa using hper' 0] at this
    exact this.symm
  set θ := ω * (2 * Real.pi)
  have hθ_pos : 0 < θ := mul_pos hω_pos Real.two_pi_pos
  have hθ_lt : θ < 2 * Real.pi := by nlinarith [Real.two_pi_pos]
  have hcos_lt : Real.cos θ < 1 := by
    by_contra hge; push_neg at hge
    have heq : Real.cos θ = 1 := le_antisymm (Real.cos_le_one θ) hge
    have hsin0 : Real.sin θ = 0 := by nlinarith [Real.cos_sq_add_sin_sq θ]
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    have hk_eq : k = 1 := by
      have : 0 < (k : ℝ) := by nlinarith [Real.pi_pos, hk]
      have : (k : ℝ) < 2 := by nlinarith [Real.pi_pos, hk]
      have : 0 < k := by exact_mod_cast (by assumption : (0 : ℝ) < k)
      have : k < 2 := by exact_mod_cast (by assumption : (k : ℝ) < 2)
      omega
    subst hk_eq; simp [Real.cos_pi] at hk heq; rw [← hk, Real.cos_pi] at heq; norm_num at heq
  have hdet_pos : 0 < (1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by nlinarith [sq_nonneg (Real.sin θ)]
  have hzero : ψ 0 = 0 ∧ ψ' 0 = 0 := by
    constructor <;> ext i
    · have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i) h1
      have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i) h2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e1 e2
      have hcomb : ((1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2) * ψ 0 i = 0 := by
        have hsin' := congrArg (Real.sin θ * ·) e2
        have hcos' := congrArg ((1 - Real.cos θ) * ·) e1
        have hne_ω : ω ≠ 0 := hω_pos.ne'
        field_simp [hne_ω] at hcos'; nlinarith
      exact (mul_eq_zero.mp hcomb).resolve_left hdet_pos.ne'
    · have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i) h1
      have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i) h2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e1 e2
      have hcomb : ((1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2) * ψ' 0 i = 0 := by
        have hne_ω : ω ≠ 0 := hω_pos.ne'
        have e1' : ω * ((1 - Real.cos θ) * ψ 0 i) = Real.sin θ * ψ' 0 i := by field_simp [hne_ω] at e1; linarith
        have h1' : (1 - Real.cos θ) ^ 2 * ψ' 0 i = (1 - Real.cos θ) * (-(ω * Real.sin θ) * ψ 0 i) := by
          linear_combination (1 - Real.cos θ) * e2
        have h2' : (1 - Real.cos θ) * (-(ω * Real.sin θ) * ψ 0 i) = -(Real.sin θ) ^ 2 * ψ' 0 i := by
          linear_combination -Real.sin θ * e1'
        linarith only [h1', h2']
      exact (mul_eq_zero.mp hcomb).resolve_left hdet_pos.ne'
  obtain ⟨s, hs⟩ := hne
  have hper_s : ∃ t ∈ Ioo (-(2 * Real.pi)) (4 * Real.pi), ψ t = ψ s := by
    let k : ℤ := ⌊s / (2 * Real.pi)⌋
    refine ⟨s - k * (2 * Real.pi), ?_, by simpa [sub_eq_add_neg] using hper.int_mul (-k) s⟩
    have h1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (s / (2 * Real.pi)))
    have h2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (s / (2 * Real.pi)))
    constructor <;> nlinarith [Real.two_pi_pos]
  obtain ⟨t, ht, heq⟩ := hper_s
  exact hs (by rw [← heq, hsol t ht, hzero.1, hzero.2]; simp)
lemma el_zero_force_dirichlet {m : ℕ} {ℓ lam : ℝ}
    (hℓ_gt : Real.pi < ℓ) (hℓ_le : ℓ ≤ 2 * Real.pi)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hcont : ContinuousOn ψ (Icc 0 ℓ))
    (h0 : ψ 0 = 0) (hψℓ : ψ ℓ = 0)
    (hd1 : ∀ s ∈ Ioo 0 ℓ, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo 0 ℓ, HasDerivAt ψ' (-(lam • ψ s)) s)
    (hnz : ∀ s ∈ Ioo 0 ℓ, ψ s ≠ 0)
    (hw_bd : ‖∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψ s)‖ ≤ 2 * Real.pi - ℓ) : False := by
  have hℓ_pos : 0 < ℓ := lt_trans Real.pi_pos hℓ_gt
  set ω := Real.sqrt lam
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hlam_pos
  have hω_lt : ω < 1 := by have := Real.sqrt_lt_sqrt hlam_pos.le hlam_lt; simpa using this
  have hsol := harmonic_vec_eq hlam_pos hd1 hd2 (s₀ := ℓ / 2) ⟨by linarith, by linarith⟩
  let φ : ℝ → EuclideanSpace ℝ (Fin m) := fun s =>
    Real.cos (ω * (s - ℓ / 2)) • ψ (ℓ / 2) + (Real.sin (ω * (s - ℓ / 2)) / ω) • ψ' (ℓ / 2)
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_eq : ∀ s ∈ Icc 0 ℓ, ψ s = φ s := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h1
    · have hlim_l : Tendsto ψ (𝓝[Ioo 0 ℓ] 0) (𝓝 (ψ 0)) := (hcont 0 ⟨le_rfl, hℓ_pos.le⟩).mono Ioo_subset_Icc_self
      have hlim_r : Tendsto φ (𝓝[Ioo 0 ℓ] 0) (𝓝 (φ 0)) := hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ψ =ᶠ[𝓝[Ioo 0 ℓ] 0] φ := eventually_of_mem self_mem_nhdsWithin hsol
      haveI : (𝓝[Ioo 0 ℓ] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot hℓ_pos
      exact tendsto_nhds_unique hlim_l (hlim_r.congr' hev.symm)
    rcases hs.2.eq_or_lt with h_eq | h2
    · rw [h_eq]
      have hlim_l : Tendsto ψ (𝓝[Ioo 0 ℓ] ℓ) (𝓝 (ψ ℓ)) := (hcont ℓ ⟨hℓ_pos.le, le_rfl⟩).mono Ioo_subset_Icc_self
      have hlim_r : Tendsto φ (𝓝[Ioo 0 ℓ] ℓ) (𝓝 (φ ℓ)) := hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ψ =ᶠ[𝓝[Ioo 0 ℓ] ℓ] φ := eventually_of_mem self_mem_nhdsWithin hsol
      haveI : (𝓝[Ioo 0 ℓ] ℓ).NeBot := right_nhdsWithin_Ioo_neBot hℓ_pos
      exact tendsto_nhds_unique hlim_l (hlim_r.congr' hev.symm)
    · exact hsol s ⟨h1, h2⟩
  have hφ0 : φ 0 = 0 := by rw [← hφ_eq 0 ⟨le_rfl, hℓ_pos.le⟩, h0]
  have hφℓ : φ ℓ = 0 := by rw [← hφ_eq ℓ ⟨hℓ_pos.le, le_rfl⟩, hψℓ]
  set α := ω * (ℓ / 2)
  have hα_pos : 0 < α := mul_pos hω_pos (by linarith)
  have hα_lt : α < Real.pi := by
    have : ω * ℓ < 2 * Real.pi := by nlinarith [Real.pi_pos, hω_lt, hℓ_le]
    dsimp only [α]; linarith
  have hsum : (2 * Real.cos α) • ψ (ℓ / 2) = 0 := by
    have := congrArg₂ (· + ·) hφ0 hφℓ
    dsimp only [φ] at this
    rw [show ω * (0 - ℓ / 2) = -α by dsimp only [α]; ring,
        show ω * (ℓ - ℓ / 2) = α by dsimp only [α]; ring,
        Real.cos_neg, Real.sin_neg] at this
    rw [show (2 * Real.cos α) • ψ (ℓ / 2) =
      (Real.cos α • ψ (ℓ / 2) + (-(Real.sin α) / ω) • ψ' (ℓ / 2)) +
      (Real.cos α • ψ (ℓ / 2) + (Real.sin α / ω) • ψ' (ℓ / 2)) by
      rw [neg_div, neg_smul, two_mul, add_smul]; abel, this, add_zero]
  have hdiff : (2 * Real.sin α / ω) • ψ' (ℓ / 2) = 0 := by
    have := congrArg₂ (· - ·) hφℓ hφ0
    dsimp only [φ] at this
    rw [show ω * (0 - ℓ / 2) = -α by dsimp only [α]; ring,
        show ω * (ℓ - ℓ / 2) = α by dsimp only [α]; ring,
        Real.cos_neg, Real.sin_neg] at this
    rw [show (2 * Real.sin α / ω) • ψ' (ℓ / 2) =
      (Real.cos α • ψ (ℓ / 2) + (Real.sin α / ω) • ψ' (ℓ / 2)) -
      (Real.cos α • ψ (ℓ / 2) + (-(Real.sin α) / ω) • ψ' (ℓ / 2)) by
      rw [neg_div, neg_smul, show 2 * Real.sin α / ω = Real.sin α / ω + Real.sin α / ω by ring, add_smul]; abel,
      this, sub_zero]
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hψ'_0 : ψ' (ℓ / 2) = 0 := (smul_eq_zero.mp hdiff).resolve_left (by positivity)
  have hψ_ne : ψ (ℓ / 2) ≠ 0 := hnz (ℓ / 2) ⟨by linarith, by linarith⟩
  have hcos_0 : Real.cos α = 0 := by
    have := (smul_eq_zero.mp hsum).resolve_right hψ_ne; linarith
  have hα_eq : α = Real.pi / 2 := by
    rcases Real.cos_eq_zero_iff.mp hcos_0 with ⟨k, hk⟩
    have hk0 : k = 0 := by
      have : -1 < (k : ℝ) := by nlinarith [Real.pi_pos, hk]
      have : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, hk]
      have : -1 < k := by exact_mod_cast (by assumption : (-1 : ℝ) < k)
      have : k < 1 := by exact_mod_cast (by assumption : (k : ℝ) < 1)
      omega
    subst hk0; simpa using hk
  have hval : ∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψ s) = ℓ • H1Per.signVec (ψ (ℓ / 2)) := by
    rw [intervalIntegral.integral_of_le hℓ_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have : ∫ s in Ioo 0 ℓ, H1Per.signVec (ψ s) = ∫ _ in Ioo 0 ℓ, H1Per.signVec (ψ (ℓ / 2)) := by
      refine MeasureTheory.setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => ?_
      rw [hsol s hs, hψ'_0, smul_zero, add_zero]
      have harg_lo : -(Real.pi / 2) < ω * (s - ℓ / 2) := by
        have : -(ℓ / 2) < s - ℓ / 2 := by linarith [hs.1]
        have := mul_lt_mul_of_pos_left this hω_pos
        linarith [show ω * (-(ℓ / 2)) = -α by dsimp only [α]; ring, hα_eq]
      have harg_hi : ω * (s - ℓ / 2) < Real.pi / 2 := by
        have : s - ℓ / 2 < ℓ / 2 := by linarith [hs.2]
        have := mul_lt_mul_of_pos_left this hω_pos
        linarith [show ω * (ℓ / 2) = α by rfl, hα_eq]
      exact H1Per.signVec_smul_pos (Real.cos_pos_of_mem_Ioo ⟨harg_lo, harg_hi⟩) _
    rw [this, MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le hℓ_pos.le, sub_zero]
  rw [hval, norm_smul, Real.norm_of_nonneg hℓ_pos.le, H1Per.signVec_of_ne_zero hψ_ne,
    norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ_ne), mul_one] at hw_bd
  linarith
lemma el_regularity_Ioo {m : ℕ} {a b lam : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb2 : b ≤ 2 * Real.pi)
    {ψs : H1Per m} {μ : EuclideanSpace ℝ (Fin m)}
    (hnz : ∀ s ∈ Ioo a b, ψs.eval s ≠ 0)
    (hvar_supp : ∀ (c d : ℝ) (v : H1Per m), a < c → c < d → d < b →
      (∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), s ∉ Ioo c d → v.eval s = 0) →
      (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.g s) (v.g s)) -
        lam * (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.eval s) (v.eval s)) =
      inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s))) :
    ∃ ψ' : ℝ → EuclideanSpace ℝ (Fin m),
      (∀ s ∈ Ioo a b, HasDerivAt ψs.eval (ψ' s) s) ∧
      (∀ s ∈ Ioo a b, HasDerivAt ψ' (-(lam • ψs.eval s) - forceTerm μ (ψs.eval s)) s) := by
  let f : ℝ → EuclideanSpace ℝ (Fin m) := fun s => lam • ψs.eval s + forceTerm μ (ψs.eval s)
  have hf_cont : ∀ c d, a < c → d < b → ContinuousOn f (Icc c d) := fun c d hca hdb s hs =>
    (((ψs.eval_continuous.continuousAt (x := s)).const_smul lam).add
      (continuousAt_forceTerm ψs.eval_continuous.continuousAt (hnz s ⟨lt_of_lt_of_le hca hs.1, lt_of_le_of_lt hs.2 hdb⟩))).continuousWithinAt
  have hloc : ∀ c d, a < c → c < d → d < b →
      ∃ avg : EuclideanSpace ℝ (Fin m),
        (∀ s ∈ Icc c d, ψs.eval s = ψs.eval c + ∫ t in c..s, (avg - ∫ u in c..t, f u)) ∧
        (∀ s ∈ Ioo c d, HasDerivAt ψs.eval (avg - ∫ u in c..s, f u) s) ∧
        (∀ s ∈ Ioo c d, HasDerivAt (fun t => avg - ∫ u in c..t, f u) (-f s) s) := by
    intro c d hca hcd hdb
    have hg_cd : MemLp ψs.g 2 (volume.restrict (Ioc c d)) :=
      ψs.hg_mem.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc (ha0.trans hca.le) (hdb.le.trans hb2)) le_rfl)
    obtain ⟨avg, havg_ae⟩ := du_bois_reymond_Icc hcd hg_cd (hf_cont c d hca hdb) (fun h hh h0 => by
      let h0_ext : ℝ → EuclideanSpace ℝ (Fin m) := fun s => if s ∈ Ioo c d then h s else 0
      let h_per : ℝ → EuclideanSpace ℝ (Fin m) := perWrap h0_ext
      have hh0_mem : MemLp h0_ext 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
        have hsub : Ioo c d ⊆ Ioc (0 : ℝ) (2 * Real.pi) := fun s hs => ⟨lt_of_le_of_lt (ha0.trans hca.le) hs.1, (hs.2.le.trans hdb.le).trans hb2⟩
        have heq : h0_ext = Set.indicator (Ioo c d) h := by ext s; simp [h0_ext, Set.indicator]
        rw [heq]
        exact (memLp_indicator_iff_restrict isOpen_Ioo.measurableSet).mpr
          (by rw [Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub]
              exact hh.mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl))
      have hh_per_mem : MemLp h_per 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
        hh0_mem.ae_eq (perWrap_ae_eq h0_ext).symm
      have hv_prim : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
          ∫ t in (0 : ℝ)..s, h_per t = if s ∈ Ioo c d then ∫ t in c..s, h t else 0 := by
        intro s hs
        rw [intervalIntegral.integral_of_le hs.1,
          MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) (perWrap_ae_eq h0_ext)),
          ← intervalIntegral.integral_of_le hs.1]
        have hi : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 2 * Real.pi → IntervalIntegrable h0_ext volume u v := fun u v hu huv hv =>
          (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr (IntegrableOn.mono_set (hh0_mem.integrable one_le_two) (Ioc_subset_Ioc hu hv))
        by_cases h1 : s ≤ c
        · have hnot : s ∉ Ioo c d := fun hn => not_lt_of_ge h1 hn.1
          simp only [hnot, ↓reduceIte]
          rw [intervalIntegral.integral_of_le hs.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo 0 s, h0_ext t = ∫ _ in Ioo 0 s, (0 : EuclideanSpace ℝ (Fin m)) :=
            MeasureTheory.setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [h0_ext]; rw [if_neg (fun hn => by linarith [ht.2, hn.1, h1])]
          rw [this, MeasureTheory.integral_zero]
        · push_neg at h1
          by_cases h2 : s < d
          · have hin : s ∈ Ioo c d := ⟨h1, h2⟩
            simp only [hin, ↓reduceIte]
            rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 c le_rfl (ha0.trans hca.le) ((hcd.le.trans hdb.le).trans hb2))
              (hi c s (ha0.trans hca.le) h1.le hs.2)]
            have hL : ∫ t in (0 : ℝ)..c, h0_ext t = 0 := by
              rw [intervalIntegral.integral_of_le (ha0.trans hca.le), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              have : ∫ t in Ioo 0 c, h0_ext t = ∫ _ in Ioo 0 c, (0 : EuclideanSpace ℝ (Fin m)) :=
                MeasureTheory.setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                  dsimp only [h0_ext]; rw [if_neg (fun hn => by linarith [ht.2, hn.1])]
              rw [this, MeasureTheory.integral_zero]
            have hR : ∫ t in c..s, h0_ext t = ∫ t in c..s, h t := by
              rw [intervalIntegral.integral_of_le h1.le, intervalIntegral.integral_of_le h1.le,
                Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              exact MeasureTheory.setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                dsimp only [h0_ext]; rw [if_pos ⟨ht.1, ht.2.trans h2⟩]
            rw [hL, zero_add, hR]
          · push_neg at h2
            have hnot : s ∉ Ioo c d := fun hn => not_lt_of_ge h2 hn.2
            simp only [hnot, ↓reduceIte]
            rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 c le_rfl (ha0.trans hca.le) ((hcd.le.trans hdb.le).trans hb2))
                  (hi c s (ha0.trans hca.le) (hcd.le.trans h2) hs.2),
                ← intervalIntegral.integral_add_adjacent_intervals (hi c d (ha0.trans hca.le) hcd.le (hdb.le.trans hb2))
                  (hi d s ((ha0.trans hca.le).trans hcd.le) h2 hs.2)]
            have hL : ∫ t in (0 : ℝ)..c, h0_ext t = 0 := by
              rw [intervalIntegral.integral_of_le (ha0.trans hca.le), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              have : ∫ t in Ioo 0 c, h0_ext t = ∫ _ in Ioo 0 c, (0 : EuclideanSpace ℝ (Fin m)) :=
                MeasureTheory.setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                  dsimp only [h0_ext]; rw [if_neg (fun hn => by linarith [ht.2, hn.1])]
              rw [this, MeasureTheory.integral_zero]
            have hM : ∫ t in c..d, h0_ext t = 0 := by
              rw [intervalIntegral.integral_of_le hcd.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              have : ∫ t in Ioo c d, h0_ext t = ∫ t in Ioo c d, h t :=
                MeasureTheory.setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by dsimp only [h0_ext]; rw [if_pos ht]
              rw [this, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hcd.le, h0]
            have hR : ∫ t in d..s, h0_ext t = 0 := by
              rw [intervalIntegral.integral_of_le h2, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              have : ∫ t in Ioo d s, h0_ext t = ∫ _ in Ioo d s, (0 : EuclideanSpace ℝ (Fin m)) :=
                MeasureTheory.setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                  dsimp only [h0_ext]; rw [if_neg (fun hn => by linarith [ht.1, hn.2])]
              rw [this, MeasureTheory.integral_zero]
            rw [hL, hM, hR, add_zero, add_zero]
      let v : H1Per m :=
        { ψ₀ := 0
          g := h_per
          hg_per := perWrap_periodic h0_ext
          hg_mem := hh_per_mem
          hmean := by
            have h := hv_prim (2 * Real.pi) ⟨Real.two_pi_pos.le, le_rfl⟩
            rwa [if_neg (fun hn => by linarith [hn.2, hdb, hb2])] at h }
      have hv_eval : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), v.eval s = if s ∈ Ioo c d then ∫ t in c..s, h t else 0 :=
        fun s hs => by change 0 + ∫ t in (0 : ℝ)..s, h_per t = _; rw [zero_add, hv_prim s hs]
      have hvar := hvar_supp c d v hca hcd hdb (fun s hs hnot => by rw [hv_eval s hs, if_neg hnot])
      have hg_eq : ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.g s) (v.g s) = ∫ s in c..d, inner ℝ (ψs.g s) (h s) := by
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, intervalIntegral.integral_of_le hcd.le]
        have heq_ae : (fun s => inner ℝ (ψs.g s) (h_per s)) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))]
            Set.indicator (Ioo c d) (fun s => inner ℝ (ψs.g s) (h s)) := by
          filter_upwards [perWrap_ae_eq h0_ext] with s hs
          change inner ℝ (ψs.g s) (perWrap h0_ext s) = _; rw [hs]
          by_cases hin : s ∈ Ioo c d
          · dsimp only [h0_ext]; rw [if_pos hin, Set.indicator_of_mem hin]
          · dsimp only [h0_ext]; rw [if_neg hin, Set.indicator_of_notMem hin, inner_zero_right]
        rw [MeasureTheory.integral_congr_ae heq_ae, MeasureTheory.integral_indicator isOpen_Ioo.measurableSet,
          Measure.restrict_restrict isOpen_Ioo.measurableSet,
          inter_eq_self_of_subset_left (show Ioo c d ⊆ Ioc 0 (2 * Real.pi) from fun s hs => ⟨lt_of_le_of_lt (ha0.trans hca.le) hs.1, (hs.2.le.trans hdb.le).trans hb2⟩),
          Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hrhs_eq : lam * (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.eval s) (v.eval s)) +
          inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)) =
          ∫ s in c..d, inner ℝ (f s) (∫ t in c..s, h t) := by
        have h1 : ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.eval s) (v.eval s) =
            ∫ s in c..d, inner ℝ (ψs.eval s) (∫ t in c..s, h t) := by
          rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, intervalIntegral.integral_of_le hcd.le]
          conv_rhs => rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have heq : ∫ s in Ioc 0 (2 * Real.pi), inner ℝ (ψs.eval s) (v.eval s) =
              ∫ s in Ioo c d, inner ℝ (ψs.eval s) (∫ t in c..s, h t) := by
            have heq_f : ∀ s ∈ Ioc 0 (2 * Real.pi), inner ℝ (ψs.eval s) (v.eval s) =
                Set.indicator (Ioo c d) (fun s => inner ℝ (ψs.eval s) (∫ t in c..s, h t)) s := fun s hs => by
              rw [hv_eval s (Ioc_subset_Icc_self hs)]
              by_cases hin : s ∈ Ioo c d <;> simp [hin, Set.indicator]
            rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq_f,
              MeasureTheory.integral_indicator isOpen_Ioo.measurableSet, Measure.restrict_restrict isOpen_Ioo.measurableSet,
              inter_eq_self_of_subset_left (show Ioo c d ⊆ Ioc 0 (2 * Real.pi) from fun s hs => ⟨lt_of_le_of_lt (ha0.trans hca.le) hs.1, (hs.2.le.trans hdb.le).trans hb2⟩)]
          exact heq
        have h2 : inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)) =
            ∫ s in c..d, inner ℝ (forceTerm μ (ψs.eval s)) (∫ t in c..s, h t) := by
          have hds_c : ContinuousOn (fun s => dSign (ψs.eval s) (v.eval s)) (Icc c d) :=
            fun s hs => (continuousAt_dSign ψs.eval_continuous.continuousAt v.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hca hs.1, lt_of_le_of_lt hs.2 hdb⟩)).continuousWithinAt
          have hclm := (innerSL ℝ μ).intervalIntegral_comp_comm (hds_c.intervalIntegrable_of_Icc (μ := volume) hcd.le)
          rw [show inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)) =
            ∫ s in c..d, inner ℝ μ (dSign (ψs.eval s) (v.eval s)) by simpa [innerSL_apply_apply] using hclm.symm]
          rw [intervalIntegral.integral_of_le hcd.le, intervalIntegral.integral_of_le hcd.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact MeasureTheory.setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
            rw [dSign_self_adjoint, hv_eval s ⟨(ha0.trans hca.le).trans hs.1.le, (hs.2.le.trans hdb.le).trans hb2⟩, if_pos hs]
        rw [h1, h2, ← intervalIntegral.integral_const_mul]
        have hprim_c : ContinuousOn (fun s => ∫ t in c..s, h t) (Icc c d) := by
          have hh_int : IntegrableOn h (uIcc c d) volume := by
            rw [uIcc_of_le hcd.le, IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
            exact hh.integrable one_le_two
          have := intervalIntegral.continuousOn_primitive_interval (μ := volume) hh_int
          rwa [uIcc_of_le hcd.le] at this
        have hi1 : IntervalIntegrable (fun s => lam * inner ℝ (ψs.eval s) (∫ t in c..s, h t)) volume c d :=
          (continuousOn_const.mul (ψs.eval_continuous.continuousOn.inner hprim_c)).intervalIntegrable_of_Icc hcd.le
        have hi2 : IntervalIntegrable (fun s => inner ℝ (forceTerm μ (ψs.eval s)) (∫ t in c..s, h t)) volume c d := by
          have hft_c : ContinuousOn (fun s => forceTerm μ (ψs.eval s)) (Icc c d) := fun s hs =>
            (continuousAt_forceTerm ψs.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hca hs.1, lt_of_le_of_lt hs.2 hdb⟩)).continuousWithinAt
          exact (hft_c.inner hprim_c).intervalIntegrable_of_Icc hcd.le
        rw [← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_congr fun s _ => ?_
        dsimp only [f]; rw [inner_add_left, real_inner_smul_left]
      linarith [hvar, hg_eq, hrhs_eq])
    have hF_d : ∀ s ∈ Ioo c d, HasDerivAt (fun t => ∫ u in c..t, f u) (f s) s := fun s hs => by
      have hf_c : ContinuousOn f (Icc c d) := hf_cont c d hca hdb
      have hsm : StronglyMeasurableAtFilter f (𝓝 s) volume := by
        have := hf_c.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc s
        rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs.1 hs.2)] at this
      exact intervalIntegral.integral_hasDerivAt_right
        ((hf_c.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        hsm (hf_c.continuousAt (Icc_mem_nhds hs.1 hs.2))
    have hψ_eq : ∀ s ∈ Icc c d, ψs.eval s = ψs.eval c + ∫ t in c..s, (avg - ∫ u in c..t, f u) := fun s hs => by
      have := ψs.eval_sub c s
      have heq_int : ∫ t in c..s, ψs.g t = ∫ t in c..s, (avg - ∫ u in c..t, f u) := by
        rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
        exact MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) havg_ae)
      rw [heq_int] at this; exact eq_add_of_sub_eq' this
    have hψ'_cont : ContinuousOn (fun t => avg - ∫ u in c..t, f u) (Icc c d) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (by rw [uIcc_of_le hcd.le]; exact (hf_cont c d hca hdb).integrableOn_Icc)
      rw [uIcc_of_le hcd.le] at hprim
      exact continuousOn_const.sub hprim
    refine ⟨avg, hψ_eq, fun s hs => ?_, fun s hs => ?_⟩
    · have hd := intervalIntegral.integral_hasDerivAt_right
        ((hψ'_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        (hψ'_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s |>.filter_mono
          (by rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs.1 hs.2)]))
        (hψ'_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
      have hev : ψs.eval =ᶠ[𝓝 s] fun x => ψs.eval c + ∫ t in c..x, (avg - ∫ u in c..t, f u) :=
        eventually_of_mem (Icc_mem_nhds hs.1 hs.2) hψ_eq
      exact (hd.const_add (ψs.eval c)).congr_of_eventuallyEq hev
    · exact ((hF_d s hs).const_sub avg).congr_deriv (by simp)
  refine ⟨deriv ψs.eval, fun s hs => ?_, fun s hs => ?_⟩
  · let c := (a + s) / 2
    let d := (s + b) / 2
    have hca : a < c := by dsimp only [c]; linarith [hs.1]
    have hcd : c < d := by dsimp only [c, d]; linarith [hs.1, hs.2]
    have hdb : d < b := by dsimp only [d]; linarith [hs.2]
    obtain ⟨avg, _, hd1, _⟩ := hloc c d hca hcd hdb
    have hs_cd : s ∈ Ioo c d := ⟨by dsimp only [c]; linarith [hs.1], by dsimp only [d]; linarith [hs.2]⟩
    have h := hd1 s hs_cd
    rw [h.deriv]; exact h
  · let c := (a + s) / 2
    let d := (s + b) / 2
    have hca : a < c := by dsimp only [c]; linarith [hs.1]
    have hcd : c < d := by dsimp only [c, d]; linarith [hs.1, hs.2]
    have hdb : d < b := by dsimp only [d]; linarith [hs.2]
    obtain ⟨avg, _, hd1, hd2⟩ := hloc c d hca hcd hdb
    have hs_cd : s ∈ Ioo c d := ⟨by dsimp only [c]; linarith [hs.1], by dsimp only [d]; linarith [hs.2]⟩
    have hev : deriv ψs.eval =ᶠ[𝓝 s] fun t => avg - ∫ u in c..t, f u :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hs_cd) fun t ht => (hd1 t ht).deriv
    exact ((hd2 s hs_cd).congr_of_eventuallyEq hev).congr_deriv (by dsimp only [f]; abel)
end ELComplete
private def H1Per.add {m : ℕ} (u v : H1Per m) : H1Per m :=
  { ψ₀ := u.ψ₀ + v.ψ₀
    g := fun s => u.g s + v.g s
    hg_per := fun s => by dsimp only; rw [u.hg_per s, v.hg_per s]
    hg_mem := u.hg_mem.add v.hg_mem
    hmean := by
      rw [intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr u.hg_int_Ioc)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr v.hg_int_Ioc),
        u.hmean, v.hmean, add_zero] }
private lemma H1Per.add_eval {m : ℕ} (u v : H1Per m) (s : ℝ) :
    (H1Per.add u v).eval s = u.eval s + v.eval s := by
  change (u.ψ₀ + v.ψ₀) + ∫ x in (0 : ℝ)..s, (u.g x + v.g x) = _
  rw [intervalIntegral.integral_add (u.hg_int_any 0 s) (v.hg_int_any 0 s)]
  simp only [H1Per.eval]; abel
section ELTheorems
lemma el_caseA_full {m : ℕ} (hm : 1 ≤ m) {ψs : H1Per m}
    (hadm : ψs.Admissible) (hlt : ψs.energy < 1) (hpos : 0 < ψs.energy)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    (hnz : ∀ s, ψs.eval s ≠ 0) :
    ∃ (μ : EuclideanSpace ℝ (Fin m)) (ψ' : ℝ → EuclideanSpace ℝ (Fin m)) (E : ℝ),
      μ ≠ 0 ∧
      Function.Periodic ψ' (2 * Real.pi) ∧
      (∀ s, HasDerivAt ψs.eval (ψ' s) s) ∧
      (∀ s, HasDerivAt ψ' (-(ψs.energy • ψs.eval s) - forceTerm μ (ψs.eval s)) s) ∧
      (∫ s in (0 : ℝ)..2 * Real.pi, H1Per.signVec (ψs.eval s) = 0) ∧
      (∀ s, (1 / 2) * ‖ψ' s‖ ^ 2 + (ψs.energy / 2) * ‖ψs.eval s‖ ^ 2 +
        inner ℝ μ (H1Per.signVec (ψs.eval s)) = E) := by
  have h2pi := Real.two_pi_pos
  have hmean0 : ∫ s in (0 : ℝ)..2 * Real.pi, H1Per.signVec (ψs.eval s) = 0 := by
    obtain ⟨_, u, _, _, husgn, huint⟩ := hadm
    rw [intervalIntegral.integral_of_le h2pi.le] at huint ⊢
    rw [← huint]
    exact MeasureTheory.integral_congr_ae (husgn.mono fun s hs => (hs (hnz s)).symm)
  obtain ⟨w, c₀, d₀, hc₀, hc₀d₀, hd₀, hw_supp, hw_int⟩ :=
    dSign_integral_surj hm h2pi le_rfl ψs (fun s _ => hnz s) hmean0
  let L2 : H1Per m → ℝ := fun v =>
    (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.g s) (v.g s)) -
    ψs.energy * (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.eval s) (v.eval s))
  let μ : EuclideanSpace ℝ (Fin m) := ∑ i : Fin m, L2 (w i) • EuclideanSpace.single i (1 : ℝ)
  have hreg_shift : ∀ t₀ : ℝ,
      ∀ s ∈ Ioo (0 : ℝ) (2 * Real.pi),
        HasDerivAt (ψs.shift t₀).eval (deriv (ψs.shift t₀).eval s) s ∧
        HasDerivAt (deriv (ψs.shift t₀).eval)
          (-(ψs.energy • (ψs.shift t₀).eval s) - forceTerm μ ((ψs.shift t₀).eval s)) s := by
    intro t₀
    have hEL : ∀ (c d : ℝ) (v : H1Per m), 0 < c → c < d → d < 2 * Real.pi →
        (∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), s ∉ Ioo c d → v.eval s = 0) →
        (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ ((ψs.shift t₀).g s) (v.g s)) -
          ψs.energy * (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ ((ψs.shift t₀).eval s) (v.eval s)) =
        inner ℝ μ (∫ s in c..d, dSign ((ψs.shift t₀).eval s) (v.eval s)) := by
      intro c d v hc hcd hd hv_supp
      have hstep := banach_multiplier_step (c := 0) (d := 2 * Real.pi) le_rfl h2pi le_rfl hadm hmin
        (fun s _ => hnz s) w
        (fun i s hs hnot => hw_supp i s hs (fun hin => hnot ⟨lt_trans hc₀ hin.1, lt_trans hin.2 hd₀⟩))
        (fun i => by
          have hds_c : ContinuousOn (fun s => dSign (ψs.eval s) ((w i).eval s)) (Icc 0 (2 * Real.pi)) :=
            fun s _ => (continuousAt_dSign ψs.eval_continuous.continuousAt (w i).eval_continuous.continuousAt (hnz s)).continuousWithinAt
          have hi : ∀ u x, 0 ≤ u → u ≤ x → x ≤ 2 * Real.pi →
              IntervalIntegrable (fun s => dSign (ψs.eval s) ((w i).eval s)) volume u x := fun u x hu hux hx =>
            (hds_c.mono (Icc_subset_Icc hu hx)).intervalIntegrable_of_Icc hux
          rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 c₀ le_rfl hc₀.le (hc₀d₀.le.trans hd₀.le))
                (hi c₀ (2 * Real.pi) hc₀.le (hc₀d₀.le.trans hd₀.le) le_rfl),
              ← intervalIntegral.integral_add_adjacent_intervals (hi c₀ d₀ hc₀.le hc₀d₀.le hd₀.le)
                (hi d₀ (2 * Real.pi) (hc₀.le.trans hc₀d₀.le) hd₀.le le_rfl)]
          have hL0 : ∫ s in (0 : ℝ)..c₀, dSign (ψs.eval s) ((w i).eval s) = 0 :=
            (intervalIntegral.integral_congr fun s hs => by
              rw [uIcc_of_le hc₀.le] at hs
              rw [hw_supp i s ⟨hs.1, hs.2.trans (hc₀d₀.le.trans hd₀.le)⟩ (fun h => not_lt_of_ge hs.2 h.1)]; simp [dSign]).trans
              intervalIntegral.integral_zero
          have hR0 : ∫ s in d₀..2 * Real.pi, dSign (ψs.eval s) ((w i).eval s) = 0 :=
            (intervalIntegral.integral_congr fun s hs => by
              rw [uIcc_of_le hd₀.le] at hs
              rw [hw_supp i s ⟨(hc₀.le.trans hc₀d₀.le).trans hs.1, hs.2⟩ (fun h => not_lt_of_ge hs.1 h.2)]; simp [dSign]).trans
              intervalIntegral.integral_zero
          rw [hL0, hR0, zero_add, add_zero, hw_int i])
        (v.shift (-t₀))
        (fun _ hs hnot => absurd hs hnot)
      have hL2_shift : L2 (v.shift (-t₀)) =
          (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ ((ψs.shift t₀).g s) (v.g s)) -
          ψs.energy * (∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ ((ψs.shift t₀).eval s) (v.eval s)) := by
        dsimp only [L2]
        have h1 : ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.g s) (v.g (s - t₀)) =
            ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.g (s + t₀)) (v.g s) := by
          have hc := intervalIntegral.integral_comp_add_right (fun x => inner ℝ (ψs.g x) (v.g (x - t₀))) t₀ (a := 0) (b := 2 * Real.pi)
          have hp : Function.Periodic (fun x => inner ℝ (ψs.g x) (v.g (x - t₀))) (2 * Real.pi) := fun x => by
            simp [ψs.hg_per x, show x + 2 * Real.pi - t₀ = (x - t₀) + 2 * Real.pi by ring, v.hg_per (x - t₀)]
          rw [zero_add, add_comm (2 * Real.pi) t₀, hp.intervalIntegral_add_eq t₀ 0, zero_add] at hc
          simpa [add_sub_cancel_right] using hc.symm
        have h2 : ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.eval s) (v.eval (s - t₀)) =
            ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.eval (s + t₀)) (v.eval s) := by
          have hc := intervalIntegral.integral_comp_add_right (fun x => inner ℝ (ψs.eval x) (v.eval (x - t₀))) t₀ (a := 0) (b := 2 * Real.pi)
          have hp : Function.Periodic (fun x => inner ℝ (ψs.eval x) (v.eval (x - t₀))) (2 * Real.pi) := fun x => by
            simp [ψs.eval_periodic x, show x + 2 * Real.pi - t₀ = (x - t₀) + 2 * Real.pi by ring, v.eval_periodic (x - t₀)]
          rw [zero_add, add_comm (2 * Real.pi) t₀, hp.intervalIntegral_add_eq t₀ 0, zero_add] at hc
          simpa [add_sub_cancel_right] using hc.symm
        have h1' : ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.g s) ((v.shift (-t₀)).g s) =
            ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ ((ψs.shift t₀).g s) (v.g s) := by
          have hg_eq : ∀ s, (v.shift (-t₀)).g s = v.g (s - t₀) := fun s => by simp [H1Per.shift, sub_eq_add_neg]
          simp_rw [hg_eq]; exact h1
        have h2' : ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ (ψs.eval s) ((v.shift (-t₀)).eval s) =
            ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ ((ψs.shift t₀).eval s) (v.eval s) := by
          have hv_eq : ∀ s, (v.shift (-t₀)).eval s = v.eval (s - t₀) := fun s => by simp [H1Per.shift_eval, sub_eq_add_neg]
          have hψ_eq : ∀ s, (ψs.shift t₀).eval s = ψs.eval (s + t₀) := fun s => H1Per.shift_eval ψs t₀ s
          simp_rw [hv_eq, hψ_eq]; exact h2
        rw [h1', h2']
      have hT_shift : ∫ s in (0 : ℝ)..2 * Real.pi, dSign (ψs.eval s) ((v.shift (-t₀)).eval s) =
          ∫ s in c..d, dSign ((ψs.shift t₀).eval s) (v.eval s) := by
        have hc_s : ∫ s in (0 : ℝ)..2 * Real.pi, dSign (ψs.eval s) (v.eval (s - t₀)) =
            ∫ s in (0 : ℝ)..2 * Real.pi, dSign (ψs.eval (s + t₀)) (v.eval s) := by
          have hp : Function.Periodic (fun x => dSign (ψs.eval x) (v.eval (x - t₀))) (2 * Real.pi) := fun x => by
            simp [ψs.eval_periodic x, show x + 2 * Real.pi - t₀ = (x - t₀) + 2 * Real.pi by ring, v.eval_periodic (x - t₀)]
          have hc := intervalIntegral.integral_comp_add_right (fun x => dSign (ψs.eval x) (v.eval (x - t₀))) t₀ (a := 0) (b := 2 * Real.pi)
          rw [zero_add, add_comm (2 * Real.pi) t₀, hp.intervalIntegral_add_eq t₀ 0, zero_add] at hc
          simpa [add_sub_cancel_right] using hc.symm
        simp_rw [H1Per.shift_eval, show ∀ s, s + -t₀ = s - t₀ by intro s; ring] at *
        rw [hc_s]
        have hds_c : ContinuousOn (fun s => dSign (ψs.eval (s + t₀)) (v.eval s)) (Icc 0 (2 * Real.pi)) := fun s _ =>
          (continuousAt_dSign (ψs.eval_continuous.continuousAt.comp (continuousAt_id.add continuousAt_const))
            v.eval_continuous.continuousAt (hnz (s + t₀))).continuousWithinAt
        have hi : ∀ u x, 0 ≤ u → u ≤ x → x ≤ 2 * Real.pi →
            IntervalIntegrable (fun s => dSign (ψs.eval (s + t₀)) (v.eval s)) volume u x := fun u x hu hux hx =>
          (hds_c.mono (Icc_subset_Icc hu hx)).intervalIntegrable_of_Icc hux
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 c le_rfl hc.le (hcd.le.trans hd.le))
              (hi c (2 * Real.pi) hc.le (hcd.le.trans hd.le) le_rfl),
            ← intervalIntegral.integral_add_adjacent_intervals (hi c d hc.le hcd.le hd.le)
              (hi d (2 * Real.pi) (hc.le.trans hcd.le) hd.le le_rfl)]
        have hL0 : ∫ s in (0 : ℝ)..c, dSign (ψs.eval (s + t₀)) (v.eval s) = 0 :=
          (intervalIntegral.integral_congr fun s hs => by
            rw [uIcc_of_le hc.le] at hs
            rw [hv_supp s ⟨hs.1, hs.2.trans (hcd.le.trans hd.le)⟩ (fun h => not_lt_of_ge hs.2 h.1)]; simp [dSign]).trans
            intervalIntegral.integral_zero
        have hR0 : ∫ s in d..2 * Real.pi, dSign (ψs.eval (s + t₀)) (v.eval s) = 0 :=
          (intervalIntegral.integral_congr fun s hs => by
            rw [uIcc_of_le hd.le] at hs
            rw [hv_supp s ⟨(hc.le.trans hcd.le).trans hs.1, hs.2⟩ (fun h => not_lt_of_ge hs.1 h.2)]; simp [dSign]).trans
            intervalIntegral.integral_zero
        rw [hL0, hR0, zero_add, add_zero]
      rw [← hL2_shift, ← hT_shift]; exact hstep
    obtain ⟨ψ', hd1, hd2⟩ := el_regularity_Ioo le_rfl h2pi le_rfl (fun s _ => by rw [H1Per.shift_eval]; exact hnz (s + t₀)) hEL
    intro s hs
    have hd1_eq : ψ' s = deriv (ψs.shift t₀).eval s := (hd1 s hs).deriv.symm
    have hev : ψ' =ᶠ[𝓝 s] deriv (ψs.shift t₀).eval :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => (hd1 t ht).deriv.symm
    exact ⟨hd1_eq ▸ hd1 s hs, (hd2 s hs).congr_of_eventuallyEq hev.symm⟩
  have hd1_all : ∀ s, HasDerivAt ψs.eval (deriv ψs.eval s) s := fun s => by
    let k : ℤ := ⌊s / (2 * Real.pi)⌋
    set r := s - k * (2 * Real.pi)
    have hr_mem : r ∈ Ico (0 : ℝ) (2 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (s / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (s / (2 * Real.pi)))
      exact ⟨by linarith, by linarith⟩
    have hper_eq : ∀ x, ψs.eval (x + k * (2 * Real.pi)) = ψs.eval x := fun x => ψs.eval_periodic.int_mul k x
    have hr_hd : HasDerivAt ψs.eval (deriv ψs.eval r) r := by
      rcases hr_mem.1.eq_or_lt with h0 | hpos_r
      · have h := (hreg_shift (-Real.pi) (r + Real.pi) ⟨by linarith, by linarith [Real.pi_pos]⟩).1
        have heq : (ψs.shift (-Real.pi)).eval = fun x => ψs.eval (x - Real.pi) := by
          ext x; simp [H1Per.shift_eval, sub_eq_add_neg]
        rw [heq] at h
        have hcomp := HasDerivAt.scomp (𝕜 := ℝ) r h ((hasDerivAt_id r).add_const Real.pi)
        simp only [Function.comp_def, add_sub_cancel_right, one_smul] at hcomp
        exact hcomp.congr_deriv hcomp.deriv.symm
      · have h := (hreg_shift 0 r ⟨hpos_r, hr_mem.2⟩).1
        have heq : (ψs.shift 0).eval = ψs.eval := by ext x; simp [H1Per.shift_eval]
        rwa [heq] at h
    have hcomp := HasDerivAt.scomp (𝕜 := ℝ) s hr_hd ((hasDerivAt_id s).sub_const (k * (2 * Real.pi)))
    have heq_f : (fun x => ψs.eval (x - k * (2 * Real.pi))) = ψs.eval := by
      funext x
      have hp := ψs.eval_periodic.int_mul (-k) x
      have hx : x - (k : ℝ) * (2 * Real.pi) = x + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [hx]; exact hp
    have hcomp' : HasDerivAt ψs.eval (deriv ψs.eval r) s := by
      have hc := hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x => (congrFun heq_f x).symm)
      simpa only [Function.comp_def, id_eq, one_smul] using hc
    exact hcomp'.congr_deriv hcomp'.deriv.symm
  have hd2_all : ∀ s, HasDerivAt (deriv ψs.eval) (-(ψs.energy • ψs.eval s) - forceTerm μ (ψs.eval s)) s := fun s => by
    let k : ℤ := ⌊s / (2 * Real.pi)⌋
    set r := s - k * (2 * Real.pi)
    have hr_mem : r ∈ Ico (0 : ℝ) (2 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (s / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (s / (2 * Real.pi)))
      exact ⟨by linarith, by linarith⟩
    have hd_per : Function.Periodic (deriv ψs.eval) (2 * Real.pi) := fun x => by
      have := congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin m) => deriv f x) (funext ψs.eval_periodic)
      simpa [deriv_comp_add_const] using this
    have hr_hd2 : HasDerivAt (deriv ψs.eval) (-(ψs.energy • ψs.eval r) - forceTerm μ (ψs.eval r)) r := by
      rcases hr_mem.1.eq_or_lt with h0 | hpos_r
      · have h := (hreg_shift (-Real.pi) (r + Real.pi) ⟨by linarith, by linarith [Real.pi_pos]⟩).2
        have heq : deriv (ψs.shift (-Real.pi)).eval = fun x => deriv ψs.eval (x - Real.pi) := by
          ext x
          have : (ψs.shift (-Real.pi)).eval = fun y => ψs.eval (y - Real.pi) := by ext y; simp [H1Per.shift_eval, sub_eq_add_neg]
          rw [this, deriv_comp_sub_const]
        rw [heq] at h
        have hcomp := HasDerivAt.scomp (𝕜 := ℝ) r h ((hasDerivAt_id r).add_const Real.pi)
        simpa [Function.comp_def, H1Per.shift_eval, add_sub_cancel_right, one_smul] using hcomp
      · have h := (hreg_shift 0 r ⟨hpos_r, hr_mem.2⟩).2
        have heq : (ψs.shift 0).eval = ψs.eval := by ext x; simp [H1Per.shift_eval]
        simpa [heq] using h
    have hcomp := HasDerivAt.scomp (𝕜 := ℝ) s hr_hd2 ((hasDerivAt_id s).sub_const (k * (2 * Real.pi)))
    have heq_f : (fun x => deriv ψs.eval (x - k * (2 * Real.pi))) = deriv ψs.eval := by
      funext x
      have hp := hd_per.int_mul (-k) x
      have hx : x - (k : ℝ) * (2 * Real.pi) = x + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [hx]; exact hp
    have heq_r : ψs.eval r = ψs.eval s := by
      have hp := ψs.eval_periodic.int_mul (-k) s
      rwa [show s + ((-k : ℤ) : ℝ) * (2 * Real.pi) = r by dsimp only [r]; push_cast; ring] at hp
    simpa [Function.comp_def, heq_f, heq_r, one_smul] using hcomp
  have hμ_ne : μ ≠ 0 := by
    intro h0
    refine el_zero_force_periodic hpos hlt ψs.eval_periodic hd1_all
      (fun s => by simpa [h0, forceTerm] using hd2_all s) ⟨0, hnz 0⟩
  have hd_per : Function.Periodic (deriv ψs.eval) (2 * Real.pi) := fun x => by
    have := congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin m) => deriv f x) (funext ψs.eval_periodic)
    simpa [deriv_comp_add_const] using this
  obtain ⟨E, hE⟩ := el_energy_const (a := -(2 * Real.pi)) (b := 4 * Real.pi)
    (fun s _ => hd1_all s) (fun s _ => hd2_all s) (fun s _ => hnz s)
  have hE_all : ∀ s, (1 / 2) * ‖deriv ψs.eval s‖ ^ 2 + (ψs.energy / 2) * ‖ψs.eval s‖ ^ 2 +
      inner ℝ μ (H1Per.signVec (ψs.eval s)) = E := fun s => by
    let k : ℤ := ⌊s / (2 * Real.pi)⌋
    have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (s / (2 * Real.pi)))
    have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (s / (2 * Real.pi)))
    have hrm : s - k * (2 * Real.pi) ∈ Ioo (-(2 * Real.pi)) (4 * Real.pi) := ⟨by nlinarith, by nlinarith⟩
    have h1s : ψs.eval (s - k * (2 * Real.pi)) = ψs.eval s := by
      have hp := ψs.eval_periodic.int_mul (-k) s
      rwa [show s + ((-k : ℤ) : ℝ) * (2 * Real.pi) = s - (k : ℝ) * (2 * Real.pi) by push_cast; ring] at hp
    have h2s : deriv ψs.eval (s - k * (2 * Real.pi)) = deriv ψs.eval s := by
      have hp := hd_per.int_mul (-k) s
      rwa [show s + ((-k : ℤ) : ℝ) * (2 * Real.pi) = s - (k : ℝ) * (2 * Real.pi) by push_cast; ring] at hp
    have := hE (s - k * (2 * Real.pi)) hrm
    rwa [h1s, h2s] at this
  exact ⟨μ, deriv ψs.eval, E, hμ_ne, hd_per, hd1_all, hd2_all, hmean0, hE_all⟩
end ELTheorems
section PlanarityA
noncomputable def reflectVec {m : ℕ} (n v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  v - (2 * inner ℝ n v) • n
lemma reflectVec_invol {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1) (v : EuclideanSpace ℝ (Fin m)) :
    reflectVec n (reflectVec n v) = v := by
  dsimp only [reflectVec]
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  rw [show 2 * (inner ℝ n v - 2 * inner ℝ n v) = -(2 * inner ℝ n v) by ring, neg_smul, sub_neg_eq_add, sub_add_cancel]
lemma reflectVec_norm {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1) (v : EuclideanSpace ℝ (Fin m)) :
    ‖reflectVec n v‖ = ‖v‖ := by
  have hsq : ‖reflectVec n v‖ ^ 2 = ‖v‖ ^ 2 := by
    dsimp only [reflectVec]
    rw [norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm v n]; ring
  nlinarith [norm_nonneg (reflectVec n v), norm_nonneg v]
lemma reflectVec_add {m : ℕ} (n u v : EuclideanSpace ℝ (Fin m)) :
    reflectVec n (u + v) = reflectVec n u + reflectVec n v := by
  dsimp only [reflectVec]; rw [inner_add_right, mul_add, add_smul]; abel
lemma reflectVec_smul {m : ℕ} (n : EuclideanSpace ℝ (Fin m)) (a : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    reflectVec n (a • v) = a • reflectVec n v := by
  dsimp only [reflectVec]; rw [real_inner_smul_right, smul_sub, smul_smul]; congr 1; congr 1; ring
lemma reflectVec_signVec {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1) (v : EuclideanSpace ℝ (Fin m)) :
    reflectVec n (H1Per.signVec v) = H1Per.signVec (reflectVec n v) := by
  unfold H1Per.signVec
  by_cases hv : v = 0
  · simp [hv, reflectVec]
  · have hrv : reflectVec n v ≠ 0 := fun h => hv (by rw [← reflectVec_invol hn v, h]; simp [reflectVec])
    simp only [hv, hrv, ↓reduceIte, reflectVec_smul, reflectVec_norm hn]
lemma reflectVec_eq_self_iff {m : ℕ} {n v : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1) :
    reflectVec n v = v ↔ inner ℝ n v = 0 := by
  dsimp only [reflectVec]
  rw [sub_eq_self, smul_eq_zero]
  have hne : n ≠ 0 := norm_pos_iff.mp (by linarith)
  simp [hne]
noncomputable def reflectCLM {m : ℕ} (n : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := reflectVec n
      map_add' := reflectVec_add n
      map_smul' := fun a v => by simp [reflectVec_smul] }
lemma reflect_minimizer_orth {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL_gt : Real.pi < L) (hL_le : L ≤ 2 * Real.pi)
    {ψs : H1Per m} (hadm : ψs.Admissible) (hlt : ψs.energy < 1) (hpos : 0 < ψs.energy)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    {μ : EuclideanSpace ℝ (Fin m)} {ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo 0 L, HasDerivAt ψs.eval (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo 0 L, HasDerivAt ψ' (-(ψs.energy • ψs.eval s) - forceTerm μ (ψs.eval s)) s)
    (hnz : ∀ s ∈ Ioo 0 L, ψs.eval s ≠ 0)
    (hzero : L = 2 * Real.pi ∧ ∀ s, ψs.eval s ≠ 0)
    (hψ0 : L < 2 * Real.pi → ψs.eval 0 = 0)
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hum : AEStronglyMeasurable u (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))))
    (hubd : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))), ‖u s‖ ≤ 1)
    (husgn : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))), ψs.eval s ≠ 0 → u s = H1Per.signVec (ψs.eval s))
    (huint : ∫ s in (0 : ℝ)..2 * Real.pi, u s = 0)
    {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1)
    {a b s₁ : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb2 : b ≤ 2 * Real.pi)
    (hs₁_mem : s₁ ∈ Ioo 0 L)
    (hs₁_end : s₁ = a ∨ s₁ = b)
    (hψa : inner ℝ n (ψs.eval a) = 0)
    (hψb : inner ℝ n (ψs.eval b) = 0)
    (hchord : inner ℝ n (∫ s in a..b, u s) = 0) :
    (∀ s ∈ Ioo 0 L, inner ℝ n (ψs.eval s) = 0) ∧ inner ℝ n μ = 0 := by
  have h2pi := Real.two_pi_pos
  have hL_pos : 0 < L := lt_trans Real.pi_pos hL_gt
  classical
  let g0 : ℝ → EuclideanSpace ℝ (Fin m) := fun s => if s ∈ Ioo a b then reflectVec n (ψs.g s) else ψs.g s
  let gR : ℝ → EuclideanSpace ℝ (Fin m) := perWrap g0
  have hg0_mem : MemLp g0 2 (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    have heq : g0 = Set.indicator (Ioo a b) (fun s => reflectCLM n (ψs.g s)) + Set.indicator (Ioo a b)ᶜ ψs.g := by
      ext s; dsimp only [g0]; by_cases hs : s ∈ Ioo a b <;> simp [reflectCLM, hs, Set.indicator]
    rw [heq]
    exact ((clm_comp_memLp (reflectCLM n) ψs.hg_mem).indicator isOpen_Ioo.measurableSet).add
      (ψs.hg_mem.indicator isOpen_Ioo.measurableSet.compl)
  have hgR_mem : MemLp gR 2 (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    hg0_mem.ae_eq (perWrap_ae_eq g0).symm
  have hprim : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      ψs.eval 0 + ∫ t in (0 : ℝ)..s, gR t = if s ∈ Ioo a b then reflectVec n (ψs.eval s) else ψs.eval s := by
    intro s hs
    have heq_g : ∫ t in (0 : ℝ)..s, gR t = ∫ t in (0 : ℝ)..s, g0 t := by
      rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
      exact MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) (perWrap_ae_eq g0))
    rw [heq_g]
    have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 2 * Real.pi → IntervalIntegrable g0 volume x y := fun x y hx hxy hy =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Ioc_subset_Ioc hx hy))
    have hRa : reflectVec n (ψs.eval a) = ψs.eval a := (reflectVec_eq_self_iff hn).mpr hψa
    have hRb : reflectVec n (ψs.eval b) = ψs.eval b := (reflectVec_eq_self_iff hn).mpr hψb
    by_cases h1 : s ≤ a
    · have hnot : s ∉ Ioo a b := fun h => not_lt_of_ge h1 h.1
      rw [if_neg hnot]
      have : ∫ t in (0 : ℝ)..s, g0 t = ∫ t in (0 : ℝ)..s, ψs.g t :=
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le hs.1] at ht
          dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.2, h.1, h1])]
      rw [this]
      have hsub := ψs.eval_sub 0 s
      exact (eq_add_of_sub_eq' hsub).symm
    · push_neg at h1
      by_cases h2 : s < b
      · have hin : s ∈ Ioo a b := ⟨h1, h2⟩
        rw [if_pos hin, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 a le_rfl ha0 (hab.le.trans hb2)) (hi a s ha0 h1.le hs.2)]
        have hL : ∫ t in (0 : ℝ)..a, g0 t = ∫ t in (0 : ℝ)..a, ψs.g t :=
          intervalIntegral.integral_congr fun t ht => by
            rw [uIcc_of_le ha0] at ht
            dsimp only [g0]; rw [if_neg (fun h => not_lt_of_ge ht.2 h.1)]
        have hM : ∫ t in a..s, g0 t = reflectVec n (∫ t in a..s, ψs.g t) := by
          rw [intervalIntegral.integral_of_le h1.le, intervalIntegral.integral_of_le h1.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo a s, g0 t = ∫ t in Ioo a s, reflectCLM n (ψs.g t) :=
            MeasureTheory.setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_pos ⟨ht.1, ht.2.trans h2⟩]; rfl
          rw [this, (reflectCLM n).integral_comp_comm ((ψs.hg_int_Ioc.mono_set (Ioc_subset_Ioc ha0 hs.2)).mono_set Ioo_subset_Ioc_self)]; rfl
        rw [hL, hM, ← ψs.eval_sub 0 a, ← ψs.eval_sub a s]
        have : reflectVec n (ψs.eval s - ψs.eval a) = reflectVec n (ψs.eval s) - reflectVec n (ψs.eval a) := by
          dsimp only [reflectVec]; rw [inner_sub_right, mul_sub, sub_smul]; abel
        rw [this, hRa]; abel
      · push_neg at h2
        have hnot : s ∉ Ioo a b := fun h => not_lt_of_ge h2 h.2
        rw [if_neg hnot,
          ← intervalIntegral.integral_add_adjacent_intervals (hi 0 a le_rfl ha0 (hab.le.trans hb2)) (hi a s ha0 (hab.le.trans h2) hs.2),
          ← intervalIntegral.integral_add_adjacent_intervals (hi a b ha0 hab.le hb2) (hi b s (ha0.trans hab.le) h2 hs.2)]
        have hL : ∫ t in (0 : ℝ)..a, g0 t = ∫ t in (0 : ℝ)..a, ψs.g t :=
          intervalIntegral.integral_congr fun t ht => by
            rw [uIcc_of_le ha0] at ht
            dsimp only [g0]; rw [if_neg (fun h => not_lt_of_ge ht.2 h.1)]
        have hM : ∫ t in a..b, g0 t = reflectVec n (∫ t in a..b, ψs.g t) := by
          rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo a b, g0 t = ∫ t in Ioo a b, reflectCLM n (ψs.g t) :=
            MeasureTheory.setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_pos ht]; rfl
          rw [this, (reflectCLM n).integral_comp_comm ((ψs.hg_int_Ioc.mono_set (Ioc_subset_Ioc ha0 hb2)).mono_set Ioo_subset_Ioc_self)]; rfl
        have hR : ∫ t in b..s, g0 t = ∫ t in b..s, ψs.g t :=
          intervalIntegral.integral_congr fun t ht => by
            rw [uIcc_of_le h2] at ht
            dsimp only [g0]; rw [if_neg (fun h => not_lt_of_ge ht.1 h.2)]
        rw [hL, hM, hR, ← ψs.eval_sub 0 a, ← ψs.eval_sub a b, ← ψs.eval_sub b s]
        have : reflectVec n (ψs.eval b - ψs.eval a) = reflectVec n (ψs.eval b) - reflectVec n (ψs.eval a) := by
          dsimp only [reflectVec]; rw [inner_sub_right, mul_sub, sub_smul]; abel
        rw [this, hRa, hRb]; abel
  let ψR : H1Per m :=
    { ψ₀ := ψs.eval 0
      g := gR
      hg_per := perWrap_periodic g0
      hg_mem := hgR_mem
      hmean := by
        have h := hprim (2 * Real.pi) ⟨h2pi.le, le_rfl⟩
        rw [if_neg (fun hn' => not_lt_of_ge hb2 hn'.2), show ψs.eval (2 * Real.pi) = ψs.eval 0 by simpa using ψs.eval_periodic 0] at h
        exact add_left_cancel (h.trans (add_zero _).symm) }
  have hψR_eval : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      ψR.eval s = if s ∈ Ioo a b then reflectVec n (ψs.eval s) else ψs.eval s := hprim
  have hψR_mass : ψR.mass = 1 := by
    rw [← hadm.1]; dsimp only [H1Per.mass]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h2pi.le] at hs; rw [hψR_eval s hs]; split_ifs <;> simp [reflectVec_norm hn]
  have hψR_energy : ψR.energy = ψs.energy := by
    dsimp only [H1Per.energy]
    rw [intervalIntegral.integral_of_le h2pi.le, intervalIntegral.integral_of_le h2pi.le]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [perWrap_ae_eq g0] with s hs
    rw [show ψR.g s = g0 s from hs]; dsimp only [g0]; split_ifs <;> simp [reflectVec_norm hn]
  let uR : ℝ → EuclideanSpace ℝ (Fin m) := fun s => if s ∈ Ioo a b then reflectVec n (u s) else u s
  have hψR_adm : ψR.Admissible := by
    refine ⟨hψR_mass, uR, ?_, ?_, ?_, ?_⟩
    · have heq : uR = Set.indicator (Ioo a b) (fun s => reflectCLM n (u s)) + Set.indicator (Ioo a b)ᶜ u := by
        funext s; dsimp only [uR, Pi.add_apply]; by_cases hs : s ∈ Ioo a b
        · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (by simp [hs]), add_zero]; rfl
        · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (by simp [hs]), zero_add]
      rw [heq]
      exact (((reflectCLM n).continuous.comp_aestronglyMeasurable hum).indicator isOpen_Ioo.measurableSet).add
        (hum.indicator isOpen_Ioo.measurableSet.compl)
    · filter_upwards [hubd] with s hb; dsimp only [uR]; split_ifs <;> [rwa [reflectVec_norm hn]; exact hb]
    · filter_upwards [husgn, ae_restrict_mem measurableSet_Ioc] with s hs hsm hne
      rw [hψR_eval s (Ioc_subset_Icc_self hsm)] at hne ⊢
      dsimp only [uR]; split_ifs at hne ⊢ with hin
      · have hvs : ψs.eval s ≠ 0 := fun hz => hne (by simp [hz, reflectVec])
        rw [hs hvs, reflectVec_signVec hn]
      · exact hs hne
    · have hu_int : IntervalIntegrable u volume 0 (2 * Real.pi) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((MemLp.of_bound hum 1 hubd).integrable one_le_two)
      have hdiff : ∫ s in (0 : ℝ)..2 * Real.pi, (uR s - u s) = 0 := by
        rw [intervalIntegral.integral_of_le h2pi.le]
        have heq_f : (fun s => uR s - u s) = Set.indicator (Ioo a b) (fun s => (-(2 * inner ℝ n (u s))) • n) := by
          funext s; dsimp only [uR]; by_cases hs : s ∈ Ioo a b
          · rw [if_pos hs, Set.indicator_of_mem hs]; dsimp only [reflectVec]; rw [neg_smul]; abel
          · rw [if_neg hs, Set.indicator_of_notMem hs, sub_self]
        rw [heq_f, MeasureTheory.integral_indicator isOpen_Ioo.measurableSet,
          Measure.restrict_restrict isOpen_Ioo.measurableSet,
          inter_eq_self_of_subset_left (show Ioo a b ⊆ Ioc 0 (2 * Real.pi) from fun s hs => ⟨lt_of_le_of_lt ha0 hs.1, hs.2.le.trans hb2⟩),
          _root_.integral_smul_const, MeasureTheory.integral_neg, MeasureTheory.integral_const_mul]
        have hclm := (innerSL ℝ n).integral_comp_comm (MeasureTheory.IntegrableOn.mono_set (show IntegrableOn u (Ioc 0 (2 * Real.pi)) volume from (MemLp.of_bound hum 1 hubd).integrable one_le_two)
          (show Ioo a b ⊆ Ioc 0 (2 * Real.pi) from fun s hs => ⟨lt_of_le_of_lt ha0 hs.1, hs.2.le.trans hb2⟩))
        have hin0 : ∫ s in Ioo a b, inner ℝ n (u s) = 0 := by
          rw [show ∫ s in Ioo a b, inner ℝ n (u s) = inner ℝ n (∫ s in Ioo a b, u s) by simpa [innerSL_apply_apply] using hclm,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le, hchord]
        rw [hin0, mul_zero, neg_zero, zero_smul]
      have huR_m : AEStronglyMeasurable uR (volume.restrict (Ioc 0 (2 * Real.pi))) := by
        have heq : uR = Set.indicator (Ioo a b) (fun s => reflectCLM n (u s)) + Set.indicator (Ioo a b)ᶜ u := by
          funext s; by_cases hs : s ∈ Ioo a b
          · simp only [uR, if_pos hs, Pi.add_apply, Set.indicator_of_mem hs, Set.indicator_of_notMem (show s ∉ (Ioo a b)ᶜ from not_not.mpr hs), add_zero]; rfl
          · simp only [uR, if_neg hs, Pi.add_apply, Set.indicator_of_notMem hs, Set.indicator_of_mem (show s ∈ (Ioo a b)ᶜ from hs), zero_add]
        rw [heq]
        exact (((reflectCLM n).continuous.comp_aestronglyMeasurable hum).indicator isOpen_Ioo.measurableSet).add
          (hum.indicator isOpen_Ioo.measurableSet.compl)
      have huR_int : IntervalIntegrable uR volume 0 (2 * Real.pi) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
          ((MemLp.of_bound huR_m 1 (hubd.mono fun s hb => by dsimp only [uR]; split_ifs <;> [rwa [reflectVec_norm hn]; exact hb])).integrable one_le_two)
      have : ∫ s in (0 : ℝ)..2 * Real.pi, uR s = (∫ s in (0 : ℝ)..2 * Real.pi, (uR s - u s)) + ∫ s in (0 : ℝ)..2 * Real.pi, u s := by
        rw [← intervalIntegral.integral_add (huR_int.sub hu_int) hu_int]
        exact intervalIntegral.integral_congr fun s _ => by abel
      rw [this, hdiff, huint, add_zero]
  have hψR_min : ∀ ψ : H1Per m, ψ.Admissible → ψR.energy ≤ ψ.energy := fun ψ hψ => hψR_energy.symm ▸ hmin ψ hψ
  have hψR_nz : ∀ s ∈ Ioo 0 L, ψR.eval s ≠ 0 := fun s hs => by
    rw [hψR_eval s ⟨hs.1.le, hs.2.le.trans hL_le⟩]
    split_ifs
    · exact fun hz => hnz s hs (by rw [← reflectVec_invol hn (ψs.eval s), hz]; simp [reflectVec])
    · exact hnz s hs
  have hψR_C2 : ∃ (μR : EuclideanSpace ℝ (Fin m)) (ψR' : ℝ → EuclideanSpace ℝ (Fin m)),
      (∀ s ∈ Ioo 0 L, HasDerivAt ψR.eval (ψR' s) s) ∧
      (∀ s ∈ Ioo 0 L, HasDerivAt ψR' (-(ψs.energy • ψR.eval s) - forceTerm μR (ψR.eval s)) s) := by
    rcases hzero with ⟨hLeq, hall_nz⟩
    have hfull : ∀ s, ψR.eval s ≠ 0 := fun s => by
      let k : ℤ := ⌊s / (2 * Real.pi)⌋
      let s' : ℝ := s - (k : ℝ) * (2 * Real.pi)
      have hm' : s' ∈ Ico 0 (2 * Real.pi) := by
        have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (s / (2 * Real.pi)))
        have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (s / (2 * Real.pi)))
        exact ⟨by dsimp only [s']; linarith, by dsimp only [s']; linarith⟩
      have heq_p : ψR.eval s' = ψR.eval s := by
        have hx : s' = s + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by dsimp only [s']; push_cast; ring
        rw [hx]; exact ψR.eval_periodic.int_mul (-k) s
      rw [← heq_p, hψR_eval s' ⟨hm'.1, hm'.2.le⟩]
      split_ifs
      · exact fun hz => hall_nz s' (by rw [← reflectVec_invol hn (ψs.eval s'), hz]; simp [reflectVec])
      · exact hall_nz s'
    obtain ⟨μR, ψR', _, _, _, h1, h2, _, _⟩ := el_caseA_full hm hψR_adm (hψR_energy ▸ hlt) (hψR_energy ▸ hpos) hψR_min hfull
    exact ⟨μR, ψR', fun s _ => h1 s, fun s _ => hψR_energy ▸ h2 s⟩
  obtain ⟨μR, ψR', hRd1, hRd2⟩ := hψR_C2
  have h1_side : (∀ᶠ s in 𝓝[<] s₁, ψR.eval s = ψs.eval s) ∧ (∀ᶠ s in 𝓝[>] s₁, ψR.eval s = reflectVec n (ψs.eval s)) ∨
      (∀ᶠ s in 𝓝[<] s₁, ψR.eval s = reflectVec n (ψs.eval s)) ∧ (∀ᶠ s in 𝓝[>] s₁, ψR.eval s = ψs.eval s) := by
    rcases hs₁_end with rfl | rfl
    · refine Or.inl ⟨?_, ?_⟩
      · filter_upwards [Ioo_mem_nhdsLT hs₁_mem.1] with s hs
        rw [hψR_eval s ⟨hs.1.le, (hs.2.le.trans hs₁_mem.2.le).trans hL_le⟩, if_neg (fun h => not_lt_of_ge hs.2.le h.1)]
      · filter_upwards [Ioo_mem_nhdsGT (lt_min hab hs₁_mem.2)] with s hs
        rw [hψR_eval s ⟨(ha0.trans hs.1.le), (hs.2.le.trans (min_le_right _ _)).trans hL_le⟩,
          if_pos ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩]
    · refine Or.inr ⟨?_, ?_⟩
      · filter_upwards [Ioo_mem_nhdsLT (max_lt hab hs₁_mem.1 : max a 0 < s₁)] with s hs
        rw [hψR_eval s ⟨(le_max_right a 0).trans hs.1.le, hs.2.le.trans hb2⟩,
          if_pos ⟨lt_of_le_of_lt (le_max_left a 0) hs.1, hs.2⟩]
      · filter_upwards [Ioo_mem_nhdsGT hs₁_mem.2] with s hs
        rw [hψR_eval s ⟨(hs₁_mem.1.le.trans hs.1.le), hs.2.le.trans hL_le⟩, if_neg (fun h => not_lt_of_ge hs.1.le h.2)]
  have hmatch : ψ' s₁ = reflectVec n (ψ' s₁) ∧
      -(ψs.energy • ψs.eval s₁) - forceTerm μ (ψs.eval s₁) =
        reflectVec n (-(ψs.energy • ψs.eval s₁) - forceTerm μ (ψs.eval s₁)) := by
    have hside_eq : ∀ (S : Set ℝ) (hSo : IsOpen S) [(𝓝[S] s₁).NeBot]
        (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)),
        (∀ᶠ s in 𝓝[S] s₁, s ∈ Ioo 0 L ∧ s ≠ s₁ ∧ ψR.eval s = T (ψs.eval s)) →
        (ψR' s₁ = T (ψ' s₁)) ∧
        (-(ψs.energy • ψR.eval s₁) - forceTerm μR (ψR.eval s₁) =
          T (-(ψs.energy • ψs.eval s₁) - forceTerm μ (ψs.eval s₁))) := by
      intro S hSo _ T hev
      have hψs1_eq : ψR.eval s₁ = T (ψs.eval s₁) := by
        have hl1 : Tendsto ψR.eval (𝓝[S] s₁) (𝓝 (ψR.eval s₁)) :=
          (hRd1 s₁ hs₁_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hl2 : Tendsto (fun s => T (ψs.eval s)) (𝓝[S] s₁) (𝓝 (T (ψs.eval s₁))) :=
          (T.continuous.continuousAt.comp (hd1 s₁ hs₁_mem).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique hl1 (hl2.congr' (hev.mono fun s h => h.2.2.symm))
      have hTd : HasDerivAt (fun s => T (ψs.eval s)) (T (ψ' s₁)) s₁ := T.hasFDerivAt.comp_hasDerivAt s₁ (hd1 s₁ hs₁_mem)
      have hTd2 : HasDerivAt (fun s => T (ψ' s)) (T (-(ψs.energy • ψs.eval s₁) - forceTerm μ (ψs.eval s₁))) s₁ :=
        T.hasFDerivAt.comp_hasDerivAt s₁ (hd2 s₁ hs₁_mem)
      have hev_ne : 𝓝[S] s₁ ≤ 𝓝[≠] s₁ := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hev.mono fun s h => h.2.1))
      have hlimR : Tendsto (fun s => (s - s₁)⁻¹ • (ψR.eval s - ψR.eval s₁)) (𝓝[S] s₁) (𝓝 (ψR' s₁)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hRd1 s₁ hs₁_mem)).mono_left hev_ne
      have hlimT : Tendsto (fun s => (s - s₁)⁻¹ • (T (ψs.eval s) - T (ψs.eval s₁))) (𝓝[S] s₁) (𝓝 (T (ψ' s₁))) :=
        (hasDerivAt_iff_tendsto_slope.mp hTd).mono_left hev_ne
      have heq1 : ψR' s₁ = T (ψ' s₁) := tendsto_nhds_unique hlimR
        (hlimT.congr' (hev.mono fun s h => by simp [slope_def_module, h.2.2, hψs1_eq]))
      have hev' : ∀ᶠ s in 𝓝[S] s₁, ψR' s = T (ψ' s) := by
        obtain ⟨U, hU_mem, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
        obtain ⟨V, hV_sub, hVo, hV_mem⟩ := mem_nhds_iff.mp hU_mem
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hV_mem), self_mem_nhdsWithin] with s hsV hsS
        have hs_in : s ∈ Ioo 0 L := (hU_sub ⟨hV_sub hsV, hsS⟩).1
        have hloc : ψR.eval =ᶠ[𝓝 s] fun t => T (ψs.eval t) :=
          eventually_of_mem ((hVo.inter hSo).mem_nhds ⟨hsV, hsS⟩) fun t ht => (hU_sub ⟨hV_sub ht.1, ht.2⟩).2.2
        exact (hRd1 s hs_in).unique ((T.hasFDerivAt.comp_hasDerivAt s (hd1 s hs_in)).congr_of_eventuallyEq hloc)
      have hlimR2 : Tendsto (fun s => (s - s₁)⁻¹ • (ψR' s - ψR' s₁)) (𝓝[S] s₁)
          (𝓝 (-(ψs.energy • ψR.eval s₁) - forceTerm μR (ψR.eval s₁))) :=
        (hasDerivAt_iff_tendsto_slope.mp (hRd2 s₁ hs₁_mem)).mono_left hev_ne
      have hlimT2 : Tendsto (fun s => (s - s₁)⁻¹ • (T (ψ' s) - T (ψ' s₁))) (𝓝[S] s₁)
          (𝓝 (T (-(ψs.energy • ψs.eval s₁) - forceTerm μ (ψs.eval s₁)))) :=
        (hasDerivAt_iff_tendsto_slope.mp hTd2).mono_left hev_ne
      have heq2 := tendsto_nhds_unique hlimR2
        (hlimT2.congr' (hev'.mono fun s h => by simp [slope_def_module, h, heq1]))
      exact ⟨heq1, heq2⟩
    rcases h1_side with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · have h1 := hside_eq (Iio s₁) isOpen_Iio (ContinuousLinearMap.id ℝ _)
        (by filter_upwards [hL, Ioo_mem_nhdsLT hs₁_mem.1] with s hs hi; exact ⟨⟨hi.1, hi.2.trans hs₁_mem.2⟩, hi.2.ne, hs⟩)
      have h2 := hside_eq (Ioi s₁) isOpen_Ioi (reflectCLM n)
        (by filter_upwards [hR, Ioo_mem_nhdsGT hs₁_mem.2] with s hs hi; exact ⟨⟨hs₁_mem.1.trans hi.1, hi.2⟩, hi.1.ne', hs⟩)
      exact ⟨h1.1.symm.trans h2.1, by
        have hψ_eq : ψR.eval s₁ = ψs.eval s₁ := by
          rw [hψR_eval s₁ ⟨hs₁_mem.1.le, hs₁_mem.2.le.trans hL_le⟩]
          split_ifs <;> [exact (reflectVec_eq_self_iff hn).mpr (by rcases hs₁_end with rfl | rfl <;> assumption); rfl]
        rw [hψ_eq] at h1 h2; exact h1.2.symm.trans h2.2⟩
    · have h1 := hside_eq (Iio s₁) isOpen_Iio (reflectCLM n)
        (by filter_upwards [hL, Ioo_mem_nhdsLT hs₁_mem.1] with s hs hi; exact ⟨⟨hi.1, hi.2.trans hs₁_mem.2⟩, hi.2.ne, hs⟩)
      have h2 := hside_eq (Ioi s₁) isOpen_Ioi (ContinuousLinearMap.id ℝ _)
        (by filter_upwards [hR, Ioo_mem_nhdsGT hs₁_mem.2] with s hs hi; exact ⟨⟨hs₁_mem.1.trans hi.1, hi.2⟩, hi.1.ne', hs⟩)
      exact ⟨h2.1.symm.trans h1.1, by
        have hψ_eq : ψR.eval s₁ = ψs.eval s₁ := by
          rw [hψR_eval s₁ ⟨hs₁_mem.1.le, hs₁_mem.2.le.trans hL_le⟩]
          split_ifs <;> [exact (reflectVec_eq_self_iff hn).mpr (by rcases hs₁_end with rfl | rfl <;> assumption); rfl]
        rw [hψ_eq] at h1 h2; exact h2.2.symm.trans h1.2⟩
  have hψ'_orth : inner ℝ n (ψ' s₁) = 0 := (reflectVec_eq_self_iff hn).mp hmatch.1.symm
  have hμ_orth : inner ℝ n μ = 0 := by
    have hψ_s1 : inner ℝ n (ψs.eval s₁) = 0 := by rcases hs₁_end with rfl | rfl <;> assumption
    have heq := hmatch.2
    have hRψ : reflectVec n (-(ψs.energy • ψs.eval s₁)) = -(ψs.energy • ψs.eval s₁) :=
      (reflectVec_eq_self_iff hn).mpr (by rw [inner_neg_right, real_inner_smul_right, hψ_s1, mul_zero, neg_zero])
    have hsub : reflectVec n (-(ψs.energy • ψs.eval s₁) - forceTerm μ (ψs.eval s₁)) =
        -(ψs.energy • ψs.eval s₁) - reflectVec n (forceTerm μ (ψs.eval s₁)) := by
      have : ∀ x y, reflectVec n (x - y) = reflectVec n x - reflectVec n y := fun x y => by
        dsimp only [reflectVec]; rw [inner_sub_right, mul_sub, sub_smul]; abel
      rw [this, hRψ]
    rw [hsub] at heq
    have hft : reflectVec n (forceTerm μ (ψs.eval s₁)) = forceTerm μ (ψs.eval s₁) := by
      have := congrArg (fun v => -(ψs.energy • ψs.eval s₁) - v) heq
      simpa [sub_sub_cancel] using this.symm
    have hft_orth : inner ℝ n (forceTerm μ (ψs.eval s₁)) = 0 := (reflectVec_eq_self_iff hn).mp hft
    dsimp only [forceTerm] at hft_orth
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      H1Per.signVec_of_ne_zero (hnz s₁ hs₁_mem), real_inner_smul_right, hψ_s1, mul_zero, mul_zero, sub_zero] at hft_orth
    exact (mul_eq_zero.mp hft_orth).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hnz s₁ hs₁_mem)))
  have hψ_s1 : inner ℝ n (ψs.eval s₁) = 0 := by rcases hs₁_end with rfl | rfl <;> assumption
  exact ⟨el_stays_in_span3 hd1 hd2 hnz hs₁_mem hψ_s1 hψ'_orth hμ_orth, hμ_orth⟩
lemma exists_frontier_not_in_curve
    {Γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hLip : ∀ s t, ‖Γ s - Γ t‖ ≤ |s - t|)
    {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hsub : Γ '' Icc (0 : ℝ) (2 * Real.pi) ⊆ K)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ interior K) :
    ∃ P ∈ frontier K, P ∉ Γ '' Icc (0 : ℝ) (2 * Real.pi) := by
  obtain ⟨ε2, hε2_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  set ε : ℝ := ε2 / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith only [hε2_pos]
  set δ : ℝ := ε / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith only [hε_pos]
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i (1 : ℝ)
  let dir : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => p.1 • e 0 + p.2 • e 1 + ε • e 2
  have hdir_in : ∀ p ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ, x₀ + dir p ∈ K := fun p hp => by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hsq : ‖dir p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 + ε ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [dir, e, PiLp.single_apply]
    have h1 : |p.1| ≤ δ := abs_le.mpr hp.1
    have h2 : |p.2| ≤ δ := abs_le.mpr hp.2
    have hsq_lt : ‖dir p‖ ^ 2 < ε2 ^ 2 := by
      rw [hsq]
      have hp1 : p.1 ^ 2 ≤ δ ^ 2 := by nlinarith only [sq_abs p.1, h1, abs_nonneg p.1, hδ_pos]
      have hp2 : p.2 ^ 2 ≤ δ ^ 2 := by nlinarith only [sq_abs p.2, h2, abs_nonneg p.2, hδ_pos]
      have hε2_eq : ε2 = 2 * ε := by dsimp only [ε]; ring
      have hδ_eq : ε = 4 * δ := by dsimp only [δ]; ring
      nlinarith only [hp1, hp2, hε2_eq, hδ_eq, hδ_pos]
    nlinarith [norm_nonneg (dir p), hε2_pos]
  let ρ : ℝ × ℝ → ℝ := fun p => sSup {r : ℝ | 0 ≤ r ∧ x₀ + r • dir p ∈ K}
  let Pmap : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => x₀ + ρ p • dir p
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall x₀
  have hρ_spec : ∀ p ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ,
      1 ≤ ρ p ∧ Pmap p ∈ frontier K := fun p hp => by
    let S := {r : ℝ | 0 ≤ r ∧ x₀ + r • dir p ∈ K}
    have h1_mem : (1 : ℝ) ∈ S := ⟨zero_le_one, by simpa [one_smul] using hdir_in p hp⟩
    have hdir_ge : ε ≤ ‖dir p‖ := by
      have hsq : ‖dir p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 + ε ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [dir, e, PiLp.single_apply]
      nlinarith [norm_nonneg (dir p), sq_nonneg p.1, sq_nonneg p.2, hε_pos]
    have hS_bdd : BddAbove S := ⟨max R 0 / ε, fun r ⟨hr, hmem⟩ => by
      have hd := hR hmem; rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr] at hd
      rw [le_div_iff₀ hε_pos]
      exact (mul_le_mul_of_nonneg_left hdir_ge hr).trans (hd.trans (le_max_left R 0))⟩
    have hS_cl : IsClosed S := isClosed_Ici.inter (hK_comp.isClosed.preimage (by fun_prop))
    have hρ_mem : ρ p ∈ S := hS_cl.csSup_mem ⟨1, h1_mem⟩ hS_bdd
    have hρ_ge : 1 ≤ ρ p := le_csSup hS_bdd h1_mem
    refine ⟨hρ_ge, subset_closure hρ_mem.2, ?_⟩
    intro hint
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    set t := η / (2 * (‖dir p‖ + 1))
    have ht_pos : 0 < t := div_pos hη_pos (by positivity)
    have hmore : ρ p + t ∈ S := ⟨by linarith, hη_sub (by
      rw [Metric.mem_ball, dist_eq_norm]
      have : (x₀ + (ρ p + t) • dir p) - Pmap p = t • dir p := by dsimp only [Pmap]; rw [add_smul]; abel
      rw [this, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖dir p‖ < t * (‖dir p‖ + 1) := mul_lt_mul_of_pos_left (by linarith) ht_pos
        _ = η / 2 := by dsimp only [t]; field_simp [(by positivity : (0 : ℝ) < ‖dir p‖ + 1).ne']
        _ < η := by linarith)⟩
    linarith [le_csSup hS_bdd hmore]
  by_contra hall
  push_neg at hall
  let Φ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun y =>
    (ε * (y - x₀) 0 / (y - x₀) 2, ε * (y - x₀) 1 / (y - x₀) 2)
  have hΦ_inv : ∀ p ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ, Φ (Pmap p) = p := fun p hp => by
    have hge1 := (hρ_spec p hp).1
    have hρ_ne : ρ p ≠ 0 := by linarith
    have hz : (Pmap p - x₀) 2 = ρ p * ε := by simp [Pmap, dir, e, PiLp.single_apply]
    have hx : (Pmap p - x₀) 0 = ρ p * p.1 := by simp [Pmap, dir, e, PiLp.single_apply]
    have hy : (Pmap p - x₀) 1 = ρ p * p.2 := by simp [Pmap, dir, e, PiLp.single_apply]
    ext <;> simp [Φ, hx, hy, hz] <;> field_simp [hρ_ne, hε_pos.ne']
  set R' := max R 0 + 1
  set LΦ : ℝ := 2 * R' / ε
  have hΦ_lip : ∀ y z, y ∈ K → z ∈ K → ε ≤ (y - x₀) 2 → ε ≤ (z - x₀) 2 →
      dist (Φ y) (Φ z) ≤ LΦ * ‖y - z‖ := fun y z hy hz hy2 hz2 => by
    have hcoord_lip : ∀ i : Fin 3, |ε * (y - x₀) i / (y - x₀) 2 - ε * (z - x₀) i / (z - x₀) 2| ≤ LΦ * ‖y - z‖ := fun i => by
      have hy_bd : |(y - x₀) i| ≤ R' := by
        have := hR hy; rw [Metric.mem_closedBall, dist_eq_norm] at this
        have hi : |(y - x₀) i| ≤ ‖y - x₀‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x₀) i
        exact hi.trans (this.trans ((le_max_left R 0).trans (by linarith)))
      have hy2_p : 0 < (y - x₀) 2 := lt_of_lt_of_le hε_pos hy2
      have hz2_p : 0 < (z - x₀) 2 := lt_of_lt_of_le hε_pos hz2
      have heq : ε * (y - x₀) i / (y - x₀) 2 - ε * (z - x₀) i / (z - x₀) 2 =
          ε * (((y - x₀) i - (z - x₀) i) * (z - x₀) 2 + (z - x₀) i * ((z - x₀) 2 - (y - x₀) 2)) / ((y - x₀) 2 * (z - x₀) 2) := by
        field_simp [hy2_p.ne', hz2_p.ne']; ring
      rw [heq, abs_div, abs_mul, abs_of_pos hε_pos, abs_of_pos (mul_pos hy2_p hz2_p)]
      have hz_bd : |(z - x₀) i| ≤ R' := by
        have := hR hz; rw [Metric.mem_closedBall, dist_eq_norm] at this
        have hi : |(z - x₀) i| ≤ ‖z - x₀‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - x₀) i
        exact hi.trans (this.trans ((le_max_left R 0).trans (by linarith)))
      have hz2_bd : |(z - x₀) 2| ≤ R' := by
        have := hR hz; rw [Metric.mem_closedBall, dist_eq_norm] at this
        have hi : |(z - x₀) 2| ≤ ‖z - x₀‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - x₀) 2
        exact hi.trans (this.trans ((le_max_left R 0).trans (by linarith)))
      have hdiff_i : |(y - x₀) i - (z - x₀) i| ≤ ‖y - z‖ := by
        have : (y - x₀) i - (z - x₀) i = (y - z) i := by simp
        rw [this]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) i
      have hdiff_2 : |(z - x₀) 2 - (y - x₀) 2| ≤ ‖y - z‖ := by
        rw [abs_sub_comm]; have : (y - x₀) 2 - (z - x₀) 2 = (y - z) 2 := by simp
        rw [this]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) 2
      have hnum : |((y - x₀) i - (z - x₀) i) * (z - x₀) 2 + (z - x₀) i * ((z - x₀) 2 - (y - x₀) 2)| ≤ 2 * R' * ‖y - z‖ := by
        calc _ ≤ |(y - x₀) i - (z - x₀) i| * |(z - x₀) 2| + |(z - x₀) i| * |(z - x₀) 2 - (y - x₀) 2| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ ‖y - z‖ * R' + R' * ‖y - z‖ := add_le_add
              (mul_le_mul hdiff_i hz2_bd (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hz_bd hdiff_2 (abs_nonneg _) (by positivity))
          _ = 2 * R' * ‖y - z‖ := by ring
      have hden : ε ^ 2 ≤ (y - x₀) 2 * (z - x₀) 2 := by nlinarith
      calc ε * |((y - x₀) i - (z - x₀) i) * (z - x₀) 2 + (z - x₀) i * ((z - x₀) 2 - (y - x₀) 2)| / ((y - x₀) 2 * (z - x₀) 2)
          ≤ ε * (2 * R' * ‖y - z‖) / ε ^ 2 := div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hnum hε_pos.le) (by positivity) hden
        _ = LΦ * ‖y - z‖ := by dsimp only [LΦ]; field_simp [hε_pos.ne']
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨by simpa [Φ, Real.dist_eq] using hcoord_lip 0, by simpa [Φ, Real.dist_eq] using hcoord_lip 1⟩
  set C : ℝ := LΦ * (2 * Real.pi)
  have hC_pos : 0 < C := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 2 / δ ^ 2)
  have hN_pos : 0 < N := by
    by_contra h0; push_neg at h0; simp [Nat.le_zero.mp h0] at hN; linarith [div_pos (sq_pos_of_pos hC_pos) (sq_pos_of_pos hδ_pos)]
  classical
  have hcov' : Icc (-δ) δ ×ˢ Icc (-δ) δ ⊆
      ⋃ k ∈ Finset.range N,
        let A := {p ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ | ∃ τ ∈ Icc ((k : ℝ) * (2 * Real.pi) / N) (((k : ℝ) + 1) * (2 * Real.pi) / N), Γ τ = Pmap p}
        if h : A.Nonempty then Metric.closedBall h.choose (C / N) else ∅ := by
    intro p hp
    obtain ⟨τ, hτ_mem, hτ_eq⟩ := hall (Pmap p) (hρ_spec p hp).2
    set k : ℕ := min (Nat.floor (τ * (N : ℝ) / (2 * Real.pi))) (N - 1)
    have hk_lt : k < N := by omega
    have hτ_k : τ ∈ Icc ((k : ℝ) * (2 * Real.pi) / N) (((k : ℝ) + 1) * (2 * Real.pi) / N) := by
      have hN_p : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have h2pi := Real.two_pi_pos
      by_cases hfl : Nat.floor (τ * (N : ℝ) / (2 * Real.pi)) ≤ N - 1
      · have hk_eq : k = Nat.floor (τ * (N : ℝ) / (2 * Real.pi)) := min_eq_left hfl
        rw [hk_eq]
        constructor
        · have hτ_nn : 0 ≤ τ := hτ_mem.1
          rw [div_le_iff₀ hN_p]; have := (le_div_iff₀ h2pi).mp (Nat.floor_le (div_nonneg (mul_nonneg hτ_nn hN_p.le) h2pi.le)); linarith
        · rw [le_div_iff₀ hN_p]; have := (div_lt_iff₀ h2pi).mp (Nat.lt_floor_add_one (τ * N / (2 * Real.pi))); linarith
      · push_neg at hfl
        have hk_eq : k = N - 1 := min_eq_right hfl.le
        rw [hk_eq]
        have hτ_ge : ((N - 1 : ℕ) : ℝ) ≤ τ * (N : ℝ) / (2 * Real.pi) := by
          have h1 : (N : ℝ) ≤ (Nat.floor (τ * (N : ℝ) / (2 * Real.pi)) : ℝ) := by exact_mod_cast (by omega : N ≤ Nat.floor (τ * (N : ℝ) / (2 * Real.pi)))
          have h2 := Nat.floor_le (div_nonneg (mul_nonneg hτ_mem.1 hN_p.le) h2pi.le)
          have h3 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ N by omega)]; norm_num
          linarith only [h1, h2, h3]
        constructor
        · rw [div_le_iff₀ hN_p]; have := (le_div_iff₀ h2pi).mp hτ_ge; linarith
        · rw [show ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) by rw [Nat.cast_sub (show 1 ≤ N by omega)]; ring,
            mul_div_cancel_left₀ _ hN_p.ne']; exact hτ_mem.2
    refine mem_biUnion (Finset.mem_range.mpr hk_lt) ?_
    set A := {q ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ | ∃ σ ∈ Icc ((k : ℝ) * (2 * Real.pi) / N) (((k : ℝ) + 1) * (2 * Real.pi) / N), Γ σ = Pmap q}
    have hAne : A.Nonempty := ⟨p, hp, τ, hτ_k, hτ_eq⟩
    rw [dif_pos hAne]
    obtain ⟨hq_mem, σ, hσ_k, hσ_eq⟩ := hAne.choose_spec
    rw [Metric.mem_closedBall, ← hΦ_inv p hp, ← hΦ_inv hAne.choose hq_mem, ← hτ_eq, ← hσ_eq]
    have h1 := hΦ_lip (Γ τ) (Γ σ) (hsub ⟨τ, hτ_mem, rfl⟩)
      (hsub ⟨σ, ⟨(by positivity : 0 ≤ (k : ℝ) * (2 * Real.pi) / N).trans hσ_k.1,
        hσ_k.2.trans (by rw [div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]; nlinarith [Real.two_pi_pos, (show ((k : ℝ) + 1) ≤ N by exact_mod_cast hk_lt)])⟩, rfl⟩)
      (by rw [hτ_eq]; simp [Pmap, dir, e, PiLp.single_apply]; nlinarith [(hρ_spec p hp).1, hε_pos])
      (by rw [hσ_eq]; simp [Pmap, dir, e, PiLp.single_apply]; nlinarith [(hρ_spec hAne.choose hq_mem).1, hε_pos])
    have hdist_τσ : |τ - σ| ≤ (2 * Real.pi) / N := by
      have hsub_len : ((k : ℝ) + 1) * (2 * Real.pi) / N - (k : ℝ) * (2 * Real.pi) / N = (2 * Real.pi) / N := by ring
      rw [abs_le]; constructor <;> linarith [hτ_k.1, hτ_k.2, hσ_k.1, hσ_k.2]
    exact h1.trans (mul_le_mul_of_nonneg_left ((hLip τ σ).trans hdist_τσ) (by positivity) |>.trans_eq (by dsimp only [C]; ring))
  have hLHS : (volume : Measure (ℝ × ℝ)) (Icc (-δ) δ ×ˢ Icc (-δ) δ) = ENNReal.ofReal ((2 * δ) ^ 2) := by
    rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) from rfl, Measure.prod_prod]
    simp only [Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith only [hδ_pos] : 0 ≤ δ - -δ)]; congr 1; ring
  have hball_vol : ∀ (c : ℝ × ℝ), (volume : Measure (ℝ × ℝ)) (Metric.closedBall c (C / N)) = ENNReal.ofReal ((2 * (C / N)) ^ 2) := fun c => by
    have hCN_nn : 0 ≤ C / (N : ℝ) := div_nonneg hC_pos.le (Nat.cast_nonneg N)
    have heq : Metric.closedBall c (C / N) = Icc (c.1 - C / N) (c.1 + C / N) ×ˢ Icc (c.2 - C / N) (c.2 + C / N) := by
      ext q; simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le, mem_prod, mem_Icc]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨⟨by linarith only [h1.1], by linarith only [h1.2]⟩, ⟨by linarith only [h2.1], by linarith only [h2.2]⟩⟩
    rw [heq, show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) from rfl, Measure.prod_prod]
    simp only [Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith only [hCN_nn] : 0 ≤ c.1 + C / N - (c.1 - C / N))]; congr 1; ring
  have hle_vol := (measure_mono (μ := (volume : Measure (ℝ × ℝ))) hcov').trans (measure_biUnion_finset_le _ _)
  have hRHS : ∑ k ∈ Finset.range N, (volume : Measure (ℝ × ℝ))
      (if h : ({q ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ | ∃ σ ∈ Icc ((k : ℝ) * (2 * Real.pi) / N) (((k : ℝ) + 1) * (2 * Real.pi) / N), Γ σ = Pmap q}).Nonempty
        then Metric.closedBall h.choose (C / N) else ∅) ≤ ENNReal.ofReal (4 * C ^ 2 / N) := by
    calc _ ≤ ∑ _ ∈ Finset.range N, ENNReal.ofReal ((2 * (C / N)) ^ 2) :=
          Finset.sum_le_sum fun k _ => by split_ifs <;> [exact (hball_vol _).le; simp]
      _ = (N : ENNReal) * ENNReal.ofReal ((2 * (C / N)) ^ 2) := by simp
      _ = ENNReal.ofReal (4 * C ^ 2 / N) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          congr 1; field_simp [(Nat.cast_pos.mpr hN_pos).ne']; ring
  have hvol_ineq : (2 * δ) ^ 2 ≤ 4 * C ^ 2 / N :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hLHS ▸ hle_vol.trans hRHS)
  have hN_p : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have := (div_lt_iff₀ (sq_pos_of_pos hδ_pos)).mp hN
  have := (le_div_iff₀ hN_p).mp hvol_ineq
  linarith
end PlanarityA
section ConvexPolar
lemma exists_angle_lift_C1_Ioo {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {x y x' y' : ℝ → ℝ}
    (hxd : ∀ t ∈ Ioo a b, HasDerivAt x (x' t) t)
    (hyd : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hx'c : ContinuousOn x' (Ioo a b))
    (hy'c : ContinuousOn y' (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, (x t) ^ 2 + (y t) ^ 2 = 1) :
    ∃ θ : ℝ → ℝ,
      (∀ t ∈ Ioo a b, HasDerivAt θ (x t * y' t - y t * x' t) t) ∧
      (∀ t ∈ Ioo a b, x t = Real.cos (θ t) ∧ y t = Real.sin (θ t)) := by
  let ω : ℝ → ℝ := fun t => x t * y' t - y t * x' t
  have hxc : ContinuousOn x (Ioo a b) := fun t ht => (hxd t ht).continuousAt.continuousWithinAt
  have hyc : ContinuousOn y (Ioo a b) := fun t ht => (hyd t ht).continuousAt.continuousWithinAt
  have hωc : ContinuousOn ω (Ioo a b) := (hxc.mul hy'c).sub (hyc.mul hx'c)
  let z₀ : ℂ := ⟨x t₀, y t₀⟩
  have hz₀_n : ‖z₀‖ = 1 := by
    have hsq : ‖z₀‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simpa [z₀, sq] using hunit t₀ ht₀
    nlinarith [norm_nonneg z₀]
  let θ₀ : ℝ := Complex.arg z₀
  have hθ₀ : x t₀ = Real.cos θ₀ ∧ y t₀ = Real.sin θ₀ := by
    have h := Complex.norm_mul_cos_arg z₀
    have h2 := Complex.norm_mul_sin_arg z₀
    rw [hz₀_n, one_mul] at h h2
    exact ⟨h.symm, h2.symm⟩
  let θ : ℝ → ℝ := fun t => θ₀ + ∫ s in t₀..t, ω s
  have hθd : ∀ t ∈ Ioo a b, HasDerivAt θ (ω t) t := fun t ht => by
    have hsub : Icc (min t₀ t) (max t₀ t) ⊆ Ioo a b := fun s hs =>
      ⟨lt_of_lt_of_le (lt_min ht₀.1 ht.1) hs.1, lt_of_le_of_lt hs.2 (max_lt ht₀.2 ht.2)⟩
    have hInt : IntervalIntegrable ω volume t₀ t :=
      (hωc.mono (by rw [uIcc]; exact hsub)).intervalIntegrable
    have hcontAt : ContinuousAt ω t := hωc.continuousAt (isOpen_Ioo.mem_nhds ht)
    have hsm : StronglyMeasurableAtFilter ω (𝓝 t) volume := by
      have := hωc.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Ioo t
      rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ht)] at this
    have hprim := intervalIntegral.integral_hasDerivAt_right hInt hsm hcontAt
    exact ((hasDerivAt_const t θ₀).add hprim).congr_deriv (zero_add _)
  let f : ℝ → ℝ := fun t => x t * Real.cos (θ t) + y t * Real.sin (θ t)
  let g : ℝ → ℝ := fun t => y t * Real.cos (θ t) - x t * Real.sin (θ t)
  have hxy_orth : ∀ t ∈ Ioo a b, x t * x' t + y t * y' t = 0 := fun t ht => by
    have hd : HasDerivAt (fun s => (x s) ^ 2 + (y s) ^ 2) (2 * (x t * x' t + y t * y' t)) t :=
      (((hxd t ht).pow 2).add ((hyd t ht).pow 2)).congr_deriv (by ring)
    have hz := hd.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => hunit s hs))
    linarith
  have hfd : ∀ t ∈ Ioo a b, HasDerivAt f 0 t := fun t ht => by
    refine (((hxd t ht).mul ((Real.hasDerivAt_cos (θ t)).comp t (hθd t ht))).add
      ((hyd t ht).mul ((Real.hasDerivAt_sin (θ t)).comp t (hθd t ht)))).congr_deriv ?_
    dsimp only [ω]
    have hu := hunit t ht; have ho := hxy_orth t ht
    set ωt : ℝ := x t * y' t - y t * x' t
    have h1 : x' t = -ωt * y t := by dsimp only [ωt]; linear_combination -x' t * hu + x t * ho
    have h2 : y' t = ωt * x t := by dsimp only [ωt]; linear_combination -y' t * hu + y t * ho
    dsimp only [Function.comp_apply]; rw [h1, h2]; ring
  have hgd : ∀ t ∈ Ioo a b, HasDerivAt g 0 t := fun t ht => by
    refine (((hyd t ht).mul ((Real.hasDerivAt_cos (θ t)).comp t (hθd t ht))).sub
      ((hxd t ht).mul ((Real.hasDerivAt_sin (θ t)).comp t (hθd t ht)))).congr_deriv ?_
    dsimp only [ω]
    have hu := hunit t ht; have ho := hxy_orth t ht
    set ωt : ℝ := x t * y' t - y t * x' t
    have h1 : x' t = -ωt * y t := by dsimp only [ωt]; linear_combination -x' t * hu + x t * ho
    have h2 : y' t = ωt * x t := by dsimp only [ωt]; linear_combination -y' t * hu + y t * ho
    dsimp only [Function.comp_apply]; rw [h1, h2]; ring
  have hf_eq : ∀ t ∈ Ioo a b, f t = 1 := fun t ht => by
    have hc := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hfd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hfd s hs).deriv) ht ht₀
    have h0 : f t₀ = 1 := by dsimp only [f]; dsimp only [θ]; simp only [intervalIntegral.integral_same, add_zero]; rw [← hθ₀.1, ← hθ₀.2]; nlinarith [hunit t₀ ht₀]
    rw [hc, h0]
  have hg_eq : ∀ t ∈ Ioo a b, g t = 0 := fun t ht => by
    have hc := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hgd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hgd s hs).deriv) ht ht₀
    have h0 : g t₀ = 0 := by dsimp only [g]; dsimp only [θ]; simp only [intervalIntegral.integral_same, add_zero]; rw [← hθ₀.1, ← hθ₀.2]; ring
    rw [hc, h0]
  refine ⟨θ, hθd, fun t ht => ?_⟩
  have hf1 := hf_eq t ht; have hg0 := hg_eq t ht
  dsimp only [f, g] at hf1 hg0
  have hcs := Real.cos_sq_add_sin_sq (θ t)
  have he1 : x t - Real.cos (θ t) = 0 := by
    have hsq : (x t - Real.cos (θ t)) ^ 2 + (y t - Real.sin (θ t)) ^ 2 = 0 := by
      nlinarith [hunit t ht, hcs, hf1]
    nlinarith [sq_nonneg (x t - Real.cos (θ t)), sq_nonneg (y t - Real.sin (θ t)), hsq]
  have he2 : y t - Real.sin (θ t) = 0 := by
    have hsq : (x t - Real.cos (θ t)) ^ 2 + (y t - Real.sin (θ t)) ^ 2 = 0 := by
      nlinarith [hunit t ht, hcs, hf1]
    nlinarith [sq_nonneg (x t - Real.cos (θ t)), sq_nonneg (y t - Real.sin (θ t)), hsq]
  exact ⟨sub_eq_zero.mp he1, sub_eq_zero.mp he2⟩
lemma strictMonoOrAnti_of_continuousOn_injOn {S : Set ℝ} (hS : Convex ℝ S) {f : ℝ → ℝ}
    (hc : ContinuousOn f S) (hinj : Set.InjOn f S) :
    StrictMonoOn f S ∨ StrictAntiOn f S := by
  have hno_mid : ∀ a b c, a ∈ S → b ∈ S → c ∈ S → a < b → b < c →
      (f a < f b ∧ f b < f c) ∨ (f c < f b ∧ f b < f a) := by
    intro a b c ha hb hc' hab hbc
    have hne1 : f a ≠ f b := fun h => hab.ne (hinj ha hb h)
    have hne2 : f b ≠ f c := fun h => hbc.ne (hinj hb hc' h)
    have hne3 : f a ≠ f c := fun h => (hab.trans hbc).ne (hinj ha hc' h)
    rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exfalso
      rcases lt_or_gt_of_ne hne3 with h3 | h3
      · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hab.le (hc.mono (hS.ordConnected.out ha hb)) ⟨h3.le, h2.le⟩
        have : t = c := hinj (hS.ordConnected.out ha hb ht) hc' hft
        linarith [ht.2]
      · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hbc.le (hc.mono (hS.ordConnected.out hb hc')) ⟨h3.le, h1.le⟩
        have : t = a := hinj (hS.ordConnected.out hb hc' ht) ha hft
        linarith [ht.1]
    · exfalso
      rcases lt_or_gt_of_ne hne3 with h3 | h3
      · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hbc.le (hc.mono (hS.ordConnected.out hb hc')) ⟨h1.le, h3.le⟩
        have : t = a := hinj (hS.ordConnected.out hb hc' ht) ha hft
        linarith [ht.1]
      · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hab.le (hc.mono (hS.ordConnected.out ha hb)) ⟨h2.le, h3.le⟩
        have : t = c := hinj (hS.ordConnected.out ha hb ht) hc' hft
        linarith [ht.2]
    · exact Or.inr ⟨h2, h1⟩
  by_cases hex : ∃ a b, a ∈ S ∧ b ∈ S ∧ a < b
  · obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ := hex
    have hcomp : ∀ x y z w, x ∈ S → y ∈ S → z ∈ S → w ∈ S → x < y → z < w → (f x < f y ↔ f z < f w) := by
      have hsame_l : ∀ p q r, p ∈ S → q ∈ S → r ∈ S → p < q → q < r → (f p < f q ↔ f q < f r) := fun p q r hp hq hr h1 h2 => by
        rcases hno_mid p q r hp hq hr h1 h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;> intro _ <;> linarith
      have hsame_a : ∀ p q r, p ∈ S → q ∈ S → r ∈ S → p < q → p < r → (f p < f q ↔ f p < f r) := fun p q r hp hq hr h1 h2 => by
        rcases lt_trichotomy q r with hqr | rfl | hrq
        · have h := hsame_l p q r hp hq hr h1 hqr
          constructor <;> intro hi
          · exact hi.trans (h.mp hi)
          · by_contra hn; push_neg at hn
            have hqp : f q < f p := lt_of_le_of_ne hn (fun heq => h1.ne' (hinj hq hp heq))
            have hrq : f r < f q := by
              rcases hno_mid p q r hp hq hr h1 hqr with ⟨h', _⟩ | ⟨h', _⟩
              · linarith
              · exact h'
            linarith
        · exact Iff.rfl
        · have h := hsame_l p r q hp hr hq h2 hrq
          constructor <;> intro hi
          · by_contra hn; push_neg at hn
            have hlt : f r < f p := lt_of_le_of_ne hn (fun heq => h2.ne' (hinj hr hp heq))
            have : f q < f r := by linarith [(hno_mid p r q hp hr hq h2 hrq).resolve_left (fun ⟨h', _⟩ => by linarith)]
            linarith
          · exact hi.trans (h.mp hi)
      intro x y z w hx hy hz hw hxy hzw
      let hi := max y w
      have hhi : hi ∈ S := by dsimp only [hi]; rcases max_choice y w with h | h <;> rwa [h]
      have h1 : f x < f y ↔ f x < f hi := by
        dsimp only [hi]; rcases max_choice y w with h | h
        · rw [h]
        · rw [h]; exact hsame_a x y w hx hy hw hxy (lt_of_lt_of_le hxy (h ▸ le_max_left y w))
      have h2 : f z < f w ↔ f z < f hi := by
        dsimp only [hi]; rcases max_choice y w with h | h
        · rw [h]; exact hsame_a z w y hz hw hy hzw (lt_of_lt_of_le hzw (h ▸ le_max_right y w))
        · rw [h]
      have hsame_r : ∀ p q r, p ∈ S → q ∈ S → r ∈ S → p < r → q < r → (f p < f r ↔ f q < f r) := fun p q r hp hq hr h1 h2 => by
        rcases lt_trichotomy p q with hpq | rfl | hqp
        · have h := hsame_l p q r hp hq hr hpq h2
          constructor <;> intro hh
          · rcases hno_mid p q r hp hq hr hpq h2 with ⟨_, hb⟩ | ⟨ha, _⟩ <;> [exact hb; linarith]
          · exact (h.mpr hh).trans hh
        · exact Iff.rfl
        · have h := hsame_l q p r hq hp hr hqp h1
          constructor <;> intro hh
          · exact (h.mpr hh).trans hh
          · rcases hno_mid q p r hq hp hr hqp h1 with ⟨_, hb⟩ | ⟨ha, _⟩ <;> [exact hb; linarith]
      rw [h1, h2]
      exact hsame_r x z hi hx hz hhi (lt_of_lt_of_le hxy (le_max_left y w)) (lt_of_lt_of_le hzw (le_max_right y w))
    rcases lt_or_gt_of_ne (fun h => hab₀.ne (hinj ha₀ hb₀ h)) with hinc | hdec
    · exact Or.inl fun x hx y hy hxy => (hcomp x y a₀ b₀ hx hy ha₀ hb₀ hxy hab₀).mpr hinc
    · exact Or.inr fun x hx y hy hxy => lt_of_le_of_ne
        (not_lt.mp fun h => not_lt.mpr hdec.le ((hcomp x y a₀ b₀ hx hy ha₀ hb₀ hxy hab₀).mp h))
        (fun h => hxy.ne' (hinj hy hx h))
  · push_neg at hex
    exact Or.inl fun x hx y hy hxy => absurd hxy (not_lt_of_ge (hex x y hx hy))
lemma eq_add_int_mul_two_pi_of_cos_sin {a b : ℝ}
    (hc : Real.cos a = Real.cos b) (hs : Real.sin a = Real.sin b) :
    ∃ k : ℤ, a = b + (k : ℝ) * (2 * Real.pi) := by
  have hsub : Real.cos (a - b) = 1 := by rw [Real.cos_sub, hc, hs]; linarith [Real.cos_sq_add_sin_sq b]
  rw [Real.cos_eq_one_iff] at hsub
  obtain ⟨k, hk⟩ := hsub
  exact ⟨k, by linarith⟩
set_option maxHeartbeats 400000 in
private lemma support_fun_props {m : ℕ} (e₁ e₂₀ : EuclideanSpace ℝ (Fin m))
    (he₁ : ‖e₁‖ = 1) (he₂₀ : ‖e₂₀‖ = 1) (h12₀ : inner ℝ e₁ e₂₀ = 0)
    (Γ : ℝ → EuclideanSpace ℝ (Fin m)) (hΓ_cont : Continuous Γ)
    (hΓ_per : Function.Periodic Γ (2 * Real.pi))
    (nvec : ℝ → EuclideanSpace ℝ (Fin m)) (hnvec : ∀ α, nvec α = Real.cos α • e₁ + Real.sin α • e₂₀)
    (h : ℝ → ℝ → ℝ) (hh : ∀ α s, h α s = inner ℝ (nvec α) (Γ s))
    (M : ℝ → ℝ) (hM : ∀ α, M α = sSup (h α '' Icc 0 (2 * Real.pi))) :
    (∀ α, ‖nvec α‖ = 1) ∧
    Continuous (Function.uncurry h) ∧
    (∀ α, Function.Periodic (h α) (2 * Real.pi)) ∧
    (∀ α s, h α s ≤ M α) ∧
    (∀ α, ∃ s ∈ Icc (0 : ℝ) (2 * Real.pi), h α s = M α) ∧
    Continuous M := by
  have h2pi := Real.two_pi_pos
  have hnvec_norm : ∀ α, ‖nvec α‖ = 1 := fun α => by
    have hsq : ‖nvec α‖ ^ 2 = 1 := by
      rw [hnvec α, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he₁, he₂₀, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, h12₀]
      linarith only [Real.cos_sq_add_sin_sq α]
    nlinarith only [norm_nonneg (nvec α), hsq]
  have hh_eq : Function.uncurry h = fun p : ℝ × ℝ => inner ℝ (Real.cos p.1 • e₁ + Real.sin p.1 • e₂₀) (Γ p.2) :=
    funext fun p => by dsimp only [Function.uncurry]; rw [hh p.1 p.2, hnvec p.1]
  have hh_cont : Continuous (Function.uncurry h) := by
    rw [hh_eq]
    exact ((Real.continuous_cos.comp continuous_fst).smul continuous_const |>.add
      ((Real.continuous_sin.comp continuous_fst).smul continuous_const)).inner
      (hΓ_cont.comp continuous_snd)
  have hh_per : ∀ α, Function.Periodic (h α) (2 * Real.pi) := fun α s => by
    rw [hh α, hh α, hΓ_per s]
  have hM_le : ∀ α s, h α s ≤ M α := fun α s => by
    let k : ℤ := ⌊s / (2 * Real.pi)⌋
    let s' : ℝ := s - (k : ℝ) * (2 * Real.pi)
    have hpe : h α s' = h α s := by
      have hx : s' = s + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by dsimp only [s']; push_cast; ring
      rw [hx]; exact (hh_per α).int_mul (-k) s
    have hs'_m : s' ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (s / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (s / (2 * Real.pi)))
      exact ⟨by dsimp only [s']; linarith only [h1], by dsimp only [s']; linarith only [h2]⟩
    rw [← hpe, hM α]
    have hc_α : Continuous (fun t => h α t) := hh_cont.comp (continuous_const.prodMk continuous_id)
    exact le_csSup (isCompact_Icc.image hc_α).bddAbove ⟨s', hs'_m, rfl⟩
  have hM_att : ∀ α, ∃ s ∈ Icc (0 : ℝ) (2 * Real.pi), h α s = M α := fun α => by
    have hc_α : Continuous (fun t => h α t) := hh_cont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨s, hs, heq⟩ := (isCompact_Icc.image hc_α).sSup_mem
      ⟨h α 0, 0, ⟨le_rfl, h2pi.le⟩, rfl⟩
    exact ⟨s, hs, by rw [hM α]; exact heq⟩
  have hM_cont : Continuous M := by
    rw [Metric.continuous_iff]
    intro α ε hε
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hΓ_cont.continuousOn
    set C := max B 0 + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨ε / (2 * C), by positivity, fun β hβ => ?_⟩
    have hdiff_h : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), |h β s - h α s| < ε := fun s hs => by
      rw [hh β s, hh α s, ← inner_sub_left]
      calc |inner ℝ (nvec β - nvec α) (Γ s)| ≤ ‖nvec β - nvec α‖ * ‖Γ s‖ := abs_real_inner_le_norm _ _
        _ ≤ (|Real.cos β - Real.cos α| + |Real.sin β - Real.sin α|) * C := by
            refine mul_le_mul ?_ ((hB s hs).trans ((le_max_left B 0).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _) (by positivity)
            rw [hnvec β, hnvec α,
              show Real.cos β • e₁ + Real.sin β • e₂₀ - (Real.cos α • e₁ + Real.sin α • e₂₀) =
                (Real.cos β - Real.cos α) • e₁ + (Real.sin β - Real.sin α) • e₂₀ by rw [sub_smul, sub_smul]; abel]
            exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, he₁, he₂₀, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs])
        _ ≤ (|β - α| + |β - α|) * C := by
            refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hC_pos.le
            · simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul β α
            · simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul β α
        _ < ε := by
          rw [Real.dist_eq] at hβ
          have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mp hβ
          linarith only [h1]
    rw [Real.dist_eq, abs_lt]
    obtain ⟨s₁, hs₁, hm1⟩ := hM_att β
    obtain ⟨s₂, hs₂, hm2⟩ := hM_att α
    exact ⟨by linarith only [hm2, hM_le β s₂, (abs_lt.mp (hdiff_h s₂ hs₂)).1],
           by linarith only [hm1, hM_le α s₁, (abs_lt.mp (hdiff_h s₁ hs₁)).2]⟩
  exact ⟨hnvec_norm, hh_cont, hh_per, hM_le, hM_att, hM_cont⟩
set_option maxHeartbeats 1200000 in
lemma convex_polar_caseA {m : ℕ} (hm : 2 ≤ m) {ψs : H1Per m}
    (hadm : ψs.Admissible) (hlt : ψs.energy < 1) (hpos : 0 < ψs.energy)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    {μ : EuclideanSpace ℝ (Fin m)} {ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hψ'_per : Function.Periodic ψ' (2 * Real.pi))
    (hd1 : ∀ s, HasDerivAt ψs.eval (ψ' s) s)
    (hd2 : ∀ s, HasDerivAt ψ' (-(ψs.energy • ψs.eval s) - forceTerm μ (ψs.eval s)) s)
    (hnz : ∀ s, ψs.eval s ≠ 0)
    (hmean0 : ∫ s in (0 : ℝ)..2 * Real.pi, H1Per.signVec (ψs.eval s) = 0)
    {e₁ e₂₀ : EuclideanSpace ℝ (Fin m)} {μ₀ : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂₀ : ‖e₂₀‖ = 1) (h12₀ : inner ℝ e₁ e₂₀ = 0)
    (hμ₀_pos : 0 < μ₀) (hμ_eq : μ = μ₀ • e₁)
    (hplan : ∀ s, ψs.eval s = inner ℝ e₁ (ψs.eval s) • e₁ + inner ℝ e₂₀ (ψs.eval s) • e₂₀)
    (hplan' : ∀ s, ψ' s = inner ℝ e₁ (ψ' s) • e₁ + inner ℝ e₂₀ (ψ' s) • e₂₀) :
    ∃ (e₂ : EuclideanSpace ℝ (Fin m)) (θ : ℝ → ℝ),
      ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 ∧
      (∀ s, HasDerivAt θ (deriv θ s) s) ∧
      (∀ s, 0 < deriv θ s) ∧
      (∀ s, θ (s + 2 * Real.pi) = θ s + 2 * Real.pi) ∧
      (∀ s, inner ℝ e₁ (ψs.eval s) = ‖ψs.eval s‖ * Real.cos (θ s) ∧
            inner ℝ e₂ (ψs.eval s) = ‖ψs.eval s‖ * Real.sin (θ s)) ∧
      (∀ s, HasDerivAt (fun t => inner ℝ e₁ (ψs.eval t)) (inner ℝ e₁ (ψ' s)) s) ∧
      (∀ s, HasDerivAt (fun t => inner ℝ e₂ (ψs.eval t)) (inner ℝ e₂ (ψ' s)) s) ∧
      (∀ s, HasDerivAt (fun t => inner ℝ e₁ (ψ' t))
        (-ψs.energy * inner ℝ e₁ (ψs.eval s) - μ₀ * (Real.sin (θ s)) ^ 2 / ‖ψs.eval s‖) s) ∧
      (∀ s, HasDerivAt (fun t => inner ℝ e₂ (ψ' t))
        (-ψs.energy * inner ℝ e₂ (ψs.eval s) + μ₀ * (Real.cos (θ s) * Real.sin (θ s)) / ‖ψs.eval s‖) s) ∧
      (∫ s in (0 : ℝ)..2 * Real.pi, Real.cos (θ s) = 0) := by
  have h2pi := Real.two_pi_pos
  let build_polar : ∀ (e₂ : EuclideanSpace ℝ (Fin m)), ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      (∀ s, ψs.eval s = inner ℝ e₁ (ψs.eval s) • e₁ + inner ℝ e₂ (ψs.eval s) • e₂) →
      (∀ s, ψ' s = inner ℝ e₁ (ψ' s) • e₁ + inner ℝ e₂ (ψ' s) • e₂) →
      ∃ θ : ℝ → ℝ,
        (∀ s, HasDerivAt θ (deriv θ s) s) ∧
        (∀ s, HasDerivAt (fun t => ‖ψs.eval t‖ ^ 2 * deriv θ t) (μ₀ * Real.sin (θ s)) s) ∧
        (∀ s, inner ℝ e₁ (ψs.eval s) = ‖ψs.eval s‖ * Real.cos (θ s) ∧
              inner ℝ e₂ (ψs.eval s) = ‖ψs.eval s‖ * Real.sin (θ s)) ∧
        (∀ s, HasDerivAt (fun t => inner ℝ e₁ (ψs.eval t)) (inner ℝ e₁ (ψ' s)) s) ∧
        (∀ s, HasDerivAt (fun t => inner ℝ e₂ (ψs.eval t)) (inner ℝ e₂ (ψ' s)) s) ∧
        (∀ s, HasDerivAt (fun t => inner ℝ e₁ (ψ' t))
          (-ψs.energy * inner ℝ e₁ (ψs.eval s) - μ₀ * (Real.sin (θ s)) ^ 2 / ‖ψs.eval s‖) s) ∧
        (∀ s, HasDerivAt (fun t => inner ℝ e₂ (ψ' t))
          (-ψs.energy * inner ℝ e₂ (ψs.eval s) + μ₀ * (Real.cos (θ s) * Real.sin (θ s)) / ‖ψs.eval s‖) s) ∧
        (∀ s, deriv θ s = (inner ℝ e₁ (ψs.eval s) * inner ℝ e₂ (ψ' s) -
            inner ℝ e₂ (ψs.eval s) * inner ℝ e₁ (ψ' s)) / ‖ψs.eval s‖ ^ 2) := by
    intro e₂ he₂ h12 hp hp'
    let ψ₁ : ℝ → ℝ := fun s => inner ℝ e₁ (ψs.eval s)
    let ψ₂ : ℝ → ℝ := fun s => inner ℝ e₂ (ψs.eval s)
    let ψ₁' : ℝ → ℝ := fun s => inner ℝ e₁ (ψ' s)
    let ψ₂' : ℝ → ℝ := fun s => inner ℝ e₂ (ψ' s)
    let R : ℝ → ℝ := fun s => ‖ψs.eval s‖
    have hR_pos : ∀ s, 0 < R s := fun s => norm_pos_iff.mpr (hnz s)
    have hR_sq : ∀ s, (R s) ^ 2 = (ψ₁ s) ^ 2 + (ψ₂ s) ^ 2 := fun s => by
      dsimp only [R, ψ₁, ψ₂]; conv_lhs => rw [hp s]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he₁, he₂, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, h12]; ring
    have hψ₁_d : ∀ s, HasDerivAt ψ₁ (ψ₁' s) s := fun s => by
      simpa [ψ₁, ψ₁', inner_zero_left] using (hasDerivAt_const s e₁).inner ℝ (hd1 s)
    have hψ₂_d : ∀ s, HasDerivAt ψ₂ (ψ₂' s) s := fun s => by
      simpa [ψ₂, ψ₂', inner_zero_left] using (hasDerivAt_const s e₂).inner ℝ (hd1 s)
    have hψ₁'_d : ∀ s, HasDerivAt ψ₁' (-ψs.energy * ψ₁ s - μ₀ * (ψ₂ s) ^ 2 / (R s) ^ 3) s := fun s => by
      refine ((hasDerivAt_const s e₁).inner ℝ (hd2 s)).congr_deriv ?_
      rw [inner_zero_left, add_zero, inner_sub_right, inner_neg_right, real_inner_smul_right]
      dsimp only [forceTerm]
      have h11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
      rw [real_inner_smul_right, inner_sub_right, hμ_eq, real_inner_smul_right, h11, mul_one,
        H1Per.signVec_of_ne_zero (hnz s), real_inner_smul_right]
      have hRne : R s ≠ 0 := (hR_pos s).ne'
      have hsq := hR_sq s
      dsimp only [R, ψ₁, ψ₂] at hRne hsq ⊢
      rw [real_inner_smul_left, real_inner_smul_right, show inner ℝ (ψs.eval s) e₁ = inner ℝ e₁ (ψs.eval s) from real_inner_comm _ _]
      simp only [real_inner_smul_right]
      field_simp [hRne]
      linear_combination -μ₀ * hsq
    have hψ₂'_d : ∀ s, HasDerivAt ψ₂' (-ψs.energy * ψ₂ s + μ₀ * (ψ₁ s * ψ₂ s) / (R s) ^ 3) s := fun s => by
      refine ((hasDerivAt_const s e₂).inner ℝ (hd2 s)).congr_deriv ?_
      rw [inner_zero_left, add_zero, inner_sub_right, inner_neg_right, real_inner_smul_right]
      dsimp only [forceTerm]
      have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
      rw [real_inner_smul_right, inner_sub_right, hμ_eq, real_inner_smul_right, h21, mul_zero, zero_sub,
        H1Per.signVec_of_ne_zero (hnz s), real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        show inner ℝ (ψs.eval s) e₁ = inner ℝ e₁ (ψs.eval s) from real_inner_comm _ _]
      have hRne : R s ≠ 0 := (hR_pos s).ne'
      dsimp only [R, ψ₁, ψ₂] at hRne ⊢
      simp only [real_inner_smul_right]
      field_simp [hRne]; ring
    let ω : ℝ → ℝ := fun s => (ψ₁ s * ψ₂' s - ψ₂ s * ψ₁' s) / (R s) ^ 2
    have hω_cont : Continuous ω := continuous_iff_continuousAt.mpr fun s =>
      (((hψ₁_d s).continuousAt.mul (hψ₂'_d s).continuousAt).sub
        ((hψ₂_d s).continuousAt.mul (hψ₁'_d s).continuousAt)).div
        ((hd1 s).continuousAt.norm.pow 2) (pow_ne_zero 2 (hR_pos s).ne')
    let z₀ : ℂ := ⟨ψ₁ 0 / R 0, ψ₂ 0 / R 0⟩
    have hz₀_n : ‖z₀‖ = 1 := by
      have hsq : ‖z₀‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [z₀]
        rw [← sq, ← sq, div_pow, div_pow, ← add_div, ← hR_sq 0, div_self (pow_ne_zero 2 (hR_pos 0).ne')]
      nlinarith [norm_nonneg z₀]
    let θ : ℝ → ℝ := fun s => Complex.arg z₀ + ∫ t in (0 : ℝ)..s, ω t
    have hθd : ∀ s, HasDerivAt θ (ω s) s := fun s => by
      exact ((hasDerivAt_const s (Complex.arg z₀)).add
        (intervalIntegral.integral_hasDerivAt_right (hω_cont.intervalIntegrable (μ := volume) 0 s)
          (hω_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hω_cont.continuousAt)).congr_deriv (zero_add _)
    have hθ_deriv : ∀ s, deriv θ s = ω s := fun s => (hθd s).deriv
    let x : ℝ → ℝ := fun s => ψ₁ s / R s
    let y : ℝ → ℝ := fun s => ψ₂ s / R s
    let R' : ℝ → ℝ := fun s => (ψ₁ s * ψ₁' s + ψ₂ s * ψ₂' s) / R s
    have hRd : ∀ s, HasDerivAt R (R' s) s := fun s => by
      have hsq_d : HasDerivAt (fun t => (ψ₁ t) ^ 2 + (ψ₂ t) ^ 2) (2 * (ψ₁ s * ψ₁' s + ψ₂ s * ψ₂' s)) s :=
        (((hψ₁_d s).pow 2).add ((hψ₂_d s).pow 2)).congr_deriv (by ring)
      have hev : R = fun t => Real.sqrt ((ψ₁ t) ^ 2 + (ψ₂ t) ^ 2) := funext fun t => by
        rw [← hR_sq t, Real.sqrt_sq (hR_pos t).le]
      rw [hev]
      exact (hsq_d.sqrt (by rw [← hR_sq s]; exact pow_ne_zero 2 (hR_pos s).ne')).congr_deriv (by
        rw [← hR_sq s, Real.sqrt_sq (hR_pos s).le]; dsimp only [R']; field_simp [(hR_pos s).ne'])
    have hunit : ∀ s, (x s) ^ 2 + (y s) ^ 2 = 1 := fun s => by
      dsimp only [x, y]; rw [div_pow, div_pow, ← add_div, ← hR_sq s, div_self (pow_ne_zero 2 (hR_pos s).ne')]
    have hxd : ∀ s, HasDerivAt x (-ω s * y s) s := fun s =>
      ((hψ₁_d s).div (hRd s) (hR_pos s).ne').congr_deriv (by
        dsimp only [ω, y, R']; have hne := (hR_pos s).ne'; have hsq := hR_sq s
        field_simp [hne]; linear_combination ψ₁' s * hsq)
    have hyd : ∀ s, HasDerivAt y (ω s * x s) s := fun s =>
      ((hψ₂_d s).div (hRd s) (hR_pos s).ne').congr_deriv (by
        dsimp only [ω, x, R']; have hne := (hR_pos s).ne'; have hsq := hR_sq s
        field_simp [hne]; linear_combination ψ₂' s * hsq)
    have hxy_cs : ∀ s, x s = Real.cos (θ s) ∧ y s = Real.sin (θ s) := fun s => by
      let f : ℝ → ℝ := fun t => x t * Real.cos (θ t) + y t * Real.sin (θ t)
      let g : ℝ → ℝ := fun t => y t * Real.cos (θ t) - x t * Real.sin (θ t)
      have hfd : ∀ t, HasDerivAt f 0 t := fun t =>
        (((hxd t).mul ((Real.hasDerivAt_cos (θ t)).comp t (hθd t))).add
          ((hyd t).mul ((Real.hasDerivAt_sin (θ t)).comp t (hθd t)))).congr_deriv (by dsimp only [Function.comp_apply]; ring)
      have hgd : ∀ t, HasDerivAt g 0 t := fun t =>
        (((hyd t).mul ((Real.hasDerivAt_cos (θ t)).comp t (hθd t))).sub
          ((hxd t).mul ((Real.hasDerivAt_sin (θ t)).comp t (hθd t)))).congr_deriv (by dsimp only [Function.comp_apply]; ring)
      have hf1 : f s = 1 := by
        have hc := is_const_of_deriv_eq_zero (fun t => (hfd t).differentiableAt) (fun t => (hfd t).deriv) s 0
        have h0 : f 0 = 1 := by
          dsimp only [f, θ]; simp only [intervalIntegral.integral_same, add_zero]
          have h1 : Real.cos (Complex.arg z₀) = x 0 := by
            have := Complex.norm_mul_cos_arg z₀; rw [hz₀_n, one_mul] at this; exact this
          have h2 : Real.sin (Complex.arg z₀) = y 0 := by
            have := Complex.norm_mul_sin_arg z₀; rw [hz₀_n, one_mul] at this; exact this
          rw [h1, h2]; have hu := hunit 0; linarith only [hu]
        rw [hc, h0]
      have hg0 : g s = 0 := by
        have hc := is_const_of_deriv_eq_zero (fun t => (hgd t).differentiableAt) (fun t => (hgd t).deriv) s 0
        have h0 : g 0 = 0 := by
          dsimp only [g, θ]; simp only [intervalIntegral.integral_same, add_zero]
          have h1 : Real.cos (Complex.arg z₀) = x 0 := by
            have := Complex.norm_mul_cos_arg z₀; rw [hz₀_n, one_mul] at this; exact this
          have h2 : Real.sin (Complex.arg z₀) = y 0 := by
            have := Complex.norm_mul_sin_arg z₀; rw [hz₀_n, one_mul] at this; exact this
          rw [h1, h2]; ring
        rw [hc, h0]
      have hcs := Real.cos_sq_add_sin_sq (θ s); dsimp only [f, g] at hf1 hg0
      have he1 : x s - Real.cos (θ s) = 0 := by
        have hsq : (x s - Real.cos (θ s)) ^ 2 + (y s - Real.sin (θ s)) ^ 2 = 0 := by
          nlinarith [hunit s, hcs, hf1]
        nlinarith [sq_nonneg (x s - Real.cos (θ s)), sq_nonneg (y s - Real.sin (θ s)), hsq]
      have he2 : y s - Real.sin (θ s) = 0 := by
        have hsq : (x s - Real.cos (θ s)) ^ 2 + (y s - Real.sin (θ s)) ^ 2 = 0 := by
          nlinarith [hunit s, hcs, hf1]
        nlinarith [sq_nonneg (x s - Real.cos (θ s)), sq_nonneg (y s - Real.sin (θ s)), hsq]
      exact ⟨sub_eq_zero.mp he1, sub_eq_zero.mp he2⟩
    have hpol : ∀ s, ψ₁ s = R s * Real.cos (θ s) ∧ ψ₂ s = R s * Real.sin (θ s) := fun s =>
      ⟨((div_eq_iff (hR_pos s).ne').mp (hxy_cs s).1).trans (mul_comm _ _),
       ((div_eq_iff (hR_pos s).ne').mp (hxy_cs s).2).trans (mul_comm _ _)⟩
    refine ⟨θ, fun s => hθ_deriv s ▸ hθd s, fun s => ?_, hpol, hψ₁_d, hψ₂_d, fun s => ?_, fun s => ?_, hθ_deriv⟩
    · have heq : (fun t => (R t) ^ 2 * deriv θ t) = fun t => ψ₁ t * ψ₂' t - ψ₂ t * ψ₁' t := funext fun t => by
        rw [hθ_deriv t]; dsimp only [ω]; exact mul_div_cancel₀ _ (pow_ne_zero 2 (hR_pos t).ne')
      rw [heq]
      refine (((hψ₁_d s).mul (hψ₂'_d s)).sub ((hψ₂_d s).mul (hψ₁'_d s))).congr_deriv ?_
      have hne := (hR_pos s).ne'; have hsq := hR_sq s
      have h2s := (hpol s).2
      have hterm : ψ₁ s * (-ψs.energy * ψ₂ s + μ₀ * (ψ₁ s * ψ₂ s) / R s ^ 3) -
          ψ₂ s * (-ψs.energy * ψ₁ s - μ₀ * ψ₂ s ^ 2 / R s ^ 3) = μ₀ * ψ₂ s / R s := by
        field_simp [hne]; linear_combination -μ₀ * ψ₂ s * hsq
      calc ψ₁' s * ψ₂' s + ψ₁ s * (-ψs.energy * ψ₂ s + μ₀ * (ψ₁ s * ψ₂ s) / R s ^ 3) -
            (ψ₂' s * ψ₁' s + ψ₂ s * (-ψs.energy * ψ₁ s - μ₀ * ψ₂ s ^ 2 / R s ^ 3))
          = ψ₁ s * (-ψs.energy * ψ₂ s + μ₀ * (ψ₁ s * ψ₂ s) / R s ^ 3) -
            ψ₂ s * (-ψs.energy * ψ₁ s - μ₀ * ψ₂ s ^ 2 / R s ^ 3) := by ring
        _ = μ₀ * ψ₂ s / R s := hterm
        _ = μ₀ * Real.sin (θ s) := by rw [h2s]; field_simp [hne]
    · exact (hψ₁'_d s).congr_deriv (by
        have hne := (hR_pos s).ne'; rw [(hpol s).2]; dsimp only [ψ₁, R] at hne ⊢; field_simp [hne])
    · exact (hψ₂'_d s).congr_deriv (by
        have hne := (hR_pos s).ne'
        change -ψs.energy * ψ₂ s + μ₀ * (ψ₁ s * ψ₂ s) / R s ^ 3 = -ψs.energy * ψ₂ s + μ₀ * (Real.cos (θ s) * Real.sin (θ s)) / R s
        rw [(hpol s).1, (hpol s).2]; field_simp [hne])
  obtain ⟨θ₀, hθ₀d, hJ₀d, hpol₀, hψ₁d, hψ₂d, hψ₁'d, hψ₂'d, hθ₀_deriv⟩ := build_polar e₂₀ he₂₀ h12₀ hplan hplan'
  clear build_polar
  have hnot_1d : ∀ α : ℝ, ¬ (∀ s, inner ℝ (Real.cos α • e₁ + Real.sin α • e₂₀) (ψs.eval s) = 0) := by
    intro α hall
    let v₀ := (-Real.sin α) • e₁ + Real.cos α • e₂₀
    have hv₀ : ‖v₀‖ = 1 := by
      have hsq : ‖v₀‖ ^ 2 = 1 := by
        dsimp only [v₀]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          he₁, he₂₀, mul_one, mul_one, sq_abs, sq_abs,
          real_inner_smul_left, real_inner_smul_right, h12₀]; linarith [Real.cos_sq_add_sin_sq α]
      nlinarith [norm_nonneg v₀]
    have hspan : ∀ s, ψs.eval s = inner ℝ v₀ (ψs.eval s) • v₀ := fun s => by
      have hc0 : Real.cos α * inner ℝ e₁ (ψs.eval s) + Real.sin α * inner ℝ e₂₀ (ψs.eval s) = 0 := by
        have := hall s; rwa [inner_add_left, real_inner_smul_left, real_inner_smul_left] at this
      have hcv : inner ℝ v₀ (ψs.eval s) = -Real.sin α * inner ℝ e₁ (ψs.eval s) + Real.cos α * inner ℝ e₂₀ (ψs.eval s) := by
        dsimp only [v₀]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hcs := Real.cos_sq_add_sin_sq α
      conv_lhs => rw [hplan s]
      rw [hcv]; dsimp only [v₀]; rw [smul_add, smul_smul, smul_smul]
      congr 1
      · congr 1; linear_combination inner ℝ e₁ (ψs.eval s) * (-hcs) + Real.cos α * hc0
      · congr 1; linear_combination inner ℝ e₂₀ (ψs.eval s) * (-hcs) + Real.sin α * hc0
    have hnz_f : ∀ s, inner ℝ v₀ (ψs.eval s) ≠ 0 := fun s hz => hnz s (by rw [hspan s, hz, zero_smul])
    have hc_f : Continuous (fun s => inner ℝ v₀ (ψs.eval s)) := continuous_const.inner ψs.eval_continuous
    have hconst_sgn : (∀ s, 0 < inner ℝ v₀ (ψs.eval s)) ∨ (∀ s, inner ℝ v₀ (ψs.eval s) < 0) := by
      by_cases hp : 0 < inner ℝ v₀ (ψs.eval 0)
      · left; intro s; by_contra hle; push_neg at hle
        have hlt_s := lt_of_le_of_ne hle (hnz_f s)
        obtain ⟨t, _, h0⟩ := intermediate_value_uIcc (a := 0) (b := s) hc_f.continuousOn
          (by rw [Set.mem_uIcc]; exact Or.inr ⟨hlt_s.le, hp.le⟩)
        exact hnz_f t h0
      · right; push_neg at hp; have hn0 := lt_of_le_of_ne hp (hnz_f 0)
        intro s; by_contra hge; push_neg at hge
        have hpos_s := lt_of_le_of_ne hge (hnz_f s).symm
        obtain ⟨t, _, h0⟩ := intermediate_value_uIcc (a := 0) (b := s) hc_f.continuousOn
          (by rw [Set.mem_uIcc]; exact Or.inl ⟨hn0.le, hpos_s.le⟩)
        exact hnz_f t h0
    rcases hconst_sgn with hpf | hnf
    · have : ∫ s in (0 : ℝ)..2 * Real.pi, H1Per.signVec (ψs.eval s) = (2 * Real.pi) • v₀ := by
        rw [intervalIntegral.integral_congr fun s _ => by
          rw [H1Per.signVec_of_ne_zero (hnz s), hspan s, norm_smul, hv₀, mul_one,
            Real.norm_of_nonneg (hpf s).le, smul_smul, inv_mul_cancel₀ (hpf s).ne', one_smul],
          intervalIntegral.integral_const, sub_zero]
      rw [hmean0] at this
      have := congrArg norm this; rw [norm_zero, norm_smul, hv₀, mul_one, Real.norm_of_nonneg h2pi.le] at this; linarith
    · have : ∫ s in (0 : ℝ)..2 * Real.pi, H1Per.signVec (ψs.eval s) = (-(2 * Real.pi)) • v₀ := by
        rw [intervalIntegral.integral_congr fun s _ => by
          rw [H1Per.signVec_of_ne_zero (hnz s), hspan s, norm_smul, hv₀, mul_one,
            Real.norm_of_nonpos (hnf s).le, smul_smul,
            show (-(inner ℝ v₀ (ψs.eval s)))⁻¹ * inner ℝ v₀ (ψs.eval s) = -1 by have hne := (hnf s).ne'; field_simp [hne], neg_one_smul],
          intervalIntegral.integral_const, sub_zero, smul_neg, neg_smul]
      rw [hmean0] at this
      have := congrArg norm this; rw [norm_zero, norm_smul, hv₀, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos h2pi] at this; linarith
  let uA : ℝ → EuclideanSpace ℝ (Fin m) := fun s => H1Per.signVec (ψs.eval s)
  have huA_c : Continuous uA := continuous_iff_continuousAt.mpr fun s =>
    ((ψs.eval_continuous.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr (hnz s))).smul ψs.eval_continuous.continuousAt).congr
      ((ψs.eval_continuous.continuousAt.eventually_ne (hnz s)).mono fun t ht => (H1Per.signVec_of_ne_zero ht).symm)
  have huA_per : Function.Periodic uA (2 * Real.pi) := fun s => by dsimp only [uA]; rw [ψs.eval_periodic s]
  let Γ : ℝ → EuclideanSpace ℝ (Fin m) := fun s => ∫ t in (0 : ℝ)..s, uA t
  have hΓ_d : ∀ s, HasDerivAt Γ (uA s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (huA_c.intervalIntegrable 0 s) (huA_c.stronglyMeasurableAtFilter _ _) huA_c.continuousAt
  have hΓ_per : Function.Periodic Γ (2 * Real.pi) := fun s => by
    dsimp only [Γ]
    rw [← intervalIntegral.integral_add_adjacent_intervals (huA_c.intervalIntegrable 0 (2 * Real.pi)) (huA_c.intervalIntegrable (2 * Real.pi) (s + 2 * Real.pi)),
      hmean0, zero_add]
    simpa [zero_add] using (intervalIntegral.integral_comp_add_right uA (2 * Real.pi) (a := 0) (b := s)).symm.trans
      (intervalIntegral.integral_congr fun x _ => huA_per x)
  let nvec : ℝ → EuclideanSpace ℝ (Fin m) := fun α => Real.cos α • e₁ + Real.sin α • e₂₀
  let h : ℝ → ℝ → ℝ := fun α s => inner ℝ (nvec α) (Γ s)
  let M : ℝ → ℝ := fun α => sSup (h α '' Icc 0 (2 * Real.pi))
  obtain ⟨hnvec_norm, hh_cont, hh_per, hM_le, hM_att, hM_cont⟩ :=
    support_fun_props e₁ e₂₀ he₁ he₂₀ h12₀ Γ (continuous_iff_continuousAt.mpr fun s => (hΓ_d s).continuousAt) hΓ_per
      nvec (fun _ => rfl) h (fun _ _ => rfl) M (fun _ => rfl)
  have hhd : ∀ α s, HasDerivAt (h α) (Real.cos (θ₀ s - α)) s := fun α s => by
    refine ((hasDerivAt_const s (nvec α)).inner ℝ (hΓ_d s)).congr_deriv ?_
    rw [inner_zero_left, add_zero]; dsimp only [uA, nvec]
    rw [H1Per.signVec_of_ne_zero (hnz s), inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, (hpol₀ s).1, (hpol₀ s).2, Real.cos_sub]
    field_simp [(norm_pos_iff.mpr (hnz s)).ne']
  have hno_ds : ∀ α s₁ s₂, h α s₁ = M α → h α s₂ = M α → ∃ k : ℤ, s₂ = s₁ + (k : ℝ) * (2 * Real.pi) := by
    intro α s₁ s₂ hm1 hm2
    by_contra hnot
    let k0 : ℤ := ⌊(s₂ - s₁) / (2 * Real.pi)⌋
    let b0 : ℝ := (s₂ - s₁) - (k0 : ℝ) * (2 * Real.pi)
    have hb0_m : b0 ∈ Ico 0 (2 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le ((s₂ - s₁) / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((s₂ - s₁) / (2 * Real.pi)))
      exact ⟨by dsimp only [b0]; linarith only [h1], by dsimp only [b0]; linarith only [h2]⟩
    have hb0_pos : 0 < b0 := lt_of_le_of_ne hb0_m.1 fun h0 => by
      apply hnot
      exact ⟨k0, by dsimp only [b0] at h0; linarith only [h0]⟩
    let t₀ := s₁ - (2 * Real.pi - b0) / 2
    let a := (2 * Real.pi - b0) / 2
    let b := (2 * Real.pi + b0) / 2
    have ha_m : a ∈ Ioo 0 (2 * Real.pi) := ⟨by dsimp only [a]; linarith only [hb0_m.2], by dsimp only [a]; linarith only [hb0_pos, h2pi]⟩
    have hb_m : b ∈ Ioo 0 (2 * Real.pi) := ⟨by dsimp only [b]; linarith only [h2pi, hb0_pos], by dsimp only [b]; linarith only [hb0_m.2]⟩
    have hab : a < b := by dsimp only [a, b]; linarith only [hb0_pos]
    let hψ_shift : H1Per m := ψs.shift t₀
    have hadm_sh : hψ_shift.Admissible := hadm.shift t₀
    have hmin_sh : ∀ ψ : H1Per m, ψ.Admissible → hψ_shift.energy ≤ ψ.energy := fun ψ hψ => by
      change (ψs.shift t₀).energy ≤ ψ.energy; rw [H1Per.shift_energy]; exact hmin ψ hψ
    have hhd1_sh : ∀ s ∈ Ioo 0 (2 * Real.pi), HasDerivAt hψ_shift.eval (ψ' (s + t₀)) s := fun s _ => by
      have heq : hψ_shift.eval = fun x => ψs.eval (x + t₀) := funext fun x => H1Per.shift_eval ψs t₀ x
      rw [heq]; simpa [Function.comp_def, one_smul] using HasDerivAt.scomp (𝕜 := ℝ) s (hd1 (s + t₀)) ((hasDerivAt_id s).add_const t₀)
    have hhd2_sh : ∀ s ∈ Ioo 0 (2 * Real.pi), HasDerivAt (fun x => ψ' (x + t₀))
        (-(hψ_shift.energy • hψ_shift.eval s) - forceTerm μ (hψ_shift.eval s)) s := fun s _ => by
      change HasDerivAt (fun x => ψ' (x + t₀))
        (-((ψs.shift t₀).energy • (ψs.shift t₀).eval s) - forceTerm μ ((ψs.shift t₀).eval s)) s
      rw [H1Per.shift_energy, H1Per.shift_eval]
      simpa [Function.comp_def, one_smul] using HasDerivAt.scomp (𝕜 := ℝ) s (hd2 (s + t₀)) ((hasDerivAt_id s).add_const t₀)
    have hstat : ∀ s, h α s = M α → inner ℝ (nvec α) (ψs.eval s) = 0 := fun s hms => by
      have hloc : IsLocalMax (h α) s := Eventually.of_forall fun x => by rw [hms]; exact hM_le α x
      have hc0 := hloc.hasDerivAt_eq_zero (hhd α s)
      have heq : inner ℝ (nvec α) (uA s) = Real.cos (θ₀ s - α) := by
        dsimp only [uA, nvec]
        rw [H1Per.signVec_of_ne_zero (hnz s), inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, (hpol₀ s).1, (hpol₀ s).2, Real.cos_sub]
        field_simp [(norm_pos_iff.mpr (hnz s)).ne']
      rw [← heq] at hc0; dsimp only [uA] at hc0
      rw [H1Per.signVec_of_ne_zero (hnz s), real_inner_smul_right] at hc0
      exact (mul_eq_zero.mp hc0).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hnz s)))
    have ha_t : a + t₀ = s₁ := by dsimp only [a, t₀]; ring
    have hb_t : b + t₀ = s₂ + ((-k0 : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [b, t₀, b0]; push_cast; ring
    have hmb : h α (b + t₀) = M α := by
      rw [hb_t, (hh_per α).int_mul (-k0) s₂, hm2]
    have hchord : inner ℝ (nvec α) (∫ s in a..b, uA (s + t₀)) = 0 := by
      have hc1 := intervalIntegral.integral_comp_add_right uA t₀ (a := a) (b := b)
      rw [hc1, show ∫ s in (a + t₀)..(b + t₀), uA s = Γ (b + t₀) - Γ (a + t₀) from
        eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
          (huA_c.intervalIntegrable 0 (a + t₀)) (huA_c.intervalIntegrable (a + t₀) (b + t₀))),
        inner_sub_right]
      change h α (b + t₀) - h α (a + t₀) = 0
      rw [hmb, ha_t, hm1, sub_self]
    have horth := (reflect_minimizer_orth (by omega : 1 ≤ m) (by linarith : Real.pi < 2 * Real.pi) le_rfl hadm_sh
      (by change (ψs.shift t₀).energy < 1; rwa [H1Per.shift_energy])
      (by change 0 < (ψs.shift t₀).energy; rwa [H1Per.shift_energy]) hmin_sh hhd1_sh hhd2_sh
      (fun s _ => by change (ψs.shift t₀).eval s ≠ 0; rw [H1Per.shift_eval]; exact hnz _)
      (⟨rfl, fun s => by change (ψs.shift t₀).eval s ≠ 0; rw [H1Per.shift_eval]; exact hnz _⟩)
      (fun hlt => absurd hlt (lt_irrefl _))
      (huA_c.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun _ => H1Per.signVec_norm_le_one _)
      (Eventually.of_forall fun s _ => by change uA (s + t₀) = H1Per.signVec ((ψs.shift t₀).eval s); dsimp only [uA]; rw [H1Per.shift_eval])
      (by have := intervalIntegral.integral_comp_add_right uA t₀ (a := 0) (b := 2 * Real.pi)
          rw [zero_add, add_comm (2 * Real.pi) t₀, huA_per.intervalIntegral_add_eq t₀ 0, zero_add, hmean0] at this; exact this)
      (hnvec_norm α) ha_m.1.le hab hb_m.2.le ha_m (Or.inl rfl)
      (by change inner ℝ (nvec α) ((ψs.shift t₀).eval a) = 0; rw [H1Per.shift_eval, ha_t]; exact hstat s₁ hm1)
      (by change inner ℝ (nvec α) ((ψs.shift t₀).eval b) = 0; rw [H1Per.shift_eval]; exact hstat (b + t₀) hmb) hchord).1
    exact hnot_1d α fun s => by
      let ks : ℤ := ⌊(s - t₀) / (2 * Real.pi)⌋
      let s' : ℝ := (s - t₀) - (ks : ℝ) * (2 * Real.pi)
      have hm' : s' ∈ Ico 0 (2 * Real.pi) := by
        have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le ((s - t₀) / (2 * Real.pi)))
        have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((s - t₀) / (2 * Real.pi)))
        exact ⟨by dsimp only [s']; linarith only [h1], by dsimp only [s']; linarith only [h2]⟩
      have heq_p : ψs.eval (s' + t₀) = ψs.eval s := by
        have hx : s' + t₀ = s + ((-ks : ℤ) : ℝ) * (2 * Real.pi) := by dsimp only [s']; push_cast; ring
        rw [hx]; exact ψs.eval_periodic.int_mul (-ks) s
      rw [← heq_p]
      by_cases h0 : s' = 0
      · rw [h0]
        exact tendsto_nhds_unique ((continuous_const.inner (ψs.eval_continuous.comp (continuous_id.add continuous_const))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT h2pi) fun x hx => by
            have := horth x hx; change inner ℝ (nvec α) ((ψs.shift t₀).eval x) = 0 at this; rw [H1Per.shift_eval] at this; exact this.symm))
      · have := horth s' ⟨lt_of_le_of_ne hm'.1 (Ne.symm h0), hm'.2⟩
        change inner ℝ (nvec α) ((ψs.shift t₀).eval s') = 0 at this; rwa [H1Per.shift_eval] at this
  have h2nd : ∀ α s, h α s = M α → Real.cos (θ₀ s - α) = 0 ∧ 0 ≤ Real.sin (θ₀ s - α) * deriv θ₀ s := by
    intro α s hms
    have hloc : IsLocalMax (h α) s := Eventually.of_forall fun x => by rw [hms]; exact hM_le α x
    have hc0 : Real.cos (θ₀ s - α) = 0 := hloc.hasDerivAt_eq_zero (hhd α s)
    refine ⟨hc0, ?_⟩
    by_contra hneg; push_neg at hneg
    have hsd : HasDerivAt (fun t => Real.cos (θ₀ t - α)) (-Real.sin (θ₀ s - α) * deriv θ₀ s) s := by
      have h1 : HasDerivAt (fun t => θ₀ t - α) (deriv θ₀ s) s := (hθ₀d s).sub_const α
      exact (Real.hasDerivAt_cos (θ₀ s - α)).comp s h1
    have hlimR := (hasDerivAt_iff_tendsto_slope.mp hsd).mono_left (nhdsWithin_mono s fun x hx => ne_of_gt hx)
    have hev_p : ∀ᶠ t in 𝓝[>] s, 0 < Real.cos (θ₀ t - α) := by
      filter_upwards [hlimR.eventually (lt_mem_nhds (by linarith : 0 < -Real.sin (θ₀ s - α) * deriv θ₀ s)), self_mem_nhdsWithin] with t ht hgt
      rw [slope_def_field, hc0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hgt)] at ht; exact ht
    rw [eventually_nhdsWithin_iff] at hev_p
    obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.mp hev_p
    have hinc := strictMonoOn_of_deriv_pos (convex_Icc s (s + δ / 2))
      (fun t _ => (hhd α t).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht; rw [(hhd α t).deriv]
        exact hδp (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2]) ht.1)
    have hlt' : h α s < h α (s + δ / 2) := hinc ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    linarith [hM_le α (s + δ / 2)]
  have hθ₀_shift : ∃ kA : ℤ, ∀ s, θ₀ (s + 2 * Real.pi) = θ₀ s + (kA : ℝ) * (2 * Real.pi) := by
    have hp := hpol₀ 0; have hp2 := hpol₀ (2 * Real.pi)
    rw [show ψs.eval (2 * Real.pi) = ψs.eval 0 by simpa using ψs.eval_periodic 0] at hp2
    have hc : Real.cos (θ₀ (2 * Real.pi)) = Real.cos (θ₀ 0) :=
      mul_left_cancel₀ (norm_ne_zero_iff.mpr (hnz 0)) (hp2.1.symm.trans hp.1)
    have hs : Real.sin (θ₀ (2 * Real.pi)) = Real.sin (θ₀ 0) :=
      mul_left_cancel₀ (norm_ne_zero_iff.mpr (hnz 0)) (hp2.2.symm.trans hp.2)
    obtain ⟨kA, hkA⟩ := eq_add_int_mul_two_pi_of_cos_sin hc hs
    refine ⟨kA, fun s => ?_⟩
    have hd : ∀ t, HasDerivAt (fun x => θ₀ (x + 2 * Real.pi) - θ₀ x) 0 t := fun t => by
      have h1 : HasDerivAt (fun x => θ₀ (x + 2 * Real.pi)) (deriv θ₀ (t + 2 * Real.pi)) t := by
        simpa [Function.comp_def, one_smul] using HasDerivAt.scomp (𝕜 := ℝ) t (hθ₀d (t + 2 * Real.pi)) ((hasDerivAt_id t).add_const _)
      refine (h1.sub (hθ₀d t)).congr_deriv ?_
      rw [hθ₀_deriv (t + 2 * Real.pi), hθ₀_deriv t, ψs.eval_periodic t, hψ'_per t, sub_self]
    have hc_eq := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
    simp only [zero_add] at hc_eq; linarith
  let sgnα : ℝ → ℝ := fun α => Real.sin (θ₀ (hM_att α).choose - α)
  have hsgn_pm : ∀ α, sgnα α = 1 ∨ sgnα α = -1 := fun α => by
    have hc0 := (h2nd α (hM_att α).choose (hM_att α).choose_spec.2).1
    have hsq : (sgnα α) ^ 2 = 1 := by
      have hcs := Real.cos_sq_add_sin_sq (θ₀ (hM_att α).choose - α)
      rw [hc0] at hcs; dsimp only [sgnα]; linarith only [hcs]
    exact sq_eq_one_iff.mp hsq
  have hsgn_eq_any : ∀ α s, h α s = M α → Real.sin (θ₀ s - α) = sgnα α := fun α s hms => by
    obtain ⟨k, hk⟩ := hno_ds α (hM_att α).choose s (hM_att α).choose_spec.2 hms
    obtain ⟨kA, hkA⟩ := hθ₀_shift
    have hper_k : ∀ (j : ℤ) t, θ₀ (t + (j : ℝ) * (2 * Real.pi)) = θ₀ t + ((j * kA : ℤ) : ℝ) * (2 * Real.pi) := by
      intro j; induction j using Int.induction_on with
      | zero => intro t; simp
      | succ n ih => intro t; push_cast at ih ⊢; rw [show t + ((n : ℝ) + 1) * (2 * Real.pi) = (t + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring, hkA, ih]; ring
      | pred n ih =>
        intro t; push_cast at ih ⊢
        have hstep := hkA (t + (-(n : ℝ) - 1) * (2 * Real.pi))
        rw [show t + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = t + -(n : ℝ) * (2 * Real.pi) by ring] at hstep
        linarith only [hstep, ih t]
    rw [hk, hper_k k, show θ₀ (hM_att α).choose + ((k * kA : ℤ) : ℝ) * (2 * Real.pi) - α =
      (θ₀ (hM_att α).choose - α) + ((k * kA : ℤ) : ℝ) * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
  have hsgn_loc : ∀ α₀, ∀ᶠ α in 𝓝 α₀, sgnα α = sgnα α₀ := by
    intro α₀
    let s₀ := (hM_att α₀).choose
    have hs₀_m : h α₀ s₀ = M α₀ := (hM_att α₀).choose_spec.2
    have hθ_c : Continuous θ₀ := continuous_iff_continuousAt.mpr fun s => (hθ₀d s).continuousAt
    obtain ⟨ε, hε_pos, hε_lt, hε_sin⟩ : ∃ ε > 0, ε < Real.pi / 2 ∧ ∀ s, |s - s₀| < ε → |Real.sin (θ₀ s - α₀) - sgnα α₀| < 1 / 2 := by
      obtain ⟨δ, hδ, hδs⟩ := Metric.continuousAt_iff.mp ((Real.continuous_sin.comp (hθ_c.sub (continuous_const (y := α₀)))).continuousAt (x := s₀)) (1 / 2) (by norm_num)
      refine ⟨min (δ / 2) (Real.pi / 4), lt_min (by linarith) (by linarith [Real.pi_pos]),
        lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]), fun s hs => ?_⟩
      have hs' : dist s s₀ < δ := by
        rw [Real.dist_eq]; linarith only [lt_of_lt_of_le hs (min_le_left _ _), hδ]
      have hres := hδs hs'
      rw [Real.dist_eq] at hres
      exact hres
    let K := Icc (s₀ + ε) (s₀ + 2 * Real.pi - ε)
    have hK_lt : ∀ s ∈ K, h α₀ s < M α₀ := fun s hs => by
      refine lt_of_le_of_ne (hM_le α₀ s) fun heq => ?_
      obtain ⟨k, hk⟩ := hno_ds α₀ s₀ s hs₀_m heq
      have h1 : 0 < (k : ℝ) * (2 * Real.pi) := by linarith [hs.1, hε_pos]
      have h2 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hs.2, hε_pos]
      have hk1 : (0 : ℤ) < k := by exact_mod_cast (by nlinarith [h2pi] : (0 : ℝ) < k)
      have hk2 : k < 1 := by exact_mod_cast (by nlinarith [h2pi] : (k : ℝ) < 1)
      omega
    obtain ⟨sm, hsm, hsm_max⟩ := isCompact_Icc.exists_isMaxOn (s := K) (f := h α₀) ⟨s₀ + ε, le_rfl, by linarith only [hε_lt, Real.pi_pos]⟩
      (hh_cont.comp ((continuous_const (y := α₀)).prodMk continuous_id)).continuousOn
    set gap := M α₀ - h α₀ sm
    have hgap_pos : 0 < gap := sub_pos.mpr (hK_lt sm hsm)
    have hcont_K : ∀ᶠ α in 𝓝 α₀, ∀ s ∈ K, h α s < M α := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := K)
        (continuous_iff_continuousAt.mpr fun s => (hΓ_d s).continuousAt).continuousOn
      set C := max B 0 + 1
      have hC_pos : 0 < C := by positivity
      obtain ⟨δM, hδM_pos, hδM⟩ := Metric.continuousAt_iff.mp (hM_cont.continuousAt (x := α₀)) (gap / 4) (by linarith only [hgap_pos])
      filter_upwards [Metric.ball_mem_nhds α₀ (lt_min hδM_pos (by positivity : 0 < gap / (4 * C)))] with α hα s hs
      have hα_d : |α - α₀| < gap / (4 * C) := by
        rw [Metric.mem_ball, Real.dist_eq] at hα; exact lt_of_lt_of_le hα (min_le_right _ _)
      have hM_d : |M α - M α₀| < gap / 4 := by
        rw [Metric.mem_ball] at hα
        have hres := hδM (lt_of_lt_of_le hα (min_le_left _ _))
        rw [Real.dist_eq] at hres; exact hres
      have hh_d : |h α s - h α₀ s| < gap / 2 := by
        dsimp only [h]; rw [← inner_sub_left]
        calc |inner ℝ (nvec α - nvec α₀) (Γ s)| ≤ ‖nvec α - nvec α₀‖ * ‖Γ s‖ := abs_real_inner_le_norm _ _
          _ ≤ (2 * |α - α₀|) * C := mul_le_mul (by
              dsimp only [nvec]
              rw [show Real.cos α • e₁ + Real.sin α • e₂₀ - (Real.cos α₀ • e₁ + Real.sin α₀ • e₂₀) =
                (Real.cos α - Real.cos α₀) • e₁ + (Real.sin α - Real.sin α₀) • e₂₀ by rw [sub_smul, sub_smul]; abel]
              exact (norm_add_le _ _).trans (by
                rw [norm_smul, norm_smul, he₁, he₂₀, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
                linarith only [show |Real.cos α - Real.cos α₀| ≤ |α - α₀| by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul α α₀,
                               show |Real.sin α - Real.sin α₀| ≤ |α - α₀| by simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul α α₀]))
              ((hB s hs).trans ((le_max_left B 0).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _) (by positivity)
          _ < gap / 2 := by
              have h1 : |α - α₀| * (4 * C) < gap := (lt_div_iff₀ (by positivity : 0 < 4 * C)).mp hα_d
              linarith only [h1]
      have hgap_def : gap = M α₀ - h α₀ sm := rfl
      have h1 : h α₀ s ≤ h α₀ sm := hsm_max hs
      have h2 : h α s - h α₀ s < gap / 2 := (abs_lt.mp hh_d).2
      have h3 : -(gap / 4) < M α - M α₀ := (abs_lt.mp hM_d).1
      calc h α s = h α₀ s + (h α s - h α₀ s) := by ring
        _ < h α₀ sm + gap / 2 := add_lt_add_of_le_of_lt h1 h2
        _ = M α₀ - gap / 2 := by linarith only [hgap_def]
        _ < M α := by linarith only [h3, hgap_pos]
    filter_upwards [hcont_K, Metric.ball_mem_nhds α₀ (by norm_num : (0 : ℝ) < 1 / 2)] with α hK_α hα_sm
    let kt : ℤ := ⌊((hM_att α).choose - s₀) / (2 * Real.pi)⌋
    let t : ℝ := (hM_att α).choose - (kt : ℝ) * (2 * Real.pi)
    have ht_m : t ∈ Ico s₀ (s₀ + 2 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (((hM_att α).choose - s₀) / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (((hM_att α).choose - s₀) / (2 * Real.pi)))
      exact ⟨by dsimp only [t]; linarith only [h1], by dsimp only [t]; linarith only [h2]⟩
    have ht_max : h α t = M α := by
      have hx : t = (hM_att α).choose + ((-kt : ℤ) : ℝ) * (2 * Real.pi) := by dsimp only [t]; push_cast; ring
      rw [hx, (hh_per α).int_mul]; exact (hM_att α).choose_spec.2
    have ht_close : |t - s₀| < ε ∨ |t - (s₀ + 2 * Real.pi)| < ε := by
      by_contra hfar; push_neg at hfar
      have hinK : t ∈ K := ⟨by linarith [abs_of_nonneg (sub_nonneg.mpr ht_m.1), hfar.1],
        by linarith [abs_of_nonpos (sub_nonpos.mpr ht_m.2.le), hfar.2]⟩
      linarith [hK_α t hinK, ht_max]
    have hs_close : |Real.sin (θ₀ t - α) - sgnα α₀| < 1 := by
      have h1 : |Real.sin (θ₀ t - α₀) - sgnα α₀| < 1 / 2 := by
        rcases ht_close with hc | hc
        · exact hε_sin t hc
        · obtain ⟨kA, hkA⟩ := hθ₀_shift
          have hsin_eq : Real.sin (θ₀ t - α₀) = Real.sin (θ₀ (t - 2 * Real.pi) - α₀) := by
            have := hkA (t - 2 * Real.pi); simp only [sub_add_cancel] at this
            rw [this, show θ₀ (t - 2 * Real.pi) + (kA : ℝ) * (2 * Real.pi) - α₀ =
              (θ₀ (t - 2 * Real.pi) - α₀) + (kA : ℝ) * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
          rw [hsin_eq]; exact hε_sin (t - 2 * Real.pi) (by rwa [show t - 2 * Real.pi - s₀ = t - (s₀ + 2 * Real.pi) by ring])
      have h2 : |Real.sin (θ₀ t - α) - Real.sin (θ₀ t - α₀)| < 1 / 2 := by
        have := Real.lipschitzWith_sin.dist_le_mul (θ₀ t - α) (θ₀ t - α₀)
        simp only [Real.dist_eq, NNReal.coe_one, one_mul] at this
        have hsub : |(θ₀ t - α) - (θ₀ t - α₀)| = |α - α₀| := by rw [show (θ₀ t - α) - (θ₀ t - α₀) = -(α - α₀) by ring, abs_neg]
        rw [hsub] at this; rw [Metric.mem_ball, Real.dist_eq] at hα_sm; linarith
      calc |Real.sin (θ₀ t - α) - sgnα α₀|
          ≤ |Real.sin (θ₀ t - α) - Real.sin (θ₀ t - α₀)| + |Real.sin (θ₀ t - α₀) - sgnα α₀| := abs_sub_le _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add h2 h1
        _ = 1 := by norm_num
    rw [hsgn_eq_any α t ht_max] at hs_close
    rcases hsgn_pm α with h1 | h1 <;> rcases hsgn_pm α₀ with h2 | h2 <;> rw [h1, h2] at hs_close ⊢ <;> norm_num at hs_close
  have hsgn_const : ∀ α, sgnα α = sgnα 0 := by
    have hc : Continuous sgnα := continuous_iff_continuousAt.mpr fun α =>
      continuousAt_const.congr ((hsgn_loc α).mono fun _ h => h.symm)
    exact fun α => is_const_of_deriv_eq_zero (fun x => (hasDerivAt_const x (sgnα x) |>.congr_of_eventuallyEq (hsgn_loc x)).differentiableAt)
      (fun x => (hasDerivAt_const x (sgnα x) |>.congr_of_eventuallyEq (hsgn_loc x)).deriv) α 0
  have hU_all : ∀ s : ℝ, ∃ α : ℝ, h α s = M α := by
    let U : Set ℝ := {s : ℝ | ∃ α : ℝ, h α s = M α}
    have hU_ne : U.Nonempty := ⟨(hM_att 0).choose, 0, (hM_att 0).choose_spec.2⟩
    have hU_cl : IsClosed U := by
      rw [← isSeqClosed_iff_isClosed]
      intro s_seq s hmem hlim
      choose α_seq hα_seq using hmem
      let k_seq : ℕ → ℤ := fun n => ⌊α_seq n / (2 * Real.pi)⌋
      let β_seq : ℕ → ℝ := fun n => α_seq n - (k_seq n : ℝ) * (2 * Real.pi)
      have hβ_m : ∀ n, β_seq n ∈ Icc (0 : ℝ) (2 * Real.pi) := fun n => by
        have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (α_seq n / (2 * Real.pi)))
        have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (α_seq n / (2 * Real.pi)))
        exact ⟨by dsimp only [β_seq]; linarith only [h1], by dsimp only [β_seq]; linarith only [h2]⟩
      have hβ_eq : ∀ n, h (β_seq n) (s_seq n) = M (β_seq n) := fun n => by
        have hper_α : ∀ (k : ℤ) α t, h (α + (k : ℝ) * (2 * Real.pi)) t = h α t := fun k α t => by
          dsimp only [h, nvec]; rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
        have hM_per : ∀ (k : ℤ) α, M (α + (k : ℝ) * (2 * Real.pi)) = M α := fun k α => by
          dsimp only [M]; congr 1; ext y; simp [hper_α]
        have h1 : β_seq n = α_seq n + ((-k_seq n : ℤ) : ℝ) * (2 * Real.pi) := by dsimp only [β_seq]; push_cast; ring
        rw [h1, hper_α, hM_per, hα_seq n]
      obtain ⟨β, _, φ, hφ, hβ_lim⟩ := isCompact_Icc.tendsto_subseq hβ_m
      refine ⟨β, tendsto_nhds_unique
        ((hh_cont.continuousAt.tendsto.comp (hβ_lim.prodMk_nhds (hlim.comp hφ.tendsto_atTop))).congr fun n => hβ_eq (φ n))
        (hM_cont.continuousAt.tendsto.comp hβ_lim)⟩
    have hU_op : IsOpen U := by
      rw [Metric.isOpen_iff]
      intro s₀ ⟨α₀, hs₀⟩
      have hθ_c : Continuous θ₀ := continuous_iff_continuousAt.mpr fun s => (hθ₀d s).continuousAt
      set ε : ℝ := Real.pi / 4
      let K := Icc (s₀ + ε) (s₀ + 2 * Real.pi - ε)
      obtain ⟨sm, hsm, hsm_max⟩ := isCompact_Icc.exists_isMaxOn (s := K) (f := h α₀) ⟨s₀ + ε, le_rfl, by dsimp only [ε]; linarith only [Real.pi_pos]⟩
        (hh_cont.comp ((continuous_const (y := α₀)).prodMk continuous_id)).continuousOn
      have hsm_lt : h α₀ sm < M α₀ := lt_of_le_of_ne (hM_le α₀ sm) fun heq => by
        obtain ⟨k, hk⟩ := hno_ds α₀ s₀ sm hs₀ heq
        have hε_eq : ε = Real.pi / 4 := rfl
        have hk1 : (0 : ℤ) < k := by exact_mod_cast (by nlinarith [hsm.1, hε_eq, Real.pi_pos] : (0 : ℝ) < k)
        have hk2 : k < 1 := by exact_mod_cast (by nlinarith [hsm.2, hε_eq, Real.pi_pos] : (k : ℝ) < 1)
        omega
      set gap := M α₀ - h α₀ sm
      have hgap_pos : 0 < gap := sub_pos.mpr hsm_lt
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (continuous_iff_continuousAt.mpr fun s => (hΓ_d s).continuousAt).continuousOn
      set C := max B 0 + 1
      obtain ⟨η0, hη0_pos, hη0⟩ := Metric.continuousAt_iff.mp hM_cont.continuousAt (gap / 4) (by linarith)
      set η := min (Real.pi / 4) (min (η0 / 2) (gap / (4 * C)))
      have hη_pos : 0 < η := lt_min (by linarith [Real.pi_pos]) (lt_min (by linarith) (by positivity))
      have hloc_ex : ∀ α ∈ Icc (α₀ - η) (α₀ + η), ∃! t, t ∈ Ioo (s₀ - ε) (s₀ + ε) ∧ h α t = M α := fun α hα => by
        have hα_d : |α - α₀| ≤ η := abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩
        let kt : ℤ := ⌊((hM_att α).choose - (s₀ - Real.pi)) / (2 * Real.pi)⌋
        let t : ℝ := (hM_att α).choose - (kt : ℝ) * (2 * Real.pi)
        have ht_m : t ∈ Ico (s₀ - Real.pi) (s₀ - Real.pi + 2 * Real.pi) := by
          have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (((hM_att α).choose - (s₀ - Real.pi)) / (2 * Real.pi)))
          have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (((hM_att α).choose - (s₀ - Real.pi)) / (2 * Real.pi)))
          exact ⟨by dsimp only [t]; linarith only [h1], by dsimp only [t]; linarith only [h2]⟩
        have ht_max : h α t = M α := by
          have h1 : t = (hM_att α).choose + ((-kt : ℤ) : ℝ) * (2 * Real.pi) := by dsimp only [t]; push_cast; ring
          rw [h1, (hh_per α).int_mul]; exact (hM_att α).choose_spec.2
        have hnotK : ∀ s ∈ K, h α s < M α := fun s hs => by
          have hM_d : |M α - M α₀| < gap / 4 := by
            simpa [Real.dist_eq] using hη0 (lt_of_le_of_lt hα_d (lt_of_le_of_lt (min_le_right _ _ |>.trans (min_le_left _ _)) (by linarith)))
          have hh_d : |h α s - h α₀ s| ≤ gap / 2 := by
            dsimp only [h]; rw [← inner_sub_left]
            calc |inner ℝ (nvec α - nvec α₀) (Γ s)| ≤ ‖nvec α - nvec α₀‖ * ‖Γ s‖ := abs_real_inner_le_norm _ _
              _ ≤ (2 * |α - α₀|) * C := mul_le_mul (by
                  dsimp only [nvec]
                  rw [show Real.cos α • e₁ + Real.sin α • e₂₀ - (Real.cos α₀ • e₁ + Real.sin α₀ • e₂₀) =
                    (Real.cos α - Real.cos α₀) • e₁ + (Real.sin α - Real.sin α₀) • e₂₀ by rw [sub_smul, sub_smul]; abel]
                  exact (norm_add_le _ _).trans (by
                    rw [norm_smul, norm_smul, he₁, he₂₀, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
                    linarith [show |Real.cos α - Real.cos α₀| ≤ |α - α₀| by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul α α₀,
                              show |Real.sin α - Real.sin α₀| ≤ |α - α₀| by simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul α α₀]))
                  ((hB s hs).trans ((le_max_left B 0).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _) (by positivity)
              _ ≤ (2 * (gap / (4 * C))) * C := by
                  have hle : |α - α₀| ≤ gap / (4 * C) := hα_d.trans ((min_le_right _ _).trans (min_le_right _ _))
                  nlinarith [show 0 < C by positivity]
              _ = gap / 2 := by field_simp [(by positivity : (0 : ℝ) < C).ne']; ring
          have hgap_def : gap = M α₀ - h α₀ sm := rfl
          have h1 : h α₀ s ≤ h α₀ sm := hsm_max hs
          have h2 : h α s - h α₀ s ≤ gap / 2 := (abs_le.mp hh_d).2
          have h3 : -(gap / 4) < M α - M α₀ := (abs_lt.mp hM_d).1
          calc h α s = h α₀ s + (h α s - h α₀ s) := by ring
            _ ≤ h α₀ sm + gap / 2 := add_le_add h1 h2
            _ = M α₀ - gap / 2 := by linarith only [hgap_def]
            _ < M α := by linarith only [h3, hgap_pos]
        have ht_in : t ∈ Ioo (s₀ - ε) (s₀ + ε) := by
          constructor
          · by_contra hle; push_neg at hle
            have hK' : t + 2 * Real.pi ∈ K := ⟨by linarith [ht_m.1], by linarith⟩
            have := hnotK (t + 2 * Real.pi) hK'; rw [hh_per α t] at this; linarith
          · by_contra hge; push_neg at hge
            have hK' : t ∈ K := ⟨hge, by linarith [ht_m.2]⟩
            linarith [hnotK t hK']
        refine ⟨t, ⟨ht_in, ht_max⟩, fun t' ⟨ht'_in, ht'_max⟩ => ?_⟩
        obtain ⟨k, hk⟩ := hno_ds α t t' ht_max ht'_max
        have hε_eq : ε = Real.pi / 4 := rfl
        have hk1 : -1 < k := by exact_mod_cast (by nlinarith [ht_in.2, ht'_in.1, hε_eq, Real.pi_pos] : (-1 : ℝ) < k)
        have hk2 : k < 1 := by exact_mod_cast (by nlinarith [ht_in.1, ht'_in.2, hε_eq, Real.pi_pos] : (k : ℝ) < 1)
        have hk0 : k = 0 := by omega
        simpa [hk0] using hk
      let f : ℝ → ℝ := fun α => if hα : α ∈ Icc (α₀ - η) (α₀ + η) then (hloc_ex α hα).choose else s₀
      have hf_spec : ∀ α ∈ Icc (α₀ - η) (α₀ + η), f α ∈ Ioo (s₀ - ε) (s₀ + ε) ∧ h α (f α) = M α := fun α hα => by
        simp only [f, dif_pos hα]; exact (hloc_ex α hα).choose_spec.1
      have hf_0 : f α₀ = s₀ := by
        have hα₀_m : α₀ ∈ Icc (α₀ - η) (α₀ + η) := ⟨by linarith only [hη_pos], by linarith only [hη_pos]⟩
        simp only [f, dif_pos hα₀_m]
        have hε_pos : 0 < ε := by dsimp only [ε]; positivity
        exact ((hloc_ex α₀ hα₀_m).choose_spec.2 s₀ ⟨⟨by linarith only [hε_pos], by linarith only [hε_pos]⟩, hs₀⟩).symm
      have hf_cont : ContinuousOn f (Icc (α₀ - η) (α₀ + η)) := by
        rw [continuousOn_iff_continuous_restrict]
        refine continuous_iff_continuousAt.mpr fun ⟨α, hα⟩ => ?_
        by_contra hnc
        rw [Metric.continuousAt_iff] at hnc; push_neg at hnc
        obtain ⟨δ, hδ_pos, hδ⟩ := hnc
        choose y hy_d hy_far using fun n : ℕ => hδ (1 / ((n : ℝ) + 1)) (by positivity)
        obtain ⟨tlim, _, φ, hφ, htlim⟩ := isCompact_Icc.tendsto_subseq
          (x := fun n => f (y n).1) (fun n => Ioo_subset_Icc_self (hf_spec (y n).1 (y n).2).1)
        have hy_lim : Tendsto (fun n => (y (φ n)).1) atTop (𝓝 α) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) (Eventually.of_forall fun _ => norm_nonneg _)
            (Eventually.of_forall fun n => (hy_d (φ n)).le.trans_eq' (by simp [Subtype.dist_eq, Real.dist_eq]))
        have htl_max : h α tlim = M α := tendsto_nhds_unique
          ((hh_cont.continuousAt.tendsto.comp (hy_lim.prodMk_nhds htlim)).congr fun n => (hf_spec (y (φ n)).1 (y (φ n)).2).2)
          (hM_cont.continuousAt.tendsto.comp hy_lim)
        obtain ⟨k, hk⟩ := hno_ds α (f α) tlim (hf_spec α hα).2 htl_max
        have htlim_in : tlim ∈ Icc (s₀ - ε) (s₀ + ε) := isClosed_Icc.mem_of_tendsto htlim (Eventually.of_forall fun n => Ioo_subset_Icc_self (hf_spec (y (φ n)).1 (y (φ n)).2).1)
        have hε_eq : ε = Real.pi / 4 := rfl
        have hk1' : -1 < k := by exact_mod_cast (by nlinarith [(hf_spec α hα).1.2, htlim_in.1, hε_eq, Real.pi_pos] : (-1 : ℝ) < k)
        have hk2' : k < 1 := by exact_mod_cast (by nlinarith [(hf_spec α hα).1.1, htlim_in.2, hε_eq, Real.pi_pos] : (k : ℝ) < 1)
        have hteq : tlim = f α := by simpa [show k = 0 by omega] using hk
        rw [hteq] at htlim
        have := htlim.eventually (Metric.ball_mem_nhds (f α) hδ_pos)
        obtain ⟨n, hn⟩ := this.exists
        have hfar := hy_far (φ n); change δ ≤ |f (y (φ n)).1 - f α| at hfar
        have hn' : |f (y (φ n)).1 - f α| < δ := by simpa [Real.dist_eq] using hn
        linarith only [hfar, hn']
      have hf_inj : Set.InjOn f (Icc (α₀ - η) (α₀ + η)) := fun α₁ hα₁ α₂ hα₂ heq => by
        have h1 := (h2nd α₁ (f α₁) (hf_spec α₁ hα₁).2).1
        have h2 := (h2nd α₂ (f α₂) (hf_spec α₂ hα₂).2).1
        have hs1 := (hsgn_eq_any α₁ (f α₁) (hf_spec α₁ hα₁).2).trans (hsgn_const α₁)
        have hs2 := (hsgn_eq_any α₂ (f α₂) (hf_spec α₂ hα₂).2).trans (hsgn_const α₂)
        rw [heq] at h1 hs1
        obtain ⟨k, hk⟩ := eq_add_int_mul_two_pi_of_cos_sin (h1.trans h2.symm) (hs1.trans hs2.symm)
        have hsub : α₂ - α₁ = (k : ℝ) * (2 * Real.pi) := by linarith only [hk]
        have hbd : |α₂ - α₁| ≤ 2 * η := abs_le.mpr ⟨by linarith only [hα₁.2, hα₂.1], by linarith only [hα₁.1, hα₂.2]⟩
        have h2η : 2 * η ≤ Real.pi / 2 := by
          have : η ≤ Real.pi / 4 := min_le_left _ _
          linarith only [this]
        have hk1 : -1 < k := by
          have hreal : (-1 : ℝ) < (k : ℝ) := by nlinarith only [(abs_le.mp hbd).1, h2η, hsub, Real.pi_pos]
          exact_mod_cast hreal
        have hk2 : k < 1 := by
          have hreal : (k : ℝ) < 1 := by nlinarith only [(abs_le.mp hbd).2, h2η, hsub, Real.pi_pos]
          exact_mod_cast hreal
        have hk0 : k = 0 := by omega
        linarith [show α₂ - α₁ = 0 by rw [hsub, hk0]; simp]
      rcases strictMonoOrAnti_of_continuousOn_injOn (convex_Icc _ _) hf_cont hf_inj with hmono | hanti
      · have hlo : f (α₀ - η) < s₀ := hf_0 ▸ hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        have hhi : s₀ < f (α₀ + η) := hf_0 ▸ hmono ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
        refine ⟨min (s₀ - f (α₀ - η)) (f (α₀ + η) - s₀), lt_min (by linarith) (by linarith), fun s hs => ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        obtain ⟨α, hα, hfs⟩ := intermediate_value_Icc (by linarith : α₀ - η ≤ α₀ + η) hf_cont
          ⟨by linarith [min_le_left (s₀ - f (α₀ - η)) (f (α₀ + η) - s₀)], by linarith [min_le_right (s₀ - f (α₀ - η)) (f (α₀ + η) - s₀)]⟩
        exact ⟨α, hfs ▸ (hf_spec α hα).2⟩
      · have hhi : s₀ < f (α₀ - η) := hf_0 ▸ hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        have hlo : f (α₀ + η) < s₀ := hf_0 ▸ hanti ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
        refine ⟨min (s₀ - f (α₀ + η)) (f (α₀ - η) - s₀), lt_min (by linarith) (by linarith), fun s hs => ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        obtain ⟨α, hα, hfs⟩ := intermediate_value_Icc' (by linarith : α₀ - η ≤ α₀ + η) hf_cont
          ⟨by linarith [min_le_left (s₀ - f (α₀ + η)) (f (α₀ - η) - s₀)], by linarith [min_le_right (s₀ - f (α₀ + η)) (f (α₀ - η) - s₀)]⟩
        exact ⟨α, hfs ▸ (hf_spec α hα).2⟩
    have huniv : U = Set.univ := isClopen_iff.mp ⟨hU_cl, hU_op⟩ |>.resolve_left hU_ne.ne_empty
    exact fun s => by have : s ∈ U := huniv.symm ▸ Set.mem_univ s; exact this
  have hθ₀_strict : (∀ s, 0 < deriv θ₀ s) ∨ (∀ s, deriv θ₀ s < 0) := by
    have hnon_zero : ∀ s, (∀ t, 0 ≤ deriv θ₀ t) ∨ (∀ t, deriv θ₀ t ≤ 0) → deriv θ₀ s ≠ 0 := fun s hsign h0 => by
      have hsin0 : Real.sin (θ₀ s) = 0 := by
        rcases hsign with hnn | hnp
        · have hloc : IsLocalMin (fun t => ‖ψs.eval t‖ ^ 2 * deriv θ₀ t) s :=
            Eventually.of_forall fun t => by dsimp only; rw [h0, mul_zero]; exact mul_nonneg (sq_nonneg _) (hnn t)
          exact (mul_eq_zero.mp (hloc.hasDerivAt_eq_zero (hJ₀d s))).resolve_left hμ₀_pos.ne'
        · have hloc : IsLocalMax (fun t => ‖ψs.eval t‖ ^ 2 * deriv θ₀ t) s :=
            Eventually.of_forall fun t => by dsimp only; rw [h0, mul_zero]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hnp t)
          exact (mul_eq_zero.mp (hloc.hasDerivAt_eq_zero (hJ₀d s))).resolve_left hμ₀_pos.ne'
      have hψ2_0 : inner ℝ e₂₀ (ψs.eval s) = 0 := by rw [(hpol₀ s).2, hsin0, mul_zero]
      have hψ2'_0 : inner ℝ e₂₀ (ψ' s) = 0 := by
        have h1 := hθ₀_deriv s; rw [h0, hψ2_0, zero_mul, sub_zero] at h1
        have h2 := (div_eq_zero_iff.mp h1.symm).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hnz s)))
        have hcos_ne : Real.cos (θ₀ s) ≠ 0 := fun hc => by
          have hcs := Real.cos_sq_add_sin_sq (θ₀ s); rw [hsin0, hc] at hcs; norm_num at hcs
        exact (mul_eq_zero.mp h2).resolve_left (by rw [(hpol₀ s).1]; exact mul_ne_zero (norm_ne_zero_iff.mpr (hnz s)) hcos_ne)
      have hμ_o : inner ℝ e₂₀ μ = 0 := by rw [hμ_eq, real_inner_smul_right, real_inner_comm e₁ e₂₀, h12₀, mul_zero]
      exact hnot_1d (Real.pi / 2) fun t => by
        rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]
        exact el_stays_in_span3 (a := min t s - 1) (b := max t s + 1) (fun x _ => hd1 x) (fun x _ => hd2 x) (fun x _ => hnz x)
          ⟨by linarith only [min_le_right t s], by linarith only [le_max_right t s]⟩ hψ2_0 hψ2'_0 hμ_o
          t ⟨by linarith only [min_le_left t s], by linarith only [le_max_left t s]⟩
    rcases hsgn_pm 0 with hp | hm'
    · have hnn : ∀ s, 0 ≤ deriv θ₀ s := fun s => by
        obtain ⟨α, hms⟩ := hU_all s
        have h2 := (h2nd α s hms).2
        rw [hsgn_eq_any α s hms, hsgn_const α, hp, one_mul] at h2; exact h2
      exact Or.inl fun s => lt_of_le_of_ne (hnn s) (hnon_zero s (Or.inl hnn)).symm
    · have hnp : ∀ s, deriv θ₀ s ≤ 0 := fun s => by
        obtain ⟨α, hms⟩ := hU_all s
        have h2 := (h2nd α s hms).2
        rw [hsgn_eq_any α s hms, hsgn_const α, hm', neg_one_mul] at h2; linarith
      exact Or.inr fun s => lt_of_le_of_ne (hnp s) (hnon_zero s (Or.inr hnp))
  have hθ₀_wind : (∀ s, θ₀ (s + 2 * Real.pi) = θ₀ s + 2 * Real.pi) ∨ (∀ s, θ₀ (s + 2 * Real.pi) = θ₀ s - 2 * Real.pi) := by
    obtain ⟨kA, hkA⟩ := hθ₀_shift
    have hinj_mod : ∀ s₁ s₂, s₁ ∈ Ico 0 (2 * Real.pi) → s₂ ∈ Ico 0 (2 * Real.pi) →
        Real.cos (θ₀ s₁) = Real.cos (θ₀ s₂) → Real.sin (θ₀ s₁) = Real.sin (θ₀ s₂) → s₁ = s₂ := by
      intro s₁ s₂ hs₁ hs₂ hc hs
      obtain ⟨α₁, hm1⟩ := hU_all s₁; obtain ⟨α₂, hm2⟩ := hU_all s₂
      have hc1 := (h2nd α₁ s₁ hm1).1; have hc2 := (h2nd α₂ s₂ hm2).1
      have hsin1 := (hsgn_eq_any α₁ s₁ hm1).trans (hsgn_const α₁)
      have hsin2 := (hsgn_eq_any α₂ s₂ hm2).trans (hsgn_const α₂)
      have hce : Real.cos (θ₀ s₁ - α₁) = Real.cos (θ₀ s₂ - α₂) := hc1.trans hc2.symm
      have hse : Real.sin (θ₀ s₁ - α₁) = Real.sin (θ₀ s₂ - α₂) := hsin1.trans hsin2.symm
      obtain ⟨k1, hk1⟩ := eq_add_int_mul_two_pi_of_cos_sin hc hs
      obtain ⟨k2, hk2⟩ := eq_add_int_mul_two_pi_of_cos_sin hce hse
      have hα_eq : α₂ = α₁ + ((k2 - k1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
      have hm2' : h α₁ s₂ = M α₁ := by
        have hper_α : ∀ (j : ℤ) α t, h (α + (j : ℝ) * (2 * Real.pi)) t = h α t := fun j α t => by
          dsimp only [h, nvec]; rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
        have hM_per : ∀ (j : ℤ) α, M (α + (j : ℝ) * (2 * Real.pi)) = M α := fun j α => by
          dsimp only [M]; congr 1; ext y; simp [hper_α]
        rwa [hα_eq, hper_α, hM_per] at hm2
      obtain ⟨k3, hk3⟩ := hno_ds α₁ s₁ s₂ hm1 hm2'
      have ha : -1 < k3 := by exact_mod_cast (by nlinarith [hs₁.2, hs₂.1, h2pi] : (-1 : ℝ) < k3)
      have hb : k3 < 1 := by exact_mod_cast (by nlinarith [hs₁.1, hs₂.2, h2pi] : (k3 : ℝ) < 1)
      simpa [show k3 = 0 by omega] using hk3.symm
    rcases hθ₀_strict with hpos' | hneg'
    · have hmono : StrictMono θ₀ := strictMono_of_deriv_pos hpos'
      have hk_pos : 0 < kA := by
        have := hmono (by linarith : (0 : ℝ) < 2 * Real.pi); have := hkA 0; simp only [zero_add] at this
        exact_mod_cast (by nlinarith [h2pi] : (0 : ℝ) < kA)
      have hk_eq1 : kA = 1 := by
        by_contra hne
        have hk2 : 2 ≤ kA := by omega
        have hval : θ₀ 0 + 2 * Real.pi ∈ Icc (θ₀ 0) (θ₀ (2 * Real.pi)) := ⟨by linarith, by
          have := hkA 0; simp only [zero_add] at this; nlinarith [h2pi, show (2 : ℝ) ≤ kA by exact_mod_cast hk2]⟩
        obtain ⟨t, ht, hθt⟩ := intermediate_value_Icc h2pi.le (continuous_iff_continuousAt.mpr fun s => (hθ₀d s).continuousAt).continuousOn hval
        have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 => by rw [← h0] at hθt; linarith
        have ht_lt : t < 2 * Real.pi := lt_of_le_of_ne ht.2 fun h2 => by
          rw [h2] at hθt; have := hkA 0; simp only [zero_add] at this; nlinarith [h2pi, show (2 : ℝ) ≤ kA by exact_mod_cast hk2]
        have := hinj_mod 0 t ⟨le_rfl, h2pi⟩ ⟨ht_pos.le, ht_lt⟩ (by rw [hθt, Real.cos_add_two_pi]) (by rw [hθt, Real.sin_add_two_pi])
        linarith
      left; intro s; simpa [hk_eq1] using hkA s
    · have hanti : StrictAnti θ₀ := strictAnti_of_deriv_neg hneg'
      have hk_neg : kA < 0 := by
        have := hanti (by linarith : (0 : ℝ) < 2 * Real.pi); have := hkA 0; simp only [zero_add] at this
        exact_mod_cast (by nlinarith [h2pi] : (kA : ℝ) < 0)
      have hk_eq1 : kA = -1 := by
        by_contra hne
        have hk2 : kA ≤ -2 := by omega
        have hval : θ₀ 0 - 2 * Real.pi ∈ Icc (θ₀ (2 * Real.pi)) (θ₀ 0) := ⟨by
          have := hkA 0; simp only [zero_add] at this; nlinarith [h2pi, show (kA : ℝ) ≤ -2 by exact_mod_cast hk2], by linarith⟩
        obtain ⟨t, ht, hθt⟩ := intermediate_value_Icc' h2pi.le (continuous_iff_continuousAt.mpr fun s => (hθ₀d s).continuousAt).continuousOn hval
        have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 => by rw [← h0] at hθt; linarith
        have ht_lt : t < 2 * Real.pi := lt_of_le_of_ne ht.2 fun h2 => by
          rw [h2] at hθt; have := hkA 0; simp only [zero_add] at this; nlinarith [h2pi, show (kA : ℝ) ≤ -2 by exact_mod_cast hk2]
        have := hinj_mod 0 t ⟨le_rfl, h2pi⟩ ⟨ht_pos.le, ht_lt⟩ (by rw [hθt, Real.cos_sub_two_pi]) (by rw [hθt, Real.sin_sub_two_pi])
        linarith
      right; intro s; simpa [hk_eq1, neg_one_mul, sub_eq_add_neg] using hkA s
  have hcos_0 : ∀ (e₂ : EuclideanSpace ℝ (Fin m)) (θ : ℝ → ℝ),
      (∀ s, inner ℝ e₁ (ψs.eval s) = ‖ψs.eval s‖ * Real.cos (θ s) ∧ inner ℝ e₂ (ψs.eval s) = ‖ψs.eval s‖ * Real.sin (θ s)) →
      ∫ s in (0 : ℝ)..2 * Real.pi, Real.cos (θ s) = 0 := fun e₂ θ hp => by
    have heq : ∀ s, inner ℝ e₁ (H1Per.signVec (ψs.eval s)) = Real.cos (θ s) := fun s => by
      rw [H1Per.signVec_of_ne_zero (hnz s), real_inner_smul_right, (hp s).1, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr (hnz s))]
    calc ∫ s in (0 : ℝ)..2 * Real.pi, Real.cos (θ s)
        = ∫ s in (0 : ℝ)..2 * Real.pi, inner ℝ e₁ (uA s) :=
          intervalIntegral.integral_congr fun s _ => (heq s).symm
      _ = inner ℝ e₁ (∫ s in (0 : ℝ)..2 * Real.pi, uA s) :=
          (innerSL ℝ e₁).intervalIntegral_comp_comm (huA_c.intervalIntegrable 0 (2 * Real.pi))
      _ = 0 := by rw [hmean0, inner_zero_right]
  rcases hθ₀_strict with hpos' | hneg'
  · have hwind : ∀ s, θ₀ (s + 2 * Real.pi) = θ₀ s + 2 * Real.pi := hθ₀_wind.resolve_right fun h => by
      have h0 := h 0; rw [zero_add] at h0
      have hlt' := strictMono_of_deriv_pos hpos' h2pi; linarith only [h0, hlt', h2pi]
    exact ⟨e₂₀, θ₀, he₂₀, h12₀, hθ₀d, hpos', hwind, hpol₀, hψ₁d, hψ₂d, hψ₁'d, hψ₂'d, hcos_0 e₂₀ θ₀ hpol₀⟩
  · have hwind : ∀ s, θ₀ (s + 2 * Real.pi) = θ₀ s - 2 * Real.pi := hθ₀_wind.resolve_left fun h => by
      have h0 := h 0; rw [zero_add] at h0
      have hlt' := strictAnti_of_deriv_neg hneg' h2pi; linarith only [h0, hlt', h2pi]
    refine ⟨-e₂₀, fun s => -θ₀ s, by rw [norm_neg, he₂₀], by rw [inner_neg_right, h12₀, neg_zero],
      fun s => (hda_neg (hθ₀d s)).congr_deriv (hda_neg (hθ₀d s)).deriv.symm,
      fun s => by rw [(hda_neg (hθ₀d s)).deriv]; linarith [hneg' s],
      fun s => by dsimp only; rw [hwind s]; ring,
      fun s => ⟨by rw [Real.cos_neg]; exact (hpol₀ s).1, by rw [inner_neg_left, Real.sin_neg, mul_neg, (hpol₀ s).2]⟩,
      hψ₁d,
      fun s => by simpa [inner_neg_left] using hda_neg (hψ₂d s),
      fun s => by rw [Real.sin_neg, neg_sq]; exact hψ₁'d s,
      fun s => by
        have hev : (fun t => inner ℝ (-e₂₀) (ψ' t)) = fun t => -inner ℝ e₂₀ (ψ' t) := funext fun t => inner_neg_left _ _
        rw [hev]
        exact (hda_neg (hψ₂'d s)).congr_deriv (by simp only [inner_neg_left, Real.cos_neg, Real.sin_neg]; ring),
      by have := hcos_0 e₂₀ θ₀ hpol₀; simpa [Real.cos_neg] using this⟩
end ConvexPolar
end OvalsProof
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_aist_ovals_problem_benguria_loss_R2.H3 := by
  intro m hm V p2 mu ev en sg adm fc q h ψ' e₁ e₂₀ μ₀ hadm_r hpos hlt hmin_r he₁ he₂₀ h12₀ hμ₀_pos hplan_r hnzA hψ'_per hd_r hmean_r
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hsg_eq : ∀ v : V, OvalsProof.H1Per.signVec v = sg v := fun v => by
    by_cases hv : v = 0
    · subst hv; simp [OvalsProof.H1Per.signVec, sg]
    · exact OvalsProof.H1Per.signVec_of_ne_zero hv
  have hfc_eq : ∀ ν v : V, OvalsProof.forceTerm ν v = fc ν v := fun ν v => by
    simp [OvalsProof.forceTerm, fc, hsg_eq]
  obtain ⟨h_per, h_mem, h_mean, hm1, u, hum, hubd, husgn, huint⟩ := hadm_r
  let ψs : OvalsProof.H1Per m := { ψ₀ := q, g := h, hg_per := h_per, hg_mem := h_mem, hmean := h_mean }
  have hadm : ψs.Admissible := ⟨hm1, u, hum, hubd, husgn.mono fun s hs hne => by
    have h1 := hs hne; rw [← hsg_eq] at h1; exact h1, huint⟩
  have hmin : ∀ ψ : OvalsProof.H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy := fun ψ ⟨m1, u', hum', hubd', husgn', huint'⟩ =>
    hmin_r ψ.ψ₀ ψ.g ⟨ψ.hg_per, ψ.hg_mem, ψ.hmean, m1, u', hum', hubd', husgn'.mono fun s hs hne => by
      have h1 := hs hne; rw [hsg_eq] at h1; exact h1, huint'⟩
  have hd1 : ∀ s, HasDerivAt ψs.eval (ψ' s) s := fun s => (hd_r s).1
  have hd2 : ∀ s, HasDerivAt ψ' (-(ψs.energy • ψs.eval s) - OvalsProof.forceTerm (μ₀ • e₁) (ψs.eval s)) s := fun s => by
    have h := (hd_r s).2; dsimp only [en, ev, p2] at h; rw [← hfc_eq] at h; exact h
  have hmean0 : ∫ s in (0 : ℝ)..2 * Real.pi, OvalsProof.H1Per.signVec (ψs.eval s) = 0 := by
    dsimp only [ev, p2] at hmean_r; simpa only [OvalsProof.H1Per.eval, ψs, hsg_eq] using hmean_r
  have hplan0 : ∀ s ∈ Set.Ioo 0 (2 * Real.pi), ψs.eval s = inner ℝ e₁ (ψs.eval s) • e₁ + inner ℝ e₂₀ (ψs.eval s) • e₂₀ :=
    fun s hs => (hplan_r s hs).1
  have hplan0' : ∀ s ∈ Set.Ioo 0 (2 * Real.pi), ψ' s = inner ℝ e₁ (ψ' s) • e₁ + inner ℝ e₂₀ (ψ' s) • e₂₀ :=
    fun s hs => (hplan_r s hs).2
  have hμ_eq : μ₀ • e₁ = μ₀ • e₁ := rfl
  have hL2pi_gt : Real.pi < 2 * Real.pi := by linarith [Real.pi_pos]
  have hplan_all : ∀ s : ℝ, ψs.eval s = inner ℝ e₁ (ψs.eval s) • e₁ + inner ℝ e₂₀ (ψs.eval s) • e₂₀ := fun s => by
    let k : ℤ := ⌊s / (2 * Real.pi)⌋
    let s' : ℝ := s - (k : ℝ) * (2 * Real.pi)
    have hm' : s' ∈ Set.Ico 0 (2 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (s / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (s / (2 * Real.pi)))
      exact ⟨by dsimp only [s']; linarith only [h1], by dsimp only [s']; linarith only [h2]⟩
    have heq_p : ψs.eval s' = ψs.eval s := by
      have hx : s' = s + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by dsimp only [s']; push_cast; ring
      rw [hx]; exact ψs.eval_periodic.int_mul (-k) s
    rw [← heq_p]
    by_cases h0 : s' = 0
    · rw [h0]
      have hlim1 : Filter.Tendsto ψs.eval (nhdsWithin 0 (Set.Ioi 0)) (nhds (ψs.eval 0)) :=
        ψs.eval_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hc_rhs : Continuous (fun x => inner ℝ e₁ (ψs.eval x) • e₁ + inner ℝ e₂₀ (ψs.eval x) • e₂₀) := by
        have := ψs.eval_continuous; fun_prop
      have hlim2 : Filter.Tendsto (fun x => inner ℝ e₁ (ψs.eval x) • e₁ + inner ℝ e₂₀ (ψs.eval x) • e₂₀)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ e₁ (ψs.eval 0) • e₁ + inner ℝ e₂₀ (ψs.eval 0) • e₂₀)) :=
        hc_rhs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique hlim1 (hlim2.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT h2pi) fun x hx => (hplan0 x hx).symm))
    · exact hplan0 s' ⟨lt_of_le_of_ne hm'.1 (Ne.symm h0), hm'.2⟩
  have hplan'_all : ∀ s : ℝ, ψ' s = inner ℝ e₁ (ψ' s) • e₁ + inner ℝ e₂₀ (ψ' s) • e₂₀ := fun s => by
    let k : ℤ := ⌊s / (2 * Real.pi)⌋
    let s' : ℝ := s - (k : ℝ) * (2 * Real.pi)
    have hm' : s' ∈ Set.Ico 0 (2 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (s / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (s / (2 * Real.pi)))
      exact ⟨by dsimp only [s']; linarith only [h1], by dsimp only [s']; linarith only [h2]⟩
    have heq_p : ψ' s' = ψ' s := by
      have hx : s' = s + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by dsimp only [s']; push_cast; ring
      rw [hx]; exact hψ'_per.int_mul (-k) s
    have hc' : Continuous ψ' := continuous_iff_continuousAt.mpr fun x => (hd2 x).continuousAt
    rw [← heq_p]
    by_cases h0 : s' = 0
    · rw [h0]
      have hlim1 : Filter.Tendsto ψ' (nhdsWithin 0 (Set.Ioi 0)) (nhds (ψ' 0)) :=
        hc'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hc_rhs : Continuous (fun x => inner ℝ e₁ (ψ' x) • e₁ + inner ℝ e₂₀ (ψ' x) • e₂₀) := by
        fun_prop
      have hlim2 : Filter.Tendsto (fun x => inner ℝ e₁ (ψ' x) • e₁ + inner ℝ e₂₀ (ψ' x) • e₂₀)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ e₁ (ψ' 0) • e₁ + inner ℝ e₂₀ (ψ' 0) • e₂₀)) :=
        hc_rhs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique hlim1 (hlim2.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT h2pi) fun x hx => (hplan0' x hx).symm))
    · exact hplan0' s' ⟨lt_of_le_of_ne hm'.1 (Ne.symm h0), hm'.2⟩
  obtain ⟨e₂, θ, he₂, h12, hθd, hθ_pos, hθ_turn, hpol, hψ₁d, hψ₂d, hψ₁'d, hψ₂'d, hcos_0⟩ :=
    OvalsProof.convex_polar_caseA hm hadm hlt hpos hmin hψ'_per hd1 hd2 hnzA hmean0
      he₁ he₂₀ h12₀ hμ₀_pos hμ_eq hplan_all hplan'_all
  set lam : ℝ := ψs.energy
  set ω : ℝ := Real.sqrt lam
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hpos
  have hω_sq : ω ^ 2 = lam := Real.sq_sqrt hpos.le
  set P : ℝ := 2 * Real.pi * ω
  have hP_pos : 0 < P := mul_pos h2pi hω_pos
  set c : ℝ := μ₀ / lam
  have hc_pos : 0 < c := div_pos hμ₀_pos hpos
  let Y₁ : ℝ → ℝ := fun t => inner ℝ e₁ (ψs.eval (t / ω))
  let Y₂ : ℝ → ℝ := fun t => inner ℝ e₂ (ψs.eval (t / ω))
  let Y₁' : ℝ → ℝ := fun t => inner ℝ e₁ (ψ' (t / ω)) / ω
  let Y₂' : ℝ → ℝ := fun t => inner ℝ e₂ (ψ' (t / ω)) / ω
  let θY : ℝ → ℝ := fun t => θ (t / ω)
  have hR_eq : ∀ t, Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) = ‖ψs.eval (t / ω)‖ := fun t => by
    have hp := hpol (t / ω)
    have hsq : (Y₁ t) ^ 2 + (Y₂ t) ^ 2 = ‖ψs.eval (t / ω)‖ ^ 2 := by
      dsimp only [Y₁, Y₂]; rw [hp.1, hp.2]
      linear_combination ‖ψs.eval (t / ω)‖ ^ 2 * Real.cos_sq_add_sin_sq (θ (t / ω))
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  have hdiv_d : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x / ω) ω⁻¹ t := fun t => by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ω⁻¹
  have hY₁_d : ∀ t, HasDerivAt Y₁ (Y₁' t) t := fun t => by
    have h1 : HasDerivAt (fun s => inner ℝ e₁ (ψs.eval s)) (inner ℝ e₁ (ψ' (t / ω))) (t / ω) := hψ₁d (t / ω)
    exact (h1.comp t (hdiv_d t)).congr_deriv (by dsimp only [Y₁'])
  have hY₂_d : ∀ t, HasDerivAt Y₂ (Y₂' t) t := fun t => by
    have h1 : HasDerivAt (fun s => inner ℝ e₂ (ψs.eval s)) (inner ℝ e₂ (ψ' (t / ω))) (t / ω) := hψ₂d (t / ω)
    exact (h1.comp t (hdiv_d t)).congr_deriv (by dsimp only [Y₂'])
  have hY₁'_d : ∀ t, HasDerivAt Y₁' (-Y₁ t - c * (Y₂ t) ^ 2 / (Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2)) ^ 3) t := fun t => by
    have h1 := ((hψ₁'d (t / ω)).comp t (hdiv_d t)).div_const ω
    refine h1.congr_deriv ?_
    have hne : ‖ψs.eval (t / ω)‖ ≠ 0 := norm_ne_zero_iff.mpr (hnzA (t / ω))
    have hY2_eq : Y₂ t = ‖ψs.eval (t / ω)‖ * Real.sin (θ (t / ω)) := (hpol (t / ω)).2
    have hω_e : ψs.energy = ω ^ 2 := hω_sq.symm
    rw [hR_eq t, hY2_eq]; dsimp only [Y₁, c, lam]
    rw [hω_e]; field_simp [hω_pos.ne', hne]
  have hY₂'_d : ∀ t, HasDerivAt Y₂' (-Y₂ t + c * (Y₁ t * Y₂ t) / (Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2)) ^ 3) t := fun t => by
    have h1 := ((hψ₂'d (t / ω)).comp t (hdiv_d t)).div_const ω
    refine h1.congr_deriv ?_
    have hne : ‖ψs.eval (t / ω)‖ ≠ 0 := norm_ne_zero_iff.mpr (hnzA (t / ω))
    have hY1_eq : Y₁ t = ‖ψs.eval (t / ω)‖ * Real.cos (θ (t / ω)) := (hpol (t / ω)).1
    have hY2_eq : Y₂ t = ‖ψs.eval (t / ω)‖ * Real.sin (θ (t / ω)) := (hpol (t / ω)).2
    have hω_e : ψs.energy = ω ^ 2 := hω_sq.symm
    rw [hR_eq t, hY1_eq, hY2_eq]; dsimp only [Y₂, c, lam]
    rw [hω_e, (hpol (t / ω)).2]; field_simp [hω_pos.ne', hne]
  have hY_sq_pos : ∀ t, 0 < (Y₁ t) ^ 2 + (Y₂ t) ^ 2 := fun t => by
    have hs := hR_eq t
    have hp : 0 < ‖ψs.eval (t / ω)‖ := norm_pos_iff.mpr (hnzA (t / ω))
    have hsq : Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) ^ 2 = (Y₁ t) ^ 2 + (Y₂ t) ^ 2 := Real.sq_sqrt (by positivity)
    rw [hs] at hsq; nlinarith only [hsq, hp]
  have hzero_int : ∫ t in (0 : ℝ)..P, Y₁ t / Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) = 0 := by
    have heq : (fun t => Y₁ t / Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2)) = fun t => Real.cos (θ (t / ω)) := funext fun t => by
      rw [hR_eq t]
      have h1 : Y₁ t = ‖ψs.eval (t / ω)‖ * Real.cos (θ (t / ω)) := (hpol (t / ω)).1
      have hne : ‖ψs.eval (t / ω)‖ ≠ 0 := norm_ne_zero_iff.mpr (hnzA (t / ω))
      rw [h1, mul_div_cancel_left₀ _ hne]
    rw [heq]
    have hch := intervalIntegral.integral_comp_div (fun s => Real.cos (θ s)) hω_pos.ne' (a := (0 : ℝ)) (b := P)
    rw [zero_div, show P / ω = 2 * Real.pi by dsimp only [P]; field_simp [hω_pos.ne'], hcos_0, smul_zero] at hch
    exact hch
  refine ⟨c, P, Y₁, Y₂, θY, hc_pos.ne', hP_pos, ?_, ?_, ?_, hY_sq_pos, ?_, ?_, ?_, ?_, hzero_int⟩
  · intro t; exact ⟨by rw [(hY₁_d t).deriv]; exact hY₁_d t, by rw [(hY₂_d t).deriv]; exact hY₂_d t,
      by have heq : deriv Y₁ = Y₁' := funext fun x => (hY₁_d x).deriv; rw [heq]; exact hY₁'_d t,
      by have heq : deriv Y₂ = Y₂' := funext fun x => (hY₂_d x).deriv; rw [heq]; exact hY₂'_d t⟩
  · intro t; dsimp only [Y₁]; rw [show (t + P) / ω = t / ω + 2 * Real.pi by dsimp only [P]; field_simp [hω_pos.ne'], ψs.eval_periodic]
  · intro t; dsimp only [Y₂]; rw [show (t + P) / ω = t / ω + 2 * Real.pi by dsimp only [P]; field_simp [hω_pos.ne'], ψs.eval_periodic]
  · intro t; have hd : HasDerivAt θY (deriv θ (t / ω) * ω⁻¹) t := (hθd (t / ω)).comp t (hdiv_d t); rw [hd.deriv]; exact hd
  · intro t; have hd : HasDerivAt θY (deriv θ (t / ω) * ω⁻¹) t := (hθd (t / ω)).comp t (hdiv_d t); rw [hd.deriv]; exact mul_pos (hθ_pos (t / ω)) (inv_pos.mpr hω_pos)
  · intro t; change θ ((t + P) / ω) = θ (t / ω) + 2 * Real.pi
    rw [show (t + P) / ω = t / ω + 2 * Real.pi by dsimp only [P]; field_simp [hω_pos.ne'], hθ_turn]
  · intro t; rw [hR_eq t]; exact hpol (t / ω)
