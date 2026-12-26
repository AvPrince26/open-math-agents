import OMAReductions.R_aist_ovals_problem_benguria_loss_R2

/-!
# Step Proof for the Benguria-Loss Ovals Conjecture (H2)

Source: https://arxiv.org/abs/2609.10775 (problem statement)
Proof follows:
- Durvudkhan Suragan, *A Proof of the Ovals Conjecture*, arXiv:2611.31665 (2026)
- Jochen Denzler, *Existence and Regularity for a Curvature Dependent Variational Problem*,
  arXiv:1301.6322 (2013) / Trans. Amer. Math. Soc. 367 (2015), 3829-3845

Self-contained Lean 4 / Mathlib proof of `H2`.
-/
open scoped BigOperators Real
open Filter Topology MeasureTheory Set intervalIntegral
namespace OvalsProof
lemma linear_ode_unique_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ t₁ : ℝ} (_hle : t₀ ≤ t₁) (A : ℝ → E →L[ℝ] E) (g : ℝ → E) {x y : ℝ → E}
    (hA : ContinuousOn A (Icc t₀ t₁))
    (hx : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (A t (x t)+g t) (Icc t₀ t₁) t)
    (hy : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (A t (y t)+g t) (Icc t₀ t₁) t)
    (h0 : x t₀=y t₀) : EqOn x y (Icc t₀ t₁):=by
  obtain ⟨M, hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hA
  set K : NNReal:=⟨max M 0, le_max_right M 0⟩
  let f : ℝ → E:=fun t => x t-y t
  have hf_cont : ContinuousOn f (Icc t₀ t₁):=fun t ht =>
    ((hx t ht).sub (hy t ht)).continuousWithinAt
  have hf_deriv : ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt f (A t (f t)) (Ici t) t:=by
    intro t ht
    have hd:=(hx t ⟨ht.1, ht.2.le⟩).sub (hy t ⟨ht.1, ht.2.le⟩)
    have hsub_eq : (A t (x t)+g t)-(A t (y t)+g t)=A t (f t):=by
      simp [f, map_sub]
    rw [hsub_eq] at hd
    exact hd.mono_of_mem_nhdsWithin (by
      have : Icc t t₁ ∈ 𝓝[≥] t:=Icc_mem_nhdsGE ht.2
      exact Filter.mem_of_superset this (Icc_subset_Icc_left ht.1))
  have hbd : ∀ t ∈ Ico t₀ t₁, ‖A t (f t)‖ ≤ (K : ℝ)*‖f t‖:=by
    intro t ht
    calc ‖A t (f t)‖ ≤ ‖A t‖*‖f t‖:=ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K : ℝ)*‖f t‖:=mul_le_mul_of_nonneg_right
          ((hM t ⟨ht.1, ht.2.le⟩).trans (le_max_left M 0)) (norm_nonneg _)
  have hgron:=norm_le_gronwallBound_of_norm_deriv_right_le (δ:=0) (K:=K) (ε:=0)
    hf_cont hf_deriv (by simp [f, h0]) (fun t ht => by simpa using hbd t ht)
  intro t ht
  have:=hgron t ht
  simp only [gronwallBound_ε0_δ0, norm_le_zero_iff] at this
  exact sub_eq_zero.mp this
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
    ((continuous_inner (𝕜:=ℝ)).comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
    (Eventually.of_forall fun s => norm_inner_le_norm (f s) (g s))
lemma memLp_union_set {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    {s t : Set ℝ} (hs_m : MeasurableSet s) (ht_m : MeasurableSet t) {f : ℝ → E}
    (hs : MemLp f 2 (μ.restrict s)) (ht : MemLp f 2 (μ.restrict t)) :
    MemLp f 2 (μ.restrict (s ∪ t)):=by
  have h1 : MemLp (Set.indicator s f) 2 (μ.restrict (s ∪ t)):=by
    rw [memLp_indicator_iff_restrict hs_m, Measure.restrict_restrict hs_m,
      Set.inter_eq_self_of_subset_left Set.subset_union_left]
    exact hs
  have h2 : MemLp (Set.indicator sᶜ f) 2 (μ.restrict (s ∪ t)):=by
    rw [memLp_indicator_iff_restrict hs_m.compl, Measure.restrict_restrict hs_m.compl]
    exact ht.mono_measure (Measure.restrict_mono (show sᶜ ∩ (s ∪ t) ⊆ t from fun x ⟨hx2, hx1⟩ => hx1.resolve_left hx2) le_rfl)
  exact (h1.add h2).ae_eq (Eventually.of_forall fun x => by
    by_cases hxs : x ∈ s <;> simp [Set.indicator, hxs])
lemma continuousOn_memLp_Ioc {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (volume.restrict (Ioc a b)):=by
  obtain ⟨M, hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hf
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
      ∀ n, Tendsto (fun k => c (φ k) n) atTop (𝓝 (clim n)):=by
  have hstep : ∀ (n : ℕ) (s : ℕ → ℕ), StrictMono s →
      ∃ (τ : ℕ → ℕ) (lim : ℂ), StrictMono τ ∧
        Tendsto (fun k => c (s (τ k)) n) atTop (𝓝 lim):=fun n s _ => by
    obtain ⟨lim, _, τ, hτ, ht⟩:=(isCompact_closedBall (0 : ℂ) R).tendsto_subseq
      (x:=fun k => c (s k) n) (fun k => by simp [Metric.mem_closedBall, dist_zero_right, hbd])
    exact ⟨τ, lim, hτ, ht⟩
  let build : ℕ → {s : ℕ → ℕ // StrictMono s}:=fun n =>
    Nat.rec ⟨id, strictMono_id⟩
      (fun m p =>
        let τ:=(hstep m p.1 p.2).choose
        have hτ : StrictMono τ:=(hstep m p.1 p.2).choose_spec.choose_spec.1
        ⟨p.1 ∘ τ, p.2.comp hτ⟩) n
  let clim : ℕ → ℂ:=fun n => (hstep n (build n).1 (build n).2).choose_spec.choose
  let φ : ℕ → ℕ:=fun k => (build (k+1)).1 k
  have hstrict : StrictMono φ:=by
    refine strictMono_nat_of_lt_succ fun k => ?_
    change (build (k+1)).1 k < (build (k+2)).1 (k+1)
    let τ:=(hstep (k+1) (build (k+1)).1 (build (k+1)).2).choose
    have hτ : StrictMono τ:=(hstep (k+1) (build (k+1)).1 (build (k+1)).2).choose_spec.choose_spec.1
    change (build (k+1)).1 k < (build (k+1)).1 (τ (k+1))
    exact (build (k+1)).2 (lt_of_lt_of_le (Nat.lt_succ_self k) (hτ.id_le (k+1)))
  have hsub : ∀ n m, n ≤ m → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (build m).1=(build n).1 ∘ ρ:=by
    intro n m hnm
    induction hnm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨ρ, hρ, heq⟩:=ih
      let τ:=(hstep m (build m).1 (build m).2).choose
      have hτ : StrictMono τ:=(hstep m (build m).1 (build m).2).choose_spec.choose_spec.1
      refine ⟨ρ ∘ τ, hρ.comp hτ, ?_⟩
      change (build m).1 ∘ τ = (build n).1 ∘ (ρ ∘ τ)
      rw [heq]; rfl
  refine ⟨φ, clim, hstrict, fun n => ?_⟩
  have hlim_n : Tendsto (fun k => c ((build (n+1)).1 k) n) atTop (𝓝 (clim n)) :=
    (hstep n (build n).1 (build n).2).choose_spec.choose_spec.2
  rw [Metric.tendsto_atTop] at hlim_n ⊢
  intro ε hε
  obtain ⟨N, hN⟩:=hlim_n ε hε
  refine ⟨max N n, fun k hk => ?_⟩
  have hkn : n ≤ k:=(le_max_right N n).trans hk
  obtain ⟨ρ, hρ, heq⟩:=hsub (n+1) (k+1) (Nat.succ_le_succ hkn)
  have hφ_eq : φ k=(build (n+1)).1 (ρ k):=by
    change (build (k+1)).1 k=_; rw [heq]; rfl
  rw [hφ_eq]
  exact hN (ρ k) (((le_max_left N n).trans hk).trans (hρ.id_le k))
lemma weak_seq_compact_L2_Ioc01 {B : ℝ} (hB : 0 ≤ B)
    (g : ℕ → ℝ → ℝ)
    (hmem : ∀ k, MemLp (g k) 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hbd : ∀ k, ∫ s in (0 : ℝ)..1, (g k s) ^ 2 ≤ B) :
    ∃ (φ : ℕ → ℕ) (glim : ℝ → ℝ), StrictMono φ ∧
      MemLp glim 2 (volume.restrict (Ioc (0 : ℝ) 1)) ∧
      (∀ (h : ℝ → ℝ), MemLp h 2 (volume.restrict (Ioc (0 : ℝ) 1)) →
        Tendsto (fun k => ∫ s in (0 : ℝ)..1, g (φ k) s*h s) atTop
          (𝓝 (∫ s in (0 : ℝ)..1, glim s*h s))):=by
  let μ01 : Measure ℝ:=volume.restrict (Ioc (0 : ℝ) 1)
  have hmp : MeasurePreserving ((↑) : ℝ → UnitAddCircle) μ01 volume:=by
    simpa [μ01, zero_add] using UnitAddCircle.measurePreserving_mk (0 : ℝ)
  have hhaar : (@AddCircle.haarAddCircle 1 ⟨one_pos⟩)=(volume : Measure UnitAddCircle):=by
    have hv:=@AddCircle.volume_eq_smul_haarAddCircle 1 ⟨one_pos⟩
    simpa using hv.symm
  let mkLp : ∀ (f : ℝ → ℝ), MemLp f 2 μ01 → Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
    fun f hf =>
      have hf' : MemLp f 2 (volume.restrict (Ioc 0 (0+1))):=by simpa [zero_add, μ01] using hf
      have hfC : MemLp (fun s => (f s : ℂ)) 2 (volume.restrict (Ioc 0 (0+1))) :=
        clm_comp_memLp Complex.ofRealCLM hf'
      have hlift : MemLp (AddCircle.liftIoc 1 0 (fun s => (f s : ℂ))) 2 volume :=
        hfC.memLp_liftIoc
      (hhaar ▸ hlift).toLp _
  let F : ℕ → Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨one_pos⟩):=fun k => mkLp (g k) (hmem k)
  let e : ℕ ≃ ℤ:=(Denumerable.eqv ℤ).symm
  have hF_norm_sq : ∀ k, ‖F k‖ ^ 2 ≤ B:=by
    intro k
    have hre:=congrArg RCLike.re (@L2.inner_def UnitAddCircle ℂ ℂ _ _ _ _ _ (F k) (F k))
    have hre' : (∫ t : UnitAddCircle, inner ℂ ((F k) t) ((F k) t) ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩)).re =
        ∫ t : UnitAddCircle, (inner ℂ ((F k) t) ((F k) t)).re ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
      (Complex.reCLM.integral_comp_comm (L2.integrable_inner (F k) (F k))).symm
    change (inner ℂ (F k) (F k)).re=_ at hre
    have hre_eq : ∫ t : UnitAddCircle, (inner ℂ ((F k) t) ((F k) t)).re ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) =
        (inner ℂ (F k) (F k)).re:=hre'.symm.trans hre.symm
    have hnorm_eq : ‖F k‖ ^ 2 = ∫ t : UnitAddCircle, ‖(F k) t‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩):=by
      have h1 : ‖F k‖ ^ 2=(inner ℂ (F k) (F k)).re:=by
        simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜:=ℂ) (F k)).symm
      rw [h1, ← hre_eq]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => by
        simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜:=ℂ) ((F k) t))
    have hnorm_vol : ‖F k‖ ^ 2 = ∫ t : UnitAddCircle, ‖(F k) t‖ ^ 2 ∂volume:=by
      rw [hnorm_eq]; congr 1
    rw [hnorm_vol, ← UnitAddCircle.integral_preimage 0]
    have hcongr : ∫ s in Ioc (0 : ℝ) (0+1), ‖(F k) (s : UnitAddCircle)‖ ^ 2 =
        ∫ s in (0 : ℝ)..1, (g k s) ^ 2:=by
      rw [zero_add, integral_of_le zero_le_one]
      refine MeasureTheory.integral_congr_ae ?_
      have hgk' : MemLp (g k) 2 (volume.restrict (Ioc 0 (0+1))):=by simpa [zero_add, μ01] using hmem k
      have hlift_m : MemLp (AddCircle.liftIoc 1 0 (fun t => (g k t : ℂ))) 2 volume :=
        (clm_comp_memLp Complex.ofRealCLM hgk').memLp_liftIoc
      have hcoe : (F k : UnitAddCircle → ℂ) =ᵐ[volume] AddCircle.liftIoc 1 0 (fun t => (g k t : ℂ)):=by
        have hc:=(hhaar ▸ hlift_m).coeFn_toLp
        change (F k : UnitAddCircle → ℂ) =ᵐ[@AddCircle.haarAddCircle 1 ⟨one_pos⟩] _ at hc
        exact hhaar ▸ hc
      have hpull:=hmp.quasiMeasurePreserving.ae hcoe
      filter_upwards [hpull, ae_restrict_mem measurableSet_Ioc] with s hs hsm
      change ‖(F k) (s : UnitAddCircle)‖ ^ 2=(g k s) ^ 2
      rw [show (F k) (s : UnitAddCircle)=AddCircle.liftIoc 1 0 (fun t => (g k t : ℂ)) (s : UnitAddCircle) from hs]
      rw [AddCircle.liftIoc_coe_apply (by simpa [zero_add] using hsm)]
      simp [sq_abs]
    rw [hcongr]; exact hbd k
  have hcoef_bd : ∀ k n, ‖(@fourierBasis 1 ⟨one_pos⟩).repr (F k) (e n)‖ ≤ √ B:=by
    intro k n
    have h1:=(@fourierBasis 1 ⟨one_pos⟩).repr.norm_map (F k)
    have h2 : ‖(@fourierBasis 1 ⟨one_pos⟩).repr (F k) (e n)‖ ≤ ‖(@fourierBasis 1 ⟨one_pos⟩).repr (F k)‖ :=
      lp.norm_apply_le_norm (by norm_num) _ (e n)
    rw [h1] at h2
    refine h2.trans ?_
    exact (Real.le_sqrt (norm_nonneg _) hB).mpr (hF_norm_sq k)
  obtain ⟨φ, climN, hφ_mono, hclimN⟩:=diagonal_bounded_complex
    (fun k n => (@fourierBasis 1 ⟨one_pos⟩).repr (F k) (e n)) hcoef_bd
  let clim : ℤ → ℂ:=fun i => climN (e.symm i)
  have hclim : ∀ i : ℤ, Tendsto (fun k => (@fourierBasis 1 ⟨one_pos⟩).repr (F (φ k)) i) atTop (𝓝 (clim i)):=by
    intro i; simpa [clim] using hclimN (e.symm i)
  have hfin_sum : ∀ s : Finset ℤ, ∑ i ∈ s, ‖clim i‖ ^ 2 ≤ B:=by
    intro s
    have ht : Tendsto (fun k => ∑ i ∈ s, ‖(@fourierBasis 1 ⟨one_pos⟩).repr (F (φ k)) i‖ ^ 2)
        atTop (𝓝 (∑ i ∈ s, ‖clim i‖ ^ 2)) :=
      tendsto_finset_sum s fun i _ => ((hclim i).norm).pow 2
    refine le_of_tendsto ht (Eventually.of_forall fun k => ?_)
    have hhs:=@hasSum_sq_fourierCoeff 1 ⟨one_pos⟩ (F (φ k))
    have hre:=congrArg RCLike.re (@L2.inner_def UnitAddCircle ℂ ℂ _ _ _ _ _ (F (φ k)) (F (φ k)))
    have hre' : (∫ t : UnitAddCircle, inner ℂ ((F (φ k)) t) ((F (φ k)) t) ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩)).re =
        ∫ t : UnitAddCircle, (inner ℂ ((F (φ k)) t) ((F (φ k)) t)).re ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
      (Complex.reCLM.integral_comp_comm (L2.integrable_inner (F (φ k)) (F (φ k)))).symm
    change (inner ℂ (F (φ k)) (F (φ k))).re=_ at hre
    have hre_eq : ∫ t : UnitAddCircle, ‖(F (φ k)) t‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩)=‖F (φ k)‖ ^ 2:=by
      have h1 : ‖F (φ k)‖ ^ 2=(inner ℂ (F (φ k)) (F (φ k))).re:=by
        simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜:=ℂ) (F (φ k))).symm
      have h2 : (inner ℂ (F (φ k)) (F (φ k))).re =
          ∫ t : UnitAddCircle, (inner ℂ ((F (φ k)) t) ((F (φ k)) t)).re ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
        hre.trans hre'
      rw [h1, h2]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun t =>
        (by simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜:=ℂ) ((F (φ k)) t)).symm :
          ‖(F (φ k)) t‖ ^ 2=(inner ℂ ((F (φ k)) t) ((F (φ k)) t)).re))
    calc ∑ i ∈ s, ‖(@fourierBasis 1 ⟨one_pos⟩).repr (F (φ k)) i‖ ^ 2
        = ∑ i ∈ s, ‖@fourierCoeff 1 ⟨one_pos⟩ ℂ _ _ (F (φ k)) i‖ ^ 2:=by
            refine Finset.sum_congr rfl fun i _ => ?_; rw [fourierBasis_repr]
      _ ≤ ∫ t : UnitAddCircle, ‖(F (φ k)) t‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
            hhs.summable.sum_le_tsum s (fun _ _ => sq_nonneg _) |>.trans_eq hhs.tsum_eq
      _=‖F (φ k)‖ ^ 2:=hre_eq
      _ ≤ B:=hF_norm_sq (φ k)
  have hmemℓ : Memℓp clim 2:=by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    exact summable_of_sum_le (fun _ => by positivity) (fun s => by simpa using hfin_sum s)
  let G : Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
    (@fourierBasis 1 ⟨one_pos⟩).repr.symm ⟨clim, hmemℓ⟩
  have hG_norm : ‖G‖ ≤ √ B:=by
    have h1 : ‖G‖=‖(⟨clim, hmemℓ⟩ : lp (fun _ : ℤ => ℂ) 2)‖:=by
      simp [G]
    rw [h1]
    have hhs:=lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (⟨clim, hmemℓ⟩ : lp (fun _ : ℤ => ℂ) 2)
    have hsq : ‖(⟨clim, hmemℓ⟩ : lp (fun _ : ℤ => ℂ) 2)‖ ^ 2 ≤ B:=by
      have : ‖(⟨clim, hmemℓ⟩ : lp (fun _ : ℤ => ℂ) 2)‖ ^ 2 = ∑' i : ℤ, ‖clim i‖ ^ 2:=by
        simpa using hhs.tsum_eq.symm
      rw [this]
      exact (summable_of_sum_le (fun _ => by positivity) (fun s => by simpa using hfin_sum s)).tsum_le_of_sum_le
        (fun s => by simpa using hfin_sum s)
    exact (Real.le_sqrt (norm_nonneg _) hB).mpr hsq
  have hweak : ∀ H : Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨one_pos⟩),
      Tendsto (fun k => inner ℂ H (F (φ k))) atTop (𝓝 (inner ℂ H G)):=by
    intro H
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsum:=(@fourierBasis 1 ⟨one_pos⟩).hasSum_repr H
    have hev:=Metric.tendsto_nhds.mp hsum (ε / (4*(√ B+1))) (by positivity)
    obtain ⟨s, hs⟩:=hev.exists
    let P:=∑ i ∈ s, (@fourierBasis 1 ⟨one_pos⟩).repr H i • (@fourierBasis 1 ⟨one_pos⟩) i
    have hHP : ‖H-P‖ < ε / (4*(√ B+1)):=by
      simpa [dist_eq_norm, norm_sub_rev, P] using hs
    have hP_lim : Tendsto (fun k => inner ℂ P (F (φ k))) atTop (𝓝 (inner ℂ P G)):=by
      rw [show (fun k => inner ℂ P (F (φ k)))=fun k => ∑ i ∈ s,
          (starRingEnd ℂ) ((@fourierBasis 1 ⟨one_pos⟩).repr H i)*inner ℂ ((@fourierBasis 1 ⟨one_pos⟩) i) (F (φ k)) from
        funext fun k => by simp only [P, sum_inner, inner_smul_left]]
      rw [show inner ℂ P G = ∑ i ∈ s,
          (starRingEnd ℂ) ((@fourierBasis 1 ⟨one_pos⟩).repr H i)*inner ℂ ((@fourierBasis 1 ⟨one_pos⟩) i) G by
        simp only [P, sum_inner, inner_smul_left]]
      refine tendsto_finset_sum s fun i _ => ?_
      refine Tendsto.const_mul _ ?_
      have h1:=hclim i
      have hG_i : (@fourierBasis 1 ⟨one_pos⟩).repr G i=clim i:=by simp [G]
      rw [← hG_i] at h1
      simpa [HilbertBasis.repr_apply_apply] using h1
    obtain ⟨N, hN⟩:=(Metric.tendsto_atTop.mp hP_lim) (ε / 2) (by linarith)
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have htri : inner ℂ H (F (φ k))-inner ℂ H G =
        inner ℂ (H-P) (F (φ k)-G)+(inner ℂ P (F (φ k))-inner ℂ P G):=by
      simp only [inner_sub_left, inner_sub_right]; ring
    rw [htri]
    have hFG_bd : ‖F (φ k)-G‖ ≤ 2*√ B:=by
      calc ‖F (φ k)-G‖ ≤ ‖F (φ k)‖+‖G‖:=norm_sub_le _ _
        _ ≤ √ B+√ B:=add_le_add ((Real.le_sqrt (norm_nonneg _) hB).mpr (hF_norm_sq (φ k))) hG_norm
        _=2*√ B:=by ring
    have h1 : ‖inner ℂ (H-P) (F (φ k)-G)‖ < ε / 2:=by
      calc ‖inner ℂ (H-P) (F (φ k)-G)‖
          ≤ ‖H-P‖*‖F (φ k)-G‖:=norm_inner_le_norm _ _
        _ ≤ ‖H-P‖*(2*(√ B+1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (4*(√ B+1)))*(2*(√ B+1)) :=
            mul_lt_mul_of_pos_right hHP (by positivity)
        _ = ε / 2:=by field_simp [(by positivity : (0 : ℝ) < √ B+1).ne']; ring
    have h2 : ‖inner ℂ P (F (φ k))-inner ℂ P G‖ < ε / 2:=by simpa [dist_eq_norm] using hN k hk
    exact (norm_add_le _ _).trans_lt (by linarith)
  let glim : ℝ → ℝ:=fun s => (G (s : UnitAddCircle)).re
  have hG_mem : MemLp (fun s : ℝ => G (s : UnitAddCircle)) 2 μ01:=by
    have hG_vol : MemLp (G : UnitAddCircle → ℂ) 2 volume:=by rw [← hhaar]; exact Lp.memLp G
    exact hG_vol.comp_measurePreserving hmp
  have hglim_mem : MemLp glim 2 μ01:=clm_comp_memLp Complex.reCLM hG_mem
  refine ⟨φ, glim, hφ_mono, hglim_mem, fun h hh => ?_⟩
  let H:=mkLp h hh
  have hlim_re:=Complex.continuous_re.continuousAt.tendsto.comp (hweak H)
  have hlhs : ∀ k, (inner ℂ H (F (φ k))).re = ∫ s in (0 : ℝ)..1, g (φ k) s*h s:=by
    intro k
    have hre' : (∫ t : UnitAddCircle, inner ℂ (H t) ((F (φ k)) t) ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩)).re =
        ∫ t : UnitAddCircle, (inner ℂ (H t) ((F (φ k)) t)).re ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
      (Complex.reCLM.integral_comp_comm (L2.integrable_inner H (F (φ k)))).symm
    change (∫ t : UnitAddCircle, inner ℂ (H t) ((F (φ k)) t) ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩)).re=_
    rw [hre']
    have hvol : ∫ t : UnitAddCircle, (inner ℂ (H t) ((F (φ k)) t)).re ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) =
        ∫ t : UnitAddCircle, (inner ℂ (H t) ((F (φ k)) t)).re ∂volume:=by congr 1
    rw [hvol, ← UnitAddCircle.integral_preimage 0, zero_add, integral_of_le zero_le_one]
    refine MeasureTheory.integral_congr_ae ?_
    have hh' : MemLp h 2 (volume.restrict (Ioc 0 (0+1))):=by simpa [zero_add, μ01] using hh
    have hgk' : MemLp (g (φ k)) 2 (volume.restrict (Ioc 0 (0+1))):=by simpa [zero_add, μ01] using hmem (φ k)
    have hc1:=hmp.quasiMeasurePreserving.ae (by rw [← hhaar]; exact (hhaar ▸ (clm_comp_memLp Complex.ofRealCLM hh').memLp_liftIoc).coeFn_toLp :
      ∀ᵐ t ∂volume, H t=AddCircle.liftIoc 1 0 (fun s => (h s : ℂ)) t)
    have hc2:=hmp.quasiMeasurePreserving.ae (by rw [← hhaar]; exact (hhaar ▸ (clm_comp_memLp Complex.ofRealCLM hgk').memLp_liftIoc).coeFn_toLp :
      ∀ᵐ t ∂volume, (F (φ k)) t=AddCircle.liftIoc 1 0 (fun s => (g (φ k) s : ℂ)) t)
    filter_upwards [hc1, hc2, ae_restrict_mem measurableSet_Ioc] with s hs1 hs2 hsm
    change (inner ℂ (H (s : UnitAddCircle)) ((F (φ k)) (s : UnitAddCircle))).re=g (φ k) s*h s
    rw [show H (s : UnitAddCircle)=(h s : ℂ) by rw [hs1]; exact AddCircle.liftIoc_coe_apply (by simpa [zero_add] using hsm),
      show (F (φ k)) (s : UnitAddCircle)=(g (φ k) s : ℂ) by rw [hs2]; exact AddCircle.liftIoc_coe_apply (by simpa [zero_add] using hsm)]
    simp [RCLike.inner_apply, mul_comm]
  have hrhs : (inner ℂ H G).re = ∫ s in (0 : ℝ)..1, glim s*h s:=by
    have hre' : (∫ t : UnitAddCircle, inner ℂ (H t) (G t) ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩)).re =
        ∫ t : UnitAddCircle, (inner ℂ (H t) (G t)).re ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
      (Complex.reCLM.integral_comp_comm (L2.integrable_inner H G)).symm
    change (∫ t : UnitAddCircle, inner ℂ (H t) (G t) ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩)).re=_
    rw [hre']
    have hvol : ∫ t : UnitAddCircle, (inner ℂ (H t) (G t)).re ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) =
        ∫ t : UnitAddCircle, (inner ℂ (H t) (G t)).re ∂volume:=by congr 1
    rw [hvol, ← UnitAddCircle.integral_preimage 0, zero_add, integral_of_le zero_le_one]
    refine MeasureTheory.integral_congr_ae ?_
    have hh' : MemLp h 2 (volume.restrict (Ioc 0 (0+1))):=by simpa [zero_add, μ01] using hh
    have hlift_h : MemLp (AddCircle.liftIoc 1 0 (fun s => (h s : ℂ))) 2 volume :=
      (clm_comp_memLp Complex.ofRealCLM hh').memLp_liftIoc
    have hc1_v : (H : UnitAddCircle → ℂ) =ᵐ[volume] AddCircle.liftIoc 1 0 (fun s => (h s : ℂ)):=by
      have hc:=(hhaar ▸ hlift_h).coeFn_toLp
      change (H : UnitAddCircle → ℂ) =ᵐ[@AddCircle.haarAddCircle 1 ⟨one_pos⟩] _ at hc
      exact hhaar ▸ hc
    have hc1:=hmp.quasiMeasurePreserving.ae hc1_v
    filter_upwards [hc1, ae_restrict_mem measurableSet_Ioc] with s hs1 hsm
    change (inner ℂ (H (s : UnitAddCircle)) (G (s : UnitAddCircle))).re=glim s*h s
    rw [show H (s : UnitAddCircle)=(h s : ℂ) by rw [show H (s : UnitAddCircle)=_ from hs1]; exact AddCircle.liftIoc_coe_apply (by simpa [zero_add] using hsm)]
    simp [RCLike.inner_apply, glim, mul_comm]
  simpa [Function.comp_def, hlhs, hrhs] using hlim_re
end RelaxedVar
section RelaxedVarB
lemma h1_ibp {a b : ℝ} (hab : a ≤ b) {g h h' : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc a b))
    (hh : ∀ s ∈ Icc a b, HasDerivAt h (h' s) s)
    (hh' : ContinuousOn h' (Icc a b)) :
    ∫ s in a..b, h' s*(∫ t in a..s, g t) =
      h b*(∫ t in a..b, g t) - ∫ t in a..b, h t*g t:=by
  let μI : Measure ℝ:=volume.restrict (Ioc a b)
  let K : ℝ → ℝ → ℝ:=fun s t => if t ≤ s then h' s*g t else 0
  obtain ⟨M, hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hh'
  set M' : ℝ:=max M 0
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μI.prod μI):=by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => h' p.1) (μI.prod μI) :=
      (hh'.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self).comp_fst
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2) (μI.prod μI) :=
      hg.aestronglyMeasurable.comp_snd
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      isClosed_le continuous_snd continuous_fst |>.measurableSet
    exact (h1.mul h2).indicator hset |>.congr (Eventually.of_forall fun p => by
      simp [Function.uncurry, K, Set.indicator])
  have hK_int : Integrable (Function.uncurry K) (μI.prod μI):=by
    have hdom : Integrable (fun p : ℝ × ℝ => M'*‖g p.2‖) (μI.prod μI) :=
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
  have hswap:=integral_integral_swap hK_int
  have hlhs : ∫ s, ∫ t, K s t ∂μI ∂μI = ∫ s in a..b, h' s*(∫ t in a..s, g t):=by
    rw [integral_of_le hab]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsub : ∫ t, K s t ∂μI = ∫ t in Ioc a s, h' s*g t:=by
      have : ∫ t, K s t ∂μI = ∫ t, Set.indicator (Iic s) (fun t => h' s*g t) t ∂μI:=by
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
        by_cases ht : t ≤ s <;> simp [K, Set.indicator, ht]
      rw [this, MeasureTheory.integral_indicator measurableSet_Iic]
      congr 1; simp only [μI, Measure.restrict_restrict measurableSet_Iic]
      congr 1; ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [hsub, MeasureTheory.integral_const_mul, ← integral_of_le hs.1.le]
  have hrhs : ∫ t, ∫ s, K s t ∂μI ∂μI=h b*(∫ t in a..b, g t) - ∫ t in a..b, h t*g t:=by
    have hinner : ∫ t, ∫ s, K s t ∂μI ∂μI = ∫ t in Ioc a b, (h b-h t)*g t:=by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hsub : ∫ s, K s t ∂μI = ∫ s in Ioc t b, h' s*g t:=by
        have h1 : ∫ s, K s t ∂μI = ∫ s, Set.indicator (Ici t) (fun s => h' s*g t) s ∂μI:=by
          refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s => ?_)
          by_cases hs : t ≤ s <;> simp [K, Set.indicator, hs]
        rw [h1, MeasureTheory.integral_indicator measurableSet_Ici]
        have hset_eq : Ici t ∩ Ioc a b=Ico t b ∪ {b}:=by
          ext s; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_union, mem_Ico, mem_singleton_iff]
          constructor
          · rintro ⟨h1, _, h3⟩
            rcases h3.eq_or_lt with rfl | hlt
            · exact Or.inr rfl
            · exact Or.inl ⟨h1, hlt⟩
          · rintro (⟨h1, h2⟩ | rfl)
            · exact ⟨h1, lt_of_lt_of_le ht.1 h1, h2.le⟩
            · exact ⟨ht.2, lt_of_lt_of_le ht.1 ht.2, le_rfl⟩
        have hvol_eq : (volume.restrict (Ici t ∩ Ioc a b))=volume.restrict (Ioc t b):=by
          rw [show volume.restrict (Ici t ∩ Ioc a b)=volume.restrict (Icc t b) by
            congr 1; ext s; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
            exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, lt_of_lt_of_le ht.1 h1, h2⟩⟩]
          exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
        simp only [μI, Measure.restrict_restrict measurableSet_Ici, hvol_eq]
      rw [hsub, MeasureTheory.integral_mul_const, ← integral_of_le ht.2]
      have hftc:=integral_eq_sub_of_hasDerivAt_of_le ht.2
        (fun s hs => (hh s ⟨ht.1.le.trans hs.1, hs.2⟩).continuousAt.continuousWithinAt)
        (fun s hs => hh s ⟨ht.1.le.trans hs.1.le, hs.2.le⟩)
        ((hh'.mono (Icc_subset_Icc_left ht.1.le)).intervalIntegrable_of_Icc ht.2)
      rw [hftc]
    rw [hinner]
    have h1 : IntegrableOn (fun t => h b*g t) (Ioc a b):=hg.const_mul (h b)
    have hhc : ContinuousOn h (Icc a b):=fun s hs => (hh s hs).continuousAt.continuousWithinAt
    have h2 : IntegrableOn (fun t => h t*g t) (Ioc a b):=by
      obtain ⟨H, hH⟩:=isCompact_Icc.exists_bound_of_continuousOn hhc
      refine (hg.norm.const_mul (max H 0)).mono'
        ((hhc.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self).mul hg.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hH t (Ioc_subset_Icc_self ht)).trans (le_max_left H 0)) (norm_nonneg _)
    have heq : (fun t => (h b-h t)*g t)=fun t => h b*g t-h t*g t:=by ext t; ring
    rw [heq, MeasureTheory.integral_sub h1 h2, MeasureTheory.integral_const_mul,
      integral_of_le hab, integral_of_le hab]
  rw [← hlhs, ← hrhs]
  exact hswap
lemma h1_sq_eq {m : ℕ} {a b : ℝ} (hab : a ≤ b)
    (ψ₀ : EuclideanSpace ℝ (Fin m)) (g : ℝ → EuclideanSpace ℝ (Fin m))
    (hg : MemLp g 2 (volume.restrict (Ioc a b))) :
    ‖ψ₀ + ∫ t in a..b, g t‖ ^ 2-‖ψ₀‖ ^ 2 =
      2 * ∫ t in a..b, inner ℝ (ψ₀ + ∫ u in a..t, g u) (g t):=by
  let μI : Measure ℝ:=volume.restrict (Ioc a b)
  have hL1 : IntegrableOn g (Ioc a b):=hg.integrable one_le_two
  let v:=∫ t in a..b, g t
  have hsq_exp : ‖ψ₀+v‖ ^ 2-‖ψ₀‖ ^ 2=2*inner ℝ ψ₀ v+‖v‖ ^ 2:=by
    rw [norm_add_sq_real]; ring
  have hlin : ∫ t in a..b, inner ℝ ψ₀ (g t)=inner ℝ ψ₀ v:=by
    have hclm:=(innerSL ℝ ψ₀).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hL1)
    simpa [innerSL_apply_apply, v] using hclm
  have hF_int : Integrable (fun p : ℝ × ℝ => inner ℝ (g p.1) (g p.2)) (μI.prod μI):=by
    have hdom : Integrable (fun p : ℝ × ℝ => ‖g p.1‖*‖g p.2‖) (μI.prod μI) :=
      hL1.norm.mul_prod hL1.norm
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => inner ℝ (g p.1) (g p.2)) (μI.prod μI) :=
      (continuous_inner (𝕜:=ℝ)).comp_aestronglyMeasurable
        (hL1.aestronglyMeasurable.comp_fst.prodMk hL1.aestronglyMeasurable.comp_snd)
    exact hdom.mono' hmeas (Eventually.of_forall fun p => norm_inner_le_norm _ _)
  have hnorm_v : ‖v‖ ^ 2=2 * ∫ t in a..b, inner ℝ (∫ u in a..t, g u) (g t):=by
    have hprod_eq : ‖v‖ ^ 2 = ∫ t, ∫ u, inner ℝ (g u) (g t) ∂μI ∂μI:=by
      rw [← real_inner_self_eq_norm_sq, show v = ∫ u, g u ∂μI from integral_of_le hab]
      have h1 : inner ℝ (∫ u, g u ∂μI) (∫ t, g t ∂μI) = ∫ t, inner ℝ (∫ u, g u ∂μI) (g t) ∂μI:=by
        have hcc:=(innerSL ℝ (∫ u, g u ∂μI)).integral_comp_comm hL1
        simp only [innerSL_apply_apply] at hcc
        exact hcc.symm
      rw [h1]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
      have h2:=(innerSL ℝ (g t)).integral_comp_comm hL1
      simpa [innerSL_apply_apply, real_inner_comm] using h2.symm
    let S₁ : Set (ℝ × ℝ):={p | p.1 ≤ p.2}
    let S₂ : Set (ℝ × ℝ):={p | p.2 < p.1}
    have hS1m : MeasurableSet S₁:=(isClosed_le continuous_fst continuous_snd).measurableSet
    have hS2m : MeasurableSet S₂:=(isOpen_lt continuous_snd continuous_fst).measurableSet
    have hsplit : ∫ p, inner ℝ (g p.1) (g p.2) ∂(μI.prod μI) =
        (∫ p in S₁, inner ℝ (g p.1) (g p.2) ∂(μI.prod μI)) +
        (∫ p in S₂, inner ℝ (g p.1) (g p.2) ∂(μI.prod μI)):=by
      have hu:=setIntegral_union (μ:=μI.prod μI) (f:=fun p : ℝ × ℝ => inner ℝ (g p.1) (g p.2))
        (s:=S₁) (t:=S₂) (disjoint_left.mpr fun p h1 h2 => not_lt_of_ge h1 (show p.2 < p.1 from h2)) hS2m hF_int.integrableOn hF_int.integrableOn
      have huniv : S₁ ∪ S₂=Set.univ:=by ext p; exact le_or_gt p.1 p.2 |> fun h => by simp [S₁, S₂, h]
      rw [huniv, setIntegral_univ] at hu
      exact hu
    have hsymm : ∫ p in S₂, inner ℝ (g p.1) (g p.2) ∂(μI.prod μI) =
        ∫ p in S₁, inner ℝ (g p.1) (g p.2) ∂(μI.prod μI):=by
      have hswap_mp:=Measure.measurePreserving_swap (μ:=μI) (ν:=μI)
      have h1 : ∫ p in S₂, inner ℝ (g p.1) (g p.2) ∂(μI.prod μI) =
          ∫ p, Set.indicator {q : ℝ × ℝ | q.1 < q.2} (fun q => inner ℝ (g q.1) (g q.2)) p ∂(μI.prod μI):=by
        rw [← MeasureTheory.integral_indicator hS2m]
        have hcomp : ∫ p, Set.indicator S₂ (fun q => inner ℝ (g q.1) (g q.2)) (Prod.swap p) ∂(μI.prod μI) =
            ∫ p, Set.indicator S₂ (fun q => inner ℝ (g q.1) (g q.2)) p ∂(μI.prod μI) :=
          hswap_mp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding (Set.indicator S₂ (fun q => inner ℝ (g q.1) (g q.2)))
        rw [← hcomp]
        congr 1; ext p; simp [S₂, Set.indicator, real_inner_comm]
      rw [h1, MeasureTheory.integral_indicator (isOpen_lt continuous_fst continuous_snd).measurableSet]
      refine setIntegral_congr_set ?_
      have hdiag : (μI.prod μI) {p : ℝ × ℝ | p.1=p.2} = 0:=by
        rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
        rw [lintegral_eq_zero_iff' (Measurable.aemeasurable (measurable_measure_prodMk_left (isClosed_eq continuous_fst continuous_snd).measurableSet))]
        refine Eventually.of_forall fun x => ?_
        have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1=p.2} = {x}:=by ext y; simp [eq_comm]
        change μI (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1=p.2})=0
        rw [hpre]; simp [μI]
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun p ⟨h1, h2⟩ => ?_) hdiag, measure_mono_null (fun p ⟨h1, h2⟩ => ?_) hdiag⟩
      · exact absurd (show p.1 ≤ p.2 from h1.le) h2
      · exact le_antisymm h1 (not_lt.mp h2)
    have hS1_eq : ∫ p in S₁, inner ℝ (g p.1) (g p.2) ∂(μI.prod μI) =
        ∫ t in a..b, inner ℝ (∫ u in a..t, g u) (g t):=by
      rw [← MeasureTheory.integral_indicator hS1m, integral_prod_symm _ (hF_int.indicator hS1m),
        integral_of_le hab]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h1 : ∫ u, Set.indicator S₁ (fun p => inner ℝ (g p.1) (g p.2)) (u, t) ∂μI =
          ∫ u in Ioc a t, inner ℝ (g u) (g t):=by
        have heq : (fun u => Set.indicator S₁ (fun p => inner ℝ (g p.1) (g p.2)) (u, t)) =
            Set.indicator (Iic t) (fun u => inner ℝ (g u) (g t)):=by ext u; simp [S₁, Set.indicator]
        rw [heq, MeasureTheory.integral_indicator measurableSet_Iic]
        simp only [μI, Measure.restrict_restrict measurableSet_Iic]
        have hset : Iic t ∩ Ioc a b=Ioc a t:=by
          ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans ht.2⟩⟩
        rw [hset]
      rw [h1, ← integral_of_le ht.1.le]
      have hclm:=(innerSL ℝ (g t)).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr (hL1.mono_set (Ioc_subset_Ioc_right ht.2)))
      simpa [innerSL_apply_apply, real_inner_comm] using hclm
    rw [hprod_eq, ← integral_prod_symm _ hF_int, hsplit, hsymm, ← two_mul, hS1_eq]
  rw [hsq_exp, hnorm_v]
  have hi1 : IntervalIntegrable (fun t => inner ℝ ψ₀ (g t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hL1.norm.const_mul ‖ψ₀‖ |>.mono'
      ((continuous_inner (𝕜:=ℝ)).comp_aestronglyMeasurable
        (aestronglyMeasurable_const.prodMk hL1.aestronglyMeasurable))
      (Eventually.of_forall fun t => norm_inner_le_norm _ _))
  have hi2 : IntervalIntegrable (fun t => inner ℝ (∫ u in a..t, g u) (g t)) volume a b:=by
    have hcont : ContinuousOn (fun t => ∫ u in a..t, g u) (Icc a b):=by
      have:=continuousOn_primitive_interval (μ:=volume)
        (by rw [uIcc_of_le hab]; exact hL1.congr_set_ae Ioc_ae_eq_Icc.symm)
      rwa [uIcc_of_le hab] at this
    obtain ⟨M, hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hcont
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ((hL1.norm.const_mul (max M 0)).mono'
      ((continuous_inner (𝕜:=ℝ)).comp_aestronglyMeasurable
        ((hcont.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self).prodMk hL1.aestronglyMeasurable))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((hM t (Ioc_subset_Icc_self ht)).trans (le_max_left M 0)) (norm_nonneg _))))
  have hadd : ∫ t in a..b, inner ℝ (ψ₀ + ∫ u in a..t, g u) (g t) =
      (∫ t in a..b, inner ℝ ψ₀ (g t)) + ∫ t in a..b, inner ℝ (∫ u in a..t, g u) (g t):=by
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact integral_congr fun t _ => inner_add_left _ _ _
  rw [hadd, hlin]; ring
lemma wirtinger_H1 {m : ℕ} {a b : ℝ} (hab : a < b)
    (g : ℝ → EuclideanSpace ℝ (Fin m))
    (hg : MemLp g 2 (volume.restrict (Ioc a b)))
    (hb : ∫ t in a..b, g t=0) :
    (π/(b-a)) ^ 2 * ∫ s in a..b, ‖∫ t in a..s, g t‖ ^ 2 ≤
      ∫ s in a..b, ‖g s‖ ^ 2:=by
  let ψ : ℝ → EuclideanSpace ℝ (Fin m):=fun s => ∫ t in a..s, g t
  set ω : ℝ:=π/(b-a)
  have hω_pos : 0 < ω:=div_pos Real.pi_pos (sub_pos.mpr hab)
  have hL1 : IntegrableOn g (Ioc a b):=hg.integrable one_le_two
  have hψ_cont : ContinuousOn ψ (Icc a b):=by
    have:=continuousOn_primitive_interval (μ:=volume)
      (by rw [uIcc_of_le hab.le]; exact hL1.congr_set_ae Ioc_ae_eq_Icc.symm)
    rwa [uIcc_of_le hab.le] at this
  have hψ_b : ψ b=0:=hb
  have hψ_sq_int : IntegrableOn (fun s => ‖ψ s‖ ^ 2) (Ioc a b) :=
    ((hψ_cont.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hg_sq_int : IntegrableOn (fun s => ‖g s‖ ^ 2) (Ioc a b):=hg.integrable_norm_pow two_ne_zero
  have hstep : ∀ δ : ℝ, 0 < δ →
      ω ^ 2 * ∫ s in Ioc a b, (Real.sin (ω * (s-a))/(Real.sin (ω * (s-a)) + δ))*‖ψ s‖ ^ 2 ≤
        ∫ s in a..b, ‖g s‖ ^ 2:=by
    intro δ hδ
    let w : ℝ → ℝ:=fun s => Real.sin (ω * (s-a)) + δ
    let w' : ℝ → ℝ:=fun s => ω * Real.cos (ω * (s-a))
    let φ : ℝ → ℝ:=fun s => w' s/w s
    let φ' : ℝ → ℝ:=fun s => -(ω ^ 2)*Real.sin (ω * (s-a))/w s-(φ s) ^ 2
    have hw_pos : ∀ s ∈ Icc a b, 0 < w s:=fun s hs => by
      have harg : 0 ≤ ω * (s-a) ∧ ω * (s-a) ≤ π :=
        ⟨mul_nonneg hω_pos.le (sub_nonneg.mpr hs.1),
         by calc ω * (s-a) ≤ ω * (b-a):=mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) hω_pos.le
              _=π:=div_mul_cancel₀ π (sub_pos.mpr hab).ne'⟩
      have hsin_nn : 0 ≤ Real.sin (ω * (s-a)):=Real.sin_nonneg_of_nonneg_of_le_pi harg.1 harg.2
      dsimp only [w]; linarith
    have hφ_d : ∀ s ∈ Icc a b, HasDerivAt φ (φ' s) s:=fun s hs => by
      have hlin : HasDerivAt (fun x : ℝ => ω * (x-a)) ω s:=by
        simpa [mul_one] using ((hasDerivAt_id s).sub_const a).const_mul ω
      have hwd : HasDerivAt w (w' s) s:=by
        have h1:=(Real.hasDerivAt_sin (ω * (s-a))).comp s hlin
        refine (h1.add_const δ).congr_deriv ?_; dsimp only [w']; ring
      have hw'd : HasDerivAt w' (-(ω ^ 2)*Real.sin (ω * (s-a))) s:=by
        have h1:=(Real.hasDerivAt_cos (ω * (s-a))).comp s hlin
        refine (h1.const_mul ω).congr_deriv ?_; ring
      refine (hw'd.div hwd (hw_pos s hs).ne').congr_deriv ?_
      dsimp only [φ', φ]; field_simp [(hw_pos s hs).ne']
    have hφ_cont : ContinuousOn φ (Icc a b):=fun s hs => (hφ_d s hs).continuousAt.continuousWithinAt
    have hφ'_cont : ContinuousOn φ' (Icc a b):=by
      have hwc : ContinuousOn w (Icc a b):=by fun_prop
      exact ((continuousOn_const.mul (by fun_prop)).div hwc (fun s hs => (hw_pos s hs).ne')).sub (hφ_cont.pow 2)
    have hgsq_int : IntegrableOn (fun t => 2*inner ℝ (ψ t) (g t)) (Ioc a b):=by
      obtain ⟨M, hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hψ_cont
      exact (hL1.norm.const_mul (2*max M 0)).mono'
        (aestronglyMeasurable_const.mul ((continuous_inner (𝕜:=ℝ)).comp_aestronglyMeasurable
          ((hψ_cont.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self).prodMk hL1.aestronglyMeasurable)))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [norm_mul, Real.norm_of_nonneg two_pos.le]
          calc 2*‖inner ℝ (ψ t) (g t)‖ ≤ 2*(‖ψ t‖*‖g t‖) :=
                mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) two_pos.le
            _ ≤ 2*(max M 0*‖g t‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  ((hM t (Ioc_subset_Icc_self ht)).trans (le_max_left M 0)) (norm_nonneg _)) two_pos.le
            _=2*max M 0*‖g t‖:=by ring)
    have hibp:=h1_ibp hab.le hgsq_int hφ_d hφ'_cont
    have hsq_at : ∀ s ∈ Icc a b, ∫ t in a..s, 2*inner ℝ (ψ t) (g t)=‖ψ s‖ ^ 2:=fun s hs => by
      have:=h1_sq_eq hs.1 0 g (hg.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl))
      rw [zero_add, norm_zero, zero_pow two_ne_zero, sub_zero] at this
      rw [intervalIntegral.integral_const_mul]
      simpa [ψ] using this.symm
    have h1 : ∫ s in a..b, φ' s*‖ψ s‖ ^ 2 = -(∫ s in a..b, φ s*(2*inner ℝ (ψ s) (g s))):=by
      have hc : ∫ s in a..b, φ' s*(∫ t in a..s, 2*inner ℝ (ψ t) (g t)) =
          ∫ s in a..b, φ' s*‖ψ s‖ ^ 2 :=
        integral_congr fun s hs => by
          rw [uIcc_of_le hab.le] at hs; rw [hsq_at s hs]
      rw [← hc, hibp, hsq_at b ⟨hab.le, le_rfl⟩, hψ_b, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub]
    have hnn : 0 ≤ ∫ s in a..b, ‖g s - φ s • ψ s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
    have hexp_eq : ∀ s, ‖g s - φ s • ψ s‖ ^ 2 =
        ‖g s‖ ^ 2 - φ s*(2*inner ℝ (ψ s) (g s))+(φ s) ^ 2*‖ψ s‖ ^ 2:=fun s => by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm (g s) (ψ s)]
      ring
    have hi_mid : IntervalIntegrable (fun s => φ s*(2*inner ℝ (ψ s) (g s))) volume a b:=by
      obtain ⟨M, hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hφ_cont
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr ((hgsq_int.norm.const_mul (max M 0)).mono'
        ((hφ_cont.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self).mul hgsq_int.aestronglyMeasurable) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM s (Ioc_subset_Icc_self hs)).trans (le_max_left M 0)) (norm_nonneg _)
    have hi_g : IntervalIntegrable (fun s => ‖g s‖ ^ 2) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hg_sq_int
    have hi_φ2 : IntervalIntegrable (fun s => (φ s) ^ 2*‖ψ s‖ ^ 2) volume a b :=
      ((hφ_cont.pow 2).mul (hψ_cont.norm.pow 2)).intervalIntegrable_of_Icc hab.le
    have hi_φ' : IntervalIntegrable (fun s => φ' s*‖ψ s‖ ^ 2) volume a b :=
      (hφ'_cont.mul (hψ_cont.norm.pow 2)).intervalIntegrable_of_Icc hab.le
    have hge : 0 ≤ (∫ s in a..b, ‖g s‖ ^ 2) + ∫ s in a..b, (φ' s+(φ s) ^ 2)*‖ψ s‖ ^ 2:=by
      have : ∫ s in a..b, ‖g s - φ s • ψ s‖ ^ 2 =
          (∫ s in a..b, ‖g s‖ ^ 2)-(∫ s in a..b, φ s*(2*inner ℝ (ψ s) (g s))) +
          ∫ s in a..b, (φ s) ^ 2*‖ψ s‖ ^ 2:=by
        rw [integral_congr (fun s _ => hexp_eq s),
          intervalIntegral.integral_add (hi_g.sub hi_mid) hi_φ2,
          intervalIntegral.integral_sub hi_g hi_mid]
      have h1' : ∫ s in a..b, φ' s*‖ψ s‖ ^ 2 = -(∫ s in a..b, φ s*(2*inner ℝ (ψ s) (g s))):=h1
      have hring : (∫ s in a..b, ‖g s‖ ^ 2)+(∫ s in a..b, φ' s*‖ψ s‖ ^ 2) + ∫ s in a..b, (φ s) ^ 2*‖ψ s‖ ^ 2 =
          (∫ s in a..b, ‖g s‖ ^ 2) + ∫ s in a..b, (φ' s+(φ s) ^ 2)*‖ψ s‖ ^ 2:=by
        rw [add_assoc, ← intervalIntegral.integral_add hi_φ' hi_φ2]
        congr 1; exact integral_congr fun s _ => by ring
      linarith [hnn, this, h1', hring]
    have hrhs_eq : ∫ s in a..b, (φ' s+(φ s) ^ 2)*‖ψ s‖ ^ 2 =
        -(ω ^ 2 * ∫ s in Ioc a b, (Real.sin (ω * (s-a))/(Real.sin (ω * (s-a)) + δ))*‖ψ s‖ ^ 2):=by
      rw [← integral_of_le hab.le, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_neg]
      refine integral_congr fun s _ => ?_
      dsimp only [φ', w]; ring
    linarith only [hge, hrhs_eq]
  let fn : ℕ → ℝ → ℝ:=fun k s =>
    (Real.sin (ω * (s-a))/(Real.sin (ω * (s-a))+1/((k : ℝ)+1)))*‖ψ s‖ ^ 2
  have hdct : Tendsto (fun k => ∫ s in Ioc a b, fn k s) atTop (𝓝 (∫ s in Ioc a b, ‖ψ s‖ ^ 2)):=by
    refine tendsto_integral_of_dominated_convergence (fun s => ‖ψ s‖ ^ 2)
      (fun k => ?_) hψ_sq_int (fun k => ?_) ?_
    · have hcont : ContinuousOn (fn k) (Icc a b):=by
        have hden : ContinuousOn (fun s => Real.sin (ω * (s-a))+1/((k : ℝ)+1)) (Icc a b):=by fun_prop
        have hpos : ∀ s ∈ Icc a b, 0 < Real.sin (ω * (s-a))+1/((k : ℝ)+1):=fun s hs => by
          have harg : 0 ≤ ω * (s-a) ∧ ω * (s-a) ≤ π :=
            ⟨mul_nonneg hω_pos.le (sub_nonneg.mpr hs.1),
             by calc ω * (s-a) ≤ ω * (b-a):=mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) hω_pos.le
                  _=π:=div_mul_cancel₀ π (sub_pos.mpr hab).ne'⟩
          linarith [Real.sin_nonneg_of_nonneg_of_le_pi harg.1 harg.2, (show (0 : ℝ) < 1/((k : ℝ)+1) by positivity)]
        exact ((by fun_prop : ContinuousOn _ _).div hden (fun s hs => (hpos s hs).ne')).mul (hψ_cont.norm.pow 2)
      exact hcont.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have harg : 0 ≤ ω * (s-a) ∧ ω * (s-a) ≤ π :=
        ⟨mul_nonneg hω_pos.le (sub_nonneg.mpr hs.1.le),
         by calc ω * (s-a) ≤ ω * (b-a):=mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) hω_pos.le
              _=π:=div_mul_cancel₀ π (sub_pos.mpr hab).ne'⟩
      have hsn:=Real.sin_nonneg_of_nonneg_of_le_pi harg.1 harg.2
      have hδp : (0 : ℝ) < 1/((k : ℝ)+1):=by positivity
      have hfrac_nn : 0 ≤ Real.sin (ω * (s-a))/(Real.sin (ω * (s-a))+1/((k : ℝ)+1)) :=
        div_nonneg hsn (by linarith)
      have hfrac_le : Real.sin (ω * (s-a))/(Real.sin (ω * (s-a))+1/((k : ℝ)+1)) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg hfrac_nn (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) hfrac_le
    · have hae : ∀ᵐ s ∂(volume.restrict (Ioc a b)), s ∈ Ioo a b:=by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hae] with s hs
      have hsin_p : 0 < Real.sin (ω * (s-a)) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos hω_pos (sub_pos.mpr hs.1))
          (by calc ω * (s-a) < ω * (b-a):=mul_lt_mul_of_pos_left (sub_lt_sub_right hs.2 a) hω_pos
                _=π:=div_mul_cancel₀ π (sub_pos.mpr hab).ne')
      have hinv : Tendsto (fun k : ℕ => (1 : ℝ)/((k : ℝ)+1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hdiv : Tendsto (fun k : ℕ => Real.sin (ω * (s-a))/(Real.sin (ω * (s-a))+(1 : ℝ)/((k : ℝ)+1)))
          atTop (𝓝 (Real.sin (ω * (s-a))/(Real.sin (ω * (s-a))+0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add hinv) (by linarith : Real.sin (ω * (s-a))+0 ≠ 0)
      rw [add_zero, div_self hsin_p.ne'] at hdiv
      simpa [fn, one_mul] using hdiv.mul_const (‖ψ s‖ ^ 2)
  rw [integral_of_le hab.le]
  exact le_of_tendsto (hdct.const_mul (ω ^ 2)) (Eventually.of_forall fun k => hstep _ (by positivity))
end RelaxedVarB
section RelaxedVarC
lemma weak_seq_compact_L2 {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (g : ℕ → ℝ → EuclideanSpace ℝ (Fin m))
    (hmem : ∀ k, MemLp (g k) 2 (volume.restrict (Ioc (0 : ℝ) (2*π))))
    (hbd : ∀ k, ∫ s in (0 : ℝ)..2*π, ‖g k s‖ ^ 2 ≤ B) :
    ∃ (φ : ℕ → ℕ) (glim : ℝ → EuclideanSpace ℝ (Fin m)), StrictMono φ ∧
      MemLp glim 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) ∧
      (∀ (h : ℝ → EuclideanSpace ℝ (Fin m)),
        MemLp h 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) →
        Tendsto (fun k => ∫ s in (0 : ℝ)..2*π, inner ℝ (g (φ k) s) (h s)) atTop
          (𝓝 (∫ s in (0 : ℝ)..2*π, inner ℝ (glim s) (h s)))) ∧
      ∫ s in (0 : ℝ)..2*π, ‖glim s‖ ^ 2 ≤ B:=by
  have h2pi : (0 : ℝ) < 2*π:=Real.two_pi_pos
  have hcoord : ∀ (S : Finset (Fin m)),
      ∃ (φ : ℕ → ℕ) (c : Fin m → ℝ → ℝ), StrictMono φ ∧
        (∀ i ∈ S, MemLp (c i) 2 (volume.restrict (Ioc (0 : ℝ) 1))) ∧
        (∀ i ∈ S, ∀ (f : ℝ → ℝ), MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) →
          Tendsto (fun k => ∫ t in (0 : ℝ)..1, g (φ k) (2*π*t) i*f t) atTop
            (𝓝 (∫ t in (0 : ℝ)..1, c i t*f t))):=by
    intro S
    have hqmp_mul : MeasurePreserving (fun t : ℝ => 2*π*t)
        (volume.restrict (Ioc (0 : ℝ) 1))
        ((ENNReal.ofReal (2*π)⁻¹) • volume.restrict (Ioc (0 : ℝ) (2*π))):=by
      refine ⟨by fun_prop, ?_⟩
      have hmap : Measure.map (fun t : ℝ => 2*π*t) (volume.restrict (Ioc 0 1)) =
          (Measure.map (fun t : ℝ => 2*π*t) volume).restrict (Ioc 0 (2*π)):=by
        rw [Measure.restrict_map (by fun_prop) measurableSet_Ioc]
        have hpre : (fun t : ℝ => 2*π*t) ⁻¹' Ioc 0 (2*π)=Ioc 0 1:=by
          ext x; simp only [mem_preimage, mem_Ioc]; constructor
          · rintro ⟨h1, h2⟩; exact ⟨(mul_pos_iff_of_pos_left h2pi).mp h1, by nlinarith⟩
          · rintro ⟨h1, h2⟩; exact ⟨mul_pos h2pi h1, mul_le_of_le_one_right h2pi.le h2⟩
        rw [hpre]
      rw [hmap, Real.map_volume_mul_left h2pi.ne', Measure.restrict_smul, abs_inv, abs_of_pos h2pi]
    have hcomp_m : ∀ (f : ℝ → EuclideanSpace ℝ (Fin m)),
        MemLp f 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) →
        MemLp (fun t : ℝ => f (2*π*t)) 2 (volume.restrict (Ioc (0 : ℝ) 1)):=fun f hf =>
      (hf.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hqmp_mul
    induction S using Finset.induction_on with
    | empty => exact ⟨id, fun _ _ => 0, strictMono_id, by simp, by simp⟩
    | @insert a S ha ih =>
      obtain ⟨φ₁, c₁, hφ₁, hmem₁, hlim₁⟩:=ih
      have hg_a_mem : ∀ k, MemLp (fun t => g (φ₁ k) (2*π*t) a) 2
          (volume.restrict (Ioc (0 : ℝ) 1)):=fun k =>
        clm_comp_memLp (EuclideanSpace.proj a) (hcomp_m _ (hmem (φ₁ k)))
      have hg_a_bd : ∀ k, ∫ t in (0 : ℝ)..1, (g (φ₁ k) (2*π*t) a) ^ 2 ≤ B/(2*π):=by
        intro k
        have hch:=integral_comp_mul_left (fun s => (g (φ₁ k) s a) ^ 2) h2pi.ne' (a:=(0 : ℝ)) (b:=1)
        simp only [mul_zero, mul_one, smul_eq_mul] at hch
        rw [hch]
        have hle : ∫ s in (0 : ℝ)..2*π, (g (φ₁ k) s a) ^ 2 ≤ B:=by
          refine (intervalIntegral.integral_mono_on h2pi.le ?_ ?_ fun s _ => ?_).trans (hbd (φ₁ k))
          · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
              (((clm_comp_memLp (EuclideanSpace.proj a) (hmem (φ₁ k))).integrable_norm_pow two_ne_zero).congr
                (Eventually.of_forall fun s => by simp [sq_abs]))
          · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
              ((hmem (φ₁ k)).integrable_norm_pow two_ne_zero)
          · rw [EuclideanSpace.norm_sq_eq]
            exact Finset.single_le_sum (fun i _ => sq_nonneg ‖g (φ₁ k) s i‖) (Finset.mem_univ a)
              |>.trans_eq' (by simp [sq_abs])
        rw [show B/(2*π)=(2*π)⁻¹ * B by ring]
        exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h2pi.le)
      obtain ⟨φ₂, ca, hφ₂, hca_mem, hca_lim⟩ :=
        weak_seq_compact_L2_Ioc01 (div_nonneg hB h2pi.le)
          (fun k t => g (φ₁ k) (2*π*t) a) hg_a_mem hg_a_bd
      refine ⟨φ₁ ∘ φ₂, Function.update c₁ a ca, hφ₁.comp hφ₂, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hmemS
        · simpa using hca_mem
        · have hne : i ≠ a:=fun h => ha (h ▸ hmemS)
          simpa [hne] using hmem₁ i hmemS
      · intro i hi f hf
        rcases Finset.mem_insert.mp hi with rfl | hmemS
        · simpa [Function.comp_def] using hca_lim f hf
        · have hne : i ≠ a:=fun h => ha (h ▸ hmemS)
          simpa [hne, Function.comp_def] using (hlim₁ i hmemS f hf).comp hφ₂.tendsto_atTop
  obtain ⟨φ, c, hφ, hcmem, hclim⟩:=hcoord Finset.univ
  let glim : ℝ → EuclideanSpace ℝ (Fin m):=fun s =>
    WithLp.toLp 2 (fun i => c i (s/(2*π)))
  have hglim_mem : MemLp glim 2 (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
    have hqmp : MeasurePreserving (fun s : ℝ => s/(2*π))
        (volume.restrict (Ioc (0 : ℝ) (2*π)))
        ((ENNReal.ofReal (2*π)) • volume.restrict (Ioc (0 : ℝ) 1)):=by
      refine ⟨by fun_prop, ?_⟩
      have hdiv_eq : (fun s : ℝ => s/(2*π))=fun s => (2*π)⁻¹ * s:=by
        ext s; ring
      rw [hdiv_eq]
      have hmap : Measure.map (fun s : ℝ => (2*π)⁻¹ * s)
          (volume.restrict (Ioc 0 (2*π))) =
          (Measure.map (fun s : ℝ => (2*π)⁻¹ * s) volume).restrict (Ioc 0 1):=by
        rw [Measure.restrict_map (by fun_prop) measurableSet_Ioc]
        have hpre : (fun s : ℝ => (2*π)⁻¹ * s) ⁻¹' Ioc 0 1=Ioc 0 (2*π):=by
          ext s; simp only [mem_preimage, mem_Ioc]; constructor
          · rintro ⟨h1, h2⟩; exact ⟨(mul_pos_iff_of_pos_left (inv_pos.mpr h2pi)).mp h1, by nlinarith [mul_inv_cancel₀ h2pi.ne']⟩
          · rintro ⟨h1, h2⟩; exact ⟨mul_pos (inv_pos.mpr h2pi) h1,
              by calc (2*π)⁻¹ * s ≤ (2*π)⁻¹ * (2*π):=mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr h2pi.le)
                    _=1:=inv_mul_cancel₀ h2pi.ne'⟩
        rw [hpre]
      rw [hmap, Real.map_volume_mul_left (inv_ne_zero h2pi.ne'), Measure.restrict_smul, abs_inv, abs_inv, inv_inv, abs_of_pos h2pi]
    have hc_pull : ∀ i : Fin m, MemLp (fun s => c i (s/(2*π))) 2
        (volume.restrict (Ioc (0 : ℝ) (2*π))):=fun i =>
      ((hcmem i (Finset.mem_univ i)).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hqmp
    have hsum_eq : glim=fun s => ∑ i : Fin m, c i (s/(2*π)) • EuclideanSpace.single i (1 : ℝ):=by
      funext s; ext j; simp only [glim]
      rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]
    rw [hsum_eq]
    refine memLp_finset_sum Finset.univ fun i _ => memLp_smul_const_vec (hc_pull i) _
  have hweak : ∀ h : ℝ → EuclideanSpace ℝ (Fin m),
      MemLp h 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) →
      Tendsto (fun k => ∫ s in (0 : ℝ)..2*π, inner ℝ (g (φ k) s) (h s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..2*π, inner ℝ (glim s) (h s))):=by
    intro h hh
    have hqmp_mul : MeasurePreserving (fun t : ℝ => 2*π*t)
        (volume.restrict (Ioc (0 : ℝ) 1))
        ((ENNReal.ofReal (2*π)⁻¹) • volume.restrict (Ioc (0 : ℝ) (2*π))):=by
      refine ⟨by fun_prop, ?_⟩
      have hmap : Measure.map (fun t : ℝ => 2*π*t) (volume.restrict (Ioc 0 1)) =
          (Measure.map (fun t : ℝ => 2*π*t) volume).restrict (Ioc 0 (2*π)):=by
        rw [Measure.restrict_map (by fun_prop) measurableSet_Ioc]
        have hpre : (fun t : ℝ => 2*π*t) ⁻¹' Ioc 0 (2*π)=Ioc 0 1:=by
          ext x; simp only [mem_preimage, mem_Ioc]; constructor
          · rintro ⟨h1, h2⟩; exact ⟨(mul_pos_iff_of_pos_left h2pi).mp h1, by nlinarith⟩
          · rintro ⟨h1, h2⟩; exact ⟨mul_pos h2pi h1, mul_le_of_le_one_right h2pi.le h2⟩
        rw [hpre]
      rw [hmap, Real.map_volume_mul_left h2pi.ne', Measure.restrict_smul, abs_inv, abs_of_pos h2pi]
    have hh_comp : ∀ i : Fin m, MemLp (fun t => h (2*π*t) i) 2
        (volume.restrict (Ioc (0 : ℝ) 1)):=fun i =>
      clm_comp_memLp (EuclideanSpace.proj i) ((hh.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hqmp_mul)
    have hsplit_inner : ∀ (f : ℝ → EuclideanSpace ℝ (Fin m)),
        MemLp f 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) →
        ∫ s in (0 : ℝ)..2*π, inner ℝ (f s) (h s) =
          (2*π) * ∑ i : Fin m, ∫ t in (0 : ℝ)..1, f (2*π*t) i*h (2*π*t) i:=by
      intro f hf
      have hch:=integral_comp_mul_left
        (fun s => inner ℝ (f s) (h s)) h2pi.ne' (a:=(0 : ℝ)) (b:=1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hch
      have heq_sum : ∀ t, inner ℝ (f (2*π*t)) (h (2*π*t)) =
          ∑ i : Fin m, f (2*π*t) i*h (2*π*t) i:=by
        intro t; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      have hterm_int : ∀ i : Fin m,
          IntervalIntegrable (fun t => f (2*π*t) i*h (2*π*t) i) volume 0 1:=fun i =>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
          ((clm_comp_memLp (EuclideanSpace.proj i) ((hf.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hqmp_mul)).integrable_mul (hh_comp i))
      have hi : ∫ t in (0 : ℝ)..1, inner ℝ (f (2*π*t)) (h (2*π*t)) =
          ∑ i : Fin m, ∫ t in (0 : ℝ)..1, f (2*π*t) i*h (2*π*t) i:=by
        rw [integral_congr (fun t _ => heq_sum t),
          intervalIntegral.integral_finset_sum fun i _ => hterm_int i]
      rw [hi] at hch
      have hne : (2*π) ≠ 0:=h2pi.ne'
      field_simp [hne] at hch ⊢
      linarith
    have hlim_sum : Tendsto (fun k =>
        (2*π) * ∑ i : Fin m, ∫ t in (0 : ℝ)..1, g (φ k) (2*π*t) i*h (2*π*t) i)
        atTop (𝓝 ((2*π) * ∑ i : Fin m, ∫ t in (0 : ℝ)..1, c i t*h (2*π*t) i)) :=
      Tendsto.const_mul (2*π) <|
        tendsto_finset_sum Finset.univ fun i _ => hclim i (Finset.mem_univ i) _ (hh_comp i)
    simpa [hsplit_inner _ (hmem _), hsplit_inner glim hglim_mem, glim,
      mul_div_cancel_left₀ _ h2pi.ne'] using hlim_sum
  have hlsc : ∫ s in (0 : ℝ)..2*π, ‖glim s‖ ^ 2 ≤ B:=by
    have hnn : ∀ k, 0 ≤ ∫ s in (0 : ℝ)..2*π, ‖g (φ k) s-glim s‖ ^ 2 :=
      fun k => intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _
    have hlim_cross:=hweak glim hglim_mem
    have hlim_rhs : Tendsto (fun k => B-2*(∫ s in (0 : ℝ)..2*π, inner ℝ (g (φ k) s) (glim s)) +
        ∫ s in (0 : ℝ)..2*π, ‖glim s‖ ^ 2)
        atTop (𝓝 (B - ∫ s in (0 : ℝ)..2*π, ‖glim s‖ ^ 2)):=by
      have hself : ∫ s in (0 : ℝ)..2*π, inner ℝ (glim s) (glim s) =
          ∫ s in (0 : ℝ)..2*π, ‖glim s‖ ^ 2 :=
        integral_congr fun s _ => real_inner_self_eq_norm_sq _
      convert (tendsto_const_nhds.sub (hlim_cross.const_mul 2)).add tendsto_const_nhds using 1
      rw [hself]; ring
    have hge : ∀ k, 0 ≤ B-2*(∫ s in (0 : ℝ)..2*π, inner ℝ (g (φ k) s) (glim s)) +
        ∫ s in (0 : ℝ)..2*π, ‖glim s‖ ^ 2:=by
      intro k
      have hi1 : IntervalIntegrable (fun s => ‖g (φ k) s‖ ^ 2) volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((hmem (φ k)).integrable_norm_pow two_ne_zero)
      have hi2 : IntervalIntegrable (fun s => 2*inner ℝ (g (φ k) s) (glim s)) volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
          (((memLp_inner_int (hmem (φ k)) hglim_mem).const_mul 2))
      have hi3 : IntervalIntegrable (fun s => ‖glim s‖ ^ 2) volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (hglim_mem.integrable_norm_pow two_ne_zero)
      have hexp : ∫ s in (0 : ℝ)..2*π, ‖g (φ k) s-glim s‖ ^ 2 =
          (∫ s in (0 : ℝ)..2*π, ‖g (φ k) s‖ ^ 2) -
          2*(∫ s in (0 : ℝ)..2*π, inner ℝ (g (φ k) s) (glim s)) +
          ∫ s in (0 : ℝ)..2*π, ‖glim s‖ ^ 2:=by
        rw [integral_congr (fun s _ => norm_sub_sq_real (g (φ k) s) (glim s)),
          intervalIntegral.integral_add (hi1.sub hi2) hi3,
          intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul]
      linarith [hnn k, hexp, hbd (φ k)]
    linarith [ge_of_tendsto hlim_rhs (Eventually.of_forall hge)]
  exact ⟨φ, glim, hφ, hglim_mem, hweak, hlsc⟩
structure H1Per (m : ℕ) where
  ψ₀ : EuclideanSpace ℝ (Fin m)
  g : ℝ → EuclideanSpace ℝ (Fin m)
  hg_per : Function.Periodic g (2*π)
  hg_mem : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) (2*π)))
  hmean : ∫ t in (0 : ℝ)..2*π, g t=0
noncomputable def perWrap {E : Type*} (g : ℝ → E) (s : ℝ) : E :=
  g (toIcoMod Real.two_pi_pos 0 s)
lemma perWrap_periodic {E : Type*} (g : ℝ → E) : Function.Periodic (perWrap g) (2*π):=by
  intro s
  simp only [perWrap, toIcoMod_add_right]
lemma perWrap_eq_on_Ico {E : Type*} (g : ℝ → E) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) (2*π)) :
    perWrap g s=g s:=by
  have hs' : s ∈ Ico (0 : ℝ) (0+2*π):=by simpa [zero_add] using hs
  simp only [perWrap, (toIcoMod_eq_self Real.two_pi_pos).mpr hs']
lemma perWrap_ae_eq {E : Type*} (g : ℝ → E) :
    perWrap g =ᵐ[volume.restrict (Ioc (0 : ℝ) (2*π))] g:=by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact perWrap_eq_on_Ico g ⟨hs.1.le, hs.2⟩
namespace H1Per
variable {m : ℕ}
noncomputable def eval (ψ : H1Per m) (s : ℝ) : EuclideanSpace ℝ (Fin m) :=
  ψ.ψ₀ + ∫ t in (0 : ℝ)..s, ψ.g t
lemma hg_int_Ioc (ψ : H1Per m) : IntegrableOn ψ.g (Ioc (0 : ℝ) (2*π)) :=
  ψ.hg_mem.integrable one_le_two
lemma hg_int_any (ψ : H1Per m) (a b : ℝ) : IntervalIntegrable ψ.g volume a b:=by
  have hint_per : ∀ k : ℤ, IntervalIntegrable ψ.g volume (k*(2*π)) ((k+1)*(2*π)):=by
    intro k
    have h0 : IntervalIntegrable ψ.g volume 0 (2*π) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr ψ.hg_int_Ioc
    have hshift:=h0.comp_sub_right (k*(2*π))
    have heq : (fun t => ψ.g (t-(k : ℝ)*(2*π))) = ψ.g:=funext fun t => by
      have hp:=ψ.hg_per.int_mul (-k) t
      simpa [zsmul_eq_mul, sub_eq_add_neg] using hp
    rw [heq] at hshift
    simpa [add_mul, one_mul, zero_add, add_comm] using hshift
  have hint_floor : ∀ n : ℕ, IntervalIntegrable ψ.g volume (-(n : ℝ)*(2*π)) ((n : ℝ)*(2*π)):=by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hL : IntervalIntegrable ψ.g volume (-((n : ℝ)+1)*(2*π)) (-(n : ℝ)*(2*π)):=by
        have hp:=hint_per (-(n : ℤ)-1)
        push_cast at hp
        convert hp using 2 <;> ring
      have hR : IntervalIntegrable ψ.g volume ((n : ℝ)*(2*π)) (((n : ℝ)+1)*(2*π)):=by
        have hp:=hint_per (n : ℤ)
        push_cast at hp
        exact hp
      have hcat:=(hL.trans ih).trans hR
      simpa [Nat.cast_succ] using hcat
  obtain ⟨N, hN⟩:=exists_nat_ge (max |a| |b| / (2*π))
  have h2pi : (0 : ℝ) < 2*π:=Real.two_pi_pos
  have ha_mem : a ∈ uIcc (-(N : ℝ)*(2*π)) ((N : ℝ)*(2*π)):=by
    rw [uIcc_of_le (by nlinarith)]
    have habs : |a| ≤ (N : ℝ)*(2*π):=by
      have:=(div_le_iff₀ h2pi).mp ((div_le_div_of_nonneg_right (le_max_left |a| |b|) h2pi.le).trans hN)
      linarith
    exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
  have hb_mem : b ∈ uIcc (-(N : ℝ)*(2*π)) ((N : ℝ)*(2*π)):=by
    rw [uIcc_of_le (by nlinarith)]
    have habs : |b| ≤ (N : ℝ)*(2*π):=by
      have:=(div_le_iff₀ h2pi).mp ((div_le_div_of_nonneg_right (le_max_right |a| |b|) h2pi.le).trans hN)
      linarith
    exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
  exact (hint_floor N).mono_set (uIcc_subset_uIcc ha_mem hb_mem)
lemma eval_sub (ψ : H1Per m) (a b : ℝ) : ψ.eval b - ψ.eval a = ∫ t in a..b, ψ.g t:=by
  dsimp only [eval]
  rw [add_sub_add_left_eq_sub, ← integral_add_adjacent_intervals
    (ψ.hg_int_any 0 a) (ψ.hg_int_any a b), add_sub_cancel_left]
lemma eval_periodic (ψ : H1Per m) : Function.Periodic ψ.eval (2*π):=by
  intro s
  have hdiff : ψ.eval (s+2*π) - ψ.eval s = ∫ t in s..s+2*π, ψ.g t :=
    ψ.eval_sub s (s+2*π)
  have hper:=ψ.hg_per.intervalIntegral_add_eq s 0
  rw [zero_add, ψ.hmean] at hper
  exact sub_eq_zero.mp (hdiff.trans hper)
lemma eval_continuous (ψ : H1Per m) : Continuous ψ.eval:=by
  rw [continuous_iff_continuousAt]
  intro s
  have hprim:=continuousOn_primitive_interval (μ:=volume)
    (a:=s-1) (b:=s+1)
    (by
      rw [uIcc_of_le (by linarith)]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (ψ.hg_int_any (s-1) (s+1))).congr_set_ae Ioc_ae_eq_Icc.symm)
  have hcont : ContinuousAt (fun x => ψ.eval (s-1) + ∫ t in (s-1)..x, ψ.g t) s :=
    continuousAt_const.add ((hprim.continuousAt (by
      rw [uIcc_of_le (by linarith)]
      exact Icc_mem_nhds (by linarith) (by linarith))))
  have heq' : ψ.eval=fun x => ψ.eval (s-1) + ∫ t in (s-1)..x, ψ.g t :=
    funext fun x => eq_add_of_sub_eq' (ψ.eval_sub (s-1) x)
  rw [heq']; exact hcont
noncomputable def energy (ψ : H1Per m) : ℝ :=
  ∫ s in (0 : ℝ)..2*π, ‖ψ.g s‖ ^ 2
noncomputable def mass (ψ : H1Per m) : ℝ :=
  ∫ s in (0 : ℝ)..2*π, ‖ψ.eval s‖ ^ 2
lemma H1Per.hg_mem_Ioc {m : ℕ} (ψ : H1Per m) (a b : ℝ) :
    MemLp ψ.g 2 (volume.restrict (Ioc a b)):=by
  have h2pi:=Real.two_pi_pos
  have hcov : ∀ k : ℤ, MemLp ψ.g 2 (volume.restrict (Ioc ((k : ℝ)*(2*π)) (((k : ℝ)+1)*(2*π)))):=by
    intro k
    have hmp:=(measurePreserving_add_right volume (-(k : ℝ)*(2*π))).restrict_preimage_emb
      (measurableEmbedding_addRight _)
    have hset : (fun x : ℝ => x + -(k : ℝ)*(2*π)) ⁻¹' Ioc (0 : ℝ) (2*π) =
        Ioc ((k : ℝ)*(2*π)) (((k : ℝ)+1)*(2*π)):=by
      ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp' : MeasurePreserving (fun x : ℝ => x + -(k : ℝ)*(2*π))
        (volume.restrict (Ioc ((k : ℝ)*(2*π)) (((k : ℝ)+1)*(2*π))))
        (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
      have h0:=(measurePreserving_add_right volume (-(k : ℝ)*(2*π))).restrict_preimage_emb
        (measurableEmbedding_addRight (-(k : ℝ)*(2*π))) (Ioc (0 : ℝ) (2*π))
      rw [show (· + -(k : ℝ)*(2*π)) ⁻¹' Ioc (0 : ℝ) (2*π) =
        Ioc ((k : ℝ)*(2*π)) (((k : ℝ)+1)*(2*π)) from hset] at h0
      exact h0
    have hpull : MemLp (fun x => ψ.g (x + -(k : ℝ)*(2*π))) 2
        (volume.restrict (Ioc ((k : ℝ)*(2*π)) (((k : ℝ)+1)*(2*π)))) :=
      ψ.hg_mem.comp_measurePreserving hmp'
    exact hpull.ae_eq (Eventually.of_forall fun x => by
      have hp:=ψ.hg_per.int_mul (-k) x
      simpa [zsmul_eq_mul, neg_mul] using hp)
  obtain ⟨N, hN⟩:=exists_nat_ge (max |a| |b| / (2*π))
  have hfin : ∀ n : ℕ, MemLp ψ.g 2 (volume.restrict (Ioc (-(n : ℝ)*(2*π)) ((n : ℝ)*(2*π)))):=by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hL : MemLp ψ.g 2 (volume.restrict (Ioc (-((n : ℝ)+1)*(2*π)) (-(n : ℝ)*(2*π)))):=by
        have hp:=hcov (-(n : ℤ)-1); push_cast at hp
        have h1 : (-(n : ℝ)-1)*(2*π) = -((n : ℝ)+1)*(2*π):=by ring
        have h2 : (-(n : ℝ)-1+1)*(2*π) = -(n : ℝ)*(2*π):=by ring
        rwa [h1, h2] at hp
      have hR : MemLp ψ.g 2 (volume.restrict (Ioc ((n : ℝ)*(2*π)) (((n : ℝ)+1)*(2*π)))):=by
        have hp:=hcov (n : ℤ); push_cast at hp; exact hp
      have hU:=memLp_union_set measurableSet_Ioc (measurableSet_Ioc.union measurableSet_Ioc) hL
        (memLp_union_set measurableSet_Ioc measurableSet_Ioc ih hR)
      refine hU.mono_measure (Measure.restrict_mono (show Ioc (-((n : ℕ).succ : ℝ)*(2*π)) (((n : ℕ).succ : ℝ)*(2*π)) ⊆ _ from fun x ⟨hx1, hx2⟩ => ?_) le_rfl)
      push_cast at hx1 hx2
      by_cases h1 : x ≤ -(n : ℝ)*(2*π)
      · exact Or.inl ⟨by linarith, h1⟩
      · by_cases h2 : x ≤ (n : ℝ)*(2*π)
        · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h2⟩)
        · exact Or.inr (Or.inr ⟨lt_of_not_ge h2, by linarith⟩)
  refine (hfin N).mono_measure (Measure.restrict_mono (show Ioc a b ⊆ Ioc (-(N : ℝ)*(2*π)) ((N : ℝ)*(2*π)) from fun x ⟨hx1, hx2⟩ => ?_) le_rfl)
  have ha_bd : |a| ≤ (N : ℝ)*(2*π) :=
    (div_le_iff₀ h2pi).mp ((div_le_div_of_nonneg_right (le_max_left |a| |b|) h2pi.le).trans hN)
  have hb_bd : |b| ≤ (N : ℝ)*(2*π) :=
    (div_le_iff₀ h2pi).mp ((div_le_div_of_nonneg_right (le_max_right |a| |b|) h2pi.le).trans hN)
  exact ⟨by linarith [(abs_le.mp ha_bd).1], by linarith [(abs_le.mp hb_bd).2]⟩
noncomputable def shift (ψ : H1Per m) (t₀ : ℝ) : H1Per m where
  ψ₀:=ψ.eval t₀
  g:=fun s => ψ.g (s+t₀)
  hg_per:=fun s => by simpa [add_assoc, add_comm, add_left_comm] using ψ.hg_per (s+t₀)
  hg_mem:=by
    have hmp:=(measurePreserving_add_right volume t₀).restrict_preimage_emb (measurableEmbedding_addRight t₀)
    have hset : (fun s : ℝ => s+t₀) ⁻¹' Ioc t₀ (t₀+2*π)=Ioc 0 (2*π):=by
      ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp' : MeasurePreserving (fun s : ℝ => s+t₀)
        (volume.restrict (Ioc (0 : ℝ) (2*π))) (volume.restrict (Ioc t₀ (t₀+2*π))):=by
      have h0:=(measurePreserving_add_right volume t₀).restrict_preimage_emb
        (measurableEmbedding_addRight t₀) (Ioc t₀ (t₀+2*π))
      rw [show (· + t₀) ⁻¹' Ioc t₀ (t₀+2*π)=Ioc (0 : ℝ) (2*π) from hset] at h0
      exact h0
    exact (H1Per.hg_mem_Ioc ψ t₀ (t₀+2*π)).comp_measurePreserving hmp'
  hmean:=by
    have h:=integral_comp_add_right ψ.g t₀ (a:=(0 : ℝ)) (b:=2*π)
    rw [zero_add, add_comm (2*π) t₀, ψ.hg_per.intervalIntegral_add_eq t₀ 0, zero_add, ψ.hmean] at h
    exact h
lemma shift_eval (ψ : H1Per m) (t₀ s : ℝ) : (ψ.shift t₀).eval s = ψ.eval (s+t₀):=by
  have h:=integral_comp_add_right ψ.g t₀ (a:=(0 : ℝ)) (b:=s)
  rw [zero_add] at h
  have hsub:=ψ.eval_sub t₀ (s+t₀)
  change ψ.eval t₀ + ∫ t in (0 : ℝ)..s, ψ.g (t+t₀) = ψ.eval (s+t₀)
  rw [h, ← hsub, add_sub_cancel]
lemma shift_energy (ψ : H1Per m) (t₀ : ℝ) : (ψ.shift t₀).energy = ψ.energy:=by
  have h:=integral_comp_add_right (fun s => ‖ψ.g s‖ ^ 2) t₀ (a:=(0 : ℝ)) (b:=2*π)
  have hper : Function.Periodic (fun s => ‖ψ.g s‖ ^ 2) (2*π):=fun s => by simp [ψ.hg_per s]
  rw [zero_add, add_comm (2*π) t₀, hper.intervalIntegral_add_eq t₀ 0, zero_add] at h
  exact h
lemma shift_mass (ψ : H1Per m) (t₀ : ℝ) : (ψ.shift t₀).mass = ψ.mass:=by
  have hper : Function.Periodic (fun s => ‖ψ.eval s‖ ^ 2) (2*π):=fun s => by simp [ψ.eval_periodic s]
  dsimp only [mass]
  simp_rw [shift_eval]
  have h:=integral_comp_add_right (fun s => ‖ψ.eval s‖ ^ 2) t₀ (a:=(0 : ℝ)) (b:=2*π)
  rw [zero_add, add_comm (2*π) t₀, hper.intervalIntegral_add_eq t₀ 0, zero_add] at h
  exact h
noncomputable def signVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : E :=
  open Classical in if v=0 then 0 else ‖v‖⁻¹ • v
def Admissible (ψ : H1Per m) : Prop :=
  ψ.mass=1 ∧ ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
    AEStronglyMeasurable u (volume.restrict (Ioc (0 : ℝ) (2*π))) ∧
    (∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ‖u s‖ ≤ 1) ∧
    (∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ψ.eval s ≠ 0 → u s=signVec (ψ.eval s)) ∧
    ∫ s in (0 : ℝ)..2*π, u s=0
lemma Admissible.shift {ψ : H1Per m} (hψ : ψ.Admissible) (t₀ : ℝ) : (ψ.shift t₀).Admissible:=by
  obtain ⟨hmass, u, hum, hubd, husgn, huint⟩:=hψ
  let uExt:=perWrap u
  refine ⟨by rw [shift_mass]; exact hmass, fun s => uExt (s+t₀), ?_, ?_, ?_, ?_⟩
  ·
    have hqmp : MeasurePreserving (fun s : ℝ => s+t₀)
        (volume.restrict (Ioc 0 (2*π))) (volume.restrict (Ioc t₀ (t₀+2*π))):=by
      have hm:=(measurePreserving_add_right volume t₀).restrict_preimage_emb
        (measurableEmbedding_addRight t₀) (Ioc t₀ (t₀+2*π))
      rw [show (· + t₀) ⁻¹' Ioc t₀ (t₀+2*π)=Ioc (0 : ℝ) (2*π) from by
        ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at hm
      exact hm
    have h2pi:=Real.two_pi_pos
    have hu_per : Function.Periodic uExt (2*π):=perWrap_periodic u
    have hu_ae : uExt =ᵐ[volume.restrict (Ioc (0 : ℝ) (2*π))] u:=perWrap_ae_eq u
    have hu_meas : AEStronglyMeasurable uExt (volume.restrict (Ioc (0 : ℝ) (2*π))):=hum.congr hu_ae.symm
    have hcov : ∀ k : ℤ, AEStronglyMeasurable uExt
        (volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π))):=by
      intro k
      have hm : MeasurePreserving (fun x : ℝ => x + -(k : ℝ)*(2*π))
          (volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π)))
          (volume.restrict (Ioc 0 (2*π))):=by
        have h0:=(measurePreserving_add_right volume (-(k : ℝ)*(2*π))).restrict_preimage_emb
          (measurableEmbedding_addRight (-(k : ℝ)*(2*π))) (Ioc (0 : ℝ) (2*π))
        rw [show (· + -(k : ℝ)*(2*π)) ⁻¹' Ioc (0 : ℝ) (2*π) =
          Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) from by
          ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
        exact h0
      have h:=hu_meas.comp_quasiMeasurePreserving hm.quasiMeasurePreserving
      exact h.congr (Eventually.of_forall fun x => by
        have hp:=hu_per.int_mul (-k) x; simpa [zsmul_eq_mul, neg_mul] using hp)
    let k : ℤ:=⌊t₀/(2*π)⌋
    have hk_le : (k : ℝ)*(2*π) ≤ t₀:=(le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hk_gt : t₀ < ((k : ℝ)+1)*(2*π):=(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    have hsub_u : Ioc t₀ (t₀+2*π) ⊆
        Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) ∪
        Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π):=by
      intro x ⟨hx1, hx2⟩
      by_cases hx : x ≤ ((k : ℝ)+1)*(2*π)
      · exact Or.inl ⟨lt_of_le_of_lt hk_le hx1, by linarith⟩
      · exact Or.inr ⟨lt_of_not_ge hx, by linarith⟩
    have hm_t0 : AEStronglyMeasurable uExt (volume.restrict (Ioc t₀ (t₀+2*π))):=by
      let s1:=Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π)
      let s2:=Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π)
      have h1 : AEStronglyMeasurable (Set.indicator s1 uExt) (volume.restrict (s1 ∪ s2)):=by
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_self_of_subset_left Set.subset_union_left]
        exact hcov k
      have h2 : AEStronglyMeasurable (Set.indicator s1ᶜ uExt) (volume.restrict (s1 ∪ s2)):=by
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc.compl, Measure.restrict_restrict measurableSet_Ioc.compl]
        exact (by simpa [Int.cast_add, Int.cast_one] using hcov (k+1) : AEStronglyMeasurable uExt (volume.restrict s2)).mono_measure
          (Measure.restrict_mono (show s1ᶜ ∩ (s1 ∪ s2) ⊆ s2 from fun x ⟨hx2, hx1⟩ => hx1.resolve_left hx2) le_rfl)
      have hu:=(h1.add h2).congr (Eventually.of_forall fun x => by
        by_cases hx : x ∈ s1
        · change Set.indicator s1 uExt x+Set.indicator s1ᶜ uExt x=uExt x
          rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (by simp [hx]), add_zero]
        · change Set.indicator s1 uExt x+Set.indicator s1ᶜ uExt x=uExt x
          rw [Set.indicator_of_notMem hx, Set.indicator_of_mem (by simp [hx]), zero_add])
      exact hu.mono_measure (Measure.restrict_mono hsub_u le_rfl)
    exact hm_t0.comp_quasiMeasurePreserving hqmp.quasiMeasurePreserving
  ·
    have h2pi:=Real.two_pi_pos
    have hu_per : Function.Periodic uExt (2*π):=perWrap_periodic u
    have hbd0 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ‖uExt s‖ ≤ 1:=by
      filter_upwards [perWrap_ae_eq u, hubd] with s hs hb; change ‖perWrap u s‖ ≤ 1; rwa [hs]
    have hcov : ∀ k : ℤ, ∀ᵐ s ∂(volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π))),
        ‖uExt s‖ ≤ 1:=by
      intro k
      have hm : MeasurePreserving (fun x : ℝ => x + -(k : ℝ)*(2*π))
          (volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π)))
          (volume.restrict (Ioc 0 (2*π))):=by
        have h0:=(measurePreserving_add_right volume (-(k : ℝ)*(2*π))).restrict_preimage_emb
          (measurableEmbedding_addRight (-(k : ℝ)*(2*π))) (Ioc (0 : ℝ) (2*π))
        rw [show (· + -(k : ℝ)*(2*π)) ⁻¹' Ioc (0 : ℝ) (2*π) =
          Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) from by
          ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
        exact h0
      filter_upwards [hm.quasiMeasurePreserving.ae hbd0] with x hx
      have hp : uExt (x + -(k : ℝ)*(2*π))=uExt x:=by
        have:=hu_per.int_mul (-k) x; simpa [zsmul_eq_mul, neg_mul] using this
      rwa [hp] at hx
    let k : ℤ:=⌊t₀/(2*π)⌋
    have hk_le : (k : ℝ)*(2*π) ≤ t₀:=(le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hk_gt : t₀ < ((k : ℝ)+1)*(2*π):=(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    have hsub_u : Ioc t₀ (t₀+2*π) ⊆
        Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) ∪
        Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π):=by
      intro x ⟨hx1, hx2⟩
      by_cases hx : x ≤ ((k : ℝ)+1)*(2*π)
      · exact Or.inl ⟨lt_of_le_of_lt hk_le hx1, by linarith⟩
      · exact Or.inr ⟨lt_of_not_ge hx, by linarith⟩
    have h_u : ∀ᵐ x ∂(volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) ∪
        Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π))), ‖uExt x‖ ≤ 1:=by
      rw [ae_restrict_union_iff]; exact ⟨hcov k, by simpa [Int.cast_add, Int.cast_one] using hcov (k+1)⟩
    have h_t0 : ∀ᵐ x ∂(volume.restrict (Ioc t₀ (t₀+2*π))), ‖uExt x‖ ≤ 1 :=
      ae_mono (Measure.restrict_mono hsub_u le_rfl) h_u
    have hmp : MeasurePreserving (fun s : ℝ => s+t₀)
        (volume.restrict (Ioc 0 (2*π))) (volume.restrict (Ioc t₀ (t₀+2*π))):=by
      have h0:=(measurePreserving_add_right volume t₀).restrict_preimage_emb
        (measurableEmbedding_addRight t₀) (Ioc t₀ (t₀+2*π))
      rw [show (· + t₀) ⁻¹' Ioc t₀ (t₀+2*π)=Ioc (0 : ℝ) (2*π) from by
        ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
      exact h0
    exact hmp.quasiMeasurePreserving.ae h_t0
  ·
    have h2pi:=Real.two_pi_pos
    have hu_per : Function.Periodic uExt (2*π):=perWrap_periodic u
    have hsgn0 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ψ.eval s ≠ 0 → uExt s=signVec (ψ.eval s):=by
      filter_upwards [perWrap_ae_eq u, husgn] with s hs hsg hne; change perWrap u s=_; rw [hs]; exact hsg hne
    have hcov : ∀ k : ℤ, ∀ᵐ s ∂(volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π))),
        ψ.eval s ≠ 0 → uExt s=signVec (ψ.eval s):=by
      intro k
      have hm : MeasurePreserving (fun x : ℝ => x + -(k : ℝ)*(2*π))
          (volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π)))
          (volume.restrict (Ioc 0 (2*π))):=by
        have h0:=(measurePreserving_add_right volume (-(k : ℝ)*(2*π))).restrict_preimage_emb
          (measurableEmbedding_addRight (-(k : ℝ)*(2*π))) (Ioc (0 : ℝ) (2*π))
        rw [show (· + -(k : ℝ)*(2*π)) ⁻¹' Ioc (0 : ℝ) (2*π) =
          Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) from by
          ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
        exact h0
      filter_upwards [hm.quasiMeasurePreserving.ae hsgn0] with x hx
      have h1 : uExt (x + -(k : ℝ)*(2*π))=uExt x:=by
        have:=hu_per.int_mul (-k) x; simpa [zsmul_eq_mul, neg_mul] using this
      have h2 : ψ.eval (x + -(k : ℝ)*(2*π)) = ψ.eval x:=by
        have:=ψ.eval_periodic.int_mul (-k) x; simpa [zsmul_eq_mul, neg_mul] using this
      rwa [h1, h2] at hx
    let k : ℤ:=⌊t₀/(2*π)⌋
    have hk_le : (k : ℝ)*(2*π) ≤ t₀:=(le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hk_gt : t₀ < ((k : ℝ)+1)*(2*π):=(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    have hsub_u : Ioc t₀ (t₀+2*π) ⊆
        Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) ∪
        Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π):=by
      intro x ⟨hx1, hx2⟩
      by_cases hx : x ≤ ((k : ℝ)+1)*(2*π)
      · exact Or.inl ⟨lt_of_le_of_lt hk_le hx1, by linarith⟩
      · exact Or.inr ⟨lt_of_not_ge hx, by linarith⟩
    have h_u : ∀ᵐ x ∂(volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) ∪
        Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π))),
        ψ.eval x ≠ 0 → uExt x=signVec (ψ.eval x):=by
      rw [ae_restrict_union_iff]; exact ⟨hcov k, by simpa [Int.cast_add, Int.cast_one] using hcov (k+1)⟩
    have h_t0 : ∀ᵐ x ∂(volume.restrict (Ioc t₀ (t₀+2*π))), ψ.eval x ≠ 0 → uExt x=signVec (ψ.eval x) :=
      ae_mono (Measure.restrict_mono hsub_u le_rfl) h_u
    have hmp : MeasurePreserving (fun s : ℝ => s+t₀)
        (volume.restrict (Ioc 0 (2*π))) (volume.restrict (Ioc t₀ (t₀+2*π))):=by
      have h0:=(measurePreserving_add_right volume t₀).restrict_preimage_emb
        (measurableEmbedding_addRight t₀) (Ioc t₀ (t₀+2*π))
      rw [show (· + t₀) ⁻¹' Ioc t₀ (t₀+2*π)=Ioc (0 : ℝ) (2*π) from by
        ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
      exact h0
    have h:=hmp.quasiMeasurePreserving.ae h_t0
    filter_upwards [h] with s hs; simpa [shift_eval] using hs
  ·
    have h:=integral_comp_add_right uExt t₀ (a:=(0 : ℝ)) (b:=2*π)
    rw [zero_add, add_comm (2*π) t₀, (perWrap_periodic u).intervalIntegral_add_eq t₀ 0, zero_add] at h
    rw [h, integral_of_le Real.two_pi_pos.le,
      MeasureTheory.integral_congr_ae (perWrap_ae_eq u),
      ← integral_of_le Real.two_pi_pos.le, huint]
end H1Per
end RelaxedVarC
section RelaxedVarD
lemma H1Per.signVec_norm_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ‖H1Per.signVec v‖ ≤ 1:=by
  classical
  unfold H1Per.signVec
  split_ifs with h
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
lemma H1Per.signVec_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E} (hv : v ≠ 0) :
    H1Per.signVec v=‖v‖⁻¹ • v:=by
  classical
  simp [H1Per.signVec, hv]
lemma H1Per.signVec_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) (v : E) :
    H1Per.signVec (c • v)=H1Per.signVec v:=by
  classical
  unfold H1Per.signVec
  by_cases hv : v=0
  · simp [hv]
  · have hcv : c • v ≠ 0:=smul_ne_zero hc.ne' hv
    simp only [hv, hcv, ↓reduceIte, norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev, smul_smul]
    congr 1; field_simp [hc.ne']
noncomputable def H1Per.smul {m : ℕ} (c : ℝ) (ψ : H1Per m) : H1Per m where
  ψ₀:=c • ψ.ψ₀
  g:=fun s => c • ψ.g s
  hg_per:=fun s => by simp [ψ.hg_per s]
  hg_mem:=ψ.hg_mem.const_smul c
  hmean:=by rw [intervalIntegral.integral_smul, ψ.hmean, smul_zero]
lemma H1Per.smul_eval {m : ℕ} (c : ℝ) (ψ : H1Per m) (s : ℝ) :
    (ψ.smul c).eval s=c • ψ.eval s:=by
  simp only [H1Per.eval, H1Per.smul, intervalIntegral.integral_smul, smul_add]
lemma H1Per.smul_mass {m : ℕ} (c : ℝ) (ψ : H1Per m) :
    (ψ.smul c).mass=c ^ 2 * ψ.mass:=by
  simp only [H1Per.mass, H1Per.smul_eval, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    intervalIntegral.integral_const_mul]
lemma H1Per.smul_energy {m : ℕ} (c : ℝ) (ψ : H1Per m) :
    (ψ.smul c).energy=c ^ 2 * ψ.energy:=by
  simp only [H1Per.energy, H1Per.smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    intervalIntegral.integral_const_mul]
lemma H1Per.Admissible.smul_pos {m : ℕ} {ψ : H1Per m} {c : ℝ} (hc : 0 < c)
    (hm : (ψ.smul c).mass=1)
    (hu : ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
      AEStronglyMeasurable u (volume.restrict (Ioc (0 : ℝ) (2*π))) ∧
      (∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ‖u s‖ ≤ 1) ∧
      (∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ψ.eval s ≠ 0 → u s=H1Per.signVec (ψ.eval s)) ∧
      ∫ s in (0 : ℝ)..2*π, u s=0) :
    (ψ.smul c).Admissible:=by
  obtain ⟨u, hum, hubd, husgn, huint⟩:=hu
  refine ⟨hm, u, hum, hubd, ?_, huint⟩
  filter_upwards [husgn] with s hs hne
  rw [H1Per.smul_eval] at hne ⊢
  have hv : ψ.eval s ≠ 0:=fun h => hne (by simp [h])
  rw [hs hv, H1Per.signVec_smul_pos hc]
lemma smooth_test_to_H1Per {m : ℕ}
    (γ : ℝ → EuclideanSpace ℝ (Fin m))
    (hγ_s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ)
    (hγ_p : Function.Periodic γ (2*π))
    (hγ_u : ∀ s, ‖deriv γ s‖=1)
    (φ : ℝ → ℝ)
    (hφ_s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφ_p : Function.Periodic φ (2*π))
    (hfail : ∫ s in (0 : ℝ)..2*π, ((deriv φ s) ^ 2+‖deriv (deriv γ) s‖ ^ 2*(φ s) ^ 2) <
      ∫ s in (0 : ℝ)..2*π, (φ s) ^ 2) :
    ∃ ψ : H1Per m, ψ.Admissible ∧ ψ.energy < 1:=by
  have h2pi:=Real.two_pi_pos
  have hγ1 : ContDiff ℝ 1 (deriv γ):=(hγ_s.of_le (WithTop.coe_le_coe.mpr le_top)).deriv'
  have hγ2 : Continuous (deriv (deriv γ)):=(hγ1.continuous_deriv le_rfl)
  have hφ1 : ContDiff ℝ 1 φ:=hφ_s.of_le (by simp)
  have hφd_c : Continuous (deriv φ):=hφ1.continuous_deriv le_rfl
  have hγ1_p : Function.Periodic (deriv γ) (2*π):=fun s => by
    have:=congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin m) => deriv f s) (funext hγ_p)
    simpa [deriv_comp_add_const] using this
  have hγ2_p : Function.Periodic (deriv (deriv γ)) (2*π):=fun s => by
    have:=congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin m) => deriv f s) (funext hγ1_p)
    simpa [deriv_comp_add_const] using this
  have hφd_p : Function.Periodic (deriv φ) (2*π):=fun s => by
    have:=congrArg (fun f : ℝ → ℝ => deriv f s) (funext hφ_p)
    simpa [deriv_comp_add_const] using this
  have horth : ∀ s, inner ℝ (deriv γ s) (deriv (deriv γ) s)=0:=fun s => by
    have hsq : ∀ t, ‖deriv γ t‖ ^ 2=1:=fun t => by rw [hγ_u t]; norm_num
    have hd : HasDerivAt (fun t => inner ℝ (deriv γ t) (deriv γ t))
        (inner ℝ (deriv γ s) (deriv (deriv γ) s)+inner ℝ (deriv (deriv γ) s) (deriv γ s)) s :=
      (hγ1.differentiable_one s).hasDerivAt.inner ℝ (hγ1.differentiable_one s).hasDerivAt
    have hd0 : HasDerivAt (fun t => inner ℝ (deriv γ t) (deriv γ t)) 0 s:=by
      have : (fun t => inner ℝ (deriv γ t) (deriv γ t))=fun _ => (1 : ℝ):=by
        ext t; rw [real_inner_self_eq_norm_sq, hsq t]
      rw [this]; exact hasDerivAt_const s 1
    have heq:=hd.unique hd0
    have hcomm : inner ℝ (deriv (deriv γ) s) (deriv γ s)=inner ℝ (deriv γ s) (deriv (deriv γ) s) :=
      real_inner_comm _ _
    linarith [heq, hcomm]
  set gap : ℝ:=(∫ s in (0 : ℝ)..2*π, (φ s) ^ 2) -
    ∫ s in (0 : ℝ)..2*π, ((deriv φ s) ^ 2+‖deriv (deriv γ) s‖ ^ 2*(φ s) ^ 2)
  have hgap : 0 < gap:=sub_pos.mpr hfail
  set K : ℝ:=∫ s in (0 : ℝ)..2*π, ‖deriv (deriv γ) s‖ ^ 2
  have hK_nn : 0 ≤ K:=intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _
  set ε2 : ℝ:=gap/(2*(K+1))
  have hε2_pos : 0 < ε2:=div_pos hgap (by positivity)
  let φε : ℝ → ℝ:=fun s => √ ((φ s) ^ 2 + ε2)
  have hφε_pos : ∀ s, 0 < φε s:=fun s => Real.sqrt_pos.mpr (by positivity)
  have hφε_d : ∀ s, HasDerivAt φε (φ s*deriv φ s / φε s) s:=fun s => by
    have hinner : HasDerivAt (fun t => (φ t) ^ 2 + ε2) (2 * φ s*deriv φ s) s:=by
      have hp:=((hφ1.differentiable_one s).hasDerivAt.pow 2).add_const ε2
      exact hp.congr_deriv (by ring)
    refine (hinner.sqrt (by positivity : (φ s) ^ 2 + ε2 ≠ 0)).congr_deriv ?_
    dsimp only [φε]; field_simp [(hφε_pos s).ne']
  let φε' : ℝ → ℝ:=fun s => φ s*deriv φ s / φε s
  have hφε'_cont : Continuous φε' :=
    (hφ1.continuous.mul hφd_c).div (by fun_prop : Continuous φε) (fun s => (hφε_pos s).ne')
  have hφε'_p : Function.Periodic φε' (2*π):=fun s => by
    simp [φε', φε, hφ_p s, hφd_p s]
  let raw : ℝ → EuclideanSpace ℝ (Fin m):=fun s => φε s • deriv γ s
  let raw' : ℝ → EuclideanSpace ℝ (Fin m):=fun s => φε' s • deriv γ s + φε s • deriv (deriv γ) s
  have hraw_d : ∀ s, HasDerivAt raw (raw' s) s:=fun s =>
    ((hφε_d s).smul (hγ1.differentiable_one s).hasDerivAt).congr_deriv (by dsimp only [raw']; rw [add_comm])
  have hraw'_cont : Continuous raw' :=
    (hφε'_cont.smul hγ1.continuous).add ((by fun_prop : Continuous φε).smul hγ2)
  have hraw'_p : Function.Periodic raw' (2*π):=fun s => by
    simp [raw', φε, hφ_p s, hφε'_p s, hγ1_p s, hγ2_p s]
  have hraw_eval : ∀ s, raw 0 + ∫ t in (0 : ℝ)..s, raw' t=raw s:=fun s => by
    have hftc:=integral_eq_sub_of_hasDerivAt (fun t _ => hraw_d t)
      (hraw'_cont.intervalIntegrable 0 s)
    rw [hftc, add_sub_cancel]
  let ψr : H1Per m :=
    { ψ₀:=raw 0
      g:=raw'
      hg_per:=hraw'_p
      hg_mem:=continuousOn_memLp_Ioc hraw'_cont.continuousOn
      hmean:=by
        have:=hraw_eval (2*π)
        have hper : raw (2*π)=raw 0:=by
          dsimp only [raw, φε]; rw [show φ (2*π) = φ 0 by simpa using hφ_p 0,
            show deriv γ (2*π)=deriv γ 0 by simpa using hγ1_p 0]
        rw [hper] at this
        have h0 : raw 0 + ∫ t in (0 : ℝ)..2*π, raw' t=raw 0+0:=by rw [this, add_zero]
        exact add_left_cancel h0 }
  have hψr_eval : ∀ s, ψr.eval s=raw s:=hraw_eval
  have hψr_mass_pos : 0 < ψr.mass:=by
    have h1 : ψr.mass = ∫ s in (0 : ℝ)..2*π, ((φ s) ^ 2 + ε2):=by
      refine integral_congr fun s _ => ?_
      rw [hψr_eval, norm_smul, hγ_u s, mul_one, Real.norm_of_nonneg (hφε_pos s).le,
        Real.sq_sqrt (by positivity)]
    rw [h1]
    have hle : ∫ s in (0 : ℝ)..2*π, ε2 ≤ ∫ s in (0 : ℝ)..2*π, ((φ s) ^ 2 + ε2) :=
      intervalIntegral.integral_mono_on h2pi.le intervalIntegrable_const
        (((hφ1.continuous.pow 2).add continuous_const).intervalIntegrable 0 (2*π)) fun s _ => by linarith [sq_nonneg (φ s)]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    exact (mul_pos h2pi hε2_pos).trans_le hle
  have hψr_lt : ψr.energy < ψr.mass:=by
    have hpt : ∀ s, ‖raw' s‖ ^ 2 ≤ (deriv φ s) ^ 2+‖deriv (deriv γ) s‖ ^ 2*((φ s) ^ 2 + ε2):=fun s => by
      have hsq : ‖raw' s‖ ^ 2=(φε' s) ^ 2+‖deriv (deriv γ) s‖ ^ 2*(φε s) ^ 2:=by
        dsimp only [raw']
        rw [norm_add_sq_real, norm_smul, norm_smul, hγ_u s, mul_one,
          Real.norm_eq_abs, Real.norm_of_nonneg (hφε_pos s).le,
          real_inner_smul_left, real_inner_smul_right, horth s, mul_zero, mul_zero, mul_zero,
          mul_pow, sq_abs]
        ring
      rw [hsq, Real.sq_sqrt (by positivity)]
      have hle_d : (φε' s) ^ 2 ≤ (deriv φ s) ^ 2:=by
        dsimp only [φε']
        rw [div_pow, Real.sq_sqrt (by positivity)]
        refine (div_le_iff₀ (by positivity : (0 : ℝ) < (φ s) ^ 2 + ε2)).mpr ?_
        have : (φ s*deriv φ s) ^ 2=(φ s) ^ 2*(deriv φ s) ^ 2:=by ring
        rw [this]
        nlinarith [sq_nonneg (deriv φ s), hε2_pos]
      linarith
    have he_le : ψr.energy ≤ (∫ s in (0 : ℝ)..2*π, ((deriv φ s) ^ 2+‖deriv (deriv γ) s‖ ^ 2*(φ s) ^ 2)) + ε2*K:=by
      have hi1 : IntervalIntegrable (fun s => (deriv φ s) ^ 2+‖deriv (deriv γ) s‖ ^ 2*(φ s) ^ 2) volume 0 (2*π) :=
        ((hφd_c.pow 2).add ((hγ2.norm.pow 2).mul (hφ1.continuous.pow 2))).intervalIntegrable 0 (2*π)
      have hi2 : IntervalIntegrable (fun s => ε2*‖deriv (deriv γ) s‖ ^ 2) volume 0 (2*π) :=
        (continuous_const.mul (hγ2.norm.pow 2)).intervalIntegrable 0 (2*π)
      calc ψr.energy
          ≤ ∫ s in (0 : ℝ)..2*π, ((deriv φ s) ^ 2+‖deriv (deriv γ) s‖ ^ 2*((φ s) ^ 2 + ε2)) :=
            intervalIntegral.integral_mono_on h2pi.le ((hraw'_cont.norm.pow 2).intervalIntegrable 0 (2*π))
              (((hφd_c.pow 2).add ((hγ2.norm.pow 2).mul ((hφ1.continuous.pow 2).add continuous_const))).intervalIntegrable 0 (2*π))
              (fun s _ => hpt s)
        _ = ∫ s in (0 : ℝ)..2*π, (((deriv φ s) ^ 2+‖deriv (deriv γ) s‖ ^ 2*(φ s) ^ 2) +
              ε2*‖deriv (deriv γ) s‖ ^ 2) :=
            integral_congr fun s _ => by ring
        _=(∫ s in (0 : ℝ)..2*π, ((deriv φ s) ^ 2+‖deriv (deriv γ) s‖ ^ 2*(φ s) ^ 2)) + ε2*K:=by
            rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
    have hm_ge : ∫ s in (0 : ℝ)..2*π, (φ s) ^ 2 ≤ ψr.mass:=by
      have h1 : ψr.mass = ∫ s in (0 : ℝ)..2*π, ((φ s) ^ 2 + ε2):=by
        refine integral_congr fun s _ => ?_
        rw [hψr_eval, norm_smul, hγ_u s, mul_one, Real.norm_of_nonneg (hφε_pos s).le,
          Real.sq_sqrt (by positivity)]
      rw [h1]
      exact intervalIntegral.integral_mono_on h2pi.le ((hφ1.continuous.pow 2).intervalIntegrable 0 (2*π))
        (((hφ1.continuous.pow 2).add continuous_const).intervalIntegrable 0 (2*π)) fun s _ => by linarith
    have hεK_lt : ε2*K < gap:=by
      dsimp only [ε2]
      calc (gap/(2*(K+1)))*K ≤ (gap/(2*(K+1)))*(K+1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hgap.le (by positivity))
        _=gap/2:=by field_simp [(by positivity : (0 : ℝ) < K+1).ne']
        _ < gap:=by linarith
    have he_lt : (∫ s in (0 : ℝ)..2*π, ((deriv φ s) ^ 2+‖deriv (deriv γ) s‖ ^ 2*(φ s) ^ 2)) + ε2*K <
        ∫ s in (0 : ℝ)..2*π, (φ s) ^ 2:=by
      dsimp only [gap] at hεK_lt
      linarith
    exact lt_of_le_of_lt he_le (lt_of_lt_of_le he_lt hm_ge)
  set c : ℝ:=(√ ψr.mass)⁻¹
  have hc_pos : 0 < c:=inv_pos.mpr (Real.sqrt_pos.mpr hψr_mass_pos)
  refine ⟨ψr.smul c, ?_, ?_⟩
  · refine H1Per.Admissible.smul_pos hc_pos ?_ ⟨deriv γ, ?_, ?_, ?_, ?_⟩
    · rw [H1Per.smul_mass]; dsimp only [c]
      rw [inv_pow, Real.sq_sqrt hψr_mass_pos.le, inv_mul_cancel₀ hψr_mass_pos.ne']
    · exact hγ1.continuous.aestronglyMeasurable
    · exact Eventually.of_forall fun s => (hγ_u s).le
    · refine Eventually.of_forall fun s _ => ?_
      rw [hψr_eval, H1Per.signVec_smul_pos (hφε_pos s), H1Per.signVec_of_ne_zero
        (by intro h; have:=hγ_u s; rw [h, norm_zero] at this; norm_num at this),
        hγ_u s, inv_one, one_smul]
    · have hftc:=integral_eq_sub_of_hasDerivAt
        (fun s _ => (hγ_s.differentiable (by simp) s).hasDerivAt) (hγ1.continuous.intervalIntegrable 0 (2*π))
      rw [hftc, show γ (2*π) = γ 0 by simpa using hγ_p 0, sub_self]
  · rw [H1Per.smul_energy]; dsimp only [c]
    rw [inv_pow, Real.sq_sqrt hψr_mass_pos.le, inv_mul_lt_iff₀ hψr_mass_pos, mul_one]
    exact hψr_lt
lemma h1_min_exists {m : ℕ}
    (hinit : ∃ ψ : H1Per m, ψ.Admissible ∧ ψ.energy < 1) :
    ∃ ψs : H1Per m, ψs.Admissible ∧ 0 < ψs.energy ∧ ψs.energy < 1 ∧
      ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy:=by
  have h2pi:=Real.two_pi_pos
  let S : Set ℝ:={e : ℝ | ∃ ψ : H1Per m, ψ.Admissible ∧ ψ.energy=e}
  obtain ⟨ψ0, hψ0_adm, hψ0_lt⟩:=hinit
  have hS_ne : S.Nonempty:=⟨ψ0.energy, ψ0, hψ0_adm, rfl⟩
  have hS_bdd : BddBelow S:=⟨0, by rintro e ⟨ψ, _, rfl⟩; exact intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _⟩
  set lams : ℝ:=sInf S
  have hlams_lt : lams < 1:=(csInf_le hS_bdd ⟨ψ0, hψ0_adm, rfl⟩).trans_lt hψ0_lt
  have hlams_nn : 0 ≤ lams:=le_csInf hS_ne fun e he => by
    obtain ⟨ψ, _, rfl⟩:=he; exact intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _
  have hmin_seq : ∀ k : ℕ, ∃ ψ : H1Per m, ψ.Admissible ∧ ψ.energy < lams+1/((k : ℝ)+1):=by
    intro k
    have hk_pos : (0 : ℝ) < 1/((k : ℝ)+1):=by positivity
    obtain ⟨e, ⟨ψ, hψa, rfl⟩, he⟩:=exists_lt_of_csInf_lt hS_ne (show lams < lams+1/((k : ℝ)+1) by linarith)
    exact ⟨ψ, hψa, he⟩
  choose seq hseq_adm hseq_e using hmin_seq
  have hE_bd : ∀ k, ∫ s in (0 : ℝ)..2*π, ‖(seq k).g s‖ ^ 2 ≤ 2:=fun k => by
    have h1 : (1 : ℝ)/((k : ℝ)+1) ≤ 1:=by
      refine (div_le_one (by positivity)).mpr ?_; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have h2 : (seq k).energy < lams+1/((k : ℝ)+1):=hseq_e k
    exact (by linarith [h2, hlams_lt, h1] : (seq k).energy ≤ 2)
  choose u hu_meas hu_bd hu_sgn hu_int using fun k => (hseq_adm k).2
  have hu_mem : ∀ k, MemLp (u k) 2 (volume.restrict (Ioc (0 : ℝ) (2*π))):=fun k =>
    MemLp.of_bound (hu_meas k) 1 (hu_bd k)
  have hu_L2_bd : ∀ k, ∫ s in (0 : ℝ)..2*π, ‖u k s‖ ^ 2 ≤ 2*π:=fun k => by
    rw [integral_of_le h2pi.le]
    have hle : ∫ s in Ioc (0 : ℝ) (2*π), ‖u k s‖ ^ 2 ≤ ∫ _ in Ioc (0 : ℝ) (2*π), (1 : ℝ):=by
      refine MeasureTheory.integral_mono_ae ((hu_mem k).integrable_norm_pow two_ne_zero)
        (integrableOn_const (hs:=measure_Ioc_lt_top.ne)) ?_
      filter_upwards [hu_bd k] with s hs
      have : ‖u k s‖ ^ 2 ≤ 1 ^ 2:=pow_le_pow_left₀ (norm_nonneg _) hs 2
      simpa using this
    simp [Real.volume_real_Ioc_of_le h2pi.le] at hle ⊢; exact hle
  obtain ⟨φ₁, glim₀, hφ₁, hglim_mem, hglim_weak, _⟩ :=
    weak_seq_compact_L2 (by norm_num : (0 : ℝ) ≤ 2) (fun k => (seq k).g) (fun k => (seq k).hg_mem) hE_bd
  obtain ⟨φ₂, ulim, hφ₂, hulim_mem, hulim_weak, _⟩ :=
    weak_seq_compact_L2 h2pi.le (fun k => u (φ₁ k)) (fun k => hu_mem (φ₁ k)) (fun k => hu_L2_bd (φ₁ k))
  let φ : ℕ → ℕ:=φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ:=hφ₁.comp hφ₂
  have hg_weak_φ : ∀ h, MemLp h 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) →
      Tendsto (fun k => ∫ s in (0 : ℝ)..2*π, inner ℝ ((seq (φ k)).g s) (h s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..2*π, inner ℝ (glim₀ s) (h s))) :=
    fun h hh => (hglim_weak h hh).comp hφ₂.tendsto_atTop
  have hosc_bd : ∀ k s₁ s₂, s₁ ∈ Icc (0 : ℝ) (2*π) → s₂ ∈ Icc (0 : ℝ) (2*π) →
      ‖(seq (φ k)).eval s₂-(seq (φ k)).eval s₁‖ ≤ √ 2*√ |s₂-s₁|:=by
    intro k s₁ s₂ hs₁ hs₂
    wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
    · rw [norm_sub_rev, abs_sub_comm]
      exact this s₂ s₁ hs₂ hs₁ (le_of_not_ge hle)
    rw [H1Per.eval_sub, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hL1:=((seq (φ k)).hg_int_Ioc).mono_set (Ioc_subset_Ioc hs₁.1 hs₂.2)
    have hnorm_le : ‖∫ t in s₁..s₂, (seq (φ k)).g t‖ ≤ ∫ t in Ioc s₁ s₂, ‖(seq (φ k)).g t‖:=by
      rw [integral_of_le hle]; exact norm_integral_le_integral_norm _
    have hcs : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        (∫ t in Ioc s₁ s₂, ‖(seq (φ k)).g t‖) ≤
          √ (∫ t in Ioc s₁ s₂, ‖(seq (φ k)).g t‖ ^ 2)*√ (s₂-s₁):=by
      intro _ _ _ _
      set I2 : ℝ:=∫ t in Ioc s₁ s₂, ‖(seq (φ k)).g t‖ ^ 2
      set L : ℝ:=s₂-s₁
      have hI2_nn : 0 ≤ I2:=MeasureTheory.integral_nonneg fun _ => sq_nonneg _
      have hL_nn : 0 ≤ L:=sub_nonneg.mpr hle
      have hsq_int : IntegrableOn (fun t => ‖(seq (φ k)).g t‖ ^ 2) (Ioc s₁ s₂) :=
        ((seq (φ k)).hg_mem.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hs₁.1 hs₂.2) le_rfl)).integrable_norm_pow two_ne_zero
      by_cases hL0 : L=0
      · have hs_eq : s₁=s₂:=by linarith
        subst hs_eq; simp [L]
      · have hL_p : 0 < L:=lt_of_le_of_ne hL_nn (Ne.symm hL0)
        by_cases hI0 : I2=0
        · have : ∀ᵐ t ∂(volume.restrict (Ioc s₁ s₂)), ‖(seq (φ k)).g t‖ ^ 2=0 :=
            (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hsq_int).mp hI0
          have h0 : ∫ t in Ioc s₁ s₂, ‖(seq (φ k)).g t‖=0 :=
            MeasureTheory.integral_eq_zero_of_ae (this.mono fun t ht => by simpa using sq_eq_zero_iff.mp ht)
          rw [h0, hI0, Real.sqrt_zero, zero_mul]
        · have hI_p : 0 < I2:=lt_of_le_of_ne hI2_nn (Ne.symm hI0)
          set α : ℝ:=√ (L/I2)
          have hα_p : 0 < α:=Real.sqrt_pos.mpr (div_pos hL_p hI_p)
          have hpt : ∀ t, ‖(seq (φ k)).g t‖ ≤ (α * ‖(seq (φ k)).g t‖ ^ 2 + α⁻¹)/2:=fun t => by
            have h0 : 0 ≤ (α * ‖(seq (φ k)).g t‖-1) ^ 2:=sq_nonneg _
            have hne : α ≠ 0:=hα_p.ne'
            have h1 : 2 * α * ‖(seq (φ k)).g t‖ ≤ α ^ 2*‖(seq (φ k)).g t‖ ^ 2+1:=by nlinarith
            have h2:=div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 2 * α)
            field_simp [hne] at h2 ⊢; linarith
          have hint:=MeasureTheory.integral_mono hL1.norm
            (((hsq_int.const_mul α).add (integrableOn_const (hs:=measure_Ioc_lt_top.ne))).div_const 2) hpt
          have hrhs_eq : (∫ t in Ioc s₁ s₂, ((α * ‖(seq (φ k)).g t‖ ^ 2 + α⁻¹)/2))=(α * I2+L * α⁻¹)/2:=by
            rw [MeasureTheory.integral_div,
              MeasureTheory.integral_add (hsq_int.const_mul α) (integrableOn_const (C:=α⁻¹) (hs:=measure_Ioc_lt_top.ne)),
              MeasureTheory.integral_const_mul, setIntegral_const, smul_eq_mul,
              Real.volume_real_Ioc_of_le hle]
          have hrhs : (α * I2+L * α⁻¹)/2=√ I2*√ L:=by
            have hα_eq : α = √ L/√ I2:=Real.sqrt_div hL_nn I2
            rw [hα_eq]
            have h1 : √ L ≠ 0:=(Real.sqrt_pos.mpr hL_p).ne'
            have h2 : √ I2 ≠ 0:=(Real.sqrt_pos.mpr hI_p).ne'
            field_simp [h1, h2]
            rw [Real.sq_sqrt hI2_nn, Real.sq_sqrt hL_nn]; ring
          calc ∫ t in Ioc s₁ s₂, ‖(seq (φ k)).g t‖
              ≤ ∫ t in Ioc s₁ s₂, (α * ‖(seq (φ k)).g t‖ ^ 2 + α⁻¹)/2:=hint
            _=(α * I2+L * α⁻¹)/2:=hrhs_eq
            _=√ I2*√ L:=hrhs
    have hI2_le : ∫ t in Ioc s₁ s₂, ‖(seq (φ k)).g t‖ ^ 2 ≤ 2:=by
      have hfull : IntegrableOn (fun t => ‖(seq (φ k)).g t‖ ^ 2) (Ioc (0 : ℝ) (2*π)) :=
        (seq (φ k)).hg_mem.integrable_norm_pow two_ne_zero
      calc ∫ t in Ioc s₁ s₂, ‖(seq (φ k)).g t‖ ^ 2
          ≤ ∫ t in Ioc (0 : ℝ) (2*π), ‖(seq (φ k)).g t‖ ^ 2 :=
            setIntegral_mono_set hfull (Eventually.of_forall fun _ => sq_nonneg _)
              (Ioc_subset_Ioc hs₁.1 hs₂.2).eventuallyLE
        _ = ∫ t in (0 : ℝ)..2*π, ‖(seq (φ k)).g t‖ ^ 2:=(integral_of_le h2pi.le).symm
        _ ≤ 2:=hE_bd (φ k)
    calc ‖∫ t in s₁..s₂, (seq (φ k)).g t‖
        ≤ ∫ t in Ioc s₁ s₂, ‖(seq (φ k)).g t‖:=hnorm_le
      _ ≤ √ (∫ t in Ioc s₁ s₂, ‖(seq (φ k)).g t‖ ^ 2)*√ (s₂-s₁):=hcs 0 0 le_rfl le_rfl
      _ ≤ √ 2*√ (s₂-s₁) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hI2_le) (Real.sqrt_nonneg _)
  have h0_bd : ∀ k, ‖(seq (φ k)).eval 0‖ ≤ √ (1/(2*π))+√ 2*√ (2*π):=by
    intro k
    have hpt : ∃ s₀ ∈ Icc (0 : ℝ) (2*π), ‖(seq (φ k)).eval s₀‖ ^ 2 ≤ 1/(2*π):=by
      by_contra hall
      push_neg at hall
      have hgt : 1 < (seq (φ k)).mass:=by
        dsimp only [H1Per.mass]
        have h1 : ∫ _ in (0 : ℝ)..2*π, (1/(2*π)) <
            ∫ s in (0 : ℝ)..2*π, ‖(seq (φ k)).eval s‖ ^ 2:=by
          obtain ⟨s_m, hs_m, hs_min⟩:=isCompact_Icc.exists_isMinOn ⟨0, le_rfl, h2pi.le⟩
            ((seq (φ k)).eval_continuous.norm.pow 2).continuousOn
          have hlt_m : 1/(2*π) < ‖(seq (φ k)).eval s_m‖ ^ 2:=hall s_m hs_m
          calc ∫ _ in (0 : ℝ)..2*π, (1/(2*π))
              = 2*π*(1/(2*π)):=by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
            _ < 2*π*‖(seq (φ k)).eval s_m‖ ^ 2:=mul_lt_mul_of_pos_left hlt_m h2pi
            _ = ∫ _ in (0 : ℝ)..2*π, ‖(seq (φ k)).eval s_m‖ ^ 2:=by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
            _ ≤ ∫ s in (0 : ℝ)..2*π, ‖(seq (φ k)).eval s‖ ^ 2 :=
                intervalIntegral.integral_mono_on h2pi.le intervalIntegrable_const
                  (((seq (φ k)).eval_continuous.norm.pow 2).intervalIntegrable 0 (2*π)) (fun s hs => hs_min hs)
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one_div_cancel h2pi.ne'] at h1
        exact h1
      linarith [(hseq_adm (φ k)).1]
    obtain ⟨s₀, hs₀, hle⟩:=hpt
    have hn0 : ‖(seq (φ k)).eval s₀‖ ≤ √ (1/(2*π)) :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hle
    have hosc:=hosc_bd k 0 s₀ ⟨le_rfl, h2pi.le⟩ hs₀
    have habs : |s₀-0| ≤ 2*π:=by rw [sub_zero, abs_of_nonneg hs₀.1]; exact hs₀.2
    calc ‖(seq (φ k)).eval 0‖
        ≤ ‖(seq (φ k)).eval s₀‖+‖(seq (φ k)).eval s₀-(seq (φ k)).eval 0‖:=by
          have:=norm_sub_le ((seq (φ k)).eval s₀) ((seq (φ k)).eval s₀-(seq (φ k)).eval 0)
          simpa [sub_sub_cancel] using this
      _ ≤ √ (1/(2*π))+√ 2*√ (2*π) :=
          add_le_add hn0 (hosc.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt habs) (Real.sqrt_nonneg _)))
  obtain ⟨ψ₀, _, ρ, hρ_mono, hψ0_lim⟩:=(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m))
    (√ (1/(2*π))+√ 2*√ (2*π))).tendsto_subseq
    (x:=fun k => (seq (φ k)).eval 0)
    (fun k => by rw [Metric.mem_closedBall, dist_zero_right]; exact h0_bd k)
  let τ : ℕ → ℕ:=φ ∘ ρ
  let gLim : ℝ → EuclideanSpace ℝ (Fin m):=perWrap glim₀
  have hgLim_mem : MemLp gLim 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) :=
    hglim_mem.ae_eq (perWrap_ae_eq glim₀).symm
  have hmean0 : ∫ t in (0 : ℝ)..2*π, gLim t=0:=by
    rw [integral_of_le h2pi.le, MeasureTheory.integral_congr_ae (perWrap_ae_eq glim₀),
      ← integral_of_le h2pi.le]
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_zero_left]
    have hclm:=(innerSL ℝ v).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (hglim_mem.integrable one_le_two))
    have hlim:=(hg_weak_φ (fun _ => v) (memLp_const v)).comp hρ_mono.tendsto_atTop
    have hzero : ∀ k, ∫ s in (0 : ℝ)..2*π, inner ℝ ((seq (τ k)).g s) v=0:=fun k => by
      have hc:=(innerSL ℝ v).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (seq (τ k)).hg_int_Ioc)
      have heq : (∫ s in (0 : ℝ)..2*π, inner ℝ ((seq (τ k)).g s) v) =
          inner ℝ v (∫ s in (0 : ℝ)..2*π, (seq (τ k)).g s):=by
        simpa [innerSL_apply_apply, real_inner_comm] using hc
      rw [heq, (seq (τ k)).hmean, inner_zero_right]
    have hlim' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (∫ s in (0 : ℝ)..2*π, inner ℝ (glim₀ s) v)) :=
      hlim.congr fun k => hzero k
    have heq_lim:=tendsto_nhds_unique tendsto_const_nhds hlim'
    have hrhs : (∫ s in (0 : ℝ)..2*π, inner ℝ (glim₀ s) v) =
        inner ℝ (∫ s in (0 : ℝ)..2*π, glim₀ s) v:=by
      simpa [innerSL_apply_apply, real_inner_comm] using hclm
    rw [← hrhs, ← heq_lim]
  let ψs : H1Per m :=
    { ψ₀:=ψ₀
      g:=gLim
      hg_per:=perWrap_periodic glim₀
      hg_mem:=hgLim_mem
      hmean:=hmean0 }
  have hpt_lim : ∀ s ∈ Icc (0 : ℝ) (2*π), Tendsto (fun k => (seq (τ k)).eval s) atTop (𝓝 (ψs.eval s)):=by
    intro s hs
    have hdiff_lim : Tendsto (fun k => ∫ t in (0 : ℝ)..s, (seq (τ k)).g t) atTop (𝓝 (∫ t in (0 : ℝ)..s, gLim t)):=by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hcoord : ∀ i : Fin m, Tendsto (fun k => (∫ t in (0 : ℝ)..s, (seq (τ k)).g t) i)
          atTop (𝓝 ((∫ t in (0 : ℝ)..s, gLim t) i)):=by
        intro i
        let h : ℝ → EuclideanSpace ℝ (Fin m):=Set.indicator (Ioc (0 : ℝ) s) (fun _ => EuclideanSpace.single i 1)
        have hh_mem : MemLp h 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) :=
          (memLp_const _).indicator measurableSet_Ioc
        have hlim:=(hg_weak_φ h hh_mem).comp hρ_mono.tendsto_atTop
        have hval : ∀ (f : ℝ → EuclideanSpace ℝ (Fin m)),
            IntegrableOn f (Ioc (0 : ℝ) (2*π)) →
            (∫ t in (0 : ℝ)..2*π, inner ℝ (f t) (h t))=(∫ t in (0 : ℝ)..s, f t) i:=by
          intro f hf
          rw [integral_of_le h2pi.le, integral_of_le hs.1]
          have h1 : ∫ t in Ioc (0 : ℝ) (2*π), inner ℝ (f t) (h t) =
              ∫ t in Ioc (0 : ℝ) s, inner ℝ (f t) (EuclideanSpace.single i 1):=by
            have heq : (fun t => inner ℝ (f t) (h t))=Set.indicator (Ioc 0 s) (fun t => inner ℝ (f t) (EuclideanSpace.single i 1)):=by
              ext t; by_cases ht : t ∈ Ioc 0 s
              · simp [h, Set.indicator_of_mem ht]
              · simp [h, Set.indicator_of_notMem ht]
            rw [heq, MeasureTheory.integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
              inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hs.2)]
          rw [h1]
          have hclm:=(EuclideanSpace.proj i).integral_comp_comm (hf.mono_set (Ioc_subset_Ioc_right hs.2))
          simpa [EuclideanSpace.inner_single_right] using hclm
        have hlim_c : Tendsto (fun k => (∫ t in (0 : ℝ)..s, (seq (τ k)).g t) i) atTop
            (𝓝 ((∫ t in (0 : ℝ)..s, glim₀ t) i)):=by
          have h1 : ∀ k, (∫ t in (0 : ℝ)..2*π, inner ℝ ((seq (τ k)).g t) (h t))=(∫ t in (0 : ℝ)..s, (seq (τ k)).g t) i :=
            fun k => hval _ (seq (τ k)).hg_int_Ioc
          have h2 : (∫ t in (0 : ℝ)..2*π, inner ℝ (glim₀ t) (h t))=(∫ t in (0 : ℝ)..s, glim₀ t) i :=
            hval glim₀ (hglim_mem.integrable one_le_two)
          rw [h2] at hlim; exact hlim.congr h1
        have heq_g : ∫ t in (0 : ℝ)..s, glim₀ t = ∫ t in (0 : ℝ)..s, gLim t:=by
          rw [integral_of_le hs.1, integral_of_le hs.1]
          exact MeasureTheory.integral_congr_ae
            (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) (perWrap_ae_eq glim₀).symm)
        rwa [heq_g] at hlim_c
      have hvec : Tendsto (fun k => ∫ t in (0 : ℝ)..s, (seq (τ k)).g t) atTop (𝓝 (∫ t in (0 : ℝ)..s, gLim t)):=by
        have hsum : ∀ v : EuclideanSpace ℝ (Fin m), v = ∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ):=by
          intro v; ext j; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]
        have heq1 : (fun k => ∫ t in (0 : ℝ)..s, (seq (τ k)).g t) =
            fun k => ∑ i : Fin m, (∫ t in (0 : ℝ)..s, (seq (τ k)).g t) i • EuclideanSpace.single i (1 : ℝ) :=
          funext fun k => hsum _
        rw [heq1, hsum (∫ t in (0 : ℝ)..s, gLim t)]
        exact tendsto_finset_sum Finset.univ fun i _ => (hcoord i).smul_const _
      exact tendsto_iff_norm_sub_tendsto_zero.mp hvec
    have heq : ∀ k, (seq (τ k)).eval s=(seq (τ k)).eval 0 + ∫ t in (0 : ℝ)..s, (seq (τ k)).g t:=fun k =>
      eq_add_of_sub_eq' ((seq (τ k)).eval_sub 0 s)
    simp_rw [heq]
    exact hψ0_lim.add hdiff_lim
  have hunif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ s ∈ Icc (0 : ℝ) (2*π),
      ‖(seq (τ k)).eval s - ψs.eval s‖ < ε:=by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_osc⟩ : ∃ δ > 0, √ 2*√ δ < ε / 3:=by
      refine ⟨(ε / (3*√ 2+1)) ^ 2, by positivity, ?_⟩
      rw [Real.sqrt_sq (by positivity)]
      have h1 : √ 2 * ε < (ε / 3)*(3*√ 2+1):=by nlinarith [Real.sqrt_nonneg 2]
      calc √ 2*(ε / (3*√ 2+1))
          = (√ 2 * ε)/(3*√ 2+1):=by ring
        _ < ε / 3:=(div_lt_iff₀ (by positivity)).mpr h1
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩:=(Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous ψs.eval_continuous.continuousOn)) (ε / 3) (by linarith)
    set η : ℝ:=min δ δ₂
    have hη_pos : 0 < η:=lt_min hδ_pos hδ₂_pos
    obtain ⟨M, hM⟩:=exists_nat_gt (2*π / η)
    let net : Finset ℕ:=Finset.range (M+1)
    let pt : ℕ → ℝ:=fun j => min (j*(2*π)/((M : ℝ)+1)) (2*π)
    have hpt_mem : ∀ j, pt j ∈ Icc (0 : ℝ) (2*π):=fun j =>
      ⟨le_min (by positivity) h2pi.le, min_le_right _ _⟩
    have hnet_lim : ∀ j ∈ net, ∃ N, ∀ k ≥ N, ‖(seq (τ k)).eval (pt j) - ψs.eval (pt j)‖ < ε / 3:=by
      intro j _
      exact Metric.tendsto_atTop.mp (hpt_lim (pt j) (hpt_mem j)) (ε / 3) (by linarith)
        |>.imp fun N hN k hk => by simpa [dist_eq_norm] using hN k hk
    choose Nnet hNnet using hnet_lim
    let N : ℕ:=net.sup' (by simp [net]) fun j => if h : j ∈ net then Nnet j h else 0
    refine ⟨N, fun k hk s hs => ?_⟩
    set j : ℕ:=min M (Nat.floor (s*((M : ℝ)+1)/(2*π)))
    have hj_le : j ≤ M:=min_le_left _ _
    have hj_mem : j ∈ net:=Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)
    have hdist_s : |s-pt j| < η:=by
      have hj_lo : (j : ℝ) ≤ s*((M : ℝ)+1)/(2*π) :=
        (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (div_nonneg (mul_nonneg hs.1 (by positivity)) h2pi.le))
      have hj_hi : s*((M : ℝ)+1)/(2*π) ≤ (j : ℝ)+1:=by
        by_cases hm : Nat.floor (s*((M : ℝ)+1)/(2*π)) ≤ M
        · simp only [j, min_eq_right hm]; exact (Nat.lt_floor_add_one _).le
        · have : s*((M : ℝ)+1)/(2*π) ≤ (M : ℝ)+1:=by rw [div_le_iff₀ h2pi]; nlinarith [hs.2]
          simp only [j, min_eq_left (le_of_not_ge hm)]; exact this
      have hstep_le : (j : ℝ)*(2*π)/((M : ℝ)+1) ≤ s:=by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ)+1)]
        have:=(le_div_iff₀ h2pi).mp hj_lo; linarith
      have hpt_eq : pt j=(j : ℝ)*(2*π)/((M : ℝ)+1):=min_eq_left (hstep_le.trans hs.2)
      rw [hpt_eq, abs_of_nonneg (sub_nonneg.mpr hstep_le)]
      have hdiff_le : s-(j : ℝ)*(2*π)/((M : ℝ)+1) ≤ (2*π)/((M : ℝ)+1):=by
        have:=(div_le_iff₀ h2pi).mp hj_hi
        have hM1 : (0 : ℝ) < (M : ℝ)+1:=by positivity
        rw [sub_le_iff_le_add]; field_simp [hM1.ne']; linarith
      have hmesh_lt : (2*π)/((M : ℝ)+1) < η:=by
        have:=(div_lt_iff₀ hη_pos).mp hM
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      exact hdiff_le.trans_lt hmesh_lt
    have hk_ge : Nnet j hj_mem ≤ k:=by
      have hsup : Nnet j hj_mem ≤ N:=by
        have hle:=Finset.le_sup' (f:=fun i => if h : i ∈ net then Nnet i h else 0) hj_mem
        simpa [hj_mem] using hle
      exact hsup.trans hk
    have h1 : ‖(seq (τ k)).eval s-(seq (τ k)).eval (pt j)‖ < ε / 3 :=
      (hosc_bd (ρ k) (pt j) s (hpt_mem j) hs).trans_lt
        ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdist_s.le.trans (min_le_left _ _)))
          (Real.sqrt_nonneg _)).trans_lt hδ_osc)
    have h2 : ‖(seq (τ k)).eval (pt j) - ψs.eval (pt j)‖ < ε / 3:=hNnet j hj_mem k hk_ge
    have h3 : ‖ψs.eval (pt j) - ψs.eval s‖ < ε / 3:=by
      have:=hδ₂ (pt j) (hpt_mem j) s hs (by
        rw [Real.dist_eq, abs_sub_comm]; exact hdist_s.trans_le (min_le_right _ _))
      simpa [dist_eq_norm] using this
    calc ‖(seq (τ k)).eval s - ψs.eval s‖
        = ‖((seq (τ k)).eval s-(seq (τ k)).eval (pt j)) +
            ((seq (τ k)).eval (pt j) - ψs.eval (pt j)) +
            (ψs.eval (pt j) - ψs.eval s)‖:=by abel_nf
      _ ≤ ‖(seq (τ k)).eval s-(seq (τ k)).eval (pt j)‖ +
            ‖(seq (τ k)).eval (pt j) - ψs.eval (pt j)‖ +
            ‖ψs.eval (pt j) - ψs.eval s‖:=(norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < ε / 3 + ε / 3 + ε / 3:=add_lt_add (add_lt_add h1 h2) h3
      _ = ε:=by ring
  have hmass_s : ψs.mass=1:=by
    have hlim_m : Tendsto (fun k => (seq (τ k)).mass) atTop (𝓝 ψs.mass):=by
      dsimp only [H1Per.mass]
      obtain ⟨M, hM⟩:=isCompact_Icc.exists_bound_of_continuousOn ψs.eval_continuous.continuousOn
      rw [Metric.tendsto_atTop]
      intro ε hε
      set B : ℝ:=2*max M 0+1
      have hB_pos : 0 < B:=by positivity
      set δ : ℝ:=min 1 (ε / (2*π*B+1))
      have hδ_pos : 0 < δ:=lt_min one_pos (div_pos hε (by positivity))
      obtain ⟨N, hN⟩:=hunif δ hδ_pos
      refine ⟨N, fun k hk => ?_⟩
      rw [Real.dist_eq]
      rw [show (∫ s in (0 : ℝ)..2*π, ‖(seq (τ k)).eval s‖ ^ 2)-(∫ s in (0 : ℝ)..2*π, ‖ψs.eval s‖ ^ 2) =
          ∫ s in (0 : ℝ)..2*π, (‖(seq (τ k)).eval s‖ ^ 2-‖ψs.eval s‖ ^ 2) from
        (intervalIntegral.integral_sub
          (((seq (τ k)).eval_continuous.norm.pow 2).intervalIntegrable _ _)
          ((ψs.eval_continuous.norm.pow 2).intervalIntegrable _ _)).symm]
      have hbd : ∀ s ∈ uIcc (0 : ℝ) (2*π), |‖(seq (τ k)).eval s‖ ^ 2-‖ψs.eval s‖ ^ 2| ≤ δ * B:=by
        intro s hs
        rw [uIcc_of_le h2pi.le] at hs
        have hd:=(hN k hk s hs).le
        have h1 : |‖(seq (τ k)).eval s‖-‖ψs.eval s‖| ≤ δ:=(abs_norm_sub_norm_le _ _).trans hd
        have h2 : ‖ψs.eval s‖ ≤ max M 0:=(hM s hs).trans (le_max_left M 0)
        have h3 : ‖(seq (τ k)).eval s‖ ≤ max M 0+1:=by
          have:=norm_sub_norm_le ((seq (τ k)).eval s) (ψs.eval s)
          linarith [hd.trans (min_le_left _ _)]
        have hfac : |‖(seq (τ k)).eval s‖ ^ 2-‖ψs.eval s‖ ^ 2| =
            |‖(seq (τ k)).eval s‖-‖ψs.eval s‖| * (‖(seq (τ k)).eval s‖+‖ψs.eval s‖):=by
          rw [show ‖(seq (τ k)).eval s‖ ^ 2-‖ψs.eval s‖ ^ 2 =
            (‖(seq (τ k)).eval s‖-‖ψs.eval s‖)*(‖(seq (τ k)).eval s‖+‖ψs.eval s‖) by ring,
            abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        rw [hfac]
        exact mul_le_mul h1 (by dsimp only [B]; linarith) (by positivity) hδ_pos.le
      have hle:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0 : ℝ)) (b:=2*π)
        (C:=δ * B) (fun s hs => by
          rw [Real.norm_eq_abs]; exact hbd s (uIoc_subset_uIcc hs))
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h2pi.le] at hle
      have hlt : δ * B*(2*π) < ε:=by
        have hδ_le : δ ≤ ε / (2*π*B+1):=min_le_right _ _
        calc δ * B*(2*π)
            = δ * (2*π*B):=by ring
          _ ≤ (ε / (2*π*B+1))*(2*π*B) :=
              mul_le_mul_of_nonneg_right hδ_le (by positivity)
          _ < (ε / (2*π*B+1))*(2*π*B+1) :=
              mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
          _ = ε:=div_mul_cancel₀ ε (by positivity)
      exact hle.trans_lt hlt
    have hone : ∀ k, (seq (τ k)).mass=1:=fun k => (hseq_adm (τ k)).1
    exact tendsto_nhds_unique hlim_m (tendsto_const_nhds.congr fun k => (hone k).symm)
  have hulim_bd : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ‖ulim s‖ ≤ 1:=by
    let A : Set ℝ:={s ∈ Ioc (0 : ℝ) (2*π) | 1 < ‖ulim s‖}
    have hA_meas : NullMeasurableSet A (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
      have hm : AEMeasurable (fun s => ‖ulim s‖) (volume.restrict (Ioc (0 : ℝ) (2*π))) :=
        hulim_mem.aestronglyMeasurable.norm.aemeasurable
      exact (measurableSet_Ioc.nullMeasurableSet).inter (nullMeasurableSet_lt aemeasurable_const hm)
    obtain ⟨A₀, hA₀_sub, hA₀_m, hA₀_eq⟩:=hA_meas.exists_measurable_subset_ae_eq
    let h : ℝ → EuclideanSpace ℝ (Fin m):=Set.indicator A₀ (fun s => H1Per.signVec (ulim s))
    have hh_mem : MemLp h 2 (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
      have hinv_m : AEMeasurable (fun s => ‖ulim s‖⁻¹) (volume.restrict (Ioc (0 : ℝ) (2*π))) :=
        hulim_mem.aestronglyMeasurable.norm.aemeasurable.inv
      have hsm_m : AEStronglyMeasurable (fun s => ‖ulim s‖⁻¹ • ulim s) (volume.restrict (Ioc (0 : ℝ) (2*π))) :=
        hinv_m.aestronglyMeasurable.smul hulim_mem.aestronglyMeasurable
      have hsgn_m : AEStronglyMeasurable (fun s => H1Per.signVec (ulim s)) (volume.restrict (Ioc (0 : ℝ) (2*π))) :=
        hsm_m.congr (Eventually.of_forall fun s => by
          by_cases hv : ulim s=0
          · simp [H1Per.signVec, hv]
          · simp [H1Per.signVec_of_ne_zero hv])
      exact MemLp.of_bound (hsgn_m.indicator hA₀_m) 1 (Eventually.of_forall fun s => by
        by_cases hs : s ∈ A₀
        · simp [h, hs, H1Per.signVec_norm_le_one]
        · simp [h, hs])
    have hlim:=(hulim_weak h hh_mem).comp hρ_mono.tendsto_atTop
    have hub : ∀ k, ∫ s in (0 : ℝ)..2*π, inner ℝ (u (τ k) s) (h s) ≤ (volume A₀).toReal:=by
      intro k
      rw [integral_of_le h2pi.le]
      calc ∫ s in Ioc (0 : ℝ) (2*π), inner ℝ (u (τ k) s) (h s)
          ≤ ∫ s in Ioc (0 : ℝ) (2*π), Set.indicator A₀ (fun _ => (1 : ℝ)) s:=by
            refine MeasureTheory.integral_mono_ae (memLp_inner_int (hu_mem (τ k)) hh_mem)
              ((integrableOn_const (hs:=measure_Ioc_lt_top.ne)).indicator hA₀_m) ?_
            filter_upwards [hu_bd (τ k)] with s hb
            by_cases hs : s ∈ A₀
            · simp only [h, Set.indicator_of_mem hs]
              exact (real_inner_le_norm _ _).trans
                (mul_le_mul hb (H1Per.signVec_norm_le_one _) (norm_nonneg _) zero_le_one |>.trans_eq (one_mul 1))
            · simp [h, hs]
        _=(volume A₀).toReal:=by
            rw [MeasureTheory.integral_indicator hA₀_m, setIntegral_const, smul_eq_mul, mul_one,
              Measure.real, Measure.restrict_apply hA₀_m, inter_eq_self_of_subset_left (fun s hs => (hA₀_sub hs).1)]
    have hlhs_le : ∫ s in A₀, ‖ulim s‖ ≤ (volume A₀).toReal:=by
      have h1 : (∫ s in (0 : ℝ)..2*π, inner ℝ (ulim s) (h s)) = ∫ s in A₀, ‖ulim s‖:=by
        rw [integral_of_le h2pi.le]
        have heq : (fun s => inner ℝ (ulim s) (h s))=Set.indicator A₀ (fun s => ‖ulim s‖):=by
          ext s; by_cases hs : s ∈ A₀
          · have hgt : 1 < ‖ulim s‖:=(hA₀_sub hs).2
            have hne : ulim s ≠ 0:=norm_pos_iff.mp (by linarith)
            simp [h, hs, H1Per.signVec_of_ne_zero hne, real_inner_smul_right, real_inner_self_eq_norm_sq,
              sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hne)]
          · simp [h, hs]
        rw [heq, MeasureTheory.integral_indicator hA₀_m, Measure.restrict_restrict hA₀_m,
          inter_eq_self_of_subset_left (fun s hs => (hA₀_sub hs).1)]
      have h2:=le_of_tendsto hlim (Eventually.of_forall hub)
      rwa [h1] at h2
    have hdiff_le : ∫ s in A₀, (‖ulim s‖-1) ≤ 0:=by
      have hi1 : IntegrableOn (fun s => ‖ulim s‖) A₀ :=
        IntegrableOn.mono_set ((hulim_mem.integrable one_le_two).norm) (fun s hs => (hA₀_sub hs).1)
      have hi2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) A₀ :=
        integrableOn_const (hs:=(measure_mono (fun s hs => (hA₀_sub hs).1)).trans_lt measure_Ioc_lt_top |>.ne)
      rw [MeasureTheory.integral_sub hi1 hi2, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      linarith
    have hnn : ∀ s ∈ A₀, 0 ≤ ‖ulim s‖-1:=fun s hs => sub_nonneg.mpr (hA₀_sub hs).2.le
    have hi_sub : IntegrableOn (fun s => ‖ulim s‖-1) A₀ :=
      (IntegrableOn.mono_set ((hulim_mem.integrable one_le_two).norm) (fun s hs => (hA₀_sub hs).1)).sub
        (integrableOn_const (hs:=(measure_mono (fun s hs => (hA₀_sub hs).1)).trans_lt measure_Ioc_lt_top |>.ne))
    have h0_eq : ∫ s in A₀, (‖ulim s‖-1)=0 :=
      le_antisymm hdiff_le (setIntegral_nonneg hA₀_m hnn)
    have hae0:=(MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem hA₀_m).mono hnn) hi_sub).mp h0_eq
    have hA₀_null : volume A₀=0:=by
      have hfalse : ∀ᵐ s ∂(volume.restrict A₀), False:=by
        filter_upwards [hae0, ae_restrict_mem hA₀_m] with s hs hsm
        have hgt : 1 < ‖ulim s‖:=(hA₀_sub hsm).2
        have : ‖ulim s‖-1=0:=hs
        linarith
      simpa [ae_iff, Measure.restrict_apply_univ] using hfalse
    have hA_null : (volume.restrict (Ioc (0 : ℝ) (2*π))) A=0:=by
      rw [← measure_congr hA₀_eq, Measure.restrict_apply hA₀_m,
        inter_eq_self_of_subset_left (fun s hs => (hA₀_sub hs).1)]
      exact hA₀_null
    have hcompl : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), s ∉ A :=
      compl_mem_ae_iff.mpr hA_null
    filter_upwards [hcompl, ae_restrict_mem measurableSet_Ioc] with s hs hsm
    by_contra hgt
    exact hs ⟨hsm, lt_of_not_ge hgt⟩
  have husgn_lim : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))),
      ψs.eval s ≠ 0 → ulim s=H1Per.signVec (ψs.eval s):=by
    have hlvl : ∀ n : ℕ, ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))),
        1/((n : ℝ)+1) < ‖ψs.eval s‖ → ulim s=H1Per.signVec (ψs.eval s):=by
      intro n
      set δ : ℝ:=1/((n : ℝ)+1)
      have hδ_pos : 0 < δ:=by positivity
      let B : Set ℝ:=Ioc (0 : ℝ) (2*π) ∩ {s | δ < ‖ψs.eval s‖}
      have hBm : MeasurableSet B:=measurableSet_Ioc.inter (isOpen_lt continuous_const ψs.eval_continuous.norm).measurableSet
      have hB_eq : ∀ᵐ s ∂(volume.restrict B), ulim s=H1Per.signVec (ψs.eval s):=by
        obtain ⟨N, hN⟩:=hunif (δ / 2) (by linarith)
        have hpos_k : ∀ k ≥ N, ∀ s ∈ B, (seq (τ k)).eval s ≠ 0:=by
          intro k hk s hs
          have h1:=hN k hk s (Ioc_subset_Icc_self hs.1)
          have h2 : ‖ψs.eval s‖-‖(seq (τ k)).eval s‖ ≤ ‖(seq (τ k)).eval s - ψs.eval s‖:=by
            rw [norm_sub_rev]; exact norm_sub_norm_le _ _
          have hgt_d : δ / 2 < ‖(seq (τ k)).eval s‖:=by
            have hδs : δ < ‖ψs.eval s‖:=hs.2
            linarith only [hδs, h1, h2]
          exact norm_pos_iff.mp (by linarith)
        let diff : ℝ → EuclideanSpace ℝ (Fin m):=Set.indicator B (fun s => ulim s-H1Per.signVec (ψs.eval s))
        have hsgn_cont : ContinuousOn (fun s => H1Per.signVec (ψs.eval s)) B:=by
          intro s hs
          have hne : ψs.eval s ≠ 0:=norm_pos_iff.mp (lt_trans hδ_pos hs.2)
          have h1 : ContinuousAt (fun t => ‖ψs.eval t‖⁻¹ • ψs.eval t) s :=
            ((ψs.eval_continuous.norm.continuousAt).inv₀ (norm_ne_zero_iff.mpr hne)).smul ψs.eval_continuous.continuousAt
          have heq : (fun t => H1Per.signVec (ψs.eval t)) =ᶠ[𝓝 s] (fun t => ‖ψs.eval t‖⁻¹ • ψs.eval t):=by
            filter_upwards [isOpen_lt continuous_const ψs.eval_continuous.norm |>.mem_nhds hs.2] with t ht
            exact H1Per.signVec_of_ne_zero (norm_pos_iff.mp (lt_trans hδ_pos ht))
          exact (h1.congr heq.symm).continuousWithinAt
        have hdiff_mem : MemLp diff 2 (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
          have hsgn_m : AEStronglyMeasurable (fun s => H1Per.signVec (ψs.eval s)) (volume.restrict B) :=
            hsgn_cont.aestronglyMeasurable hBm
          have hsgn_lp : MemLp (Set.indicator B (fun s => H1Per.signVec (ψs.eval s))) 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) :=
            MemLp.of_bound ((aestronglyMeasurable_indicator_iff hBm).mpr
              (by rw [Measure.restrict_restrict hBm, inter_eq_self_of_subset_left inter_subset_left]; exact hsgn_m)) 1
              (Eventually.of_forall fun s => by by_cases hs : s ∈ B <;> simp [Set.indicator, hs, H1Per.signVec_norm_le_one])
          exact ((hulim_mem.indicator hBm).sub hsgn_lp).ae_eq (Eventually.of_forall fun s => by
            by_cases hs : s ∈ B <;> simp [diff, Set.indicator, hs])
        have hlim_u:=(hulim_weak diff hdiff_mem).comp hρ_mono.tendsto_atTop
        have hlim_sgn : Tendsto (fun _ : ℕ => ∫ s in B, inner ℝ (H1Per.signVec (ψs.eval s)) (diff s))
            atTop (𝓝 (∫ s in B, inner ℝ (H1Per.signVec (ψs.eval s)) (diff s))):=tendsto_const_nhds
        have hlim_uk_eq : Tendsto (fun k => ∫ s in B, inner ℝ (u (τ k) s) (diff s))
            atTop (𝓝 (∫ s in B, inner ℝ (H1Per.signVec (ψs.eval s)) (diff s))):=by
          refine (tendsto_integral_of_dominated_convergence
            (fun s => ‖diff s‖)
            (fun k => (memLp_inner_int (hu_mem (τ k)) hdiff_mem).aestronglyMeasurable.mono_measure
              (Measure.restrict_mono inter_subset_left le_rfl))
            (IntegrableOn.mono_set (hdiff_mem.integrable one_le_two).norm inter_subset_left)
            (fun k => by
              filter_upwards [ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (hu_bd (τ k))] with s hb
              exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hb))
            ?_).congr fun k => rfl
          have hsgn_all : ∀ᵐ s ∂(volume.restrict B), ∀ k, (seq (τ k)).eval s ≠ 0 → u (τ k) s=H1Per.signVec ((seq (τ k)).eval s) :=
            ae_all_iff.mpr fun k => ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (hu_sgn (τ k))
          filter_upwards [hsgn_all, ae_restrict_mem hBm] with s hs hsm
          have hseq_lim : Tendsto (fun k => H1Per.signVec ((seq (τ k)).eval s)) atTop (𝓝 (H1Per.signVec (ψs.eval s))):=by
            have hne : ψs.eval s ≠ 0:=norm_pos_iff.mp (lt_trans hδ_pos hsm.2)
            have h1:=((hpt_lim s (Ioc_subset_Icc_self hsm.1)).norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul
              (hpt_lim s (Ioc_subset_Icc_self hsm.1))
            rw [← H1Per.signVec_of_ne_zero hne] at h1
            refine h1.congr' ?_
            filter_upwards [eventually_ge_atTop N] with k hk
            exact (H1Per.signVec_of_ne_zero (hpos_k k hk s hsm)).symm
          have hinner_lim:=hseq_lim.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=diff s))
          exact hinner_lim.congr' (by
            filter_upwards [eventually_ge_atTop N] with k hk
            rw [hs k (hpos_k k hk s hsm)])
        have hrew : ∀ (f : ℝ → EuclideanSpace ℝ (Fin m)),
            (∫ s in (0 : ℝ)..2*π, inner ℝ (f s) (diff s)) = ∫ s in B, inner ℝ (f s) (diff s):=by
          intro f
          rw [integral_of_le h2pi.le]
          have : (fun s => inner ℝ (f s) (diff s))=Set.indicator B (fun s => inner ℝ (f s) (diff s)):=by
            funext s; by_cases hs : s ∈ B <;> simp [diff, hs]
          conv_lhs => rw [this]
          rw [MeasureTheory.integral_indicator hBm, Measure.restrict_restrict hBm,
            inter_eq_self_of_subset_left inter_subset_left]
        simp_rw [Function.comp_def, hrew] at hlim_u
        have heq_int:=tendsto_nhds_unique hlim_u hlim_uk_eq
        have hnorm0 : ∫ s in B, ‖diff s‖ ^ 2=0:=by
          haveI : IsFiniteMeasure (volume.restrict B) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono inter_subset_left) measure_Ioc_lt_top⟩
          have hi1 : IntegrableOn (fun s => inner ℝ (ulim s) (diff s)) B :=
            IntegrableOn.mono_set (memLp_inner_int hulim_mem hdiff_mem) inter_subset_left
          have hi2 : IntegrableOn (fun s => inner ℝ (H1Per.signVec (ψs.eval s)) (diff s)) B:=by
            have hsgn_lpB : MemLp (fun s => H1Per.signVec (ψs.eval s)) 2 (volume.restrict B) :=
              MemLp.of_bound (hsgn_cont.aestronglyMeasurable hBm) 1
                (Eventually.of_forall fun s => H1Per.signVec_norm_le_one _)
            exact memLp_inner_int hsgn_lpB (hdiff_mem.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
          have hsub : ∫ s in B, (inner ℝ (ulim s) (diff s)-inner ℝ (H1Per.signVec (ψs.eval s)) (diff s))=0:=by
            rw [MeasureTheory.integral_sub hi1 hi2, heq_int, sub_self]
          rw [← hsub]
          refine setIntegral_congr_fun hBm fun s hs => ?_
          rw [← inner_sub_left]
          simp [diff, hs, real_inner_self_eq_norm_sq]
        have hae0:=(MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
          (IntegrableOn.mono_set (hdiff_mem.integrable_norm_pow two_ne_zero) inter_subset_left)).mp hnorm0
        filter_upwards [hae0, ae_restrict_mem hBm] with s hs hsm
        have h0 : ‖diff s‖=0:=sq_eq_zero_iff.mp hs
        exact sub_eq_zero.mp (by simpa [diff, hsm] using norm_eq_zero.mp h0)
      rw [ae_restrict_iff' hBm] at hB_eq
      filter_upwards [ae_restrict_of_ae hB_eq, ae_restrict_mem measurableSet_Ioc] with s hs hsm hlt
      exact hs ⟨hsm, hlt⟩
    filter_upwards [ae_all_iff.mpr hlvl] with s hs hne
    obtain ⟨n, hn⟩:=exists_nat_one_div_lt (norm_pos_iff.mpr hne)
    exact hs n hn
  have hulim_int0 : ∫ s in (0 : ℝ)..2*π, ulim s=0:=by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_zero_left]
    have hlim:=(hulim_weak (fun _ => v) (memLp_const v)).comp hρ_mono.tendsto_atTop
    have hz : ∀ k, ∫ s in (0 : ℝ)..2*π, inner ℝ (u (τ k) s) v=0:=fun k => by
      have hc:=(innerSL ℝ v).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((hu_mem (τ k)).integrable one_le_two))
      have heq : (∫ s in (0 : ℝ)..2*π, inner ℝ (u (τ k) s) v) =
          inner ℝ v (∫ s in (0 : ℝ)..2*π, u (τ k) s):=by
        simpa [innerSL_apply_apply, real_inner_comm] using hc
      rw [heq, hu_int (τ k), inner_zero_right]
    have hlim' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (∫ s in (0 : ℝ)..2*π, inner ℝ (ulim s) v)) :=
      hlim.congr fun k => hz k
    have heq:=tendsto_nhds_unique tendsto_const_nhds hlim'
    have hc:=(innerSL ℝ v).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (hulim_mem.integrable one_le_two))
    have hrhs : (∫ s in (0 : ℝ)..2*π, inner ℝ (ulim s) v) =
        inner ℝ (∫ s in (0 : ℝ)..2*π, ulim s) v:=by
      simpa [innerSL_apply_apply, real_inner_comm] using hc
    rw [← hrhs, ← heq]
  have hψs_adm : ψs.Admissible:=⟨hmass_s, ulim, hulim_mem.aestronglyMeasurable, hulim_bd, husgn_lim, hulim_int0⟩
  have hψs_le_lam : ψs.energy ≤ lams:=by
    have hnn : ∀ k, 0 ≤ ∫ s in (0 : ℝ)..2*π, ‖(seq (τ k)).g s-glim₀ s‖ ^ 2 :=
      fun k => intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _
    have hlim_cross:=(hg_weak_φ glim₀ hglim_mem).comp hρ_mono.tendsto_atTop
    have hlim_rhs : Tendsto (fun k => (lams+1/((τ k : ℝ)+1)) -
        2*(∫ s in (0 : ℝ)..2*π, inner ℝ ((seq (τ k)).g s) (glim₀ s)) +
        ∫ s in (0 : ℝ)..2*π, ‖glim₀ s‖ ^ 2)
        atTop (𝓝 (lams - ∫ s in (0 : ℝ)..2*π, ‖glim₀ s‖ ^ 2)):=by
      have hself : ∫ s in (0 : ℝ)..2*π, inner ℝ (glim₀ s) (glim₀ s) =
          ∫ s in (0 : ℝ)..2*π, ‖glim₀ s‖ ^ 2 :=
        integral_congr fun s _ => real_inner_self_eq_norm_sq _
      have hinv : Tendsto (fun k => (1 : ℝ)/((τ k : ℝ)+1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ_mono.comp hρ_mono).tendsto_atTop
      rw [hself] at hlim_cross
      have h1:=((tendsto_const_nhds (x:=lams)).add hinv).sub (hlim_cross.const_mul 2)
      have h2:=h1.add (tendsto_const_nhds (x:=∫ s in (0 : ℝ)..2*π, ‖glim₀ s‖ ^ 2))
      have heq_lim : (lams+0-2*(∫ s in (0 : ℝ)..2*π, ‖glim₀ s‖ ^ 2)) +
          (∫ s in (0 : ℝ)..2*π, ‖glim₀ s‖ ^ 2) =
          lams-(∫ s in (0 : ℝ)..2*π, ‖glim₀ s‖ ^ 2):=by ring
      rwa [heq_lim] at h2
    have hge : ∀ k, 0 ≤ (lams+1/((τ k : ℝ)+1)) -
        2*(∫ s in (0 : ℝ)..2*π, inner ℝ ((seq (τ k)).g s) (glim₀ s)) +
        ∫ s in (0 : ℝ)..2*π, ‖glim₀ s‖ ^ 2:=by
      intro k
      have hi1 : IntervalIntegrable (fun s => ‖(seq (τ k)).g s‖ ^ 2) volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((seq (τ k)).hg_mem.integrable_norm_pow two_ne_zero)
      have hi2 : IntervalIntegrable (fun s => 2*inner ℝ ((seq (τ k)).g s) (glim₀ s)) volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((memLp_inner_int (seq (τ k)).hg_mem hglim_mem).const_mul 2)
      have hi3 : IntervalIntegrable (fun s => ‖glim₀ s‖ ^ 2) volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (hglim_mem.integrable_norm_pow two_ne_zero)
      have hexp : ∫ s in (0 : ℝ)..2*π, ‖(seq (τ k)).g s-glim₀ s‖ ^ 2 =
          (seq (τ k)).energy-2*(∫ s in (0 : ℝ)..2*π, inner ℝ ((seq (τ k)).g s) (glim₀ s)) +
          ∫ s in (0 : ℝ)..2*π, ‖glim₀ s‖ ^ 2:=by
        rw [integral_congr (fun s _ => norm_sub_sq_real ((seq (τ k)).g s) (glim₀ s)),
          intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul]; rfl
      linarith [hnn k, hexp, hseq_e (τ k)]
    have heq_e : ψs.energy = ∫ s in (0 : ℝ)..2*π, ‖glim₀ s‖ ^ 2:=by
      dsimp only [H1Per.energy, ψs, gLim]
      rw [integral_of_le h2pi.le, integral_of_le h2pi.le]
      exact MeasureTheory.integral_congr_ae ((perWrap_ae_eq glim₀).mono fun s hs => by change ‖perWrap glim₀ s‖ ^ 2=_; rw [hs])
    rw [heq_e]; linarith [ge_of_tendsto hlim_rhs (Eventually.of_forall hge)]
  have hψs_ge : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy:=fun ψ hψ =>
    hψs_le_lam.trans (csInf_le hS_bdd ⟨ψ, hψ, rfl⟩)
  have hψs_eq_lam : ψs.energy=lams:=le_antisymm hψs_le_lam (csInf_le hS_bdd ⟨ψs, hψs_adm, rfl⟩)
  have hψs_pos : 0 < ψs.energy:=by
    by_contra hnp
    have he0 : ψs.energy=0:=le_antisymm (not_lt.mp hnp)
      (intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _)
    have hg0 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ‖ψs.g s‖ ^ 2=0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        (ψs.hg_mem.integrable_norm_pow two_ne_zero)).mp (by
          dsimp only [H1Per.energy] at he0; rwa [integral_of_le h2pi.le] at he0)
    have hconst : ∀ s ∈ Icc (0 : ℝ) (2*π), ψs.eval s = ψs.ψ₀:=fun s hs => by
      dsimp only [H1Per.eval]
      have h0 : ∫ t in (0 : ℝ)..s, ψs.g t=0:=by
        rw [integral_of_le hs.1]
        have hg_s : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) s)), ‖ψs.g t‖ ^ 2=0 :=
          ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) hg0
        exact MeasureTheory.integral_eq_zero_of_ae
          (hg_s.mono fun t ht => norm_eq_zero.mp (sq_eq_zero_iff.mp ht))
      rw [h0, add_zero]
    have hψ0_ne : ψs.ψ₀ ≠ 0:=by
      intro h0
      have : ψs.mass=0:=by
        dsimp only [H1Per.mass]
        have : ∫ s in (0 : ℝ)..2*π, ‖ψs.eval s‖ ^ 2 = ∫ _ in (0 : ℝ)..2*π, (0 : ℝ) :=
          integral_congr fun s hs => by rw [uIcc_of_le h2pi.le] at hs; simp [hconst s hs, h0]
        rw [this, intervalIntegral.integral_zero]
      linarith [hψs_adm.1]
    obtain ⟨_, u, _, _, husgn, huint⟩:=hψs_adm
    have hval : ∫ s in (0 : ℝ)..2*π, u s=(2*π) • H1Per.signVec ψs.ψ₀:=by
      rw [integral_of_le h2pi.le]
      have : ∫ s in Ioc (0 : ℝ) (2*π), u s = ∫ _ in Ioc (0 : ℝ) (2*π), H1Per.signVec ψs.ψ₀:=by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [husgn, ae_restrict_mem measurableSet_Ioc] with s hs hsm
        rw [hs (by rw [hconst s (Ioc_subset_Icc_self hsm)]; exact hψ0_ne), hconst s (Ioc_subset_Icc_self hsm)]
      rw [this, setIntegral_const, Real.volume_real_Ioc_of_le h2pi.le, sub_zero]
    rw [huint] at hval
    have:=congrArg norm hval.symm
    rw [norm_zero, norm_smul, Real.norm_of_nonneg h2pi.le,
      H1Per.signVec_of_ne_zero hψ0_ne, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ0_ne), mul_one] at this
    linarith
  exact ⟨ψs, hψs_adm, hψs_pos, hψs_eq_lam.symm ▸ hlams_lt, hψs_ge⟩
end RelaxedVarD
section RelaxedVarE
lemma minimizer_component_gt_pi {m : ℕ} {ψs : H1Per m}
    (hadm : ψs.Admissible) (hlt : ψs.energy < 1)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb2 : b ≤ 2*π)
    (hψa : ψs.eval a=0) (hψb : ψs.eval b=0)
    (hnz : ∀ s ∈ Ioo a b, ψs.eval s ≠ 0) :
    π < b-a:=by
  by_contra hle
  push_neg at hle
  have h2pi:=Real.two_pi_pos
  have hba_pos : 0 < b-a:=sub_pos.mpr hab
  have hω_ge : 1 ≤ (π/(b-a)) ^ 2:=by
    have : 1 ≤ π/(b-a):=(one_le_div hba_pos).mpr hle
    nlinarith
  have hψ_on : ∀ s ∈ Icc a b, ψs.eval s = ∫ t in a..s, ψs.g t:=fun s _ => by
    have:=ψs.eval_sub a s; rw [hψa, sub_zero] at this; exact this
  have hgb_0 : ∫ t in a..b, ψs.g t=0:=by
    have:=ψs.eval_sub a b; rw [hψa, hψb, sub_self] at this; exact this.symm
  have hg_ab : MemLp ψs.g 2 (volume.restrict (Ioc a b)) :=
    ψs.hg_mem.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc ha0 hb2) le_rfl)
  have hwirt:=wirtinger_H1 hab ψs.g hg_ab hgb_0
  set m1 : ℝ:=∫ s in a..b, ‖ψs.eval s‖ ^ 2
  set e1 : ℝ:=∫ s in a..b, ‖ψs.g s‖ ^ 2
  have hm1_eq : m1 = ∫ s in a..b, ‖∫ t in a..s, ψs.g t‖ ^ 2 :=
    integral_congr fun s hs => by rw [uIcc_of_le hab.le] at hs; rw [hψ_on s hs]
  have hm1_pos : 0 < m1:=by
    set mid:=(a+b)/2
    have hmid : mid ∈ Ioo a b:=⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
    have hpos : 0 < ‖ψs.eval mid‖ ^ 2:=sq_pos_of_pos (norm_pos_iff.mpr (hnz mid hmid))
    exact integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      continuousOn_const (ψs.eval_continuous.norm.pow 2).continuousOn
      (fun s _ => sq_nonneg _) ⟨mid, ⟨hmid.1.le, hmid.2.le⟩, hpos⟩
      |>.trans_eq' (intervalIntegral.integral_zero)
  have hm1_le_e1 : m1 ≤ e1:=by
    have h1 : 1*m1 ≤ (π/(b-a)) ^ 2*m1:=mul_le_mul_of_nonneg_right hω_ge hm1_pos.le
    rw [one_mul] at h1
    rw [hm1_eq] at h1 ⊢
    exact h1.trans hwirt
  have hsplit_e : ψs.energy=(∫ s in (0 : ℝ)..a, ‖ψs.g s‖ ^ 2)+e1 + ∫ s in b..2*π, ‖ψs.g s‖ ^ 2:=by
    have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 2*π →
        IntervalIntegrable (fun s => ‖ψs.g s‖ ^ 2) volume x y:=fun x y hx hxy hy =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
        ((ψs.hg_mem.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hx hy) le_rfl)).integrable_norm_pow two_ne_zero)
    dsimp only [H1Per.energy, e1]
    rw [← integral_add_adjacent_intervals (hi 0 a le_rfl ha0 (hab.le.trans hb2))
          (hi a (2*π) ha0 (hab.le.trans hb2) le_rfl),
        ← integral_add_adjacent_intervals (hi a b ha0 hab.le hb2)
          (hi b (2*π) (ha0.trans hab.le) hb2 le_rfl), add_assoc]
  have hsplit_m : ψs.mass=(∫ s in (0 : ℝ)..a, ‖ψs.eval s‖ ^ 2)+m1 + ∫ s in b..2*π, ‖ψs.eval s‖ ^ 2:=by
    have hi : ∀ x y, IntervalIntegrable (fun s => ‖ψs.eval s‖ ^ 2) volume x y :=
      fun x y => (ψs.eval_continuous.norm.pow 2).intervalIntegrable x y
    dsimp only [H1Per.mass, m1]
    rw [← integral_add_adjacent_intervals (hi 0 a) (hi a (2*π)),
        ← integral_add_adjacent_intervals (hi a b) (hi b (2*π)), add_assoc]
  have hm1_le_1 : m1 ≤ 1:=by
    have hL : 0 ≤ ∫ s in (0 : ℝ)..a, ‖ψs.eval s‖ ^ 2:=intervalIntegral.integral_nonneg ha0 fun _ _ => sq_nonneg _
    have hR : 0 ≤ ∫ s in b..2*π, ‖ψs.eval s‖ ^ 2:=intervalIntegral.integral_nonneg hb2 fun _ _ => sq_nonneg _
    linarith [hadm.1, hsplit_m]
  have hm1_lt_1 : m1 < 1:=by
    have hL : 0 ≤ ∫ s in (0 : ℝ)..a, ‖ψs.g s‖ ^ 2:=intervalIntegral.integral_nonneg ha0 fun _ _ => sq_nonneg _
    have hR : 0 ≤ ∫ s in b..2*π, ‖ψs.g s‖ ^ 2:=intervalIntegral.integral_nonneg hb2 fun _ _ => sq_nonneg _
    linarith [hlt, hsplit_e, hm1_le_e1]
  classical
  let g0 : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo a b then 0 else ψs.g s
  let gRes : ℝ → EuclideanSpace ℝ (Fin m):=perWrap g0
  have hgRes_ae : gRes =ᵐ[volume.restrict (Ioc (0 : ℝ) (2*π))] g0:=perWrap_ae_eq g0
  have hg0_mem : MemLp g0 2 (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
    have heq : g0=Set.indicator (Ioo a b)ᶜ ψs.g:=by
      ext s; dsimp only [g0]; by_cases hs : s ∈ Ioo a b
      · rw [if_pos hs, Set.indicator_of_notMem (by simp [hs])]
      · rw [if_neg hs, Set.indicator_of_mem (by simp [hs])]
    rw [heq]; exact ψs.hg_mem.indicator isOpen_Ioo.measurableSet.compl
  have hgRes_mem : MemLp gRes 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) :=
    hg0_mem.ae_eq hgRes_ae.symm
  have hmean_res : ∫ t in (0 : ℝ)..2*π, gRes t=0:=by
    rw [integral_of_le h2pi.le, MeasureTheory.integral_congr_ae hgRes_ae,
      ← integral_of_le h2pi.le]
    have hg0_i : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 2*π → IntervalIntegrable g0 volume x y:=fun x y hx hxy hy =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
        ((hg0_mem.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hx hy) le_rfl)).integrable one_le_two)
    rw [← integral_add_adjacent_intervals (hg0_i 0 a le_rfl ha0 (hab.le.trans hb2))
          (hg0_i a (2*π) ha0 (hab.le.trans hb2) le_rfl),
        ← integral_add_adjacent_intervals (hg0_i a b ha0 hab.le hb2)
          (hg0_i b (2*π) (ha0.trans hab.le) hb2 le_rfl)]
    have hL : ∫ t in (0 : ℝ)..a, g0 t = ∫ t in (0 : ℝ)..a, ψs.g t :=
      integral_congr fun t ht => by
        rw [uIcc_of_le ha0] at ht; dsimp only [g0]
        rw [if_neg (fun h => not_lt_of_ge ht.2 h.1)]
    have hM : ∫ t in a..b, g0 t=0:=by
      rw [integral_of_le hab.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have : ∫ t in Ioo a b, g0 t = ∫ _ in Ioo a b, (0 : EuclideanSpace ℝ (Fin m)) :=
        setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by dsimp only [g0]; rw [if_pos ht]
      rw [this, MeasureTheory.integral_zero]
    have hR : ∫ t in b..2*π, g0 t = ∫ t in b..2*π, ψs.g t :=
      integral_congr fun t ht => by
        rw [uIcc_of_le hb2] at ht; dsimp only [g0]
        rw [if_neg (fun h => not_lt_of_ge ht.1 h.2)]
    rw [hL, hM, hR, zero_add]
    have h1:=ψs.eval_sub 0 a; rw [hψa, zero_sub] at h1
    have h2:=ψs.eval_sub b (2*π); rw [hψb, sub_zero] at h2
    have hper : ψs.eval (2*π) = ψs.eval 0:=by simpa using ψs.eval_periodic 0
    rw [← h1, ← h2, hper]; abel
  let ψRes : H1Per m :=
    { ψ₀:=ψs.eval 0
      g:=gRes
      hg_per:=perWrap_periodic g0
      hg_mem:=hgRes_mem
      hmean:=hmean_res }
  have hRes_eval : ∀ s ∈ Icc (0 : ℝ) (2*π),
      ψRes.eval s=if s ∈ Ioo a b then 0 else ψs.eval s:=by
    intro s hs
    have heq_g : ∫ t in (0 : ℝ)..s, gRes t = ∫ t in (0 : ℝ)..s, g0 t:=by
      rw [integral_of_le hs.1, integral_of_le hs.1]
      exact MeasureTheory.integral_congr_ae
        (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) hgRes_ae)
    change ψs.eval 0 + ∫ t in (0 : ℝ)..s, gRes t=_
    rw [heq_g]
    have hg0_i : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 2*π → IntervalIntegrable g0 volume x y:=fun x y hx hxy hy =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
        ((hg0_mem.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hx hy) le_rfl)).integrable one_le_two)
    by_cases h1 : s ≤ a
    · have hnot : s ∉ Ioo a b:=fun h => not_lt_of_ge h1 h.1
      simp only [hnot, ↓reduceIte]
      have : ∫ t in (0 : ℝ)..s, g0 t = ∫ t in (0 : ℝ)..s, ψs.g t :=
        integral_congr fun t ht => by
          rw [uIcc_of_le hs.1] at ht; dsimp only [g0]
          rw [if_neg (fun h => not_lt_of_ge (ht.2.trans h1) h.1)]
      rw [this]; exact (eq_add_of_sub_eq' (ψs.eval_sub 0 s)).symm
    · push_neg at h1
      by_cases h2 : s < b
      · have hin : s ∈ Ioo a b:=⟨h1, h2⟩
        simp only [hin, ↓reduceIte]
        rw [← integral_add_adjacent_intervals (hg0_i 0 a le_rfl ha0 (hab.le.trans hb2))
          (hg0_i a s ha0 h1.le (h2.le.trans hb2))]
        have hL : ∫ t in (0 : ℝ)..a, g0 t = ∫ t in (0 : ℝ)..a, ψs.g t :=
          integral_congr fun t ht => by
            rw [uIcc_of_le ha0] at ht; dsimp only [g0]
            rw [if_neg (fun h => not_lt_of_ge ht.2 h.1)]
        have hM : ∫ t in a..s, g0 t=0:=by
          rw [integral_of_le h1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo a s, g0 t = ∫ _ in Ioo a s, (0 : EuclideanSpace ℝ (Fin m)) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_pos ⟨ht.1, ht.2.trans h2⟩]
          rw [this, MeasureTheory.integral_zero]
        rw [hL, hM, add_zero, ← ψs.eval_sub 0 a, hψa, zero_sub, add_neg_cancel]
      · push_neg at h2
        have hnot : s ∉ Ioo a b:=fun h => not_lt_of_ge h2 h.2
        simp only [hnot, ↓reduceIte]
        rw [← integral_add_adjacent_intervals (hg0_i 0 a le_rfl ha0 (hab.le.trans hb2))
              (hg0_i a s ha0 (hab.le.trans h2) hs.2),
            ← integral_add_adjacent_intervals (hg0_i a b ha0 hab.le hb2)
              (hg0_i b s (ha0.trans hab.le) h2 hs.2)]
        have hL : ∫ t in (0 : ℝ)..a, g0 t = ∫ t in (0 : ℝ)..a, ψs.g t :=
          integral_congr fun t ht => by
            rw [uIcc_of_le ha0] at ht; dsimp only [g0]
            rw [if_neg (fun h => not_lt_of_ge ht.2 h.1)]
        have hM : ∫ t in a..b, g0 t=0:=by
          rw [integral_of_le hab.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo a b, g0 t = ∫ _ in Ioo a b, (0 : EuclideanSpace ℝ (Fin m)) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by dsimp only [g0]; rw [if_pos ht]
          rw [this, MeasureTheory.integral_zero]
        have hR : ∫ t in b..s, g0 t = ∫ t in b..s, ψs.g t :=
          integral_congr fun t ht => by
            rw [uIcc_of_le h2] at ht; dsimp only [g0]
            rw [if_neg (fun h => not_lt_of_ge ht.1 h.2)]
        rw [hL, hM, hR, zero_add]
        have hsub1:=ψs.eval_sub 0 a; rw [hψa, zero_sub] at hsub1
        have hsub2:=ψs.eval_sub b s; rw [hψb, sub_zero] at hsub2
        rw [← hsub1, ← hsub2]; abel
  have hRes_mass : ψRes.mass=1-m1:=by
    have hsplit : ψRes.mass=(∫ s in (0 : ℝ)..a, ‖ψs.eval s‖ ^ 2)+0 + ∫ s in b..2*π, ‖ψs.eval s‖ ^ 2:=by
      dsimp only [H1Per.mass]
      have hi : ∀ x y, IntervalIntegrable (fun s => ‖ψRes.eval s‖ ^ 2) volume x y :=
        fun x y => (ψRes.eval_continuous.norm.pow 2).intervalIntegrable x y
      rw [← integral_add_adjacent_intervals (hi 0 a) (hi a (2*π)),
          ← integral_add_adjacent_intervals (hi a b) (hi b (2*π))]
      have hL : ∫ s in (0 : ℝ)..a, ‖ψRes.eval s‖ ^ 2 = ∫ s in (0 : ℝ)..a, ‖ψs.eval s‖ ^ 2 :=
        integral_congr fun s hs => by
          rw [uIcc_of_le ha0] at hs
          rw [hRes_eval s ⟨hs.1, hs.2.trans (hab.le.trans hb2)⟩]
          simp [show s ∉ Ioo a b from fun h => not_lt_of_ge hs.2 h.1]
      have hM : ∫ s in a..b, ‖ψRes.eval s‖ ^ 2=0:=by
        rw [integral_of_le hab.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        have : ∫ s in Ioo a b, ‖ψRes.eval s‖ ^ 2 = ∫ _ in Ioo a b, (0 : ℝ) :=
          setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
            rw [hRes_eval s ⟨ha0.trans hs.1.le, hs.2.le.trans hb2⟩]; simp [hs]
        rw [this, MeasureTheory.integral_zero]
      have hR : ∫ s in b..2*π, ‖ψRes.eval s‖ ^ 2 = ∫ s in b..2*π, ‖ψs.eval s‖ ^ 2 :=
        integral_congr fun s hs => by
          rw [uIcc_of_le hb2] at hs
          rw [hRes_eval s ⟨(ha0.trans hab.le).trans hs.1, hs.2⟩]
          simp [show s ∉ Ioo a b from fun h => not_lt_of_ge hs.1 h.2]
      rw [hL, hM, hR]; ring
    linarith [hsplit, hsplit_m, hadm.1]
  have hRes_energy : ψRes.energy = ψs.energy-e1:=by
    have hsplit : ψRes.energy=(∫ s in (0 : ℝ)..a, ‖ψs.g s‖ ^ 2)+0 + ∫ s in b..2*π, ‖ψs.g s‖ ^ 2:=by
      dsimp only [H1Per.energy]
      rw [integral_of_le h2pi.le,
        MeasureTheory.integral_congr_ae (hgRes_ae.mono fun s hs => by change ‖gRes s‖ ^ 2=_; rw [hs]),
        ← integral_of_le h2pi.le]
      have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 2*π →
          IntervalIntegrable (fun s => ‖g0 s‖ ^ 2) volume x y:=fun x y hx hxy hy =>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
          ((hg0_mem.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hx hy) le_rfl)).integrable_norm_pow two_ne_zero)
      rw [← integral_add_adjacent_intervals (hi 0 a le_rfl ha0 (hab.le.trans hb2))
            (hi a (2*π) ha0 (hab.le.trans hb2) le_rfl),
          ← integral_add_adjacent_intervals (hi a b ha0 hab.le hb2)
            (hi b (2*π) (ha0.trans hab.le) hb2 le_rfl)]
      have hL : ∫ s in (0 : ℝ)..a, ‖g0 s‖ ^ 2 = ∫ s in (0 : ℝ)..a, ‖ψs.g s‖ ^ 2 :=
        integral_congr fun s hs => by
          rw [uIcc_of_le ha0] at hs; dsimp only [g0]
          rw [if_neg (fun h => not_lt_of_ge hs.2 h.1)]
      have hM : ∫ s in a..b, ‖g0 s‖ ^ 2=0:=by
        rw [integral_of_le hab.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        have : ∫ s in Ioo a b, ‖g0 s‖ ^ 2 = ∫ _ in Ioo a b, (0 : ℝ) :=
          setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by dsimp only [g0]; rw [if_pos hs]; simp
        rw [this, MeasureTheory.integral_zero]
      have hR : ∫ s in b..2*π, ‖g0 s‖ ^ 2 = ∫ s in b..2*π, ‖ψs.g s‖ ^ 2 :=
        integral_congr fun s hs => by
          rw [uIcc_of_le hb2] at hs; dsimp only [g0]
          rw [if_neg (fun h => not_lt_of_ge hs.1 h.2)]
      rw [hL, hM, hR]; ring
    linarith [hsplit, hsplit_e]
  set c : ℝ:=(√ (1-m1))⁻¹
  have h1m_pos : 0 < 1-m1:=sub_pos.mpr hm1_lt_1
  have hc_pos : 0 < c:=inv_pos.mpr (Real.sqrt_pos.mpr h1m_pos)
  obtain ⟨_, u, hum, hubd, husgn, huint⟩:=hadm
  have hcand_adm : (ψRes.smul c).Admissible:=by
    refine H1Per.Admissible.smul_pos hc_pos ?_ ⟨u, hum, hubd, ?_, huint⟩
    · rw [H1Per.smul_mass, hRes_mass]; dsimp only [c]
      rw [inv_pow, Real.sq_sqrt h1m_pos.le, inv_mul_cancel₀ h1m_pos.ne']
    · filter_upwards [husgn, ae_restrict_mem measurableSet_Ioc] with s hs hsm hne
      rw [hRes_eval s (Ioc_subset_Icc_self hsm)] at hne ⊢
      split_ifs at hne ⊢ with hin
      · exact absurd rfl hne
      · exact hs hne
  have hcand_ge:=hmin (ψRes.smul c) hcand_adm
  rw [H1Per.smul_energy, hRes_energy] at hcand_ge
  have hc2 : c ^ 2=(1-m1)⁻¹:=by dsimp only [c]; rw [inv_pow, Real.sq_sqrt h1m_pos.le]
  rw [hc2] at hcand_ge
  have:=(le_inv_mul_iff₀ h1m_pos).mp hcand_ge
  nlinarith only [this, hm1_le_e1, hm1_pos, hlt]
lemma zero_set_classify {m : ℕ} {ψs : H1Per m}
    (hadm : ψs.Admissible) (hlt : ψs.energy < 1)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy) :
    (∀ s, ψs.eval s ≠ 0) ∨
    ∃ (t₀ ℓ : ℝ), π < ℓ ∧ ℓ ≤ 2*π ∧
      (∀ s ∈ Ioo 0 ℓ, (ψs.shift t₀).eval s ≠ 0) ∧
      (∀ s ∈ Icc ℓ (2*π), (ψs.shift t₀).eval s=0):=by
  by_cases hall : ∀ s, ψs.eval s ≠ 0
  · exact Or.inl hall
  push_neg at hall
  obtain ⟨t₁, ht₁⟩:=hall
  have h2pi:=Real.two_pi_pos
  let ψ₁:=ψs.shift t₁
  have hψ₁_adm : ψ₁.Admissible:=hadm.shift t₁
  have hψ₁_e : ψ₁.energy = ψs.energy:=ψs.shift_energy t₁
  have hψ₁_min : ∀ ψ : H1Per m, ψ.Admissible → ψ₁.energy ≤ ψ.energy:=fun ψ hψ => hψ₁_e.symm ▸ hmin ψ hψ
  have hψ₁_0 : ψ₁.eval 0=0:=by simpa [ψ₁, H1Per.shift_eval] using ht₁
  have hψ₁_2pi : ψ₁.eval (2*π)=0:=by
    have:=ψ₁.eval_periodic 0; rwa [zero_add, hψ₁_0] at this
  have hne_exists : ∃ s₀ ∈ Ioo (0 : ℝ) (2*π), ψ₁.eval s₀ ≠ 0:=by
    by_contra hno
    push_neg at hno
    have hm0 : ψ₁.mass=0:=by
      dsimp only [H1Per.mass]
      rw [integral_of_le h2pi.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have : ∫ s in Ioo (0 : ℝ) (2*π), ‖ψ₁.eval s‖ ^ 2 = ∫ _ in Ioo (0 : ℝ) (2*π), (0 : ℝ) :=
        setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by simp [hno s hs]
      rw [this, MeasureTheory.integral_zero]
    linarith [hψ₁_adm.1]
  have hcomp : ∀ s₀ ∈ Ioo (0 : ℝ) (2*π), ψ₁.eval s₀ ≠ 0 →
      ∃ a b : ℝ, 0 ≤ a ∧ a < s₀ ∧ s₀ < b ∧ b ≤ 2*π ∧
        ψ₁.eval a=0 ∧ ψ₁.eval b=0 ∧ (∀ s ∈ Ioo a b, ψ₁.eval s ≠ 0) ∧ π < b-a:=by
    intro s₀ hs₀ hnz₀
    let SL : Set ℝ:={t ∈ Icc (0 : ℝ) s₀ | ψ₁.eval t=0}
    let SR : Set ℝ:={t ∈ Icc s₀ (2*π) | ψ₁.eval t=0}
    have hSL_ne : SL.Nonempty:=⟨0, ⟨le_rfl, hs₀.1.le⟩, hψ₁_0⟩
    have hSR_ne : SR.Nonempty:=⟨2*π, ⟨hs₀.2.le, le_rfl⟩, hψ₁_2pi⟩
    have hSL_cl : IsClosed SL:=isClosed_Icc.inter (isClosed_eq ψ₁.eval_continuous continuous_const)
    have hSR_cl : IsClosed SR:=isClosed_Icc.inter (isClosed_eq ψ₁.eval_continuous continuous_const)
    have hSL_bdd : BddAbove SL:=⟨s₀, fun _ h => h.1.2⟩
    have hSR_bdd : BddBelow SR:=⟨s₀, fun _ h => h.1.1⟩
    set a : ℝ:=sSup SL
    set b : ℝ:=sInf SR
    have ha_mem : a ∈ SL:=hSL_cl.csSup_mem hSL_ne hSL_bdd
    have hb_mem : b ∈ SR:=hSR_cl.csInf_mem hSR_ne hSR_bdd
    have ha_lt : a < s₀:=lt_of_le_of_ne ha_mem.1.2 fun h => hnz₀ (h ▸ ha_mem.2)
    have hb_gt : s₀ < b:=lt_of_le_of_ne hb_mem.1.1 fun h => hnz₀ (h.symm ▸ hb_mem.2)
    have hnz_ab : ∀ s ∈ Ioo a b, ψ₁.eval s ≠ 0:=by
      intro s hs hzero
      by_cases hs_le : s ≤ s₀
      · have : s ∈ SL:=⟨⟨ha_mem.1.1.trans hs.1.le, hs_le⟩, hzero⟩
        linarith [le_csSup hSL_bdd this, hs.1]
      · push_neg at hs_le
        have : s ∈ SR:=⟨⟨hs_le.le, hs.2.le.trans hb_mem.1.2⟩, hzero⟩
        linarith [csInf_le hSR_bdd this, hs.2]
    have hgt:=minimizer_component_gt_pi hψ₁_adm (hψ₁_e ▸ hlt) hψ₁_min
      ha_mem.1.1 (ha_lt.trans hb_gt) hb_mem.1.2 ha_mem.2 hb_mem.2 hnz_ab
    exact ⟨a, b, ha_mem.1.1, ha_lt, hb_gt, hb_mem.1.2, ha_mem.2, hb_mem.2, hnz_ab, hgt⟩
  obtain ⟨s₀, hs₀, hnz₀⟩:=hne_exists
  obtain ⟨a, b, ha0, has₀, hs₀b, hb2, hψa, hψb, hnz_ab, hlen⟩:=hcomp s₀ hs₀ hnz₀
  have hzero_out : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo a b → ψ₁.eval s=0:=by
    intro s hs hnot
    by_cases h0 : s=0
    · rw [h0]; exact hψ₁_0
    by_cases h2 : s=2*π
    · rw [h2]; exact hψ₁_2pi
    have hs_in : s ∈ Ioo (0 : ℝ) (2*π):=⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h2⟩
    by_contra hnz
    obtain ⟨a₁, b₁, ha₁0, ha₁s, hsb₁, hb₁2, _, _, hnz_1, hlen₁⟩:=hcomp s hs_in hnz
    by_cases hsa : s ≤ a
    · have hb₁_le : b₁ ≤ a:=by
        by_contra hgt; push_neg at hgt
        have hs_lt_a : s < a:=lt_of_le_of_ne hsa (fun h => hnz (h ▸ hψa))
        exact hnz_1 a ⟨hs_lt_a.trans' ha₁s, hgt⟩ hψa
      linarith
    · have hsb : b ≤ s:=by
        by_contra hlt'; push_neg at hlt'; exact hnot ⟨lt_of_not_ge hsa, hlt'⟩
      have ha₁_ge : b ≤ a₁:=by
        by_contra hlt'; push_neg at hlt'
        exact hnz_1 b ⟨hlt', lt_of_le_of_ne hsb (fun h => hnz (h ▸ hψb)) |>.trans hsb₁⟩ hψb
      linarith
  refine Or.inr ⟨t₁+a, b-a, hlen, by linarith, ?_, ?_⟩
  · intro s hs
    have heq : (ψs.shift (t₁+a)).eval s = ψ₁.eval (s+a):=by
      simp only [ψ₁, H1Per.shift_eval]; congr 1; ring
    rw [heq]; exact hnz_ab (s+a) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro s hs
    have heq : (ψs.shift (t₁+a)).eval s = ψ₁.eval (s+a):=by
      simp only [ψ₁, H1Per.shift_eval]; congr 1; ring
    rw [heq]
    by_cases hle : s+a ≤ 2*π
    · exact hzero_out (s+a) ⟨by linarith [hs.1], hle⟩ fun h => by linarith [h.2, hs.1]
    · push_neg at hle
      have hp : ψ₁.eval (s+a) = ψ₁.eval (s+a-2*π):=by
        have:=ψ₁.eval_periodic (s+a-2*π); rwa [sub_add_cancel] at this
      rw [hp]
      exact hzero_out (s+a-2*π) ⟨by linarith, by linarith [hs.2]⟩
        fun h => by linarith [h.1, hs.2]
end RelaxedVarE
section EulerLagrange
lemma du_bois_reymond_Icc {m : ℕ} {c d : ℝ} (hcd : c < d)
    {g f : ℝ → EuclideanSpace ℝ (Fin m)}
    (hg : MemLp g 2 (volume.restrict (Ioc c d)))
    (hf : ContinuousOn f (Icc c d))
    (hvar : ∀ h : ℝ → EuclideanSpace ℝ (Fin m),
      MemLp h 2 (volume.restrict (Ioc c d)) →
      ∫ t in c..d, h t=0 →
      ∫ s in c..d, inner ℝ (g s) (h s) = ∫ s in c..d, inner ℝ (f s) (∫ t in c..s, h t)) :
    ∃ avg : EuclideanSpace ℝ (Fin m),
      ∀ᵐ s ∂(volume.restrict (Ioc c d)), g s=avg - ∫ t in c..s, f t:=by
  let F : ℝ → EuclideanSpace ℝ (Fin m):=fun s => ∫ t in c..s, f t
  have hF_d : ∀ s ∈ Icc c d, HasDerivWithinAt F (f s) (Icc c d) s:=fun s hs => by
    let fExt : ℝ → EuclideanSpace ℝ (Fin m):=fun x => f (max c (min d x))
    have hclamp_cont : Continuous (fun x : ℝ => max c (min d x)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ x : ℝ, max c (min d x) ∈ Icc c d:=fun x =>
      ⟨le_max_left c _, max_le hcd.le (min_le_left d x)⟩
    have hfExt_cont : Continuous fExt:=hf.comp_continuous hclamp_cont hclamp_mem
    have hhd:=integral_hasDerivAt_right (hfExt_cont.intervalIntegrable c s)
      (hfExt_cont.stronglyMeasurableAtFilter _ _) hfExt_cont.continuousAt
    have heq_s : fExt s=f s:=by simp [fExt, min_eq_right hs.2, max_eq_right hs.1]
    have hhd' : HasDerivWithinAt (fun x => ∫ t in c..x, fExt t) (f s) (Icc c d) s:=by
      rw [heq_s] at hhd; exact hhd.hasDerivWithinAt
    refine hhd'.congr (fun x hx => integral_congr fun t ht => ?_) ?_
    · rw [uIcc_of_le hx.1] at ht; simp [fExt, min_eq_right (ht.2.trans hx.2), max_eq_right ht.1]
    · exact integral_congr fun t ht => by
        rw [uIcc_of_le hs.1] at ht; simp [fExt, min_eq_right (ht.2.trans hs.2), max_eq_right ht.1]
  have hF_cont : ContinuousOn F (Icc c d):=fun s hs => (hF_d s hs).continuousWithinAt
  have hF_mem : MemLp F 2 (volume.restrict (Ioc c d)):=continuousOn_memLp_Ioc hF_cont
  have hibp_vec : ∀ h : ℝ → EuclideanSpace ℝ (Fin m),
      MemLp h 2 (volume.restrict (Ioc c d)) →
      ∫ t in c..d, h t=0 →
      ∫ s in c..d, inner ℝ (f s) (∫ t in c..s, h t) = -(∫ s in c..d, inner ℝ (F s) (h s)):=by
    intro h hh h0
    have hh_L1 : IntegrableOn h (Ioc c d):=hh.integrable one_le_two
    have hcoord_ibp : ∀ i : Fin m,
        ∫ s in c..d, f s i*(∫ t in c..s, h t i) = -(∫ s in c..d, F s i*h s i):=by
      intro i
      let fExt : ℝ → ℝ:=fun x => f (max c (min d x)) i
      have hclamp_cont : Continuous (fun x : ℝ => max c (min d x)) :=
        continuous_const.max (continuous_const.min continuous_id)
      have hclamp_mem : ∀ x : ℝ, max c (min d x) ∈ Icc c d:=fun x =>
        ⟨le_max_left c _, max_le hcd.le (min_le_left d x)⟩
      have hfExt_cont : Continuous fExt :=
        ((EuclideanSpace.proj i).continuous.comp_continuousOn hf).comp_continuous hclamp_cont hclamp_mem
      let FExt : ℝ → ℝ:=fun x => ∫ t in c..x, fExt t
      have hFExt_d : ∀ s ∈ Icc c d, HasDerivAt FExt (f s i) s:=fun s hs => by
        have hd:=integral_hasDerivAt_right (hfExt_cont.intervalIntegrable c s)
          (hfExt_cont.stronglyMeasurableAtFilter _ _) hfExt_cont.continuousAt
        have heq : fExt s=f s i:=by simp [fExt, min_eq_right hs.2, max_eq_right hs.1]
        rwa [heq] at hd
      have hFExt_eq : ∀ s ∈ Icc c d, FExt s=F s i:=fun s hs => by
        have hc_eq : FExt s = ∫ t in c..s, f t i :=
          integral_congr fun t ht => by
            rw [uIcc_of_le hs.1] at ht
            simp [fExt, min_eq_right (ht.2.trans hs.2), max_eq_right ht.1]
        rw [hc_eq]
        exact ((EuclideanSpace.proj i).intervalIntegral_comp_comm
          ((hf.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable (μ:=volume)))
      have hhi : IntegrableOn (fun t => h t i) (Ioc c d) :=
        (clm_comp_memLp (EuclideanSpace.proj i) hh).integrable one_le_two
      have hfi_c : ContinuousOn (fun s => f s i) (Icc c d):=(EuclideanSpace.proj i).continuous.comp_continuousOn hf
      have h_ibp:=h1_ibp hcd.le hhi hFExt_d hfi_c
      have hhi0 : ∫ t in c..d, h t i=0:=by
        have:=(EuclideanSpace.proj i).intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr hh_L1)
        simpa [h0] using this
      rw [hhi0, mul_zero, zero_sub] at h_ibp
      have hcongr : ∫ s in c..d, FExt s*h s i = ∫ s in c..d, F s i*h s i :=
        integral_congr fun s hs => by rw [uIcc_of_le hcd.le] at hs; rw [hFExt_eq s hs]
      rwa [hcongr] at h_ibp
    have hi_L : ∀ i : Fin m, IntervalIntegrable (fun s => f s i*(∫ t in c..s, h t i)) volume c d:=fun i => by
      have hprim_c : ContinuousOn (fun s => ∫ t in c..s, h t i) (Icc c d):=by
        have hi_i : IntegrableOn (fun t => h t i) (uIcc c d) volume:=by
          rw [uIcc_of_le hcd.le]
          exact IntegrableOn.congr_set_ae ((clm_comp_memLp (EuclideanSpace.proj i) hh).integrable one_le_two) Ioc_ae_eq_Icc.symm
        have:=continuousOn_primitive_interval (μ:=volume) hi_i
        rwa [uIcc_of_le hcd.le] at this
      exact (((EuclideanSpace.proj i).continuous.comp_continuousOn hf).mul hprim_c).intervalIntegrable_of_Icc hcd.le
    have hi_R : ∀ i : Fin m, IntervalIntegrable (fun s => F s i*h s i) volume c d:=fun i =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr
        ((clm_comp_memLp (EuclideanSpace.proj i) hF_mem).integrable_mul (clm_comp_memLp (EuclideanSpace.proj i) hh))
    have hL_sum : ∫ s in c..d, inner ℝ (f s) (∫ t in c..s, h t) =
        ∑ i : Fin m, ∫ s in c..d, f s i*(∫ t in c..s, h t i):=by
      rw [← intervalIntegral.integral_finset_sum fun i _ => hi_L i]
      refine integral_congr fun s hs => ?_
      rw [uIcc_of_le hcd.le] at hs
      have heq_coord : ∀ i : Fin m, (∫ t in c..s, h t) i = ∫ t in c..s, h t i:=fun i =>
        ((EuclideanSpace.proj i).intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr (hh_L1.mono_set (Ioc_subset_Ioc_right hs.2)))).symm
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, heq_coord]
    have hR_sum : ∫ s in c..d, inner ℝ (F s) (h s) =
        ∑ i : Fin m, ∫ s in c..d, F s i*h s i:=by
      rw [← intervalIntegral.integral_finset_sum fun i _ => hi_R i]
      refine integral_congr fun s _ => ?_
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hL_sum, hR_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hcoord_ibp i
  let k : ℝ → EuclideanSpace ℝ (Fin m):=fun s => g s+F s
  have hk_mem : MemLp k 2 (volume.restrict (Ioc c d)):=hg.add hF_mem
  have hdc_pos : 0 < d-c:=sub_pos.mpr hcd
  let avg : EuclideanSpace ℝ (Fin m):=(d-c)⁻¹ • ∫ t in c..d, k t
  let h : ℝ → EuclideanSpace ℝ (Fin m):=fun s => k s-avg
  have hh_mem : MemLp h 2 (volume.restrict (Ioc c d)):=hk_mem.sub (memLp_const avg)
  have hh_int0 : ∫ t in c..d, h t=0:=by
    rw [intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (hk_mem.integrable one_le_two))
      intervalIntegrable_const, intervalIntegral.integral_const]
    dsimp only [avg]; rw [smul_smul, mul_inv_cancel₀ hdc_pos.ne', one_smul, sub_self]
  have h0_eq : ∫ s in c..d, inner ℝ (k s) (h s)=0:=by
    have hv:=hvar h hh_mem hh_int0
    rw [hibp_vec h hh_mem hh_int0] at hv
    have hi1 : IntervalIntegrable (fun s => inner ℝ (g s) (h s)) volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (memLp_inner_int hg hh_mem)
    have hi2 : IntervalIntegrable (fun s => inner ℝ (F s) (h s)) volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (memLp_inner_int hF_mem hh_mem)
    have hadd : ∫ s in c..d, inner ℝ (k s) (h s) =
        (∫ s in c..d, inner ℝ (g s) (h s)) + ∫ s in c..d, inner ℝ (F s) (h s):=by
      rw [← intervalIntegral.integral_add hi1 hi2]
      exact integral_congr fun s _ => inner_add_left _ _ _
    linarith
  have havg_0 : ∫ s in c..d, inner ℝ avg (h s)=0:=by
    have hclm:=(innerSL ℝ avg).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (hh_mem.integrable one_le_two))
    have : ∫ s in c..d, inner ℝ avg (h s)=inner ℝ avg (∫ s in c..d, h s):=by
      simpa [innerSL_apply_apply] using hclm
    rw [this, hh_int0, inner_zero_right]
  have hnorm0 : ∫ s in Ioc c d, ‖h s‖ ^ 2=0:=by
    rw [← integral_of_le hcd.le]
    have hi1 : IntervalIntegrable (fun s => inner ℝ (k s) (h s)) volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (memLp_inner_int hk_mem hh_mem)
    have hi2 : IntervalIntegrable (fun s => inner ℝ avg (h s)) volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (memLp_inner_int (memLp_const avg) hh_mem)
    have hsub : ∫ s in c..d, (inner ℝ (k s) (h s)-inner ℝ avg (h s))=0:=by
      rw [intervalIntegral.integral_sub hi1 hi2, h0_eq, havg_0, sub_self]
    rw [← hsub]
    exact integral_congr fun s _ => by
      dsimp only [h]; rw [← inner_sub_left]; exact (real_inner_self_eq_norm_sq _).symm
  have hae:=(MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (hh_mem.integrable_norm_pow two_ne_zero)).mp hnorm0
  refine ⟨avg, hae.mono fun s hs => ?_⟩
  have h0 : k s-avg=0:=norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
  have hkeq : g s+F s=avg:=sub_eq_zero.mp h0
  exact eq_sub_of_add_eq hkeq
noncomputable def forceTerm {m : ℕ} (μ v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ‖v‖⁻¹ • (μ - inner ℝ (H1Per.signVec v) μ • H1Per.signVec v)
noncomputable def dSign {m : ℕ} (v w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ‖v‖⁻¹ • (w-inner ℝ (H1Per.signVec v) w • H1Per.signVec v)
lemma continuousAt_signVec {m : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hf : ContinuousAt f s) (hne : f s ≠ 0) :
    ContinuousAt (fun t => H1Per.signVec (f t)) s :=
  ((hf.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul hf).congr
    ((hf.eventually_ne hne).mono fun t ht => (H1Per.signVec_of_ne_zero ht).symm)
lemma continuousAt_dSign {m : ℕ} {f g : ℝ → EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hf : ContinuousAt f s) (hg : ContinuousAt g s) (hne : f s ≠ 0) :
    ContinuousAt (fun t => dSign (f t) (g t)) s:=by
  have hsgn : ContinuousAt (fun t => H1Per.signVec (f t)) s:=continuousAt_signVec hf hne
  have hsc : ContinuousAt (fun t => inner ℝ (H1Per.signVec (f t)) (g t)) s:=hsgn.inner hg
  exact (hf.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul (hg.sub (hsc.smul hsgn))
lemma continuousAt_forceTerm {m : ℕ} {μ : EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hf : ContinuousAt f s) (hne : f s ≠ 0) :
    ContinuousAt (fun t => forceTerm μ (f t)) s:=by
  have hsgn : ContinuousAt (fun t => H1Per.signVec (f t)) s:=continuousAt_signVec hf hne
  have hsc : ContinuousAt (fun t => inner ℝ (H1Per.signVec (f t)) μ) s:=hsgn.inner continuousAt_const
  exact (hf.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul (continuousAt_const.sub (hsc.smul hsgn))
lemma dSign_self_adjoint {m : ℕ} (μ v w : EuclideanSpace ℝ (Fin m)) :
    inner ℝ μ (dSign v w)=inner ℝ (forceTerm μ v) w:=by
  dsimp only [dSign, forceTerm]
  rw [real_inner_smul_right, real_inner_smul_left, inner_sub_right, inner_sub_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_comm μ (H1Per.signVec v)]
  ring
lemma hasDerivAt_signVec {m : ℕ} {v w : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0) :
    HasDerivAt (fun t : ℝ => H1Per.signVec (v+t • w)) (dSign v w) 0:=by
  have hlin : HasDerivAt (fun t : ℝ => v+t • w) w 0:=by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hnorm_pos : 0 < ‖v‖:=norm_pos_iff.mpr hv
  have hsq : HasDerivAt (fun t : ℝ => ‖v+t • w‖ ^ 2) (2*inner ℝ v w) 0:=by
    have heq : (fun t : ℝ => ‖v+t • w‖ ^ 2)=fun t => inner ℝ (v+t • w) (v+t • w):=by
      ext t; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    exact (hlin.inner ℝ hlin).congr_deriv (by
      simp only [zero_smul, add_zero, real_inner_comm w v]; ring)
  have hnorm : HasDerivAt (fun t : ℝ => ‖v+t • w‖) (inner ℝ v w/‖v‖) 0:=by
    have heq : (fun t : ℝ => ‖v+t • w‖)=fun t => √ (‖v+t • w‖ ^ 2):=by
      ext t; exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]
    exact (hsq.sqrt (by simpa [zero_smul, add_zero] using (sq_pos_of_pos hnorm_pos).ne')).congr_deriv (by
      simp only [zero_smul, add_zero, Real.sqrt_sq hnorm_pos.le]; field_simp [hnorm_pos.ne'])
  have hinv : HasDerivAt (fun t : ℝ => ‖v+t • w‖⁻¹) (-(inner ℝ v w/‖v‖)/‖v‖ ^ 2) 0 :=
    (hnorm.inv (by simp [hnorm_pos.ne'])).congr_deriv (by simp)
  have hsmul : HasDerivAt (fun t : ℝ => ‖v+t • w‖⁻¹ • (v+t • w)) (dSign v w) 0:=by
    refine (hinv.smul hlin).congr_deriv ?_
    simp only [zero_smul, add_zero, dSign, H1Per.signVec_of_ne_zero hv, smul_sub, smul_smul,
      real_inner_smul_left]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hnorm_pos.ne']
    ring
  have hev : (fun t : ℝ => H1Per.signVec (v+t • w)) =ᶠ[𝓝 0] (fun t : ℝ => ‖v+t • w‖⁻¹ • (v+t • w)):=by
    have hcont : ContinuousAt (fun t : ℝ => v+t • w) 0:=hlin.continuousAt
    have hne_ev : ∀ᶠ t in 𝓝 (0 : ℝ), v+t • w ≠ 0 :=
      (hcont.eventually_ne (by simp [hv]))
    exact hne_ev.mono fun t ht => H1Per.signVec_of_ne_zero ht
  exact hsmul.congr_of_eventuallyEq hev
lemma el_energy_const {m : ℕ} {a b lam : ℝ} {μ : EuclideanSpace ℝ (Fin m)}
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo a b, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo a b, HasDerivAt ψ' (-(lam • ψ s)-forceTerm μ (ψ s)) s)
    (hnz : ∀ s ∈ Ioo a b, ψ s ≠ 0) :
    ∃ E : ℝ, ∀ s ∈ Ioo a b,
      (1/2)*‖ψ' s‖ ^ 2+(lam/2)*‖ψ s‖ ^ 2+inner ℝ μ (H1Per.signVec (ψ s))=E:=by
  let En : ℝ → ℝ:=fun s => (1/2)*‖ψ' s‖ ^ 2+(lam/2)*‖ψ s‖ ^ 2+inner ℝ μ (H1Per.signVec (ψ s))
  have hderiv : ∀ s ∈ Ioo a b, HasDerivAt En 0 s:=fun s hs => by
    have h1 : HasDerivAt (fun t => (1/2)*‖ψ' t‖ ^ 2) (inner ℝ (ψ' s) (-(lam • ψ s)-forceTerm μ (ψ s))) s:=by
      have hsq : HasDerivAt (fun t => inner ℝ (ψ' t) (ψ' t)) (2*inner ℝ (ψ' s) (-(lam • ψ s)-forceTerm μ (ψ s))) s :=
        ((hd2 s hs).inner ℝ (hd2 s hs)).congr_deriv (by rw [real_inner_comm (-(lam • ψ s)-forceTerm μ (ψ s))]; ring)
      have heq : (fun t => (1/2)*‖ψ' t‖ ^ 2)=fun t => (1/2)*inner ℝ (ψ' t) (ψ' t):=by
        ext t; rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact (hsq.const_mul (1/2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t => (lam/2)*‖ψ t‖ ^ 2) (lam*inner ℝ (ψ s) (ψ' s)) s:=by
      have hsq : HasDerivAt (fun t => inner ℝ (ψ t) (ψ t)) (2*inner ℝ (ψ s) (ψ' s)) s :=
        ((hd1 s hs).inner ℝ (hd1 s hs)).congr_deriv (by rw [real_inner_comm (ψ' s)]; ring)
      have heq : (fun t => (lam/2)*‖ψ t‖ ^ 2)=fun t => (lam/2)*inner ℝ (ψ t) (ψ t):=by
        ext t; rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact (hsq.const_mul (lam/2)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t => inner ℝ μ (H1Per.signVec (ψ t))) (inner ℝ (forceTerm μ (ψ s)) (ψ' s)) s:=by
      have hnorm_p : 0 < ‖ψ s‖:=norm_pos_iff.mpr (hnz s hs)
      have hsq : HasDerivAt (fun t => ‖ψ t‖ ^ 2) (2*inner ℝ (ψ s) (ψ' s)) s:=by
        have heq : (fun t => ‖ψ t‖ ^ 2)=fun t => inner ℝ (ψ t) (ψ t):=by
          ext t; exact (real_inner_self_eq_norm_sq _).symm
        rw [heq]; exact ((hd1 s hs).inner ℝ (hd1 s hs)).congr_deriv (by rw [real_inner_comm (ψ' s)]; ring)
      have hn : HasDerivAt (fun t => ‖ψ t‖) (inner ℝ (ψ s) (ψ' s)/‖ψ s‖) s:=by
        have heq : (fun t => ‖ψ t‖)=fun t => √ (‖ψ t‖ ^ 2):=by
          ext t; exact (Real.sqrt_sq (norm_nonneg _)).symm
        rw [heq]; exact (hsq.sqrt (by positivity : ‖ψ s‖ ^ 2 ≠ 0)).congr_deriv (by
          rw [Real.sqrt_sq hnorm_p.le]; field_simp [hnorm_p.ne'])
      have hsd : HasDerivAt (fun t => ‖ψ t‖⁻¹ • ψ t) (dSign (ψ s) (ψ' s)) s:=by
        refine ((hn.inv hnorm_p.ne').smul (hd1 s hs)).congr_deriv ?_
        ext i
        have hne_s:=hnz s hs
        simp only [dSign, H1Per.signVec_of_ne_zero hne_s,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_left]
        dsimp only [Pi.inv_apply]
        have : ‖ψ s‖ ≠ 0:=hnorm_p.ne'
        field_simp [this]
        ring
      have hev : (fun t => H1Per.signVec (ψ t)) =ᶠ[𝓝 s] (fun t => ‖ψ t‖⁻¹ • ψ t) :=
        ((hd1 s hs).continuousAt.eventually_ne (hnz s hs)).mono fun t ht => H1Per.signVec_of_ne_zero ht
      have hinner:=(hasDerivAt_const s μ).inner ℝ (hsd.congr_of_eventuallyEq hev)
      refine hinner.congr_deriv ?_
      rw [inner_zero_left, add_zero, dSign_self_adjoint]
    refine ((h1.add h2).add h3).congr_deriv ?_
    rw [inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_comm (ψ' s) (ψ s), real_inner_comm (ψ' s) (forceTerm μ (ψ s))]
    ring
  by_cases hne : (Ioo a b).Nonempty
  · obtain ⟨s₀, hs₀⟩:=hne
    refine ⟨En s₀, fun s hs => ?_⟩
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hderiv t ht).deriv) hs hs₀
  · exact ⟨0, fun s hs => absurd ⟨s, hs⟩ hne⟩
lemma el_stays_in_span3 {m : ℕ} {a b lam : ℝ} {μ : EuclideanSpace ℝ (Fin m)}
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo a b, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo a b, HasDerivAt ψ' (-(lam • ψ s)-forceTerm μ (ψ s)) s)
    (hnz : ∀ s ∈ Ioo a b, ψ s ≠ 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {w : EuclideanSpace ℝ (Fin m)}
    (hw1 : inner ℝ w (ψ s₀)=0)
    (hw2 : inner ℝ w (ψ' s₀)=0)
    (hw3 : inner ℝ w μ = 0) :
    ∀ s ∈ Ioo a b, inner ℝ w (ψ s)=0:=by
  have hode_dir_gen : ∀ {a' b' : ℝ} {φ φ' : ℝ → EuclideanSpace ℝ (Fin m)},
      (∀ t ∈ Ioo a' b', HasDerivAt φ (φ' t) t) →
      (∀ t ∈ Ioo a' b', HasDerivAt φ' (-(lam • φ t)-forceTerm μ (φ t)) t) →
      (∀ t ∈ Ioo a' b', φ t ≠ 0) →
      ∀ (c d : ℝ), c ≤ d → Icc c d ⊆ Ioo a' b' →
      (inner ℝ w (φ c)=0 ∧ inner ℝ w (φ' c)=0) →
      ∀ s ∈ Icc c d, inner ℝ w (φ s)=0 ∧ inner ℝ w (φ' s)=0:=by
    intro a' b' φ φ' hd1' hd2' hnz' c d hcd hsub ⟨h0, h0'⟩
    let q : ℝ → ℝ:=fun t => -lam+(inner ℝ (H1Per.signVec (φ t)) μ)/‖φ t‖ ^ 2
    have hq_cont : ContinuousOn q (Icc c d):=by
      intro t ht
      have hne : φ t ≠ 0:=hnz' t (hsub ht)
      have hn : ContinuousAt (fun x => ‖φ x‖) t:=(hd1' t (hsub ht)).continuousAt.norm
      have hsgn : ContinuousAt (fun x => H1Per.signVec (φ x)) t :=
        ((hn.inv₀ (norm_ne_zero_iff.mpr hne)).smul (hd1' t (hsub ht)).continuousAt).congr
          (((hd1' t (hsub ht)).continuousAt.eventually_ne hne).mono fun x hx => (H1Per.signVec_of_ne_zero hx).symm)
      exact (continuousAt_const.add ((hsgn.inner continuousAt_const).div (hn.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)))).continuousWithinAt
    let A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ):=fun t =>
      { toFun:=fun v => (v.2, q t*v.1)
        map_add':=fun u v => by ext <;> simp <;> ring
        map_smul':=fun r v => by ext <;> simp <;> ring
        cont:=by fun_prop }
    have hA_cont : ContinuousOn (fun t => A (c+t)) (Icc 0 (d-c)):=by
      rw [Metric.continuousOn_iff]
      intro t ht ε hε
      have hqc : ContinuousOn (fun x => q (c+x)) (Icc 0 (d-c)) :=
        hq_cont.comp (continuous_const.add continuous_id).continuousOn (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      obtain ⟨δ, hδ, hqd⟩:=Metric.continuousOn_iff.mp hqc t ht ε hε
      refine ⟨δ, hδ, fun x hx hdx => ?_⟩
      have hdiff : ‖A (c+x)-A (c+t)‖ ≤ |q (c+x)-q (c+t)| :=
        ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => by
          have hv1 : ‖(A (c+x)-A (c+t)) v‖ = |q (c+x)-q (c+t)| * |v.1|:=by
            show max ‖(v.2-v.2 : ℝ)‖ ‖q (c+x)*v.1-q (c+t)*v.1‖=_
            rw [sub_self, norm_zero, show q (c+x)*v.1-q (c+t)*v.1=(q (c+x)-q (c+t))*v.1 by ring,
              Real.norm_eq_abs, abs_mul, max_eq_right (by positivity)]
          rw [hv1]; exact mul_le_mul_of_nonneg_left (norm_fst_le v) (abs_nonneg _)
      rw [dist_eq_norm]; exact hdiff.trans_lt (by simpa [Real.dist_eq] using hqd x hx hdx)
    have hcomp_add : ∀ {f : ℝ → EuclideanSpace ℝ (Fin m)} {f' : EuclideanSpace ℝ (Fin m)} (t : ℝ),
        HasDerivAt f f' (c+t) → HasDerivAt (fun x => f (c+x)) f' t:=fun t hf => by
      simpa [Function.comp_def, one_smul] using HasDerivAt.scomp (𝕜:=ℝ) t hf ((hasDerivAt_id t).const_add c)
    let X : ℝ → ℝ × ℝ:=fun t => (inner ℝ w (φ (c+t)), inner ℝ w (φ' (c+t)))
    have hX_d : ∀ t ∈ Icc 0 (d-c), HasDerivWithinAt X (A (c+t) (X t)+0) (Icc 0 (d-c)) t:=by
      intro t ht
      have htm : c+t ∈ Icc c d:=⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1 : HasDerivAt (fun x => inner ℝ w (φ (c+x))) (inner ℝ w (φ' (c+t))) t:=by
        simpa [inner_zero_left] using (hasDerivAt_const t w).inner ℝ (hcomp_add t (hd1' (c+t) (hsub htm)))
      have h2 : HasDerivAt (fun x => inner ℝ w (φ' (c+x))) (q (c+t)*inner ℝ w (φ (c+t))) t:=by
        have hd:=(hasDerivAt_const t w).inner ℝ (hcomp_add t (hd2' (c+t) (hsub htm)))
        refine hd.congr_deriv ?_
        have hne : φ (c+t) ≠ 0:=hnz' (c+t) (hsub htm)
        rw [inner_zero_left, add_zero, inner_sub_right, inner_neg_right, real_inner_smul_right]
        dsimp only [forceTerm, q]
        rw [real_inner_smul_right, inner_sub_right, hw3, zero_sub,
          real_inner_smul_right, H1Per.signVec_of_ne_zero hne, real_inner_smul_right]
        field_simp [norm_ne_zero_iff.mpr hne]; ring
      exact (h1.prodMk h2).hasDerivWithinAt.congr_deriv (by simp [A, X])
    have h0_sol : ∀ t ∈ Icc 0 (d-c), HasDerivWithinAt (fun _ : ℝ => ((0 : ℝ), (0 : ℝ)))
        (A (c+t) (0, 0)+0) (Icc 0 (d-c)) t:=fun t _ =>
      (hasDerivWithinAt_const t (Icc 0 (d-c)) ((0 : ℝ), (0 : ℝ))).congr_deriv (by ext <;> simp [A])
    have huniq:=linear_ode_unique_Icc (sub_nonneg.mpr hcd) (fun t => A (c+t)) (fun _ => 0)
      hA_cont hX_d h0_sol (by simp [X, h0, h0'])
    intro s hs
    have heq:=huniq (show s-c ∈ Icc (0 : ℝ) (d-c) from ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 c⟩)
    exact ⟨by simpa [X, add_sub_cancel] using congrArg Prod.fst heq,
           by simpa [X, add_sub_cancel] using congrArg Prod.snd heq⟩
  intro s hs
  by_cases hle : s₀ ≤ s
  · exact (hode_dir_gen hd1 hd2 hnz s₀ s hle (fun t ht => ⟨lt_of_lt_of_le hs₀.1 ht.1, lt_of_le_of_lt ht.2 hs.2⟩) ⟨hw1, hw2⟩
      s ⟨hle, le_rfl⟩).1
  · push_neg at hle
    have h:=(hode_dir_gen (a' := -b) (b' := -a) (φ:=fun t => ψ (-t)) (φ':=fun t => -ψ' (-t))
      (fun t ht => by
        have hd:=HasDerivAt.scomp (𝕜:=ℝ) t (hd1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (hasDerivAt_id t).neg
        exact (by simpa [Function.comp_def, neg_one_smul] using hd : HasDerivAt (fun x => ψ (-x)) (-ψ' (-t)) t))
      (fun t ht => by
        have hd:=HasDerivAt.scomp (𝕜:=ℝ) t (hd2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (hasDerivAt_id t).neg
        have hd' : HasDerivAt (fun x => ψ' (-x)) (-(-(lam • ψ (-t))-forceTerm μ (ψ (-t)))) t:=by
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
    ‖H1Per.signVec u-H1Per.signVec v‖ ≤ 2/r*‖u-v‖:=by
  have hune : u ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le hr hu)
  have hvne : v ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le hr hv)
  rw [H1Per.signVec_of_ne_zero hune, H1Per.signVec_of_ne_zero hvne]
  have hsplit : ‖u‖⁻¹ • u-‖v‖⁻¹ • v=‖u‖⁻¹ • (u-v)+(‖u‖⁻¹ - ‖v‖⁻¹) • v:=by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have h1 : ‖‖u‖⁻¹ • (u-v)‖ ≤ (1/r)*‖u-v‖:=by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hr hu) (norm_nonneg _)
  have h2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ ≤ (1/r)*‖u-v‖:=by
    rw [norm_smul, Real.norm_eq_abs]
    have hinv : |‖u‖⁻¹ - ‖v‖⁻¹| = |‖v‖-‖u‖| / (‖u‖*‖v‖):=by
      rw [inv_sub_inv (norm_ne_zero_iff.mpr hune) (norm_ne_zero_iff.mpr hvne), abs_div,
        abs_of_pos (mul_pos (norm_pos_iff.mpr hune) (norm_pos_iff.mpr hvne))]
    rw [hinv, div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hvne), one_div]
    calc |‖v‖-‖u‖| / ‖u‖ ≤ ‖u-v‖/‖u‖:=by
          rw [abs_sub_comm]; exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le u v) (norm_nonneg u)
      _ ≤ ‖u-v‖/r:=div_le_div_of_nonneg_left (norm_nonneg _) hr hu
      _=r⁻¹ * ‖u-v‖:=by ring
  calc ‖‖u‖⁻¹ • (u-v)+(‖u‖⁻¹ - ‖v‖⁻¹) • v‖
      ≤ ‖‖u‖⁻¹ • (u-v)‖+‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖:=norm_add_le _ _
    _ ≤ (1/r)*‖u-v‖+(1/r)*‖u-v‖:=add_le_add h1 h2
    _=2/r*‖u-v‖:=by ring
lemma norm_dSign_sub_le {m : ℕ} {r : ℝ} (hr : 0 < r) {u v w : EuclideanSpace ℝ (Fin m)}
    (hu : r ≤ ‖u‖) (hv : r ≤ ‖v‖) :
    ‖dSign u w-dSign v w‖ ≤ 6/r ^ 2*‖u-v‖*‖w‖:=by
  have hune : u ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le hr hu)
  have hvne : v ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le hr hv)
  set su:=H1Per.signVec u
  set sv:=H1Per.signVec v
  have hsu : ‖su‖ ≤ 1:=H1Per.signVec_norm_le_one u
  have hsv : ‖sv‖ ≤ 1:=H1Per.signVec_norm_le_one v
  have hsd : ‖su-sv‖ ≤ 2/r*‖u-v‖:=norm_signVec_sub_le hr hu hv
  have hinv_d : |‖u‖⁻¹ - ‖v‖⁻¹| ≤ 1/r ^ 2*‖u-v‖:=by
    rw [inv_sub_inv (norm_ne_zero_iff.mpr hune) (norm_ne_zero_iff.mpr hvne), abs_div,
      abs_of_pos (mul_pos (norm_pos_iff.mpr hune) (norm_pos_iff.mpr hvne)), abs_sub_comm]
    calc |‖u‖-‖v‖| / (‖u‖*‖v‖)
        ≤ ‖u-v‖/(‖u‖*‖v‖):=div_le_div_of_nonneg_right (abs_norm_sub_norm_le u v) (by positivity)
      _ ≤ ‖u-v‖/(r*r):=div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (mul_le_mul hu hv hr.le (norm_nonneg u))
      _=1/r ^ 2*‖u-v‖:=by ring
  let pu:=w-inner ℝ su w • su
  let pv:=w-inner ℝ sv w • sv
  have hpu_bd : ‖pu‖ ≤ 2*‖w‖:=by
    calc ‖w-inner ℝ su w • su‖ ≤ ‖w‖ + |inner ℝ su w| * ‖su‖:=by
          simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le w (inner ℝ su w • su)
      _ ≤ ‖w‖+(‖su‖*‖w‖)*‖su‖:=by
          gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ ‖w‖+(1*‖w‖)*1:=by gcongr
      _=2*‖w‖:=by ring
  have hpdiff : ‖pu-pv‖ ≤ 4/r*‖u-v‖*‖w‖:=by
    have heq : pu-pv = -(inner ℝ (su-sv) w • su+inner ℝ sv w • (su-sv)):=by
      dsimp only [pu, pv]; rw [inner_sub_left, sub_smul, smul_sub]; abel
    rw [heq, norm_neg]
    have ht1 : ‖inner ℝ (su-sv) w • su‖ ≤ 2/r*‖u-v‖*‖w‖:=by
      rw [norm_smul, Real.norm_eq_abs]
      calc |inner ℝ (su-sv) w| * ‖su‖ ≤ (‖su-sv‖*‖w‖)*1 :=
            mul_le_mul (abs_real_inner_le_norm _ _) hsu (norm_nonneg _) (by positivity)
        _ ≤ (2/r*‖u-v‖*‖w‖)*1:=by gcongr
        _=_:=mul_one _
    have ht2 : ‖inner ℝ sv w • (su-sv)‖ ≤ 2/r*‖u-v‖*‖w‖:=by
      rw [norm_smul, Real.norm_eq_abs]
      calc |inner ℝ sv w| * ‖su-sv‖ ≤ (1*‖w‖)*(2/r*‖u-v‖) :=
            mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hsv (norm_nonneg _)))
              hsd (norm_nonneg _) (by positivity)
        _=2/r*‖u-v‖*‖w‖:=by ring
    calc ‖inner ℝ (su-sv) w • su+inner ℝ sv w • (su-sv)‖
        ≤ ‖inner ℝ (su-sv) w • su‖+‖inner ℝ sv w • (su-sv)‖:=norm_add_le _ _
      _ ≤ 2/r*‖u-v‖*‖w‖+2/r*‖u-v‖*‖w‖:=add_le_add ht1 ht2
      _=4/r*‖u-v‖*‖w‖:=by ring
  have hsplit : dSign u w-dSign v w=(‖u‖⁻¹ - ‖v‖⁻¹) • pu+‖v‖⁻¹ • (pu-pv):=by
    dsimp only [dSign, pu, pv, su, sv]; rw [sub_smul, smul_sub]; abel_nf; module
  rw [hsplit]
  have h1 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • pu‖ ≤ 2/r ^ 2*‖u-v‖*‖w‖:=by
    rw [norm_smul, Real.norm_eq_abs]
    calc |‖u‖⁻¹ - ‖v‖⁻¹| * ‖pu‖ ≤ (1/r ^ 2*‖u-v‖)*(2*‖w‖) :=
          mul_le_mul hinv_d hpu_bd (norm_nonneg _) (by positivity)
      _=2/r ^ 2*‖u-v‖*‖w‖:=by ring
  have h2 : ‖‖v‖⁻¹ • (pu-pv)‖ ≤ 4/r ^ 2*‖u-v‖*‖w‖:=by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
    calc ‖v‖⁻¹ * ‖pu-pv‖ ≤ r⁻¹ * (4/r*‖u-v‖*‖w‖) :=
          mul_le_mul (inv_anti₀ hr hv) hpdiff (norm_nonneg _) (inv_nonneg.mpr hr.le)
      _=4/r ^ 2*‖u-v‖*‖w‖:=by ring
  calc ‖(‖u‖⁻¹ - ‖v‖⁻¹) • pu+‖v‖⁻¹ • (pu-pv)‖
      ≤ ‖(‖u‖⁻¹ - ‖v‖⁻¹) • pu‖+‖‖v‖⁻¹ • (pu-pv)‖:=norm_add_le _ _
    _ ≤ 2/r ^ 2*‖u-v‖*‖w‖+4/r ^ 2*‖u-v‖*‖w‖:=add_le_add h1 h2
    _=6/r ^ 2*‖u-v‖*‖w‖:=by ring
lemma norm_signVec_taylor_le {m : ℕ} {r : ℝ} (hr : 0 < r) {x h : EuclideanSpace ℝ (Fin m)}
    (hx : r ≤ ‖x‖) (hh : ‖h‖ ≤ r/2) :
    ‖H1Per.signVec (x+h)-H1Per.signVec x-dSign x h‖ ≤ 12/r ^ 2*‖h‖ ^ 2:=by
  have hball : ∀ s ∈ Icc (0 : ℝ) 1, r/2 ≤ ‖x+s • h‖:=fun s hs => by
    have htri:=norm_sub_norm_le x (-(s • h))
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg hs.1] at htri
    have hsh : s*‖h‖ ≤ r/2:=(mul_le_of_le_one_left (norm_nonneg h) hs.2).trans hh
    linarith
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => H1Per.signVec (x+t • h)) (dSign (x+s • h) h) s:=by
    intro s hs
    have hne : x+s • h ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hball s hs))
    have h0:=hasDerivAt_signVec (v:=x+s • h) (w:=h) hne
    have hshift : HasDerivAt (fun t : ℝ => t-s) 1 s:=by simpa using (hasDerivAt_id s).sub_const s
    have h0' : HasDerivAt (fun t : ℝ => H1Per.signVec (x+s • h+t • h)) (dSign (x+s • h) h) ((fun u : ℝ => u-s) s):=by
      simpa [sub_self] using h0
    have hcomp : HasDerivAt (fun t : ℝ => H1Per.signVec (x+s • h+(t-s) • h)) (dSign (x+s • h) h) s:=by
      have hc:=HasDerivAt.scomp (𝕜:=ℝ) (h:=fun u : ℝ => u-s) s h0' hshift
      simpa [Function.comp_def, one_smul] using hc
    have heq : (fun t : ℝ => H1Per.signVec (x+s • h+(t-s) • h))=fun t => H1Per.signVec (x+t • h):=by
      funext t; congr 1; rw [sub_smul]; abel
    rwa [heq] at hcomp
  have hcont : ContinuousOn (fun s : ℝ => dSign (x+s • h) h) (Icc 0 1):=by
    intro s hs
    have h1:=fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) => norm_dSign_sub_le (r:=r/2) (by linarith) (hball t ht) (hball s hs) (w:=h)
    refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
    set C:=6/(r/2) ^ 2*‖h‖*‖h‖+1
    refine ⟨ε / C, div_pos hε (by positivity), fun t ht hdt => ?_⟩
    rw [dist_eq_norm]
    have heq : x+t • h-(x+s • h)=(t-s) • h:=by rw [sub_smul]; abel
    have hstep:=h1 t ht
    rw [heq, norm_smul, Real.norm_eq_abs] at hstep
    rw [Real.dist_eq] at hdt
    calc ‖dSign (x+t • h) h-dSign (x+s • h) h‖
        ≤ (6/(r/2) ^ 2*‖h‖*‖h‖) * |t-s|:=by linarith only [hstep]
      _ ≤ C * |t-s|:=mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (abs_nonneg _)
      _ < C*(ε / C):=mul_lt_mul_of_pos_left hdt (by positivity)
      _ = ε:=mul_div_cancel₀ ε (by positivity)
  have hftc:=integral_eq_sub_of_hasDerivAt (fun s hs => hd s (by rwa [uIcc_of_le zero_le_one] at hs))
    (hcont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  simp only [one_smul, zero_smul, add_zero] at hftc
  have hdiff : H1Per.signVec (x+h)-H1Per.signVec x-dSign x h =
      ∫ s in (0 : ℝ)..1, (dSign (x+s • h) h-dSign x h):=by
    rw [intervalIntegral.integral_sub (hcont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      intervalIntegrable_const, hftc, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hdiff]
  have hnb : ‖∫ s in (0 : ℝ)..1, (dSign (x+s • h) h-dSign x h)‖ ≤
      ∫ s in (0 : ℝ)..1, (24/r ^ 2*‖h‖ ^ 2*s):=by
    refine intervalIntegral.norm_integral_le_integral_norm zero_le_one |>.trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hcont.sub continuousOn_const).norm.intervalIntegrable_of_Icc zero_le_one)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun s hs => ?_
    have h1:=norm_dSign_sub_le (r:=r/2) (by linarith) (hball s hs) (show r/2 ≤ ‖x‖ by linarith [hx, hr]) (w:=h)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1] at h1
    calc ‖dSign (x+s • h) h-dSign x h‖
        ≤ 6/(r/2) ^ 2*(s*‖h‖)*‖h‖:=h1
      _=24/r ^ 2*‖h‖ ^ 2*s:=by ring
  have hint_s : ∫ s in (0 : ℝ)..1, (24/r ^ 2*‖h‖ ^ 2*s)=12/r ^ 2*‖h‖ ^ 2:=by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  linarith only [hnb, hint_s]
lemma exists_nonneg_multiplier {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L₁ L₂ : V →ₗ[ℝ] ℝ) (hne : L₁ ≠ 0) (himp : ∀ v, L₁ v < 0 → 0 ≤ L₂ v) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ v, L₂ v+c*L₁ v=0:=by
  have hne_ex : ∃ w : V, L₁ w ≠ 0:=by
    by_contra hall; push_neg at hall; exact hne (LinearMap.ext hall)
  obtain ⟨w, hw⟩:=hne_ex
  let v₀ : V:=(-(L₁ w)⁻¹) • w
  have hv₀ : L₁ v₀ = -1:=by simp [v₀, map_smul, inv_mul_cancel₀ hw]
  set c : ℝ:=L₂ v₀
  have hc_nn : 0 ≤ c:=himp v₀ (by linarith)
  have hge : ∀ v : V, 0 ≤ L₂ v+c*L₁ v:=fun v => by
    by_contra hlt; push_neg at hlt
    set ε : ℝ := -(L₂ v+c*L₁ v)/(2*(c+1))
    have hε_pos : 0 < ε:=div_pos (by linarith) (by positivity)
    have hv1 : L₁ (v+(L₁ v + ε) • v₀) < 0:=by
      simp [map_add, map_smul, hv₀]; linarith
    have hpos:=himp _ hv1
    simp only [map_add, map_smul, smul_eq_mul] at hpos
    have hbad : ε * c < -(L₂ v+c*L₁ v):=by
      dsimp only [ε]
      calc (-(L₂ v+c*L₁ v)/(2*(c+1)))*c
          ≤ (-(L₂ v+c*L₁ v)/(2*(c+1)))*(c+1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by positivity))
        _ = -(L₂ v+c*L₁ v)/2:=by field_simp [(by positivity : (0 : ℝ) < c+1).ne']
        _ < -(L₂ v+c*L₁ v):=by linarith
    linarith
  refine ⟨c, hc_nn, fun v => le_antisymm ?_ (hge v)⟩
  have:=hge (-v); simp [map_neg] at this; linarith
lemma exists_multiplier_of_surj {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (L₂ : V →ₗ[ℝ] ℝ)
    (hsurj : Function.Surjective T) (hker : ∀ v, T v=0 → L₂ v=0) :
    ∃ μ : EuclideanSpace ℝ (Fin m), ∀ v, L₂ v+inner ℝ μ (T v)=0:=by
  choose w hw using fun i : Fin m => hsurj (EuclideanSpace.single i (1 : ℝ))
  let μ : EuclideanSpace ℝ (Fin m):=∑ i : Fin m, (-L₂ (w i)) • EuclideanSpace.single i (1 : ℝ)
  refine ⟨μ, fun v => ?_⟩
  have hker_v : T (v - ∑ i : Fin m, (T v i) • w i)=0:=by
    rw [map_sub, map_sum]
    ext j
    rw [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp [map_smul, hw, PiLp.single_apply]
  have hLv:=hker _ hker_v
  rw [map_sub, map_sum] at hLv
  have hsum_L : L₂ v = ∑ i : Fin m, (T v i)*L₂ (w i):=by
    have:=sub_eq_zero.mp hLv; simpa [map_smul, smul_eq_mul] using this
  have hsum_in : inner ℝ μ (T v) = ∑ i : Fin m, (-L₂ (w i))*(T v i):=by
    dsimp only [μ]
    simp [sum_inner, real_inner_smul_left, EuclideanSpace.inner_single_left]
  rw [hsum_L, hsum_in, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by ring
lemma exists_bump_H1Per {m : ℕ} {c d : ℝ} (hc0 : 0 ≤ c) (hcd : c < d) (hd2 : d ≤ 2*π)
    (z : EuclideanSpace ℝ (Fin m)) :
    ∃ v : H1Per m,
      (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) ∧
      (∀ s ∈ Ioo c d, v.eval s=(Real.sin (π*(s-c)/(d-c))) • z):=by
  set ω : ℝ:=π/(d-c)
  have hdc_pos : 0 < d-c:=sub_pos.mpr hcd
  let g0 : ℝ → EuclideanSpace ℝ (Fin m):=fun s =>
    if s ∈ Ioo c d then (ω * Real.cos (ω * (s-c))) • z else 0
  let g : ℝ → EuclideanSpace ℝ (Fin m):=perWrap g0
  have hg0_bd : ∀ s, ‖g0 s‖ ≤ ω * ‖z‖:=fun s => by
    dsimp only [g0]; split_ifs
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos Real.pi_pos hdc_pos)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (div_pos Real.pi_pos hdc_pos).le (Real.abs_cos_le_one _)) (norm_nonneg z)
    · rw [norm_zero]; positivity
  have hg0_meas : AEStronglyMeasurable g0 (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
    have heq : g0=Set.indicator (Ioo c d) (fun s => (ω * Real.cos (ω * (s-c))) • z):=by
      ext s; simp [g0, Set.indicator]
    rw [heq]; exact ((by fun_prop : Continuous _).aestronglyMeasurable).indicator isOpen_Ioo.measurableSet
  have hg0_mem : MemLp g0 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) :=
    MemLp.of_bound hg0_meas (ω * ‖z‖) (Eventually.of_forall hg0_bd)
  have hg_mem : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) :=
    hg0_mem.ae_eq (perWrap_ae_eq g0).symm
  have hprim_eval : ∀ s ∈ Icc (0 : ℝ) (2*π),
      ∫ t in (0 : ℝ)..s, g t=if s ∈ Ioo c d then (Real.sin (ω * (s-c))) • z else 0:=by
    intro s hs
    rw [integral_of_le hs.1,
      MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) (perWrap_ae_eq g0)),
      ← integral_of_le hs.1]
    have hftc : ∀ u v : ℝ, c ≤ u → u ≤ v → v ≤ d →
        ∫ t in u..v, (ω * Real.cos (ω * (t-c))) • z =
          (Real.sin (ω * (v-c))-Real.sin (ω * (u-c))) • z:=fun u v _ _ _ => by
      rw [intervalIntegral.integral_smul_const]
      congr 1
      have hd : ∀ t ∈ uIcc u v, HasDerivAt (fun x => Real.sin (ω * (x-c))) (ω * Real.cos (ω * (t-c))) t:=fun t _ => by
        have hl : HasDerivAt (fun x : ℝ => ω * (x-c)) ω t:=by
          simpa [mul_one] using ((hasDerivAt_id t).sub_const c).const_mul ω
        exact ((Real.hasDerivAt_sin (ω * (t-c))).comp t hl).congr_deriv (mul_comm _ _)
      exact integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable u v)
    by_cases h1 : s ≤ c
    · have hnot : s ∉ Ioo c d:=fun h => not_lt_of_ge h1 h.1
      simp only [hnot, ↓reduceIte]
      rw [integral_of_le hs.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have : ∫ t in Ioo 0 s, g0 t = ∫ _ in Ioo 0 s, (0 : EuclideanSpace ℝ (Fin m)) :=
        setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
          dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.2, h.1, h1])]
      rw [this, MeasureTheory.integral_zero]
    · push_neg at h1
      by_cases h2 : s < d
      · have hin : s ∈ Ioo c d:=⟨h1, h2⟩
        simp only [hin, ↓reduceIte]
        rw [← integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc0).mpr (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Ioc_subset_Ioc le_rfl (hcd.le.trans hd2))))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1.le).mpr (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Ioc_subset_Ioc hc0 (h2.le.trans hd2))))]
        have hL : ∫ t in (0 : ℝ)..c, g0 t=0:=by
          rw [integral_of_le hc0, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo 0 c, g0 t = ∫ _ in Ioo 0 c, (0 : EuclideanSpace ℝ (Fin m)) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.2, h.1])]
          rw [this, MeasureTheory.integral_zero]
        have hR : ∫ t in c..s, g0 t = ∫ t in c..s, (ω * Real.cos (ω * (t-c))) • z:=by
          rw [integral_of_le h1.le, integral_of_le h1.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
            dsimp only [g0]; rw [if_pos ⟨ht.1, ht.2.trans h2⟩]
        rw [hL, zero_add, hR, hftc c s le_rfl h1.le h2.le]; simp
      · push_neg at h2
        have hnot : s ∉ Ioo c d:=fun h => not_lt_of_ge h2 h.2
        simp only [hnot, ↓reduceIte]
        have hi : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 2*π → IntervalIntegrable g0 volume u v:=fun u v hu huv hv =>
          (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Ioc_subset_Ioc hu hv))
        rw [← integral_add_adjacent_intervals (hi 0 c le_rfl hc0 (hcd.le.trans hd2)) (hi c s hc0 (hcd.le.trans h2) hs.2),
            ← integral_add_adjacent_intervals (hi c d hc0 hcd.le hd2) (hi d s (hc0.trans hcd.le) h2 hs.2)]
        have hL : ∫ t in (0 : ℝ)..c, g0 t=0:=by
          rw [integral_of_le hc0, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo 0 c, g0 t = ∫ _ in Ioo 0 c, (0 : EuclideanSpace ℝ (Fin m)) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.2, h.1])]
          rw [this, MeasureTheory.integral_zero]
        have hM : ∫ t in c..d, g0 t=0:=by
          rw [integral_of_le hcd.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo c d, g0 t = ∫ t in Ioo c d, (ω * Real.cos (ω * (t-c))) • z :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by dsimp only [g0]; rw [if_pos ht]
          rw [this, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hcd.le,
            hftc c d le_rfl hcd.le le_rfl]
          have hωd : ω * (d-c)=π:=div_mul_cancel₀ π hdc_pos.ne'
          simp [hωd]
        have hR : ∫ t in d..s, g0 t=0:=by
          rw [integral_of_le h2, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo d s, g0 t = ∫ _ in Ioo d s, (0 : EuclideanSpace ℝ (Fin m)) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.1, h.2])]
          rw [this, MeasureTheory.integral_zero]
        rw [hL, hM, hR, add_zero, add_zero]
  let v : H1Per m :=
    { ψ₀:=0
      g:=g
      hg_per:=perWrap_periodic g0
      hg_mem:=hg_mem
      hmean:=by simpa [show ¬ (2*π) ∈ Ioo c d from fun h => not_lt_of_ge hd2 h.2] using
        hprim_eval (2*π) ⟨Real.two_pi_pos.le, le_rfl⟩ }
  refine ⟨v, fun s hs hnot => ?_, fun s hs => ?_⟩
  · change 0 + ∫ t in (0 : ℝ)..s, g t=0; rw [zero_add, hprim_eval s hs, if_neg hnot]
  · change 0 + ∫ t in (0 : ℝ)..s, g t=_
    rw [zero_add, hprim_eval s ⟨hc0.trans hs.1.le, hs.2.le.trans hd2⟩, if_pos hs]
    congr 2; dsimp only [ω]; ring
lemma dSign_integral_surj {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL_pos : 0 < L) (hL_le : L ≤ 2*π)
    (ψs : H1Per m) (hnz : ∀ s ∈ Ioo 0 L, ψs.eval s ≠ 0)
    (hmean : ∫ s in (0 : ℝ)..L, H1Per.signVec (ψs.eval s)=0) :
    ∃ (w : Fin m → H1Per m) (c d : ℝ),
      0 < c ∧ c < d ∧ d < L ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → (w i).eval s=0) ∧
      (∀ i, ∫ s in c..d, dSign (ψs.eval s) ((w i).eval s)=EuclideanSpace.single i (1 : ℝ)):=by
  let S : Set (EuclideanSpace ℝ (Fin m)) :=
    {y | ∃ (c d : ℝ) (v : H1Per m), 0 < c ∧ c < d ∧ d < L ∧
      (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) ∧
      ∫ s in c..d, dSign (ψs.eval s) (v.eval s)=y}
  let spanS : Submodule ℝ (EuclideanSpace ℝ (Fin m)):=Submodule.span ℝ S
  have htop : spanS = ⊤:=by
    by_contra hne_top
    have horth_ne : ∃ η : EuclideanSpace ℝ (Fin m), η ≠ 0 ∧ ∀ y ∈ spanS, inner ℝ η y=0:=by
      have hne_c : spanSᗮ ≠ ⊥:=by
        intro hbot
        exact hne_top (by rw [← Submodule.orthogonal_orthogonal spanS, hbot, Submodule.bot_orthogonal_eq_top])
      obtain ⟨η, hη_mem, hη_ne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne_c
      exact ⟨η, hη_ne, fun y hy => by rw [real_inner_comm]; exact hη_mem y hy⟩
    obtain ⟨η, hη_ne, hη_orth⟩:=horth_ne
    have hpar : ∀ s ∈ Ioo 0 L, forceTerm η (ψs.eval s)=0:=by
      intro s hs
      by_contra hfnz
      have hft_pos : 0 < ‖forceTerm η (ψs.eval s)‖ ^ 2:=sq_pos_of_pos (norm_pos_iff.mpr hfnz)
      have hft_cont : ContinuousAt (fun t => inner ℝ (forceTerm η (ψs.eval t)) (forceTerm η (ψs.eval s))) s:=by
        have hne_s:=hnz s hs
        have hn : ContinuousAt (fun t => ‖ψs.eval t‖) s:=ψs.eval_continuous.norm.continuousAt
        have hsgn : ContinuousAt (fun t => H1Per.signVec (ψs.eval t)) s:=by
          refine ((hn.inv₀ (norm_ne_zero_iff.mpr hne_s)).smul ψs.eval_continuous.continuousAt).congr ?_
          exact (ψs.eval_continuous.continuousAt.eventually_ne hne_s).mono fun t ht => (H1Per.signVec_of_ne_zero ht).symm
        have hft : ContinuousAt (fun t => forceTerm η (ψs.eval t)) s:=by
          have hc_sc : ContinuousAt (fun t => inner ℝ (H1Per.signVec (ψs.eval t)) η) s:=hsgn.inner continuousAt_const
          exact (hn.inv₀ (norm_ne_zero_iff.mpr hne_s)).smul (continuousAt_const.sub (hc_sc.smul hsgn))
        exact hft.inner continuousAt_const
      have hpos_val : 0 < inner ℝ (forceTerm η (ψs.eval s)) (forceTerm η (ψs.eval s)):=by
        rwa [real_inner_self_eq_norm_sq]
      obtain ⟨δ, hδ_pos, hδ⟩:=Metric.continuousAt_iff.mp hft_cont _ hpos_val
      set r:=min δ (min (s/2) ((L-s)/2))
      have hr_pos : 0 < r:=lt_min hδ_pos (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
      have hc_pos : 0 < s-r:=by linarith [min_le_right δ (min (s/2) ((L-s)/2)), min_le_left (s/2) ((L-s)/2)]
      have hd_lt : s+r < L:=by linarith [min_le_right δ (min (s/2) ((L-s)/2)), min_le_right (s/2) ((L-s)/2)]
      obtain ⟨v, hv_supp, hv_eq⟩:=exists_bump_H1Per hc_pos.le (by linarith : s-r < s+r) (hd_lt.le.trans hL_le)
        (forceTerm η (ψs.eval s))
      have hy_mem : (∫ t in (s-r)..(s+r), dSign (ψs.eval t) (v.eval t)) ∈ spanS :=
        Submodule.subset_span ⟨s-r, s+r, v, hc_pos, by linarith, hd_lt, hv_supp, rfl⟩
      have horth0:=hη_orth _ hy_mem
      have hcont_ds : ContinuousOn (fun t => dSign (ψs.eval t) (v.eval t)) (Icc (s-r) (s+r)) :=
        fun t ht => (continuousAt_dSign ψs.eval_continuous.continuousAt v.eval_continuous.continuousAt
          (hnz t ⟨lt_of_lt_of_le hc_pos ht.1, lt_of_le_of_lt ht.2 hd_lt⟩)).continuousWithinAt
      have hclm:=(innerSL ℝ η).intervalIntegral_comp_comm
        (hcont_ds.intervalIntegrable_of_Icc (μ:=volume) (by linarith))
      have hint_pos : 0 < ∫ t in (s-r)..(s+r), inner ℝ η (dSign (ψs.eval t) (v.eval t)):=by
        have hcont_in : ContinuousOn (fun t => inner ℝ η (dSign (ψs.eval t) (v.eval t))) (Icc (s-r) (s+r)) :=
          continuousOn_const.inner hcont_ds
        have hnn : ∀ t ∈ Icc (s-r) (s+r), 0 ≤ inner ℝ η (dSign (ψs.eval t) (v.eval t)):=fun t ht => by
          rcases ht.1.eq_or_lt with hL | hL
          · rw [← hL, hv_supp (s-r) ⟨hc_pos.le, by linarith [hd_lt, hL_le]⟩ (by simp)]
            simp [dSign]
          rcases ht.2.eq_or_lt with hR | hR
          · rw [hR, hv_supp (s+r) ⟨by linarith [hc_pos], hd_lt.le.trans hL_le⟩ (by simp)]
            simp [dSign]
          · rw [dSign_self_adjoint, hv_eq t ⟨hL, hR⟩, real_inner_smul_right]
            have hsin_nn : 0 ≤ Real.sin (π*(t-(s-r))/(s+r-(s-r))) :=
              Real.sin_nonneg_of_nonneg_of_le_pi
                (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith [hL])) (by linarith))
                (by rw [div_le_iff₀ (by linarith)]; nlinarith [hR, Real.pi_pos])
            have hdt : dist t s < δ:=by
              rw [Real.dist_eq, abs_lt]
              have hr_le : r ≤ δ:=min_le_left _ _
              exact ⟨by linarith, by linarith⟩
            have:=hδ hdt; rw [Real.dist_eq] at this
            exact mul_nonneg hsin_nn (by linarith [(abs_lt.mp this).1])
        have hpos_s : 0 < inner ℝ η (dSign (ψs.eval s) (v.eval s)):=by
          rw [dSign_self_adjoint, hv_eq s ⟨by linarith, by linarith⟩, real_inner_smul_right]
          have harg : π*(s-(s-r))/(s+r-(s-r))=π/2:=by
            field_simp [hr_pos.ne']; ring
          rw [harg, Real.sin_pi_div_two, one_mul]; exact hpos_val
        have hge_half:=hcont_in.continuousAt (Icc_mem_nhds (sub_lt_self s hr_pos) (lt_add_of_pos_right s hr_pos))
        obtain ⟨ρ, hρ_pos, hρ⟩:=Metric.continuousAt_iff.mp hge_half (inner ℝ η (dSign (ψs.eval s) (v.eval s))/2) (by linarith)
        set ρ':=min (ρ / 2) (r/2)
        have hρ'_pos : 0 < ρ':=lt_min (by linarith only [hρ_pos]) (by linarith only [hr_pos])
        have hρ'_le_ρ : ρ' ≤ ρ / 2:=min_le_left _ _
        have hρ'_le_r : ρ' ≤ r/2:=min_le_right _ _
        have hρ'_lt_r : ρ' < r:=by linarith only [hρ'_le_r, hr_pos]
        have hsub_i : Icc (s - ρ') (s + ρ') ⊆ Icc (s-r) (s+r) :=
          Icc_subset_Icc (by linarith only [hρ'_lt_r]) (by linarith only [hρ'_lt_r])
        have hmid_lb : ∀ t ∈ Icc (s - ρ') (s + ρ'),
            inner ℝ η (dSign (ψs.eval s) (v.eval s))/2 ≤ inner ℝ η (dSign (ψs.eval t) (v.eval t)):=fun t ht => by
          have hdist : dist t s ≤ ρ':=by
            rw [Real.dist_eq, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hd:=hρ (lt_of_le_of_lt hdist (by linarith only [hρ'_le_ρ, hρ_pos]))
          rw [Real.dist_eq, abs_lt] at hd; linarith
        have hlo_int : ∫ _ in (s - ρ')..(s + ρ'), inner ℝ η (dSign (ψs.eval s) (v.eval s))/2 ≤
            ∫ t in (s - ρ')..(s + ρ'), inner ℝ η (dSign (ψs.eval t) (v.eval t)) :=
          intervalIntegral.integral_mono_on (by linarith only [hρ'_pos]) intervalIntegrable_const
            ((hcont_in.mono hsub_i).intervalIntegrable_of_Icc (by linarith only [hρ'_pos])) hmid_lb
        have hsplit1:=integral_add_adjacent_intervals (a:=s-r) (b:=s - ρ') (c:=s+r)
          ((hcont_in.mono (Icc_subset_Icc_right (by linarith only [hρ'_pos, hρ'_lt_r]))).intervalIntegrable_of_Icc (by linarith only [hρ'_lt_r]))
          ((hcont_in.mono (Icc_subset_Icc_left (by linarith only [hρ'_lt_r]))).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_pos, hr_pos]))
        have hsplit2:=integral_add_adjacent_intervals (a:=s - ρ') (b:=s + ρ') (c:=s+r)
          ((hcont_in.mono hsub_i).intervalIntegrable_of_Icc (by linarith only [hρ'_pos]))
          ((hcont_in.mono (Icc_subset_Icc_left (by linarith only [hρ'_pos, hρ'_lt_r]))).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_lt_r]))
        have hnnL : 0 ≤ ∫ t in (s-r)..(s - ρ'), inner ℝ η (dSign (ψs.eval t) (v.eval t)) :=
          intervalIntegral.integral_nonneg (by linarith only [hρ'_lt_r]) fun t ht =>
            hnn t ⟨ht.1, ht.2.trans (by linarith only [hρ'_pos, hr_pos])⟩
        have hnnR : 0 ≤ ∫ t in (s + ρ')..(s+r), inner ℝ η (dSign (ψs.eval t) (v.eval t)) :=
          intervalIntegral.integral_nonneg (by linarith only [hρ'_lt_r]) fun t ht =>
            hnn t ⟨le_trans (by linarith only [hρ'_pos, hr_pos]) ht.1, ht.2⟩
        rw [intervalIntegral.integral_const, smul_eq_mul] at hlo_int
        linarith [mul_pos (by linarith : (0 : ℝ) < (s + ρ')-(s - ρ')) (by linarith : 0 < inner ℝ η (dSign (ψs.eval s) (v.eval s))/2)]
      have : ∫ t in (s-r)..(s+r), inner ℝ η (dSign (ψs.eval t) (v.eval t))=0:=by
        simpa [innerSL_apply_apply, horth0] using hclm
      linarith
    let e : EuclideanSpace ℝ (Fin m):=H1Per.signVec η
    have hcoeff : ∀ s ∈ Ioo 0 L, H1Per.signVec (ψs.eval s)=(inner ℝ e (H1Per.signVec (ψs.eval s))) • e ∧
        |inner ℝ e (H1Per.signVec (ψs.eval s))| = 1:=fun s hs => by
      have hne_s:=hnz s hs
      have hf0:=hpar s hs
      dsimp only [forceTerm] at hf0
      have hsub0 : η - inner ℝ (H1Per.signVec (ψs.eval s)) η • H1Per.signVec (ψs.eval s)=0 :=
        (smul_eq_zero.mp hf0).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hne_s))
      have hη_eq : η = inner ℝ (H1Per.signVec (ψs.eval s)) η • H1Per.signVec (ψs.eval s):=sub_eq_zero.mp hsub0
      set α:=inner ℝ (H1Per.signVec (ψs.eval s)) η
      have hα_ne : α ≠ 0:=fun h => hη_ne (by simpa [h] using hη_eq)
      have hsn : ‖H1Per.signVec (ψs.eval s)‖=1:=by
        rw [H1Per.signVec_of_ne_zero hne_s, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne_s)]
      have he_eq : e=(α / |α|) • H1Per.signVec (ψs.eval s):=by
        dsimp only [e]; rw [H1Per.signVec_of_ne_zero hη_ne, hη_eq, norm_smul, Real.norm_eq_abs, hsn, mul_one, smul_smul]
        congr 1; ring
      have hin : inner ℝ e (H1Per.signVec (ψs.eval s)) = α / |α|:=by
        rw [he_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, hsn]; ring
      have habs : abs (α / |α|)=1:=by rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr hα_ne)]
      refine ⟨?_, by rwa [hin]⟩
      rw [hin, he_eq, smul_smul, show (α / |α|)*(α / |α|)=1 by
        have:=congrArg (· ^ 2) habs; simpa [sq, sq_abs] using this, one_smul]
    let sc : ℝ → ℝ:=fun s => inner ℝ e (H1Per.signVec (ψs.eval s))
    have hsc_cont : ContinuousOn sc (Ioo 0 L):=fun s hs => by
      have hne_s:=hnz s hs
      have hn : ContinuousAt (fun t => ‖ψs.eval t‖) s:=ψs.eval_continuous.norm.continuousAt
      have hsgn : ContinuousAt (fun t => H1Per.signVec (ψs.eval t)) s:=by
        refine ((hn.inv₀ (norm_ne_zero_iff.mpr hne_s)).smul ψs.eval_continuous.continuousAt).congr ?_
        exact (ψs.eval_continuous.continuousAt.eventually_ne hne_s).mono fun t ht => (H1Per.signVec_of_ne_zero ht).symm
      exact (continuousAt_const.inner hsgn).continuousWithinAt
    have hsc_pm : ∀ s ∈ Ioo 0 L, sc s=1 ∨ sc s = -1:=fun s hs => abs_eq one_pos.le |>.mp (hcoeff s hs).2
    have hconst : ∀ s ∈ Ioo 0 L, sc s=sc (L/2):=by
      have hmid : L/2 ∈ Ioo 0 L:=⟨by linarith, by linarith⟩
      intro s hs
      have hno0 : ∀ t ∈ Ioo 0 L, sc t ≠ 0:=fun t ht hz => by
        rcases hsc_pm t ht with h | h <;> linarith
      by_contra hne_sc
      have hord : (sc s < 0 ∧ 0 < sc (L/2)) ∨ (sc (L/2) < 0 ∧ 0 < sc s):=by
        rcases hsc_pm s hs with h1 | h1 <;> rcases hsc_pm (L/2) hmid with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_sc
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact absurd (h1.trans h2.symm) hne_sc
      have hsub : Icc (min s (L/2)) (max s (L/2)) ⊆ Ioo 0 L :=
        fun x hx => ⟨lt_of_lt_of_le (lt_min hs.1 hmid.1) hx.1, lt_of_le_of_lt hx.2 (max_lt hs.2 hmid.2)⟩
      have hconn:=isPreconnected_Icc.image sc (hsc_cont.mono hsub)
      have hs_mem : sc s ∈ sc '' Icc (min s (L/2)) (max s (L/2)) :=
        ⟨s, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
      have hm_mem : sc (L/2) ∈ sc '' Icc (min s (L/2)) (max s (L/2)) :=
        ⟨L/2, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
      have h0_mem : (0 : ℝ) ∈ sc '' Icc (min s (L/2)) (max s (L/2)):=by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hconn.Icc_subset hs_mem hm_mem ⟨h1.le, h2.le⟩
        · exact hconn.Icc_subset hm_mem hs_mem ⟨h1.le, h2.le⟩
      obtain ⟨t, ht, htz⟩:=h0_mem
      exact hno0 t (hsub ht) htz
    have hval : ∫ s in (0 : ℝ)..L, H1Per.signVec (ψs.eval s)=(L*sc (L/2)) • e:=by
      rw [integral_of_le hL_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have : ∫ s in Ioo 0 L, H1Per.signVec (ψs.eval s) = ∫ _ in Ioo 0 L, (sc (L/2)) • e :=
        setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
          rw [(hcoeff s hs).1]; change sc s • e=_; rw [hconst s hs]
      rw [this, setIntegral_const, Real.volume_real_Ioo_of_le hL_pos.le, sub_zero, smul_smul]
    rw [hmean] at hval
    have hn_val:=congrArg norm hval.symm
    have he_n : ‖e‖=1:=by
      rw [show e=‖η‖⁻¹ • η from H1Per.signVec_of_ne_zero hη_ne, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη_ne)]
    rw [norm_zero, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hL_pos,
      (hcoeff (L/2) ⟨by linarith, by linarith⟩).2, mul_one, he_n, mul_one] at hn_val
    linarith
  have hmem_e : ∀ i : Fin m, ∃ (F : Finset (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m) → ℝ),
      (∀ y ∈ F, y ∈ S) ∧ ∑ y ∈ F, a y • y=EuclideanSpace.single i (1 : ℝ):=by
    intro i
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ Submodule.span ℝ S:=by
      change EuclideanSpace.single i (1 : ℝ) ∈ spanS; rw [htop]; trivial
    classical
    rw [Finsupp.mem_span_iff_linearCombination] at hmem
    obtain ⟨l, hl_eq⟩:=hmem
    refine ⟨l.support.image Subtype.val, fun y => if h : y ∈ S then l ⟨y, h⟩ else 0, ?_, ?_⟩
    · intro y hy; obtain ⟨z, _, rfl⟩:=Finset.mem_image.mp hy; exact z.2
    · rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
      rw [← hl_eq, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only; rw [dif_pos z.2]
  choose Fi ai hFi_mem hFi_sum using hmem_e
  let Fall : Finset (EuclideanSpace ℝ (Fin m)):=Finset.univ.biUnion Fi
  have hS_wit : ∀ y : EuclideanSpace ℝ (Fin m), y ∈ Fall →
      ∃ (cy dy : ℝ) (vy : H1Per m), 0 < cy ∧ cy < dy ∧ dy < L ∧
        (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo cy dy → vy.eval s=0) ∧
        ∫ s in cy..dy, dSign (ψs.eval s) (vy.eval s)=y:=by
    intro y hy
    obtain ⟨i, _, hi⟩:=Finset.mem_biUnion.mp hy
    exact hFi_mem i y hi
  choose cy dy vy hcy_pos hcd_y hdy_lt hvy_supp hvy_int using hS_wit
  have hm_ne : Nonempty (Fin m):=⟨⟨0, hm⟩⟩
  have hFall_ne : Fall.Nonempty:=by
    obtain ⟨i0⟩:=hm_ne
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hF0 : Fi i0 = ∅:=Finset.subset_empty.mp (by rw [← hempty]; exact Finset.subset_biUnion_of_mem Fi (Finset.mem_univ i0))
    have hbad:=hFi_sum i0; rw [hF0, Finset.sum_empty] at hbad
    have:=congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i0) hbad
    simp [EuclideanSpace.single_apply] at this
  set c : ℝ:=Fall.inf' hFall_ne (fun y => if h : y ∈ Fall then cy y h else L/2)
  set d : ℝ:=Fall.sup' hFall_ne (fun y => if h : y ∈ Fall then dy y h else L/2)
  have hc_pos : 0 < c:=by
    obtain ⟨y, hy, heq⟩:=Finset.exists_mem_eq_inf' hFall_ne (fun y => if h : y ∈ Fall then cy y h else L/2)
    change 0 < Fall.inf' _ _; rw [heq, dif_pos hy]; exact hcy_pos y hy
  have hd_lt : d < L:=by
    obtain ⟨y, hy, heq⟩:=Finset.exists_mem_eq_sup' hFall_ne (fun y => if h : y ∈ Fall then dy y h else L/2)
    change Fall.sup' _ _ < L; rw [heq, dif_pos hy]; exact hdy_lt y hy
  have hcd : c < d:=by
    obtain ⟨y, hy⟩:=hFall_ne
    have h1 : c ≤ cy y hy:=by
      have:=Finset.inf'_le (f:=fun y => if h : y ∈ Fall then cy y h else L/2) hy; simpa [hy] using this
    have h2 : dy y hy ≤ d:=by
      have:=Finset.le_sup' (f:=fun y => if h : y ∈ Fall then dy y h else L/2) hy; simpa [hy] using this
    linarith [hcd_y y hy]
  let mkSum : Finset (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m) → ℝ) → H1Per m :=
    fun F a =>
      { ψ₀:=∑ y ∈ F, if h : y ∈ Fall then a y • (vy y h).ψ₀ else 0
        g:=fun s => ∑ y ∈ F, if h : y ∈ Fall then a y • (vy y h).g s else 0
        hg_per:=fun s => Finset.sum_congr rfl fun y _ => by split_ifs with h <;> [simp [(vy y h).hg_per s]; rfl]
        hg_mem:=memLp_finset_sum F fun y _ => by
          split_ifs with h
          · exact (vy y h).hg_mem.const_smul (a y)
          · exact memLp_const 0
        hmean:=by
          rw [intervalIntegral.integral_finset_sum fun y _ => by
            split_ifs with h
            · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
                (((vy y h).hg_int_Ioc).smul (a y))
            · exact intervalIntegrable_const]
          exact Finset.sum_eq_zero fun y _ => by
            split_ifs with h
            · rw [intervalIntegral.integral_smul, (vy y h).hmean, smul_zero]
            · exact intervalIntegral.integral_zero }
  let w : Fin m → H1Per m:=fun i => mkSum (Fi i) (ai i)
  have hw_eval : ∀ i s, (w i).eval s = ∑ y ∈ Fi i, if h : y ∈ Fall then ai i y • (vy y h).eval s else 0:=by
    intro i s
    change (∑ y ∈ Fi i, _) + ∫ t in (0 : ℝ)..s, (∑ y ∈ Fi i, _)=_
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
    have hyF : y ∈ Fall:=Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy⟩
    rw [dif_pos hyF]
    have h1 : c ≤ cy y hyF:=by
      have:=Finset.inf'_le (f:=fun y => if h : y ∈ Fall then cy y h else L/2) hyF; simpa [hyF] using this
    have h2 : dy y hyF ≤ d:=by
      have:=Finset.le_sup' (f:=fun y => if h : y ∈ Fall then dy y h else L/2) hyF; simpa [hyF] using this
    rw [hvy_supp y hyF s hs (fun hin => hnot ⟨lt_of_le_of_lt h1 hin.1, lt_of_lt_of_le hin.2 h2⟩), smul_zero]
  · intro i
    have hlin : ∀ s, dSign (ψs.eval s) ((w i).eval s) =
        ∑ y ∈ Fi i, if h : y ∈ Fall then ai i y • dSign (ψs.eval s) ((vy y h).eval s) else 0:=fun s => by
      rw [hw_eval]
      have hd_add : ∀ (F : Finset (EuclideanSpace ℝ (Fin m))) (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
          dSign (ψs.eval s) (∑ y ∈ F, f y) = ∑ y ∈ F, dSign (ψs.eval s) (f y):=by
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
    have hyF : y ∈ Fall:=Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy⟩
    simp only [dif_pos hyF]; rw [intervalIntegral.integral_smul]
    congr 1
    have h1 : c ≤ cy y hyF:=by
      have:=Finset.inf'_le (f:=fun y => if h : y ∈ Fall then cy y h else L/2) hyF; simpa [hyF] using this
    have h2 : dy y hyF ≤ d:=by
      have:=Finset.le_sup' (f:=fun y => if h : y ∈ Fall then dy y h else L/2) hyF; simpa [hyF] using this
    refine Eq.trans ?_ (hvy_int y hyF)
    have hi : ∀ u v, c ≤ u → u ≤ v → v ≤ d →
        IntervalIntegrable (fun s => dSign (ψs.eval s) ((vy y hyF).eval s)) volume u v:=fun u v hu huv hv =>
      ((hds_cont y hyF).mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
    rw [← integral_add_adjacent_intervals (hi c (cy y hyF) le_rfl h1 ((hcd_y y hyF).le.trans h2))
          (hi (cy y hyF) d h1 ((hcd_y y hyF).le.trans h2) le_rfl),
        ← integral_add_adjacent_intervals (hi (cy y hyF) (dy y hyF) h1 (hcd_y y hyF).le h2)
          (hi (dy y hyF) d (h1.trans (hcd_y y hyF).le) h2 le_rfl)]
    have hL0 : ∫ s in c..cy y hyF, dSign (ψs.eval s) ((vy y hyF).eval s)=0:=by
      have : ∫ s in c..cy y hyF, dSign (ψs.eval s) ((vy y hyF).eval s) = ∫ _ in c..cy y hyF, (0 : EuclideanSpace ℝ (Fin m)) :=
        integral_congr fun s hs => by
          rw [uIcc_of_le h1] at hs
          rw [hvy_supp y hyF s ⟨hc_pos.le.trans hs.1, (hs.2.trans ((hcd_y y hyF).le.trans (hdy_lt y hyF).le)).trans hL_le⟩
            (fun h => not_lt_of_ge hs.2 h.1)]; simp [dSign]
      rw [this, intervalIntegral.integral_zero]
    have hR0 : ∫ s in dy y hyF..d, dSign (ψs.eval s) ((vy y hyF).eval s)=0:=by
      have : ∫ s in dy y hyF..d, dSign (ψs.eval s) ((vy y hyF).eval s) = ∫ _ in dy y hyF..d, (0 : EuclideanSpace ℝ (Fin m)) :=
        integral_congr fun s hs => by
          rw [uIcc_of_le h2] at hs
          rw [hvy_supp y hyF s ⟨(hc_pos.le.trans (h1.trans (hcd_y y hyF).le)).trans hs.1, (hs.2.trans hd_lt.le).trans hL_le⟩
            (fun h => not_lt_of_ge hs.1 h.2)]; simp [dSign]
      rw [this, intervalIntegral.integral_zero]
    rw [hL0, hR0, zero_add, add_zero]
end LagrangeMult
section MultiplierRegularity
set_option maxHeartbeats 800000 in
lemma banach_multiplier_step {m : ℕ} {c d : ℝ} (hc0 : 0 ≤ c) (hcd : c < d) (hd2 : d ≤ 2*π)
    {ψs : H1Per m} (hadm : ψs.Admissible)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    (hnz : ∀ s ∈ Icc c d, ψs.eval s ≠ 0)
    (w : Fin m → H1Per m)
    (hw_supp : ∀ i, ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → (w i).eval s=0)
    (hw_int : ∀ i, ∫ s in c..d, dSign (ψs.eval s) ((w i).eval s)=EuclideanSpace.single i (1 : ℝ))
    (v₀ : H1Per m)
    (hv₀_supp : ∀ s ∈ Ioo (0 : ℝ) (2*π), s ∉ Ioo c d → v₀.eval s=0) :
    let lam:=ψs.energy
    let L2:=fun v : H1Per m =>
      (∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s)) -
      lam*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s))
    let μ : EuclideanSpace ℝ (Fin m):=∑ i : Fin m, L2 (w i) • EuclideanSpace.single i (1 : ℝ)
    L2 v₀=inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v₀.eval s)):=by
  intro lam L2 μ
  have h2pi:=Real.two_pi_pos
  have hdc_pos : 0 < d-c:=sub_pos.mpr hcd
  obtain ⟨tm, htm, htm_min⟩:=isCompact_Icc.exists_isMinOn ⟨c, le_rfl, hcd.le⟩ ψs.eval_continuous.norm.continuousOn
  set r : ℝ:=‖ψs.eval tm‖
  have hr_pos : 0 < r:=norm_pos_iff.mpr (hnz tm htm)
  have hr_lb : ∀ s ∈ Icc c d, r ≤ ‖ψs.eval s‖:=fun s hs => htm_min hs
  obtain ⟨M0, hM0⟩:=isCompact_Icc.exists_bound_of_continuousOn v₀.eval_continuous.continuousOn
  have hMi_ex : ∀ i : Fin m, ∃ Mi : ℝ, ∀ s ∈ Icc c d, ‖(w i).eval s‖ ≤ Mi:=fun i =>
    isCompact_Icc.exists_bound_of_continuousOn (w i).eval_continuous.continuousOn
  choose Mi hMi using hMi_ex
  set M : ℝ:=max (max M0 0) (∑ i : Fin m, max (Mi i) 0)+1
  have hM_pos : 0 < M:=by
    have : 0 ≤ ∑ i : Fin m, max (Mi i) 0:=Finset.sum_nonneg fun i _ => le_max_right _ _
    dsimp only [M]; linarith [le_max_right M0 0, le_max_left (max M0 0) (∑ i : Fin m, max (Mi i) 0)]
  have hv0_bd : ∀ s ∈ Icc c d, ‖v₀.eval s‖ ≤ M:=fun s hs => by
    have h1:=(hM0 s hs).trans (le_max_left M0 0)
    exact h1.trans ((le_max_left _ _).trans (by linarith))
  have hsum_w_bd : ∀ (α : EuclideanSpace ℝ (Fin m)) (s : ℝ), s ∈ Icc c d →
      ‖∑ i : Fin m, α i • (w i).eval s‖ ≤ M*‖α‖:=fun α s hs => by
    calc ‖∑ i : Fin m, α i • (w i).eval s‖
        ≤ ∑ i : Fin m, |α i| * ‖(w i).eval s‖:=(norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ => by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ∑ i : Fin m, ‖α‖*max (Mi i) 0:=Finset.sum_le_sum fun i _ =>
            mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le α i)
              ((hMi i s hs).trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg _)
      _=(∑ i : Fin m, max (Mi i) 0)*‖α‖:=by rw [← Finset.mul_sum, mul_comm]
      _ ≤ M*‖α‖:=mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by linarith)) (norm_nonneg _)
  let mkPert : ℝ → EuclideanSpace ℝ (Fin m) → H1Per m:=fun t α =>
    { ψ₀:=ψs.ψ₀+t • v₀.ψ₀ + ∑ i : Fin m, α i • (w i).ψ₀
      g:=fun s => ψs.g s+t • v₀.g s + ∑ i : Fin m, α i • (w i).g s
      hg_per:=fun s => by simp [ψs.hg_per s, v₀.hg_per s, fun i => (w i).hg_per s]
      hg_mem:=(ψs.hg_mem.add (v₀.hg_mem.const_smul t)).add
        (memLp_finset_sum Finset.univ fun i _ => (w i).hg_mem.const_smul (α i))
      hmean:=by
        have hi1 : IntervalIntegrable ψs.g volume 0 (2*π) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ψs.hg_int_Ioc
        have hi2 : IntervalIntegrable (fun x => t • v₀.g x) volume 0 (2*π) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (v₀.hg_int_Ioc.smul t)
        have hi12 : IntervalIntegrable (fun x => ψs.g x+t • v₀.g x) volume 0 (2*π):=hi1.add hi2
        have hi_sum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
            IntervalIntegrable (fun s => α i • (w i).g s) volume 0 (2*π):=fun i _ =>
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((w i).hg_int_Ioc.smul (α i))
        have hi3 : IntervalIntegrable (fun s => ∑ i : Fin m, α i • (w i).g s) volume 0 (2*π) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
            (integrable_finset_sum Finset.univ fun i _ => (w i).hg_int_Ioc.smul (α i))
        change ∫ x in (0 : ℝ)..2*π, ((ψs.g x+t • v₀.g x) + ∑ i : Fin m, α i • (w i).g x)=0
        rw [intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
          ψs.hmean, intervalIntegral.integral_smul, v₀.hmean, smul_zero, add_zero, zero_add,
          intervalIntegral.integral_finset_sum hi_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [intervalIntegral.integral_smul, (w i).hmean, smul_zero] }
  have hpert_eval : ∀ t α s, (mkPert t α).eval s =
      ψs.eval s+t • v₀.eval s + ∑ i : Fin m, α i • (w i).eval s:=by
    intro t α s
    change (ψs.ψ₀+t • v₀.ψ₀ + ∑ i, α i • (w i).ψ₀) +
      ∫ x in (0 : ℝ)..s, ((ψs.g x+t • v₀.g x) + ∑ i, α i • (w i).g x)=_
    have hi1 : IntervalIntegrable ψs.g volume 0 s:=ψs.hg_int_any 0 s
    have hi2 : IntervalIntegrable (fun x => t • v₀.g x) volume 0 s:=(v₀.hg_int_any 0 s).smul t
    have hi12 : IntervalIntegrable (fun x => ψs.g x+t • v₀.g x) volume 0 s:=hi1.add hi2
    have hi_sum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        IntervalIntegrable (fun x => α i • (w i).g x) volume 0 s:=fun i _ => ((w i).hg_int_any 0 s).smul (α i)
    have hi3 : IntervalIntegrable (fun x => ∑ i : Fin m, α i • (w i).g x) volume 0 s:=by
      have h:=IntervalIntegrable.sum Finset.univ (f:=fun i x => α i • (w i).g x) hi_sum
      have hfn : (∑ i : Fin m, fun x => α i • (w i).g x)=fun x => ∑ i : Fin m, α i • (w i).g x:=by
        funext x; simp
      rwa [hfn] at h
    rw [intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_smul, intervalIntegral.integral_finset_sum hi_sum]
    simp_rw [intervalIntegral.integral_smul]
    simp only [H1Per.eval, smul_add, Finset.sum_add_distrib]
    abel
  let Φ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m):=fun t α =>
    ∫ s in c..d, (H1Per.signVec ((mkPert t α).eval s)-H1Per.signVec (ψs.eval s))
  set Tv₀ : EuclideanSpace ℝ (Fin m):=∫ s in c..d, dSign (ψs.eval s) (v₀.eval s)
  set K_lip : ℝ:=(d-c)*(6/(r/2) ^ 2)*(2*M)*M
  have hK_nn : 0 ≤ K_lip:=by positivity
  set rad : ℝ:=min (r/(4*M)) (1/(2*(K_lip+1)))
  have hrad_pos : 0 < rad:=lt_min (by positivity) (by positivity)
  have hpert_lb : ∀ t α, |t| ≤ rad → ‖α‖ ≤ rad → ∀ s ∈ Icc c d, r/2 ≤ ‖(mkPert t α).eval s‖:=by
    intro t α ht hα s hs
    have hpert : ‖t • v₀.eval s + ∑ i : Fin m, α i • (w i).eval s‖ ≤ r/2:=by
      have h1 : ‖t • v₀.eval s‖ ≤ rad*M:=by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul ht (hv0_bd s hs) (norm_nonneg _) hrad_pos.le
      have h2 : ‖∑ i : Fin m, α i • (w i).eval s‖ ≤ rad*M :=
        (hsum_w_bd α s hs).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hα hM_pos.le)
      have hradM : rad*M ≤ r/4:=by
        calc rad*M ≤ (r/(4*M))*M:=mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le
          _=r/4:=by field_simp [hM_pos.ne']
      exact (norm_add_le _ _).trans (by linarith)
    rw [hpert_eval, add_assoc]
    have:=norm_sub_norm_le (ψs.eval s) (-(t • v₀.eval s + ∑ i : Fin m, α i • (w i).eval s))
    rw [sub_neg_eq_add, norm_neg] at this
    linarith [hr_lb s hs]
  have hds_cont_sum : ∀ (h : H1Per m), ContinuousOn (fun s => dSign (ψs.eval s) (h.eval s)) (Icc c d) :=
    fun h s hs => (continuousAt_dSign ψs.eval_continuous.continuousAt h.eval_continuous.continuousAt (hnz s hs)).continuousWithinAt
  have hΦ_diff : ∀ t α α', |t| ≤ rad → ‖α‖ ≤ rad → ‖α'‖ ≤ rad →
      ‖(Φ t α' - Φ t α)-(α' - α)‖ ≤ (1/2)*‖α' - α‖:=by
    intro t α α' ht hα hα'
    let D : ℝ → EuclideanSpace ℝ (Fin m):=fun s => ∑ i : Fin m, (α' i - α i) • (w i).eval s
    have hD_bd : ∀ s ∈ Icc c d, ‖D s‖ ≤ M*‖α' - α‖:=fun s hs => by
      have : D s = ∑ i : Fin m, (α' - α) i • (w i).eval s:=by ext j; simp [D]
      rw [this]; exact hsum_w_bd (α' - α) s hs
    have hα_lin : ∫ s in c..d, dSign (ψs.eval s) (D s) = α' - α:=by
      have hlin : ∀ s, dSign (ψs.eval s) (D s) = ∑ i : Fin m, (α' i - α i) • dSign (ψs.eval s) ((w i).eval s):=by
        intro s
        have hadd : ∀ (F : Finset (Fin m)) (f : Fin m → EuclideanSpace ℝ (Fin m)),
            dSign (ψs.eval s) (∑ i ∈ F, f i) = ∑ i ∈ F, dSign (ψs.eval s) (f i):=by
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
          IntervalIntegrable (fun s => (α' i - α i) • dSign (ψs.eval s) ((w i).eval s)) volume c d:=fun i _ =>
        ((hds_cont_sum (w i)).const_smul (α' i - α i)).intervalIntegrable_of_Icc hcd.le
      rw [intervalIntegral.integral_finset_sum hsum_int]
      ext j
      simp_rw [intervalIntegral.integral_smul, hw_int]
      simp [Pi.single_apply]
    have hpt : ∀ s ∈ Icc c d,
        ‖(H1Per.signVec ((mkPert t α').eval s)-H1Per.signVec ((mkPert t α).eval s)) -
          dSign (ψs.eval s) (D s)‖ ≤ (6/(r/2) ^ 2)*(2*M*rad)*(M*‖α' - α‖):=by
      intro s hs
      have hseg : ∀ u ∈ Icc (0 : ℝ) 1, r/2 ≤ ‖(mkPert t (α + u • (α' - α))).eval s‖:=fun u hu => by
        have hnorm_u : ‖α + u • (α' - α)‖ ≤ rad:=by
          have : α + u • (α' - α)=(1-u) • α + u • α':=by rw [sub_smul, one_smul, smul_sub]; abel
          rw [this]
          calc ‖(1-u) • α + u • α'‖ ≤ (1-u)*‖α‖+u*‖α'‖ :=
                (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu.2), Real.norm_of_nonneg hu.1])
            _ ≤ (1-u)*rad+u*rad:=add_le_add (mul_le_mul_of_nonneg_left hα (sub_nonneg.mpr hu.2)) (mul_le_mul_of_nonneg_left hα' hu.1)
            _=rad:=by ring
        exact hpert_lb t _ ht hnorm_u s hs
      have hdiff_eq : (mkPert t α').eval s-(mkPert t α).eval s=D s:=by
        rw [hpert_eval, hpert_eval]
        have : ∑ i : Fin m, α' i • (w i).eval s - ∑ i : Fin m, α i • (w i).eval s=D s:=by
          dsimp only [D]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
        rw [← this]; abel
      have hseg_eq : ∀ u : ℝ, (mkPert t (α + u • (α' - α))).eval s=(mkPert t α).eval s+u • D s:=fun u => by
        rw [hpert_eval, hpert_eval]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib, D,
          mul_smul, Finset.smul_sum]; abel
      have hcont_u : ContinuousOn (fun u : ℝ => dSign ((mkPert t α).eval s+u • D s) (D s)) (Icc 0 1):=by
        intro u hu
        have hne_u : (mkPert t α).eval s+u • D s ≠ 0:=by
          rw [← hseg_eq u]; exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hseg u hu))
        exact (continuousAt_dSign (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
          continuousAt_const hne_u).continuousWithinAt
      have hftc : H1Per.signVec ((mkPert t α').eval s)-H1Per.signVec ((mkPert t α).eval s) =
          ∫ u in (0 : ℝ)..1, dSign ((mkPert t α).eval s+u • D s) (D s):=by
        have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun x : ℝ => H1Per.signVec ((mkPert t α).eval s+x • D s))
              (dSign ((mkPert t α).eval s+u • D s) (D s)) u:=fun u hu => by
          rw [uIcc_of_le zero_le_one] at hu
          have hne : (mkPert t α).eval s+u • D s ≠ 0:=by
            rw [← hseg_eq u]; exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hseg u hu))
          have h0 : HasDerivAt (fun x : ℝ => H1Per.signVec ((mkPert t α).eval s+u • D s+x • D s))
              (dSign ((mkPert t α).eval s+u • D s) (D s)) ((fun x : ℝ => x-u) u):=by
            simpa [sub_self] using hasDerivAt_signVec (v:=(mkPert t α).eval s+u • D s) (w:=D s) hne
          have hcomp:=HasDerivAt.scomp (𝕜:=ℝ) (h:=fun x : ℝ => x-u) u h0
            (by simpa using (hasDerivAt_id u).sub_const u)
          have heq : (fun x : ℝ => H1Per.signVec ((mkPert t α).eval s+u • D s+(x-u) • D s)) =
              fun x => H1Per.signVec ((mkPert t α).eval s+x • D s):=by
            funext x; congr 1; rw [sub_smul]; abel
          simpa [Function.comp_def, heq, one_smul] using hcomp
        have hcont_u : ContinuousOn (fun u : ℝ => dSign ((mkPert t α).eval s+u • D s) (D s)) (Icc 0 1):=by
          intro u hu
          refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
          set C:=6/(r/2) ^ 2*‖D s‖*‖D s‖+1
          refine ⟨ε / C, div_pos hε (by positivity), fun x hx hxd => ?_⟩
          have hx_lb : r/2 ≤ ‖(mkPert t α).eval s+x • D s‖:=by rw [← hseg_eq x]; exact hseg x hx
          have hu_lb : r/2 ≤ ‖(mkPert t α).eval s+u • D s‖:=by rw [← hseg_eq u]; exact hseg u hu
          have hstep:=norm_dSign_sub_le (r:=r/2) (by linarith) hx_lb hu_lb (w:=D s)
          have heq : (mkPert t α).eval s+x • D s-((mkPert t α).eval s+u • D s)=(x-u) • D s:=by
            rw [sub_smul]; abel
          rw [heq, norm_smul, Real.norm_eq_abs] at hstep
          rw [dist_eq_norm]; rw [Real.dist_eq] at hxd
          calc _ ≤ (6/(r/2) ^ 2*‖D s‖*‖D s‖) * |x-u|:=by linarith only [hstep]
            _ ≤ C * |x-u|:=mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (abs_nonneg _)
            _ < C*(ε / C):=mul_lt_mul_of_pos_left hxd (by positivity)
            _ = ε:=mul_div_cancel₀ ε (by positivity)
        have hf:=integral_eq_sub_of_hasDerivAt hd
          (hcont_u.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
        simp only [one_smul, zero_smul, add_zero] at hf
        rw [← hdiff_eq, add_sub_cancel] at *
        exact hf.symm
      rw [hftc, show dSign (ψs.eval s) (D s) = ∫ _ in (0 : ℝ)..1, dSign (ψs.eval s) (D s) by simp,
        ← intervalIntegral.integral_sub]
      · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=(6/(r/2) ^ 2)*(2*M*rad)*(M*‖α' - α‖)) fun u hu => ?_).trans (by simp)
        rw [uIoc_of_le zero_le_one] at hu
        have hu_lb : r/2 ≤ ‖(mkPert t α).eval s+u • D s‖:=by rw [← hseg_eq u]; exact hseg u ⟨hu.1.le, hu.2⟩
        have hψ_lb : r/2 ≤ ‖ψs.eval s‖:=by linarith [hr_lb s hs, hr_pos]
        have hstep:=norm_dSign_sub_le (r:=r/2) (by linarith) hu_lb hψ_lb (w:=D s)
        have hdist_u : ‖(mkPert t α).eval s+u • D s - ψs.eval s‖ ≤ 2*M*rad:=by
          rw [← hseg_eq u, hpert_eval, add_assoc, add_sub_cancel_left]
          have hnorm_u : ‖α + u • (α' - α)‖ ≤ rad:=by
            have : α + u • (α' - α)=(1-u) • α + u • α':=by rw [sub_smul, one_smul, smul_sub]; abel
            rw [this]
            exact (norm_add_le _ _).trans (by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu.2), Real.norm_of_nonneg hu.1.le]
              have ha1:=mul_le_mul_of_nonneg_left hα (sub_nonneg.mpr hu.2)
              have ha2:=mul_le_mul_of_nonneg_left hα' hu.1.le
              linarith only [ha1, ha2])
          have h1 : ‖t • v₀.eval s‖ ≤ M*rad:=by
            rw [norm_smul, Real.norm_eq_abs, mul_comm]; exact mul_le_mul (hv0_bd s hs) ht (abs_nonneg _) hM_pos.le
          have h2 : ‖∑ i : Fin m, (α + u • (α' - α)) i • (w i).eval s‖ ≤ M*rad :=
            (hsum_w_bd _ s hs).trans (mul_le_mul_of_nonneg_left hnorm_u hM_pos.le)
          exact (norm_add_le _ _).trans (by linarith)
        exact hstep.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdist_u (by positivity)) (hD_bd s hs) (norm_nonneg _) (by positivity))
      · exact (hcont_u.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      · exact intervalIntegrable_const
    have hnb : ‖(Φ t α' - Φ t α)-(α' - α)‖ ≤ K_lip*rad*‖α' - α‖:=by
      conv_lhs => rw [← hα_lin]
      have hsc_c : ∀ β, ‖β‖ ≤ rad → ContinuousOn (fun s => H1Per.signVec ((mkPert t β).eval s)-H1Per.signVec (ψs.eval s)) (Icc c d):=fun β hβ s hs => by
        have hne : (mkPert t β).eval s ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb t β ht hβ s hs))
        exact ((continuousAt_signVec (mkPert t β).eval_continuous.continuousAt hne).sub
          (continuousAt_signVec ψs.eval_continuous.continuousAt (hnz s hs))).continuousWithinAt
      have hsc_diff : ContinuousOn (fun s => H1Per.signVec ((mkPert t α').eval s)-H1Per.signVec ((mkPert t α).eval s)) (Icc c d) :=
        fun s hs =>
          ((continuousAt_signVec (mkPert t α').eval_continuous.continuousAt
              (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb t α' ht hα' s hs)))).sub
           (continuousAt_signVec (mkPert t α).eval_continuous.continuousAt
              (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb t α ht hα s hs))))).continuousWithinAt
      have hiD : ContinuousOn (fun s => dSign (ψs.eval s) (D s)) (Icc c d):=fun s hs =>
        (continuousAt_dSign ψs.eval_continuous.continuousAt
          (continuous_finset_sum Finset.univ fun i _ => (w i).eval_continuous.const_smul (α' i - α i)).continuousAt
          (hnz s hs)).continuousWithinAt
      rw [show Φ t α' - Φ t α = ∫ s in c..d, (H1Per.signVec ((mkPert t α').eval s)-H1Per.signVec ((mkPert t α).eval s)) by
        dsimp only [Φ]; rw [← intervalIntegral.integral_sub ((hsc_c α' hα').intervalIntegrable_of_Icc hcd.le)
          ((hsc_c α hα).intervalIntegrable_of_Icc hcd.le)]
        exact integral_congr fun s _ => by abel,
        ← intervalIntegral.integral_sub (hsc_diff.intervalIntegrable_of_Icc hcd.le) (hiD.intervalIntegrable_of_Icc hcd.le)]
      have hbd:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=c) (b:=d)
        (C:=(6/(r/2) ^ 2)*(2*M*rad)*(M*‖α' - α‖)) (fun s hs => by
          rw [uIoc_of_le hcd.le] at hs; exact hpt s ⟨hs.1.le, hs.2⟩)
      rw [abs_of_pos hdc_pos] at hbd
      calc _ ≤ _:=hbd
        _=K_lip*rad*‖α' - α‖:=by dsimp only [K_lip]; ring
    have hKrad : K_lip*rad ≤ 1/2:=by
      calc K_lip*rad ≤ K_lip*(1/(2*(K_lip+1))):=mul_le_mul_of_nonneg_left (min_le_right _ _) hK_nn
        _ ≤ (K_lip+1)*(1/(2*(K_lip+1))):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _=1/2:=by field_simp [(by positivity : (0 : ℝ) < K_lip+1).ne']
    exact hnb.trans (mul_le_mul_of_nonneg_right hKrad (norm_nonneg _))
  set δt : ℝ:=min rad (rad/(2*((d-c)*(2/(r/2)*M)+1)))
  have hδt_pos : 0 < δt:=by positivity
  have hΦ_t0 : ∀ t, |t| ≤ rad → ‖Φ t 0‖ ≤ (d-c)*(2/(r/2)*M) * |t|:=fun t ht => by
    dsimp only [Φ]
    have hbd:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=c) (b:=d)
      (C:=2/(r/2)*M * |t|) (fun s hs => by
        rw [uIoc_of_le hcd.le] at hs
        have hsI : s ∈ Icc c d:=⟨hs.1.le, hs.2⟩
        have hstep:=norm_signVec_sub_le (r:=r/2) (v:=ψs.eval s) (by linarith only [hr_pos])
          (hpert_lb t 0 ht (by simp [hrad_pos.le]) s hsI) (by linarith only [hr_lb s hsI, hr_pos])
        simp only [hpert_eval, PiLp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs] at hstep ⊢
        exact hstep.trans (by
          calc 2/(r/2)*(|t| * ‖v₀.eval s‖) ≤ 2/(r/2)*(|t| * M) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv0_bd s hsI) (abs_nonneg _)) (by positivity)
            _=2/(r/2)*M * |t|:=by ring))
    rw [abs_of_pos hdc_pos] at hbd
    simpa [hpert_eval] using hbd.trans_eq (by ring)
  have hex_α : ∀ t, |t| ≤ δt → ∃ α : EuclideanSpace ℝ (Fin m), ‖α‖ ≤ rad ∧ Φ t α = 0:=by
    intro t ht
    have ht_rad : |t| ≤ rad:=ht.trans (min_le_left _ _)
    let G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m):=fun α => α - Φ t α
    have hmaps : Set.MapsTo G (Metric.closedBall 0 rad) (Metric.closedBall 0 rad):=by
      intro α hα
      rw [Metric.mem_closedBall, dist_zero_right] at hα ⊢
      have h1 : ‖G α - G 0‖ ≤ (1/2)*‖α‖:=by
        have:=hΦ_diff t 0 α ht_rad (by simp [hrad_pos.le]) hα
        have heq : (Φ t α - Φ t 0)-(α - 0) = -(G α - G 0):=by dsimp only [G]; abel
        rw [heq, norm_neg, sub_zero] at this; exact this
      have h2 : ‖G 0‖ ≤ rad/2:=by
        dsimp only [G]; rw [zero_sub, norm_neg]
        calc ‖Φ t 0‖ ≤ (d-c)*(2/(r/2)*M) * |t|:=hΦ_t0 t ht_rad
          _ ≤ ((d-c)*(2/(r/2)*M)+1)*(rad/(2*((d-c)*(2/(r/2)*M)+1))) :=
              mul_le_mul (by linarith) (ht.trans (min_le_right _ _)) (abs_nonneg _) (by positivity)
          _=rad/2:=by field_simp [(by positivity : (0 : ℝ) < (d-c)*(2/(r/2)*M)+1).ne']
      calc ‖G α‖=‖(G α - G 0)+G 0‖:=by abel_nf
        _ ≤ ‖G α - G 0‖+‖G 0‖:=norm_add_le _ _
        _ ≤ (1/2)*rad+rad/2:=add_le_add (h1.trans (mul_le_mul_of_nonneg_left hα (by norm_num))) h2
        _=rad:=by ring
    have hcontr : ContractingWith (1/2 : NNReal) (hmaps.restrict G _ _):=by
      refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun ⟨α, hα⟩ ⟨α', hα'⟩ => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hα hα'
      have:=hΦ_diff t α α' ht_rad hα hα'
      have heq : (Φ t α' - Φ t α)-(α' - α) = -(G α'-G α):=by dsimp only [G]; abel
      rw [heq, norm_neg] at this
      show dist (G α) (G α') ≤ ((1/2 : NNReal) : ℝ)*dist α α'
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (G α), norm_sub_rev α]
      exact this
    obtain ⟨α, hα, hfix, _, _⟩:=ContractingWith.exists_fixedPoint'
      (Metric.isClosed_closedBall.isComplete) hmaps hcontr (x:=0) (by simp [Metric.mem_closedBall, hrad_pos.le])
      (by rw [edist_dist]; exact ENNReal.ofReal_ne_top)
    refine ⟨α, by rwa [Metric.mem_closedBall, dist_zero_right] at hα, ?_⟩
    exact sub_eq_self.mp hfix
  have hineq : ∀ sgn : ℝ, sgn=1 ∨ sgn = -1 →
      0 ≤ sgn*(L2 v₀-inner ℝ μ Tv₀):=by
    intro sgn hsgn
    have hdir : ∀ t : ℝ, 0 < t → t ≤ δt →
        ∃ α : EuclideanSpace ℝ (Fin m), ‖α‖ ≤ rad ∧ Φ (sgn*t) α = 0:=fun t ht htl =>
      hex_α (sgn*t) (by rwa [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos ht])
    choose αf hαf_bd hαf_zero using fun n : ℕ =>
      hdir (min δt (1/((n : ℝ)+1))) (lt_min hδt_pos (by positivity)) (min_le_left _ _)
    let tn : ℕ → ℝ:=fun n => min δt (1/((n : ℝ)+1))
    have htn_pos : ∀ n, 0 < tn n:=fun n => lt_min hδt_pos (by positivity)
    have htn_lim : Tendsto tn atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
        (fun n => (htn_pos n).le) (fun n => min_le_right _ _)
    set K0 : ℝ:=(d-c)*(2/(r/2)*M)
    have hK0_nn : 0 ≤ K0:=by positivity
    have hα_O : ∀ n, ‖αf n‖ ≤ 2*K0*tn n:=fun n => by
      have ht_rad : |sgn*tn n| ≤ rad:=by
        rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
        exact (min_le_left _ _).trans (min_le_left _ _)
      have h1:=hΦ_diff (sgn*tn n) 0 (αf n) ht_rad (by simp [hrad_pos.le]) (hαf_bd n)
      rw [hαf_zero n, zero_sub, sub_zero] at h1
      have h2:=hΦ_t0 (sgn*tn n) ht_rad
      rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)] at h2
      have htri : ‖αf n‖ ≤ ‖-Φ (sgn*tn n) 0 - αf n‖+‖Φ (sgn*tn n) 0‖:=by
        have:=norm_sub_le (-Φ (sgn*tn n) 0 - αf n) (-Φ (sgn*tn n) 0)
        have heq : (-Φ (sgn*tn n) 0 - αf n)-(-Φ (sgn*tn n) 0) = -αf n:=by abel
        rw [heq, norm_neg, norm_neg] at this; exact this
      linarith
    set Ctay : ℝ:=(d-c)*(12/r ^ 2)*(M*(1+2*K0)) ^ 2
    have hα_tay : ∀ n, ‖αf n+(sgn*tn n) • Tv₀‖ ≤ Ctay*(tn n) ^ 2:=fun n => by
      have ht_rad : |sgn*tn n| ≤ rad:=by
        rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
        exact (min_le_left _ _).trans (min_le_left _ _)
      let hn_vec : ℝ → EuclideanSpace ℝ (Fin m):=fun s =>
        (sgn*tn n) • v₀.eval s + ∑ i : Fin m, (αf n i) • (w i).eval s
      have hhn_bd : ∀ s ∈ Icc c d, ‖hn_vec s‖ ≤ M*(1+2*K0)*tn n:=fun s hs => by
        have h1 : ‖(sgn*tn n) • v₀.eval s‖ ≤ M*tn n:=by
          rw [norm_smul, Real.norm_eq_abs, abs_mul,
            show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n), mul_comm]
          exact mul_le_mul_of_nonneg_right (hv0_bd s hs) (htn_pos n).le
        have h2 : ‖∑ i : Fin m, (αf n i) • (w i).eval s‖ ≤ M*(2*K0*tn n) :=
          (hsum_w_bd (αf n) s hs).trans (mul_le_mul_of_nonneg_left (hα_O n) hM_pos.le)
        exact (norm_add_le _ _).trans (by linarith)
      have hhn_half : ∀ s ∈ Icc c d, ‖hn_vec s‖ ≤ r/2:=fun s hs => by
        have h1 : ‖(sgn*tn n) • v₀.eval s‖ ≤ rad*M:=by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul ht_rad (hv0_bd s hs) (norm_nonneg _) hrad_pos.le
        have h2 : ‖∑ i : Fin m, (αf n i) • (w i).eval s‖ ≤ rad*M :=
          (hsum_w_bd (αf n) s hs).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hαf_bd n) hM_pos.le)
        have hradM : rad*M ≤ r/4:=by
          calc rad*M ≤ (r/(4*M))*M:=mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le
            _=r/4:=by field_simp [hM_pos.ne']
        exact (norm_add_le _ _).trans (by linarith)
      have hlin_int : ∫ s in c..d, dSign (ψs.eval s) (hn_vec s)=(sgn*tn n) • Tv₀ + αf n:=by
        have hpt_l : ∀ s, dSign (ψs.eval s) (hn_vec s) =
            (sgn*tn n) • dSign (ψs.eval s) (v₀.eval s) + ∑ i : Fin m, (αf n i) • dSign (ψs.eval s) ((w i).eval s):=fun s => by
          have hd_add : ∀ (x y : EuclideanSpace ℝ (Fin m)), dSign (ψs.eval s) (x+y)=dSign (ψs.eval s) x+dSign (ψs.eval s) y:=fun x y => by
            ext j; simp only [dSign, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right]; ring
          have hd_smul : ∀ (a : ℝ) (x : EuclideanSpace ℝ (Fin m)), dSign (ψs.eval s) (a • x)=a • dSign (ψs.eval s) x:=fun a x => by
            ext j; simp only [dSign, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]; ring
          have hd_sum : ∀ (F : Finset (Fin m)) (f : Fin m → EuclideanSpace ℝ (Fin m)),
              dSign (ψs.eval s) (∑ i ∈ F, f i) = ∑ i ∈ F, dSign (ψs.eval s) (f i):=fun F f => by
            classical
            induction F using Finset.induction_on with
            | empty => simp [dSign]
            | @insert x F hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hd_add, ih]
          dsimp only [hn_vec]; rw [hd_add, hd_smul, hd_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => hd_smul _ _
        simp_rw [hpt_l]
        have hsum_i : ∀ i ∈ (Finset.univ : Finset (Fin m)),
            IntervalIntegrable (fun s => αf n i • dSign (ψs.eval s) ((w i).eval s)) volume c d:=fun i _ =>
          ((hds_cont_sum (w i)).const_smul (αf n i)).intervalIntegrable_of_Icc hcd.le
        have hsum_tot : IntervalIntegrable (fun s => ∑ i : Fin m, αf n i • dSign (ψs.eval s) ((w i).eval s)) volume c d:=by
          have h:=IntervalIntegrable.sum Finset.univ hsum_i
          have hfn : (∑ i : Fin m, fun s => αf n i • dSign (ψs.eval s) ((w i).eval s)) =
              fun s => ∑ i : Fin m, αf n i • dSign (ψs.eval s) ((w i).eval s):=by funext s; simp
          rwa [hfn] at h
        have hv0_i : IntervalIntegrable (fun s => (sgn*tn n) • dSign (ψs.eval s) (v₀.eval s)) volume c d :=
          ((hds_cont_sum v₀).const_smul (sgn*tn n)).intervalIntegrable_of_Icc hcd.le
        rw [intervalIntegral.integral_add hv0_i hsum_tot,
          intervalIntegral.integral_smul, intervalIntegral.integral_finset_sum hsum_i]
        congr 1; ext j
        simp_rw [intervalIntegral.integral_smul, hw_int]
        simp [Pi.single_apply]
      have hdiff_eq : -((sgn*tn n) • Tv₀ + αf n) =
          ∫ s in c..d, (H1Per.signVec (ψs.eval s+hn_vec s)-H1Per.signVec (ψs.eval s)-dSign (ψs.eval s) (hn_vec s)):=by
        have h0:=hαf_zero n
        dsimp only [Φ] at h0
        have heq_f : ∀ s, (mkPert (sgn*tn n) (αf n)).eval s = ψs.eval s+hn_vec s:=fun s => by
          rw [hpert_eval]; dsimp only [hn_vec]; abel
        have h0' : ∫ s in c..d, (H1Per.signVec (ψs.eval s+hn_vec s)-H1Per.signVec (ψs.eval s))=0:=by
          change ∫ s in c..d, (H1Per.signVec ((mkPert (sgn*tn n) (αf n)).eval s)-H1Per.signVec (ψs.eval s))=0 at h0
          simpa only [heq_f] using h0
        have hcs1 : ContinuousOn (fun s => H1Per.signVec (ψs.eval s+hn_vec s)-H1Per.signVec (ψs.eval s)) (Icc c d):=fun s hs => by
          have hne1 : ψs.eval s+hn_vec s ≠ 0:=by rw [← heq_f s]; exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb _ _ ht_rad (hαf_bd n) s hs))
          have hhn_c : ContinuousAt hn_vec s :=
            (v₀.eval_continuous.continuousAt.const_smul (sgn*tn n)).add
              (continuous_finset_sum Finset.univ fun i _ => (w i).eval_continuous.const_smul (αf n i)).continuousAt
          exact ((continuousAt_signVec (ψs.eval_continuous.continuousAt.add hhn_c) hne1).sub
            (continuousAt_signVec ψs.eval_continuous.continuousAt (hnz s hs))).continuousWithinAt
        have hcs2 : ContinuousOn (fun s => dSign (ψs.eval s) (hn_vec s)) (Icc c d):=fun s hs => by
          have hhn_c : ContinuousAt hn_vec s :=
            (v₀.eval_continuous.continuousAt.const_smul (sgn*tn n)).add
              (continuous_finset_sum Finset.univ fun i _ => (w i).eval_continuous.const_smul (αf n i)).continuousAt
          exact (continuousAt_dSign ψs.eval_continuous.continuousAt hhn_c (hnz s hs)).continuousWithinAt
        rw [intervalIntegral.integral_sub (hcs1.intervalIntegrable_of_Icc hcd.le) (hcs2.intervalIntegrable_of_Icc hcd.le),
          h0', zero_sub, hlin_int]
      rw [show αf n+(sgn*tn n) • Tv₀=(sgn*tn n) • Tv₀ + αf n by abel, ← norm_neg, hdiff_eq]
      have hbd:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=c) (b:=d)
        (C:=12/r ^ 2*(M*(1+2*K0)*tn n) ^ 2) (fun s hs => by
          rw [uIoc_of_le hcd.le] at hs
          have hsI : s ∈ Icc c d:=⟨hs.1.le, hs.2⟩
          exact (norm_signVec_taylor_le hr_pos (hr_lb s hsI) (hhn_half s hsI)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hhn_bd s hsI) 2) (by positivity)))
      rw [abs_of_pos hdc_pos] at hbd
      calc _ ≤ _:=hbd
        _=Ctay*(tn n) ^ 2:=by dsimp only [Ctay]; ring
    have hα_lim : Tendsto (fun n => (tn n)⁻¹ • αf n) atTop (𝓝 (-(sgn • Tv₀))):=by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hle : ∀ n, ‖(tn n)⁻¹ • αf n-(-(sgn • Tv₀))‖ ≤ Ctay*tn n:=fun n => by
        rw [sub_neg_eq_add, show (tn n)⁻¹ • αf n+sgn • Tv₀=(tn n)⁻¹ • (αf n+(sgn*tn n) • Tv₀) by
          rw [smul_add, smul_smul, show (tn n)⁻¹ * (sgn*tn n)=sgn by field_simp [(htn_pos n).ne']],
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (htn_pos n).le)]
        calc (tn n)⁻¹ * ‖αf n+(sgn*tn n) • Tv₀‖
            ≤ (tn n)⁻¹ * (Ctay*(tn n) ^ 2):=mul_le_mul_of_nonneg_left (hα_tay n) (inv_nonneg.mpr (htn_pos n).le)
          _=Ctay*tn n:=by field_simp [(htn_pos n).ne']
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [mul_zero] using htn_lim.const_mul Ctay) (fun _ => norm_nonneg _) hle
    have hge_n : ∀ n, 0 ≤ ((mkPert (sgn*tn n) (αf n)).energy-lam*(mkPert (sgn*tn n) (αf n)).mass)/tn n:=by
      intro n
      let ψn:=mkPert (sgn*tn n) (αf n)
      have hψn_out : ∀ s ∈ Ioo (0 : ℝ) (2*π), s ∉ Ioo c d → ψn.eval s = ψs.eval s:=fun s hs hnot => by
        rw [hpert_eval, hv₀_supp s hs hnot, smul_zero, add_zero]
        have : ∑ i : Fin m, αf n i • (w i).eval s=0 :=
          Finset.sum_eq_zero fun i _ => by rw [hw_supp i s (Ioo_subset_Icc_self hs) hnot, smul_zero]
        rw [this, add_zero]
      have hmass_pos : 0 < ψn.mass:=by
        have ht_rad : |sgn*tn n| ≤ rad:=by
          rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
          exact (min_le_left _ _).trans (min_le_left _ _)
        have h1 : ∫ s in c..d, (r/2) ^ 2 ≤ ∫ s in c..d, ‖ψn.eval s‖ ^ 2 :=
          intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
            ((ψn.eval_continuous.norm.pow 2).intervalIntegrable c d) fun s hs =>
              pow_le_pow_left₀ (by linarith) (hpert_lb _ _ ht_rad (hαf_bd n) s hs) 2
        have h2 : ∫ s in c..d, ‖ψn.eval s‖ ^ 2 ≤ ψn.mass:=by
          dsimp only [H1Per.mass]
          rw [integral_of_le hcd.le, integral_of_le h2pi.le]
          exact setIntegral_mono_set
            (((ψn.eval_continuous.norm.pow 2).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
            (Eventually.of_forall fun _ => sq_nonneg _)
            (Ioc_subset_Ioc hc0 hd2).eventuallyLE
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        exact lt_of_lt_of_le (mul_pos hdc_pos (by positivity)) (h1.trans h2)
      obtain ⟨_, u, hum, hubd, husgn, huint⟩:=hadm
      let un : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo c d then H1Per.signVec (ψn.eval s) else u s
      have hψn_adm : (ψn.smul (√ ψn.mass)⁻¹).Admissible:=by
        refine H1Per.Admissible.smul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hmass_pos)) ?_ ⟨un, ?_, ?_, ?_, ?_⟩
        · rw [H1Per.smul_mass, inv_pow, Real.sq_sqrt hmass_pos.le, inv_mul_cancel₀ hmass_pos.ne']
        · have h1 : AEStronglyMeasurable (fun s => H1Per.signVec (ψn.eval s)) (volume.restrict (Ioo c d)):=by
            have ht_rad : |sgn*tn n| ≤ rad:=by
              rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
              exact (min_le_left _ _).trans (min_le_left _ _)
            have hc_s : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Icc c d):=fun s hs =>
              (continuousAt_signVec ψn.eval_continuous.continuousAt
                (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb _ _ ht_rad (hαf_bd n) s hs)))).continuousWithinAt
            exact (hc_s.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
          have heq : un=Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s))+Set.indicator (Ioo c d)ᶜ u:=by
            ext s; dsimp only [un, Pi.add_apply]; by_cases hs : s ∈ Ioo c d
            · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (by simp [hs]), add_zero]
            · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (by simp [hs]), zero_add]
          rw [heq]
          have hsub_u : Ioo c d ⊆ Ioc (0 : ℝ) (2*π):=fun s hs => ⟨lt_of_le_of_lt hc0 hs.1, hs.2.le.trans hd2⟩
          have h1' : AEStronglyMeasurable (Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s)))
              (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
            rw [aestronglyMeasurable_indicator_iff isOpen_Ioo.measurableSet,
              Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub_u]
            exact h1
          exact h1'.add (hum.indicator isOpen_Ioo.measurableSet.compl)
        · filter_upwards [hubd] with s hb
          dsimp only [un]; split_ifs
          · exact H1Per.signVec_norm_le_one _
          · exact hb
        · have hIoo : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), s ∈ Ioo (0 : ℝ) (2*π):=by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            exact ae_restrict_mem measurableSet_Ioo
          filter_upwards [husgn, hIoo] with s hs hsm hne
          dsimp only [un]; split_ifs with hin
          · rfl
          · rw [hψn_out s hsm hin] at hne ⊢; exact hs hne
        · have hdiff_0 : ∫ s in (0 : ℝ)..2*π, (un s-u s)=0:=by
            rw [integral_of_le h2pi.le]
            have hsupp : ∫ s in Ioc (0 : ℝ) (2*π), (un s-u s) = ∫ s in Ioo c d, (H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)):=by
              have hsub_u : Ioo c d ⊆ Ioc (0 : ℝ) (2*π):=fun s hs => ⟨lt_of_le_of_lt hc0 hs.1, hs.2.le.trans hd2⟩
              have heq_ae : (fun s => un s-u s) =ᵐ[volume.restrict (Ioc (0 : ℝ) (2*π))]
                  Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)):=by
                filter_upwards [husgn, ae_restrict_mem measurableSet_Ioc] with s hs hsm
                by_cases hin : s ∈ Ioo c d
                · dsimp only [un]; rw [if_pos hin, Set.indicator_of_mem hin, hs (hnz s ⟨hin.1.le, hin.2.le⟩)]
                · dsimp only [un]; rw [if_neg hin, Set.indicator_of_notMem hin, sub_self]
              rw [MeasureTheory.integral_congr_ae heq_ae, MeasureTheory.integral_indicator isOpen_Ioo.measurableSet,
                Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub_u]
            rw [hsupp, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hcd.le]
            exact hαf_zero n
          have h1 : ∫ s in (0 : ℝ)..2*π, un s=(∫ s in (0 : ℝ)..2*π, (un s-u s)) + ∫ s in (0 : ℝ)..2*π, u s:=by
            have hu_int : IntervalIntegrable u volume 0 (2*π) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
                (MemLp.of_bound hum 1 hubd |>.integrable one_le_two)
            have hun_int : IntervalIntegrable un volume 0 (2*π):=by
              have hun_m : AEStronglyMeasurable un (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
                have ht_rad : |sgn*tn n| ≤ rad:=by
                  rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
                  exact (min_le_left _ _).trans (min_le_left _ _)
                have hc_s : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Icc c d):=fun s hs =>
                  (continuousAt_signVec ψn.eval_continuous.continuousAt
                    (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb _ _ ht_rad (hαf_bd n) s hs)))).continuousWithinAt
                have hsub_u : Ioo c d ⊆ Ioc (0 : ℝ) (2*π):=fun s hs => ⟨lt_of_le_of_lt hc0 hs.1, hs.2.le.trans hd2⟩
                have heq : un=Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s))+Set.indicator (Ioo c d)ᶜ u:=by
                  ext s; dsimp only [un, Pi.add_apply]; by_cases hs : s ∈ Ioo c d
                  · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (by simp [hs]), add_zero]
                  · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (by simp [hs]), zero_add]
                rw [heq]
                have h1' : AEStronglyMeasurable (Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s)))
                    (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
                  rw [aestronglyMeasurable_indicator_iff isOpen_Ioo.measurableSet,
                    Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub_u]
                  exact (hc_s.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
                exact h1'.add (hum.indicator isOpen_Ioo.measurableSet.compl)
              have hun_b : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ‖un s‖ ≤ 1:=by
                filter_upwards [hubd] with s hb; dsimp only [un]; split_ifs <;> [exact H1Per.signVec_norm_le_one _; exact hb]
              exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
                (MemLp.of_bound hun_m 1 hun_b |>.integrable one_le_two)
            rw [← intervalIntegral.integral_add (hun_int.sub hu_int) hu_int]
            exact integral_congr fun s _ => by abel
          rw [h1, hdiff_0, huint, add_zero]
      have hmin_n:=hmin _ hψn_adm
      rw [H1Per.smul_energy, inv_pow, Real.sq_sqrt hmass_pos.le] at hmin_n
      have:=(le_inv_mul_iff₀ hmass_pos).mp hmin_n
      exact div_nonneg (by linarith) (htn_pos n).le
    let βn : ℕ → EuclideanSpace ℝ (Fin m):=fun n => (tn n)⁻¹ • αf n
    have hβ_bd : ∀ n, ‖βn n‖ ≤ 2*K0:=fun n => by
      dsimp only [βn]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (htn_pos n).le)]
      calc (tn n)⁻¹ * ‖αf n‖ ≤ (tn n)⁻¹ * (2*K0*tn n):=mul_le_mul_of_nonneg_left (hα_O n) (inv_nonneg.mpr (htn_pos n).le)
        _=2*K0:=by field_simp [(htn_pos n).ne']
    have hbilin : ∀ (a b : ℝ → EuclideanSpace ℝ (Fin m)),
        MemLp a 2 (volume.restrict (Ioc 0 (2*π))) →
        MemLp b 2 (volume.restrict (Ioc 0 (2*π))) →
        ∀ t : ℝ, (∫ s in (0 : ℝ)..2*π, ‖a s+t • b s‖ ^ 2)-(∫ s in (0 : ℝ)..2*π, ‖a s‖ ^ 2) =
          2*t*(∫ s in (0 : ℝ)..2*π, inner ℝ (a s) (b s))+t ^ 2*(∫ s in (0 : ℝ)..2*π, ‖b s‖ ^ 2):=by
      intro a b ha hb t
      have hi1 : IntervalIntegrable (fun s => ‖a s‖ ^ 2) volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (ha.integrable_norm_pow two_ne_zero)
      have hi2 : IntervalIntegrable (fun s => 2*t*inner ℝ (a s) (b s)) volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((memLp_inner_int ha hb).const_mul (2*t))
      have hi3 : IntervalIntegrable (fun s => t ^ 2*‖b s‖ ^ 2) volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((hb.integrable_norm_pow two_ne_zero).const_mul (t ^ 2))
      have heq : ∫ s in (0 : ℝ)..2*π, ‖a s+t • b s‖ ^ 2 =
          (∫ s in (0 : ℝ)..2*π, ‖a s‖ ^ 2) +
          2*t*(∫ s in (0 : ℝ)..2*π, inner ℝ (a s) (b s)) +
          t ^ 2*(∫ s in (0 : ℝ)..2*π, ‖b s‖ ^ 2):=by
        have hstep_c : ∀ s, ‖a s+t • b s‖ ^ 2=(‖a s‖ ^ 2+2*t*inner ℝ (a s) (b s))+t ^ 2*‖b s‖ ^ 2:=fun s => by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring
        have hi12 : IntervalIntegrable (fun s => ‖a s‖ ^ 2+2*t*inner ℝ (a s) (b s)) volume 0 (2*π):=hi1.add hi2
        rw [integral_congr (fun s _ => hstep_c s),
          intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      linarith
    have hlim_val : Tendsto (fun n =>
        ((mkPert (sgn*tn n) (αf n)).energy-lam*(mkPert (sgn*tn n) (αf n)).mass)/tn n)
        atTop (𝓝 (2*sgn*(L2 v₀-inner ℝ μ Tv₀))):=by
      have hterm_eq : ∀ n,
          ((mkPert (sgn*tn n) (αf n)).energy-lam*(mkPert (sgn*tn n) (αf n)).mass)/tn n =
          2*(sgn*L2 v₀ + ∑ i : Fin m, βn n i*L2 (w i)) +
          tn n*((∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2) -
            lam*(∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2)):=by
        intro n
        let dg : ℝ → EuclideanSpace ℝ (Fin m):=fun s => sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s
        let dv : ℝ → EuclideanSpace ℝ (Fin m):=fun s => sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s
        have hdg_mem : MemLp dg 2 (volume.restrict (Ioc 0 (2*π))) :=
          (v₀.hg_mem.const_smul sgn).add (memLp_finset_sum Finset.univ fun i _ => (w i).hg_mem.const_smul (βn n i))
        have hdv_cont : Continuous dv :=
          (v₀.eval_continuous.const_smul sgn).add (continuous_finset_sum Finset.univ fun i _ =>
            (w i).eval_continuous.const_smul (βn n i))
        have hdv_mem : MemLp dv 2 (volume.restrict (Ioc 0 (2*π))):=by
          obtain ⟨C, hC⟩:=isCompact_Icc.exists_bound_of_continuousOn hdv_cont.continuousOn
          exact MemLp.of_bound hdv_cont.aestronglyMeasurable C
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hC s (Ioc_subset_Icc_self hs))
        have hψ_mem : MemLp ψs.eval 2 (volume.restrict (Ioc 0 (2*π))):=by
          obtain ⟨C, hC⟩:=isCompact_Icc.exists_bound_of_continuousOn ψs.eval_continuous.continuousOn
          exact MemLp.of_bound ψs.eval_continuous.aestronglyMeasurable C
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hC s (Ioc_subset_Icc_self hs))
        have hg_eq : ∀ s, (mkPert (sgn*tn n) (αf n)).g s = ψs.g s+tn n • dg s:=fun s => by
          change ψs.g s+(sgn*tn n) • v₀.g s + ∑ i, αf n i • (w i).g s=_
          simp only [dg, βn, smul_add, Finset.smul_sum, smul_smul, PiLp.smul_apply, smul_eq_mul]
          have h1 : tn n*sgn=sgn*tn n:=mul_comm _ _
          have h2 : ∀ i, tn n*((tn n)⁻¹ * αf n i) = αf n i:=fun i => by field_simp [(htn_pos n).ne']
          simp_rw [h1, h2]; abel
        have hv_eq : ∀ s, (mkPert (sgn*tn n) (αf n)).eval s = ψs.eval s+tn n • dv s:=fun s => by
          rw [hpert_eval]
          simp only [dv, βn, smul_add, Finset.smul_sum, smul_smul, PiLp.smul_apply, smul_eq_mul]
          have h1 : tn n*sgn=sgn*tn n:=mul_comm _ _
          have h2 : ∀ i, tn n*((tn n)⁻¹ * αf n i) = αf n i:=fun i => by field_simp [(htn_pos n).ne']
          simp_rw [h1, h2]; abel
        have hE:=hbilin ψs.g dg ψs.hg_mem hdg_mem (tn n)
        have hM:=hbilin ψs.eval dv hψ_mem hdv_mem (tn n)
        have hE_eq : (mkPert (sgn*tn n) (αf n)).energy = ∫ s in (0 : ℝ)..2*π, ‖ψs.g s+tn n • dg s‖ ^ 2 :=
          integral_congr fun s _ => by rw [hg_eq s]
        have hM_eq : (mkPert (sgn*tn n) (αf n)).mass = ∫ s in (0 : ℝ)..2*π, ‖ψs.eval s+tn n • dv s‖ ^ 2 :=
          integral_congr fun s _ => by rw [hv_eq s]
        have hcross_g : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (dg s) =
            sgn*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v₀.g s)) +
            ∑ i : Fin m, βn n i*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) ((w i).g s)):=by
          simp_rw [dg, inner_add_right, real_inner_smul_right, inner_sum, real_inner_smul_right]
          have hig_sum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              IntervalIntegrable (fun s => βn n i*inner ℝ (ψs.g s) ((w i).g s)) volume 0 (2*π):=fun i _ =>
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((memLp_inner_int ψs.hg_mem (w i).hg_mem).const_mul (βn n i))
          have hig_tot : IntervalIntegrable (fun s => ∑ i : Fin m, βn n i*inner ℝ (ψs.g s) ((w i).g s)) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
              (integrable_finset_sum Finset.univ fun i _ => (memLp_inner_int ψs.hg_mem (w i).hg_mem).const_mul (βn n i))
          have hig_v0 : IntervalIntegrable (fun s => sgn*inner ℝ (ψs.g s) (v₀.g s)) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((memLp_inner_int ψs.hg_mem v₀.hg_mem).const_mul sgn)
          rw [intervalIntegral.integral_add hig_v0 hig_tot,
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finset_sum hig_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
        have hcross_v : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (dv s) =
            sgn*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v₀.eval s)) +
            ∑ i : Fin m, βn n i*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) ((w i).eval s)):=by
          simp_rw [dv, inner_add_right, real_inner_smul_right, inner_sum, real_inner_smul_right]
          have hiv_sum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              IntervalIntegrable (fun s => βn n i*inner ℝ (ψs.eval s) ((w i).eval s)) volume 0 (2*π):=fun i _ =>
            (Continuous.mul continuous_const (ψs.eval_continuous.inner (w i).eval_continuous)).intervalIntegrable (μ:=volume) 0 (2*π)
          have hiv_tot : IntervalIntegrable (fun s => ∑ i : Fin m, βn n i*inner ℝ (ψs.eval s) ((w i).eval s)) volume 0 (2*π) :=
            (continuous_finset_sum Finset.univ fun i _ => Continuous.mul continuous_const (ψs.eval_continuous.inner (w i).eval_continuous)).intervalIntegrable (μ:=volume) 0 (2*π)
          have hiv_v0 : IntervalIntegrable (fun s => sgn*inner ℝ (ψs.eval s) (v₀.eval s)) volume 0 (2*π) :=
            (Continuous.mul continuous_const (ψs.eval_continuous.inner v₀.eval_continuous)).intervalIntegrable (μ:=volume) 0 (2*π)
          rw [intervalIntegral.integral_add hiv_v0 hiv_tot,
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finset_sum hiv_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
        have hlam0 : ψs.energy-lam * ψs.mass=0:=by rw [hadm.1, mul_one]; dsimp only [lam]; ring
        have hlin_comb : (∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (dg s)) -
            lam*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (dv s)) =
            sgn*L2 v₀ + ∑ i : Fin m, βn n i*L2 (w i):=by
          rw [hcross_g, hcross_v]; dsimp only [L2]
          rw [mul_add, Finset.mul_sum]
          have : (∑ i : Fin m, βn n i * ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) ((w i).g s)) -
              ∑ i : Fin m, lam*(βn n i * ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) ((w i).eval s)) =
              ∑ i : Fin m, βn n i*((∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) ((w i).g s)) -
                lam * ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) ((w i).eval s)):=by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
          linarith
        have hnum : (mkPert (sgn*tn n) (αf n)).energy-lam*(mkPert (sgn*tn n) (αf n)).mass =
            tn n*(2*(sgn*L2 v₀ + ∑ i : Fin m, βn n i*L2 (w i)) +
              tn n*((∫ s in (0 : ℝ)..2*π, ‖dg s‖ ^ 2) -
                lam*(∫ s in (0 : ℝ)..2*π, ‖dv s‖ ^ 2))):=by
          rw [hE_eq, hM_eq]
          dsimp only [H1Per.energy, H1Per.mass] at hlam0
          have hsub_em : ((∫ s in (0 : ℝ)..2*π, ‖ψs.g s+tn n • dg s‖ ^ 2) -
              lam*(∫ s in (0 : ℝ)..2*π, ‖ψs.eval s+tn n • dv s‖ ^ 2)) =
              2*tn n*((∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (dg s)) -
                lam*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (dv s))) +
              (tn n) ^ 2*((∫ s in (0 : ℝ)..2*π, ‖dg s‖ ^ 2) -
                lam*(∫ s in (0 : ℝ)..2*π, ‖dv s‖ ^ 2)):=by
            have:=congrArg₂ (· - lam * ·) hE hM
            linarith only [this, hlam0]
          rw [hsub_em, hlin_comb]; ring
        rw [hnum, mul_div_cancel_left₀ _ (htn_pos n).ne']
      simp_rw [hterm_eq]
      have hquad_bd : ∃ Q : ℝ, ∀ n, |(∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2) -
          lam*(∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2)| ≤ Q:=by
        have hvec_sq : ∀ (x : EuclideanSpace ℝ (Fin m)) (y : Fin m → EuclideanSpace ℝ (Fin m)) (β : EuclideanSpace ℝ (Fin m)),
            ‖β‖ ≤ 2*K0 → ‖sgn • x + ∑ i : Fin m, β i • y i‖ ^ 2 ≤
              ((m : ℝ)+1)*(‖x‖ ^ 2+(2*K0) ^ 2 * ∑ i : Fin m, ‖y i‖ ^ 2):=fun x y β hβ => by
          have hsgn1 : |sgn| = 1:=by rcases hsgn with rfl | rfl <;> norm_num
          have h1 : ‖sgn • x + ∑ i : Fin m, β i • y i‖ ≤ ‖x‖ + ∑ i : Fin m, (2*K0)*‖y i‖:=by
            calc _ ≤ ‖sgn • x‖ + ∑ i : Fin m, ‖β i • y i‖ :=
                  (norm_add_le _ _).trans (by linarith only [norm_sum_le Finset.univ (fun i => β i • y i)])
              _ ≤ ‖x‖ + ∑ i : Fin m, (2*K0)*‖y i‖:=by
                  refine add_le_add (by rw [norm_smul, Real.norm_eq_abs, hsgn1, one_mul]) (Finset.sum_le_sum fun i _ => ?_)
                  rw [norm_smul, Real.norm_eq_abs]
                  have hbi : |β i| ≤ 2*K0 :=
                    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le β i : |β i| ≤ ‖β‖).trans hβ
                  exact mul_le_mul_of_nonneg_right hbi (norm_nonneg _)
          have hcs:=sq_sum_le_card_mul_sum_sq (s:=(Finset.univ : Finset (Option (Fin m))))
            (f:=fun o => match o with | none => ‖x‖ | some i => (2*K0)*‖y i‖)
          have hcard : (Finset.univ : Finset (Option (Fin m))).card=m+1:=by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
          rw [hcard, Fintype.sum_option, Fintype.sum_option] at hcs
          refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (hcs.trans_eq ?_)
          simp only [Nat.cast_add, Nat.cast_one, mul_pow, ← Finset.mul_sum]
        set Qg : ℝ:=((m : ℝ)+1)*(v₀.energy+(2*K0) ^ 2 * ∑ i : Fin m, (w i).energy)
        set Qv : ℝ:=((m : ℝ)+1)*(v₀.mass+(2*K0) ^ 2 * ∑ i : Fin m, (w i).mass)
        have hlam_nn : 0 ≤ lam:=intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _
        refine ⟨Qg+lam*Qv, fun n => ?_⟩
        have hQg : ∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2 ≤ Qg:=by
          have hlhs_lp : MemLp (fun s => sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s) 2 (volume.restrict (Ioc 0 (2*π))) :=
            (v₀.hg_mem.const_smul sgn).add (memLp_finset_sum Finset.univ fun i _ => (w i).hg_mem.const_smul (βn n i))
          have hi_l : IntervalIntegrable (fun s => ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (hlhs_lp.integrable_norm_pow two_ne_zero)
          have hi_v0 : IntervalIntegrable (fun s => ‖v₀.g s‖ ^ 2) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (v₀.hg_mem.integrable_norm_pow two_ne_zero)
          have hi_wi : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              IntervalIntegrable (fun s => ‖(w i).g s‖ ^ 2) volume 0 (2*π):=fun i _ =>
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((w i).hg_mem.integrable_norm_pow two_ne_zero)
          have hi_wsum : IntervalIntegrable (fun s => (2*K0) ^ 2 * ∑ i : Fin m, ‖(w i).g s‖ ^ 2) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
              ((integrable_finset_sum Finset.univ fun i _ => (w i).hg_mem.integrable_norm_pow two_ne_zero).const_mul ((2*K0) ^ 2))
          have hi_r : IntervalIntegrable (fun s => ((m : ℝ)+1)*(‖v₀.g s‖ ^ 2+(2*K0) ^ 2 * ∑ i : Fin m, ‖(w i).g s‖ ^ 2)) volume 0 (2*π) :=
            (hi_v0.add hi_wsum).const_mul ((m : ℝ)+1)
          refine (intervalIntegral.integral_mono_on h2pi.le hi_l hi_r
            fun s _ => hvec_sq (v₀.g s) (fun i => (w i).g s) (βn n) (hβ_bd n)).trans_eq ?_
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_v0 hi_wsum,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum hi_wi]
          rfl
        have hQv : ∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2 ≤ Qv:=by
          have hc_l : Continuous (fun s => ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2) :=
            ((v₀.eval_continuous.const_smul sgn).add (continuous_finset_sum Finset.univ fun i _ =>
              (w i).eval_continuous.const_smul (βn n i))).norm.pow 2
          have hc_v0 : Continuous (fun s => ‖v₀.eval s‖ ^ 2):=v₀.eval_continuous.norm.pow 2
          have hc_wi : ∀ i : Fin m, Continuous (fun s => ‖(w i).eval s‖ ^ 2):=fun i => (w i).eval_continuous.norm.pow 2
          have hc_wsum : Continuous (fun s => (2*K0) ^ 2 * ∑ i : Fin m, ‖(w i).eval s‖ ^ 2) :=
            continuous_const.mul (continuous_finset_sum Finset.univ fun i _ => hc_wi i)
          have hc_r : Continuous (fun s => ((m : ℝ)+1)*(‖v₀.eval s‖ ^ 2+(2*K0) ^ 2 * ∑ i : Fin m, ‖(w i).eval s‖ ^ 2)) :=
            continuous_const.mul (hc_v0.add hc_wsum)
          refine (intervalIntegral.integral_mono_on h2pi.le
            (hc_l.intervalIntegrable (μ:=volume) 0 (2*π))
            (hc_r.intervalIntegrable (μ:=volume) 0 (2*π))
            fun s _ => hvec_sq (v₀.eval s) (fun i => (w i).eval s) (βn n) (hβ_bd n)).trans_eq ?_
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add (hc_v0.intervalIntegrable (μ:=volume) 0 (2*π))
              (hc_wsum.intervalIntegrable (μ:=volume) 0 (2*π)),
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finset_sum fun i _ => (hc_wi i).intervalIntegrable (μ:=volume) 0 (2*π)]
          rfl
        have hg_nn : 0 ≤ ∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2 :=
          intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _
        have hv_nn : 0 ≤ ∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2 :=
          intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _
        rw [abs_le]; constructor <;> nlinarith [hQg, hQv]
      obtain ⟨Q, hQ⟩:=hquad_bd
      have hterm2 : Tendsto (fun n => tn n*((∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2) -
          lam*(∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2))) atTop (𝓝 0):=by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa [mul_zero] using htn_lim.mul_const Q) (fun _ => norm_nonneg _) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (htn_pos n)]
        exact mul_le_mul_of_nonneg_left (hQ n) (htn_pos n).le
      have hterm1 : Tendsto (fun n => 2*(sgn*L2 v₀ + ∑ i : Fin m, βn n i*L2 (w i)))
          atTop (𝓝 (2*sgn*(L2 v₀-inner ℝ μ Tv₀))):=by
        have hβi : ∀ i : Fin m, Tendsto (fun n => βn n i) atTop (𝓝 (-(sgn*Tv₀ i))):=fun i => by
          simpa [Function.comp_def, βn] using (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hα_lim
        have hsum_lim:=tendsto_finset_sum Finset.univ fun i _ => (hβi i).mul_const (L2 (w i))
        have hμ_eq : inner ℝ μ Tv₀ = ∑ i : Fin m, L2 (w i)*Tv₀ i:=by
          dsimp only [μ]; simp [sum_inner, real_inner_smul_left, EuclideanSpace.inner_single_left]
        convert (tendsto_const_nhds.add hsum_lim).const_mul 2 using 1
        rw [hμ_eq]
        have : ∑ i : Fin m, -(sgn*Tv₀ i)*L2 (w i) = -sgn * ∑ i : Fin m, L2 (w i)*Tv₀ i:=by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; ring
      simpa [add_zero] using hterm1.add hterm2
    linarith only [ge_of_tendsto hlim_val (Eventually.of_forall hge_n)]
  have h1:=hineq 1 (Or.inl rfl)
  have h2:=hineq (-1) (Or.inr rfl)
  linarith
end MultiplierRegularity
section ELComplete
lemma harmonic_vec_eq {m : ℕ} {a b lam : ℝ} (hlam : 0 < lam)
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo a b, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo a b, HasDerivAt ψ' (-(lam • ψ s)) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) :
    let ω:=√ lam
    ∀ s ∈ Ioo a b,
      ψ s=Real.cos (ω * (s-s₀)) • ψ s₀+(Real.sin (ω * (s-s₀)) / ω) • ψ' s₀:=by
  intro ω s hs
  have hω_pos : 0 < ω:=Real.sqrt_pos.mpr hlam
  have hω_sq : ω ^ 2=lam:=Real.sq_sqrt hlam.le
  let φ : ℝ → EuclideanSpace ℝ (Fin m):=fun t =>
    Real.cos (ω * (t-s₀)) • ψ s₀+(Real.sin (ω * (t-s₀)) / ω) • ψ' s₀
  let φ' : ℝ → EuclideanSpace ℝ (Fin m):=fun t =>
    (-(ω * Real.sin (ω * (t-s₀)))) • ψ s₀+Real.cos (ω * (t-s₀)) • ψ' s₀
  have hφ1 : ∀ t, HasDerivAt φ (φ' t) t:=fun t => by
    have hl : HasDerivAt (fun x : ℝ => ω * (x-s₀)) ω t:=by
      simpa [mul_one] using ((hasDerivAt_id t).sub_const s₀).const_mul ω
    have hc : HasDerivAt (fun x => Real.cos (ω * (x-s₀)) • ψ s₀) ((-(ω * Real.sin (ω * (t-s₀)))) • ψ s₀) t:=by
      refine (((Real.hasDerivAt_cos (ω * (t-s₀))).comp t hl).smul_const (ψ s₀)).congr_deriv ?_
      congr 1; ring
    have hsn : HasDerivAt (fun x => (Real.sin (ω * (x-s₀)) / ω) • ψ' s₀) (Real.cos (ω * (t-s₀)) • ψ' s₀) t:=by
      refine ((((Real.hasDerivAt_sin (ω * (t-s₀))).comp t hl).div_const ω).smul_const (ψ' s₀)).congr_deriv ?_
      congr 1; field_simp [hω_pos.ne']
    exact hc.add hsn
  have hφ2 : ∀ t, HasDerivAt φ' (-(lam • φ t)) t:=fun t => by
    have hl : HasDerivAt (fun x : ℝ => ω * (x-s₀)) ω t:=by
      simpa [mul_one] using ((hasDerivAt_id t).sub_const s₀).const_mul ω
    have h1 : HasDerivAt (fun x => (-(ω * Real.sin (ω * (x-s₀)))) • ψ s₀)
        ((-ω * (Real.cos (ω * (t-s₀)) * ω)) • ψ s₀) t :=
      ((((Real.hasDerivAt_sin (ω * (t-s₀))).comp t hl).const_mul (-ω)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by dsimp only [Function.comp_def]; ring)).smul_const (ψ s₀)
    have h2 : HasDerivAt (fun x => Real.cos (ω * (x-s₀)) • ψ' s₀)
        ((-Real.sin (ω * (t-s₀)) * ω) • ψ' s₀) t:=by
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (ω * (x-s₀))) (-Real.sin (ω * (t-s₀)) * ω) t :=
        ((Real.hasDerivAt_cos (ω * (t-s₀))).comp t hl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      exact hcos.smul_const (ψ' s₀)
    refine (h1.add h2).congr_deriv ?_
    ext i
    simp only [φ, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← hω_sq]; field_simp [hω_pos.ne']; ring
  let δ : ℝ → EuclideanSpace ℝ (Fin m):=fun t => ψ t - φ t
  let δ' : ℝ → EuclideanSpace ℝ (Fin m):=fun t => ψ' t - φ' t
  let E : ℝ → ℝ:=fun t => ‖δ' t‖ ^ 2+lam*‖δ t‖ ^ 2
  have hEd : ∀ t ∈ Ioo a b, HasDerivAt E 0 t:=fun t ht => by
    have hδ1 : HasDerivAt δ (δ' t) t:=(hd1 t ht).sub (hφ1 t)
    have hδ2 : HasDerivAt δ' (-(lam • δ t)) t :=
      ((hd2 t ht).sub (hφ2 t)).congr_deriv (by dsimp only [δ]; rw [smul_sub]; abel)
    have h1 : HasDerivAt (fun x => ‖δ' x‖ ^ 2) (2*inner ℝ (δ' t) (-(lam • δ t))) t:=by
      have heq : (fun x => ‖δ' x‖ ^ 2)=fun x => inner ℝ (δ' x) (δ' x):=by ext x; exact (real_inner_self_eq_norm_sq _).symm
      rw [heq]; exact (hδ2.inner ℝ hδ2).congr_deriv (by rw [real_inner_comm (-(lam • δ t))]; ring)
    have h2 : HasDerivAt (fun x => lam*‖δ x‖ ^ 2) (2*lam*inner ℝ (δ t) (δ' t)) t:=by
      have heq : (fun x => lam*‖δ x‖ ^ 2)=fun x => lam*inner ℝ (δ x) (δ x):=by ext x; rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact ((hδ1.inner ℝ hδ1).const_mul lam).congr_deriv (by rw [real_inner_comm (δ' t)]; ring)
    exact (h1.add h2).congr_deriv (by rw [inner_neg_right, real_inner_smul_right, real_inner_comm (δ' t)]; ring)
  have hEs:=isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hEd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hEd t ht).deriv) hs hs₀
  have hE0 : E s₀=0:=by simp [E, δ, δ', φ, φ']
  rw [hE0] at hEs
  have hδ_0 : ‖δ s‖ ^ 2=0:=by nlinarith [sq_nonneg ‖δ' s‖, sq_nonneg ‖δ s‖, hlam, hEs]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hδ_0))
lemma el_zero_force_periodic {m : ℕ} {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hper : Function.Periodic ψ (2*π))
    (hd1 : ∀ s, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s, HasDerivAt ψ' (-(lam • ψ s)) s)
    (hne : ∃ s, ψ s ≠ 0) : False:=by
  have hsol:=harmonic_vec_eq (a := -(2*π)) (b:=4*π) hlam_pos
    (fun s _ => hd1 s) (fun s _ => hd2 s) (s₀:=0) ⟨by linarith [Real.two_pi_pos], by linarith [Real.two_pi_pos]⟩
  set ω:=√ lam
  have hω_pos : 0 < ω:=Real.sqrt_pos.mpr hlam_pos
  have hω_lt : ω < 1:=by
    have:=Real.sqrt_lt_sqrt hlam_pos.le hlam_lt; simpa using this
  have hper' : Function.Periodic ψ' (2*π):=fun s => by
    have h1 : deriv ψ (s+2*π)=deriv ψ s:=by
      have:=congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin m) => deriv f s) (funext hper)
      simpa [deriv_comp_add_const] using this
    rw [← (hd1 (s+2*π)).deriv, ← (hd1 s).deriv, h1]
  have h1:=hsol (2*π) ⟨by linarith [Real.two_pi_pos], by linarith [Real.two_pi_pos]⟩
  rw [show ψ (2*π) = ψ 0 by simpa using hper 0, sub_zero] at h1
  have hφd : deriv (fun s => Real.cos (ω * s) • ψ 0+(Real.sin (ω * s) / ω) • ψ' 0) (2*π) =
      (-(ω * Real.sin (ω * (2*π)))) • ψ 0+Real.cos (ω * (2*π)) • ψ' 0:=by
    have hl : HasDerivAt (fun x : ℝ => ω * x) ω (2*π):=by simpa [mul_one] using (hasDerivAt_id (2*π)).const_mul ω
    exact ((((Real.hasDerivAt_cos _).comp _ hl).smul_const (ψ 0)).congr_deriv (by congr 1; ring) |>.add
      ((((Real.hasDerivAt_sin _).comp _ hl).div_const ω).smul_const (ψ' 0) |>.congr_deriv (by congr 1; field_simp [hω_pos.ne']))).deriv
  have hev : ψ =ᶠ[𝓝 (2*π)] fun s => Real.cos (ω * s) • ψ 0+(Real.sin (ω * s) / ω) • ψ' 0:=by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith [Real.two_pi_pos], by linarith [Real.two_pi_pos]⟩ : (2*π) ∈ Ioo (-(2*π)) (4*π))] with s hs
    simpa [sub_zero] using hsol s hs
  have h2 : ψ' 0=(-(ω * Real.sin (ω * (2*π)))) • ψ 0+Real.cos (ω * (2*π)) • ψ' 0:=by
    have:=(hd1 (2*π)).deriv
    rw [hev.deriv_eq, hφd, show ψ' (2*π) = ψ' 0 by simpa using hper' 0] at this
    exact this.symm
  set θ:=ω * (2*π)
  have hθ_pos : 0 < θ:=mul_pos hω_pos Real.two_pi_pos
  have hθ_lt : θ < 2*π:=by nlinarith [Real.two_pi_pos]
  have hcos_lt : Real.cos θ < 1:=by
    by_contra hge; push_neg at hge
    have heq : Real.cos θ = 1:=le_antisymm (Real.cos_le_one θ) hge
    have hsin0 : Real.sin θ = 0:=by nlinarith [Real.cos_sq_add_sin_sq θ]
    obtain ⟨k, hk⟩:=Real.sin_eq_zero_iff.mp hsin0
    have hk_eq : k=1:=by
      have : 0 < (k : ℝ):=by nlinarith [Real.pi_pos, hk]
      have : (k : ℝ) < 2:=by nlinarith [Real.pi_pos, hk]
      have : 0 < k:=by exact_mod_cast (by assumption : (0 : ℝ) < k)
      have : k < 2:=by exact_mod_cast (by assumption : (k : ℝ) < 2)
      omega
    subst hk_eq; simp [Real.cos_pi] at hk heq; rw [← hk, Real.cos_pi] at heq; norm_num at heq
  have hdet_pos : 0 < (1-Real.cos θ) ^ 2+Real.sin θ ^ 2:=by nlinarith [sq_nonneg (Real.sin θ)]
  have hzero : ψ 0=0 ∧ ψ' 0=0:=by
    constructor <;> ext i
    · have e1:=congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i) h1
      have e2:=congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i) h2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e1 e2
      have hcomb : ((1-Real.cos θ) ^ 2+Real.sin θ ^ 2) * ψ 0 i=0:=by
        have hsin':=congrArg (Real.sin θ * ·) e2
        have hcos':=congrArg ((1-Real.cos θ) * ·) e1
        have hne_ω : ω ≠ 0:=hω_pos.ne'
        field_simp [hne_ω] at hcos'; nlinarith
      exact (mul_eq_zero.mp hcomb).resolve_left hdet_pos.ne'
    · have e1:=congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i) h1
      have e2:=congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i) h2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e1 e2
      have hcomb : ((1-Real.cos θ) ^ 2+Real.sin θ ^ 2) * ψ' 0 i=0:=by
        have hne_ω : ω ≠ 0:=hω_pos.ne'
        have e1' : ω * ((1-Real.cos θ) * ψ 0 i)=Real.sin θ * ψ' 0 i:=by field_simp [hne_ω] at e1; linarith
        have h1' : (1-Real.cos θ) ^ 2 * ψ' 0 i=(1-Real.cos θ)*(-(ω * Real.sin θ) * ψ 0 i):=by
          linear_combination (1-Real.cos θ)*e2
        have h2' : (1-Real.cos θ)*(-(ω * Real.sin θ) * ψ 0 i) = -(Real.sin θ) ^ 2 * ψ' 0 i:=by
          linear_combination -Real.sin θ * e1'
        linarith only [h1', h2']
      exact (mul_eq_zero.mp hcomb).resolve_left hdet_pos.ne'
  obtain ⟨s, hs⟩:=hne
  have hper_s : ∃ t ∈ Ioo (-(2*π)) (4*π), ψ t = ψ s:=by
    let k : ℤ:=⌊s/(2*π)⌋
    refine ⟨s-k*(2*π), ?_, by simpa [sub_eq_add_neg] using hper.int_mul (-k) s⟩
    have h1:=(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (s/(2*π)))
    have h2:=(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (s/(2*π)))
    constructor <;> nlinarith [Real.two_pi_pos]
  obtain ⟨t, ht, heq⟩:=hper_s
  exact hs (by rw [← heq, hsol t ht, hzero.1, hzero.2]; simp)
lemma el_zero_force_dirichlet {m : ℕ} {ℓ lam : ℝ}
    (hℓ_gt : π < ℓ) (hℓ_le : ℓ ≤ 2*π)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hcont : ContinuousOn ψ (Icc 0 ℓ))
    (h0 : ψ 0=0) (hψℓ : ψ ℓ = 0)
    (hd1 : ∀ s ∈ Ioo 0 ℓ, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo 0 ℓ, HasDerivAt ψ' (-(lam • ψ s)) s)
    (hnz : ∀ s ∈ Ioo 0 ℓ, ψ s ≠ 0)
    (hw_bd : ‖∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψ s)‖ ≤ 2*π - ℓ) : False:=by
  have hℓ_pos : 0 < ℓ:=lt_trans Real.pi_pos hℓ_gt
  set ω:=√ lam
  have hω_pos : 0 < ω:=Real.sqrt_pos.mpr hlam_pos
  have hω_lt : ω < 1:=by have:=Real.sqrt_lt_sqrt hlam_pos.le hlam_lt; simpa using this
  have hsol:=harmonic_vec_eq hlam_pos hd1 hd2 (s₀:=ℓ / 2) ⟨by linarith, by linarith⟩
  let φ : ℝ → EuclideanSpace ℝ (Fin m):=fun s =>
    Real.cos (ω * (s - ℓ / 2)) • ψ (ℓ / 2)+(Real.sin (ω * (s - ℓ / 2)) / ω) • ψ' (ℓ / 2)
  have hφ_cont : Continuous φ:=by fun_prop
  have hφ_eq : ∀ s ∈ Icc 0 ℓ, ψ s = φ s:=fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h1
    · have hlim_l : Tendsto ψ (𝓝[Ioo 0 ℓ] 0) (𝓝 (ψ 0)):=(hcont 0 ⟨le_rfl, hℓ_pos.le⟩).mono Ioo_subset_Icc_self
      have hlim_r : Tendsto φ (𝓝[Ioo 0 ℓ] 0) (𝓝 (φ 0)):=hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ψ =ᶠ[𝓝[Ioo 0 ℓ] 0] φ:=eventually_of_mem self_mem_nhdsWithin hsol
      haveI : (𝓝[Ioo 0 ℓ] (0 : ℝ)).NeBot:=left_nhdsWithin_Ioo_neBot hℓ_pos
      exact tendsto_nhds_unique hlim_l (hlim_r.congr' hev.symm)
    rcases hs.2.eq_or_lt with h_eq | h2
    · rw [h_eq]
      have hlim_l : Tendsto ψ (𝓝[Ioo 0 ℓ] ℓ) (𝓝 (ψ ℓ)):=(hcont ℓ ⟨hℓ_pos.le, le_rfl⟩).mono Ioo_subset_Icc_self
      have hlim_r : Tendsto φ (𝓝[Ioo 0 ℓ] ℓ) (𝓝 (φ ℓ)):=hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ψ =ᶠ[𝓝[Ioo 0 ℓ] ℓ] φ:=eventually_of_mem self_mem_nhdsWithin hsol
      haveI : (𝓝[Ioo 0 ℓ] ℓ).NeBot:=right_nhdsWithin_Ioo_neBot hℓ_pos
      exact tendsto_nhds_unique hlim_l (hlim_r.congr' hev.symm)
    · exact hsol s ⟨h1, h2⟩
  have hφ0 : φ 0=0:=by rw [← hφ_eq 0 ⟨le_rfl, hℓ_pos.le⟩, h0]
  have hφℓ : φ ℓ = 0:=by rw [← hφ_eq ℓ ⟨hℓ_pos.le, le_rfl⟩, hψℓ]
  set α:=ω * (ℓ / 2)
  have hα_pos : 0 < α:=mul_pos hω_pos (by linarith)
  have hα_lt : α < π:=by
    have : ω * ℓ < 2*π:=by nlinarith [Real.pi_pos, hω_lt, hℓ_le]
    dsimp only [α]; linarith
  have hsum : (2*Real.cos α) • ψ (ℓ / 2)=0:=by
    have:=congrArg₂ (· + ·) hφ0 hφℓ
    dsimp only [φ] at this
    rw [show ω * (0 - ℓ / 2) = -α by dsimp only [α]; ring,
        show ω * (ℓ - ℓ / 2) = α by dsimp only [α]; ring,
        Real.cos_neg, Real.sin_neg] at this
    rw [show (2*Real.cos α) • ψ (ℓ / 2) =
      (Real.cos α • ψ (ℓ / 2)+(-(Real.sin α) / ω) • ψ' (ℓ / 2)) +
      (Real.cos α • ψ (ℓ / 2)+(Real.sin α / ω) • ψ' (ℓ / 2)) by
      rw [neg_div, neg_smul, two_mul, add_smul]; abel, this, add_zero]
  have hdiff : (2*Real.sin α / ω) • ψ' (ℓ / 2)=0:=by
    have:=congrArg₂ (· - ·) hφℓ hφ0
    dsimp only [φ] at this
    rw [show ω * (0 - ℓ / 2) = -α by dsimp only [α]; ring,
        show ω * (ℓ - ℓ / 2) = α by dsimp only [α]; ring,
        Real.cos_neg, Real.sin_neg] at this
    rw [show (2*Real.sin α / ω) • ψ' (ℓ / 2) =
      (Real.cos α • ψ (ℓ / 2)+(Real.sin α / ω) • ψ' (ℓ / 2)) -
      (Real.cos α • ψ (ℓ / 2)+(-(Real.sin α) / ω) • ψ' (ℓ / 2)) by
      rw [neg_div, neg_smul, show 2*Real.sin α / ω = Real.sin α / ω + Real.sin α / ω by ring, add_smul]; abel,
      this, sub_zero]
  have hsin_pos : 0 < Real.sin α:=Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hψ'_0 : ψ' (ℓ / 2)=0:=(smul_eq_zero.mp hdiff).resolve_left (by positivity)
  have hψ_ne : ψ (ℓ / 2) ≠ 0:=hnz (ℓ / 2) ⟨by linarith, by linarith⟩
  have hcos_0 : Real.cos α = 0:=by
    have:=(smul_eq_zero.mp hsum).resolve_right hψ_ne; linarith
  have hα_eq : α = π/2:=by
    rcases Real.cos_eq_zero_iff.mp hcos_0 with ⟨k, hk⟩
    have hk0 : k=0:=by
      have : -1 < (k : ℝ):=by nlinarith [Real.pi_pos, hk]
      have : (k : ℝ) < 1:=by nlinarith [Real.pi_pos, hk]
      have : -1 < k:=by exact_mod_cast (by assumption : (-1 : ℝ) < k)
      have : k < 1:=by exact_mod_cast (by assumption : (k : ℝ) < 1)
      omega
    subst hk0; simpa using hk
  have hval : ∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψ s) = ℓ • H1Per.signVec (ψ (ℓ / 2)):=by
    rw [integral_of_le hℓ_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have : ∫ s in Ioo 0 ℓ, H1Per.signVec (ψ s) = ∫ _ in Ioo 0 ℓ, H1Per.signVec (ψ (ℓ / 2)):=by
      refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => ?_
      rw [hsol s hs, hψ'_0, smul_zero, add_zero]
      have harg_lo : -(π/2) < ω * (s - ℓ / 2):=by
        have : -(ℓ / 2) < s - ℓ / 2:=by linarith [hs.1]
        have:=mul_lt_mul_of_pos_left this hω_pos
        linarith [show ω * (-(ℓ / 2)) = -α by dsimp only [α]; ring, hα_eq]
      have harg_hi : ω * (s - ℓ / 2) < π/2:=by
        have : s - ℓ / 2 < ℓ / 2:=by linarith [hs.2]
        have:=mul_lt_mul_of_pos_left this hω_pos
        linarith [show ω * (ℓ / 2) = α by rfl, hα_eq]
      exact H1Per.signVec_smul_pos (Real.cos_pos_of_mem_Ioo ⟨harg_lo, harg_hi⟩) _
    rw [this, setIntegral_const, Real.volume_real_Ioo_of_le hℓ_pos.le, sub_zero]
  rw [hval, norm_smul, Real.norm_of_nonneg hℓ_pos.le, H1Per.signVec_of_ne_zero hψ_ne,
    norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ_ne), mul_one] at hw_bd
  linarith
lemma el_regularity_Ioo {m : ℕ} {a b lam : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb2 : b ≤ 2*π)
    {ψs : H1Per m} {μ : EuclideanSpace ℝ (Fin m)}
    (hnz : ∀ s ∈ Ioo a b, ψs.eval s ≠ 0)
    (hvar_supp : ∀ (c d : ℝ) (v : H1Per m), a < c → c < d → d < b →
      (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
      (∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s)) -
        lam*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s)) =
      inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s))) :
    ∃ ψ' : ℝ → EuclideanSpace ℝ (Fin m),
      (∀ s ∈ Ioo a b, HasDerivAt ψs.eval (ψ' s) s) ∧
      (∀ s ∈ Ioo a b, HasDerivAt ψ' (-(lam • ψs.eval s)-forceTerm μ (ψs.eval s)) s):=by
  let f : ℝ → EuclideanSpace ℝ (Fin m):=fun s => lam • ψs.eval s+forceTerm μ (ψs.eval s)
  have hf_cont : ∀ c d, a < c → d < b → ContinuousOn f (Icc c d):=fun c d hca hdb s hs =>
    (((ψs.eval_continuous.continuousAt (x:=s)).const_smul lam).add
      (continuousAt_forceTerm ψs.eval_continuous.continuousAt (hnz s ⟨lt_of_lt_of_le hca hs.1, lt_of_le_of_lt hs.2 hdb⟩))).continuousWithinAt
  have hloc : ∀ c d, a < c → c < d → d < b →
      ∃ avg : EuclideanSpace ℝ (Fin m),
        (∀ s ∈ Icc c d, ψs.eval s = ψs.eval c + ∫ t in c..s, (avg - ∫ u in c..t, f u)) ∧
        (∀ s ∈ Ioo c d, HasDerivAt ψs.eval (avg - ∫ u in c..s, f u) s) ∧
        (∀ s ∈ Ioo c d, HasDerivAt (fun t => avg - ∫ u in c..t, f u) (-f s) s):=by
    intro c d hca hcd hdb
    have hg_cd : MemLp ψs.g 2 (volume.restrict (Ioc c d)) :=
      ψs.hg_mem.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc (ha0.trans hca.le) (hdb.le.trans hb2)) le_rfl)
    obtain ⟨avg, havg_ae⟩:=du_bois_reymond_Icc hcd hg_cd (hf_cont c d hca hdb) (fun h hh h0 => by
      let h0_ext : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo c d then h s else 0
      let h_per : ℝ → EuclideanSpace ℝ (Fin m):=perWrap h0_ext
      have hh0_mem : MemLp h0_ext 2 (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
        have hsub : Ioo c d ⊆ Ioc (0 : ℝ) (2*π):=fun s hs => ⟨lt_of_le_of_lt (ha0.trans hca.le) hs.1, (hs.2.le.trans hdb.le).trans hb2⟩
        have heq : h0_ext=Set.indicator (Ioo c d) h:=by ext s; simp [h0_ext, Set.indicator]
        rw [heq]
        exact (memLp_indicator_iff_restrict isOpen_Ioo.measurableSet).mpr
          (by rw [Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub]
              exact hh.mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl))
      have hh_per_mem : MemLp h_per 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) :=
        hh0_mem.ae_eq (perWrap_ae_eq h0_ext).symm
      have hv_prim : ∀ s ∈ Icc (0 : ℝ) (2*π),
          ∫ t in (0 : ℝ)..s, h_per t=if s ∈ Ioo c d then ∫ t in c..s, h t else 0:=by
        intro s hs
        rw [integral_of_le hs.1,
          MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) (perWrap_ae_eq h0_ext)),
          ← integral_of_le hs.1]
        have hi : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 2*π → IntervalIntegrable h0_ext volume u v:=fun u v hu huv hv =>
          (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr (IntegrableOn.mono_set (hh0_mem.integrable one_le_two) (Ioc_subset_Ioc hu hv))
        by_cases h1 : s ≤ c
        · have hnot : s ∉ Ioo c d:=fun hn => not_lt_of_ge h1 hn.1
          simp only [hnot, ↓reduceIte]
          rw [integral_of_le hs.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo 0 s, h0_ext t = ∫ _ in Ioo 0 s, (0 : EuclideanSpace ℝ (Fin m)) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [h0_ext]; rw [if_neg (fun hn => by linarith [ht.2, hn.1, h1])]
          rw [this, MeasureTheory.integral_zero]
        · push_neg at h1
          by_cases h2 : s < d
          · have hin : s ∈ Ioo c d:=⟨h1, h2⟩
            simp only [hin, ↓reduceIte]
            rw [← integral_add_adjacent_intervals (hi 0 c le_rfl (ha0.trans hca.le) ((hcd.le.trans hdb.le).trans hb2))
              (hi c s (ha0.trans hca.le) h1.le hs.2)]
            have hL : ∫ t in (0 : ℝ)..c, h0_ext t=0:=by
              rw [integral_of_le (ha0.trans hca.le), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              have : ∫ t in Ioo 0 c, h0_ext t = ∫ _ in Ioo 0 c, (0 : EuclideanSpace ℝ (Fin m)) :=
                setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                  dsimp only [h0_ext]; rw [if_neg (fun hn => by linarith [ht.2, hn.1])]
              rw [this, MeasureTheory.integral_zero]
            have hR : ∫ t in c..s, h0_ext t = ∫ t in c..s, h t:=by
              rw [integral_of_le h1.le, integral_of_le h1.le,
                Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                dsimp only [h0_ext]; rw [if_pos ⟨ht.1, ht.2.trans h2⟩]
            rw [hL, zero_add, hR]
          · push_neg at h2
            have hnot : s ∉ Ioo c d:=fun hn => not_lt_of_ge h2 hn.2
            simp only [hnot, ↓reduceIte]
            rw [← integral_add_adjacent_intervals (hi 0 c le_rfl (ha0.trans hca.le) ((hcd.le.trans hdb.le).trans hb2))
                  (hi c s (ha0.trans hca.le) (hcd.le.trans h2) hs.2),
                ← integral_add_adjacent_intervals (hi c d (ha0.trans hca.le) hcd.le (hdb.le.trans hb2))
                  (hi d s ((ha0.trans hca.le).trans hcd.le) h2 hs.2)]
            have hL : ∫ t in (0 : ℝ)..c, h0_ext t=0:=by
              rw [integral_of_le (ha0.trans hca.le), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              have : ∫ t in Ioo 0 c, h0_ext t = ∫ _ in Ioo 0 c, (0 : EuclideanSpace ℝ (Fin m)) :=
                setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                  dsimp only [h0_ext]; rw [if_neg (fun hn => by linarith [ht.2, hn.1])]
              rw [this, MeasureTheory.integral_zero]
            have hM : ∫ t in c..d, h0_ext t=0:=by
              rw [integral_of_le hcd.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              have : ∫ t in Ioo c d, h0_ext t = ∫ t in Ioo c d, h t :=
                setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by dsimp only [h0_ext]; rw [if_pos ht]
              rw [this, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hcd.le, h0]
            have hR : ∫ t in d..s, h0_ext t=0:=by
              rw [integral_of_le h2, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              have : ∫ t in Ioo d s, h0_ext t = ∫ _ in Ioo d s, (0 : EuclideanSpace ℝ (Fin m)) :=
                setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                  dsimp only [h0_ext]; rw [if_neg (fun hn => by linarith [ht.1, hn.2])]
              rw [this, MeasureTheory.integral_zero]
            rw [hL, hM, hR, add_zero, add_zero]
      let v : H1Per m :=
        { ψ₀:=0
          g:=h_per
          hg_per:=perWrap_periodic h0_ext
          hg_mem:=hh_per_mem
          hmean:=by
            have h:=hv_prim (2*π) ⟨Real.two_pi_pos.le, le_rfl⟩
            rwa [if_neg (fun hn => by linarith [hn.2, hdb, hb2])] at h }
      have hv_eval : ∀ s ∈ Icc (0 : ℝ) (2*π), v.eval s=if s ∈ Ioo c d then ∫ t in c..s, h t else 0 :=
        fun s hs => by change 0 + ∫ t in (0 : ℝ)..s, h_per t=_; rw [zero_add, hv_prim s hs]
      have hvar:=hvar_supp c d v hca hcd hdb (fun s hs hnot => by rw [hv_eval s hs, if_neg hnot])
      have hg_eq : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s) = ∫ s in c..d, inner ℝ (ψs.g s) (h s):=by
        rw [integral_of_le Real.two_pi_pos.le, integral_of_le hcd.le]
        have heq_ae : (fun s => inner ℝ (ψs.g s) (h_per s)) =ᵐ[volume.restrict (Ioc 0 (2*π))]
            Set.indicator (Ioo c d) (fun s => inner ℝ (ψs.g s) (h s)):=by
          filter_upwards [perWrap_ae_eq h0_ext] with s hs
          change inner ℝ (ψs.g s) (perWrap h0_ext s)=_; rw [hs]
          by_cases hin : s ∈ Ioo c d
          · dsimp only [h0_ext]; rw [if_pos hin, Set.indicator_of_mem hin]
          · dsimp only [h0_ext]; rw [if_neg hin, Set.indicator_of_notMem hin, inner_zero_right]
        rw [MeasureTheory.integral_congr_ae heq_ae, MeasureTheory.integral_indicator isOpen_Ioo.measurableSet,
          Measure.restrict_restrict isOpen_Ioo.measurableSet,
          inter_eq_self_of_subset_left (show Ioo c d ⊆ Ioc 0 (2*π) from fun s hs => ⟨lt_of_le_of_lt (ha0.trans hca.le) hs.1, (hs.2.le.trans hdb.le).trans hb2⟩),
          Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hrhs_eq : lam*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s)) +
          inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)) =
          ∫ s in c..d, inner ℝ (f s) (∫ t in c..s, h t):=by
        have h1 : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s) =
            ∫ s in c..d, inner ℝ (ψs.eval s) (∫ t in c..s, h t):=by
          rw [integral_of_le Real.two_pi_pos.le, integral_of_le hcd.le]
          conv_rhs => rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have heq : ∫ s in Ioc 0 (2*π), inner ℝ (ψs.eval s) (v.eval s) =
              ∫ s in Ioo c d, inner ℝ (ψs.eval s) (∫ t in c..s, h t):=by
            have heq_f : ∀ s ∈ Ioc 0 (2*π), inner ℝ (ψs.eval s) (v.eval s) =
                Set.indicator (Ioo c d) (fun s => inner ℝ (ψs.eval s) (∫ t in c..s, h t)) s:=fun s hs => by
              rw [hv_eval s (Ioc_subset_Icc_self hs)]
              by_cases hin : s ∈ Ioo c d <;> simp [hin, Set.indicator]
            rw [setIntegral_congr_fun measurableSet_Ioc heq_f,
              MeasureTheory.integral_indicator isOpen_Ioo.measurableSet, Measure.restrict_restrict isOpen_Ioo.measurableSet,
              inter_eq_self_of_subset_left (show Ioo c d ⊆ Ioc 0 (2*π) from fun s hs => ⟨lt_of_le_of_lt (ha0.trans hca.le) hs.1, (hs.2.le.trans hdb.le).trans hb2⟩)]
          exact heq
        have h2 : inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)) =
            ∫ s in c..d, inner ℝ (forceTerm μ (ψs.eval s)) (∫ t in c..s, h t):=by
          have hds_c : ContinuousOn (fun s => dSign (ψs.eval s) (v.eval s)) (Icc c d) :=
            fun s hs => (continuousAt_dSign ψs.eval_continuous.continuousAt v.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hca hs.1, lt_of_le_of_lt hs.2 hdb⟩)).continuousWithinAt
          have hclm:=(innerSL ℝ μ).intervalIntegral_comp_comm (hds_c.intervalIntegrable_of_Icc (μ:=volume) hcd.le)
          rw [show inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)) =
            ∫ s in c..d, inner ℝ μ (dSign (ψs.eval s) (v.eval s)) by simpa [innerSL_apply_apply] using hclm.symm]
          rw [integral_of_le hcd.le, integral_of_le hcd.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
            rw [dSign_self_adjoint, hv_eval s ⟨(ha0.trans hca.le).trans hs.1.le, (hs.2.le.trans hdb.le).trans hb2⟩, if_pos hs]
        rw [h1, h2, ← intervalIntegral.integral_const_mul]
        have hprim_c : ContinuousOn (fun s => ∫ t in c..s, h t) (Icc c d):=by
          have hh_int : IntegrableOn h (uIcc c d) volume:=by
            rw [uIcc_of_le hcd.le, IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
            exact hh.integrable one_le_two
          have:=continuousOn_primitive_interval (μ:=volume) hh_int
          rwa [uIcc_of_le hcd.le] at this
        have hi1 : IntervalIntegrable (fun s => lam*inner ℝ (ψs.eval s) (∫ t in c..s, h t)) volume c d :=
          (continuousOn_const.mul (ψs.eval_continuous.continuousOn.inner hprim_c)).intervalIntegrable_of_Icc hcd.le
        have hi2 : IntervalIntegrable (fun s => inner ℝ (forceTerm μ (ψs.eval s)) (∫ t in c..s, h t)) volume c d:=by
          have hft_c : ContinuousOn (fun s => forceTerm μ (ψs.eval s)) (Icc c d):=fun s hs =>
            (continuousAt_forceTerm ψs.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hca hs.1, lt_of_le_of_lt hs.2 hdb⟩)).continuousWithinAt
          exact (hft_c.inner hprim_c).intervalIntegrable_of_Icc hcd.le
        rw [← intervalIntegral.integral_add hi1 hi2]
        refine integral_congr fun s _ => ?_
        dsimp only [f]; rw [inner_add_left, real_inner_smul_left]
      linarith [hvar, hg_eq, hrhs_eq])
    have hF_d : ∀ s ∈ Ioo c d, HasDerivAt (fun t => ∫ u in c..t, f u) (f s) s:=fun s hs => by
      have hf_c : ContinuousOn f (Icc c d):=hf_cont c d hca hdb
      have hsm : StronglyMeasurableAtFilter f (𝓝 s) volume:=by
        have:=hf_c.stronglyMeasurableAtFilter_nhdsWithin (μ:=volume) measurableSet_Icc s
        rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs.1 hs.2)] at this
      exact integral_hasDerivAt_right
        ((hf_c.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        hsm (hf_c.continuousAt (Icc_mem_nhds hs.1 hs.2))
    have hψ_eq : ∀ s ∈ Icc c d, ψs.eval s = ψs.eval c + ∫ t in c..s, (avg - ∫ u in c..t, f u):=fun s hs => by
      have:=ψs.eval_sub c s
      have heq_int : ∫ t in c..s, ψs.g t = ∫ t in c..s, (avg - ∫ u in c..t, f u):=by
        rw [integral_of_le hs.1, integral_of_le hs.1]
        exact MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) havg_ae)
      rw [heq_int] at this; exact eq_add_of_sub_eq' this
    have hψ'_cont : ContinuousOn (fun t => avg - ∫ u in c..t, f u) (Icc c d):=by
      have hprim:=continuousOn_primitive_interval (μ:=volume)
        (by rw [uIcc_of_le hcd.le]; exact (hf_cont c d hca hdb).integrableOn_Icc)
      rw [uIcc_of_le hcd.le] at hprim
      exact continuousOn_const.sub hprim
    refine ⟨avg, hψ_eq, fun s hs => ?_, fun s hs => ?_⟩
    · have hd:=integral_hasDerivAt_right
        ((hψ'_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        (hψ'_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s |>.filter_mono
          (by rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs.1 hs.2)]))
        (hψ'_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
      have hev : ψs.eval =ᶠ[𝓝 s] fun x => ψs.eval c + ∫ t in c..x, (avg - ∫ u in c..t, f u) :=
        eventually_of_mem (Icc_mem_nhds hs.1 hs.2) hψ_eq
      exact (hd.const_add (ψs.eval c)).congr_of_eventuallyEq hev
    · exact ((hF_d s hs).const_sub avg).congr_deriv (by simp)
  refine ⟨deriv ψs.eval, fun s hs => ?_, fun s hs => ?_⟩
  · let c:=(a+s)/2
    let d:=(s+b)/2
    have hca : a < c:=by dsimp only [c]; linarith [hs.1]
    have hcd : c < d:=by dsimp only [c, d]; linarith [hs.1, hs.2]
    have hdb : d < b:=by dsimp only [d]; linarith [hs.2]
    obtain ⟨avg, _, hd1, _⟩:=hloc c d hca hcd hdb
    have hs_cd : s ∈ Ioo c d:=⟨by dsimp only [c]; linarith [hs.1], by dsimp only [d]; linarith [hs.2]⟩
    have h:=hd1 s hs_cd
    rw [h.deriv]; exact h
  · let c:=(a+s)/2
    let d:=(s+b)/2
    have hca : a < c:=by dsimp only [c]; linarith [hs.1]
    have hcd : c < d:=by dsimp only [c, d]; linarith [hs.1, hs.2]
    have hdb : d < b:=by dsimp only [d]; linarith [hs.2]
    obtain ⟨avg, _, hd1, hd2⟩:=hloc c d hca hcd hdb
    have hs_cd : s ∈ Ioo c d:=⟨by dsimp only [c]; linarith [hs.1], by dsimp only [d]; linarith [hs.2]⟩
    have hev : deriv ψs.eval =ᶠ[𝓝 s] fun t => avg - ∫ u in c..t, f u :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hs_cd) fun t ht => (hd1 t ht).deriv
    exact ((hd2 s hs_cd).congr_of_eventuallyEq hev).congr_deriv (by dsimp only [f]; abel)
end ELComplete
private def H1Per.add {m : ℕ} (u v : H1Per m) : H1Per m :=
  { ψ₀:=u.ψ₀+v.ψ₀
    g:=fun s => u.g s+v.g s
    hg_per:=fun s => by dsimp only; rw [u.hg_per s, v.hg_per s]
    hg_mem:=u.hg_mem.add v.hg_mem
    hmean:=by
      rw [intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr u.hg_int_Ioc)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr v.hg_int_Ioc),
        u.hmean, v.hmean, add_zero] }
private lemma H1Per.add_eval {m : ℕ} (u v : H1Per m) (s : ℝ) :
    (H1Per.add u v).eval s=u.eval s+v.eval s:=by
  change (u.ψ₀+v.ψ₀) + ∫ x in (0 : ℝ)..s, (u.g x+v.g x)=_
  rw [intervalIntegral.integral_add (u.hg_int_any 0 s) (v.hg_int_any 0 s)]
  simp only [H1Per.eval]; abel
section ELTheorems
lemma el_caseA_full {m : ℕ} (hm : 1 ≤ m) {ψs : H1Per m}
    (hadm : ψs.Admissible) (hlt : ψs.energy < 1) (hpos : 0 < ψs.energy)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    (hnz : ∀ s, ψs.eval s ≠ 0) :
    ∃ (μ : EuclideanSpace ℝ (Fin m)) (ψ' : ℝ → EuclideanSpace ℝ (Fin m)) (E : ℝ),
      μ ≠ 0 ∧
      Function.Periodic ψ' (2*π) ∧
      (∀ s, HasDerivAt ψs.eval (ψ' s) s) ∧
      (∀ s, HasDerivAt ψ' (-(ψs.energy • ψs.eval s)-forceTerm μ (ψs.eval s)) s) ∧
      (∫ s in (0 : ℝ)..2*π, H1Per.signVec (ψs.eval s)=0) ∧
      (∀ s, (1/2)*‖ψ' s‖ ^ 2+(ψs.energy/2)*‖ψs.eval s‖ ^ 2 +
        inner ℝ μ (H1Per.signVec (ψs.eval s))=E):=by
  have h2pi:=Real.two_pi_pos
  have hmean0 : ∫ s in (0 : ℝ)..2*π, H1Per.signVec (ψs.eval s)=0:=by
    obtain ⟨_, u, _, _, husgn, huint⟩:=hadm
    rw [integral_of_le h2pi.le] at huint ⊢
    rw [← huint]
    exact MeasureTheory.integral_congr_ae (husgn.mono fun s hs => (hs (hnz s)).symm)
  obtain ⟨w, c₀, d₀, hc₀, hc₀d₀, hd₀, hw_supp, hw_int⟩ :=
    dSign_integral_surj hm h2pi le_rfl ψs (fun s _ => hnz s) hmean0
  let L2 : H1Per m → ℝ:=fun v =>
    (∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s)) -
    ψs.energy*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s))
  let μ : EuclideanSpace ℝ (Fin m):=∑ i : Fin m, L2 (w i) • EuclideanSpace.single i (1 : ℝ)
  have hreg_shift : ∀ t₀ : ℝ,
      ∀ s ∈ Ioo (0 : ℝ) (2*π),
        HasDerivAt (ψs.shift t₀).eval (deriv (ψs.shift t₀).eval s) s ∧
        HasDerivAt (deriv (ψs.shift t₀).eval)
          (-(ψs.energy • (ψs.shift t₀).eval s)-forceTerm μ ((ψs.shift t₀).eval s)) s:=by
    intro t₀
    have hEL : ∀ (c d : ℝ) (v : H1Per m), 0 < c → c < d → d < 2*π →
        (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
        (∫ s in (0 : ℝ)..2*π, inner ℝ ((ψs.shift t₀).g s) (v.g s)) -
          ψs.energy*(∫ s in (0 : ℝ)..2*π, inner ℝ ((ψs.shift t₀).eval s) (v.eval s)) =
        inner ℝ μ (∫ s in c..d, dSign ((ψs.shift t₀).eval s) (v.eval s)):=by
      intro c d v hc hcd hd hv_supp
      have hstep:=banach_multiplier_step (c:=0) (d:=2*π) le_rfl h2pi le_rfl hadm hmin
        (fun s _ => hnz s) w
        (fun i s hs hnot => hw_supp i s hs (fun hin => hnot ⟨lt_trans hc₀ hin.1, lt_trans hin.2 hd₀⟩))
        (fun i => by
          have hds_c : ContinuousOn (fun s => dSign (ψs.eval s) ((w i).eval s)) (Icc 0 (2*π)) :=
            fun s _ => (continuousAt_dSign ψs.eval_continuous.continuousAt (w i).eval_continuous.continuousAt (hnz s)).continuousWithinAt
          have hi : ∀ u x, 0 ≤ u → u ≤ x → x ≤ 2*π →
              IntervalIntegrable (fun s => dSign (ψs.eval s) ((w i).eval s)) volume u x:=fun u x hu hux hx =>
            (hds_c.mono (Icc_subset_Icc hu hx)).intervalIntegrable_of_Icc hux
          rw [← integral_add_adjacent_intervals (hi 0 c₀ le_rfl hc₀.le (hc₀d₀.le.trans hd₀.le))
                (hi c₀ (2*π) hc₀.le (hc₀d₀.le.trans hd₀.le) le_rfl),
              ← integral_add_adjacent_intervals (hi c₀ d₀ hc₀.le hc₀d₀.le hd₀.le)
                (hi d₀ (2*π) (hc₀.le.trans hc₀d₀.le) hd₀.le le_rfl)]
          have hL0 : ∫ s in (0 : ℝ)..c₀, dSign (ψs.eval s) ((w i).eval s)=0 :=
            (integral_congr fun s hs => by
              rw [uIcc_of_le hc₀.le] at hs
              rw [hw_supp i s ⟨hs.1, hs.2.trans (hc₀d₀.le.trans hd₀.le)⟩ (fun h => not_lt_of_ge hs.2 h.1)]; simp [dSign]).trans
              intervalIntegral.integral_zero
          have hR0 : ∫ s in d₀..2*π, dSign (ψs.eval s) ((w i).eval s)=0 :=
            (integral_congr fun s hs => by
              rw [uIcc_of_le hd₀.le] at hs
              rw [hw_supp i s ⟨(hc₀.le.trans hc₀d₀.le).trans hs.1, hs.2⟩ (fun h => not_lt_of_ge hs.1 h.2)]; simp [dSign]).trans
              intervalIntegral.integral_zero
          rw [hL0, hR0, zero_add, add_zero, hw_int i])
        (v.shift (-t₀))
        (fun _ hs hnot => absurd hs hnot)
      have hL2_shift : L2 (v.shift (-t₀)) =
          (∫ s in (0 : ℝ)..2*π, inner ℝ ((ψs.shift t₀).g s) (v.g s)) -
          ψs.energy*(∫ s in (0 : ℝ)..2*π, inner ℝ ((ψs.shift t₀).eval s) (v.eval s)):=by
        dsimp only [L2]
        have h1 : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g (s-t₀)) =
            ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g (s+t₀)) (v.g s):=by
          have hc:=integral_comp_add_right (fun x => inner ℝ (ψs.g x) (v.g (x-t₀))) t₀ (a:=0) (b:=2*π)
          have hp : Function.Periodic (fun x => inner ℝ (ψs.g x) (v.g (x-t₀))) (2*π):=fun x => by
            simp [ψs.hg_per x, show x+2*π-t₀=(x-t₀)+2*π by ring, v.hg_per (x-t₀)]
          rw [zero_add, add_comm (2*π) t₀, hp.intervalIntegral_add_eq t₀ 0, zero_add] at hc
          simpa [add_sub_cancel_right] using hc.symm
        have h2 : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval (s-t₀)) =
            ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval (s+t₀)) (v.eval s):=by
          have hc:=integral_comp_add_right (fun x => inner ℝ (ψs.eval x) (v.eval (x-t₀))) t₀ (a:=0) (b:=2*π)
          have hp : Function.Periodic (fun x => inner ℝ (ψs.eval x) (v.eval (x-t₀))) (2*π):=fun x => by
            simp [ψs.eval_periodic x, show x+2*π-t₀=(x-t₀)+2*π by ring, v.eval_periodic (x-t₀)]
          rw [zero_add, add_comm (2*π) t₀, hp.intervalIntegral_add_eq t₀ 0, zero_add] at hc
          simpa [add_sub_cancel_right] using hc.symm
        have h1' : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) ((v.shift (-t₀)).g s) =
            ∫ s in (0 : ℝ)..2*π, inner ℝ ((ψs.shift t₀).g s) (v.g s):=by
          have hg_eq : ∀ s, (v.shift (-t₀)).g s=v.g (s-t₀):=fun s => by simp [H1Per.shift, sub_eq_add_neg]
          simp_rw [hg_eq]; exact h1
        have h2' : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) ((v.shift (-t₀)).eval s) =
            ∫ s in (0 : ℝ)..2*π, inner ℝ ((ψs.shift t₀).eval s) (v.eval s):=by
          have hv_eq : ∀ s, (v.shift (-t₀)).eval s=v.eval (s-t₀):=fun s => by simp [H1Per.shift_eval, sub_eq_add_neg]
          have hψ_eq : ∀ s, (ψs.shift t₀).eval s = ψs.eval (s+t₀):=fun s => H1Per.shift_eval ψs t₀ s
          simp_rw [hv_eq, hψ_eq]; exact h2
        rw [h1', h2']
      have hT_shift : ∫ s in (0 : ℝ)..2*π, dSign (ψs.eval s) ((v.shift (-t₀)).eval s) =
          ∫ s in c..d, dSign ((ψs.shift t₀).eval s) (v.eval s):=by
        have hc_s : ∫ s in (0 : ℝ)..2*π, dSign (ψs.eval s) (v.eval (s-t₀)) =
            ∫ s in (0 : ℝ)..2*π, dSign (ψs.eval (s+t₀)) (v.eval s):=by
          have hp : Function.Periodic (fun x => dSign (ψs.eval x) (v.eval (x-t₀))) (2*π):=fun x => by
            simp [ψs.eval_periodic x, show x+2*π-t₀=(x-t₀)+2*π by ring, v.eval_periodic (x-t₀)]
          have hc:=integral_comp_add_right (fun x => dSign (ψs.eval x) (v.eval (x-t₀))) t₀ (a:=0) (b:=2*π)
          rw [zero_add, add_comm (2*π) t₀, hp.intervalIntegral_add_eq t₀ 0, zero_add] at hc
          simpa [add_sub_cancel_right] using hc.symm
        simp_rw [H1Per.shift_eval, show ∀ s, s + -t₀=s-t₀ by intro s; ring] at *
        rw [hc_s]
        have hds_c : ContinuousOn (fun s => dSign (ψs.eval (s+t₀)) (v.eval s)) (Icc 0 (2*π)):=fun s _ =>
          (continuousAt_dSign (ψs.eval_continuous.continuousAt.comp (continuousAt_id.add continuousAt_const))
            v.eval_continuous.continuousAt (hnz (s+t₀))).continuousWithinAt
        have hi : ∀ u x, 0 ≤ u → u ≤ x → x ≤ 2*π →
            IntervalIntegrable (fun s => dSign (ψs.eval (s+t₀)) (v.eval s)) volume u x:=fun u x hu hux hx =>
          (hds_c.mono (Icc_subset_Icc hu hx)).intervalIntegrable_of_Icc hux
        rw [← integral_add_adjacent_intervals (hi 0 c le_rfl hc.le (hcd.le.trans hd.le))
              (hi c (2*π) hc.le (hcd.le.trans hd.le) le_rfl),
            ← integral_add_adjacent_intervals (hi c d hc.le hcd.le hd.le)
              (hi d (2*π) (hc.le.trans hcd.le) hd.le le_rfl)]
        have hL0 : ∫ s in (0 : ℝ)..c, dSign (ψs.eval (s+t₀)) (v.eval s)=0 :=
          (integral_congr fun s hs => by
            rw [uIcc_of_le hc.le] at hs
            rw [hv_supp s ⟨hs.1, hs.2.trans (hcd.le.trans hd.le)⟩ (fun h => not_lt_of_ge hs.2 h.1)]; simp [dSign]).trans
            intervalIntegral.integral_zero
        have hR0 : ∫ s in d..2*π, dSign (ψs.eval (s+t₀)) (v.eval s)=0 :=
          (integral_congr fun s hs => by
            rw [uIcc_of_le hd.le] at hs
            rw [hv_supp s ⟨(hc.le.trans hcd.le).trans hs.1, hs.2⟩ (fun h => not_lt_of_ge hs.1 h.2)]; simp [dSign]).trans
            intervalIntegral.integral_zero
        rw [hL0, hR0, zero_add, add_zero]
      rw [← hL2_shift, ← hT_shift]; exact hstep
    obtain ⟨ψ', hd1, hd2⟩:=el_regularity_Ioo le_rfl h2pi le_rfl (fun s _ => by rw [H1Per.shift_eval]; exact hnz (s+t₀)) hEL
    intro s hs
    have hd1_eq : ψ' s=deriv (ψs.shift t₀).eval s:=(hd1 s hs).deriv.symm
    have hev : ψ' =ᶠ[𝓝 s] deriv (ψs.shift t₀).eval :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => (hd1 t ht).deriv.symm
    exact ⟨hd1_eq ▸ hd1 s hs, (hd2 s hs).congr_of_eventuallyEq hev.symm⟩
  have hd1_all : ∀ s, HasDerivAt ψs.eval (deriv ψs.eval s) s:=fun s => by
    let k : ℤ:=⌊s/(2*π)⌋
    set r:=s-k*(2*π)
    have hr_mem : r ∈ Ico (0 : ℝ) (2*π):=by
      have h1:=(le_div_iff₀ h2pi).mp (Int.floor_le (s/(2*π)))
      have h2:=(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (s/(2*π)))
      exact ⟨by linarith, by linarith⟩
    have hper_eq : ∀ x, ψs.eval (x+k*(2*π)) = ψs.eval x:=fun x => ψs.eval_periodic.int_mul k x
    have hr_hd : HasDerivAt ψs.eval (deriv ψs.eval r) r:=by
      rcases hr_mem.1.eq_or_lt with h0 | hpos_r
      · have h:=(hreg_shift (-π) (r+π) ⟨by linarith, by linarith [Real.pi_pos]⟩).1
        have heq : (ψs.shift (-π)).eval=fun x => ψs.eval (x-π):=by
          ext x; simp [H1Per.shift_eval, sub_eq_add_neg]
        rw [heq] at h
        have hcomp:=HasDerivAt.scomp (𝕜:=ℝ) r h ((hasDerivAt_id r).add_const π)
        simp only [Function.comp_def, add_sub_cancel_right, one_smul] at hcomp
        exact hcomp.congr_deriv hcomp.deriv.symm
      · have h:=(hreg_shift 0 r ⟨hpos_r, hr_mem.2⟩).1
        have heq : (ψs.shift 0).eval = ψs.eval:=by ext x; simp [H1Per.shift_eval]
        rwa [heq] at h
    have hcomp:=HasDerivAt.scomp (𝕜:=ℝ) s hr_hd ((hasDerivAt_id s).sub_const (k*(2*π)))
    have heq_f : (fun x => ψs.eval (x-k*(2*π))) = ψs.eval:=by
      funext x
      have hp:=ψs.eval_periodic.int_mul (-k) x
      have hx : x-(k : ℝ)*(2*π)=x+((-k : ℤ) : ℝ)*(2*π):=by push_cast; ring
      rw [hx]; exact hp
    have hcomp' : HasDerivAt ψs.eval (deriv ψs.eval r) s:=by
      have hc:=hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x => (congrFun heq_f x).symm)
      simpa only [Function.comp_def, id_eq, one_smul] using hc
    exact hcomp'.congr_deriv hcomp'.deriv.symm
  have hd2_all : ∀ s, HasDerivAt (deriv ψs.eval) (-(ψs.energy • ψs.eval s)-forceTerm μ (ψs.eval s)) s:=fun s => by
    let k : ℤ:=⌊s/(2*π)⌋
    set r:=s-k*(2*π)
    have hr_mem : r ∈ Ico (0 : ℝ) (2*π):=by
      have h1:=(le_div_iff₀ h2pi).mp (Int.floor_le (s/(2*π)))
      have h2:=(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (s/(2*π)))
      exact ⟨by linarith, by linarith⟩
    have hd_per : Function.Periodic (deriv ψs.eval) (2*π):=fun x => by
      have:=congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin m) => deriv f x) (funext ψs.eval_periodic)
      simpa [deriv_comp_add_const] using this
    have hr_hd2 : HasDerivAt (deriv ψs.eval) (-(ψs.energy • ψs.eval r)-forceTerm μ (ψs.eval r)) r:=by
      rcases hr_mem.1.eq_or_lt with h0 | hpos_r
      · have h:=(hreg_shift (-π) (r+π) ⟨by linarith, by linarith [Real.pi_pos]⟩).2
        have heq : deriv (ψs.shift (-π)).eval=fun x => deriv ψs.eval (x-π):=by
          ext x
          have : (ψs.shift (-π)).eval=fun y => ψs.eval (y-π):=by ext y; simp [H1Per.shift_eval, sub_eq_add_neg]
          rw [this, deriv_comp_sub_const]
        rw [heq] at h
        have hcomp:=HasDerivAt.scomp (𝕜:=ℝ) r h ((hasDerivAt_id r).add_const π)
        simpa [Function.comp_def, H1Per.shift_eval, add_sub_cancel_right, one_smul] using hcomp
      · have h:=(hreg_shift 0 r ⟨hpos_r, hr_mem.2⟩).2
        have heq : (ψs.shift 0).eval = ψs.eval:=by ext x; simp [H1Per.shift_eval]
        simpa [heq] using h
    have hcomp:=HasDerivAt.scomp (𝕜:=ℝ) s hr_hd2 ((hasDerivAt_id s).sub_const (k*(2*π)))
    have heq_f : (fun x => deriv ψs.eval (x-k*(2*π)))=deriv ψs.eval:=by
      funext x
      have hp:=hd_per.int_mul (-k) x
      have hx : x-(k : ℝ)*(2*π)=x+((-k : ℤ) : ℝ)*(2*π):=by push_cast; ring
      rw [hx]; exact hp
    have heq_r : ψs.eval r = ψs.eval s:=by
      have hp:=ψs.eval_periodic.int_mul (-k) s
      rwa [show s+((-k : ℤ) : ℝ)*(2*π)=r by dsimp only [r]; push_cast; ring] at hp
    simpa [Function.comp_def, heq_f, heq_r, one_smul] using hcomp
  have hμ_ne : μ ≠ 0:=by
    intro h0
    refine el_zero_force_periodic hpos hlt ψs.eval_periodic hd1_all
      (fun s => by simpa [h0, forceTerm] using hd2_all s) ⟨0, hnz 0⟩
  have hd_per : Function.Periodic (deriv ψs.eval) (2*π):=fun x => by
    have:=congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin m) => deriv f x) (funext ψs.eval_periodic)
    simpa [deriv_comp_add_const] using this
  obtain ⟨E, hE⟩:=el_energy_const (a := -(2*π)) (b:=4*π)
    (fun s _ => hd1_all s) (fun s _ => hd2_all s) (fun s _ => hnz s)
  have hE_all : ∀ s, (1/2)*‖deriv ψs.eval s‖ ^ 2+(ψs.energy/2)*‖ψs.eval s‖ ^ 2 +
      inner ℝ μ (H1Per.signVec (ψs.eval s))=E:=fun s => by
    let k : ℤ:=⌊s/(2*π)⌋
    have h1:=(le_div_iff₀ h2pi).mp (Int.floor_le (s/(2*π)))
    have h2:=(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (s/(2*π)))
    have hrm : s-k*(2*π) ∈ Ioo (-(2*π)) (4*π):=⟨by nlinarith, by nlinarith⟩
    have h1s : ψs.eval (s-k*(2*π)) = ψs.eval s:=by
      have hp:=ψs.eval_periodic.int_mul (-k) s
      rwa [show s+((-k : ℤ) : ℝ)*(2*π)=s-(k : ℝ)*(2*π) by push_cast; ring] at hp
    have h2s : deriv ψs.eval (s-k*(2*π))=deriv ψs.eval s:=by
      have hp:=hd_per.int_mul (-k) s
      rwa [show s+((-k : ℤ) : ℝ)*(2*π)=s-(k : ℝ)*(2*π) by push_cast; ring] at hp
    have:=hE (s-k*(2*π)) hrm
    rwa [h1s, h2s] at this
  exact ⟨μ, deriv ψs.eval, E, hμ_ne, hd_per, hd1_all, hd2_all, hmean0, hE_all⟩
set_option maxHeartbeats 800000 in
lemma el_caseB_interval {m : ℕ} (hm : 1 ≤ m) {ℓ : ℝ} (hℓ_gt : π < ℓ) (hℓ_le : ℓ ≤ 2*π)
    {ψs : H1Per m} (hadm : ψs.Admissible) (hlt : ψs.energy < 1) (hpos : 0 < ψs.energy)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    (hnz : ∀ s ∈ Ioo 0 ℓ, ψs.eval s ≠ 0)
    (hzero : ∀ s ∈ Icc ℓ (2*π), ψs.eval s=0)
    (hψ0 : ψs.eval 0=0) :
    ∃ (μ : EuclideanSpace ℝ (Fin m)) (ψ' : ℝ → EuclideanSpace ℝ (Fin m)) (E : ℝ),
      μ ≠ 0 ∧
      (∀ s ∈ Ioo 0 ℓ, HasDerivAt ψs.eval (ψ' s) s) ∧
      (∀ s ∈ Ioo 0 ℓ, HasDerivAt ψ' (-(ψs.energy • ψs.eval s)-forceTerm μ (ψs.eval s)) s) ∧
      (∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψs.eval s) = -(2*π - ℓ) • H1Per.signVec μ) ∧
      (∀ s ∈ Ioo 0 ℓ, (1/2)*‖ψ' s‖ ^ 2+(ψs.energy/2)*‖ψs.eval s‖ ^ 2 +
        inner ℝ μ (H1Per.signVec (ψs.eval s))=E):=by
  have h2pi:=Real.two_pi_pos
  have hℓ_pos : 0 < ℓ:=lt_trans Real.pi_pos hℓ_gt
  set w₀ : EuclideanSpace ℝ (Fin m):=∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψs.eval s)
  have hw₀_bd : ‖w₀‖ ≤ 2*π - ℓ:=by
    obtain ⟨_, u, hum, hubd, husgn, huint⟩:=hadm
    have hu_int : IntervalIntegrable u volume 0 (2*π) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
        ((MemLp.of_bound hum 1 hubd).integrable one_le_two)
    have hsplit : (∫ s in (0 : ℝ)..ℓ, u s) + ∫ s in ℓ..2*π, u s=0:=by
      rw [integral_add_adjacent_intervals
        (hu_int.mono_set (by rw [uIcc_of_le hℓ_pos.le, uIcc_of_le h2pi.le]; exact Icc_subset_Icc_right hℓ_le))
        (hu_int.mono_set (by rw [uIcc_of_le hℓ_le, uIcc_of_le h2pi.le]; exact Icc_subset_Icc_left hℓ_pos.le)),
        huint]
    have h1 : ∫ s in (0 : ℝ)..ℓ, u s=w₀:=by
      dsimp only [w₀]
      rw [integral_of_le hℓ_pos.le, integral_of_le hℓ_pos.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono (Measure.restrict_mono (show Ioo 0 ℓ ⊆ Ioc 0 (2*π) from fun s hs => ⟨hs.1, hs.2.le.trans hℓ_le⟩) le_rfl) husgn] with s hsm hs
      exact hs (hnz s hsm)
    have hbd : ‖∫ s in ℓ..2*π, u s‖ ≤ 2*π - ℓ:=by
      rw [integral_of_le hℓ_le]
      calc ‖∫ s in Ioc ℓ (2*π), u s‖ ≤ ∫ s in Ioc ℓ (2*π), ‖u s‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc ℓ (2*π), (1 : ℝ) :=
            MeasureTheory.integral_mono_ae
              (IntegrableOn.mono_set ((MemLp.of_bound hum 1 hubd).integrable one_le_two).norm (Ioc_subset_Ioc_left hℓ_pos.le))
              (integrableOn_const (hs:=measure_Ioc_lt_top.ne))
              (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_left hℓ_pos.le) le_rfl) hubd)
        _=2*π - ℓ:=by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hℓ_le, smul_eq_mul, mul_one]
    have heq : w₀ = -(∫ s in ℓ..2*π, u s):=eq_neg_of_add_eq_zero_left (by rwa [← h1])
    rw [heq, norm_neg]; exact hbd
  let L2 : H1Per m → ℝ:=fun v =>
    (∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s)) -
    ψs.energy*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s))
  have hvar_pos_dir : ∀ (c d : ℝ) (v : H1Per m), 0 < c → c < d → d < ℓ →
      (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), ‖w₀ + ∫ s in c..d, (H1Per.signVec (ψs.eval s+t • v.eval s)-H1Per.signVec (ψs.eval s))‖ ≤ 2*π - ℓ) →
      0 ≤ L2 v:=by
    intro c d v hc hcd hd hv_supp hball_ev
    obtain ⟨tm, htm, htm_min⟩:=isCompact_Icc.exists_isMinOn ⟨c, le_rfl, hcd.le⟩ ψs.eval_continuous.norm.continuousOn
    set r : ℝ:=‖ψs.eval tm‖
    have hr_pos : 0 < r:=norm_pos_iff.mpr (hnz tm ⟨lt_of_lt_of_le hc htm.1, lt_of_le_of_lt htm.2 hd⟩)
    obtain ⟨Mv, hMv⟩:=isCompact_Icc.exists_bound_of_continuousOn v.eval_continuous.continuousOn
    set M:=max Mv 0+1
    have hM_pos : 0 < M:=by dsimp only [M]; linarith [le_max_right Mv 0]
    have hge_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ 2*L2 v+t*(v.energy - ψs.energy*v.mass):=by
      filter_upwards [hball_ev, self_mem_nhdsWithin, Ioo_mem_nhdsGT (div_pos hr_pos (by linarith : (0 : ℝ) < 2*M))] with t hbt ht_pos ht_sm
      have ht_small : t < r/(2*M):=ht_sm.2
      let ψn : H1Per m :=
        { ψ₀:=ψs.ψ₀+t • v.ψ₀
          g:=fun s => ψs.g s+t • v.g s
          hg_per:=fun s => by simp [ψs.hg_per s, v.hg_per s]
          hg_mem:=ψs.hg_mem.add (v.hg_mem.const_smul t)
          hmean:=by
            have hi1 : IntervalIntegrable ψs.g volume 0 (2*π) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ψs.hg_int_Ioc
            have hi2 : IntervalIntegrable (fun x => t • v.g x) volume 0 (2*π) :=
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr v.hg_int_Ioc).smul t
            rw [intervalIntegral.integral_add hi1 hi2, ψs.hmean, intervalIntegral.integral_smul, v.hmean, smul_zero, add_zero] }
      have hψn_eval : ∀ s, ψn.eval s = ψs.eval s+t • v.eval s:=fun s => by
        change (ψs.ψ₀+t • v.ψ₀) + ∫ x in (0 : ℝ)..s, (ψs.g x+t • v.g x)=_
        have hi2 : IntervalIntegrable (fun x => t • v.g x) volume 0 s:=(v.hg_int_any 0 s).smul t
        rw [intervalIntegral.integral_add (ψs.hg_int_any 0 s) hi2,
          intervalIntegral.integral_smul]; simp [H1Per.eval, smul_add]; abel
      have hψn_out : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → ψn.eval s = ψs.eval s:=fun s hs hnot => by
        rw [hψn_eval, hv_supp s hs hnot, smul_zero, add_zero]
      have hψn_lb : ∀ s ∈ Icc c d, r/2 ≤ ‖ψn.eval s‖:=fun s hs => by
        rw [hψn_eval]
        have h1 : ‖t • v.eval s‖ ≤ r/2:=by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          have hM1 : ‖v.eval s‖ ≤ M:=((hMv s hs).trans (le_max_left Mv 0)).trans (by linarith)
          calc t*‖v.eval s‖ ≤ (r/(2*M))*M:=mul_le_mul ht_small.le hM1 (norm_nonneg _) (by positivity)
            _=r/2:=by field_simp [(by positivity : (0 : ℝ) < M).ne']
        have htri:=norm_sub_norm_le (ψs.eval s) (-(t • v.eval s))
        rw [sub_neg_eq_add, norm_neg] at htri
        have hmin_s : r ≤ ‖ψs.eval s‖:=htm_min hs
        linarith only [htri, hmin_s, h1]
      have hψn_nz : ∀ s ∈ Ioo 0 ℓ, ψn.eval s ≠ 0:=fun s hs => by
        by_cases hin : s ∈ Ioo c d
        · exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hψn_lb s ⟨hin.1.le, hin.2.le⟩))
        · rw [hψn_out s ⟨hs.1.le, hs.2.le.trans hℓ_le⟩ hin]; exact hnz s hs
      have hmass_pos : 0 < ψn.mass:=by
        have h1 : ∫ s in c..d, (r/2) ^ 2 ≤ ∫ s in c..d, ‖ψn.eval s‖ ^ 2 :=
          intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
            ((ψn.eval_continuous.norm.pow 2).intervalIntegrable c d) fun s hs => pow_le_pow_left₀ (by linarith) (hψn_lb s hs) 2
        have h2 : ∫ s in c..d, ‖ψn.eval s‖ ^ 2 ≤ ψn.mass:=by
          dsimp only [H1Per.mass]; rw [integral_of_le hcd.le, integral_of_le h2pi.le]
          exact setIntegral_mono_set ((ψn.eval_continuous.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (Eventually.of_forall fun _ => sq_nonneg _) (Ioc_subset_Ioc hc.le (hd.le.trans hℓ_le)).eventuallyLE
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hcd) (by positivity)) (h1.trans h2)
      set wn : EuclideanSpace ℝ (Fin m):=∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψn.eval s)
      have hwn_eq : wn=w₀ + ∫ s in c..d, (H1Per.signVec (ψs.eval s+t • v.eval s)-H1Per.signVec (ψs.eval s)):=by
        have hds_c : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Icc c d):=fun s hs => by
          have hne:=norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hψn_lb s hs))
          have hn:=ψn.eval_continuous.norm.continuousAt (x:=s)
          exact (((hn.inv₀ (norm_ne_zero_iff.mpr hne)).smul ψn.eval_continuous.continuousAt).congr
            ((ψn.eval_continuous.continuousAt.eventually_ne hne).mono fun x hx => (H1Per.signVec_of_ne_zero hx).symm)).continuousWithinAt
        have hsc : ContinuousOn (fun s => H1Per.signVec (ψs.eval s)) (Icc c d):=fun s hs => by
          have hne:=hnz s ⟨lt_of_lt_of_le hc hs.1, lt_of_le_of_lt hs.2 hd⟩
          have hn:=ψs.eval_continuous.norm.continuousAt (x:=s)
          exact (((hn.inv₀ (norm_ne_zero_iff.mpr hne)).smul ψs.eval_continuous.continuousAt).congr
            ((ψs.eval_continuous.continuousAt.eventually_ne hne).mono fun x hx => (H1Per.signVec_of_ne_zero hx).symm)).continuousWithinAt
        have hdiff_eq : wn-w₀ = ∫ s in (0 : ℝ)..ℓ, (H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)):=by
          have hcont_n : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Ioo 0 ℓ) :=
            fun s hs => (continuousAt_signVec ψn.eval_continuous.continuousAt (hψn_nz s hs)).continuousWithinAt
          have hcont_s : ContinuousOn (fun s => H1Per.signVec (ψs.eval s)) (Ioo 0 ℓ) :=
            fun s hs => (continuousAt_signVec ψs.eval_continuous.continuousAt (hnz s hs)).continuousWithinAt
          have hi_n : IntervalIntegrable (fun s => H1Per.signVec (ψn.eval s)) volume 0 ℓ :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ_pos.le).mpr
              ((MemLp.of_bound (by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hcont_n.aestronglyMeasurable isOpen_Ioo.measurableSet) 1
                (Eventually.of_forall fun _ => H1Per.signVec_norm_le_one _)).integrable one_le_two)
          have hi_s : IntervalIntegrable (fun s => H1Per.signVec (ψs.eval s)) volume 0 ℓ :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ_pos.le).mpr
              ((MemLp.of_bound (by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hcont_s.aestronglyMeasurable isOpen_Ioo.measurableSet) 1
                (Eventually.of_forall fun _ => H1Per.signVec_norm_le_one _)).integrable one_le_two)
          exact (intervalIntegral.integral_sub hi_n hi_s).symm
        have hsupp_eq : ∫ s in (0 : ℝ)..ℓ, (H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)) =
            ∫ s in c..d, (H1Per.signVec (ψs.eval s+t • v.eval s)-H1Per.signVec (ψs.eval s)):=by
          rw [integral_of_le hℓ_pos.le, integral_of_le hcd.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have hsub : Ioo c d ⊆ Ioo 0 ℓ:=fun s hs => ⟨lt_trans hc hs.1, lt_trans hs.2 hd⟩
          have : ∫ s in Ioo 0 ℓ, (H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)) =
              ∫ s in Ioo 0 ℓ, Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)) s :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
              by_cases hin : s ∈ Ioo c d
              · simp [hin, Set.indicator]
              · simp [hin, Set.indicator, hψn_out s ⟨hs.1.le, hs.2.le.trans hℓ_le⟩ hin]
          rw [this, MeasureTheory.integral_indicator isOpen_Ioo.measurableSet,
            Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub]
          exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s _ => by rw [hψn_eval]
        rw [hsupp_eq] at hdiff_eq; exact eq_add_of_sub_eq' hdiff_eq
      have hwn_bd : ‖wn‖ ≤ 2*π - ℓ:=by rwa [hwn_eq]
      let tail : EuclideanSpace ℝ (Fin m):=if 2*π - ℓ = 0 then 0 else (-(2*π - ℓ)⁻¹) • wn
      let un : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo 0 ℓ then H1Per.signVec (ψn.eval s) else tail
      have hψn_adm : (ψn.smul (√ ψn.mass)⁻¹).Admissible:=by
        refine H1Per.Admissible.smul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hmass_pos)) ?_ ⟨un, ?_, ?_, ?_, ?_⟩
        · rw [H1Per.smul_mass, inv_pow, Real.sq_sqrt hmass_pos.le, inv_mul_cancel₀ hmass_pos.ne']
        · have hcont_n : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Ioo 0 ℓ) :=
            fun s hs => (continuousAt_signVec ψn.eval_continuous.continuousAt (hψn_nz s hs)).continuousWithinAt
          have heq : un=Set.indicator (Ioo 0 ℓ) (fun s => H1Per.signVec (ψn.eval s))+Set.indicator (Ioo 0 ℓ)ᶜ (fun _ => tail):=by
            ext s; dsimp only [un, Pi.add_apply]; by_cases hs : s ∈ Ioo 0 ℓ
            · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (by simp [hs]), add_zero]
            · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (by simp [hs]), zero_add]
          rw [heq]
          have h1' : AEStronglyMeasurable (Set.indicator (Ioo 0 ℓ) (fun s => H1Per.signVec (ψn.eval s)))
              (volume.restrict (Ioc 0 (2*π))):=by
            rw [aestronglyMeasurable_indicator_iff isOpen_Ioo.measurableSet,
              Measure.restrict_restrict isOpen_Ioo.measurableSet,
              inter_eq_self_of_subset_left (show Ioo 0 ℓ ⊆ Ioc 0 (2*π) from fun s hs => ⟨hs.1, hs.2.le.trans hℓ_le⟩)]
            exact hcont_n.aestronglyMeasurable isOpen_Ioo.measurableSet
          exact h1'.add (aestronglyMeasurable_const.indicator isOpen_Ioo.measurableSet.compl)
        · refine Eventually.of_forall fun s => ?_
          dsimp only [un]; split_ifs
          · exact H1Per.signVec_norm_le_one _
          · dsimp only [tail]; split_ifs with h0
            · simp
            · have hp : 0 < 2*π - ℓ:=lt_of_le_of_ne (sub_nonneg.mpr hℓ_le) (Ne.symm h0)
              rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
              exact (inv_mul_le_iff₀ hp).mpr (by linarith)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hsm hne
          have hin : s ∈ Ioo 0 ℓ:=by
            by_contra hnot
            have : ℓ ≤ s:=by
              by_contra hlt'; exact hnot ⟨hsm.1, lt_of_not_ge hlt'⟩
            have h0:=hzero s ⟨this, hsm.2⟩
            have : s ∉ Ioo c d:=fun hn => by linarith [hn.2, hd, this]
            rw [hψn_out s (Ioc_subset_Icc_self hsm) this, h0] at hne; exact hne rfl
          dsimp only [un]; rw [if_pos hin]
        · have hcont_n : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Ioo 0 ℓ) :=
            fun s hs => (continuousAt_signVec ψn.eval_continuous.continuousAt (hψn_nz s hs)).continuousWithinAt
          have hui : IntervalIntegrable un volume 0 (2*π):=by
            have hum' : AEStronglyMeasurable un (volume.restrict (Ioc 0 (2*π))):=by
              have heq : un=Set.indicator (Ioo 0 ℓ) (fun s => H1Per.signVec (ψn.eval s))+Set.indicator (Ioo 0 ℓ)ᶜ (fun _ => tail):=by
                ext s; dsimp only [un, Pi.add_apply]; by_cases hs : s ∈ Ioo 0 ℓ
                · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (by simp [hs]), add_zero]
                · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (by simp [hs]), zero_add]
              rw [heq]
              have h1' : AEStronglyMeasurable (Set.indicator (Ioo 0 ℓ) (fun s => H1Per.signVec (ψn.eval s)))
                  (volume.restrict (Ioc 0 (2*π))):=by
                rw [aestronglyMeasurable_indicator_iff isOpen_Ioo.measurableSet,
                  Measure.restrict_restrict isOpen_Ioo.measurableSet,
                  inter_eq_self_of_subset_left (show Ioo 0 ℓ ⊆ Ioc 0 (2*π) from fun s hs => ⟨hs.1, hs.2.le.trans hℓ_le⟩)]
                exact hcont_n.aestronglyMeasurable isOpen_Ioo.measurableSet
              exact h1'.add (aestronglyMeasurable_const.indicator isOpen_Ioo.measurableSet.compl)
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
              ((MemLp.of_bound hum' 1 (Eventually.of_forall fun s => by
                dsimp only [un]; split_ifs
                · exact H1Per.signVec_norm_le_one _
                · dsimp only [tail]; split_ifs with h0
                  · simp
                  · have hp : 0 < 2*π - ℓ:=lt_of_le_of_ne (sub_nonneg.mpr hℓ_le) (Ne.symm h0)
                    rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
                    exact (inv_mul_le_iff₀ hp).mpr (by linarith))).integrable one_le_two)
          rw [← integral_add_adjacent_intervals
            (hui.mono_set (by rw [uIcc_of_le hℓ_pos.le, uIcc_of_le h2pi.le]; exact Icc_subset_Icc_right hℓ_le))
            (hui.mono_set (by rw [uIcc_of_le hℓ_le, uIcc_of_le h2pi.le]; exact Icc_subset_Icc_left hℓ_pos.le))]
          have hL : ∫ s in (0 : ℝ)..ℓ, un s=wn:=by
            dsimp only [wn]
            rw [integral_of_le hℓ_pos.le, integral_of_le hℓ_pos.le,
              Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by dsimp only [un]; rw [if_pos hs]
          have hR : ∫ s in ℓ..2*π, un s=(2*π - ℓ) • tail:=by
            rw [integral_of_le hℓ_le]
            have : ∫ s in Ioc ℓ (2*π), un s = ∫ _ in Ioc ℓ (2*π), tail :=
              setIntegral_congr_fun measurableSet_Ioc fun s hs => by
                dsimp only [un]; rw [if_neg (fun h => not_lt_of_ge hs.1.le h.2)]
            rw [this, setIntegral_const, Real.volume_real_Ioc_of_le hℓ_le]
          rw [hL, hR]; dsimp only [tail]; split_ifs with h0
          · rw [h0, zero_smul, add_zero]; exact norm_eq_zero.mp (le_antisymm (h0 ▸ hwn_bd) (norm_nonneg _))
          · rw [smul_smul, mul_neg, mul_inv_cancel₀ h0, neg_one_smul, add_neg_cancel]
      have hmin_n:=hmin _ hψn_adm
      rw [H1Per.smul_energy, inv_pow, Real.sq_sqrt hmass_pos.le] at hmin_n
      have hge:=(le_inv_mul_iff₀ hmass_pos).mp hmin_n
      have hE_exp : ψn.energy = ψs.energy+2*t*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s))+t ^ 2*v.energy:=by
        have hi1:=(intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (ψs.hg_mem.integrable_norm_pow two_ne_zero)
        have hi2:=(intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((memLp_inner_int ψs.hg_mem v.hg_mem).const_mul (2*t))
        have hi3:=(intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((v.hg_mem.integrable_norm_pow two_ne_zero).const_mul (t ^ 2))
        change ∫ s in (0 : ℝ)..2*π, ‖ψs.g s+t • v.g s‖ ^ 2=_
        have hstep_g : ∀ s, ‖ψs.g s+t • v.g s‖ ^ 2=(‖ψs.g s‖ ^ 2+2*t*inner ℝ (ψs.g s) (v.g s))+t ^ 2*‖v.g s‖ ^ 2:=fun s => by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring
        have hi12 : IntervalIntegrable (fun s => ‖ψs.g s‖ ^ 2+2*t*inner ℝ (ψs.g s) (v.g s)) volume 0 (2*π):=hi1.add hi2
        rw [integral_congr (fun s _ => hstep_g s),
          intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; rfl
      have hM_exp : ψn.mass = ψs.mass+2*t*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s))+t ^ 2*v.mass:=by
        have hi1 : IntervalIntegrable (fun s => ‖ψs.eval s‖ ^ 2) volume 0 (2*π) :=
          (ψs.eval_continuous.norm.pow 2).intervalIntegrable (μ:=volume) 0 (2*π)
        have hi2 : IntervalIntegrable (fun s => 2*t*inner ℝ (ψs.eval s) (v.eval s)) volume 0 (2*π) :=
          (Continuous.mul continuous_const (ψs.eval_continuous.inner v.eval_continuous)).intervalIntegrable (μ:=volume) 0 (2*π)
        have hi3 : IntervalIntegrable (fun s => t ^ 2*‖v.eval s‖ ^ 2) volume 0 (2*π) :=
          (Continuous.mul continuous_const (v.eval_continuous.norm.pow 2)).intervalIntegrable (μ:=volume) 0 (2*π)
        change ∫ s in (0 : ℝ)..2*π, ‖ψn.eval s‖ ^ 2=_
        have hstep_v : ∀ s, ‖ψn.eval s‖ ^ 2=(‖ψs.eval s‖ ^ 2+2*t*inner ℝ (ψs.eval s) (v.eval s))+t ^ 2*‖v.eval s‖ ^ 2:=fun s => by
          rw [hψn_eval, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring
        have hi12 : IntervalIntegrable (fun s => ‖ψs.eval s‖ ^ 2+2*t*inner ℝ (ψs.eval s) (v.eval s)) volume 0 (2*π):=hi1.add hi2
        rw [integral_congr (fun s _ => hstep_v s),
          intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; rfl
      rw [hE_exp, hM_exp, hadm.1] at hge
      have : 0 ≤ t*(2*L2 v+t*(v.energy - ψs.energy*v.mass)):=by dsimp only [L2]; linarith
      exact nonneg_of_mul_nonneg_right this ht_pos
    have hlim : Tendsto (fun t : ℝ => 2*L2 v+t*(v.energy - ψs.energy*v.mass)) (𝓝[>] 0) (𝓝 (2*L2 v)):=by
      have : Tendsto (fun t : ℝ => 2*L2 v+t*(v.energy - ψs.energy*v.mass)) (𝓝 0) (𝓝 (2*L2 v+0*(v.energy - ψs.energy*v.mass))) :=
        tendsto_const_nhds.add (tendsto_id.mul_const _)
      simpa using this.mono_left nhdsWithin_le_nhds
    linarith [ge_of_tendsto hlim hge_ev]
  have hfinish : ∀ (μ : EuclideanSpace ℝ (Fin m)),
      (∀ (c d : ℝ) (v : H1Per m), 0 < c → c < d → d < ℓ →
        (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
        L2 v=inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s))) →
      w₀ = -(2*π - ℓ) • H1Per.signVec μ →
      ∃ (μ : EuclideanSpace ℝ (Fin m)) (ψ' : ℝ → EuclideanSpace ℝ (Fin m)) (E : ℝ),
        μ ≠ 0 ∧
        (∀ s ∈ Ioo 0 ℓ, HasDerivAt ψs.eval (ψ' s) s) ∧
        (∀ s ∈ Ioo 0 ℓ, HasDerivAt ψ' (-(ψs.energy • ψs.eval s)-forceTerm μ (ψs.eval s)) s) ∧
        (∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψs.eval s) = -(2*π - ℓ) • H1Per.signVec μ) ∧
        (∀ s ∈ Ioo 0 ℓ, (1/2)*‖ψ' s‖ ^ 2+(ψs.energy/2)*‖ψs.eval s‖ ^ 2 +
          inner ℝ μ (H1Per.signVec (ψs.eval s))=E):=by
    intro μ hvar hwμ
    obtain ⟨ψ', hd1, hd2⟩:=el_regularity_Ioo le_rfl hℓ_pos hℓ_le hnz hvar
    have hμ_ne : μ ≠ 0:=by
      intro h0
      exact el_zero_force_dirichlet hℓ_gt hℓ_le hpos hlt ψs.eval_continuous.continuousOn
        hψ0 (hzero ℓ ⟨le_rfl, hℓ_le⟩) hd1 (fun s hs => by simpa [h0, forceTerm] using hd2 s hs) hnz hw₀_bd
    obtain ⟨E, hE⟩:=el_energy_const hd1 hd2 hnz
    exact ⟨μ, ψ', E, hμ_ne, hd1, hd2, hwμ, hE⟩
  rcases hw₀_bd.lt_or_eq with hstrict | hbd_eq
  · exfalso
    have hvar0 : ∀ (c d : ℝ) (v : H1Per m), 0 < c → c < d → d < ℓ →
        (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
        L2 v=inner ℝ (0 : EuclideanSpace ℝ (Fin m)) (∫ s in c..d, dSign (ψs.eval s) (v.eval s)):=by
      intro c d v hc hcd hd hv_supp
      rw [inner_zero_left]
      have hside : ∀ (sgn : ℝ), sgn=1 ∨ sgn = -1 → 0 ≤ sgn*L2 v:=by
        intro sgn hsgn
        let vs : H1Per m:=v.smul sgn
        have hvs_supp : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → vs.eval s=0:=fun s hs hnot => by
          rw [H1Per.smul_eval, hv_supp s hs hnot, smul_zero]
        have hge:=hvar_pos_dir c d vs hc hcd hd hvs_supp (by
          obtain ⟨tm, htm, htm_min⟩:=isCompact_Icc.exists_isMinOn ⟨c, le_rfl, hcd.le⟩ ψs.eval_continuous.norm.continuousOn
          set r:=‖ψs.eval tm‖
          have hr_pos : 0 < r:=norm_pos_iff.mpr (hnz tm ⟨lt_of_lt_of_le hc htm.1, lt_of_le_of_lt htm.2 hd⟩)
          obtain ⟨Mv, hMv⟩:=isCompact_Icc.exists_bound_of_continuousOn vs.eval_continuous.continuousOn
          set M:=max Mv 0+1
          set gap:=(2*π - ℓ)-‖w₀‖
          have hgap : 0 < gap:=sub_pos.mpr hstrict
          set η:=min (r/(2*M)) (gap/((d-c)*(2/(r/2)*M)+1))
          have hη : 0 < η:=lt_min (by positivity) (by positivity)
          filter_upwards [Ioo_mem_nhdsGT hη] with t ⟨ht_pos, ht_lt⟩
          have ht_r : t < r/(2*M):=lt_of_lt_of_le ht_lt (min_le_left _ _)
          have hbd_int:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=c) (b:=d)
            (C:=2/(r/2)*M*t) (fun s hs => by
              rw [uIoc_of_le hcd.le] at hs
              have hsI : s ∈ Icc c d:=⟨hs.1.le, hs.2⟩
              have hM1 : ‖vs.eval s‖ ≤ M:=((hMv s hsI).trans (le_max_left Mv 0)).trans (by linarith)
              have hpert : ‖t • vs.eval s‖ ≤ r/2:=by
                rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
                calc t*‖vs.eval s‖ ≤ (r/(2*M))*M:=mul_le_mul ht_r.le hM1 (norm_nonneg _) (by positivity)
                  _=r/2:=by field_simp [(by positivity : (0 : ℝ) < M).ne']
              have hmin_s : r ≤ ‖ψs.eval s‖:=htm_min hsI
              have hlb : r/2 ≤ ‖ψs.eval s+t • vs.eval s‖:=by
                have:=norm_sub_norm_le (ψs.eval s) (-(t • vs.eval s)); rw [sub_neg_eq_add, norm_neg] at this
                linarith only [this, hmin_s, hpert]
              have hstep:=norm_signVec_sub_le (r:=r/2) (v:=ψs.eval s) (by linarith only [hr_pos]) hlb (by linarith only [hmin_s, hr_pos])
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hstep
              exact hstep.trans (by
                calc 2/(r/2)*(t*‖vs.eval s‖) ≤ 2/(r/2)*(t*M) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM1 ht_pos.le) (by positivity)
                  _=2/(r/2)*M*t:=by ring))
          rw [abs_of_pos (sub_pos.mpr hcd)] at hbd_int
          have hsmall : 2/(r/2)*M*t*(d-c) ≤ gap:=by
            have ht_g : t ≤ gap/((d-c)*(2/(r/2)*M)+1):=(lt_of_lt_of_le ht_lt (min_le_right _ _)).le
            calc 2/(r/2)*M*t*(d-c)
                = ((d-c)*(2/(r/2)*M))*t:=by ring
              _ ≤ ((d-c)*(2/(r/2)*M)+1)*(gap/((d-c)*(2/(r/2)*M)+1)) :=
                  mul_le_mul (by linarith) ht_g ht_pos.le (by positivity)
              _=gap:=mul_div_cancel₀ gap (by positivity)
          exact (norm_add_le _ _).trans (by linarith [hbd_int, hsmall]))
        have hL2_s : L2 vs=sgn*L2 v:=by
          dsimp only [L2]
          have h1 : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (vs.g s) =
              sgn * ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s):=by
            have heq : ∀ s, inner ℝ (ψs.g s) (vs.g s)=sgn*inner ℝ (ψs.g s) (v.g s) :=
              fun s => real_inner_smul_right _ _ _
            simp_rw [heq]; exact intervalIntegral.integral_const_mul _ _
          have h2 : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (vs.eval s) =
              sgn * ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s):=by
            have heq : ∀ s, inner ℝ (ψs.eval s) (vs.eval s)=sgn*inner ℝ (ψs.eval s) (v.eval s) :=
              fun s => by rw [show vs.eval s=sgn • v.eval s from H1Per.smul_eval sgn v s, real_inner_smul_right]
            simp_rw [heq]; exact intervalIntegral.integral_const_mul _ _
          rw [h1, h2]; ring
        linarith
      linarith [hside 1 (Or.inl rfl), hside (-1) (Or.inr rfl)]
    obtain ⟨ψ', hd1, hd2⟩:=el_regularity_Ioo le_rfl hℓ_pos hℓ_le hnz hvar0
    exact el_zero_force_dirichlet hℓ_gt hℓ_le hpos hlt ψs.eval_continuous.continuousOn
      hψ0 (hzero ℓ ⟨le_rfl, hℓ_le⟩) hd1 (fun s hs => by simpa [forceTerm] using hd2 s hs) hnz hw₀_bd
  · by_cases hgap0 : 2*π - ℓ = 0
    ·
      have hℓ_eq : ℓ = 2*π:=by linarith
      have hw0_eq : w₀=0:=norm_eq_zero.mp (by linarith)
      obtain ⟨w, c₀, d₀, hc₀, hc₀d₀, hd₀, hw_supp, hw_int⟩ :=
        dSign_integral_surj hm hℓ_pos hℓ_le ψs hnz (by simpa [w₀] using hw0_eq)
      let μ : EuclideanSpace ℝ (Fin m):=∑ i : Fin m, L2 (w i) • EuclideanSpace.single i (1 : ℝ)
      have hvar : ∀ (c d : ℝ) (v : H1Per m), 0 < c → c < d → d < ℓ →
          (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
          L2 v=inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)):=by
        intro c d v hc hcd hd hv_supp
        set C:=min c₀ c; set D:=max d₀ d
        have hC_pos : 0 < C:=lt_min hc₀ hc
        have hCD : C < D:=lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hc₀d₀ (le_max_left _ _))
        have hD_lt : D < ℓ:=max_lt hd₀ hd
        have hw_supp' : ∀ i, ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo C D → (w i).eval s=0 :=
          fun i s hs hnot => hw_supp i s hs (fun hin => hnot ⟨lt_of_le_of_lt (min_le_left _ _) hin.1, lt_of_lt_of_le hin.2 (le_max_left _ _)⟩)
        have hv_supp' : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo C D → v.eval s=0 :=
          fun s hs hnot => hv_supp s hs (fun hin => hnot ⟨lt_of_le_of_lt (min_le_right _ _) hin.1, lt_of_lt_of_le hin.2 (le_max_right _ _)⟩)
        have htrim : ∀ (a b : ℝ) (u : H1Per m), C ≤ a → a < b → b ≤ D →
            (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo a b → u.eval s=0) →
            ∫ s in C..D, dSign (ψs.eval s) (u.eval s) = ∫ s in a..b, dSign (ψs.eval s) (u.eval s):=by
          intro a b u hCa hab hbD hu_supp
          have hds_c : ContinuousOn (fun s => dSign (ψs.eval s) (u.eval s)) (Icc C D):=fun s hs =>
            (continuousAt_dSign ψs.eval_continuous.continuousAt u.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hC_pos hs.1, lt_of_le_of_lt hs.2 hD_lt⟩)).continuousWithinAt
          have hi : ∀ x y, C ≤ x → x ≤ y → y ≤ D → IntervalIntegrable (fun s => dSign (ψs.eval s) (u.eval s)) volume x y :=
            fun x y hx hxy hy => (hds_c.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
          rw [← integral_add_adjacent_intervals (hi C a le_rfl hCa (hab.le.trans hbD)) (hi a D hCa (hab.le.trans hbD) le_rfl),
              ← integral_add_adjacent_intervals (hi a b hCa hab.le hbD) (hi b D (hCa.trans hab.le) hbD le_rfl)]
          have hL0 : ∫ s in C..a, dSign (ψs.eval s) (u.eval s)=0 :=
            (integral_congr fun s hs => by
              rw [uIcc_of_le hCa] at hs
              rw [hu_supp s ⟨hC_pos.le.trans hs.1, (hs.2.trans (hab.le.trans (hbD.trans (hD_lt.le.trans hℓ_le))))⟩
                (fun h => not_lt_of_ge hs.2 h.1)]; simp [dSign]).trans intervalIntegral.integral_zero
          have hR0 : ∫ s in b..D, dSign (ψs.eval s) (u.eval s)=0 :=
            (integral_congr fun s hs => by
              rw [uIcc_of_le hbD] at hs
              rw [hu_supp s ⟨(hC_pos.le.trans (hCa.trans hab.le)).trans hs.1, (hs.2.trans (hD_lt.le.trans hℓ_le))⟩
                (fun h => not_lt_of_ge hs.1 h.2)]; simp [dSign]).trans intervalIntegral.integral_zero
          rw [hL0, hR0, zero_add, add_zero]
        have hstep:=banach_multiplier_step hC_pos.le hCD (hD_lt.le.trans hℓ_le) hadm hmin
          (fun s hs => hnz s ⟨lt_of_lt_of_le hC_pos hs.1, lt_of_le_of_lt hs.2 hD_lt⟩)
          w hw_supp' (fun i => by rw [htrim c₀ d₀ (w i) (min_le_left _ _) hc₀d₀ (le_max_left _ _) (hw_supp i), hw_int i])
          v (fun s hs hnot => hv_supp' s (Ioo_subset_Icc_self hs) hnot)
        simpa [htrim c d v (min_le_right _ _) hcd (le_max_right _ _) hv_supp] using hstep
      exact hfinish μ hvar (by simp [hw0_eq, hgap0])
    ·
      have hgap_pos : 0 < 2*π - ℓ:=lt_of_le_of_ne (sub_nonneg.mpr hℓ_le) (Ne.symm hgap0)
      have hw0_ne : w₀ ≠ 0:=norm_pos_iff.mp (by linarith)
      let e₀ : EuclideanSpace ℝ (Fin m):=H1Per.signVec w₀
      have he0_eq : w₀=(2*π - ℓ) • e₀:=by
        dsimp only [e₀]; rw [H1Per.signVec_of_ne_zero hw0_ne, smul_smul, ← hbd_eq, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0_ne), one_smul]
      have hex_neg : ∃ (c_s d_s : ℝ) (vs : H1Per m), 0 < c_s ∧ c_s < d_s ∧ d_s < ℓ ∧
          (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c_s d_s → vs.eval s=0) ∧
          inner ℝ e₀ (∫ s in c_s..d_s, dSign (ψs.eval s) (vs.eval s)) = -1:=by
        by_contra hno
        push_neg at hno
        have hpar : ∀ s ∈ Ioo 0 ℓ, forceTerm e₀ (ψs.eval s)=0:=fun s hs => by
          by_contra hfnz
          have hpos_v : 0 < inner ℝ (forceTerm e₀ (ψs.eval s)) (forceTerm e₀ (ψs.eval s)):=by
            rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hfnz)
          have hcont_f : ContinuousAt (fun t => inner ℝ (forceTerm e₀ (ψs.eval t)) (forceTerm e₀ (ψs.eval s))) s :=
            (continuousAt_forceTerm ψs.eval_continuous.continuousAt (hnz s hs)).inner continuousAt_const
          obtain ⟨δ, hδ_pos, hδ⟩:=Metric.continuousAt_iff.mp hcont_f _ hpos_v
          set r:=min δ (min (s/2) ((ℓ - s)/2))
          have hr_pos : 0 < r:=lt_min hδ_pos (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
          have hc_p : 0 < s-r:=by linarith [min_le_right δ (min (s/2) ((ℓ - s)/2)), min_le_left (s/2) ((ℓ - s)/2)]
          have hd_l : s+r < ℓ:=by linarith [min_le_right δ (min (s/2) ((ℓ - s)/2)), min_le_right (s/2) ((ℓ - s)/2)]
          obtain ⟨vb, hvb_supp, hvb_eq⟩:=exists_bump_H1Per hc_p.le (by linarith : s-r < s+r) (hd_l.le.trans hℓ_le) (forceTerm e₀ (ψs.eval s))
          have hds_c : ContinuousOn (fun t => dSign (ψs.eval t) (vb.eval t)) (Icc (s-r) (s+r)):=fun t ht =>
            (continuousAt_dSign ψs.eval_continuous.continuousAt vb.eval_continuous.continuousAt
              (hnz t ⟨lt_of_lt_of_le hc_p ht.1, lt_of_le_of_lt ht.2 hd_l⟩)).continuousWithinAt
          have hint_pos : 0 < inner ℝ e₀ (∫ t in (s-r)..(s+r), dSign (ψs.eval t) (vb.eval t)):=by
            have hclm:=(innerSL ℝ e₀).intervalIntegral_comp_comm (hds_c.intervalIntegrable_of_Icc (μ:=volume) (by linarith))
            rw [show inner ℝ e₀ (∫ t in (s-r)..(s+r), dSign (ψs.eval t) (vb.eval t)) =
              ∫ t in (s-r)..(s+r), inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)) by simpa [innerSL_apply_apply] using hclm.symm]
            have hcont_in : ContinuousOn (fun t => inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t))) (Icc (s-r) (s+r)) :=
              continuousOn_const.inner hds_c
            have hnn : ∀ t ∈ Icc (s-r) (s+r), 0 ≤ inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)):=fun t ht => by
              rcases ht.1.eq_or_lt with hL | hL
              · rw [← hL, hvb_supp (s-r) ⟨hc_p.le, by linarith [hd_l, hℓ_le]⟩ (by simp)]; simp [dSign]
              rcases ht.2.eq_or_lt with hR | hR
              · rw [hR, hvb_supp (s+r) ⟨by linarith [hc_p], hd_l.le.trans hℓ_le⟩ (by simp)]; simp [dSign]
              · rw [dSign_self_adjoint, hvb_eq t ⟨hL, hR⟩, real_inner_smul_right]
                have hsn : 0 ≤ Real.sin (π*(t-(s-r))/(s+r-(s-r))) :=
                  Real.sin_nonneg_of_nonneg_of_le_pi
                    (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith only [hL])) (by linarith only [hr_pos]))
                    (by rw [div_le_iff₀ (by linarith only [hr_pos])]; nlinarith only [hR, Real.pi_pos])
                have hdt : dist t s < δ:=by
                  rw [Real.dist_eq, abs_lt]
                  have hrδ : r ≤ δ:=min_le_left _ _
                  exact ⟨by linarith only [hL, hrδ], by linarith only [hR, hrδ]⟩
                exact mul_nonneg hsn (by linarith only [(abs_lt.mp (by simpa [Real.dist_eq] using hδ hdt)).1])
            have hpos_s : 0 < inner ℝ e₀ (dSign (ψs.eval s) (vb.eval s)):=by
              rw [dSign_self_adjoint, hvb_eq s ⟨by linarith only [hr_pos], by linarith only [hr_pos]⟩, real_inner_smul_right,
                show π*(s-(s-r))/(s+r-(s-r))=π/2 by field_simp [hr_pos.ne']; ring,
                Real.sin_pi_div_two, one_mul]; exact hpos_v
            have hca:=hcont_in.continuousAt (Icc_mem_nhds (sub_lt_self s hr_pos) (lt_add_of_pos_right s hr_pos))
            obtain ⟨ρ, hρ_pos, hρ⟩:=Metric.continuousAt_iff.mp hca (inner ℝ e₀ (dSign (ψs.eval s) (vb.eval s))/2) (by linarith only [hpos_s])
            set ρ':=min (ρ / 2) (r/2)
            have hρ'_pos : 0 < ρ':=lt_min (by linarith only [hρ_pos]) (by linarith only [hr_pos])
            have hρ'_le_ρ : ρ' ≤ ρ / 2:=min_le_left _ _
            have hρ'_le_r : ρ' ≤ r/2:=min_le_right _ _
            have hρ'_lt_r : ρ' < r:=by linarith only [hρ'_le_r, hr_pos]
            have hsub_i : Icc (s - ρ') (s + ρ') ⊆ Icc (s-r) (s+r) :=
              Icc_subset_Icc (by linarith only [hρ'_lt_r]) (by linarith only [hρ'_lt_r])
            have hmid_lb : ∀ t ∈ Icc (s - ρ') (s + ρ'),
                inner ℝ e₀ (dSign (ψs.eval s) (vb.eval s))/2 ≤ inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)):=fun t ht => by
              have hdist : dist t s ≤ ρ':=by rw [Real.dist_eq, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
              have hd:=hρ (lt_of_le_of_lt hdist (by linarith only [hρ'_le_ρ, hρ_pos]))
              rw [Real.dist_eq, abs_lt] at hd; linarith
            have hlo_int : ∫ _ in (s - ρ')..(s + ρ'), inner ℝ e₀ (dSign (ψs.eval s) (vb.eval s))/2 ≤
                ∫ t in (s - ρ')..(s + ρ'), inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)) :=
              intervalIntegral.integral_mono_on (by linarith only [hρ'_pos]) intervalIntegrable_const
                ((hcont_in.mono hsub_i).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_pos])) hmid_lb
            have hsplit1:=integral_add_adjacent_intervals (a:=s-r) (b:=s - ρ') (c:=s+r)
              ((hcont_in.mono (Icc_subset_Icc_right (by linarith only [hρ'_pos, hρ'_lt_r]))).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_lt_r]))
              ((hcont_in.mono (Icc_subset_Icc_left (by linarith only [hρ'_lt_r]))).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_pos, hr_pos]))
            have hsplit2:=integral_add_adjacent_intervals (a:=s - ρ') (b:=s + ρ') (c:=s+r)
              ((hcont_in.mono hsub_i).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_pos]))
              ((hcont_in.mono (Icc_subset_Icc_left (by linarith only [hρ'_pos, hρ'_lt_r]))).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_lt_r]))
            have hnnL : 0 ≤ ∫ t in (s-r)..(s - ρ'), inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)) :=
              intervalIntegral.integral_nonneg (by linarith only [hρ'_lt_r]) fun t ht =>
                hnn t ⟨ht.1, ht.2.trans (by linarith only [hρ'_pos, hr_pos])⟩
            have hnnR : 0 ≤ ∫ t in (s + ρ')..(s+r), inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)) :=
              intervalIntegral.integral_nonneg (by linarith only [hρ'_lt_r]) fun t ht =>
                hnn t ⟨le_trans (by linarith only [hρ'_pos, hr_pos]) ht.1, ht.2⟩
            rw [intervalIntegral.integral_const, smul_eq_mul] at hlo_int
            linarith only [hlo_int, hsplit1, hsplit2, hnnL, hnnR,
              mul_pos (by linarith only [hρ'_pos] : (0 : ℝ) < (s + ρ')-(s - ρ'))
                (by linarith only [hpos_s] : 0 < inner ℝ e₀ (dSign (ψs.eval s) (vb.eval s))/2)]
          set α := -(inner ℝ e₀ (∫ t in (s-r)..(s+r), dSign (ψs.eval t) (vb.eval t)))⁻¹
          have hbad:=hno (s-r) (s+r) (vb.smul α) hc_p (by linarith) hd_l
            (fun t ht hnot => by rw [H1Per.smul_eval, hvb_supp t ht hnot, smul_zero])
          have hval : inner ℝ e₀ (∫ t in (s-r)..(s+r), dSign (ψs.eval t) ((vb.smul α).eval t)) = -1:=by
            have hlin : ∀ t, dSign (ψs.eval t) ((vb.smul α).eval t) = α • dSign (ψs.eval t) (vb.eval t):=fun t => by
              rw [H1Per.smul_eval]; ext j; simp only [dSign, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]; ring
            simp_rw [hlin]; rw [intervalIntegral.integral_smul, real_inner_smul_right]
            dsimp only [α]; rw [neg_mul, inv_mul_cancel₀ hint_pos.ne']
          exact hbad hval
        have he0_n : ‖e₀‖=1:=by
          rw [show e₀=‖w₀‖⁻¹ • w₀ from H1Per.signVec_of_ne_zero hw0_ne, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0_ne)]
        have he0_ne : e₀ ≠ 0:=norm_pos_iff.mp (by linarith)
        let sc : ℝ → ℝ:=fun s => inner ℝ e₀ (H1Per.signVec (ψs.eval s))
        have hcoeff : ∀ s ∈ Ioo 0 ℓ, H1Per.signVec (ψs.eval s)=sc s • e₀ ∧ |sc s| = 1:=fun s hs => by
          have hf0:=hpar s hs; dsimp only [forceTerm] at hf0
          have hsub0 : e₀-inner ℝ (H1Per.signVec (ψs.eval s)) e₀ • H1Per.signVec (ψs.eval s)=0 :=
            (smul_eq_zero.mp hf0).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hnz s hs)))
          have heq : e₀=sc s • H1Per.signVec (ψs.eval s):=by
            have:=sub_eq_zero.mp hsub0; rwa [real_inner_comm] at this
          have hsn : ‖H1Per.signVec (ψs.eval s)‖=1:=by
            rw [H1Per.signVec_of_ne_zero (hnz s hs), norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnz s hs))]
          have habs : |sc s| = 1:=by
            have:=congrArg norm heq; rwa [he0_n, norm_smul, Real.norm_eq_abs, hsn, mul_one, eq_comm] at this
          refine ⟨?_, habs⟩
          have hsc2 : sc s*sc s=1:=by have:=congrArg (· ^ 2) habs; simpa [sq, sq_abs] using this
          rw [heq, smul_smul, hsc2, one_smul]
        have hsc_cont : ContinuousOn sc (Ioo 0 ℓ):=fun s hs =>
          (continuousAt_const.inner (continuousAt_signVec ψs.eval_continuous.continuousAt (hnz s hs))).continuousWithinAt
        have hconst : ∀ s ∈ Ioo 0 ℓ, sc s=sc (ℓ / 2):=by
          have hmid : ℓ / 2 ∈ Ioo 0 ℓ:=⟨by linarith, by linarith⟩
          intro s hs; by_contra hne_sc
          have hpm : ∀ t ∈ Ioo 0 ℓ, sc t=1 ∨ sc t = -1:=fun t ht => (abs_eq one_pos.le).mp (hcoeff t ht).2
          have hsub : Icc (min s (ℓ / 2)) (max s (ℓ / 2)) ⊆ Ioo 0 ℓ :=
            fun x hx => ⟨lt_of_lt_of_le (lt_min hs.1 hmid.1) hx.1, lt_of_le_of_lt hx.2 (max_lt hs.2 hmid.2)⟩
          have hconn:=isPreconnected_Icc.image sc (hsc_cont.mono hsub)
          have h0_mem : (0 : ℝ) ∈ sc '' Icc (min s (ℓ / 2)) (max s (ℓ / 2)):=by
            rcases hpm s hs with h1 | h1 <;> rcases hpm (ℓ / 2) hmid with h2 | h2
            · exact absurd (h1.trans h2.symm) hne_sc
            · exact hconn.Icc_subset ⟨ℓ / 2, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩ ⟨s, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩ ⟨by linarith, by linarith⟩
            · exact hconn.Icc_subset ⟨s, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩ ⟨ℓ / 2, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩ ⟨by linarith, by linarith⟩
            · exact absurd (h1.trans h2.symm) hne_sc
          obtain ⟨t, ht, htz⟩:=h0_mem
          rcases hpm t (hsub ht) with h | h <;> linarith
        have hw_eq : w₀=(ℓ * sc (ℓ / 2)) • e₀:=by
          dsimp only [w₀]; rw [integral_of_le hℓ_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ s in Ioo 0 ℓ, H1Per.signVec (ψs.eval s) = ∫ _ in Ioo 0 ℓ, sc (ℓ / 2) • e₀ :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by rw [(hcoeff s hs).1, hconst s hs]
          rw [this, setIntegral_const, Real.volume_real_Ioo_of_le hℓ_pos.le, sub_zero, smul_smul]
        have hn:=congrArg norm hw_eq
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hℓ_pos,
          (hcoeff (ℓ / 2) ⟨by linarith, by linarith⟩).2, mul_one, he0_n, mul_one] at hn
        linarith
      obtain ⟨cs, ds, vs, hcs, hcsds, hds, hvs_supp, hvs_L1⟩:=hex_neg
      have hL1_imp : ∀ (c d : ℝ) (u : H1Per m), 0 < c → c < d → d < ℓ →
          (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → u.eval s=0) →
          inner ℝ e₀ (∫ s in c..d, dSign (ψs.eval s) (u.eval s)) < 0 → 0 ≤ L2 u:=by
        intro c d u hc hcd hd hu_supp hneg
        refine hvar_pos_dir c d u hc hcd hd hu_supp ?_
        obtain ⟨tm, htm, htm_min⟩:=isCompact_Icc.exists_isMinOn ⟨c, le_rfl, hcd.le⟩ ψs.eval_continuous.norm.continuousOn
        set r:=‖ψs.eval tm‖
        have hr_pos : 0 < r:=norm_pos_iff.mpr (hnz tm ⟨lt_of_lt_of_le hc htm.1, lt_of_le_of_lt htm.2 hd⟩)
        obtain ⟨Mu, hMu⟩:=isCompact_Icc.exists_bound_of_continuousOn u.eval_continuous.continuousOn
        set M:=max Mu 0+1
        set L1u:=inner ℝ e₀ (∫ s in c..d, dSign (ψs.eval s) (u.eval s))
        set Du:=∫ s in c..d, dSign (ψs.eval s) (u.eval s)
        set Ct:=(d-c)*(12/r ^ 2)*M ^ 2
        set δ:=min 1 (min (r/(2*M)) ((-(2*(2*π - ℓ)*L1u))/(2*(2*π - ℓ)*Ct+(‖Du‖+Ct) ^ 2+1)))
        have hδ_pos : 0 < δ:=lt_min zero_lt_one (lt_min (by positivity)
          (div_pos (by nlinarith only [hgap_pos, hneg]) (by positivity)))
        filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ⟨ht_pos, ht_lt⟩
        have ht1 : t ≤ 1:=(lt_of_lt_of_le ht_lt (min_le_left _ _)).le
        have ht_r : t < r/(2*M):=lt_of_lt_of_le ht_lt ((min_le_right _ _).trans (min_le_left _ _))
        have ht_sm2 : t ≤ (-(2*(2*π - ℓ)*L1u))/(2*(2*π - ℓ)*Ct+(‖Du‖+Ct) ^ 2+1) :=
          (lt_of_lt_of_le ht_lt ((min_le_right _ _).trans (min_le_right _ _))).le
        set rem:=(∫ s in c..d, (H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s)))-t • Du
        have hrem_bd : ‖rem‖ ≤ Ct*t ^ 2:=by
          have hds_c : ContinuousOn (fun s => dSign (ψs.eval s) (u.eval s)) (Icc c d):=fun s hs =>
            (continuousAt_dSign ψs.eval_continuous.continuousAt u.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hc hs.1, lt_of_le_of_lt hs.2 hd⟩)).continuousWithinAt
          have hcs1 : ContinuousOn (fun s => H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s)) (Icc c d):=fun s hs => by
            have hM1 : ‖u.eval s‖ ≤ M:=((hMu s hs).trans (le_max_left Mu 0)).trans (by linarith)
            have hp : ‖t • u.eval s‖ ≤ r/2:=by
              rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
              calc t*‖u.eval s‖ ≤ (r/(2*M))*M:=mul_le_mul ht_r.le hM1 (norm_nonneg _) (by positivity)
                _=r/2:=by field_simp [(by positivity : (0 : ℝ) < M).ne']
            have hmin_s : r ≤ ‖ψs.eval s‖:=htm_min hs
            have hne1 : ψs.eval s+t • u.eval s ≠ 0:=by
              have:=norm_sub_norm_le (ψs.eval s) (-(t • u.eval s)); rw [sub_neg_eq_add, norm_neg] at this
              exact norm_pos_iff.mp (by linarith only [this, hmin_s, hp, hr_pos])
            have hc_sum : ContinuousAt (fun x => ψs.eval x+t • u.eval x) s :=
              ψs.eval_continuous.continuousAt.add (u.eval_continuous.continuousAt.const_smul t)
            exact ((continuousAt_signVec hc_sum hne1).sub
              (continuousAt_signVec ψs.eval_continuous.continuousAt (hnz s ⟨lt_of_lt_of_le hc hs.1, lt_of_le_of_lt hs.2 hd⟩))).continuousWithinAt
          have heq : rem = ∫ s in c..d, (H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s)-dSign (ψs.eval s) (t • u.eval s)):=by
            dsimp only [rem, Du]
            have hsmul_d : t • Du = ∫ s in c..d, t • dSign (ψs.eval s) (u.eval s) :=
              (intervalIntegral.integral_smul t (fun s => dSign (ψs.eval s) (u.eval s))).symm
            have hsub_d : (∫ s in c..d, (H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s))) -
                (∫ s in c..d, t • dSign (ψs.eval s) (u.eval s)) =
                ∫ s in c..d, ((H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s)) -
                  t • dSign (ψs.eval s) (u.eval s)) :=
              (intervalIntegral.integral_sub (hcs1.intervalIntegrable_of_Icc (μ:=volume) hcd.le)
                ((hds_c.const_smul t).intervalIntegrable_of_Icc (μ:=volume) hcd.le)).symm
            rw [hsmul_d, hsub_d]
            refine integral_congr fun s _ => ?_
            congr 1; ext j; simp only [dSign, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]; ring
          rw [heq]
          have hbd:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=c) (b:=d) (C:=12/r ^ 2*(M*t) ^ 2) fun s hs => by
            rw [uIoc_of_le hcd.le] at hs; have hsI : s ∈ Icc c d:=⟨hs.1.le, hs.2⟩
            have hM1 : ‖u.eval s‖ ≤ M:=((hMu s hsI).trans (le_max_left Mu 0)).trans (by linarith)
            have hp : ‖t • u.eval s‖ ≤ M*t:=by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_comm]; exact mul_le_mul_of_nonneg_right hM1 ht_pos.le
            have hph : ‖t • u.eval s‖ ≤ r/2:=by
              rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
              calc t*‖u.eval s‖ ≤ (r/(2*M))*M:=mul_le_mul ht_r.le hM1 (norm_nonneg _) (by positivity)
                _=r/2:=by field_simp [(by positivity : (0 : ℝ) < M).ne']
            exact (norm_signVec_taylor_le hr_pos (htm_min hsI) hph).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) (by positivity))
          rw [abs_of_pos (sub_pos.mpr hcd)] at hbd
          calc _ ≤ _:=hbd
            _=Ct*t ^ 2:=by dsimp only [Ct]; ring
        have hsq_le : ‖w₀+(t • Du+rem)‖ ^ 2 ≤ (2*π - ℓ) ^ 2:=by
          have h1 : ‖t • Du+rem‖ ≤ (‖Du‖+Ct)*t:=by
            calc ‖t • Du+rem‖ ≤ t*‖Du‖+Ct*t ^ 2:=(norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; linarith [hrem_bd])
              _ ≤ t*‖Du‖+Ct*t:=by
                  have hCt_nn : 0 ≤ Ct:=by positivity
                  have ht_sq : t ^ 2 ≤ t:=by nlinarith only [ht_pos, ht1]
                  linarith only [mul_le_mul_of_nonneg_left ht_sq hCt_nn]
              _=(‖Du‖+Ct)*t:=by ring
          have hin : inner ℝ w₀ (t • Du+rem) ≤ t*(2*π - ℓ)*L1u+(2*π - ℓ)*Ct*t ^ 2:=by
            rw [inner_add_right, real_inner_smul_right, he0_eq, real_inner_smul_left]
            have hrm : inner ℝ ((2*π - ℓ) • e₀) rem ≤ (2*π - ℓ)*Ct*t ^ 2:=by
              have hle:=real_inner_le_norm ((2*π - ℓ) • e₀) rem
              have he0_n : ‖e₀‖=1:=by
                rw [show e₀=‖w₀‖⁻¹ • w₀ from H1Per.signVec_of_ne_zero hw0_ne, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0_ne)]
              rw [norm_smul, Real.norm_of_nonneg hgap_pos.le, he0_n, mul_one] at hle
              exact hle.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrem_bd hgap_pos.le)
            linarith [he0_eq]
          rw [norm_add_sq_real, hbd_eq]
          have hden_pos : 0 < 2*(2*π - ℓ)*Ct+(‖Du‖+Ct) ^ 2+1:=by positivity
          have hmul_t : (2*(2*π - ℓ)*Ct+(‖Du‖+Ct) ^ 2)*t ≤ -(2*(2*π - ℓ)*L1u):=by
            have hle_d:=(le_div_iff₀ hden_pos).mp ht_sm2
            linarith only [hle_d, ht_pos]
          have hquad : 2*(2*π - ℓ)*Ct*t ^ 2+((‖Du‖+Ct)*t) ^ 2 ≤ -(2*(2*π - ℓ)*L1u)*t:=by
            have:=mul_le_mul_of_nonneg_right hmul_t ht_pos.le
            linarith only [this]
          have h1_sq : ‖t • Du+rem‖ ^ 2 ≤ ((‖Du‖+Ct)*t) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          linarith only [hin, h1_sq, hquad]
        rw [show w₀ + ∫ s in c..d, (H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s))=w₀+(t • Du+rem) by dsimp only [rem]; abel]
        nlinarith only [hsq_le, norm_nonneg (w₀+(t • Du+rem)), hgap_pos]
      set cmul : ℝ:=L2 vs
      have hcmul_nn : 0 ≤ cmul:=hL1_imp cs ds vs hcs hcsds hds hvs_supp (by linarith [hvs_L1])
      let μ : EuclideanSpace ℝ (Fin m) := -(cmul • e₀)
      have hvar_b2 : ∀ (c d : ℝ) (v : H1Per m), 0 < c → c < d → d < ℓ →
          (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
          L2 v=inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)):=by
        intro c d v hc hcd hd hv_supp
        set c':=min cs c; set d':=max ds d
        have hc'_pos : 0 < c':=lt_min hcs hc
        have hd'_lt : d' < ℓ:=max_lt hds hd
        have hc'_lt : c' < d':=lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hcsds (le_max_left _ _))
        have hlin_L2 : ∀ (a : ℝ) (u₁ u₂ : H1Per m), L2 (u₁.add (u₂.smul a))=L2 u₁+a*L2 u₂:=by
          intro a u₁ u₂; dsimp only [L2]
          have h1 : ∀ x, inner ℝ (ψs.g x) ((u₁.add (u₂.smul a)).g x)=inner ℝ (ψs.g x) (u₁.g x)+a*inner ℝ (ψs.g x) (u₂.g x) :=
            fun x => by
              change inner ℝ (ψs.g x) (u₁.g x+a • u₂.g x)=_
              rw [inner_add_right, real_inner_smul_right]
          have h2 : ∀ x, inner ℝ (ψs.eval x) ((u₁.add (u₂.smul a)).eval x)=inner ℝ (ψs.eval x) (u₁.eval x)+a*inner ℝ (ψs.eval x) (u₂.eval x) :=
            fun x => by rw [H1Per.add_eval, H1Per.smul_eval, inner_add_right, real_inner_smul_right]
          have hi1 : IntervalIntegrable (fun x => inner ℝ (ψs.g x) (u₁.g x)) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (memLp_inner_int ψs.hg_mem u₁.hg_mem)
          have hi2 : IntervalIntegrable (fun x => inner ℝ (ψs.g x) (u₂.g x)) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (memLp_inner_int ψs.hg_mem u₂.hg_mem)
          have hj1 : IntervalIntegrable (fun x => inner ℝ (ψs.eval x) (u₁.eval x)) volume 0 (2*π) :=
            (ψs.eval_continuous.inner u₁.eval_continuous).intervalIntegrable (μ:=volume) 0 (2*π)
          have hj2 : IntervalIntegrable (fun x => inner ℝ (ψs.eval x) (u₂.eval x)) volume 0 (2*π) :=
            (ψs.eval_continuous.inner u₂.eval_continuous).intervalIntegrable (μ:=volume) 0 (2*π)
          simp_rw [h1, h2]
          rw [intervalIntegral.integral_add hi1 (hi2.const_mul a), intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add hj1 (hj2.const_mul a), intervalIntegral.integral_const_mul]
          ring
        have hlin_L1 : ∀ (a : ℝ) (u₁ u₂ : H1Per m),
            (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → u₁.eval s=0) →
            (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → u₂.eval s=0) →
            inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) ((u₁.add (u₂.smul a)).eval s)) =
              inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (u₁.eval s)) +
              a*inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (u₂.eval s)):=by
          intro a u₁ u₂ _ _
          have hds_c : ∀ (u : H1Per m), ContinuousOn (fun s => dSign (ψs.eval s) (u.eval s)) (Icc c' d'):=fun u s hs =>
            (continuousAt_dSign ψs.eval_continuous.continuousAt u.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hc'_pos hs.1, lt_of_le_of_lt hs.2 hd'_lt⟩)).continuousWithinAt
          have heq_f : ∀ s, dSign (ψs.eval s) ((u₁.add (u₂.smul a)).eval s) =
              dSign (ψs.eval s) (u₁.eval s)+a • dSign (ψs.eval s) (u₂.eval s):=fun s => by
            rw [H1Per.add_eval, H1Per.smul_eval]
            ext j; simp only [dSign, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right, real_inner_smul_right]; ring
          simp_rw [heq_f]
          have hu1_i : IntervalIntegrable (fun s => dSign (ψs.eval s) (u₁.eval s)) volume c' d' :=
            (hds_c u₁).intervalIntegrable_of_Icc hc'_lt.le
          have hu2_i : IntervalIntegrable (fun s => a • dSign (ψs.eval s) (u₂.eval s)) volume c' d' :=
            ((hds_c u₂).const_smul a).intervalIntegrable_of_Icc hc'_lt.le
          rw [intervalIntegral.integral_add hu1_i hu2_i,
            intervalIntegral.integral_smul, inner_add_right, real_inner_smul_right]
        have hvs_ext : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → vs.eval s=0:=fun s hs hnot =>
          hvs_supp s hs fun h => hnot ⟨lt_of_le_of_lt (min_le_left _ _) h.1, lt_of_lt_of_le h.2 (le_max_left _ _)⟩
        have hv_ext : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → v.eval s=0:=fun s hs hnot =>
          hv_supp s hs fun h => hnot ⟨lt_of_le_of_lt (min_le_right _ _) h.1, lt_of_lt_of_le h.2 (le_max_right _ _)⟩
        have hI_ext : ∀ (a₁ b₁ : ℝ) (u : H1Per m), c' ≤ a₁ → a₁ < b₁ → b₁ ≤ d' →
            (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo a₁ b₁ → u.eval s=0) →
            ∫ s in c'..d', dSign (ψs.eval s) (u.eval s) = ∫ s in a₁..b₁, dSign (ψs.eval s) (u.eval s):=by
          intro a₁ b₁ u ha₁ hab₁ hb₁ hu_s
          have hds_c : ContinuousOn (fun s => dSign (ψs.eval s) (u.eval s)) (Icc c' d'):=fun s hs =>
            (continuousAt_dSign ψs.eval_continuous.continuousAt u.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hc'_pos hs.1, lt_of_le_of_lt hs.2 hd'_lt⟩)).continuousWithinAt
          have hi : ∀ x y, c' ≤ x → x ≤ y → y ≤ d' → IntervalIntegrable (fun s => dSign (ψs.eval s) (u.eval s)) volume x y :=
            fun x y hx hxy hy => (hds_c.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
          rw [← integral_add_adjacent_intervals (hi c' a₁ le_rfl ha₁ (hab₁.le.trans hb₁))
                (hi a₁ d' ha₁ (hab₁.le.trans hb₁) le_rfl),
              ← integral_add_adjacent_intervals (hi a₁ b₁ ha₁ hab₁.le hb₁)
                (hi b₁ d' (ha₁.trans hab₁.le) hb₁ le_rfl)]
          have hL0 : ∫ s in c'..a₁, dSign (ψs.eval s) (u.eval s)=0 :=
            (integral_congr fun s hs => by
              rw [uIcc_of_le ha₁] at hs
              rw [hu_s s ⟨hc'_pos.le.trans hs.1, (hs.2.trans (hab₁.le.trans hb₁)).trans (hd'_lt.le.trans hℓ_le)⟩
                (fun h => not_lt_of_ge hs.2 h.1)]; simp [dSign]).trans intervalIntegral.integral_zero
          have hR0 : ∫ s in b₁..d', dSign (ψs.eval s) (u.eval s)=0 :=
            (integral_congr fun s hs => by
              rw [uIcc_of_le hb₁] at hs
              rw [hu_s s ⟨(hc'_pos.le.trans (ha₁.trans hab₁.le)).trans hs.1, hs.2.trans (hd'_lt.le.trans hℓ_le)⟩
                (fun h => not_lt_of_ge hs.1 h.2)]; simp [dSign]).trans intervalIntegral.integral_zero
          rw [hL0, hR0, zero_add, add_zero]
        have hvs_I : inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (vs.eval s)) = -1:=by
          rw [hI_ext cs ds vs (min_le_left _ _) hcsds (le_max_left _ _) hvs_supp, hvs_L1]
        have hge : ∀ (w : H1Per m), (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → w.eval s=0) →
            0 ≤ L2 w+cmul*inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (w.eval s)):=by
          intro w hw_s
          set L1w:=inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (w.eval s))
          have hε_ineq : ∀ ε : ℝ, 0 < ε → 0 ≤ L2 w+(L1w + ε)*cmul:=fun ε hε => by
            have hneg_e : inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) ((w.add (vs.smul (L1w + ε))).eval s)) < 0:=by
              rw [hlin_L1 (L1w + ε) w vs hw_s hvs_ext, hvs_I]; linarith
            have hsupp_e : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → (w.add (vs.smul (L1w + ε))).eval s=0 :=
              fun s hs hnot => by rw [H1Per.add_eval, H1Per.smul_eval, hw_s s hs hnot, hvs_ext s hs hnot, smul_zero, add_zero]
            have hnn:=hL1_imp c' d' (w.add (vs.smul (L1w + ε))) hc'_pos hc'_lt hd'_lt hsupp_e hneg_e
            rwa [hlin_L2 (L1w + ε) w vs] at hnn
          have hlim : Tendsto (fun k : ℕ => L2 w+(L1w+1/((k : ℝ)+1))*cmul) atTop (𝓝 (L2 w+cmul*L1w)):=by
            have h1 : Tendsto (fun k : ℕ => L1w+1/((k : ℝ)+1)) atTop (𝓝 (L1w+0)) :=
              (tendsto_const_nhds (x:=L1w)).add tendsto_one_div_add_atTop_nhds_zero_nat
            simpa [mul_comm, add_zero] using (h1.mul_const cmul).const_add (L2 w)
          exact ge_of_tendsto hlim (Eventually.of_forall fun k => hε_ineq (1/((k : ℝ)+1)) (by positivity))
        have hpos_v:=hge v hv_ext
        have hneg_v:=hge (v.smul (-1)) (fun s hs hnot => by rw [H1Per.smul_eval, hv_ext s hs hnot, smul_zero])
        have hL2_neg : L2 (v.smul (-1)) = -L2 v:=by
          dsimp only [L2]
          have h1 : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) ((v.smul (-1)).g s) =
              -(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s)):=by
            have : ∀ s, inner ℝ (ψs.g s) ((v.smul (-1)).g s) = -inner ℝ (ψs.g s) (v.g s):=fun s => by
              change inner ℝ (ψs.g s) ((-1 : ℝ) • v.g s)=_; rw [real_inner_smul_right]; ring
            simp_rw [this, intervalIntegral.integral_neg]
          have h2 : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) ((v.smul (-1)).eval s) =
              -(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s)):=by
            have : ∀ s, inner ℝ (ψs.eval s) ((v.smul (-1)).eval s) = -inner ℝ (ψs.eval s) (v.eval s):=fun s => by
              rw [H1Per.smul_eval, real_inner_smul_right]; ring
            simp_rw [this, intervalIntegral.integral_neg]
          rw [h1, h2]; ring
        have hL1_neg : inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) ((v.smul (-1)).eval s)) =
            -(inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (v.eval s))):=by
          have : ∀ s, dSign (ψs.eval s) ((v.smul (-1)).eval s) = -(dSign (ψs.eval s) (v.eval s)):=fun s => by
            rw [H1Per.smul_eval, neg_one_smul]
            ext j; simp only [dSign, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_neg_right]; ring
          simp_rw [this, intervalIntegral.integral_neg, inner_neg_right]
        rw [hL2_neg, hL1_neg] at hneg_v
        rw [hI_ext c d v (min_le_right _ _) hcd (le_max_right _ _) hv_supp] at hpos_v hneg_v
        dsimp only [μ]; rw [inner_neg_left, real_inner_smul_left]; linarith
      have hcmul_ne : cmul ≠ 0:=by
        intro hc0
        have hμ0 : μ = 0:=by simp [μ, hc0]
        obtain ⟨ψ', hd1, hd2⟩:=el_regularity_Ioo le_rfl hℓ_pos hℓ_le hnz hvar_b2
        exact el_zero_force_dirichlet hℓ_gt hℓ_le hpos hlt ψs.eval_continuous.continuousOn
          hψ0 (hzero ℓ ⟨le_rfl, hℓ_le⟩) hd1 (fun s hs => by simpa [hμ0, forceTerm] using hd2 s hs) hnz hw₀_bd
      exact hfinish μ hvar_b2 (by
        rw [he0_eq]
        have hcp : 0 < cmul:=lt_of_le_of_ne hcmul_nn (Ne.symm hcmul_ne)
        have he0_n : ‖e₀‖=1:=by
          rw [show e₀=‖w₀‖⁻¹ • w₀ from H1Per.signVec_of_ne_zero hw0_ne, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0_ne)]
        dsimp only [μ]
        rw [H1Per.signVec_of_ne_zero (neg_ne_zero.mpr (smul_ne_zero hcp.ne' (norm_pos_iff.mp (by linarith)))),
          norm_neg, norm_smul, Real.norm_of_nonneg hcp.le, he0_n, mul_one,
          smul_neg, smul_smul, inv_mul_cancel₀ hcp.ne', one_smul, neg_smul, smul_neg, neg_neg])
end ELTheorems
section PlanarityA
noncomputable def reflectVec {m : ℕ} (n v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  v-(2*inner ℝ n v) • n
lemma reflectVec_invol {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖=1) (v : EuclideanSpace ℝ (Fin m)) :
    reflectVec n (reflectVec n v)=v:=by
  dsimp only [reflectVec]
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  rw [show 2*(inner ℝ n v-2*inner ℝ n v) = -(2*inner ℝ n v) by ring, neg_smul, sub_neg_eq_add, sub_add_cancel]
lemma reflectVec_norm {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖=1) (v : EuclideanSpace ℝ (Fin m)) :
    ‖reflectVec n v‖=‖v‖:=by
  have hsq : ‖reflectVec n v‖ ^ 2=‖v‖ ^ 2:=by
    dsimp only [reflectVec]
    rw [norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm v n]; ring
  nlinarith [norm_nonneg (reflectVec n v), norm_nonneg v]
lemma reflectVec_add {m : ℕ} (n u v : EuclideanSpace ℝ (Fin m)) :
    reflectVec n (u+v)=reflectVec n u+reflectVec n v:=by
  dsimp only [reflectVec]; rw [inner_add_right, mul_add, add_smul]; abel
lemma reflectVec_smul {m : ℕ} (n : EuclideanSpace ℝ (Fin m)) (a : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    reflectVec n (a • v)=a • reflectVec n v:=by
  dsimp only [reflectVec]; rw [real_inner_smul_right, smul_sub, smul_smul]; congr 1; congr 1; ring
lemma reflectVec_signVec {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖=1) (v : EuclideanSpace ℝ (Fin m)) :
    reflectVec n (H1Per.signVec v)=H1Per.signVec (reflectVec n v):=by
  unfold H1Per.signVec
  by_cases hv : v=0
  · simp [hv, reflectVec]
  · have hrv : reflectVec n v ≠ 0:=fun h => hv (by rw [← reflectVec_invol hn v, h]; simp [reflectVec])
    simp only [hv, hrv, ↓reduceIte, reflectVec_smul, reflectVec_norm hn]
lemma reflectVec_eq_self_iff {m : ℕ} {n v : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖=1) :
    reflectVec n v=v ↔ inner ℝ n v=0:=by
  dsimp only [reflectVec]
  rw [sub_eq_self, smul_eq_zero]
  have hne : n ≠ 0:=norm_pos_iff.mp (by linarith)
  simp [hne]
noncomputable def reflectCLM {m : ℕ} (n : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun:=reflectVec n
      map_add':=reflectVec_add n
      map_smul':=fun a v => by simp [reflectVec_smul] }
lemma reflect_minimizer_orth {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL_gt : π < L) (hL_le : L ≤ 2*π)
    {ψs : H1Per m} (hadm : ψs.Admissible) (hlt : ψs.energy < 1) (hpos : 0 < ψs.energy)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    {μ : EuclideanSpace ℝ (Fin m)} {ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo 0 L, HasDerivAt ψs.eval (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo 0 L, HasDerivAt ψ' (-(ψs.energy • ψs.eval s)-forceTerm μ (ψs.eval s)) s)
    (hnz : ∀ s ∈ Ioo 0 L, ψs.eval s ≠ 0)
    (hzero : (∀ s ∈ Icc L (2*π), ψs.eval s=0) ∨ (L=2*π ∧ ∀ s, ψs.eval s ≠ 0))
    (hψ0 : L < 2*π → ψs.eval 0=0)
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hum : AEStronglyMeasurable u (volume.restrict (Ioc (0 : ℝ) (2*π))))
    (hubd : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ‖u s‖ ≤ 1)
    (husgn : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ψs.eval s ≠ 0 → u s=H1Per.signVec (ψs.eval s))
    (huint : ∫ s in (0 : ℝ)..2*π, u s=0)
    {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖=1)
    {a b s₁ : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb2 : b ≤ 2*π)
    (hs₁_mem : s₁ ∈ Ioo 0 L)
    (hs₁_end : s₁=a ∨ s₁=b)
    (hψa : inner ℝ n (ψs.eval a)=0)
    (hψb : inner ℝ n (ψs.eval b)=0)
    (hchord : inner ℝ n (∫ s in a..b, u s)=0) :
    (∀ s ∈ Ioo 0 L, inner ℝ n (ψs.eval s)=0) ∧ inner ℝ n μ = 0:=by
  have h2pi:=Real.two_pi_pos
  have hL_pos : 0 < L:=lt_trans Real.pi_pos hL_gt
  classical
  let g0 : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo a b then reflectVec n (ψs.g s) else ψs.g s
  let gR : ℝ → EuclideanSpace ℝ (Fin m):=perWrap g0
  have hg0_mem : MemLp g0 2 (volume.restrict (Ioc 0 (2*π))):=by
    have heq : g0=Set.indicator (Ioo a b) (fun s => reflectCLM n (ψs.g s))+Set.indicator (Ioo a b)ᶜ ψs.g:=by
      ext s; dsimp only [g0]; by_cases hs : s ∈ Ioo a b <;> simp [reflectCLM, hs, Set.indicator]
    rw [heq]
    exact ((clm_comp_memLp (reflectCLM n) ψs.hg_mem).indicator isOpen_Ioo.measurableSet).add
      (ψs.hg_mem.indicator isOpen_Ioo.measurableSet.compl)
  have hgR_mem : MemLp gR 2 (volume.restrict (Ioc 0 (2*π))) :=
    hg0_mem.ae_eq (perWrap_ae_eq g0).symm
  have hprim : ∀ s ∈ Icc (0 : ℝ) (2*π),
      ψs.eval 0 + ∫ t in (0 : ℝ)..s, gR t=if s ∈ Ioo a b then reflectVec n (ψs.eval s) else ψs.eval s:=by
    intro s hs
    have heq_g : ∫ t in (0 : ℝ)..s, gR t = ∫ t in (0 : ℝ)..s, g0 t:=by
      rw [integral_of_le hs.1, integral_of_le hs.1]
      exact MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) (perWrap_ae_eq g0))
    rw [heq_g]
    have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 2*π → IntervalIntegrable g0 volume x y:=fun x y hx hxy hy =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Ioc_subset_Ioc hx hy))
    have hRa : reflectVec n (ψs.eval a) = ψs.eval a:=(reflectVec_eq_self_iff hn).mpr hψa
    have hRb : reflectVec n (ψs.eval b) = ψs.eval b:=(reflectVec_eq_self_iff hn).mpr hψb
    by_cases h1 : s ≤ a
    · have hnot : s ∉ Ioo a b:=fun h => not_lt_of_ge h1 h.1
      rw [if_neg hnot]
      have : ∫ t in (0 : ℝ)..s, g0 t = ∫ t in (0 : ℝ)..s, ψs.g t :=
        integral_congr fun t ht => by
          rw [uIcc_of_le hs.1] at ht
          dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.2, h.1, h1])]
      rw [this]
      have hsub:=ψs.eval_sub 0 s
      exact (eq_add_of_sub_eq' hsub).symm
    · push_neg at h1
      by_cases h2 : s < b
      · have hin : s ∈ Ioo a b:=⟨h1, h2⟩
        rw [if_pos hin, ← integral_add_adjacent_intervals (hi 0 a le_rfl ha0 (hab.le.trans hb2)) (hi a s ha0 h1.le hs.2)]
        have hL : ∫ t in (0 : ℝ)..a, g0 t = ∫ t in (0 : ℝ)..a, ψs.g t :=
          integral_congr fun t ht => by
            rw [uIcc_of_le ha0] at ht
            dsimp only [g0]; rw [if_neg (fun h => not_lt_of_ge ht.2 h.1)]
        have hM : ∫ t in a..s, g0 t=reflectVec n (∫ t in a..s, ψs.g t):=by
          rw [integral_of_le h1.le, integral_of_le h1.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo a s, g0 t = ∫ t in Ioo a s, reflectCLM n (ψs.g t) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_pos ⟨ht.1, ht.2.trans h2⟩]; rfl
          rw [this, (reflectCLM n).integral_comp_comm ((ψs.hg_int_Ioc.mono_set (Ioc_subset_Ioc ha0 hs.2)).mono_set Ioo_subset_Ioc_self)]; rfl
        rw [hL, hM, ← ψs.eval_sub 0 a, ← ψs.eval_sub a s]
        have : reflectVec n (ψs.eval s - ψs.eval a)=reflectVec n (ψs.eval s)-reflectVec n (ψs.eval a):=by
          dsimp only [reflectVec]; rw [inner_sub_right, mul_sub, sub_smul]; abel
        rw [this, hRa]; abel
      · push_neg at h2
        have hnot : s ∉ Ioo a b:=fun h => not_lt_of_ge h2 h.2
        rw [if_neg hnot,
          ← integral_add_adjacent_intervals (hi 0 a le_rfl ha0 (hab.le.trans hb2)) (hi a s ha0 (hab.le.trans h2) hs.2),
          ← integral_add_adjacent_intervals (hi a b ha0 hab.le hb2) (hi b s (ha0.trans hab.le) h2 hs.2)]
        have hL : ∫ t in (0 : ℝ)..a, g0 t = ∫ t in (0 : ℝ)..a, ψs.g t :=
          integral_congr fun t ht => by
            rw [uIcc_of_le ha0] at ht
            dsimp only [g0]; rw [if_neg (fun h => not_lt_of_ge ht.2 h.1)]
        have hM : ∫ t in a..b, g0 t=reflectVec n (∫ t in a..b, ψs.g t):=by
          rw [integral_of_le hab.le, integral_of_le hab.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo a b, g0 t = ∫ t in Ioo a b, reflectCLM n (ψs.g t) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_pos ht]; rfl
          rw [this, (reflectCLM n).integral_comp_comm ((ψs.hg_int_Ioc.mono_set (Ioc_subset_Ioc ha0 hb2)).mono_set Ioo_subset_Ioc_self)]; rfl
        have hR : ∫ t in b..s, g0 t = ∫ t in b..s, ψs.g t :=
          integral_congr fun t ht => by
            rw [uIcc_of_le h2] at ht
            dsimp only [g0]; rw [if_neg (fun h => not_lt_of_ge ht.1 h.2)]
        rw [hL, hM, hR, ← ψs.eval_sub 0 a, ← ψs.eval_sub a b, ← ψs.eval_sub b s]
        have : reflectVec n (ψs.eval b - ψs.eval a)=reflectVec n (ψs.eval b)-reflectVec n (ψs.eval a):=by
          dsimp only [reflectVec]; rw [inner_sub_right, mul_sub, sub_smul]; abel
        rw [this, hRa, hRb]; abel
  let ψR : H1Per m :=
    { ψ₀:=ψs.eval 0
      g:=gR
      hg_per:=perWrap_periodic g0
      hg_mem:=hgR_mem
      hmean:=by
        have h:=hprim (2*π) ⟨h2pi.le, le_rfl⟩
        rw [if_neg (fun hn' => not_lt_of_ge hb2 hn'.2), show ψs.eval (2*π) = ψs.eval 0 by simpa using ψs.eval_periodic 0] at h
        exact add_left_cancel (h.trans (add_zero _).symm) }
  have hψR_eval : ∀ s ∈ Icc (0 : ℝ) (2*π),
      ψR.eval s=if s ∈ Ioo a b then reflectVec n (ψs.eval s) else ψs.eval s:=hprim
  have hψR_mass : ψR.mass=1:=by
    rw [← hadm.1]; dsimp only [H1Per.mass]
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le h2pi.le] at hs; rw [hψR_eval s hs]; split_ifs <;> simp [reflectVec_norm hn]
  have hψR_energy : ψR.energy = ψs.energy:=by
    dsimp only [H1Per.energy]
    rw [integral_of_le h2pi.le, integral_of_le h2pi.le]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [perWrap_ae_eq g0] with s hs
    rw [show ψR.g s=g0 s from hs]; dsimp only [g0]; split_ifs <;> simp [reflectVec_norm hn]
  let uR : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo a b then reflectVec n (u s) else u s
  have hψR_adm : ψR.Admissible:=by
    refine ⟨hψR_mass, uR, ?_, ?_, ?_, ?_⟩
    · have heq : uR=Set.indicator (Ioo a b) (fun s => reflectCLM n (u s))+Set.indicator (Ioo a b)ᶜ u:=by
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
      · have hvs : ψs.eval s ≠ 0:=fun hz => hne (by simp [hz, reflectVec])
        rw [hs hvs, reflectVec_signVec hn]
      · exact hs hne
    · have hu_int : IntervalIntegrable u volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((MemLp.of_bound hum 1 hubd).integrable one_le_two)
      have hdiff : ∫ s in (0 : ℝ)..2*π, (uR s-u s)=0:=by
        rw [integral_of_le h2pi.le]
        have heq_f : (fun s => uR s-u s)=Set.indicator (Ioo a b) (fun s => (-(2*inner ℝ n (u s))) • n):=by
          funext s; dsimp only [uR]; by_cases hs : s ∈ Ioo a b
          · rw [if_pos hs, Set.indicator_of_mem hs]; dsimp only [reflectVec]; rw [neg_smul]; abel
          · rw [if_neg hs, Set.indicator_of_notMem hs, sub_self]
        rw [heq_f, MeasureTheory.integral_indicator isOpen_Ioo.measurableSet,
          Measure.restrict_restrict isOpen_Ioo.measurableSet,
          inter_eq_self_of_subset_left (show Ioo a b ⊆ Ioc 0 (2*π) from fun s hs => ⟨lt_of_le_of_lt ha0 hs.1, hs.2.le.trans hb2⟩),
          _root_.integral_smul_const, MeasureTheory.integral_neg, MeasureTheory.integral_const_mul]
        have hclm:=(innerSL ℝ n).integral_comp_comm (IntegrableOn.mono_set (show IntegrableOn u (Ioc 0 (2*π)) volume from (MemLp.of_bound hum 1 hubd).integrable one_le_two)
          (show Ioo a b ⊆ Ioc 0 (2*π) from fun s hs => ⟨lt_of_le_of_lt ha0 hs.1, hs.2.le.trans hb2⟩))
        have hin0 : ∫ s in Ioo a b, inner ℝ n (u s)=0:=by
          rw [show ∫ s in Ioo a b, inner ℝ n (u s)=inner ℝ n (∫ s in Ioo a b, u s) by simpa [innerSL_apply_apply] using hclm,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hab.le, hchord]
        rw [hin0, mul_zero, neg_zero, zero_smul]
      have huR_m : AEStronglyMeasurable uR (volume.restrict (Ioc 0 (2*π))):=by
        have heq : uR=Set.indicator (Ioo a b) (fun s => reflectCLM n (u s))+Set.indicator (Ioo a b)ᶜ u:=by
          funext s; by_cases hs : s ∈ Ioo a b
          · simp only [uR, if_pos hs, Pi.add_apply, Set.indicator_of_mem hs, Set.indicator_of_notMem (show s ∉ (Ioo a b)ᶜ from not_not.mpr hs), add_zero]; rfl
          · simp only [uR, if_neg hs, Pi.add_apply, Set.indicator_of_notMem hs, Set.indicator_of_mem (show s ∈ (Ioo a b)ᶜ from hs), zero_add]
        rw [heq]
        exact (((reflectCLM n).continuous.comp_aestronglyMeasurable hum).indicator isOpen_Ioo.measurableSet).add
          (hum.indicator isOpen_Ioo.measurableSet.compl)
      have huR_int : IntervalIntegrable uR volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
          ((MemLp.of_bound huR_m 1 (hubd.mono fun s hb => by dsimp only [uR]; split_ifs <;> [rwa [reflectVec_norm hn]; exact hb])).integrable one_le_two)
      have : ∫ s in (0 : ℝ)..2*π, uR s=(∫ s in (0 : ℝ)..2*π, (uR s-u s)) + ∫ s in (0 : ℝ)..2*π, u s:=by
        rw [← intervalIntegral.integral_add (huR_int.sub hu_int) hu_int]
        exact integral_congr fun s _ => by abel
      rw [this, hdiff, huint, add_zero]
  have hψR_min : ∀ ψ : H1Per m, ψ.Admissible → ψR.energy ≤ ψ.energy:=fun ψ hψ => hψR_energy.symm ▸ hmin ψ hψ
  have hψR_nz : ∀ s ∈ Ioo 0 L, ψR.eval s ≠ 0:=fun s hs => by
    rw [hψR_eval s ⟨hs.1.le, hs.2.le.trans hL_le⟩]
    split_ifs
    · exact fun hz => hnz s hs (by rw [← reflectVec_invol hn (ψs.eval s), hz]; simp [reflectVec])
    · exact hnz s hs
  have hψR_C2 : ∃ (μR : EuclideanSpace ℝ (Fin m)) (ψR' : ℝ → EuclideanSpace ℝ (Fin m)),
      (∀ s ∈ Ioo 0 L, HasDerivAt ψR.eval (ψR' s) s) ∧
      (∀ s ∈ Ioo 0 L, HasDerivAt ψR' (-(ψs.energy • ψR.eval s)-forceTerm μR (ψR.eval s)) s):=by
    rcases hzero with hzero_B | ⟨hLeq, hall_nz⟩
    · have hψR_zero : ∀ s ∈ Icc L (2*π), ψR.eval s=0:=fun s hs => by
        rw [hψR_eval s ⟨hL_pos.le.trans hs.1, hs.2⟩, hzero_B s hs]; split_ifs <;> simp [reflectVec]
      have hψR_0 : ψR.eval 0=0:=by
        by_cases hltL : L < 2*π
        · rw [hψR_eval 0 ⟨le_rfl, h2pi.le⟩, if_neg (fun h => not_lt_of_ge ha0 h.1)]; exact hψ0 hltL
        · have h:=hzero_B (2*π) ⟨hL_le, le_rfl⟩
          have hp : ψs.eval (2*π) = ψs.eval 0:=by simpa using ψs.eval_periodic 0
          rw [hψR_eval 0 ⟨le_rfl, h2pi.le⟩, if_neg (fun h' => not_lt_of_ge ha0 h'.1), ← hp, h]
      obtain ⟨μR, ψR', _, _, h1, h2, _, _⟩:=el_caseB_interval hm hL_gt hL_le hψR_adm (hψR_energy ▸ hlt) (hψR_energy ▸ hpos) hψR_min hψR_nz hψR_zero hψR_0
      exact ⟨μR, ψR', h1, fun s hs => hψR_energy ▸ h2 s hs⟩
    · have hfull : ∀ s, ψR.eval s ≠ 0:=fun s => by
        let k : ℤ:=⌊s/(2*π)⌋
        let s' : ℝ:=s-(k : ℝ)*(2*π)
        have hm' : s' ∈ Ico 0 (2*π):=by
          have h1:=(le_div_iff₀ h2pi).mp (Int.floor_le (s/(2*π)))
          have h2:=(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (s/(2*π)))
          exact ⟨by dsimp only [s']; linarith, by dsimp only [s']; linarith⟩
        have heq_p : ψR.eval s' = ψR.eval s:=by
          have hx : s'=s+((-k : ℤ) : ℝ)*(2*π):=by dsimp only [s']; push_cast; ring
          rw [hx]; exact ψR.eval_periodic.int_mul (-k) s
        rw [← heq_p, hψR_eval s' ⟨hm'.1, hm'.2.le⟩]
        split_ifs
        · exact fun hz => hall_nz s' (by rw [← reflectVec_invol hn (ψs.eval s'), hz]; simp [reflectVec])
        · exact hall_nz s'
      obtain ⟨μR, ψR', _, _, _, h1, h2, _, _⟩:=el_caseA_full hm hψR_adm (hψR_energy ▸ hlt) (hψR_energy ▸ hpos) hψR_min hfull
      exact ⟨μR, ψR', fun s _ => h1 s, fun s _ => hψR_energy ▸ h2 s⟩
  obtain ⟨μR, ψR', hRd1, hRd2⟩:=hψR_C2
  have h1_side : (∀ᶠ s in 𝓝[<] s₁, ψR.eval s = ψs.eval s) ∧ (∀ᶠ s in 𝓝[>] s₁, ψR.eval s=reflectVec n (ψs.eval s)) ∨
      (∀ᶠ s in 𝓝[<] s₁, ψR.eval s=reflectVec n (ψs.eval s)) ∧ (∀ᶠ s in 𝓝[>] s₁, ψR.eval s = ψs.eval s):=by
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
  have hmatch : ψ' s₁=reflectVec n (ψ' s₁) ∧
      -(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁) =
        reflectVec n (-(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁)):=by
    have hside_eq : ∀ (S : Set ℝ) (hSo : IsOpen S) [(𝓝[S] s₁).NeBot]
        (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)),
        (∀ᶠ s in 𝓝[S] s₁, s ∈ Ioo 0 L ∧ s ≠ s₁ ∧ ψR.eval s=T (ψs.eval s)) →
        (ψR' s₁=T (ψ' s₁)) ∧
        (-(ψs.energy • ψR.eval s₁)-forceTerm μR (ψR.eval s₁) =
          T (-(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁))):=by
      intro S hSo _ T hev
      have hψs1_eq : ψR.eval s₁=T (ψs.eval s₁):=by
        have hl1 : Tendsto ψR.eval (𝓝[S] s₁) (𝓝 (ψR.eval s₁)) :=
          (hRd1 s₁ hs₁_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hl2 : Tendsto (fun s => T (ψs.eval s)) (𝓝[S] s₁) (𝓝 (T (ψs.eval s₁))) :=
          (T.continuous.continuousAt.comp (hd1 s₁ hs₁_mem).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique hl1 (hl2.congr' (hev.mono fun s h => h.2.2.symm))
      have hTd : HasDerivAt (fun s => T (ψs.eval s)) (T (ψ' s₁)) s₁:=T.hasFDerivAt.comp_hasDerivAt s₁ (hd1 s₁ hs₁_mem)
      have hTd2 : HasDerivAt (fun s => T (ψ' s)) (T (-(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁))) s₁ :=
        T.hasFDerivAt.comp_hasDerivAt s₁ (hd2 s₁ hs₁_mem)
      have hev_ne : 𝓝[S] s₁ ≤ 𝓝[≠] s₁:=le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hev.mono fun s h => h.2.1))
      have hlimR : Tendsto (fun s => (s-s₁)⁻¹ • (ψR.eval s - ψR.eval s₁)) (𝓝[S] s₁) (𝓝 (ψR' s₁)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hRd1 s₁ hs₁_mem)).mono_left hev_ne
      have hlimT : Tendsto (fun s => (s-s₁)⁻¹ • (T (ψs.eval s)-T (ψs.eval s₁))) (𝓝[S] s₁) (𝓝 (T (ψ' s₁))) :=
        (hasDerivAt_iff_tendsto_slope.mp hTd).mono_left hev_ne
      have heq1 : ψR' s₁=T (ψ' s₁):=tendsto_nhds_unique hlimR
        (hlimT.congr' (hev.mono fun s h => by simp [slope_def_module, h.2.2, hψs1_eq]))
      have hev' : ∀ᶠ s in 𝓝[S] s₁, ψR' s=T (ψ' s):=by
        obtain ⟨U, hU_mem, hU_sub⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
        obtain ⟨V, hV_sub, hVo, hV_mem⟩:=mem_nhds_iff.mp hU_mem
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hV_mem), self_mem_nhdsWithin] with s hsV hsS
        have hs_in : s ∈ Ioo 0 L:=(hU_sub ⟨hV_sub hsV, hsS⟩).1
        have hloc : ψR.eval =ᶠ[𝓝 s] fun t => T (ψs.eval t) :=
          eventually_of_mem ((hVo.inter hSo).mem_nhds ⟨hsV, hsS⟩) fun t ht => (hU_sub ⟨hV_sub ht.1, ht.2⟩).2.2
        exact (hRd1 s hs_in).unique ((T.hasFDerivAt.comp_hasDerivAt s (hd1 s hs_in)).congr_of_eventuallyEq hloc)
      have hlimR2 : Tendsto (fun s => (s-s₁)⁻¹ • (ψR' s - ψR' s₁)) (𝓝[S] s₁)
          (𝓝 (-(ψs.energy • ψR.eval s₁)-forceTerm μR (ψR.eval s₁))) :=
        (hasDerivAt_iff_tendsto_slope.mp (hRd2 s₁ hs₁_mem)).mono_left hev_ne
      have hlimT2 : Tendsto (fun s => (s-s₁)⁻¹ • (T (ψ' s)-T (ψ' s₁))) (𝓝[S] s₁)
          (𝓝 (T (-(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁)))) :=
        (hasDerivAt_iff_tendsto_slope.mp hTd2).mono_left hev_ne
      have heq2:=tendsto_nhds_unique hlimR2
        (hlimT2.congr' (hev'.mono fun s h => by simp [slope_def_module, h, heq1]))
      exact ⟨heq1, heq2⟩
    rcases h1_side with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · have h1:=hside_eq (Iio s₁) isOpen_Iio (ContinuousLinearMap.id ℝ _)
        (by filter_upwards [hL, Ioo_mem_nhdsLT hs₁_mem.1] with s hs hi; exact ⟨⟨hi.1, hi.2.trans hs₁_mem.2⟩, hi.2.ne, hs⟩)
      have h2:=hside_eq (Ioi s₁) isOpen_Ioi (reflectCLM n)
        (by filter_upwards [hR, Ioo_mem_nhdsGT hs₁_mem.2] with s hs hi; exact ⟨⟨hs₁_mem.1.trans hi.1, hi.2⟩, hi.1.ne', hs⟩)
      exact ⟨h1.1.symm.trans h2.1, by
        have hψ_eq : ψR.eval s₁ = ψs.eval s₁:=by
          rw [hψR_eval s₁ ⟨hs₁_mem.1.le, hs₁_mem.2.le.trans hL_le⟩]
          split_ifs <;> [exact (reflectVec_eq_self_iff hn).mpr (by rcases hs₁_end with rfl | rfl <;> assumption); rfl]
        rw [hψ_eq] at h1 h2; exact h1.2.symm.trans h2.2⟩
    · have h1:=hside_eq (Iio s₁) isOpen_Iio (reflectCLM n)
        (by filter_upwards [hL, Ioo_mem_nhdsLT hs₁_mem.1] with s hs hi; exact ⟨⟨hi.1, hi.2.trans hs₁_mem.2⟩, hi.2.ne, hs⟩)
      have h2:=hside_eq (Ioi s₁) isOpen_Ioi (ContinuousLinearMap.id ℝ _)
        (by filter_upwards [hR, Ioo_mem_nhdsGT hs₁_mem.2] with s hs hi; exact ⟨⟨hs₁_mem.1.trans hi.1, hi.2⟩, hi.1.ne', hs⟩)
      exact ⟨h2.1.symm.trans h1.1, by
        have hψ_eq : ψR.eval s₁ = ψs.eval s₁:=by
          rw [hψR_eval s₁ ⟨hs₁_mem.1.le, hs₁_mem.2.le.trans hL_le⟩]
          split_ifs <;> [exact (reflectVec_eq_self_iff hn).mpr (by rcases hs₁_end with rfl | rfl <;> assumption); rfl]
        rw [hψ_eq] at h1 h2; exact h2.2.symm.trans h1.2⟩
  have hψ'_orth : inner ℝ n (ψ' s₁)=0:=(reflectVec_eq_self_iff hn).mp hmatch.1.symm
  have hμ_orth : inner ℝ n μ = 0:=by
    have hψ_s1 : inner ℝ n (ψs.eval s₁)=0:=by rcases hs₁_end with rfl | rfl <;> assumption
    have heq:=hmatch.2
    have hRψ : reflectVec n (-(ψs.energy • ψs.eval s₁)) = -(ψs.energy • ψs.eval s₁) :=
      (reflectVec_eq_self_iff hn).mpr (by rw [inner_neg_right, real_inner_smul_right, hψ_s1, mul_zero, neg_zero])
    have hsub : reflectVec n (-(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁)) =
        -(ψs.energy • ψs.eval s₁)-reflectVec n (forceTerm μ (ψs.eval s₁)):=by
      have : ∀ x y, reflectVec n (x-y)=reflectVec n x-reflectVec n y:=fun x y => by
        dsimp only [reflectVec]; rw [inner_sub_right, mul_sub, sub_smul]; abel
      rw [this, hRψ]
    rw [hsub] at heq
    have hft : reflectVec n (forceTerm μ (ψs.eval s₁))=forceTerm μ (ψs.eval s₁):=by
      have:=congrArg (fun v => -(ψs.energy • ψs.eval s₁)-v) heq
      simpa [sub_sub_cancel] using this.symm
    have hft_orth : inner ℝ n (forceTerm μ (ψs.eval s₁))=0:=(reflectVec_eq_self_iff hn).mp hft
    dsimp only [forceTerm] at hft_orth
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      H1Per.signVec_of_ne_zero (hnz s₁ hs₁_mem), real_inner_smul_right, hψ_s1, mul_zero, mul_zero, sub_zero] at hft_orth
    exact (mul_eq_zero.mp hft_orth).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hnz s₁ hs₁_mem)))
  have hψ_s1 : inner ℝ n (ψs.eval s₁)=0:=by rcases hs₁_end with rfl | rfl <;> assumption
  exact ⟨el_stays_in_span3 hd1 hd2 hnz hs₁_mem hψ_s1 hψ'_orth hμ_orth, hμ_orth⟩
lemma exists_frontier_not_in_curve
    {Γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hLip : ∀ s t, ‖Γ s - Γ t‖ ≤ |s-t|)
    {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hsub : Γ '' Icc (0 : ℝ) (2*π) ⊆ K)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ interior K) :
    ∃ P ∈ frontier K, P ∉ Γ '' Icc (0 : ℝ) (2*π):=by
  obtain ⟨ε2, hε2_pos, hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  set ε : ℝ:=ε2/2
  have hε_pos : 0 < ε:=by dsimp only [ε]; linarith only [hε2_pos]
  set δ : ℝ:=ε / 4
  have hδ_pos : 0 < δ:=by dsimp only [δ]; linarith only [hε_pos]
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3):=fun i => EuclideanSpace.single i (1 : ℝ)
  let dir : ℝ × ℝ → EuclideanSpace ℝ (Fin 3):=fun p => p.1 • e 0+p.2 • e 1 + ε • e 2
  have hdir_in : ∀ p ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ, x₀+dir p ∈ K:=fun p hp => by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hsq : ‖dir p‖ ^ 2=p.1 ^ 2+p.2 ^ 2 + ε ^ 2:=by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [dir, e, PiLp.single_apply]
    have h1 : |p.1| ≤ δ:=abs_le.mpr hp.1
    have h2 : |p.2| ≤ δ:=abs_le.mpr hp.2
    have hsq_lt : ‖dir p‖ ^ 2 < ε2 ^ 2:=by
      rw [hsq]
      have hp1 : p.1 ^ 2 ≤ δ ^ 2:=by nlinarith only [sq_abs p.1, h1, abs_nonneg p.1, hδ_pos]
      have hp2 : p.2 ^ 2 ≤ δ ^ 2:=by nlinarith only [sq_abs p.2, h2, abs_nonneg p.2, hδ_pos]
      have hε2_eq : ε2=2 * ε:=by dsimp only [ε]; ring
      have hδ_eq : ε = 4 * δ:=by dsimp only [δ]; ring
      nlinarith only [hp1, hp2, hε2_eq, hδ_eq, hδ_pos]
    nlinarith [norm_nonneg (dir p), hε2_pos]
  let ρ : ℝ × ℝ → ℝ:=fun p => sSup {r : ℝ | 0 ≤ r ∧ x₀+r • dir p ∈ K}
  let Pmap : ℝ × ℝ → EuclideanSpace ℝ (Fin 3):=fun p => x₀ + ρ p • dir p
  obtain ⟨R, hR⟩:=hK_comp.isBounded.subset_closedBall x₀
  have hρ_spec : ∀ p ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ,
      1 ≤ ρ p ∧ Pmap p ∈ frontier K:=fun p hp => by
    let S:={r : ℝ | 0 ≤ r ∧ x₀+r • dir p ∈ K}
    have h1_mem : (1 : ℝ) ∈ S:=⟨zero_le_one, by simpa [one_smul] using hdir_in p hp⟩
    have hdir_ge : ε ≤ ‖dir p‖:=by
      have hsq : ‖dir p‖ ^ 2=p.1 ^ 2+p.2 ^ 2 + ε ^ 2:=by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [dir, e, PiLp.single_apply]
      nlinarith [norm_nonneg (dir p), sq_nonneg p.1, sq_nonneg p.2, hε_pos]
    have hS_bdd : BddAbove S:=⟨max R 0 / ε, fun r ⟨hr, hmem⟩ => by
      have hd:=hR hmem; rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr] at hd
      rw [le_div_iff₀ hε_pos]
      exact (mul_le_mul_of_nonneg_left hdir_ge hr).trans (hd.trans (le_max_left R 0))⟩
    have hS_cl : IsClosed S:=isClosed_Ici.inter (hK_comp.isClosed.preimage (by fun_prop))
    have hρ_mem : ρ p ∈ S:=hS_cl.csSup_mem ⟨1, h1_mem⟩ hS_bdd
    have hρ_ge : 1 ≤ ρ p:=le_csSup hS_bdd h1_mem
    refine ⟨hρ_ge, subset_closure hρ_mem.2, ?_⟩
    intro hint
    obtain ⟨η, hη_pos, hη_sub⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    set t:=η / (2*(‖dir p‖+1))
    have ht_pos : 0 < t:=div_pos hη_pos (by positivity)
    have hmore : ρ p+t ∈ S:=⟨by linarith, hη_sub (by
      rw [Metric.mem_ball, dist_eq_norm]
      have : (x₀+(ρ p+t) • dir p)-Pmap p=t • dir p:=by dsimp only [Pmap]; rw [add_smul]; abel
      rw [this, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t*‖dir p‖ < t*(‖dir p‖+1):=mul_lt_mul_of_pos_left (by linarith) ht_pos
        _ = η / 2:=by dsimp only [t]; field_simp [(by positivity : (0 : ℝ) < ‖dir p‖+1).ne']
        _ < η:=by linarith)⟩
    linarith [le_csSup hS_bdd hmore]
  by_contra hall
  push_neg at hall
  let Φ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ:=fun y =>
    (ε * (y-x₀) 0/(y-x₀) 2, ε * (y-x₀) 1/(y-x₀) 2)
  have hΦ_inv : ∀ p ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ, Φ (Pmap p)=p:=fun p hp => by
    have hge1:=(hρ_spec p hp).1
    have hρ_ne : ρ p ≠ 0:=by linarith
    have hz : (Pmap p-x₀) 2 = ρ p * ε:=by simp [Pmap, dir, e, PiLp.single_apply]
    have hx : (Pmap p-x₀) 0 = ρ p*p.1:=by simp [Pmap, dir, e, PiLp.single_apply]
    have hy : (Pmap p-x₀) 1 = ρ p*p.2:=by simp [Pmap, dir, e, PiLp.single_apply]
    ext <;> simp [Φ, hx, hy, hz] <;> field_simp [hρ_ne, hε_pos.ne']
  set R':=max R 0+1
  set LΦ : ℝ:=2*R' / ε
  have hΦ_lip : ∀ y z, y ∈ K → z ∈ K → ε ≤ (y-x₀) 2 → ε ≤ (z-x₀) 2 →
      dist (Φ y) (Φ z) ≤ LΦ * ‖y-z‖:=fun y z hy hz hy2 hz2 => by
    have hcoord_lip : ∀ i : Fin 3, |ε * (y-x₀) i/(y-x₀) 2 - ε * (z-x₀) i/(z-x₀) 2| ≤ LΦ * ‖y-z‖:=fun i => by
      have hy_bd : |(y-x₀) i| ≤ R':=by
        have:=hR hy; rw [Metric.mem_closedBall, dist_eq_norm] at this
        have hi : |(y-x₀) i| ≤ ‖y-x₀‖:=by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y-x₀) i
        exact hi.trans (this.trans ((le_max_left R 0).trans (by linarith)))
      have hy2_p : 0 < (y-x₀) 2:=lt_of_lt_of_le hε_pos hy2
      have hz2_p : 0 < (z-x₀) 2:=lt_of_lt_of_le hε_pos hz2
      have heq : ε * (y-x₀) i/(y-x₀) 2 - ε * (z-x₀) i/(z-x₀) 2 =
          ε * (((y-x₀) i-(z-x₀) i)*(z-x₀) 2+(z-x₀) i*((z-x₀) 2-(y-x₀) 2))/((y-x₀) 2*(z-x₀) 2):=by
        field_simp [hy2_p.ne', hz2_p.ne']; ring
      rw [heq, abs_div, abs_mul, abs_of_pos hε_pos, abs_of_pos (mul_pos hy2_p hz2_p)]
      have hz_bd : |(z-x₀) i| ≤ R':=by
        have:=hR hz; rw [Metric.mem_closedBall, dist_eq_norm] at this
        have hi : |(z-x₀) i| ≤ ‖z-x₀‖:=by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z-x₀) i
        exact hi.trans (this.trans ((le_max_left R 0).trans (by linarith)))
      have hz2_bd : |(z-x₀) 2| ≤ R':=by
        have:=hR hz; rw [Metric.mem_closedBall, dist_eq_norm] at this
        have hi : |(z-x₀) 2| ≤ ‖z-x₀‖:=by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z-x₀) 2
        exact hi.trans (this.trans ((le_max_left R 0).trans (by linarith)))
      have hdiff_i : |(y-x₀) i-(z-x₀) i| ≤ ‖y-z‖:=by
        have : (y-x₀) i-(z-x₀) i=(y-z) i:=by simp
        rw [this]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y-z) i
      have hdiff_2 : |(z-x₀) 2-(y-x₀) 2| ≤ ‖y-z‖:=by
        rw [abs_sub_comm]; have : (y-x₀) 2-(z-x₀) 2=(y-z) 2:=by simp
        rw [this]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y-z) 2
      have hnum : |((y-x₀) i-(z-x₀) i)*(z-x₀) 2+(z-x₀) i*((z-x₀) 2-(y-x₀) 2)| ≤ 2*R'*‖y-z‖:=by
        calc _ ≤ |(y-x₀) i-(z-x₀) i| * |(z-x₀) 2| + |(z-x₀) i| * |(z-x₀) 2-(y-x₀) 2| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ ‖y-z‖*R'+R'*‖y-z‖:=add_le_add
              (mul_le_mul hdiff_i hz2_bd (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hz_bd hdiff_2 (abs_nonneg _) (by positivity))
          _=2*R'*‖y-z‖:=by ring
      have hden : ε ^ 2 ≤ (y-x₀) 2*(z-x₀) 2:=by nlinarith
      calc ε * |((y-x₀) i-(z-x₀) i)*(z-x₀) 2+(z-x₀) i*((z-x₀) 2-(y-x₀) 2)| / ((y-x₀) 2*(z-x₀) 2)
          ≤ ε * (2*R'*‖y-z‖) / ε ^ 2:=div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hnum hε_pos.le) (by positivity) hden
        _=LΦ * ‖y-z‖:=by dsimp only [LΦ]; field_simp [hε_pos.ne']
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨by simpa [Φ, Real.dist_eq] using hcoord_lip 0, by simpa [Φ, Real.dist_eq] using hcoord_lip 1⟩
  set C : ℝ:=LΦ * (2*π)
  have hC_pos : 0 < C:=by positivity
  obtain ⟨N, hN⟩:=exists_nat_gt (C ^ 2 / δ ^ 2)
  have hN_pos : 0 < N:=by
    by_contra h0; push_neg at h0; simp [Nat.le_zero.mp h0] at hN; linarith [div_pos (sq_pos_of_pos hC_pos) (sq_pos_of_pos hδ_pos)]
  classical
  have hcov' : Icc (-δ) δ ×ˢ Icc (-δ) δ ⊆
      ⋃ k ∈ Finset.range N,
        let A:={p ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ | ∃ τ ∈ Icc ((k : ℝ)*(2*π)/N) (((k : ℝ)+1)*(2*π)/N), Γ τ = Pmap p}
        if h : A.Nonempty then Metric.closedBall h.choose (C/N) else ∅:=by
    intro p hp
    obtain ⟨τ, hτ_mem, hτ_eq⟩:=hall (Pmap p) (hρ_spec p hp).2
    set k : ℕ:=min (Nat.floor (τ * (N : ℝ)/(2*π))) (N-1)
    have hk_lt : k < N:=by omega
    have hτ_k : τ ∈ Icc ((k : ℝ)*(2*π)/N) (((k : ℝ)+1)*(2*π)/N):=by
      have hN_p : (0 : ℝ) < N:=Nat.cast_pos.mpr hN_pos
      have h2pi:=Real.two_pi_pos
      by_cases hfl : Nat.floor (τ * (N : ℝ)/(2*π)) ≤ N-1
      · have hk_eq : k=Nat.floor (τ * (N : ℝ)/(2*π)):=min_eq_left hfl
        rw [hk_eq]
        constructor
        · have hτ_nn : 0 ≤ τ:=hτ_mem.1
          rw [div_le_iff₀ hN_p]; have:=(le_div_iff₀ h2pi).mp (Nat.floor_le (div_nonneg (mul_nonneg hτ_nn hN_p.le) h2pi.le)); linarith
        · rw [le_div_iff₀ hN_p]; have:=(div_lt_iff₀ h2pi).mp (Nat.lt_floor_add_one (τ * N/(2*π))); linarith
      · push_neg at hfl
        have hk_eq : k=N-1:=min_eq_right hfl.le
        rw [hk_eq]
        have hτ_ge : ((N-1 : ℕ) : ℝ) ≤ τ * (N : ℝ)/(2*π):=by
          have h1 : (N : ℝ) ≤ (Nat.floor (τ * (N : ℝ)/(2*π)) : ℝ):=by exact_mod_cast (by omega : N ≤ Nat.floor (τ * (N : ℝ)/(2*π)))
          have h2:=Nat.floor_le (div_nonneg (mul_nonneg hτ_mem.1 hN_p.le) h2pi.le)
          have h3 : ((N-1 : ℕ) : ℝ)=(N : ℝ)-1:=by rw [Nat.cast_sub (show 1 ≤ N by omega)]; norm_num
          linarith only [h1, h2, h3]
        constructor
        · rw [div_le_iff₀ hN_p]; have:=(le_div_iff₀ h2pi).mp hτ_ge; linarith
        · rw [show ((N-1 : ℕ) : ℝ)+1=(N : ℝ) by rw [Nat.cast_sub (show 1 ≤ N by omega)]; ring,
            mul_div_cancel_left₀ _ hN_p.ne']; exact hτ_mem.2
    refine mem_biUnion (Finset.mem_range.mpr hk_lt) ?_
    set A:={q ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ | ∃ σ ∈ Icc ((k : ℝ)*(2*π)/N) (((k : ℝ)+1)*(2*π)/N), Γ σ = Pmap q}
    have hAne : A.Nonempty:=⟨p, hp, τ, hτ_k, hτ_eq⟩
    rw [dif_pos hAne]
    obtain ⟨hq_mem, σ, hσ_k, hσ_eq⟩:=hAne.choose_spec
    rw [Metric.mem_closedBall, ← hΦ_inv p hp, ← hΦ_inv hAne.choose hq_mem, ← hτ_eq, ← hσ_eq]
    have h1:=hΦ_lip (Γ τ) (Γ σ) (hsub ⟨τ, hτ_mem, rfl⟩)
      (hsub ⟨σ, ⟨(by positivity : 0 ≤ (k : ℝ)*(2*π)/N).trans hσ_k.1,
        hσ_k.2.trans (by rw [div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]; nlinarith [Real.two_pi_pos, (show ((k : ℝ)+1) ≤ N by exact_mod_cast hk_lt)])⟩, rfl⟩)
      (by rw [hτ_eq]; simp [Pmap, dir, e, PiLp.single_apply]; nlinarith [(hρ_spec p hp).1, hε_pos])
      (by rw [hσ_eq]; simp [Pmap, dir, e, PiLp.single_apply]; nlinarith [(hρ_spec hAne.choose hq_mem).1, hε_pos])
    have hdist_τσ : |τ - σ| ≤ (2*π)/N:=by
      have hsub_len : ((k : ℝ)+1)*(2*π)/N-(k : ℝ)*(2*π)/N=(2*π)/N:=by ring
      rw [abs_le]; constructor <;> linarith [hτ_k.1, hτ_k.2, hσ_k.1, hσ_k.2]
    exact h1.trans (mul_le_mul_of_nonneg_left ((hLip τ σ).trans hdist_τσ) (by positivity) |>.trans_eq (by dsimp only [C]; ring))
  have hLHS : (volume : Measure (ℝ × ℝ)) (Icc (-δ) δ ×ˢ Icc (-δ) δ)=ENNReal.ofReal ((2 * δ) ^ 2):=by
    rw [show (volume : Measure (ℝ × ℝ))=(volume : Measure ℝ).prod (volume : Measure ℝ) from rfl, Measure.prod_prod]
    simp only [Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith only [hδ_pos] : 0 ≤ δ - -δ)]; congr 1; ring
  have hball_vol : ∀ (c : ℝ × ℝ), (volume : Measure (ℝ × ℝ)) (Metric.closedBall c (C/N))=ENNReal.ofReal ((2*(C/N)) ^ 2):=fun c => by
    have hCN_nn : 0 ≤ C/(N : ℝ):=div_nonneg hC_pos.le (Nat.cast_nonneg N)
    have heq : Metric.closedBall c (C/N)=Icc (c.1-C/N) (c.1+C/N) ×ˢ Icc (c.2-C/N) (c.2+C/N):=by
      ext q; simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le, mem_prod, mem_Icc]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨⟨by linarith only [h1.1], by linarith only [h1.2]⟩, ⟨by linarith only [h2.1], by linarith only [h2.2]⟩⟩
    rw [heq, show (volume : Measure (ℝ × ℝ))=(volume : Measure ℝ).prod (volume : Measure ℝ) from rfl, Measure.prod_prod]
    simp only [Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith only [hCN_nn] : 0 ≤ c.1+C/N-(c.1-C/N))]; congr 1; ring
  have hle_vol:=(measure_mono (μ:=(volume : Measure (ℝ × ℝ))) hcov').trans (measure_biUnion_finset_le _ _)
  have hRHS : ∑ k ∈ Finset.range N, (volume : Measure (ℝ × ℝ))
      (if h : ({q ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ | ∃ σ ∈ Icc ((k : ℝ)*(2*π)/N) (((k : ℝ)+1)*(2*π)/N), Γ σ = Pmap q}).Nonempty
        then Metric.closedBall h.choose (C/N) else ∅) ≤ ENNReal.ofReal (4*C ^ 2/N):=by
    calc _ ≤ ∑ _ ∈ Finset.range N, ENNReal.ofReal ((2*(C/N)) ^ 2) :=
          Finset.sum_le_sum fun k _ => by split_ifs <;> [exact (hball_vol _).le; simp]
      _=(N : ENNReal)*ENNReal.ofReal ((2*(C/N)) ^ 2):=by simp
      _=ENNReal.ofReal (4*C ^ 2/N):=by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          congr 1; field_simp [(Nat.cast_pos.mpr hN_pos).ne']; ring
  have hvol_ineq : (2 * δ) ^ 2 ≤ 4*C ^ 2/N :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hLHS ▸ hle_vol.trans hRHS)
  have hN_p : (0 : ℝ) < N:=Nat.cast_pos.mpr hN_pos
  have:=(div_lt_iff₀ (sq_pos_of_pos hδ_pos)).mp hN
  have:=(le_div_iff₀ hN_p).mp hvol_ineq
  linarith
end PlanarityA
section PlanarityB
private lemma gram_sub2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₁ e₂ w : E} (h1 : ‖e₁‖=1) (h2 : ‖e₂‖=1) (h12 : inner ℝ e₁ e₂=0) :
    inner ℝ e₁ (w-inner ℝ e₁ w • e₁-inner ℝ e₂ w • e₂)=0 ∧
    inner ℝ e₂ (w-inner ℝ e₁ w • e₁-inner ℝ e₂ w • e₂)=0:=by
  have h11 : inner ℝ e₁ e₁=1:=by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have h22 : inner ℝ e₂ e₂=1:=by rw [real_inner_self_eq_norm_sq, h2, one_pow]
  have h21 : inner ℝ e₂ e₁=0:=by rw [real_inner_comm]; exact h12
  exact ⟨by rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h11, h12]; ring,
         by rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h21, h22]; ring⟩
private lemma gram_orth_sum2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₁ e₂ e₃ : E} (a b : ℝ) (h31 : inner ℝ e₃ e₁=0) (h32 : inner ℝ e₃ e₂=0) :
    inner ℝ e₃ (a • e₁+b • e₂)=0:=by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h31, h32]; ring
private lemma gram_proj_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : E} (hp : p ≠ 0) : inner ℝ (‖p‖⁻¹ • p) p=‖p‖ ∧ ‖p‖ • (‖p‖⁻¹ • p)=p :=
  ⟨by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp), one_mul],
   by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp), one_smul]⟩
def cross3 (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.equiv 2 (Fin 3 → ℝ) |>.symm
    ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]
lemma inner_cross3_left (a b : EuclideanSpace ℝ (Fin 3)) : inner ℝ (cross3 a b) a=0:=by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [cross3, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
lemma inner_cross3_right (a b : EuclideanSpace ℝ (Fin 3)) : inner ℝ (cross3 a b) b=0:=by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [cross3, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
lemma exists_unit_orth2_fin3 (a b : EuclideanSpace ℝ (Fin 3)) :
    ∃ n : EuclideanSpace ℝ (Fin 3), ‖n‖=1 ∧ inner ℝ n a=0 ∧ inner ℝ n b=0:=by
  have hnorm_mk : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → ‖‖v‖⁻¹ • v‖=1:=fun v hv => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  by_cases hc : cross3 a b ≠ 0
  · refine ⟨‖cross3 a b‖⁻¹ • cross3 a b, hnorm_mk _ hc, ?_, ?_⟩
    · rw [real_inner_smul_left, inner_cross3_left, mul_zero]
    · rw [real_inner_smul_left, inner_cross3_right, mul_zero]
  · push_neg at hc
    by_cases ha : a ≠ 0
    ·
      have hex : ∃ i : Fin 3, cross3 a (EuclideanSpace.single i 1) ≠ 0:=by
        by_contra hall; push_neg at hall
        have h0 : a 0=0:=by
          have:=congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hall 1)
          simp [cross3, PiLp.single_apply] at this; exact this
        have h1 : a 1=0:=by
          have:=congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (hall 2)
          simp [cross3, PiLp.single_apply] at this; exact this
        have h2 : a 2=0:=by
          have:=congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) (hall 0)
          simp [cross3, PiLp.single_apply] at this; exact this
        apply ha; ext i; fin_cases i <;> assumption
      obtain ⟨i, hi⟩:=hex
      have hdep : ∃ t : ℝ, b=t • a:=by
        have hpos : 0 < ‖a‖ ^ 2:=sq_pos_of_pos (norm_pos_iff.mpr ha)
        refine ⟨inner ℝ a b/‖a‖ ^ 2, ?_⟩
        have hsq : ‖a‖ ^ 2=a 0 ^ 2+a 1 ^ 2+a 2 ^ 2:=by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
        have h01 : a 0*b 1=a 1*b 0:=by
          have:=congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hc
          simp [cross3] at this; linarith
        have h12 : a 1*b 2=a 2*b 1:=by
          have:=congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hc
          simp [cross3] at this; linarith
        have h20 : a 2*b 0=a 0*b 2:=by
          have:=congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hc
          simp [cross3] at this; linarith
        have hin : inner ℝ a b=a 0*b 0+a 1*b 1+a 2*b 2:=by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [mul_comm]
        ext j; fin_cases j <;> simp only [PiLp.smul_apply, smul_eq_mul] <;> field_simp [hpos.ne'] <;>
          rw [hsq, hin]
        · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linear_combination -a.ofLp 1*h01+a.ofLp 2*h20
        · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linear_combination a.ofLp 0*h01-a.ofLp 2*h12
        · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linear_combination a.ofLp 1*h12-a.ofLp 0*h20
      obtain ⟨t, rfl⟩:=hdep
      let v:=cross3 a (EuclideanSpace.single i 1)
      refine ⟨‖v‖⁻¹ • v, hnorm_mk v hi, ?_, ?_⟩
      · rw [real_inner_smul_left, inner_cross3_left, mul_zero]
      · rw [real_inner_smul_left, real_inner_smul_right, inner_cross3_left, mul_zero, mul_zero]
    · push_neg at ha; subst ha
      by_cases hb : b ≠ 0
      · have hex : ∃ i : Fin 3, cross3 b (EuclideanSpace.single i 1) ≠ 0:=by
          by_contra hall; push_neg at hall
          have h0 : b 0=0:=by
            have:=congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hall 1)
            simp [cross3, PiLp.single_apply] at this; exact this
          have h1 : b 1=0:=by
            have:=congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (hall 2)
            simp [cross3, PiLp.single_apply] at this; exact this
          have h2 : b 2=0:=by
            have:=congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) (hall 0)
            simp [cross3, PiLp.single_apply] at this; exact this
          apply hb; ext i; fin_cases i <;> assumption
        obtain ⟨i, hi⟩:=hex
        let v:=cross3 b (EuclideanSpace.single i 1)
        exact ⟨‖v‖⁻¹ • v, hnorm_mk v hi, inner_zero_right _, by rw [real_inner_smul_left, inner_cross3_left, mul_zero]⟩
      · push_neg at hb; subst hb
        refine ⟨EuclideanSpace.single 0 1, by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, PiLp.single_apply],
          inner_zero_right _, inner_zero_right _⟩
lemma exists_unit_orth_fin {m : ℕ} (hm : 2 ≤ m) {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖=1) :
    ∃ v : EuclideanSpace ℝ (Fin m), ‖v‖=1 ∧ inner ℝ u v=0:=by
  let i0 : Fin m:=⟨0, by omega⟩
  let i1 : Fin m:=⟨1, by omega⟩
  have hne : i0 ≠ i1:=by simp [i0, i1, Fin.ext_iff]
  let w : EuclideanSpace ℝ (Fin m):=(u i1) • EuclideanSpace.single i0 1-(u i0) • EuclideanSpace.single i1 1
  by_cases hw : w ≠ 0
  · refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)], ?_⟩
    dsimp only [w]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
    simp only [conj_trivial, one_mul]; ring
  · push_neg at hw
    have hu0 : u i0=0:=by
      have:=congrArg (fun x : EuclideanSpace ℝ (Fin m) => x i1) hw
      simp [w, PiLp.single_apply, hne.symm] at this; exact this
    refine ⟨EuclideanSpace.single i0 1, by simp [EuclideanSpace.norm_eq, PiLp.single_apply], ?_⟩
    simp [EuclideanSpace.inner_single_right, hu0]
lemma exists_orthonormal_triple {m : ℕ} (hm : 3 ≤ m)
    {μ v w : EuclideanSpace ℝ (Fin m)} (hμ : μ ≠ 0) :
    ∃ e₁ e₂ e₃ : EuclideanSpace ℝ (Fin m),
      ‖e₁‖=1 ∧ ‖e₂‖=1 ∧ ‖e₃‖=1 ∧
      inner ℝ e₁ e₂=0 ∧ inner ℝ e₁ e₃=0 ∧ inner ℝ e₂ e₃=0 ∧
      μ = ‖μ‖ • e₁ ∧
      v=inner ℝ e₁ v • e₁+inner ℝ e₂ v • e₂+inner ℝ e₃ v • e₃ ∧
      w=inner ℝ e₁ w • e₁+inner ℝ e₂ w • e₂+inner ℝ e₃ w • e₃:=by
  have hnorm_mk : ∀ x : EuclideanSpace ℝ (Fin m), x ≠ 0 → ‖‖x‖⁻¹ • x‖=1:=fun x hx => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  let e₁ : EuclideanSpace ℝ (Fin m):=‖μ‖⁻¹ • μ
  have he₁ : ‖e₁‖=1:=hnorm_mk μ hμ
  have hμ_eq : μ = ‖μ‖ • e₁:=by dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hμ), one_smul]
  let pv:=v-inner ℝ e₁ v • e₁
  have hpv_orth : inner ℝ e₁ pv=0:=by
    dsimp only [pv]; rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one, sub_self]
  have he₂_ex : ∃ e₂ : EuclideanSpace ℝ (Fin m), ‖e₂‖=1 ∧ inner ℝ e₁ e₂=0 ∧
      v=inner ℝ e₁ v • e₁+inner ℝ e₂ v • e₂:=by
    by_cases hpv : pv ≠ 0
    · let e₂:=‖pv‖⁻¹ • pv
      have he₂ : ‖e₂‖=1:=hnorm_mk pv hpv
      have h12 : inner ℝ e₁ e₂=0:=by rw [real_inner_smul_right, hpv_orth, mul_zero]
      refine ⟨e₂, he₂, h12, ?_⟩
      have h2v : inner ℝ e₂ v=‖pv‖:=by
        have h21 : inner ℝ e₂ e₁=0:=by rw [real_inner_comm]; exact h12
        rw [show v=inner ℝ e₁ v • e₁+pv by dsimp only [pv]; abel, inner_add_right, real_inner_smul_right,
          h21, mul_zero, zero_add]
        exact (gram_proj_unit hpv).1
      rw [h2v, (gram_proj_unit hpv).2]; dsimp only [pv]; abel
    · push_neg at hpv
      obtain ⟨e₂, he₂, h12⟩:=exists_unit_orth_fin (by omega) he₁
      refine ⟨e₂, he₂, h12, ?_⟩
      have h2v : inner ℝ e₂ v=0:=by
        have hv1 : v=inner ℝ e₁ v • e₁:=sub_eq_zero.mp hpv
        rw [hv1, real_inner_smul_right, real_inner_comm e₁ e₂, h12, mul_zero]
      rw [h2v, zero_smul, add_zero]; exact sub_eq_zero.mp hpv
  obtain ⟨e₂, he₂, h12, hv_eq⟩:=he₂_ex
  let pw:=w-inner ℝ e₁ w • e₁-inner ℝ e₂ w • e₂
  have ⟨hpw1, hpw2⟩:=gram_sub2 (w:=w) he₁ he₂ h12
  have he₃_ex : ∃ e₃ : EuclideanSpace ℝ (Fin m), ‖e₃‖=1 ∧ inner ℝ e₁ e₃=0 ∧ inner ℝ e₂ e₃=0 ∧
      w=inner ℝ e₁ w • e₁+inner ℝ e₂ w • e₂+inner ℝ e₃ w • e₃:=by
    by_cases hpw : pw ≠ 0
    · let e₃:=‖pw‖⁻¹ • pw
      have he₃ : ‖e₃‖=1:=hnorm_mk pw hpw
      have h13 : inner ℝ e₁ e₃=0:=by rw [real_inner_smul_right, hpw1, mul_zero]
      have h23 : inner ℝ e₂ e₃=0:=by rw [real_inner_smul_right, hpw2, mul_zero]
      refine ⟨e₃, he₃, h13, h23, ?_⟩
      have h3w : inner ℝ e₃ w=‖pw‖:=by
        have h31 : inner ℝ e₃ e₁=0:=by rw [real_inner_comm]; exact h13
        have h32 : inner ℝ e₃ e₂=0:=by rw [real_inner_comm]; exact h23
        rw [show w=inner ℝ e₁ w • e₁+inner ℝ e₂ w • e₂+pw by dsimp only [pw]; abel,
          inner_add_right, gram_orth_sum2 _ _ h31 h32, zero_add]
        exact (gram_proj_unit hpw).1
      rw [h3w, (gram_proj_unit hpw).2]; dsimp only [pw]; abel
    · push_neg at hpw
      have hex : ∃ i : Fin m, EuclideanSpace.single i (1 : ℝ) -
          (e₁ i) • e₁-(e₂ i) • e₂ ≠ 0:=by
        by_contra hall; push_neg at hall
        let S : Submodule ℝ (EuclideanSpace ℝ (Fin m)):=Submodule.span ℝ {e₁, e₂}
        have hS_top : S = ⊤:=eq_top_iff.mpr fun x _ => by
          have hx : x = ∑ i : Fin m, x i • EuclideanSpace.single i 1:=by
            ext j; simp [Pi.single_apply]
          rw [hx]; refine S.sum_mem fun i _ => S.smul_mem _ ?_
          have hei : EuclideanSpace.single i (1 : ℝ)=(e₁ i) • e₁+(e₂ i) • e₂:=by
            have:=hall i; exact sub_eq_zero.mp (by rw [← this]; abel)
          rw [hei]
          exact S.add_mem (S.smul_mem _ (Submodule.subset_span (by simp))) (S.smul_mem _ (Submodule.subset_span (by simp)))
        have hrank_le : Module.finrank ℝ S ≤ 2:=by
          have h1:=finrank_span_le_card (R:=ℝ) ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin m)))
          have h2 : ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin m))).toFinset.card ≤ 2:=by
            classical
            rw [Set.toFinset_insert, Set.toFinset_singleton]
            exact (Finset.card_insert_le _ _).trans (by simp)
          exact h1.trans (by simpa using h2)
        have htop_r : Module.finrank ℝ S=m:=by rw [hS_top, finrank_top, finrank_euclideanSpace_fin]
        omega
      obtain ⟨i, hi⟩:=hex
      let qi:=EuclideanSpace.single i (1 : ℝ)-(e₁ i) • e₁-(e₂ i) • e₂
      let e₃:=‖qi‖⁻¹ • qi
      have hqi_eq : qi=EuclideanSpace.single i (1 : ℝ)-inner ℝ e₁ (EuclideanSpace.single i (1 : ℝ)) • e₁ -
          inner ℝ e₂ (EuclideanSpace.single i (1 : ℝ)) • e₂:=by
        dsimp only [qi]; simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
      have ⟨hq1, hq2⟩:=gram_sub2 (w:=EuclideanSpace.single i (1 : ℝ)) he₁ he₂ h12
      have h13 : inner ℝ e₁ e₃=0:=by dsimp only [e₃]; rw [real_inner_smul_right, hqi_eq, hq1, mul_zero]
      have h23 : inner ℝ e₂ e₃=0:=by dsimp only [e₃]; rw [real_inner_smul_right, hqi_eq, hq2, mul_zero]
      have hw12 : w=inner ℝ e₁ w • e₁+inner ℝ e₂ w • e₂:=sub_eq_zero.mp (by dsimp only [pw] at hpw; rw [← hpw]; abel)
      have h31 : inner ℝ e₃ e₁=0:=by rw [real_inner_comm]; exact h13
      have h32 : inner ℝ e₃ e₂=0:=by rw [real_inner_comm]; exact h23
      have h3w : inner ℝ e₃ w=0:=by rw [hw12]; exact gram_orth_sum2 _ _ h31 h32
      exact ⟨e₃, hnorm_mk qi hi, h13, h23, by rw [h3w, zero_smul, add_zero]; exact hw12⟩
  obtain ⟨e₃, he₃, h13, h23, hw_eq⟩:=he₃_ex
  refine ⟨e₁, e₂, e₃, he₁, he₂, he₃, h12, h13, h23, hμ_eq, ?_, hw_eq⟩
  have h31 : inner ℝ e₃ e₁=0:=by rw [real_inner_comm]; exact h13
  have h32 : inner ℝ e₃ e₂=0:=by rw [real_inner_comm]; exact h23
  have h3v : inner ℝ e₃ v=0:=by rw [hv_eq]; exact gram_orth_sum2 _ _ h31 h32
  rw [h3v, zero_smul, add_zero]; exact hv_eq
lemma planar_pair_of_orth_triple {m : ℕ}
    {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin m)}
    (he₁ : ‖e₁‖=1) (he₂ : ‖e₂‖=1) (he₃ : ‖e₃‖=1)
    (h12 : inner ℝ e₁ e₂=0) (h13 : inner ℝ e₁ e₃=0) (h23 : inner ℝ e₂ e₃=0)
    {n₃ : EuclideanSpace ℝ (Fin 3)} (hn₃ : ‖n₃‖=1) (hn₃_0 : n₃ 0=0) :
    ∃ f₂ : EuclideanSpace ℝ (Fin m),
      ‖f₂‖=1 ∧ inner ℝ e₁ f₂=0 ∧
      ∀ v : EuclideanSpace ℝ (Fin m),
        v=inner ℝ e₁ v • e₁+inner ℝ e₂ v • e₂+inner ℝ e₃ v • e₃ →
        inner ℝ (n₃ 0 • e₁+n₃ 1 • e₂+n₃ 2 • e₃) v=0 →
        v=inner ℝ e₁ v • e₁+inner ℝ f₂ v • f₂:=by
  have hsq : n₃ 1 ^ 2+n₃ 2 ^ 2=1:=by
    have:=congrArg (· ^ 2) hn₃
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, one_pow] at this
    simp [hn₃_0] at this; linarith
  let f₂ : EuclideanSpace ℝ (Fin m):=n₃ 2 • e₂-n₃ 1 • e₃
  refine ⟨f₂, ?_, ?_, ?_⟩
  · have hfsq : ‖f₂‖ ^ 2=1:=by
      dsimp only [f₂]
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he₂, he₃, mul_one, mul_one, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, h23]; linarith
    nlinarith [norm_nonneg f₂]
  · dsimp only [f₂]; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, h12, h13]; ring
  · intro v hv horth
    have hc : n₃ 1*inner ℝ e₂ v+n₃ 2*inner ℝ e₃ v=0:=by
      rw [hv] at horth
      simp only [hn₃_0, zero_smul, zero_add, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he₂, he₃, h12, h13, h23,
        real_inner_comm e₁ e₂, real_inner_comm e₁ e₃, real_inner_comm e₂ e₃] at horth
      linarith only [horth]
    have hf2v : inner ℝ f₂ v=n₃ 2*inner ℝ e₂ v-n₃ 1*inner ℝ e₃ v:=by
      rw [hv]; dsimp only [f₂]
      simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he₂, he₃, h12, h13, h23,
        real_inner_comm e₁ e₂, real_inner_comm e₁ e₃, real_inner_comm e₂ e₃]; ring
    conv_lhs => rw [hv]
    rw [hf2v]; dsimp only [f₂]
    have hcoeff2 : (n₃ 2*inner ℝ e₂ v-n₃ 1*inner ℝ e₃ v)*n₃ 2=inner ℝ e₂ v:=by
      linear_combination inner ℝ e₂ v*hsq-n₃ 1*hc
    have hcoeff3 : -((n₃ 2*inner ℝ e₂ v-n₃ 1*inner ℝ e₃ v)*n₃ 1)=inner ℝ e₃ v:=by
      linear_combination inner ℝ e₃ v*hsq-n₃ 2*hc
    rw [smul_sub, smul_smul, smul_smul, hcoeff2]
    have : (n₃ 2*inner ℝ e₂ v-n₃ 1*inner ℝ e₃ v)*n₃ 1 = -(inner ℝ e₃ v):=by linarith [hcoeff3]
    rw [this, neg_smul, sub_neg_eq_add, add_assoc]
set_option maxHeartbeats 800000 in
lemma planar_of_extremal {m : ℕ} (hm : 2 ≤ m) {L : ℝ} (hL_gt : π < L) (hL_le : L ≤ 2*π)
    {ψs : H1Per m} (hadm : ψs.Admissible) (hlt : ψs.energy < 1) (hpos : 0 < ψs.energy)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    {μ : EuclideanSpace ℝ (Fin m)} (hμ : μ ≠ 0) {ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo 0 L, HasDerivAt ψs.eval (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo 0 L, HasDerivAt ψ' (-(ψs.energy • ψs.eval s)-forceTerm μ (ψs.eval s)) s)
    (hnz : ∀ s ∈ Ioo 0 L, ψs.eval s ≠ 0)
    (hzero : (∀ s ∈ Icc L (2*π), ψs.eval s=0) ∨ (L=2*π ∧ ∀ s, ψs.eval s ≠ 0))
    (hψ0 : L < 2*π → ψs.eval 0=0)
    (hcaseA_per : L=2*π → (∀ s, ψs.eval s ≠ 0) →
      (∀ s, HasDerivAt ψs.eval (ψ' s) s) ∧
      (∀ s, HasDerivAt ψ' (-(ψs.energy • ψs.eval s)-forceTerm μ (ψs.eval s)) s) ∧
      Function.Periodic ψ' (2*π)) :
    ∃ (e₁ e₂ : EuclideanSpace ℝ (Fin m)) (μ₀ : ℝ),
      ‖e₁‖=1 ∧ ‖e₂‖=1 ∧ inner ℝ e₁ e₂=0 ∧ 0 < μ₀ ∧ μ = μ₀ • e₁ ∧
      (∀ s ∈ Ioo 0 L, ψs.eval s=inner ℝ e₁ (ψs.eval s) • e₁+inner ℝ e₂ (ψs.eval s) • e₂) ∧
      (∀ s ∈ Ioo 0 L, ψ' s=inner ℝ e₁ (ψ' s) • e₁+inner ℝ e₂ (ψ' s) • e₂):=by
  have h2pi:=Real.two_pi_pos
  have hL_pos : 0 < L:=lt_trans Real.pi_pos hL_gt
  have hμ₀_pos : 0 < ‖μ‖:=norm_pos_iff.mpr hμ
  have hd_from_eval : ∀ (e₁ e₂ : EuclideanSpace ℝ (Fin m)),
      (∀ s ∈ Ioo 0 L, ψs.eval s=inner ℝ e₁ (ψs.eval s) • e₁+inner ℝ e₂ (ψs.eval s) • e₂) →
      (∀ s ∈ Ioo 0 L, ψ' s=inner ℝ e₁ (ψ' s) • e₁+inner ℝ e₂ (ψ' s) • e₂):=by
    intro e₁ e₂ hev s hs
    have h1 : HasDerivAt (fun t => inner ℝ e₁ (ψs.eval t) • e₁+inner ℝ e₂ (ψs.eval t) • e₂)
        (inner ℝ e₁ (ψ' s) • e₁+inner ℝ e₂ (ψ' s) • e₂) s:=by
      have ha : HasDerivAt (fun t => inner ℝ e₁ (ψs.eval t)) (inner ℝ e₁ (ψ' s)) s:=by
        simpa [inner_zero_left] using (hasDerivAt_const s e₁).inner ℝ (hd1 s hs)
      have hb : HasDerivAt (fun t => inner ℝ e₂ (ψs.eval t)) (inner ℝ e₂ (ψ' s)) s:=by
        simpa [inner_zero_left] using (hasDerivAt_const s e₂).inner ℝ (hd1 s hs)
      exact (ha.smul_const e₁).add (hb.smul_const e₂)
    exact (hd1 s hs).unique (h1.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => hev t ht))
  by_cases hm2 : m=2
  ·
    let e₁ : EuclideanSpace ℝ (Fin m):=‖μ‖⁻¹ • μ
    have he₁ : ‖e₁‖=1:=by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hμ₀_pos.ne']
    obtain ⟨e₂, he₂, h12⟩:=exists_unit_orth_fin hm he₁
    have hspan2 : ∀ v : EuclideanSpace ℝ (Fin m), v=inner ℝ e₁ v • e₁+inner ℝ e₂ v • e₂:=fun v => by
      let S : Submodule ℝ (EuclideanSpace ℝ (Fin m)):=Submodule.span ℝ {e₁, e₂}
      have hli : LinearIndependent ℝ ![e₁, e₂]:=by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 : inner ℝ e₁ (∑ i : Fin 2, c i • ![e₁, e₂] i)=0:=by rw [hc, inner_zero_right]
        have h1 : inner ℝ e₂ (∑ i : Fin 2, c i • ![e₁, e₂] i)=0:=by rw [hc, inner_zero_right]
        rw [Fin.sum_univ_two] at h0 h1
        have h21 : inner ℝ e₂ e₁=0:=by rw [real_inner_comm]; exact h12
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁, he₂,
          one_pow, mul_one, h12, h21, mul_zero, add_zero, zero_add] at h0 h1
        intro i; fin_cases i
        · exact h0
        · exact h1
      have htop : Submodule.span ℝ (Set.range ![e₁, e₂]) = ⊤:=by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin, hm2]
      have hv : v ∈ Submodule.span ℝ (Set.range ![e₁, e₂]):=htop.symm ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, rfl⟩:=hv
      rw [Fin.sum_univ_two]
      have h21 : inner ℝ e₂ e₁=0:=by rw [real_inner_comm]; exact h12
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁, he₂, one_pow,
        mul_one, h12, h21, mul_zero, add_zero, zero_add]
    exact ⟨e₁, e₂, ‖μ‖, he₁, he₂, h12, hμ₀_pos,
      by dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hμ₀_pos.ne', one_smul],
      fun s _ => hspan2 _, fun s _ => hspan2 _⟩
  ·
    have hm3 : 3 ≤ m:=by omega
    have hmid : L/2 ∈ Ioo 0 L:=⟨by linarith, by linarith⟩
    obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, h12, h13, h23, hμ_eq, hv_eq, hw_eq⟩ :=
      exists_orthonormal_triple hm3 hμ (v:=ψs.eval (L/2)) (w:=ψ' (L/2))
    have hspan3 : ∀ s ∈ Ioo 0 L,
        ψs.eval s=inner ℝ e₁ (ψs.eval s) • e₁+inner ℝ e₂ (ψs.eval s) • e₂+inner ℝ e₃ (ψs.eval s) • e₃:=by
      intro s hs
      let r:=ψs.eval s-(inner ℝ e₁ (ψs.eval s) • e₁+inner ℝ e₂ (ψs.eval s) • e₂+inner ℝ e₃ (ψs.eval s) • e₃)
      have hr1 : inner ℝ r e₁=0:=by
        dsimp only [r]; rw [inner_sub_left, inner_add_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, he₁, one_pow, mul_one,
          real_inner_comm e₁ e₂, h12, real_inner_comm e₁ e₃, h13, mul_zero, mul_zero, add_zero, add_zero,
          real_inner_comm (ψs.eval s) e₁, sub_self]
      have hr2 : inner ℝ r e₂=0:=by
        dsimp only [r]; rw [inner_sub_left, inner_add_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, he₂, one_pow, mul_one,
          h12, real_inner_comm e₂ e₃, h23, mul_zero, mul_zero, zero_add, add_zero,
          real_inner_comm (ψs.eval s) e₂, sub_self]
      have hr3 : inner ℝ r e₃=0:=by
        dsimp only [r]; rw [inner_sub_left, inner_add_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, he₃, one_pow, mul_one,
          h13, h23, mul_zero, mul_zero, zero_add, zero_add,
          real_inner_comm (ψs.eval s) e₃, sub_self]
      have hr_μ : inner ℝ r μ = 0:=by rw [hμ_eq, real_inner_smul_right, hr1, mul_zero]
      have hr_v : inner ℝ r (ψs.eval (L/2))=0:=by
        rw [hv_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hr1, hr2, hr3]; ring
      have hr_w : inner ℝ r (ψ' (L/2))=0:=by
        rw [hw_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hr1, hr2, hr3]; ring
      have h0 : inner ℝ r (ψs.eval s)=0:=el_stays_in_span3 hd1 hd2 hnz hmid hr_v hr_w hr_μ s hs
      have hrr : inner ℝ r r=0:=by
        dsimp only [r] at h0 hr1 hr2 hr3 ⊢
        rw [inner_sub_right, inner_add_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right, h0, hr1, hr2, hr3]; ring
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hrr)
    let π₃ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearMap.toContinuousLinearMap
        { toFun:=fun v => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![inner ℝ e₁ v, inner ℝ e₂ v, inner ℝ e₃ v]
          map_add':=fun a b => by ext i; fin_cases i <;> simp [inner_add_right]
          map_smul':=fun c a => by ext i; fin_cases i <;> simp [real_inner_smul_right] }
    let ι₃ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m):=fun n => n 0 • e₁+n 1 • e₂+n 2 • e₃
    have hι₃_norm : ∀ n, ‖ι₃ n‖=‖n‖:=fun n => by
      have hsq : ‖ι₃ n‖ ^ 2=‖n‖ ^ 2:=by
        have h11 : inner ℝ e₁ e₁=1:=by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
        have h22 : inner ℝ e₂ e₂=1:=by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
        have h33 : inner ℝ e₃ e₃=1:=by rw [real_inner_self_eq_norm_sq, he₃, one_pow]
        have h21 : inner ℝ e₂ e₁=0:=by rw [real_inner_comm]; exact h12
        have h31 : inner ℝ e₃ e₁=0:=by rw [real_inner_comm]; exact h13
        have h32 : inner ℝ e₃ e₂=0:=by rw [real_inner_comm]; exact h23
        dsimp only [ι₃]
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          h11, h22, h33, h12, h13, h23, h21, h31, h32, Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [norm_nonneg (ι₃ n), norm_nonneg n]
    have hι₃_inner : ∀ n v, inner ℝ (ι₃ n) v=inner ℝ n (π₃ v):=fun n v => by
      dsimp only [ι₃, π₃]
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
      conv_rhs => rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        star_trivial, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, mul_comm]; rfl
    have ⟨_, u, hum, hubd, husgn, huint⟩:=hadm
    have hu_int : IntervalIntegrable u volume 0 (2*π) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((MemLp.of_bound hum 1 hubd).integrable one_le_two)
    have hn3_ex : ∃ n₃ : EuclideanSpace ℝ (Fin 3), ‖n₃‖=1 ∧ n₃ 0=0 ∧
        (∀ s ∈ Ioo 0 L, inner ℝ (ι₃ n₃) (ψs.eval s)=0):=by
      by_cases hfull : L=2*π ∧ ∀ s, ψs.eval s ≠ 0
      ·
        obtain ⟨hLeq, hall_nz⟩:=hfull
        obtain ⟨hd1_all, hd2_all, hψ'_per⟩:=hcaseA_per hLeq hall_nz
        have hspan3_all : ∀ s, ψs.eval s=inner ℝ e₁ (ψs.eval s) • e₁+inner ℝ e₂ (ψs.eval s) • e₂+inner ℝ e₃ (ψs.eval s) • e₃:=fun s => by
          let s':=s-(2*π) * ⌊s/(2*π)⌋
          have hper_eq : ψs.eval s' = ψs.eval s:=by
            have hx : s'=s+((-⌊s/(2*π)⌋ : ℤ) : ℝ)*(2*π):=by dsimp only [s']; push_cast; ring
            rw [hx]; exact ψs.eval_periodic.int_mul (-⌊s/(2*π)⌋) s
          have hs'_mem : s' ∈ Ico 0 (2*π):=⟨by
            have:=Int.floor_le (s/(2*π)); nlinarith [h2pi, mul_div_cancel₀ s h2pi.ne'], by
            have:=Int.lt_floor_add_one (s/(2*π)); nlinarith [h2pi, mul_div_cancel₀ s h2pi.ne']⟩
          by_cases h0 : s'=0
          · have hlim1 : Tendsto ψs.eval (𝓝[>] 0) (𝓝 (ψs.eval 0)) :=
              ψs.eval_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hlim2 : Tendsto (fun t => inner ℝ e₁ (ψs.eval t) • e₁+inner ℝ e₂ (ψs.eval t) • e₂+inner ℝ e₃ (ψs.eval t) • e₃)
                (𝓝[>] 0) (𝓝 (inner ℝ e₁ (ψs.eval 0) • e₁+inner ℝ e₂ (ψs.eval 0) • e₂+inner ℝ e₃ (ψs.eval 0) • e₃)):=by
              have hc : Continuous (fun t => inner ℝ e₁ (ψs.eval t) • e₁+inner ℝ e₂ (ψs.eval t) • e₂+inner ℝ e₃ (ψs.eval t) • e₃) :=
                (((Continuous.inner (𝕜:=ℝ) continuous_const ψs.eval_continuous).smul continuous_const).add
                  ((Continuous.inner (𝕜:=ℝ) continuous_const ψs.eval_continuous).smul continuous_const)).add
                  ((Continuous.inner (𝕜:=ℝ) continuous_const ψs.eval_continuous).smul continuous_const)
              exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            rw [← hper_eq, h0]
            exact tendsto_nhds_unique hlim1 (hlim2.congr' (eventually_of_mem (Ioo_mem_nhdsGT hL_pos) fun t ht => (hspan3 t ht).symm))
          · rw [← hper_eq]; exact hspan3 s' ⟨lt_of_le_of_ne hs'_mem.1 (Ne.symm h0), hLeq ▸ hs'_mem.2⟩
        let u3 : ℝ → EuclideanSpace ℝ (Fin 3):=fun t => H1Per.signVec (π₃ (ψs.eval t))
        have hu3_eq : ∀ t, π₃ (H1Per.signVec (ψs.eval t))=u3 t:=fun t => by
          have hnorm_eq : ‖π₃ (ψs.eval t)‖=‖ψs.eval t‖:=by
            have : ι₃ (π₃ (ψs.eval t)) = ψs.eval t:=(hspan3_all t).symm
            rw [← hι₃_norm, this]
          dsimp only [u3]
          rw [H1Per.signVec_of_ne_zero (hall_nz t), H1Per.signVec_of_ne_zero (norm_pos_iff.mp (hnorm_eq ▸ norm_pos_iff.mpr (hall_nz t))),
            map_smul, hnorm_eq]
        have hu3_cont : Continuous u3:=by
          refine continuous_iff_continuousAt.mpr fun t => ?_
          have hne : π₃ (ψs.eval t) ≠ 0:=by
            intro hz
            have : ψs.eval t = ι₃ (π₃ (ψs.eval t)):=hspan3_all t
            rw [hz] at this; exact hall_nz t (by simpa [ι₃] using this)
          exact continuousAt_signVec (π₃.continuous.continuousAt.comp ψs.eval_continuous.continuousAt) hne
        have hu3_norm : ∀ t, ‖u3 t‖=1:=fun t => by
          have hne : π₃ (ψs.eval t) ≠ 0:=fun hz => hall_nz t (by
            have hsp : ψs.eval t = ι₃ (π₃ (ψs.eval t)):=hspan3_all t
            rw [hz] at hsp; simpa [ι₃] using hsp)
          dsimp only [u3]; rw [H1Per.signVec_of_ne_zero hne, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
        have hu3_int0 : ∫ t in (0 : ℝ)..2*π, u3 t=0:=by
          have heq : ∫ t in (0 : ℝ)..2*π, u3 t=π₃ (∫ t in (0 : ℝ)..2*π, u t):=by
            rw [← π₃.intervalIntegral_comp_comm hu_int]
            rw [integral_of_le h2pi.le, integral_of_le h2pi.le]
            exact MeasureTheory.integral_congr_ae (husgn.mono fun t ht => by rw [← hu3_eq t, ← ht (hall_nz t)])
          rw [heq, huint, map_zero]
        let Γ₃ : ℝ → EuclideanSpace ℝ (Fin 3):=fun s => ∫ t in (0 : ℝ)..s, u3 t
        have hΓ₃_d : ∀ s, HasDerivAt Γ₃ (u3 s) s:=fun s =>
          integral_hasDerivAt_right (hu3_cont.intervalIntegrable _ _) (hu3_cont.stronglyMeasurableAtFilter _ _) hu3_cont.continuousAt
        have hΓ₃_lip : ∀ s t, ‖Γ₃ s - Γ₃ t‖ ≤ |s-t|:=fun s t => by
          have heq : Γ₃ s - Γ₃ t = ∫ x in t..s, u3 x:=by
            dsimp only [Γ₃]
            have h1:=integral_add_adjacent_intervals
              (hu3_cont.intervalIntegrable (μ:=volume) 0 t) (hu3_cont.intervalIntegrable (μ:=volume) t s)
            exact (eq_sub_of_add_eq' h1).symm
          rw [heq]
          exact (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) fun x _ => (hu3_norm x).le).trans_eq (by simp)
        have hΓ₃_2pi : Γ₃ (2*π)=0:=hu3_int0
        have hΓ₃_0 : Γ₃ 0=0:=integral_same
        let S₀ : Set (EuclideanSpace ℝ (Fin 3)):=Γ₃ '' Icc 0 (2*π)
        let K : Set (EuclideanSpace ℝ (Fin 3)):=convexHull ℝ S₀
        have hΓ₃_cont : Continuous Γ₃:=continuous_iff_continuousAt.mpr fun s => (hΓ₃_d s).continuousAt
        have hS₀_comp : IsCompact S₀:=isCompact_Icc.image hΓ₃_cont
        have hK_comp : IsCompact K:=by
          let simp4 : Set (Fin 4 → ℝ):={w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i=1}
          have hsimp4_c : IsCompact simp4:=by
            have hcl : IsClosed simp4:=by
              change IsClosed ({w : Fin 4 → ℝ | ∀ i, 0 ≤ w i} ∩ {w : Fin 4 → ℝ | ∑ i, w i=1})
              refine (?_ : IsClosed {w : Fin 4 → ℝ | ∀ i, 0 ≤ w i}).inter
                (isClosed_eq (continuous_finset_sum Finset.univ fun i _ => continuous_apply i) continuous_const)
              rw [show {w : Fin 4 → ℝ | ∀ i, 0 ≤ w i} = ⋂ i : Fin 4, {w | 0 ≤ w i} by ext w; simp]
              exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
            refine (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a:=(0 : ℝ)) (b:=1)).of_isClosed_subset hcl ?_
            intro w ⟨hw0, hws⟩ i _
            exact ⟨hw0 i, by linarith [Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)]⟩
          have hpi_c : IsCompact (Set.pi Set.univ fun _ : Fin 4 => S₀):=isCompact_univ_pi fun _ => hS₀_comp
          let Φ4 : (Fin 4 → ℝ) × (Fin 4 → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) :=
            fun p => ∑ i : Fin 4, p.1 i • p.2 i
          have hΦ4_c : Continuous Φ4:=continuous_finset_sum Finset.univ fun i _ =>
            ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
          have hK_eq : K = Φ4 '' (simp4 ×ˢ Set.pi Set.univ fun _ : Fin 4 => S₀):=by
            ext y; constructor
            · intro hy
              let t:=Caratheodory.minCardFinsetOfMemConvexHull hy
              have ht_sub : (t : Set (EuclideanSpace ℝ (Fin 3))) ⊆ S₀ :=
                Caratheodory.minCardFinsetOfMemConvexHull_subseteq hy
              have ht_mem : y ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) :=
                Caratheodory.mem_minCardFinsetOfMemConvexHull hy
              have ht_ne : t.Nonempty:=Caratheodory.minCardFinsetOfMemConvexHull_nonempty hy
              have ht_ind : AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin 3)) :=
                Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hy
              have hcard_le : t.card ≤ 4:=by
                have h1:=ht_ind.card_le_finrank_succ
                have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → EuclideanSpace ℝ (Fin 3)))) ≤
                    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)):=Submodule.finrank_le _
                rw [Fintype.card_coe] at h1
                rw [finrank_euclideanSpace, Fintype.card_fin] at h2
                omega
              rw [Finset.convexHull_eq] at ht_mem
              obtain ⟨w0, hw0_nn, hw0_sum, hw0_cm⟩:=ht_mem
              let c : t → ℝ:=fun a => w0 a.1
              have hc0 : ∀ a : t, 0 ≤ c a:=fun a => hw0_nn a.1 a.2
              have hcs : ∑ a : t, c a=1:=by rw [show ∑ a : t, c a = ∑ x ∈ t, w0 x from Finset.sum_coe_sort t w0]; exact hw0_sum
              have hceq : ∑ a : t, c a • (a : EuclideanSpace ℝ (Fin 3))=y:=by
                rw [Finset.centerMass_eq_of_sum_1 _ _ hw0_sum] at hw0_cm
                rw [show ∑ a : t, c a • (a : EuclideanSpace ℝ (Fin 3)) = ∑ x ∈ t, w0 x • x from Finset.sum_coe_sort t (fun x => w0 x • x)]
                exact hw0_cm
              let e : t ↪ Fin 4:=(Fintype.equivFin t).toEmbedding.trans (Fin.castLEEmb (by rwa [Fintype.card_coe]))
              let z0:=ht_ne.choose
              have hz0 : z0 ∈ S₀:=ht_sub ht_ne.choose_spec
              classical
              let w : Fin 4 → ℝ:=fun i => if h : ∃ a : t, e a=i then c h.choose else 0
              let z : Fin 4 → EuclideanSpace ℝ (Fin 3):=fun i => if h : ∃ a : t, e a=i then (h.choose : EuclideanSpace ℝ (Fin 3)) else z0
              refine ⟨(w, z), ⟨⟨fun i => by dsimp only [w]; split_ifs with h <;> [exact hc0 _; exact le_rfl], ?_⟩,
                fun i _ => by dsimp only [z]; split_ifs with h <;> [exact ht_sub h.choose.2; exact hz0]⟩, ?_⟩
              · rw [← hcs]
                have:=Finset.sum_map Finset.univ e w
                rw [show (Finset.univ.map e).sum w = ∑ i : Fin 4, w i from
                  Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
                    have hno : ¬ ∃ a : t, e a=i:=fun ⟨a, ha⟩ => hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, ha⟩)
                    exact dif_neg hno] at this
                exact this.trans (Finset.sum_congr rfl fun a _ => by
                  have ha : ∃ b : t, e b=e a:=⟨a, rfl⟩
                  dsimp only [w]; rw [dif_pos ha, e.injective ha.choose_spec])
              · dsimp only [Φ4]
                rw [← hceq]
                have:=Finset.sum_map Finset.univ e (fun i => w i • z i)
                rw [show (Finset.univ.map e).sum (fun i => w i • z i) = ∑ i : Fin 4, w i • z i from
                  Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
                    have hno : ¬ ∃ a : t, e a=i:=fun ⟨a, ha⟩ => hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, ha⟩)
                    dsimp only [w]; rw [dif_neg hno, zero_smul]] at this
                exact this.trans (Finset.sum_congr rfl fun a _ => by
                  have ha : ∃ b : t, e b=e a:=⟨a, rfl⟩
                  dsimp only [w, z]; rw [dif_pos ha, dif_pos ha, e.injective ha.choose_spec])
            · rintro ⟨⟨w, z⟩, ⟨⟨hw0, hws⟩, hz⟩, rfl⟩
              exact (convex_convexHull ℝ S₀).sum_mem (fun i _ => hw0 i) hws (fun i _ => subset_convexHull ℝ S₀ (hz i (mem_univ i)))
          rw [hK_eq]
          exact (hsimp4_c.prod hpi_c).image hΦ4_c
        have hK_conv : Convex ℝ K:=convex_convexHull ℝ S₀
        by_cases hint : (interior K).Nonempty
        · obtain ⟨x₀, hx₀⟩:=hint
          obtain ⟨P, hP_fr, hP_not⟩:=exists_frontier_not_in_curve hΓ₃_lip hK_comp hK_conv (subset_convexHull ℝ S₀) hx₀
          have hP_K : P ∈ K:=hK_comp.isClosed.closure_eq ▸ hP_fr.1
          obtain ⟨f, hlt_f⟩:=geometric_hahn_banach_open_point hK_conv.interior isOpen_interior hP_fr.2
          let n₀ : EuclideanSpace ℝ (Fin 3):=(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm f
          have hf_eq : ∀ x, f x=inner ℝ n₀ x:=fun x => by
            simpa [n₀] using ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).apply_symm_apply f).symm ▸ rfl
          have hn₀_ne : n₀ ≠ 0:=fun hz => by
            have:=hlt_f x₀ hx₀; rw [hf_eq, hf_eq, hz, inner_zero_left, inner_zero_left] at this; exact lt_irrefl _ this
          let n₃ : EuclideanSpace ℝ (Fin 3):=‖n₀‖⁻¹ • n₀
          have hn₃ : ‖n₃‖=1:=by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn₀_ne)]
          have hmax_int : ∀ x ∈ interior K, inner ℝ n₃ x < inner ℝ n₃ P:=fun x hx => by
            dsimp only [n₃]; rw [real_inner_smul_left, real_inner_smul_left]
            exact mul_lt_mul_of_pos_left (by rw [← hf_eq, ← hf_eq]; linarith [hlt_f x hx]) (inv_pos.mpr (norm_pos_iff.mpr hn₀_ne))
          have hK_cl : K=closure (interior K):=by
            have hcl:=hK_conv.closure_interior_eq_closure_of_nonempty_interior ⟨x₀, hx₀⟩
            rw [hK_comp.isClosed.closure_eq] at hcl
            exact hcl.symm
          have hmax_K : ∀ x ∈ K, inner ℝ n₃ x ≤ inner ℝ n₃ P:=fun x hx => by
            rw [hK_cl] at hx
            have hcl : IsClosed {y : EuclideanSpace ℝ (Fin 3) | inner ℝ n₃ y ≤ inner ℝ n₃ P} :=
              isClosed_le (continuous_const.inner continuous_id) continuous_const
            exact closure_minimal (fun y hy => (hmax_int y hy).le) hcl hx
          rw [mem_convexHull_iff_exists_fintype] at hP_K
          obtain ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hP_eq⟩:=hP_K
          have hall_max : ∀ i, 0 < w i → inner ℝ n₃ (z i)=inner ℝ n₃ P:=fun i hwi => by
            by_contra hne
            have hlt_i : inner ℝ n₃ (z i) < inner ℝ n₃ P:=lt_of_le_of_ne (hmax_K (z i) (subset_convexHull ℝ S₀ (hz_mem i))) hne
            have hsum_eq : ∑ j : ι, w j*inner ℝ n₃ (z j)=inner ℝ n₃ P:=by
              rw [← hP_eq, inner_sum]; exact Finset.sum_congr rfl fun j _ => (real_inner_smul_right _ _ _).symm
            have hsum_lt : ∑ j : ι, w j*inner ℝ n₃ (z j) < ∑ j : ι, w j*inner ℝ n₃ P :=
              Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hmax_K (z j) (subset_convexHull ℝ S₀ (hz_mem j))) (hw_nn j))
                ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt_i hwi⟩
            rw [← Finset.sum_mul, hw_sum, one_mul] at hsum_lt
            linarith
          have hex_pos : ∃ i₀ : ι, 0 < w i₀:=by
            by_contra hall; push_neg at hall
            have : ∑ j : ι, w j=0:=Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (hw_nn j)
            linarith
          obtain ⟨i₀, hi₀⟩:=hex_pos
          have hex_diff : ∃ i₁ : ι, 0 < w i₁ ∧ z i₁ ≠ z i₀:=by
            by_contra hall; push_neg at hall
            have heq : P=z i₀:=by
              rw [← hP_eq]
              calc ∑ j : ι, w j • z j = ∑ j : ι, w j • z i₀:=Finset.sum_congr rfl fun j _ => by
                    by_cases hj : 0 < w j
                    · rw [hall j hj]
                    · rw [le_antisymm (not_lt.mp hj) (hw_nn j), zero_smul, zero_smul]
                _=(∑ j : ι, w j) • z i₀:=(Finset.sum_smul (s:=Finset.univ) (f:=w) (x:=z i₀)).symm
                _=z i₀:=by rw [hw_sum, one_smul]
            exact hP_not (heq ▸ hz_mem i₀)
          obtain ⟨i₁, hi₁, hzd⟩:=hex_diff
          obtain ⟨t₀, ht₀, hΓt0⟩:=hz_mem i₀
          obtain ⟨t₁, ht₁, hΓt1⟩:=hz_mem i₁
          let s₀:=if t₀=2*π then (0 : ℝ) else t₀
          let s₁:=if t₁=2*π then (0 : ℝ) else t₁
          have hΓs0 : Γ₃ s₀=z i₀:=by dsimp only [s₀]; split_ifs with h <;> [rw [hΓ₃_0, ← hΓ₃_2pi, ← h, hΓt0]; exact hΓt0]
          have hΓs1 : Γ₃ s₁=z i₁:=by dsimp only [s₁]; split_ifs with h <;> [rw [hΓ₃_0, ← hΓ₃_2pi, ← h, hΓt1]; exact hΓt1]
          have hs0_m : s₀ ∈ Ico 0 (2*π):=by dsimp only [s₀]; split_ifs with h <;> [exact ⟨le_rfl, h2pi⟩; exact ⟨ht₀.1, lt_of_le_of_ne ht₀.2 h⟩]
          have hs1_m : s₁ ∈ Ico 0 (2*π):=by dsimp only [s₁]; split_ifs with h <;> [exact ⟨le_rfl, h2pi⟩; exact ⟨ht₁.1, lt_of_le_of_ne ht₁.2 h⟩]
          have hne_s : s₀ ≠ s₁:=fun heq => hzd (by rw [← hΓs1, ← hΓs0, heq])
          let a:=min s₀ s₁
          let b:=max s₀ s₁
          have ha0 : 0 ≤ a:=le_min hs0_m.1 hs1_m.1
          have hab : a < b:=lt_of_le_of_ne (min_le_max) (fun h => hne_s (by
            rcases le_total s₀ s₁ with hle | hle <;> simp [a, b, min_eq_left, max_eq_right, min_eq_right, max_eq_left, hle] at h ⊢ <;> linarith))
          have hb_lt : b < 2*π:=max_lt hs0_m.2 hs1_m.2
          have hmax_a : inner ℝ n₃ (Γ₃ a)=inner ℝ n₃ P:=by
            dsimp only [a]; rcases min_choice s₀ s₁ with h | h <;> rw [h]
            · rw [hΓs0]; exact hall_max i₀ hi₀
            · rw [hΓs1]; exact hall_max i₁ hi₁
          have hmax_b : inner ℝ n₃ (Γ₃ b)=inner ℝ n₃ P:=by
            dsimp only [b]; rcases max_choice s₀ s₁ with h | h <;> rw [h]
            · rw [hΓs0]; exact hall_max i₀ hi₀
            · rw [hΓs1]; exact hall_max i₁ hi₁
          have hΓ₃_per : Function.Periodic Γ₃ (2*π):=fun s => by
            dsimp only [Γ₃]
            have h1:=integral_add_adjacent_intervals
              (hu3_cont.intervalIntegrable (μ:=volume) 0 (2*π)) (hu3_cont.intervalIntegrable (μ:=volume) (2*π) (s+2*π))
            have h2 : ∫ t in (2*π)..(s+2*π), u3 t = ∫ t in (0 : ℝ)..s, u3 t:=by
              have hup : Function.Periodic u3 (2*π):=fun x => by dsimp only [u3]; rw [ψs.eval_periodic x]
              have hcomp:=integral_comp_add_right u3 (2*π) (a:=0) (b:=s)
              rw [zero_add] at hcomp
              rw [← hcomp]
              exact integral_congr fun x _ => hup x
            rw [← h1, show ∫ t in (0 : ℝ)..2*π, u3 t = Γ₃ (2*π) from rfl, hΓ₃_2pi, zero_add, h2]
          have hglob_max : ∀ t : ℝ, inner ℝ n₃ (Γ₃ t) ≤ inner ℝ n₃ P:=fun t => by
            let t':=t-(2*π) * ⌊t/(2*π)⌋
            have hpe : Γ₃ t' = Γ₃ t:=by
              have hx : t'=t+((-⌊t/(2*π)⌋ : ℤ) : ℝ)*(2*π):=by dsimp only [t']; push_cast; ring
              rw [hx]; exact hΓ₃_per.int_mul (-⌊t/(2*π)⌋) t
            have hm' : t' ∈ Icc 0 (2*π):=⟨by
              have:=Int.floor_le (t/(2*π)); nlinarith [h2pi, mul_div_cancel₀ t h2pi.ne'], by
              have:=Int.lt_floor_add_one (t/(2*π)); nlinarith [h2pi, mul_div_cancel₀ t h2pi.ne']⟩
            rw [← hpe]; exact hmax_K (Γ₃ t') (subset_convexHull ℝ S₀ ⟨t', hm', rfl⟩)
          have hd_stat : ∀ t, inner ℝ n₃ (Γ₃ t)=inner ℝ n₃ P → inner ℝ (ι₃ n₃) (ψs.eval t)=0:=fun t hmaxt => by
            have hd : HasDerivAt (fun x => inner ℝ n₃ (Γ₃ x)) (inner ℝ n₃ (u3 t)) t:=by
              simpa [inner_zero_left] using (hasDerivAt_const t n₃).inner ℝ (hΓ₃_d t)
            have hloc : IsLocalMax (fun x => inner ℝ n₃ (Γ₃ x)) t:=Eventually.of_forall fun x => by dsimp only; rw [hmaxt]; exact hglob_max x
            have hz : inner ℝ n₃ (u3 t)=0:=hloc.hasDerivAt_eq_zero hd
            rw [← hu3_eq t, H1Per.signVec_of_ne_zero (hall_nz t), map_smul, real_inner_smul_right] at hz
            have h1:=(mul_eq_zero.mp hz).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hall_nz t)))
            rw [hι₃_inner]; exact h1
          have hψa : inner ℝ (ι₃ n₃) (ψs.eval a)=0:=hd_stat a hmax_a
          have hψb : inner ℝ (ι₃ n₃) (ψs.eval b)=0:=hd_stat b hmax_b
          have hchord : inner ℝ (ι₃ n₃) (∫ s in a..b, u s)=0:=by
            have hclm0 : inner ℝ (ι₃ n₃) (∫ s in a..b, u s) = ∫ s in a..b, inner ℝ (ι₃ n₃) (u s):=by
              simpa [innerSL_apply_apply] using ((innerSL ℝ (ι₃ n₃)).intervalIntegral_comp_comm (hu_int.mono_set (by
                rw [uIcc_of_le hab.le, uIcc_of_le h2pi.le]; exact Icc_subset_Icc ha0 hb_lt.le))).symm
            rw [hclm0]
            have heq : ∫ s in a..b, inner ℝ (ι₃ n₃) (u s) = ∫ s in a..b, inner ℝ n₃ (u3 s):=by
              rw [integral_of_le hab.le, integral_of_le hab.le]
              refine MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc ha0 hb_lt.le) le_rfl) ?_)
              filter_upwards [husgn] with s hs
              rw [hs (hall_nz s), hι₃_inner, hu3_eq s]
            have hclm : ∫ s in a..b, inner ℝ n₃ (u3 s)=inner ℝ n₃ (∫ s in a..b, u3 s):=by
              simpa [innerSL_apply_apply] using (innerSL ℝ n₃).intervalIntegral_comp_comm (hu3_cont.intervalIntegrable a b)
            have hsub : ∫ s in a..b, u3 s = Γ₃ b - Γ₃ a :=
              eq_sub_of_add_eq' (integral_add_adjacent_intervals
                (hu3_cont.intervalIntegrable 0 a) (hu3_cont.intervalIntegrable a b))
            change ∫ s in a..b, inner ℝ (ι₃ n₃) (u s)=0
            rw [heq, hclm, hsub, inner_sub_right, hmax_b, hmax_a, sub_self]
          have hbd_orth:=reflect_minimizer_orth (by omega) hL_gt hL_le hadm hlt hpos hmin hd1 hd2 hnz (Or.inr ⟨hLeq, hall_nz⟩) hψ0
            hum hubd husgn huint (by rw [hι₃_norm, hn₃]) ha0 hab hb_lt.le (⟨by linarith [hab, hb_lt], by linarith [hLeq, hb_lt]⟩ : b ∈ Ioo 0 L)
            (Or.inr rfl) hψa hψb hchord
          have hflat : ∀ t, inner ℝ n₃ (Γ₃ t)=0:=fun t => by
            have hd : ∀ x, HasDerivAt (fun y => inner ℝ n₃ (Γ₃ y)) 0 x:=fun x => by
              have h0x : inner ℝ (ι₃ n₃) (ψs.eval x)=0:=by
                let x':=x-(2*π) * ⌊x/(2*π)⌋
                have hpe : ψs.eval x' = ψs.eval x:=by
                  have hx : x'=x+((-⌊x/(2*π)⌋ : ℤ) : ℝ)*(2*π):=by dsimp only [x']; push_cast; ring
                  rw [hx]; exact ψs.eval_periodic.int_mul (-⌊x/(2*π)⌋) x
                have hm' : x' ∈ Ico 0 (2*π):=⟨by
                  have:=Int.floor_le (x/(2*π)); nlinarith [h2pi, mul_div_cancel₀ x h2pi.ne'], by
                  have:=Int.lt_floor_add_one (x/(2*π)); nlinarith [h2pi, mul_div_cancel₀ x h2pi.ne']⟩
                rw [← hpe]
                by_cases hz : x'=0
                · rw [hz]
                  exact tendsto_nhds_unique ((continuous_const.inner ψs.eval_continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
                    (tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT hL_pos) fun y hy => (hbd_orth.1 y hy).symm))
                · exact hbd_orth.1 x' ⟨lt_of_le_of_ne hm'.1 (Ne.symm hz), hLeq ▸ hm'.2⟩
              have hds:=(hasDerivAt_const x n₃).inner ℝ (hΓ₃_d x)
              refine hds.congr_deriv ?_
              rw [inner_zero_left, add_zero, ← hu3_eq x, H1Per.signVec_of_ne_zero (hall_nz x), map_smul,
                real_inner_smul_right, ← hι₃_inner, h0x, mul_zero]
            have hc:=is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
            simpa [hΓ₃_0] using hc
          have hP0 : inner ℝ n₃ P=0:=by
            rw [← hmax_a, hflat a]
          have hx0_eq : inner ℝ n₃ x₀=0:=by
            have hK0 : ∀ x ∈ K, inner ℝ n₃ x=0:=fun x hx =>
              convexHull_min (s:=S₀) (t:={y : EuclideanSpace ℝ (Fin 3) | inner ℝ n₃ y=0})
                (by rintro y ⟨t, _, rfl⟩; exact hflat t)
                (fun a ha b hb c d _ _ _ => by
                  change inner ℝ n₃ (c • a+d • b)=0
                  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ha, hb, mul_zero, mul_zero, add_zero]) hx
            exact hK0 x₀ (interior_subset hx₀)
          exact absurd (hmax_int x₀ hx₀) (by rw [hx0_eq, hP0]; exact lt_irrefl 0)
        ·
          have hne_top : affineSpan ℝ K ≠ ⊤:=fun htop =>
            hint (hK_conv.interior_nonempty_iff_affineSpan_eq_top.mpr htop)
          have h0K : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K:=subset_convexHull ℝ S₀ ⟨0, ⟨le_rfl, h2pi.le⟩, hΓ₃_0⟩
          have hdir_ne_top : (affineSpan ℝ K).direction ≠ ⊤:=fun hdt => by
            apply hne_top; exact eq_top_iff.mpr fun x _ => by
              have : x-0 ∈ (affineSpan ℝ K).direction:=hdt.symm ▸ Submodule.mem_top
              simpa using AffineSubspace.vadd_mem_of_mem_direction this (subset_affineSpan ℝ K h0K)
          have hrank_lt : Module.finrank ℝ (affineSpan ℝ K).direction < 3:=by
            have:=Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hdir_ne_top)
            simpa [finrank_euclideanSpace_fin] using this
          have hperp_ne : (affineSpan ℝ K).directionᗮ ≠ ⊥:=by
            intro hbot
            have:=Submodule.finrank_add_finrank_orthogonal (affineSpan ℝ K).direction
            rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at this; omega
          obtain ⟨n₀, hn₀_mem, hn₀_ne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hperp_ne
          let n₃ : EuclideanSpace ℝ (Fin 3):=‖n₀‖⁻¹ • n₀
          have hn₃ : ‖n₃‖=1:=by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn₀_ne)]
          have hflat : ∀ t ∈ Icc (0 : ℝ) (2*π), inner ℝ n₃ (Γ₃ t)=0:=fun t ht => by
            have hm : Γ₃ t-0 ∈ (affineSpan ℝ K).direction :=
              AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K (subset_convexHull ℝ S₀ ⟨t, ht, rfl⟩)) (subset_affineSpan ℝ K h0K)
            have:=hn₀_mem (Γ₃ t-0) hm
            rw [sub_zero] at this
            dsimp only [n₃]; rw [real_inner_smul_left, show inner ℝ n₀ (Γ₃ t)=inner ℝ (Γ₃ t) n₀ from real_inner_comm _ _, this, mul_zero]
          have hψ_orth : ∀ t ∈ Ioo 0 L, inner ℝ (ι₃ n₃) (ψs.eval t)=0:=fun t ht => by
            have hd : HasDerivAt (fun x => inner ℝ n₃ (Γ₃ x)) (inner ℝ n₃ (u3 t)) t:=by
              simpa [inner_zero_left] using (hasDerivAt_const t n₃).inner ℝ (hΓ₃_d t)
            have hconst : ∀ᶠ x in 𝓝 t, inner ℝ n₃ (Γ₃ x)=0 :=
              eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx => hflat x ⟨hx.1.le, hx.2.le.trans hL_le⟩
            have hz : inner ℝ n₃ (u3 t)=0:=hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hconst)
            rw [← hu3_eq t, H1Per.signVec_of_ne_zero (hall_nz t), map_smul, real_inner_smul_right] at hz
            have h1:=(mul_eq_zero.mp hz).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hall_nz t)))
            rw [hι₃_inner]; exact h1
          have hψ'_orth : inner ℝ (ι₃ n₃) (ψ' (L/2))=0:=by
            have hd : HasDerivAt (fun x => inner ℝ (ι₃ n₃) (ψs.eval x)) (inner ℝ (ι₃ n₃) (ψ' (L/2))) (L/2):=by
              simpa [inner_zero_left] using (hasDerivAt_const (L/2) (ι₃ n₃)).inner ℝ (hd1 (L/2) hmid)
            exact hd.unique ((hasDerivAt_const (L/2) (0 : ℝ)).congr_of_eventuallyEq
              (eventually_of_mem (isOpen_Ioo.mem_nhds hmid) fun x hx => hψ_orth x hx))
          have hμ_orth : inner ℝ (ι₃ n₃) μ = 0:=by
            have hd : HasDerivAt (fun x => inner ℝ (ι₃ n₃) (ψ' x)) (inner ℝ (ι₃ n₃) (-(ψs.energy • ψs.eval (L/2))-forceTerm μ (ψs.eval (L/2)))) (L/2):=by
              simpa [inner_zero_left] using (hasDerivAt_const (L/2) (ι₃ n₃)).inner ℝ (hd2 (L/2) hmid)
            have hev : (fun x => inner ℝ (ι₃ n₃) (ψ' x)) =ᶠ[𝓝 (L/2)] fun _ => 0 :=
              eventually_of_mem (isOpen_Ioo.mem_nhds hmid) fun x hx => by
                have hx_d : HasDerivAt (fun y => inner ℝ (ι₃ n₃) (ψs.eval y)) (inner ℝ (ι₃ n₃) (ψ' x)) x:=by
                  simpa [inner_zero_left] using (hasDerivAt_const x (ι₃ n₃)).inner ℝ (hd1 x hx)
                exact hx_d.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
                  (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => hψ_orth y hy))
            have hz:=hd.unique ((hasDerivAt_const (L/2) (0 : ℝ)).congr_of_eventuallyEq hev)
            rw [inner_sub_right, inner_neg_right, real_inner_smul_right, hψ_orth (L/2) hmid, mul_zero, neg_zero, zero_sub, neg_eq_zero] at hz
            dsimp only [forceTerm] at hz
            rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, H1Per.signVec_of_ne_zero (hnz (L/2) hmid),
              real_inner_smul_right, hψ_orth (L/2) hmid, mul_zero, mul_zero, sub_zero] at hz
            exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hnz (L/2) hmid)))
          have hn0 : n₃ 0=0:=by
            have : inner ℝ (ι₃ n₃) μ = n₃ 0*‖μ‖:=by
              rw [hμ_eq, real_inner_smul_right, hι₃_inner]
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
              have h21 : inner ℝ e₂ e₁=0:=by rw [real_inner_comm]; exact h12
              have h31 : inner ℝ e₃ e₁=0:=by rw [real_inner_comm]; exact h13
              simp [π₃, real_inner_self_eq_norm_sq, he₁, h21, h31, norm_smul, Real.norm_of_nonneg (norm_nonneg μ)]; ring
            rw [hμ_orth] at this; exact (mul_eq_zero.mp this.symm).resolve_right hμ₀_pos.ne'
          exact ⟨n₃, hn₃, hn0, hψ_orth⟩
      ·
        have hzero_B : ∀ s ∈ Icc L (2*π), ψs.eval s=0:=hzero.resolve_right hfull
        have hψL : ψs.eval L=0:=hzero_B L ⟨le_rfl, hL_le⟩
        obtain ⟨n₃, hn₃, hna, hnb⟩:=exists_unit_orth2_fin3 (π₃ (ψs.eval (L/2))) (π₃ (∫ s in (L/2)..L, u s))
        have hψ_a : inner ℝ (ι₃ n₃) (ψs.eval (L/2))=0:=by rw [hι₃_inner]; exact hna
        have hψ_b : inner ℝ (ι₃ n₃) (ψs.eval L)=0:=by rw [hψL, inner_zero_right]
        have hchord : inner ℝ (ι₃ n₃) (∫ s in (L/2)..L, u s)=0:=by rw [hι₃_inner]; exact hnb
        have hbd_orth:=reflect_minimizer_orth (by omega) hL_gt hL_le hadm hlt hpos hmin hd1 hd2 hnz (Or.inl hzero_B) hψ0
          hum hubd husgn huint (by rw [hι₃_norm, hn₃]) hmid.1.le hmid.2 hL_le hmid (Or.inl rfl) hψ_a hψ_b hchord
        have hn0 : n₃ 0=0:=by
          have : inner ℝ (ι₃ n₃) μ = n₃ 0*‖μ‖:=by
            rw [hμ_eq, real_inner_smul_right, hι₃_inner]
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
            have h21 : inner ℝ e₂ e₁=0:=by rw [real_inner_comm]; exact h12
            have h31 : inner ℝ e₃ e₁=0:=by rw [real_inner_comm]; exact h13
            simp [π₃, real_inner_self_eq_norm_sq, he₁, h21, h31, norm_smul, Real.norm_of_nonneg (norm_nonneg μ)]; ring
          rw [hbd_orth.2] at this; exact (mul_eq_zero.mp this.symm).resolve_right hμ₀_pos.ne'
        exact ⟨n₃, hn₃, hn0, hbd_orth.1⟩
    obtain ⟨n₃, hn₃, hn₃_0, hψ_orth⟩:=hn3_ex
    obtain ⟨f₂, hf₂, h1f₂, hred⟩:=planar_pair_of_orth_triple he₁ he₂ he₃ h12 h13 h23 hn₃ hn₃_0
    have heval_2 : ∀ s ∈ Ioo 0 L, ψs.eval s=inner ℝ e₁ (ψs.eval s) • e₁+inner ℝ f₂ (ψs.eval s) • f₂ :=
      fun s hs => hred (ψs.eval s) (hspan3 s hs) (hψ_orth s hs)
    exact ⟨e₁, f₂, ‖μ‖, he₁, hf₂, h1f₂, hμ₀_pos, hμ_eq, heval_2, hd_from_eval e₁ f₂ heval_2⟩
end PlanarityB
end OvalsProof
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_aist_ovals_problem_benguria_loss_R2.H2:=by
  intro m hm V p2 mu ev en sg adm fc γ hγ_s hγ_p hγ_u φ hφ_s hφ_p hfail
  have h2pi : (0 : ℝ) < 2*π:=Real.two_pi_pos
  have hsg_eq : ∀ v : V, OvalsProof.H1Per.signVec v=sg v:=fun v => by
    by_cases hv : v=0
    · subst hv; simp [OvalsProof.H1Per.signVec, sg]
    · exact OvalsProof.H1Per.signVec_of_ne_zero hv
  have hfc_eq : ∀ ν v : V, OvalsProof.forceTerm ν v=fc ν v:=fun ν v => by
    simp [OvalsProof.forceTerm, fc, hsg_eq]
  have hadm_iff : ∀ ψ : OvalsProof.H1Per m, adm ψ.ψ₀ ψ.g ↔ ψ.Admissible:=fun ψ => by
    constructor
    · rintro ⟨_, _, _, hm1, u, hum, hubd, husgn, huint⟩
      exact ⟨hm1, u, hum, hubd, husgn.mono fun s hs hne => by have h1:=hs hne; rw [← hsg_eq] at h1; exact h1, huint⟩
    · rintro ⟨hm1, u, hum, hubd, husgn, huint⟩
      exact ⟨ψ.hg_per, ψ.hg_mem, ψ.hmean, hm1, u, hum, hubd, husgn.mono fun s hs hne => by have h1:=hs hne; rw [hsg_eq] at h1; exact h1, huint⟩
  have hinit:=OvalsProof.smooth_test_to_H1Per γ hγ_s hγ_p hγ_u φ hφ_s hφ_p hfail
  obtain ⟨ψs, hadm, hpos, hlt, hmin⟩:=OvalsProof.h1_min_exists hinit
  have hmin_raw : ∀ q' h', adm q' h' → en ψs.g ≤ en h':=fun q' h' ⟨hp, hm', h0, hm1, u, hum, hubd, husgn, huint⟩ =>
    hmin { ψ₀:=q', g:=h', hg_per:=hp, hg_mem:=hm', hmean:=h0 }
      ⟨hm1, u, hum, hubd, husgn.mono fun s hs hne => by have h1:=hs hne; rw [← hsg_eq] at h1; exact h1, huint⟩
  rcases OvalsProof.zero_set_classify hadm hlt hmin with hnzA | ⟨t₀, ℓ, hℓ_gt, hℓ_le, hnzB, hzeroB⟩
  · obtain ⟨μ, ψ', E, hμ_ne, hψ'_per, hd1, hd2, hmean0, _⟩ :=
      OvalsProof.el_caseA_full (by omega : 1 ≤ m) hadm hlt hpos hmin hnzA
    have hL2pi_gt : π < 2*π:=by linarith [Real.pi_pos]
    obtain ⟨e₁, e₂, μ₀, he₁, he₂, h12, hμ₀_pos, hμ_eq, hplan0, hplan0'⟩ :=
      OvalsProof.planar_of_extremal hm hL2pi_gt le_rfl hadm hlt hpos hmin hμ_ne
        (fun s _ => hd1 s) (fun s _ => hd2 s) (fun s _ => hnzA s)
        (Or.inr ⟨rfl, hnzA⟩) (fun hlt' => absurd hlt' (lt_irrefl _))
        (fun _ _ => ⟨hd1, hd2, hψ'_per⟩)
    have hd2' : ∀ s, HasDerivAt ψ' (-(ψs.energy • ψs.eval s)-fc (μ₀ • e₁) (ψs.eval s)) s:=fun s => by
      simpa [hμ_eq, hfc_eq] using hd2 s
    refine ⟨ψs.ψ₀, ψs.g, ψ', e₁, e₂, μ₀, p2, (hadm_iff ψs).mpr hadm, hpos, hlt, hmin_raw,
      he₁, he₂, h12, hμ₀_pos, hL2pi_gt, le_rfl, ?_, Or.inl ⟨rfl, hnzA, hψ'_per, fun s => ⟨hd1 s, hd2' s⟩, ?_⟩⟩
    · intro s hs; exact ⟨hnzA s, hd1 s, hd2' s, hplan0 s hs, hplan0' s hs⟩
    · simpa only [hsg_eq, p2, ev, OvalsProof.H1Per.eval] using hmean0
  · let ψB:=ψs.shift t₀
    have hψB_adm : ψB.Admissible:=hadm.shift t₀
    have hψB_e : ψB.energy = ψs.energy:=ψs.shift_energy t₀
    have hψB_min : ∀ ψ : OvalsProof.H1Per m, ψ.Admissible → ψB.energy ≤ ψ.energy :=
      fun ψ hψ => hψB_e.symm ▸ hmin ψ hψ
    have hψB_0 : ψB.eval 0=0:=by
      have:=ψB.eval_periodic 0; rw [zero_add] at this
      rw [← this]; exact hzeroB (2*π) ⟨hℓ_le, le_rfl⟩
    obtain ⟨μ, ψ', E, hμ_ne, hd1, hd2, hmean_raw, _⟩ :=
      OvalsProof.el_caseB_interval (by omega : 1 ≤ m) hℓ_gt hℓ_le hψB_adm (hψB_e ▸ hlt) (hψB_e ▸ hpos)
        hψB_min hnzB hzeroB hψB_0
    obtain ⟨e₁, e₂, μ₀, he₁, he₂, h12, hμ₀_pos, hμ_eq, hplan, hplan'⟩ :=
      OvalsProof.planar_of_extremal hm hℓ_gt hℓ_le hψB_adm (hψB_e ▸ hlt) (hψB_e ▸ hpos) hψB_min hμ_ne
        hd1 hd2 hnzB (Or.inl hzeroB) (fun _ => hψB_0)
        (fun _ hfull => absurd (hzeroB (2*π) ⟨hℓ_le, le_rfl⟩) (hfull (2*π)))
    have hmean_B : ∫ s in (0 : ℝ)..ℓ, sg (ψB.eval s)=(-(p2 - ℓ)) • e₁:=by
      have h1 : ∫ s in (0 : ℝ)..ℓ, OvalsProof.H1Per.signVec (ψB.eval s)=(-(2*π - ℓ)) • e₁:=by
        rw [hmean_raw, hμ_eq, OvalsProof.H1Per.signVec_smul_pos hμ₀_pos,
          OvalsProof.H1Per.signVec_of_ne_zero (norm_pos_iff.mp (by linarith [he₁])), he₁, inv_one, one_smul]
      simpa [hsg_eq, p2] using h1
    have hmin_B : ∀ q' h', adm q' h' → en ψB.g ≤ en h':=fun q' h' ⟨hp, hm', h0, hm1, u, hum, hubd, husgn, huint⟩ =>
      hψB_min { ψ₀:=q', g:=h', hg_per:=hp, hg_mem:=hm', hmean:=h0 }
        ⟨hm1, u, hum, hubd, husgn.mono fun s hs hne => by have h1:=hs hne; rw [← hsg_eq] at h1; exact h1, huint⟩
    refine ⟨ψB.ψ₀, ψB.g, ψ', e₁, e₂, μ₀, ℓ, (hadm_iff ψB).mpr hψB_adm,
      show 0 < ψB.energy from hψB_e ▸ hpos, show ψB.energy < 1 from hψB_e ▸ hlt, hmin_B,
      he₁, he₂, h12, hμ₀_pos, hℓ_gt, hℓ_le, ?_, Or.inr ⟨hψB_0, hzeroB, hmean_B⟩⟩
    intro s hs; exact ⟨hnzB s hs, hd1 s hs, by simpa only [hμ_eq, hfc_eq, en, ev, p2, OvalsProof.H1Per.energy, OvalsProof.H1Per.eval] using hd2 s hs, hplan s hs, hplan' s hs⟩
