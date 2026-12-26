import OMAStatements.S_mo_499704
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Field.Basic

namespace OMA.P_mo_499704

open OMA.S_mo_499704 Topology Filter

private abbrev E1 := EuclideanSpace ℂ (Fin 1)

private noncomputable def toE1 : ℂ →L[ℂ] E1 :=
  (EuclideanSpace.equiv (Fin 1) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ)

private noncomputable def fromE1 : E1 →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (0 : Fin 1)).comp
    (EuclideanSpace.equiv (Fin 1) ℂ).toContinuousLinearEquiv.toContinuousLinearMap

private lemma fromE1_toE1 (z : ℂ) : fromE1 (toE1 z) = z := rfl

private lemma toE1_fromE1 (v : E1) : toE1 (fromE1 v) = v := by
  ext i
  fin_cases i
  rfl

private lemma toE1_inj : Function.Injective toE1 :=
  Function.LeftInverse.injective fromE1_toE1

private def USet : Bool → Set (OnePoint ℂ)
  | false => Set.range (OnePoint.some : ℂ → OnePoint ℂ)
  | true => {OnePoint.some (0 : ℂ)}ᶜ

private noncomputable def chartFun : Bool → OnePoint ℂ → E1
  | false, OnePoint.some z => toE1 z
  | false, OnePoint.infty => 0
  | true, OnePoint.some z => toE1 z⁻¹
  | true, OnePoint.infty => 0

private noncomputable def invChartFun : Bool → E1 → OnePoint ℂ
  | false, v => OnePoint.some (fromE1 v)
  | true, v => if fromE1 v = 0 then OnePoint.infty else OnePoint.some (fromE1 v)⁻¹

private lemma USet_open (i : Bool) : IsOpen (USet i) := by
  cases i
  · exact OnePoint.isOpen_range_coe
  · exact isClosed_singleton.isOpen_compl

private lemma USet_cover (x : OnePoint ℂ) : ∃ i, x ∈ USet i := by
  cases x with
  | infty => exact ⟨true, by simp [USet]⟩
  | coe z => exact ⟨false, ⟨z, rfl⟩⟩

private lemma chartFun_inj (i : Bool) : Set.InjOn (chartFun i) (USet i) := by
  cases i
  · rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ h
    exact congrArg OnePoint.some (toE1_inj h)
  · intro x hx y hy h
    cases x with
    | infty =>
      cases y with
      | infty => rfl
      | coe z =>
        have hz : z ≠ 0 := by
          intro hz; subst hz; exact hy rfl
        have h0 : z⁻¹ = 0 := by
          have := congrArg fromE1 h
          simpa [chartFun, fromE1_toE1] using this.symm
        exact absurd (inv_eq_zero.mp h0) hz
    | coe z₁ =>
      have hz₁ : z₁ ≠ 0 := by
        intro h0; subst h0; exact hx rfl
      cases y with
      | infty =>
        have h0 : z₁⁻¹ = 0 := by
          have := congrArg fromE1 h
          simpa [chartFun, fromE1_toE1] using this
        exact absurd (inv_eq_zero.mp h0) hz₁
      | coe z₂ =>
        have hinv : z₁⁻¹ = z₂⁻¹ := toE1_inj h
        exact congrArg OnePoint.some (inv_injective hinv)

private lemma chartFun_image (i : Bool) : chartFun i '' USet i = Set.univ := by
  ext v
  simp only [Set.mem_image, Set.mem_univ, iff_true]
  cases i
  · refine ⟨OnePoint.some (fromE1 v), ⟨fromE1 v, rfl⟩, ?_⟩
    simp [chartFun, toE1_fromE1]
  · by_cases hv : fromE1 v = 0
    · refine ⟨OnePoint.infty, by simp [USet], ?_⟩
      have hv0 : v = 0 := by rw [← toE1_fromE1 v, hv, map_zero]
      simp [chartFun, hv0]
    · refine ⟨OnePoint.some (fromE1 v)⁻¹, ?_, ?_⟩
      · simp [USet, hv]
      · simp [chartFun, inv_inv, toE1_fromE1]

private lemma invFunOn_chartFun (i : Bool) (v : E1) :
    Function.invFunOn (chartFun i) (USet i) v = invChartFun i v := by
  have hmem : v ∈ chartFun i '' USet i := by rw [chartFun_image]; trivial
  have hleft := Function.invFunOn_eq hmem
  have hU := Function.invFunOn_mem hmem
  apply chartFun_inj i hU
  · cases i
    · exact ⟨fromE1 v, rfl⟩
    · simp only [invChartFun]
      split_ifs with hv
      · simp [USet]
      · simp [USet, hv]
  · rw [hleft]
    cases i
    · simp [invChartFun, chartFun, toE1_fromE1]
    · simp only [invChartFun]
      split_ifs with hv
      · have hv0 : v = 0 := by rw [← toE1_fromE1 v, hv, map_zero]
        simp [chartFun, hv0]
      · simp [chartFun, inv_inv, toE1_fromE1]

private lemma tendsto_inv_coclosedCompact :
    Tendsto (fun z : ℂ => z⁻¹) (coclosedCompact ℂ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  change {z : ℂ | dist z⁻¹ 0 < ε} ∈ coclosedCompact ℂ
  rw [Filter.hasBasis_coclosedCompact.mem_iff]
  refine ⟨Metric.closedBall (0 : ℂ) ε⁻¹, ⟨Metric.isClosed_closedBall,
    isCompact_closedBall _ _⟩, fun z hz => ?_⟩
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
  change dist z⁻¹ 0 < ε
  rw [dist_zero_right, norm_inv]
  have hpos : 0 < ε⁻¹ := inv_pos.mpr hε
  have hzpos : 0 < ‖z‖ := hpos.trans hz
  exact (inv_lt_comm₀ hzpos hε).mpr hz

private lemma tendsto_inv_nhdsWithin_zero :
    Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] (0 : ℂ)) (coclosedCompact ℂ) := by
  rw [Filter.tendsto_def]
  intro s hs
  rw [Filter.hasBasis_coclosedCompact.mem_iff] at hs
  rcases hs with ⟨K, ⟨_, hK⟩, hKs⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hR1 : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hR1)),
    self_mem_nhdsWithin] with z hzball hz0
  apply hKs
  intro hmemK
  have hle : ‖z⁻¹‖ ≤ R := by
    have := hR hmemK
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  rw [Metric.mem_ball, dist_zero_right] at hzball
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hgt : max R 1 < ‖z⁻¹‖ := by
    rw [norm_inv]
    exact (lt_inv_comm₀ hR1 hzpos).mpr hzball
  linarith [le_max_left R 1]

private lemma chartFun_cont (i : Bool) : ContinuousOn (chartFun i) (USet i) := by
  cases i
  · intro x hx
    rcases hx with ⟨z, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hcomp : ContinuousAt (fun w : ℂ => toE1 w) z := toE1.continuous.continuousAt
    have hopen := OnePoint.isOpenEmbedding_coe (X := ℂ)
    have hmap : Filter.map (OnePoint.some : ℂ → OnePoint ℂ) (𝓝 z) = 𝓝 (OnePoint.some z) :=
      hopen.map_nhds_eq z
    rw [ContinuousAt, ← hmap, Filter.tendsto_map'_iff]
    exact hcomp
  · intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    cases x with
    | infty =>
      rw [ContinuousAt, OnePoint.nhds_infty_eq]
      simp only [chartFun]
      rw [Filter.tendsto_sup]
      constructor
      · rw [Filter.tendsto_map'_iff]
        have h0 : toE1 (0 : ℂ) = 0 := map_zero toE1
        rw [← h0]
        exact (toE1.continuous.tendsto 0).comp tendsto_inv_coclosedCompact
      · exact tendsto_pure_nhds (chartFun true) OnePoint.infty
    | coe z =>
      have hz : z ≠ 0 := by intro h0; subst h0; exact hx rfl
      have hopen := OnePoint.isOpenEmbedding_coe (X := ℂ)
      have hmap : Filter.map (OnePoint.some : ℂ → OnePoint ℂ) (𝓝 z) = 𝓝 (OnePoint.some z) :=
        hopen.map_nhds_eq z
      rw [ContinuousAt, ← hmap, Filter.tendsto_map'_iff]
      exact (toE1.continuous.tendsto z⁻¹).comp (continuousAt_inv₀ hz)

private lemma invChartFun_cont (i : Bool) : Continuous (invChartFun i) := by
  cases i
  · exact OnePoint.continuous_coe.comp fromE1.continuous
  · rw [continuous_iff_continuousAt]
    intro v
    by_cases hv : fromE1 v = 0
    · rw [ContinuousAt]
      simp only [invChartFun, hv, ite_true]
      rw [OnePoint.nhds_infty_eq]
      rw [Filter.tendsto_iff_forall_eventually_mem]
      intro s hs
      rw [Filter.mem_sup] at hs
      rcases hs with ⟨hs_cocomp, hs_pure⟩
      rw [Filter.mem_pure] at hs_pure
      rw [Filter.mem_map] at hs_cocomp
      have hpre : (fun z : ℂ => z⁻¹) ⁻¹' (OnePoint.some ⁻¹' s) ∈ 𝓝[≠] (0 : ℂ) := tendsto_inv_nhdsWithin_zero hs_cocomp
      rw [mem_nhdsWithin] at hpre
      rcases hpre with ⟨U, hUopen, h0U, hUsub⟩
      have hvU : fromE1 ⁻¹' U ∈ 𝓝 v := by
        exact (hUopen.preimage fromE1.continuous).mem_nhds (by rwa [Set.mem_preimage, hv])
      filter_upwards [hvU] with w hw
      by_cases hw0 : fromE1 w = 0
      · simp [invChartFun, hw0, hs_pure]
      · simp only [invChartFun, hw0, ite_false]
        exact hUsub ⟨hw, hw0⟩
    · have hopen : IsOpen {w : E1 | fromE1 w ≠ 0} :=
        isOpen_ne.preimage fromE1.continuous
      have heq : (invChartFun true) =ᶠ[𝓝 v] (fun w => OnePoint.some (fromE1 w)⁻¹) := by
        filter_upwards [hopen.mem_nhds hv] with w hw
        simp [invChartFun, hw]
      exact ContinuousAt.congr
        ((OnePoint.continuous_coe.continuousAt.comp
          ((continuousAt_inv₀ hv).comp fromE1.continuous.continuousAt)))
        heq.symm

private lemma chartFun_inv_cont (i : Bool) :
    ContinuousOn (Function.invFunOn (chartFun i) (USet i)) (chartFun i '' USet i) := by
  have heq : Function.invFunOn (chartFun i) (USet i) = invChartFun i :=
    funext (invFunOn_chartFun i)
  rw [heq]
  exact (invChartFun_cont i).continuousOn

private lemma transition_analytic (i j : Bool) :
    AnalyticOn ℂ (chartFun j ∘ Function.invFunOn (chartFun i) (USet i))
      (chartFun i '' (USet i ∩ USet j)) := by
  have heq : Function.invFunOn (chartFun i) (USet i) = invChartFun i :=
    funext (invFunOn_chartFun i)
  rw [heq]
  cases i <;> cases j
  · have hfun : (chartFun false ∘ invChartFun false) = id := by
      ext v; simp [chartFun, invChartFun, toE1_fromE1]
    rw [hfun]
    exact analyticOn_id
  · intro v hv
    rcases hv with ⟨x, ⟨⟨z, rfl⟩, hx2⟩, rfl⟩
    have hz : z ≠ 0 := by intro h0; subst h0; exact hx2 rfl
    have hfv : fromE1 (chartFun false (OnePoint.some z)) ≠ 0 := by
      simpa [chartFun, fromE1_toE1] using hz
    have hinv : AnalyticAt ℂ (fun w : E1 => toE1 (fromE1 w)⁻¹) (chartFun false (OnePoint.some z)) :=
      (toE1.analyticAt _).comp ((fromE1.analyticAt _).inv hfv)
    exact hinv.analyticWithinAt
  · intro v hv
    rcases hv with ⟨x, ⟨hx1, ⟨z, rfl⟩⟩, rfl⟩
    have hz : z ≠ 0 := by intro h0; subst h0; exact hx1 rfl
    have hfv : fromE1 (chartFun true (OnePoint.some z)) ≠ 0 := by
      simpa [chartFun, fromE1_toE1] using inv_ne_zero hz
    have hopen : IsOpen {w : E1 | fromE1 w ≠ 0} := isOpen_ne.preimage fromE1.continuous
    have hev : (chartFun false ∘ invChartFun true) =ᶠ[𝓝 (chartFun true (OnePoint.some z))]
        (fun w : E1 => toE1 (fromE1 w)⁻¹) := by
      filter_upwards [hopen.mem_nhds hfv] with w hw
      simp [chartFun, invChartFun, hw]
    have hinv : AnalyticAt ℂ (fun w : E1 => toE1 (fromE1 w)⁻¹) (chartFun true (OnePoint.some z)) :=
      (toE1.analyticAt _).comp ((fromE1.analyticAt _).inv hfv)
    exact (hinv.congr hev.symm).analyticWithinAt
  · have hfun : (chartFun true ∘ invChartFun true) = id := by
      ext v
      simp only [Function.comp_apply, invChartFun, id_eq]
      split_ifs with hv
      · have hv0 : v = 0 := by rw [← toE1_fromE1 v, hv, map_zero]
        simp [chartFun, hv0]
      · simp [chartFun, inv_inv, toE1_fromE1]
    rw [hfun]
    exact analyticOn_id

private def projMap : OnePoint ℂ → ProjectiveSpace 1
  | OnePoint.some z => Quotient.mk'' ![1, z]
  | OnePoint.infty => Quotient.mk'' ![0, 1]

private lemma projMap_inj : Function.Injective projMap := by
  intro x y h
  cases x with
  | infty =>
    cases y with
    | infty => rfl
    | coe z =>
      have hr : ScalingRel 1 ![0, 1] ![1, z] := Quotient.exact h
      rcases hr with ⟨c, _, hc⟩
      have h0 := hc 0
      simp at h0
  | coe z₁ =>
    cases y with
    | infty =>
      have hr : ScalingRel 1 ![1, z₁] ![0, 1] := Quotient.exact h
      rcases hr with ⟨c, hc0, hc⟩
      have h0 := hc 0
      simp at h0
      exact absurd h0.symm hc0
    | coe z₂ =>
      have hr : ScalingRel 1 ![1, z₁] ![1, z₂] := Quotient.exact h
      rcases hr with ⟨c, _, hc⟩
      have h0 := hc 0
      have h1 := hc 1
      simp at h0 h1
      subst h0
      simp at h1
      exact congrArg OnePoint.some h1.symm

private lemma projMap_image (z : Fin 2 → ℂ) (hz : z ≠ 0) :
    ((Quotient.mk'' z : ProjectiveSpace 1) ∈ Set.range projMap ↔
      ∀ f ∈ (⊥ : Ideal (MvPolynomial (Fin 2) ℂ)), MvPolynomial.eval z f = 0) := by
  constructor
  · intro _ f hf
    rw [Ideal.mem_bot.mp hf, map_zero]
  · intro _
    by_cases hz0 : z 0 = 0
    · have hz1 : z 1 ≠ 0 := by
        intro h1
        apply hz
        ext i; fin_cases i <;> assumption
      refine ⟨OnePoint.infty, ?_⟩
      apply Quotient.sound
      refine ⟨z 1, hz1, fun i => ?_⟩
      fin_cases i
      · simp [hz0]
      · simp
    · refine ⟨OnePoint.some (z 1 / z 0), ?_⟩
      apply Quotient.sound
      refine ⟨z 0, hz0, fun i => ?_⟩
      fin_cases i
      · simp
      · simp [mul_div_cancel₀ _ hz0]

private noncomputable def P1 : SmoothComplexVariety 1 where
  X := OnePoint ℂ
  top := inferInstance
  nonempty := ⟨OnePoint.infty⟩
  ι := Bool
  U := USet
  chart := chartFun
  U_open := USet_open
  U_cover := USet_cover
  chart_inj := chartFun_inj
  chart_image_open := fun i => by rw [chartFun_image]; exact isOpen_univ
  chart_cont := chartFun_cont
  chart_inv_cont := chartFun_inv_cont
  transition_analytic := transition_analytic
  N := 1
  ideal := ⊥
  ideal_prime := Ideal.isPrime_bot
  ideal_homogeneous := fun f hf => ⟨0, by rw [Ideal.mem_bot.mp hf]; exact MvPolynomial.isHomogeneous_zero _ _ _⟩
  projEmbed := projMap
  projEmbed_inj := projMap_inj
  projEmbed_image := projMap_image

private noncomputable def dotPairing : (ℂ × ℂ) →ₗ[ℂ] ((ℂ × ℂ) →ₗ[ℂ] ℂ) where
  toFun p :=
    { toFun := fun q => p.1 * q.1 + p.2 * q.2
      map_add' := fun q₁ q₂ => by simp; ring
      map_smul' := fun c q => by simp; ring }
  map_add' p₁ p₂ := by apply LinearMap.ext; intro q; simp; ring
  map_smul' c p := by apply LinearMap.ext; intro q; simp; ring

private lemma dotPairing_inj : Function.Injective dotPairing := by
  intro p₁ p₂ h
  have h1 : dotPairing p₁ (1, 0) = dotPairing p₂ (1, 0) := by rw [h]
  have h2 : dotPairing p₁ (0, 1) = dotPairing p₂ (0, 1) := by rw [h]
  simp [dotPairing] at h1 h2
  exact Prod.ext h1 h2

private noncomputable def counterSystem : CycleClassSystem 1 1 P1 where
  hp := le_rfl
  Y := ∅
  Ysm := ∅
  Y_closed := isClosed_empty
  Ysm_subset := Set.Subset.rfl
  Ysm_open_in_Y := ⟨∅, isOpen_empty, by simp⟩
  Ysm_dense := by simp
  local_defining := fun _ hx => False.elim hx
  DeRhamLocal := ℂ × ℂ
  ComplementCohom := ℂ × ℂ
  GlobalCohomPrev := PUnit
  GlobalCohom := PUnit
  BettiLocal := ℂ × ℂ
  CurrentsCohom := ℂ × ℂ
  TestForms := ℂ × ℂ
  restriction := 0
  boundary := LinearMap.id
  forgetSupports := 0
  exact_boundary_restriction := fun _ => rfl
  exact_forget_boundary := fun _ => rfl
  exact_at_local := fun c _ => ⟨c, rfl⟩
  currentsQuasiIso := LinearEquiv.refl ℂ (ℂ × ℂ)
  comparison := LinearMap.id
  comparison_bijective := Function.bijective_id
  bettiClass := (2 * Real.pi * Complex.I)⁻¹ • ((1 : ℂ), (0 : ℂ))
  currentsClass := (1, 0)
  currentClass := (1, 0)
  currentClass_eq := rfl
  comparison_current := by
    have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [LinearMap.id_apply, pow_one, smul_smul, mul_inv_cancel₀ hne, one_smul]
  pairing := dotPairing
  pairing_injective := dotPairing_inj
  integralY := dotPairing (1, 0)
  current_pairing := fun _ => rfl
  residueComplement := LinearMap.fst ℂ ℂ ℂ
  residueLocal := LinearMap.fst ℂ ℂ ℂ
  residue_boundary := fun _ => rfl
  residue_current := rfl
  cechClass := fun _ => (1, 1)
  cechClass_residue := fun _ => rfl
  cechClass_invariant := fun _ _ _ _ _ => rfl
  localClass := (1, 1)
  localClass_eq := fun _ _ _ => rfl
  evClass := (1, 1)
  evClass_eq := rfl
  evClass_codim_zero := fun h => by omega

end OMA.P_mo_499704

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499704.main) := by
  intro h
  have heq := (h 1 1 OMA.P_mo_499704.P1 OMA.P_mo_499704.counterSystem).1
  have h2 : (1 : ℂ) = 0 := congrArg Prod.snd heq
  exact one_ne_zero h2
