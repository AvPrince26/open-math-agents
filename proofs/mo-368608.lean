import OMAStatements.S_mo_368608
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace OMA

lemma atomicOrbit {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hm : ∀ x, DenseRange fun n : ℕ => T^[n] x)
    {μ : Measure X} [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {p : X} (hp : μ {p} ≠ 0) : Finite X := by
  classical
  let S : Set X := range fun n : ℕ => T^[n] p
  have hS : S.Countable := countable_range _
  have : Countable S := hS.to_subtype
  have hsum : (∑' x : S, μ {x.val}) ≠ ⊤ := by
    have h : (∑' x : S, μ {x.val}) = μ S :=
      tsum_measure_preimage_singleton hS (f := id) (μ := μ) (fun y _ => measurableSet_singleton y)
    rw [h]
    exact measure_ne_top μ S
  have hb (x : S) : μ {p} ≤ μ {x.val} := by
    obtain ⟨n, hn⟩ := x.property
    have he := (hT.iterate n).measure_preimage (measurableSet_singleton x.val).nullMeasurableSet
    rw [← he]
    apply measure_mono
    intro y hy
    rw [mem_singleton_iff.mp hy]
    exact hn
  have hf := ENNReal.finite_const_le_of_tsum_ne_top hsum hp
  have hu : (univ : Set S) ⊆ {x : S | μ {p} ≤ μ {x.val}} := fun x _ => hb x
  have hsfin : S.Finite := finite_univ_iff.mp (hf.subset hu)
  have hsall : S = univ := by
    rw [← hsfin.isClosed.closure_eq]
    exact (hm p).closure_eq
  exact finite_univ_iff.mp (hsall ▸ hsfin)

-- Allow a shortcut of length f x + f y through the center.
lemma remetric {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X)
    (p : X) (f : X → ℝ) (hf : Continuous f) (hp : f p = 0)
    (hl : ∀ x, dist x p ≤ f x) (hn : ∀ r : ℝ, μ (f ⁻¹' {r}) = 0) :
    ∃ d : MetricSpace X, OMA.S_mo_368608.NullBallFrontiers μ d p := by
  let A (x y : X) := dist x y + dist (f x) (f y)
  let B (x y : X) := f x + f y
  let D (x y : X) := min (A x y) (B x y)
  have hD (x y : X) : dist x y ≤ D x y := by
    apply le_min
    · exact le_add_of_nonneg_right dist_nonneg
    · exact (dist_triangle x p y).trans (add_le_add (hl x) ((dist_comm p y).trans_le (hl y)))
  have hnn (x : X) : 0 ≤ f x := dist_nonneg.trans (hl x)
  have hself (x : X) : D x x = 0 := by
    simp [D, A, B, hnn x]
  have hcomm (x y : X) : D x y = D y x := by
    simp only [D, A, B]
    rw [dist_comm x y, dist_comm (f x) (f y), add_comm (f x) (f y)]
  have htri (x y z : X) : D x z ≤ D x y + D y z := by
    have ha : A x z ≤ A x y + A y z := by
      dsimp [A]
      linarith [dist_triangle x y z, dist_triangle (f x) (f y) (f z)]
    have hab : B x z ≤ A x y + B y z := by
      dsimp [A, B]
      rw [Real.dist_eq]
      linarith [le_abs_self (f x - f y), dist_nonneg (x := x) (y := y)]
    have hba : B x z ≤ B x y + A y z := by
      dsimp [A, B]
      rw [Real.dist_eq]
      linarith [neg_le_abs (f y - f z), dist_nonneg (x := y) (y := z)]
    have hbb : B x z ≤ B x y + B y z := by
      dsimp [B]
      linarith [hnn y]
    unfold D
    rcases le_total (A x y) (B x y) with h | h <;>
      rcases le_total (A y z) (B y z) with k | k
    · rw [min_eq_left h, min_eq_left k]; exact (min_le_left ..).trans ha
    · rw [min_eq_left h, min_eq_right k]; exact (min_le_right ..).trans hab
    · rw [min_eq_right h, min_eq_left k]; exact (min_le_right ..).trans hba
    · rw [min_eq_right h, min_eq_right k]; exact (min_le_right ..).trans hbb
  have htop (s : Set X) : IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, D x y < ε → y ∈ s := by
    constructor
    · intro hs x hx
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs x hx
      refine ⟨r, hr, fun y hy => hsub ?_⟩
      change dist y x < r
      rw [dist_comm y x]
      exact (hD x y).trans_lt hy
    · intro hs
      apply Metric.isOpen_iff.mpr
      intro x hx
      obtain ⟨r, hr, hsub⟩ := hs x hx
      have ho : IsOpen {y : X | A x y < r} :=
        isOpen_lt ((continuous_const.dist continuous_id).add (continuous_const.dist hf)) continuous_const
      obtain ⟨δ, hδ, hsub'⟩ := Metric.isOpen_iff.mp ho x (by simpa [A] using hr)
      exact ⟨δ, hδ, fun y hy => hsub y ((min_le_left ..).trans_lt (hsub' hy))⟩
  have he (x : X) : D x p = f x := by
    have hh : f x ≤ A x p := by
      change f x ≤ dist x p + dist (f x) (f p)
      rw [hp, Real.dist_eq, sub_zero, abs_of_nonneg (hnn x)]
      exact le_add_of_nonneg_left dist_nonneg
    change min (A x p) (f x + f p) = f x
    rw [hp, add_zero, min_eq_right hh]
  let d : MetricSpace X := MetricSpace.ofDistTopology D hself hcomm htri htop
    (fun x y h => dist_eq_zero.mp (le_antisymm (h ▸ hD x y) dist_nonneg))
  refine ⟨d, rfl, fun r _ => ?_⟩
  have heq : @Metric.ball X d.toPseudoMetricSpace p r = {x | f x < r} := by
    ext x
    change D x p < r ↔ f x < r
    rw [he]
  change μ (frontier (@Metric.ball X d.toPseudoMetricSpace p r)) = 0
  rw [heq]
  apply measure_mono_null _ (hn r)
  exact frontier_lt_subset_eq hf continuous_const

lemma powerSeparates (a b : ℕ → ℝ) (ha : ∃ C : ℝ, ∀ n, ‖a n‖ ≤ C)
    (hb : ∃ C : ℝ, ∀ n, ‖b n‖ ≤ C) (hne : a ≠ b) :
    {t : ℝ | t ∈ Icc (1/4 : ℝ) (1/2) ∧ (∑' n, a n * t^n) = (∑' n, b n * t^n)}.Finite := by
  let P (c : ℕ → ℝ) := FormalMultilinearSeries.ofScalars ℝ c
  let F (c : ℕ → ℝ) (t : ℝ) := ∑' n, c n * t ^ n
  have hr (c : ℕ → ℝ) (hc : ∃ C : ℝ, ∀ n, ‖c n‖ ≤ C) : 1 ≤ (P c).radius := by
    obtain ⟨C, hC⟩ := hc
    have h := (P c).le_radius_of_bound C (r := (1 : ℝ≥0)) (fun n => by
      simpa [P, FormalMultilinearSeries.ofScalars_norm] using hC n)
    simpa using h
  have hpow (c : ℕ → ℝ) (hc : ∃ C : ℝ, ∀ n, ‖c n‖ ≤ C) :
      HasFPowerSeriesOnBall (F c) (P c) 0 (P c).radius := by
    have hh : 0 < (P c).radius := zero_lt_one.trans_le (hr c hc)
    have he : (P c).sum = F c := by
      funext t
      change FormalMultilinearSeries.ofScalarsSum c t = _
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      rfl
    rw [← he]
    exact (P c).hasFPowerSeriesOnBall hh
  let U := Ioo (-1 : ℝ) 1
  have hu (c : ℕ → ℝ) (hc : ∃ C : ℝ, ∀ n, ‖c n‖ ≤ C) : U ⊆ Metric.eball 0 (P c).radius := by
    intro t ht
    apply Metric.eball_subset_eball (hr c hc)
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    change dist t 0 < 1
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ht
  have hA := (hpow a ha).analyticOnNhd.mono (hu a ha)
  have hB := (hpow b hb).analyticOnNhd.mono (hu b hb)
  rcases hA.eqOn_or_eventually_ne_of_preconnected hB isPreconnected_Ioo with he | he
  · exfalso
    apply hne
    have hm : ∀ᶠ t : ℝ in 𝓝 0, t ∈ U :=
      isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ U by norm_num [U])
    have he' : ∀ᶠ t : ℝ in 𝓝 0, F a t = F b t := hm.mono (fun _ ht => he ht)
    have h := (hpow a ha).hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
      (hpow b hb).hasFPowerSeriesAt he'
    funext n
    have hn := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ => q n (fun _ => (1 : ℝ))) h
    simpa [P, FormalMultilinearSeries.ofScalars_apply_eq] using hn
  · let K := Icc (1/4 : ℝ) (1/2)
    have hk : K ⊆ U := by
      intro t ht
      exact ⟨lt_of_lt_of_le (by norm_num) ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
    have hs := isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono hk he)
    convert hs using 1
    ext t
    simp [F]

lemma selectParam {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableEq X]
    (μ : Measure X) [IsFiniteMeasure μ] (hn : ∀ x, μ {x} = 0)
    (F : ℝ × X → ℝ) (hF : Measurable F)
    (hfinite : ∀ x y : X, x ≠ y →
      {t : ℝ | t ∈ Icc (1/4 : ℝ) (1/2) ∧ F (t,x) = F (t,y)}.Finite) :
    ∃ t ∈ Icc (1/4 : ℝ) (1/2), ∀ r, μ ((fun x => F (t,x)) ⁻¹' {r}) = 0 := by
  let K := Icc (1/4 : ℝ) (1/2)
  let ν : Measure ℝ := volume.restrict K
  have hnν : ν ≠ 0 := by
    intro he
    have h : ν K = 0 := by simp [he]
    rw [show ν K = volume K from Measure.restrict_apply_self volume K, Real.volume_Icc] at h
    norm_num [K] at h
  have : NeZero ν := ⟨hnν⟩
  let P (z : X × X) (t : ℝ) := F (t, z.1) ≠ F (t, z.2)
  have hmP : MeasurableSet {z : (X × X) × ℝ | P z.1 z.2} := by
    exact (measurableSet_eq_fun (hF.comp (measurable_snd.prodMk (measurable_fst.fst)))
      (hF.comp (measurable_snd.prodMk (measurable_fst.snd)))).compl
  have hae : ∀ᵐ z ∂μ.prod μ, ∀ᵐ t ∂ν, P z t := by
    have hxy : ∀ᵐ z : X × X ∂μ.prod μ, z.1 ≠ z.2 := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_diagonal.compl)).2
      exact Eventually.of_forall (fun x => ae_iff.mpr (by simpa [eq_comm] using hn x))
    filter_upwards [hxy] with z hz
    have hzero : volume {t : ℝ | t ∈ K ∧ F (t,z.1) = F (t,z.2)} = 0 :=
      (hfinite z.1 z.2 hz).countable.measure_zero volume
    apply ae_iff.mpr
    have h1 : Measurable (fun t : ℝ => F (t,z.1)) := hF.comp (measurable_id.prodMk measurable_const)
    have h2 : Measurable (fun t : ℝ => F (t,z.2)) := hF.comp (measurable_id.prodMk measurable_const)
    simp only [P, not_not]
    rw [Measure.restrict_apply (measurableSet_eq_fun h1 h2)]
    change volume {t : ℝ | F (t,z.1) = F (t,z.2) ∧ t ∈ K} = 0
    simpa only [and_comm] using hzero
  have hparam := (Measure.ae_ae_comm hmP).1 hae
  have htK : ∀ᵐ t ∂ν, t ∈ K := ae_restrict_mem measurableSet_Icc
  obtain ⟨t, ht, ht'⟩ := (htK.and hparam).exists
  refine ⟨t, ht, fun r => ?_⟩
  let L := (fun x => F (t,x)) ⁻¹' {r}
  have hL : (μ.prod μ) (L ×ˢ L) = 0 := by
    apply measure_mono_null _ (ae_iff.mp ht')
    intro z hz
    have h1 : F (t,z.1) = r := hz.1
    have h2 : F (t,z.2) = r := hz.2
    change ¬ F (t,z.1) ≠ F (t,z.2)
    exact not_not_intro (h1.trans h2.symm)
  simpa only [Measure.prod_prod, mul_eq_zero, or_self] using hL

lemma coeffs {X : Type*} [MetricSpace X] [CompactSpace X]
    (p : X) (q : ℕ → X) (hq : DenseRange q) :
    ∃ a : X → ℕ → ℝ, Function.Injective a ∧ (∃ R : ℝ, ∀ x n, ‖a x n‖ ≤ R) ∧
      (∀ n, Continuous fun x => a x n) ∧ (∀ x n, 0 ≤ a x n) ∧
      (∀ x, a x 0 = dist x p) ∧ (∀ n, a p n = 0) := by
  let a (x : X) : ℕ → ℝ
    | 0 => dist x p
    | n+1 => dist x p * min 1 (dist x (q n))
  have hc (n : ℕ) : Continuous fun x => a x n := by
    cases n with
    | zero => exact continuous_id.dist continuous_const
    | succ n =>
      exact (continuous_id.dist (continuous_const (y := p))).mul
        (continuous_const.min (continuous_id.dist (continuous_const (y := q n))))
  have hnn (x : X) (n : ℕ) : 0 ≤ a x n := by
    cases n with
    | zero => exact dist_nonneg
    | succ n => exact mul_nonneg dist_nonneg (le_min zero_le_one dist_nonneg)
  refine ⟨a, ?_, ?_, hc, hnn, fun x => rfl, fun n => ?_⟩
  · intro x y he
    have h0 : dist x p = dist y p := congrFun he 0
    by_cases hz : dist y p = 0
    · exact (dist_eq_zero.mp (h0.trans hz)).trans (dist_eq_zero.mp hz).symm
    have h1 (n : ℕ) : min 1 (dist x (q n)) = min 1 (dist y (q n)) := by
      have h : dist x p * min 1 (dist x (q n)) = dist y p * min 1 (dist y (q n)) :=
        congrFun he (n+1)
      rw [h0] at h
      exact mul_left_cancel₀ hz h
    have heq : EqOn (fun z => min (1 : ℝ) (dist x z)) (fun z => min 1 (dist y z)) (range q) := by
      rintro z ⟨n, rfl⟩
      exact h1 n
    have hcl := heq.closure (continuous_const.min (continuous_const.dist continuous_id))
      (continuous_const.min (continuous_const.dist continuous_id))
    have hh : min (1 : ℝ) (dist y x) = 0 := by
      simpa using (hcl (hq x)).symm
    rcases min_choice (1 : ℝ) (dist y x) with h | h
    · linarith
    · exact (dist_eq_zero.mp (h.symm.trans hh)).symm
  · have hd : Continuous fun x : X => dist x p := continuous_id.dist continuous_const
    obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn ⟨p, mem_univ p⟩ hd.continuousOn
    refine ⟨dist y p, fun x n => ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn x n)]
    have hx : dist x p ≤ dist y p := hy (mem_univ x)
    cases n with
    | zero => exact hx
    | succ n => exact (mul_le_of_le_one_right dist_nonneg (min_le_left ..)).trans hx
  · cases n <;> simp [a]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_368608.main := by
  intro X m c ne ms bs T hc hm μ hpr hT hu
  by_cases h : ∀ p : X, μ {p} = 0
  · obtain ⟨p⟩ := ne
    obtain ⟨a, hainj, ⟨R, haR⟩, hac, hann, ha0, hap⟩ := OMA.coeffs p _ (hm p)
    let F (z : ℝ × X) := ∑' n, a z.2 n * z.1^n
    have hF : Measurable F := Measurable.tsum fun n =>
      ((hac n).measurable.comp measurable_snd).mul (measurable_fst.pow_const n)
    obtain ⟨t, ht, hnull⟩ := OMA.selectParam μ h F hF (fun x y hxy =>
      OMA.powerSeparates (a x) (a y) ⟨R, haR x⟩ ⟨R, haR y⟩ (fun he => hxy (hainj he)))
    let f (x : X) := F (t,x)
    have htn : 0 ≤ t := le_trans (by norm_num) ht.1
    have ht1 : |t| < 1 := by rw [abs_of_nonneg htn]; exact ht.2.trans_lt (by norm_num)
    have hsum : Summable (fun n : ℕ => R * |t|^n) :=
      (summable_geometric_of_abs_lt_one (by simpa [abs_of_nonneg (abs_nonneg t)] using ht1)).mul_left R
    have hbound (n : ℕ) (x : X) : ‖a x n * t^n‖ ≤ R * |t|^n := by
      rw [norm_mul, norm_pow, Real.norm_eq_abs t]
      exact mul_le_mul_of_nonneg_right (haR x n) (pow_nonneg (abs_nonneg t) n)
    have hfc : Continuous f := by
      change Continuous (fun x : X => ∑' n, a x n * t^n)
      exact continuous_tsum (fun n => (hac n).mul (continuous_const (y := t^n))) hsum hbound
    have hfp : f p = 0 := by simp [f, F, hap]
    have hfl (x : X) : dist x p ≤ f x := by
      have sx : Summable (fun n : ℕ => a x n * t^n) := hsum.of_norm_bounded (fun n => hbound n x)
      have hx := sx.le_tsum 0 (fun n _ => mul_nonneg (hann x n) (pow_nonneg htn n))
      simpa [f, F, ha0] using hx
    obtain ⟨d, hd⟩ := OMA.remetric μ p f hfc hfp hfl hnull
    exact ⟨p, d, hd⟩
  · push Not at h
    obtain ⟨p, hp⟩ := h
    have : Finite X := OMA.atomicOrbit hm hT hp
    have : DiscreteTopology X := Finite.instDiscreteTopology
    refine ⟨p, m, rfl, fun r _ => ?_⟩
    rw [(isClosed_discrete (Metric.ball p r)).frontier_eq, (isOpen_discrete (Metric.ball p r)).interior_eq,
      Set.sdiff_self, measure_empty]