import OMAStatements.S_mo_464411
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
open OMA.S_mo_464411 Set Filter MeasureTheory Topology
open scoped ENNReal
namespace EigenProof
abbrev E := Eigenstate
abbrev M := E →L[ℂ] E
noncomputable abbrev μ (a b : ℝ) : Measure ℝ := volume.restrict (Icc a b)

noncomputable def S : M := (ContinuousLinearMap.snd ℂ ℂ ℂ).prod 0
noncomputable def T : M := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (-ContinuousLinearMap.snd ℂ ℂ ℂ)
noncomputable def R : M := (0 : E →L[ℂ] ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)
noncomputable def coeff (z l : ℂ) : M := S + z • T - (l + z*z) • R

lemma coeff_apply (u : ℝ → ℂ) (l : ℂ) (t : ℝ) (v : E) : coeff (u t) l v = system u l t v := by
  ext <;> simp [coeff, S, T, R, system, pow_two] <;> ring

lemma coeff_cont {u : ℝ → ℂ} (hu : Continuous u) (l : ℂ) : Continuous (fun t => coeff (u t) l) :=
  (continuous_const.add (hu.smul continuous_const)).sub ((continuous_const.add (hu.mul hu)).smul continuous_const)

instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
instance : (2 : ℝ≥0∞).HolderTriple 2 1 := ⟨by
  change (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1⁻¹
  rw [inv_one, ← mul_two, ENNReal.inv_mul_cancel] <;> norm_num⟩

noncomputable def multL (m : Measure ℝ) : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m →L[ℂ] Lp ℂ 1 m :=
  ContinuousLinearMap.holderL m 2 2 1 (ContinuousLinearMap.mul ℂ ℂ)

noncomputable def smulL (m : Measure ℝ) (A : M) : Lp ℂ 1 m →L[ℂ] Lp M 1 m :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight A).compLpL 1 m

noncomputable def liftCoeff (m : Measure ℝ) [IsFiniteMeasure m] (f : Lp ℂ 2 m) (l : ℂ) : Lp M 1 m :=
  Lp.const 1 m S + smulL m T (multL m f (Lp.const 2 m 1)) -
    smulL m R (Lp.constL 1 m ℂ l + multL m f f)

set_option maxHeartbeats 1000000 in
lemma lift_tendsto (m : Measure ℝ) [IsFiniteMeasure m] {f : ℕ → Lp ℂ 2 m} {g : Lp ℂ 2 m}
    {L : ℕ → ℂ} {l : ℂ} (hf : Tendsto f atTop (𝓝 g)) (hL : Tendsto L atTop (𝓝 l)) :
    Tendsto (fun n => liftCoeff m (f n) (L n)) atTop (𝓝 (liftCoeff m g l)) := by
  let H : Lp ℂ 2 m × Lp ℂ 2 m → Lp ℂ 1 m := fun z => multL m z.1 z.2
  have hc : Continuous H := ((multL m).continuous.comp continuous_fst).clm_apply continuous_snd
  have hmul (q : ℕ → Lp ℂ 2 m) (r : Lp ℂ 2 m) (hq : Tendsto q atTop (𝓝 r)) :
      Tendsto (fun n => multL m (f n) (q n)) atTop (𝓝 (multL m g r)) := by
    have ht : Tendsto (fun n => (f n, q n)) atTop (𝓝 (g,r)) := hf.prodMk_nhds hq
    change Tendsto (H ∘ fun n => (f n, q n)) atTop (𝓝 (H (g,r)))
    exact (hc.tendsto (g,r)).comp ht
  unfold liftCoeff
  have h1 := hmul (fun _ => Lp.const 2 m 1) (Lp.const 2 m 1) tendsto_const_nhds
  have h2 := ((Lp.constL 1 m ℂ).continuous.tendsto l).comp hL
  have h3 := h2.add (hmul f g hf)
  have h4 := ((smulL m T).continuous.tendsto (multL m g (Lp.const 2 m 1))).comp h1
  have h5 := ((smulL m R).continuous.tendsto (Lp.constL 1 m ℂ l + multL m g g)).comp h3
  have hh := (tendsto_const_nhds (x := Lp.const 1 m S) (f := atTop (α := ℕ))).add h4 |>.sub h5
  exact hh

lemma lift_ae (m : Measure ℝ) [IsFiniteMeasure m] {f : ℝ → ℂ} (hf : MemLp f 2 m) (l : ℂ) :
    (liftCoeff m (hf.toLp f) l : ℝ → M) =ᵐ[m] (fun t => coeff (f t) l) := by
  let F := hf.toLp f
  let P := multL m F (Lp.const 2 m 1)
  let Q := multL m F F
  have hP : (P : ℝ → ℂ) =ᵐ[m] f := by
    filter_upwards [ContinuousLinearMap.coeFn_holder (r := 1) (ContinuousLinearMap.mul ℂ ℂ) F (Lp.const 2 m 1),
      hf.coeFn_toLp, Lp.coeFn_const 2 m (1 : ℂ)] with x h1 h2 h3
    change ((ContinuousLinearMap.holder 1 (ContinuousLinearMap.mul ℂ ℂ) F (Lp.const 2 m 1) : Lp ℂ 1 m) : ℝ → ℂ) x = _
    rw [h1, h2, h3]
    simp
  have hQ : (Q : ℝ → ℂ) =ᵐ[m] fun t => f t * f t := by
    filter_upwards [ContinuousLinearMap.coeFn_holder (r := 1) (ContinuousLinearMap.mul ℂ ℂ) F F,
      hf.coeFn_toLp] with x h1 h2
    change ((ContinuousLinearMap.holder 1 (ContinuousLinearMap.mul ℂ ℂ) F F : Lp ℂ 1 m) : ℝ → ℂ) x = _
    rw [h1, h2]
    rfl
  let Z := Lp.const 1 m l + Q
  have hZ : (Z : ℝ → ℂ) =ᵐ[m] fun t => l + f t * f t := by
    filter_upwards [Lp.coeFn_add (Lp.const 1 m l) Q, Lp.coeFn_const 1 m l, hQ] with t h1 h2 h3
    exact h1.trans (congrArg₂ (· + ·) h2 h3)
  have sm (A : M) (X : Lp ℂ 1 m) : (smulL m A X : ℝ → M) =ᵐ[m] fun t => X t • A := by
    exact ContinuousLinearMap.coeFn_compLp ((ContinuousLinearMap.id ℂ ℂ).smulRight A) X
  change ((Lp.const 1 m S + smulL m T P - smulL m R Z : Lp M 1 m) : ℝ → M) =ᵐ[m] _
  filter_upwards [Lp.coeFn_sub (Lp.const 1 m S + smulL m T P) (smulL m R Z),
    Lp.coeFn_add (Lp.const 1 m S) (smulL m T P), Lp.coeFn_const 1 m S,
    sm T P, sm R Z, hP, hZ] with x h1 h2 h3 h4 h5 h6 h7
  simp only [Pi.sub_apply, Pi.add_apply, Function.const_apply] at h1 h2 h3
  change _ = S + f x • T - (l + f x * f x) • R
  rw [h1, h2, h3, h4, h5, h6, h7]

lemma lift_norm {a b : ℝ} (hab : a ≤ b) {P Q : Lp M 1 (μ a b)} {p q : ℝ → M}
    (hP : (P : ℝ → M) =ᵐ[μ a b] p) (hQ : (Q : ℝ → M) =ᵐ[μ a b] q) :
    ‖P - Q‖ = ∫ t in a..b, ‖p t - q t‖ := by
  have hpq : (P - Q : Lp M 1 (μ a b)) =ᵐ[μ a b] (p - q) := by
    filter_upwards [Lp.coeFn_sub P Q, hP, hQ] with t h1 h2 h3
    exact h1.trans (congrArg₂ (· - ·) h2 h3)
  have hm := (Lp.memLp (P-Q)).ae_eq hpq
  have hh := MemLp.toLp_congr (Lp.memLp (P-Q)) hm hpq
  rw [Lp.toLp_coeFn] at hh
  rw [hh, Lp.norm_toLp, eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hm.aestronglyMeasurable,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  rfl

lemma int_mono {a x b : ℝ} (hx : x ∈ Icc a b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hp : ∀ t, 0 ≤ f t) :
    (∫ t in a..x, f t) ≤ ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le (hx.1.trans hx.2)]
  exact setIntegral_mono_set hf.1 (Eventually.of_forall hp) (Eventually.of_forall (Ioc_subset_Ioc_right hx.2))

lemma intsub {a b x : ℝ} (hx : x ∈ Icc a b) {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} (hf : Integrable f (μ a b)) : IntervalIntegrable f volume a x :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).2
    ((show IntegrableOn f (Icc a b) volume from hf).mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)))

lemma action_int {a b : ℝ} {A : ℝ → M} (hA : Integrable A (μ a b))
    {v : ℝ → E} (hv : ContinuousOn v (Icc a b)) :
    Integrable (fun t => A t (v t)) (μ a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hv.norm
  have hv' := hv.aestronglyMeasurable (μ := volume) measurableSet_Icc
  have hc : Continuous (fun p : M × E => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  refine (hA.norm.mul_const C).mono' (hc.comp_aestronglyMeasurable (hA.aestronglyMeasurable.prodMk hv')) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  exact (A t).le_opNorm (v t) |>.trans (mul_le_mul_of_nonneg_left (hC ⟨t, ht, rfl⟩) (norm_nonneg _))

lemma action_diff (A B : M) (v w : E) :
    ‖A v - B w‖ ≤ ‖A‖ * ‖v - w‖ + ‖A - B‖ * ‖w‖ := by
  have he : A v - B w = A (v - w) + (A - B) w := by simp
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) ((A - B).le_opNorm _))

lemma integral_diff_bound {a b x : ℝ} (hx : x ∈ Icc a b)
    {A B : ℝ → M} (hA : Continuous A) (hB : Integrable B (μ a b))
    {v w : ℝ → E} (hv : ContinuousOn v (Icc a b)) (hw : ContinuousOn w (Icc a b))
    {R : ℝ} (hR : 0 ≤ R) (hwR : ∀ t ∈ Icc a b, ‖w t‖ ≤ R) :
    ‖(∫ t in a..x, A t (v t)) - ∫ t in a..x, B t (w t)‖ ≤
      (∫ t in a..x, ‖A t‖ * ‖v t - w t‖) + (∫ t in a..b, ‖A t - B t‖) * R := by
  have hAi : Integrable A (μ a b) := hA.continuousOn.integrableOn_Icc
  have iA := intsub hx (action_int hAi hv)
  have iB := intsub hx (action_int hB hw)
  have iD : Integrable (fun t => ‖A t - B t‖) (μ a b) := (hAi.sub hB).norm
  have hprod : IntervalIntegrable (fun t => ‖A t‖ * ‖v t - w t‖) volume a x :=
    ((hA.norm.continuousOn.mul (hv.sub hw).norm).mono
      (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  rw [← intervalIntegral.integral_sub iA iB]
  refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
  calc
    _ ≤ ∫ t in a..x, ‖A t‖ * ‖v t - w t‖ + ‖A t - B t‖ * R := by
      apply intervalIntegral.integral_mono_on hx.1 (iA.sub iB).norm
        (hprod.add (intsub hx (iD.mul_const R)))
      intro t ht
      exact (action_diff _ _ _ _).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hwR t (Icc_subset_Icc_right hx.2 ht)) (norm_nonneg _)))
    _ ≤ _ := by
      rw [intervalIntegral.integral_add hprod (intsub hx (iD.mul_const R)), intervalIntegral.integral_mul_const]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (int_mono hx (intsub ⟨hx.1.trans hx.2, le_rfl⟩ iD) (fun _ => norm_nonneg _)) hR)

lemma weighted {a b D : ℝ} (hab : a ≤ b) (hD : 0 ≤ D) {k f : ℝ → ℝ}
    (hk : Continuous k) (hkp : ∀ t, 0 ≤ k t) (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, f x ≤ D + ∫ t in a..x, k t * f t) :
    ∀ x ∈ Icc a b, f x ≤ (2 * D) * Real.exp (2 * ∫ t in a..b, k t) := by
  let w (x : ℝ) := Real.exp (2 * ∫ t in a..x, k t)
  have wp (x) : 0 < w x := Real.exp_pos _
  have wd (x) : HasDerivAt w (2 * (k x * w x)) x := by
    have H := (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable a x)
      hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt).const_mul 2
    convert H.exp using 1 <;> dsimp [w] <;> ring
  have wc : Continuous w := continuous_iff_continuousAt.mpr fun x => (wd x).continuousAt
  have wa : w a = 1 := by simp [w]
  have wm (x) (hx : x ∈ Icc a b) : w x ≤ w b := by
    exact Real.exp_le_exp.mpr (by linarith [int_mono hx (hk.intervalIntegrable a b) hkp])
  have wone (x) (hx : x ∈ Icc a b) : 1 ≤ w x := by
    rw [← wa]
    exact Real.exp_le_exp.mpr (by simp [intervalIntegral.integral_nonneg hx.1 (fun t _ => hkp t)])
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (hf.div wc.continuousOn (fun x _ => (wp x).ne'))
  let J := f p / w p
  have hbound (t) (ht : t ∈ Icc a b) : f t ≤ J * w t :=
    (div_le_iff₀ (wp t)).mp (hmax ht)
  have intw : (∫ t in a..p, k t * w t) = (w p - 1) / 2 := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => wd x)
      ((continuous_const.mul (hk.mul wc)).intervalIntegrable a p)
    rw [intervalIntegral.integral_const_mul, wa] at H
    linarith
  have hi : (∫ t in a..p, k t * f t) ≤ J * ((w p - 1) / 2) := by
    rw [← intw, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hp.1
    · exact (hk.continuousOn.mul (hf.mono (Icc_subset_Icc_right hp.2))).intervalIntegrable_of_Icc hp.1
    · exact (continuous_const.mul (hk.mul wc)).intervalIntegrable a p
    · intro t ht
      rw [mul_left_comm J]
      exact mul_le_mul_of_nonneg_left (hbound t (Icc_subset_Icc_right hp.2 ht)) (hkp t)
  have he : f p = J * w p := (div_mul_cancel₀ _ (wp p).ne').symm
  have hm : J ≤ 2 * D := by
    have H := h p hp
    rw [he] at H
    by_contra! hh
    have hJ : 0 ≤ J := by linarith
    have hh' := mul_le_mul_of_nonneg_left (wone p hp) hJ
    simp only [mul_one] at hh'
    have heq : J * ((w p - 1) / 2) = (J * w p - J) / 2 := by ring
    rw [heq] at hi
    linarith
  intro x hx
  exact (hbound x hx).trans ((mul_le_mul_of_nonneg_right hm (wp x).le).trans
    (mul_le_mul_of_nonneg_left (wm x hx) (by positivity)))

abbrev Sol (a b : ℝ) (A : ℝ → M) (v : ℝ → E) : Prop :=
  ContinuousOn v (Icc a b) ∧ ∀ x ∈ Icc a b, v x = v a + ∫ t in a..x, A t (v t)

lemma stable {a b K : ℝ} (hab : a ≤ b) {A B : ℝ → M} {v w : ℝ → E}
    (hA : Continuous A) (hB : Continuous B) (hv : Sol a b A v) (hw : Sol a b B w)
    (hK : (∫ t in a..b, ‖A t‖) ≤ K)
    {R : ℝ} (hR : 0 ≤ R) (hwR : ∀ t ∈ Icc a b, ‖w t‖ ≤ R) :
    ∀ x ∈ Icc a b, ‖v x - w x‖ ≤ (2 * Real.exp (2*K)) *
      (‖v a - w a‖ + (∫ t in a..b, ‖A t - B t‖) * R) := by
  let D := ‖v a - w a‖ + (∫ t in a..b, ‖A t - B t‖) * R
  have hD : 0 ≤ D := add_nonneg (norm_nonneg _) (mul_nonneg
    (intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)) hR)
  have H := weighted hab hD hA.norm (fun _ => norm_nonneg _) (hv.1.sub hw.1).norm
  intro x hx
  refine (H (fun y hy => ?_) x hx).trans ?_
  · have h := integral_diff_bound hy hA hB.continuousOn.integrableOn_Icc hv.1 hw.1 hR hwR
    have he : v y - w y = (v a - w a) + ((∫ t in a..y, A t (v t)) - ∫ t in a..y, B t (w t)) := by
      rw [hv.2 y hy, hw.2 y hy]
      abel
    simp only [Pi.sub_apply]
    rw [he]
    refine (norm_add_le _ _).trans ?_
    dsimp [D]
    linarith
  · calc
      _ ≤ (2 * D) * Real.exp (2*K) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = _ := by dsimp [D]; ring

lemma integral_diff_uniform {a b x : ℝ} (hx : x ∈ Icc a b)
    {A B : ℝ → M} (hA : Continuous A) (hB : Integrable B (μ a b))
    {v w : ℝ → E} (hv : ContinuousOn v (Icc a b)) (hw : ContinuousOn w (Icc a b))
    {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hwR : ∀ t ∈ Icc a b, ‖w t‖ ≤ R) (hd : ∀ t ∈ Icc a b, ‖v t - w t‖ ≤ D) :
    ‖(∫ t in a..x, A t (v t)) - ∫ t in a..x, B t (w t)‖ ≤
      (∫ t in a..b, ‖A t‖) * D + (∫ t in a..b, ‖A t - B t‖) * R := by
  refine (integral_diff_bound hx hA hB hv hw hR hwR).trans (add_le_add ?_ le_rfl)
  calc
    _ ≤ ∫ t in a..x, ‖A t‖ * D := by
      apply intervalIntegral.integral_mono_on hx.1
      · exact ((hA.norm.continuousOn.mul (hv.sub hw).norm).mono
          (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
      · exact (hA.norm.mul continuous_const).intervalIntegrable a x
      · exact fun t ht => mul_le_mul_of_nonneg_left (hd t (Icc_subset_Icc_right hx.2 ht)) (norm_nonneg _)
    _ ≤ _ := by
      rw [intervalIntegral.integral_mul_const]
      exact mul_le_mul_of_nonneg_right (int_mono hx (hA.norm.intervalIntegrable a b) (fun _ => norm_nonneg _)) hD

lemma conv_from_bound {a b : ℝ} {V : ℕ → ℝ → E} {v : ℝ → E} {δ : ℕ → ℝ}
    (hd : Tendsto δ atTop (𝓝 0)) (h : ∀ n x, x ∈ Icc a b → ‖V n x - v x‖ ≤ δ n) :
    ConvergesOn a b V v := by
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hd.eventually (gt_mem_nhds hε)] with n hn x hx
    rw [dist_comm, dist_eq_norm]
    exact (h n x hx).trans_lt hn
  · let C := (μ a b univ) ^ ((2 : ℝ≥0∞).toReal⁻¹)
    have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
    have hd' : Tendsto (fun n => ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hd
    have H : Tendsto (fun n => C * ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
      have ht := ((ENNReal.continuous_const_mul hC).tendsto 0).comp hd'
      change Tendsto (fun n => C * ENNReal.ofReal (δ n)) atTop (𝓝 (C * 0)) at ht
      rwa [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => bot_le) ?_
    intro n
    apply eLpNorm_le_of_ae_bound
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc a b) measurableSet_Icc] with x hx
    exact (le_max_left _ _ : ‖(V n x - v x).1‖ ≤ ‖V n x - v x‖).trans (h n x hx)

set_option maxHeartbeats 800000 in
lemma limit_sol {a b : ℝ} (hab : a ≤ b) {P : ℕ → Lp M 1 (μ a b)} {Q : Lp M 1 (μ a b)}
    (hPQ : Tendsto P atTop (𝓝 Q)) {A : ℕ → ℝ → M} {B : ℝ → M}
    (hPA : ∀ n, (P n : ℝ → M) =ᵐ[μ a b] A n) (hQB : (Q : ℝ → M) =ᵐ[μ a b] B)
    (hA : ∀ n, Continuous (A n)) {V : ℕ → ℝ → E} (hV : ∀ n, Sol a b (A n) (V n))
    (hnorm : ∀ n, ‖V n a‖ = 1) {v₀ : E} (h₀ : Tendsto (fun n => V n a) atTop (𝓝 v₀)) :
    ∃ v, Sol a b B v ∧ v a = v₀ ∧ ConvergesOn a b V v := by
  classical
  let W : ℕ → C(Icc a b, E) := fun n => ⟨_, continuousOn_iff_continuous_domRestrict.mp (hV n).1⟩
  obtain ⟨K, hK⟩ := hPQ.norm.bddAbove_range
  have hK' (n : ℕ) : (∫ t in a..b, ‖A n t‖) ≤ K := by
    have he := lift_norm hab (hPA n) (Lp.coeFn_zero (E := M) (p := 1) (μ := μ a b))
    simp only [sub_zero, Pi.zero_apply] at he
    rw [← he]
    exact hK (mem_range_self n)
  let C := 2 * Real.exp (2*K)
  have hC : 0 < C := by dsimp [C]; positivity
  have bound (n) (x) (hx : x ∈ Icc a b) : ‖V n x‖ ≤ C := by
    have hz : Sol a b (A n) (fun _ => 0) := ⟨continuousOn_const, by simp⟩
    simpa [hnorm n, C] using stable hab (hA n) (hA n) (hV n) hz (hK' n)
      (R := 0) le_rfl (by simp) x hx
  have hdiff (n m : ℕ) : ‖W n - W m‖ ≤ C * (‖V n a - V m a‖ + ‖P n - P m‖ * C) := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro x
    rw [lift_norm hab (hPA n) (hPA m)]
    exact stable hab (hA n) (hA m) (hV n) (hV m) (hK' n) hC.le (bound m) x x.2
  have hc : CauchySeq W := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let d := ε / (C * (1+C))
    have hd : 0 < d := by dsimp [d]; positivity
    obtain ⟨i, hi⟩ := Metric.cauchySeq_iff.mp h₀.cauchySeq d hd
    obtain ⟨j, hj⟩ := Metric.cauchySeq_iff.mp hPQ.cauchySeq d hd
    refine ⟨max i j, fun n hn m hm => ?_⟩
    have h1 := hi n ((le_max_left _ _).trans hn) m ((le_max_left _ _).trans hm)
    have h2 := hj n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm)
    rw [dist_eq_norm] at h1 h2 ⊢
    refine (hdiff n m).trans_lt (lt_of_lt_of_eq (mul_lt_mul_of_pos_left
      (add_lt_add h1 (mul_lt_mul_of_pos_right h2 hC)) hC) ?_)
    calc
      C * (d + d * C) = d * (C * (1+C)) := by ring
      _ = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  let v (x : ℝ) := if hx : x ∈ Icc a b then w ⟨x,hx⟩ else 0
  have hv_eq (x : ℝ) (hx : x ∈ Icc a b) : v x = w ⟨x,hx⟩ := dif_pos hx
  have hv : ContinuousOn v (Icc a b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact w.continuous.congr (fun x => (hv_eq x x.2).symm)
  have hd₀ := tendsto_iff_norm_sub_tendsto_zero.mp hw
  have hd (n x) (hx : x ∈ Icc a b) : ‖V n x - v x‖ ≤ ‖W n - w‖ := by
    rw [hv_eq x hx]
    exact ContinuousMap.norm_coe_le_norm (W n - w) ⟨x,hx⟩
  have hvR (x) (hx : x ∈ Icc a b) : ‖v x‖ ≤ ‖w‖ := by
    rw [hv_eq x hx]
    exact ContinuousMap.norm_coe_le_norm w ⟨x,hx⟩
  have pt (x) (hx : x ∈ Icc a b) : Tendsto (fun n => V n x) atTop (𝓝 (v x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd₀
      (fun _ => norm_nonneg _) (fun n => hd n x hx)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hBi : Integrable B (μ a b) := ((Lp.memLp Q).integrable le_rfl).congr hQB
  refine ⟨v, ⟨hv, ?_⟩, tendsto_nhds_unique (pt a ha) h₀, conv_from_bound hd₀ hd⟩
  intro x hx
  have hit : Tendsto (fun n => ∫ t in a..x, A n t (V n t)) atTop (𝓝 (∫ t in a..x, B t (v t))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have H := (tendsto_const_nhds.mul hd₀ (a := K)).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp hPQ).mul_const ‖w‖)
    simp only [mul_zero, zero_mul, add_zero] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => norm_nonneg _) ?_
    intro n
    change _ ≤ K * ‖W n - w‖ + ‖P n - Q‖ * ‖w‖
    rw [lift_norm hab (hPA n) hQB]
    exact (integral_diff_uniform hx (hA n) hBi (hV n).1 hv (norm_nonneg _) (norm_nonneg _) hvR (hd n)).trans
      (add_le_add (mul_le_mul_of_nonneg_right (hK' n) (norm_nonneg _)) le_rfl)
  have hh : Tendsto (fun n => V n x) atTop (𝓝 (v a + ∫ t in a..x, B t (v t))) :=
    ((pt a ha).add hit).congr (fun n => ((hV n).2 x hx).symm)
  exact tendsto_nhds_unique (pt x hx) hh

lemma point_limit {a b : ℝ} {V : ℕ → ℝ → E} {v : ℝ → E}
    (h : ConvergesOn a b V v) (x) (hx : x ∈ Icc a b) : Tendsto (fun n => V n x) atTop (𝓝 (v x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.1 ε he] with n hn
  rw [dist_comm]
  exact hn x hx

end EigenProof

open EigenProof
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_464411.main := by
  intro a b hab B u U m hu hs hU hδ l L hL V hV
  let F : ℕ → Lp ℂ 2 (EigenProof.μ a b) := fun n => (hU n).toLp (U n)
  let f : Lp ℂ 2 (EigenProof.μ a b) := hu.toLp u
  have hf : Tendsto F atTop (𝓝 f) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm F u hu).mpr
    convert hδ using 1
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [(hU n).coeFn_toLp] with x hx
    exact congrArg (fun z => z - u x) hx
  let A (n : ℕ) (t : ℝ) := coeff (U n t) (L n)
  let G (t : ℝ) := coeff (u t) l
  let P (n : ℕ) := liftCoeff (EigenProof.μ a b) (F n) (L n)
  let Q := liftCoeff (EigenProof.μ a b) f l
  have hP : Tendsto P atTop (𝓝 Q) := lift_tendsto _ hf hL
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have core (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (v₀ : E)
      (hz : Tendsto (fun n => V (φ n) a) atTop (𝓝 v₀)) :
      ∃ v, v a = v₀ ∧ IsNormalizedEigenstate a b B u l v ∧ ConvergesOn a b (V ∘ φ) v := by
    have hsol (n : ℕ) : Sol a b (A (φ n)) (V (φ n)) := by
      refine ⟨(hV _).1, ?_⟩
      simpa only [A, coeff_apply] using (hV (φ n)).2.2.2
    obtain ⟨v, hv, hva, hc⟩ := limit_sol hab.le (hP.comp hφ)
      (fun n => lift_ae _ (hU (φ n)) (L (φ n))) (lift_ae _ hu l)
      (fun n => coeff_cont (hs (φ n)).continuous _) hsol (fun n => (hV (φ n)).2.1) hz
    have hna := (point_limit hc a ha).norm
    have hn : ‖v a‖ = 1 := by
      apply tendsto_nhds_unique hna
      simpa only [Function.comp_apply, (fun n => (hV n).2.1)] using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ)))
    have hnb := point_limit hc b hb
    have hbz := (B.continuous.tendsto (v a, v b)).comp ((point_limit hc a ha).prodMk_nhds hnb)
    have hb0 : B (v a, v b) = 0 := by
      apply tendsto_nhds_unique hbz
      exact tendsto_const_nhds.congr (fun n => ((hV (φ n)).2.2.1).symm)
    refine ⟨v, hva, ⟨hv.1, hn, hb0, ?_⟩, hc⟩
    simpa only [G, coeff_apply] using hv.2
  constructor
  · have hmem (n : ℕ) : V n a ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact (hV n).2.1
    obtain ⟨z, _, φ, hm, ht⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hmem
    obtain ⟨v, _, hv, hc⟩ := core φ hm.tendsto_atTop z ht
    exact ⟨v, φ, hm, hv, hc⟩
  · intro z hz
    exact core id tendsto_id z hz