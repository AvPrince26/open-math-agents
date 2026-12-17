import OMAStatements.S_mo_414562
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries

open MeasureTheory Set Filter Complex Finset
open scoped Topology
namespace OMA.S_mo_414562
noncomputable def eig (s : ℂ) : ℂ := Gamma s * exp (-I * (Real.pi : ℂ) / 2 * s)
noncomputable def lapKer (s z : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (s-1) * exp (-z * t)
noncomputable def lap (s z : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), lapKer s z t
noncomputable def lpExt (s z : ℂ) : ℂ := (∫ t in (0 : ℝ)..1, lapKer s z t) +
  (exp (-z) + (s-1) * (∫ t in Ioi (1 : ℝ), lapKer (s-1) z t)) / z

lemma lap_meas (s z : ℂ) : Measurable (lapKer s z) := by
  unfold lapKer; fun_prop
lemma lap_norm {s z : ℂ} {t : ℝ} (ht : 0 < t) : ‖lapKer s z t‖ = t ^ (s.re-1) * Real.exp (-z.re*t) := by
  rw [lapKer, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_exp]
  simp [mul_re]
lemma lap_interval (s z : ℂ) (hs : 0 < s.re) (a b : ℝ) : IntervalIntegrable (lapKer s z) volume a b := by
  apply IntervalIntegrable.mul_continuousOn
  · apply intervalIntegral.intervalIntegrable_cpow'
    simp; linarith
  · fun_prop
lemma lap_pos_real {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) :
    lap s x = (x : ℂ) ^ (-s) * Gamma s := by
  have hh := mellin_comp_mul_left (f := fun t : ℝ => exp (-(t : ℂ))) (s := s) hx
  rw [Gamma_eq_integral hs]
  simpa only [lap, lapKer, mellin, smul_eq_mul, ofReal_mul, ofReal_exp, ofReal_neg, GammaIntegral, mul_comm (exp _), neg_mul] using hh
lemma real_exp_rpow_integrable {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-a*t)) (Ioi 0) := by
  have hh : IntegrableOn (lapKer (s : ℂ) (a : ℂ)) (Ioi 0) := by
    have h := (MellinConvergent.comp_mul_left (f := fun t : ℝ => exp (-(t : ℂ))) (s := (s : ℂ)) ha).2
      (by simpa only [MellinConvergent, smul_eq_mul, ofReal_exp, ofReal_neg, mul_comm (exp _)] using
        GammaIntegral_convergent (s := (s : ℂ)) (by simpa using hs))
    unfold lapKer
    simpa only [MellinConvergent, smul_eq_mul, ofReal_mul, neg_mul, IntegrableOn] using h
  apply hh.norm.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
  exact lap_norm ht

lemma lap_int {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) : IntegrableOn (lapKer s z) (Ioi 0) := by
  apply (real_exp_rpow_integrable hs hz).mono' (lap_meas s z).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
  rw [lap_norm ht]

lemma lap_diff {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) : DifferentiableAt ℂ (lap s) z := by
  let F' (w : ℂ) (t : ℝ) := (-(t : ℂ)) * lapKer s w t
  let a := z.re / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hs' : {w : ℂ | a < w.re} ∈ 𝓝 z := (isOpen_lt continuous_const continuous_re).mem_nhds (by dsimp [a]; linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := lapKer s) (F' := F') (bound := fun t => t ^ s.re * Real.exp (-a*t)) hs' ?_ (lap_int hs hz) ?_ ?_ ?_ ?_).2.differentiableAt
  · exact Eventually.of_forall fun w => (lap_meas s w).aestronglyMeasurable
  · exact ((continuous_ofReal.neg.measurable).mul (lap_meas s z)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
    intro w hw
    change 0 < t at ht
    change a < w.re at hw
    have hpow : t * t ^ (s.re-1) = t ^ s.re := by
      conv_lhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht, show 1 + (s.re-1) = s.re by ring]
    dsimp only [F']
    rw [norm_mul, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos ht, lap_norm ht, ← mul_assoc, hpow]
    gcongr
  · have hh := real_exp_rpow_integrable (s := s.re+1) (a := a) (by linarith) ha
    simpa only [IntegrableOn, add_sub_cancel_right] using hh
  · exact Eventually.of_forall fun t w _ => by
      have h : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) w := by
        simpa using ((hasDerivAt_id w).neg.mul_const (t : ℂ))
      have h' := h.cexp.const_mul ((t : ℂ) ^ (s-1))
      convert h' using 1 <;> first | rfl | (simp only [F', lapKer]; ring)

lemma lap_eval {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) : lap s z = z ^ (-s) * Gamma s := by
  let U := {w : ℂ | 0 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hc : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage reCLM.toLinearMap
  have hL : AnalyticOnNhd ℂ (lap s) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    exact fun w hw => (lap_diff hs hw).differentiableWithinAt
  have hR : AnalyticOnNhd ℂ (fun w : ℂ => w ^ (-s) * Gamma s) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    exact (((Complex.hasStrictDerivAt_cpow_const (c := -s) (Or.inl hw)).hasDerivAt.mul_const _).differentiableAt).differentiableWithinAt
  apply hL.eqOn_of_preconnected_of_frequently_eq hR hc.isPreconnected (z₀ := (1 : ℂ)) (by norm_num [U]) _ hz
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact continuous_ofReal.continuousAt.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  by_contra! hn
  have hh := ht.eventually hn
  have hp : ∀ᶠ x : ℝ in 𝓝[≠] (1 : ℝ), 0 < x := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  obtain ⟨x,hx,hx'⟩ := (hh.and hp).exists
  exact hx (lap_pos_real hs hx')

lemma lp_tail_int {s : ℂ} (hs : s.re < 1) : IntegrableOn (fun t : ℝ => t ^ (s.re-1-1)) (Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
lemma lp_bound {s z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 < t) : ‖lapKer s z t‖ ≤ t ^ (s.re-1) := by
  rw [lap_norm ht]
  exact mul_le_of_le_one_right (Real.rpow_nonneg ht.le _) (Real.exp_le_one_iff.mpr (by nlinarith))

lemma cutoff {s z : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) (hz : z ≠ 0) {R : ℝ} (hR : 1 ≤ R) :
    (∫ t in (0 : ℝ)..R, lapKer s z t) = (∫ t in (0 : ℝ)..1, lapKer s z t) +
      (exp (-z) - lapKer s z R + (s-1) * (∫ t in (1 : ℝ)..R, lapKer (s-1) z t)) / z := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (lap_interval s z hs 0 1) (lap_interval s z hs 1 R)]
  congr 1
  let u (t : ℝ) := (t : ℂ) ^ (s-1)
  let v (t : ℝ) := exp (-z * t)
  let u' (t : ℝ) := (s-1) * (t : ℂ) ^ (s-1-1)
  let v' (t : ℝ) := -z * v t
  have hder : ∀ t ∈ uIcc (1 : ℝ) R, HasDerivAt u (u' t) t := by
    intro t ht
    rw [uIcc_of_le hR] at ht
    apply hasDerivAt_ofReal_cpow_const
    · linarith [ht.1]
    · intro H
      have hh := congrArg re H
      simp at hh
      linarith
  have hv (t : ℝ) : HasDerivAt v (v' t) t := by
    simpa [v, v', mul_comm] using (((hasDerivAt_id t).ofReal_comp).const_mul (-z)).cexp
  have hu' : IntervalIntegrable u' volume 1 R := by
    apply IntervalIntegrable.const_mul
    apply intervalIntegral.intervalIntegrable_cpow
    right
    rw [uIcc_of_le hR]
    simp
  have hv' : IntervalIntegrable v' volume 1 R := by
    apply Continuous.intervalIntegrable
    dsimp [v', v]; fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hder (fun t _ => hv t) hu' hv'
  have h1 : (fun t => u t * v' t) = fun t => -z * lapKer s z t := by
    ext t; simp [u, v', v, lapKer]; ring
  have h2 : (fun t => u' t * v t) = fun t => (s-1) * lapKer (s-1) z t := by
    ext t; simp [u', v, lapKer, mul_assoc]
  rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  have h3 : u R * v R = lapKer s z R := rfl
  have h4 : u 1 * v 1 = exp (-z) := by simp [u, v]
  rw [h3,h4] at h
  apply (eq_div_iff hz).mpr
  linear_combination -h

lemma lp_ext_limit {s z : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) (hz : z ≠ 0) (hr : 0 ≤ z.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, lapKer s z t) atTop (𝓝 (lpExt s z)) := by
  have htail : IntegrableOn (lapKer (s-1) z) (Ioi 1) := by
    apply (lp_tail_int hs').mono' (lap_meas _ _).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))] with t ht
    have ht' : 0 < t := lt_trans zero_lt_one ht
    simpa using (lp_bound (s := s-1) hr ht')
  have hend : Tendsto (lapKer s z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hh := tendsto_rpow_neg_atTop (y := 1-s.re) (by linarith)
    rw [neg_sub] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using lp_bound hr ht
  have hi := intervalIntegral_tendsto_integral_Ioi 1 htail tendsto_id
  have hc (c : ℂ) : Tendsto (fun _ : ℝ => c) atTop (𝓝 c) := tendsto_const_nhds
  have h := (hc (∫ t in (0 : ℝ)..1, lapKer s z t)).add ((((hc (exp (-z))).sub hend).add ((hc (s-1)).mul hi)).div_const z)
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR using (cutoff hs hs' hz hR).symm

lemma lp_ext_cont {s z : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) (hz : z ≠ 0) :
    ContinuousWithinAt (lpExt s) {w : ℂ | 0 ≤ w.re} z := by
  let U := {w : ℂ | 0 ≤ w.re}
  have help (a : ℂ) (S : Set ℝ) (hS : MeasurableSet S) (hp : S ⊆ Ioi 0)
      (hi : IntegrableOn (fun t : ℝ => t ^ (a.re-1)) S) :
      ContinuousWithinAt (fun w : ℂ => ∫ t in S, lapKer a w t) U z := by
    refine continuousWithinAt_of_dominated (bound := fun t => t ^ (a.re-1)) ?_ ?_ hi ?_
    · exact Eventually.of_forall fun w => (lap_meas a w).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with w hw
      filter_upwards [ae_restrict_mem hS] with t ht using lp_bound (show 0 ≤ w.re from hw) (hp ht)
    · exact Eventually.of_forall fun t => (by unfold lapKer; fun_prop)
  have h₁ : ContinuousWithinAt (fun w : ℂ => ∫ t in (0 : ℝ)..1, lapKer s w t) U z := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    apply help s _ measurableSet_Ioc Ioc_subset_Ioi_self
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have h₂ : ContinuousWithinAt (fun w : ℂ => ∫ t in Ioi (1 : ℝ), lapKer (s-1) w t) U z := by
    refine help _ _ measurableSet_Ioi ?_ ?_
    · intro t ht; exact (show (0:ℝ) < t from lt_trans zero_lt_one (show 1 < t from ht))
    · simpa only [sub_re, one_re] using lp_tail_int hs'
  exact h₁.add (((continuous_exp.comp continuous_neg).continuousWithinAt.add (continuousWithinAt_const.mul h₂)).div continuousWithinAt_id hz)

lemma pospow (a : ℂ) {x : ℝ} (hx : 0 < x) : (x : ℂ) ^ a = exp ((Real.log x : ℂ) * a) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_log hx.le]

lemma power_eigen (s : ℂ) (hs : 0 < s.re) (hs' : s.re < 1) (x : ℝ) (hx : 0 < x) :
    (∀ R : ℝ, 0 < R → IntervalIntegrable (kernel (fun t : ℝ => (t : ℂ) ^ (s-1)) x) volume 0 R) ∧
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, kernel (fun t : ℝ => (t : ℂ) ^ (s-1)) x t) atTop
      (𝓝 (eig s * ((x⁻¹ : ℝ) : ℂ) * ((x⁻¹ : ℝ) : ℂ) ^ (s-1))) := by
  let z := (x : ℂ) * I
  have hz : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hx.ne') I_ne_zero
  have hr : z.re = 0 := by simp [z, mul_re]
  have hm : z.im = x := by simp [z, mul_im]
  have he : lpExt s z = z ^ (-s) * Gamma s := by
    let U := {w : ℂ | 0 < w.re}
    let Z (u : ℝ) := (u : ℂ) + z
    have hZ : Continuous Z := by dsimp [Z]; fun_prop
    have hc : Tendsto Z (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      have h : Tendsto Z (𝓝[>] (0 : ℝ)) (𝓝 (Z 0)) := (hZ.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
      have hz0 : Z 0 = z := by simp [Z]
      rwa [hz0] at h
    have huv : Tendsto Z (𝓝[>] (0 : ℝ)) (𝓝[U] z) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Z hc ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      change 0 < u at hu
      simpa [Z, U, hr] using hu
    have hsU : U ⊆ {w : ℂ | 0 ≤ w.re} := fun w hw => show 0 ≤ w.re from le_of_lt (show 0 < w.re from hw)
    have ht := ((lp_ext_cont hs hs' hz).mono hsU).tendsto
    have ht' : ContinuousAt (fun w : ℂ => w ^ (-s) * Gamma s) z := by
      exact ((Complex.hasStrictDerivAt_cpow_const (c := -s) (Or.inr (by rw [hm]; exact hx.ne'))).hasDerivAt.mul_const _).continuousAt
    apply tendsto_nhds_unique (ht.comp huv) (f := fun u => lpExt s (Z u))
    refine (ht'.tendsto.comp hc).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    change 0 < u at hu
    have hw : 0 < (Z u).re := by simpa [Z, hr] using hu
    change (Z u)^(-s) * Gamma s = lpExt s (Z u)
    rw [← lap_eval hs hw]
    exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 (lap_int hs hw) tendsto_id) (lp_ext_limit hs hs' (by intro h; simp [h] at hw) hw.le)
  have hker : kernel (fun t : ℝ => (t : ℂ) ^ (s-1)) x = lapKer s z := by
    ext t
    simp only [kernel, lapKer, z]
    congr 2
    ring
  rw [hker]
  refine ⟨fun R _ => lap_interval s z hs 0 R, ?_⟩
  have hform : z ^ (-s) * Gamma s = eig s * (↑(x⁻¹) : ℂ) * (↑(x⁻¹) : ℂ) ^ (s-1) := by
    have hlog : log z = (Real.log x : ℂ) + (Real.pi : ℂ) / 2 * I := by
      change log ((x : ℂ) * I) = _
      rw [Complex.log_mul (ofReal_ne_zero.mpr hx.ne') I_ne_zero, ← ofReal_log hx.le, log_I]
      simp [arg_ofReal_of_nonneg hx.le, Real.pi_pos.le, show -Real.pi < Real.pi/2 by linarith [Real.pi_pos]]
    have hp : (↑(x⁻¹) : ℂ) * (↑(x⁻¹) : ℂ) ^ (s-1) = exp ((Real.log x : ℂ) * (-s)) := by
      have hne := ofReal_ne_zero.mpr (inv_ne_zero hx.ne')
      conv_lhs => arg 1; rw [← cpow_one (↑(x⁻¹) : ℂ)]
      rw [← cpow_add _ _ hne, show 1 + (s-1) = s by ring, pospow _ (inv_pos.mpr hx), Real.log_inv, ofReal_neg, neg_mul, mul_neg]
    rw [cpow_def_of_ne_zero hz, hlog, add_mul, exp_add, eig, mul_assoc (Gamma s * _), hp]
    rw [show (Real.pi : ℂ) / 2 * I * (-s) = -I * (Real.pi : ℂ) / 2 * s by ring]
    ring
  rw [← hform, ← he]
  exact lp_ext_limit hs hs' hz (le_of_eq hr.symm)

noncomputable def halfarg (y : ℝ) : ℂ := 1/2 + (y : ℂ) * I
noncomputable def off (j : ℕ) : ℝ := (j : ℝ) + 1/2
lemma off_pos (j : ℕ) : 0 < off j := by unfold off; positivity
noncomputable def batan (u : ℝ) : ℝ := u - Real.arctan u
noncomputable def bphase (j : ℕ) (y : ℝ) : ℝ := batan (y / off j)
noncomputable def ang (y : ℝ) : ℝ := (-Real.eulerMascheroniConstant - 2 * Real.log 2) * y + ∑' j : ℕ, bphase j y

lemma batan_bound {u : ℝ} (hu : 0 ≤ u) : 0 ≤ batan u ∧ batan u ≤ u ^ 2 := by
  let g := fun v : ℝ => 1 - (1 + v ^ 2)⁻¹
  have hg : ∀ v : ℝ, HasDerivAt batan (g v) v := fun v => (hasDerivAt_id v).sub (Real.hasDerivAt_arctan' v)
  have hc : Continuous g := continuous_const.sub ((continuous_const.add (continuous_id.pow 2)).inv₀ (fun v => by change 1 + v^2 ≠ 0; positivity))
  have he : (∫ v in (0 : ℝ)..u, g v) = batan u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hg v) (hc.intervalIntegrable _ _)]
    simp [batan]
  have hgv (v : ℝ) : g v = v^2 / (1 + v^2) := by
    dsimp [g]; field_simp; ring
  rw [← he]
  constructor
  · apply intervalIntegral.integral_nonneg hu
    intro v _; rw [hgv]; positivity
  · calc
      _ ≤ ∫ v in (0 : ℝ)..u, u := by
        refine intervalIntegral.integral_mono_on hu (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) ?_
        intro v hv
        rw [hgv]
        refine (div_le_iff₀ (by positivity)).mpr ?_
        have h1 : v^2 ≤ v * (1+v^2) := by nlinarith [mul_nonneg hv.1 (sq_nonneg (v-1/2))]
        exact h1.trans (mul_le_mul_of_nonneg_right hv.2 (by positivity))
      _ = u^2 := by simp; ring

lemma bphase_bnd {B y : ℝ} (h : y ∈ Icc 0 B) (j : ℕ) : ‖bphase j y‖ ≤ B^2 * (((j:ℝ)+1)^2)⁻¹ * 4 := by
  have hy : 0 ≤ y := h.1
  have hB : y ≤ B := h.2
  have hj := (off_pos j).le
  have hy' := div_nonneg hy hj
  have hB' := div_nonneg (hy.trans hB) hj
  have hh := batan_bound hy'
  rw [Real.norm_eq_abs, bphase, abs_of_nonneg hh.1]
  refine hh.2.trans ?_
  have H : (y / off j)^2 ≤ (B / off j)^2 := by gcongr
  have H' : B / off j ≤ 2 * B / ((j : ℝ)+1) := by
    apply (div_le_div_iff₀ (off_pos j) (by positivity)).mpr
    dsimp [off]
    nlinarith
  have H'' : (B / off j)^2 ≤ (2 * B / ((j : ℝ)+1))^2 := by gcongr
  calc
    _ ≤ (B / off j)^2 := H
    _ ≤ (2 * B / ((j : ℝ)+1))^2 := H''
    _ = _ := by rw [div_pow, mul_pow, div_eq_mul_inv]; ring

lemma bphase_summable (B : ℝ) : Summable (fun j : ℕ => B^2 * (((j:ℝ)+1)^2)⁻¹ * 4) := by
  have hs := (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
  have hs' := (summable_nat_add_iff 1).2 hs
  exact ((hs'.congr (fun n => by push_cast; rfl)).mul_left (B^2)).mul_right 4
lemma ang_summable {y : ℝ} (hy : 0 ≤ y) : Summable (fun j : ℕ => bphase j y) :=
  (bphase_summable y).of_norm_bounded (fun j => bphase_bnd ⟨hy, le_rfl⟩ j)
lemma ang_cont (B : ℝ) : ContinuousOn ang (Icc 0 B) := by
  unfold ang
  refine ContinuousOn.add (by fun_prop) (continuousOn_tsum (fun j => ?_) (bphase_summable B) (fun j _ hy => bphase_bnd hy j))
  unfold bphase batan; fun_prop

lemma ang_top : Tendsto ang atTop atTop := by
  have hs : Tendsto (fun n : ℕ => ∑ j ∈ range n, (off j)⁻¹) atTop atTop := by
    have HH : Tendsto (fun n : ℕ => (harmonic n : ℝ)) atTop atTop := by
      have hg := Real.tendsto_harmonic_sub_log
      have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have H := hg.add_atTop hl
      simpa using H
    refine tendsto_atTop_mono (fun n => ?_) HH
    rw [harmonic, Rat.cast_sum]
    apply sum_le_sum
    intro j _
    push_cast
    apply inv_anti₀ (off_pos j)
    unfold off; linarith
  obtain ⟨N,hN⟩ := (hs.eventually_ge_atTop (1 + Real.eulerMascheroniConstant + 2 * Real.log 2)).exists
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right atTop (-(N : ℝ) * (Real.pi/2)) tendsto_id)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  have h₁ := (ang_summable hy).sum_le_tsum (range N) (fun j _ => (batan_bound (div_nonneg hy (off_pos j).le)).1)
  have h₂ : ∑ j ∈ range N, Real.arctan (y / off j) ≤ (N : ℝ) * (Real.pi/2) := by
    calc
      _ ≤ ∑ j ∈ range N, Real.pi/2 := sum_le_sum (fun j _ => (Real.arctan_lt_pi_div_two _).le)
      _ = _ := by simp
  simp only [batan, sum_sub_distrib, div_eq_mul_inv, ← mul_sum] at h₁
  simp only [ang, bphase, batan, div_eq_mul_inv, id_eq] at h₂ ⊢
  nlinarith [mul_le_mul_of_nonneg_left hN hy]

noncomputable def polar (z : ℂ) : ℂ := z / (‖z‖ : ℂ)
lemma polar_mul (x y : ℂ) : polar (x*y) = polar x * polar y := by simp [polar, div_mul_div_comm]
lemma polar_div (x y : ℂ) : polar (x/y) = polar x / polar y := by simp [polar, div_div_div_comm]
lemma polar_pos {x : ℝ} (hx : 0 < x) : polar (x : ℂ) = 1 := by simp [polar, abs_of_pos hx, hx.ne']
lemma polar_prod (s : Finset ℕ) (f : ℕ → ℂ) : polar (∏ i ∈ s, f i) = ∏ i ∈ s, polar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polar]
  | insert a s ha ih => simp [ha, polar_mul, ih]
lemma polar_exp (z : ℂ) : polar (exp z) = exp ((z.im : ℂ) * I) := by
  have he : exp z = (Real.exp z.re : ℂ) * exp ((z.im : ℂ) * I) := by
    rw [ofReal_exp, ← exp_add, re_add_im]
  unfold polar
  rw [norm_exp, he]
  field_simp [ofReal_ne_zero.mpr (Real.exp_pos _).ne']
lemma arg_at (y : ℝ) (k : ℕ) : (halfarg y + (k : ℂ)).arg = Real.arctan (y / off k) := by
  let z := halfarg y + (k : ℂ)
  have hr : z.re = off k := by simp [z, halfarg, off, mul_re, add_comm]
  have hi : z.im = y := by simp [z, halfarg, mul_im]
  have hpos : 0 < z.re := hr ▸ off_pos k
  have h := (abs_arg_lt_pi_div_two_iff).2 (Or.inl hpos)
  apply Eq.symm
  apply Real.arctan_eq_of_tan_eq
  · rw [tan_arg, hi, hr]
  · exact abs_lt.mp h

lemma seq_polar (y : ℝ) {n : ℕ} (hn : n ≠ 0) :
    polar (GammaSeq (halfarg y) n) = exp (((Real.log n * y - ∑ j ∈ range (n+1), Real.arctan (y/off j) : ℝ) : ℂ) * I) := by
  rw [GammaSeq, polar_div, polar_mul, polar_prod]
  have hf : polar (n.factorial : ℂ) = 1 := by
    rw [← ofReal_natCast]
    exact polar_pos (by exact_mod_cast Nat.factorial_pos n)
  rw [hf, mul_one, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), polar_exp]
  have hl : log (n : ℂ) = (Real.log n : ℂ) := by
    rw [← ofReal_natCast, ofReal_log (Nat.cast_nonneg n)]
  have hIm : ((↑(Real.log (n:ℝ)) : ℂ) * halfarg y).im = Real.log n * y := by
    rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    congr 1
    simp [halfarg, mul_im]
  rw [hl, hIm]
  have hh (j : ℕ) : polar (halfarg y + (j : ℂ)) = exp ((Real.arctan (y / off j) : ℂ) * I) := by
    have hz : halfarg y + (j : ℂ) ≠ 0 := by
      intro h
      have he := congrArg re h
      simp [halfarg, mul_re] at he
      linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [polar, ← arg_at, div_eq_iff (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
    rw [mul_comm, norm_mul_exp_arg_mul_I]
  simp_rw [hh, ← Complex.exp_sum, ← exp_sub]
  congr 1
  push_cast
  rw [← Finset.sum_mul, sub_mul]

lemma half_harm (n : ℕ) : ∑ j ∈ range n, (off j)⁻¹ = 2 * (harmonic (2*n) : ℝ) - (harmonic n : ℝ) := by
  have hc (k : ℕ) : (harmonic (k+1) : ℝ) = (harmonic k : ℝ) + ((k:ℝ)+1)⁻¹ := by
    rw [harmonic_succ]; push_cast; rfl
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, show 2 * (n+1) = (2*n+1)+1 by omega, hc (2*n+1), hc (2*n), hc n]
    push_cast
    unfold off
    field_simp
    ring

lemma coeff_lim : Tendsto (fun n : ℕ => Real.log n - ∑ j ∈ range (n+1), (off j)⁻¹) atTop
    (𝓝 (-Real.eulerMascheroniConstant - 2 * Real.log 2)) := by
  let H (n : ℕ) := (harmonic n : ℝ) - Real.log n
  have hH : Tendsto H atTop (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log
  have h1 : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_atTop_mono (fun n => by change n ≤ n+1; omega) tendsto_id
  have h2 : Tendsto (fun n : ℕ => 2*(n+1)) atTop atTop := tendsto_atTop_mono (fun n => by change n ≤ 2*(n+1); omega) tendsto_id
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log (1+(n : ℝ)⁻¹)) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by simpa using hinv.const_add 1
    simpa only [Function.comp_def, Real.log_one] using (Real.continuousAt_log (x := 1) one_ne_zero).tendsto.comp hp
  have hl := ((hH.comp h1).sub ((hH.comp h2).const_mul 2)).sub (hlog.add_const (2 * Real.log 2))
  simp only [Function.comp_apply, zero_add] at hl
  convert hl.congr' ?_ using 2
  · ring
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    have ha : 0 < (n : ℝ)+1 := by linarith
    rw [half_harm]
    dsimp [H]
    push_cast
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) ha.ne']
    have hLog : Real.log (1+(n:ℝ)⁻¹) = Real.log ((n:ℝ)+1) - Real.log n := by
      rw [← Real.log_div ha.ne' hp.ne']
      congr 1
      field_simp
    rw [hLog]
    ring

lemma polar_gamma {y : ℝ} (hy : 0 ≤ y) :
    polar (Gamma (halfarg y)) = exp ((ang y : ℂ) * I) := by
  have hz : Gamma (halfarg y) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp [halfarg, mul_re])
  have hc : ContinuousAt polar (Gamma (halfarg y)) := by
    unfold polar
    exact continuousAt_id.div (continuous_ofReal.continuousAt.comp continuous_norm.continuousAt) (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  have hl := hc.tendsto.comp (GammaSeq_tendsto_Gamma (halfarg y))
  have hh := (ang_summable hy).hasSum.tendsto_sum_nat.comp (show Tendsto (fun n : ℕ => n+1) atTop atTop from tendsto_atTop_mono (fun n => by change n ≤ n+1; omega) tendsto_id)
  have ht := ((coeff_lim.mul_const y).add hh)
  have he : Continuous (fun x : ℝ => exp ((x : ℂ) * I)) := by fun_prop
  apply tendsto_nhds_unique hl
  refine (he.continuousAt.tendsto.comp ht).congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply, seq_polar y hn]
  congr 2
  simp only [bphase, batan, sum_sub_distrib, div_eq_mul_inv, ← mul_sum]
  ring

lemma polar_eig (y : ℝ) (hy : 0 ≤ y) : polar (eig (halfarg y)) = exp (((ang y - Real.pi/4 : ℝ) : ℂ) * I) := by
  rw [eig, polar_mul, polar_gamma hy, polar_exp, ← exp_add]
  congr 1
  simp [halfarg, mul_im, mul_re, div_ofNat_im, div_ofNat_re]
  ring

lemma eig_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ eig s := by
  have hG : DifferentiableAt ℂ Gamma s := by
    apply Complex.differentiableAt_Gamma
    intro n h
    have hh := congrArg re h
    simp at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold eig
  exact hG.mul (by fun_prop)
lemma eig_real_norm (x : ℝ) (hx : 0 < x) : ‖eig x‖ = Real.Gamma x := by
  rw [eig, norm_mul, norm_exp, Gamma_ofReal, norm_real, Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos hx)]
  simp [mul_re, mul_im, div_ofNat_re, div_ofNat_im]

lemma eig_norm_line (y : ℝ) : ‖eig (halfarg y)‖ ^ 2 = 2 * Real.pi / (1 + Real.exp (-(2 * Real.pi) * y)) := by
  let z := halfarg y
  have hc : 1-z = (starRingEnd ℂ) z := by
    apply Complex.ext
    · norm_num [z, halfarg, mul_re]
    · simp [z, halfarg, mul_im]
  have ht : sin ((Real.pi : ℂ) * z) = (Real.cosh (Real.pi*y) : ℂ) := by
    change sin ((Real.pi : ℂ) * (1/2 + (y : ℂ) * I)) = _
    rw [mul_add, ← mul_assoc, mul_one_div, sin_add]
    simp only [sin_pi_div_two, cos_pi_div_two, one_mul, zero_mul, add_zero, ← ofReal_mul, cos_mul_I, ← ofReal_cosh]
  have hG := congrArg norm (Gamma_mul_Gamma_one_sub z)
  rw [hc, Gamma_conj, ht, norm_mul, norm_conj, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), ← pow_two] at hG
  have he : (-I * (Real.pi : ℂ) / 2 * z).re = Real.pi * y / 2 := by
    simp [z, halfarg, mul_re, mul_im, div_ofNat_re, div_ofNat_im]
    ring
  change ‖eig z‖ ^ 2 = _
  rw [eig, norm_mul, mul_pow, norm_exp, he, ← Real.exp_nat_mul, hG, Real.cosh_eq]
  simp only [Nat.cast_ofNat, show (2:ℝ) * (Real.pi * y / 2) = Real.pi * y by ring,
    show -(2 * Real.pi) * y = -(Real.pi*y) + -(Real.pi*y) by ring, Real.exp_add, Real.exp_neg]
  have hh := Real.exp_pos (Real.pi*y)
  field_simp

lemma eig_radius : Tendsto (fun y : ℝ => ‖eig (halfarg y)‖) atTop (𝓝 (Real.sqrt (2*Real.pi))) := by
  have h1 : Tendsto (fun y : ℝ => (2 * Real.pi) * y) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b/(2*Real.pi))] with y hy
    exact (div_le_iff₀ (by positivity)).mp hy |>.trans_eq (mul_comm _ _)
  have h2 : Tendsto (fun y : ℝ => Real.exp (-(2 * Real.pi) * y)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1))
  have h3 := (tendsto_const_nhds (x := 2*Real.pi)).div (h2.const_add 1) (by norm_num)
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp h3
  change Tendsto (fun y : ℝ => Real.sqrt (2*Real.pi/(1+Real.exp (-(2*Real.pi)*y)))) atTop _ at h
  simpa only [add_zero, div_one, ← eig_norm_line, Real.sqrt_sq (norm_nonneg _)] using h

lemma eig_radius_real : ∃ x : ℝ, 0 < x ∧ x ≤ 1/2 ∧ ‖eig x‖ = Real.sqrt (2*Real.pi) := by
  let r := Real.sqrt (2*Real.pi)
  have hp : 0 < r := by dsimp [r]; positivity
  have hcG {u : ℝ} (hu : 0 < u) : ContinuousAt Real.Gamma u := by
    apply (Real.differentiableAt_Gamma _).continuousAt
    intro n hn; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : Tendsto (fun t : ℝ => Real.Gamma (t+1)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : Continuous (fun t : ℝ => t+1) := by fun_prop
    have ht : Tendsto (fun t : ℝ => t+1) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (h.continuousAt (x := (0 : ℝ))).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [Function.comp_def, Real.Gamma_one] using (hcG zero_lt_one).tendsto.comp ht
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1/2 ∧ t < 1/(2*r) ∧ 1/2 < Real.Gamma (t+1) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity : (0:ℝ) < 1/(2*r))), ht.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ) < 1))] with t ht₀ ht₁ ht₂ ht₃
    exact ⟨ht₀,ht₁,ht₂,ht₃⟩
  obtain ⟨t, ht, ht₁, ht₂, ht₃⟩ := hsmall.exists
  have hG : r ≤ Real.Gamma t := by
    rw [Real.Gamma_add_one ht.ne'] at ht₃
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*r)).mp ht₂
    by_contra! hh'
    nlinarith [mul_lt_mul_of_pos_left hh' ht]
  have hh : Real.Gamma (1/2) ≤ r := by
    rw [Real.Gamma_one_half_eq]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_pos])
  obtain ⟨x, hx, hEq⟩ := intermediate_value_Icc' ht₁.le (fun u hu => (hcG (ht.trans_le hu.1)).continuousWithinAt) ⟨hh, hG⟩
  exact ⟨x, ht.trans_le hx.1, hx.2, (eig_real_norm x (ht.trans_le hx.1)).trans hEq⟩

lemma eig_collision : ∃ s t : ℂ, 0 < s.re ∧ s.re < 1 ∧ 0 < t.re ∧ t.re < 1 ∧ s ≠ t ∧ eig s = eig t := by
  by_contra! h
  let U := {z : ℂ | 0 < z.re ∧ z.re < 1}
  let V := U ∩ {z : ℂ | z.im < 1}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hV : IsOpen V := hU.inter (isOpen_lt continuous_im continuous_const)
  have hsub : V ⊆ U := inter_subset_left
  have hcU : Convex ℝ U := (convex_Ioo (0 : ℝ) 1).linear_preimage reCLM.toLinearMap
  have han : AnalyticOnNhd ℂ eig U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    exact fun z hz => (eig_diff hz.1).differentiableWithinAt
  obtain ⟨x,hx,hx₁,hxEq⟩ := eig_radius_real
  have xx : (x : ℂ) ∈ V := by simp [U,V, hx, show x < 1 by linarith]
  have hi : IsOpen (eig '' V) := by
    rcases han.is_constant_or_isOpen hcU.isPreconnected with ⟨c,hc⟩ | ho
    · have ha := hc (1/2) (by norm_num [U])
      have hb := hc (1/3) (by norm_num [U])
      exact False.elim (h (1/2) (1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (ha.trans hb.symm))
    · exact ho V hsub hV
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp hi _ (mem_image_of_mem eig xx)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp eig_radius δ hδ)
  let A := max Y 1
  let θ := (eig x).arg
  obtain ⟨m, hm⟩ := exists_nat_gt ((ang A - θ - Real.pi/4) / (2*Real.pi))
  let T := θ + Real.pi/4 + (m:ℝ)*(2*Real.pi)
  have hAT : ang A ≤ T := by
    have hh := (div_lt_iff₀ (by positivity : (0:ℝ) < 2*Real.pi)).mp hm
    dsimp [T]; linarith
  obtain ⟨B,hB,hTB⟩ := ((eventually_ge_atTop A).and (ang_top.eventually_ge_atTop T)).exists
  have hab : Icc A B ⊆ Icc 0 B := fun u hu => ⟨(zero_le_one.trans (le_max_right Y 1)).trans hu.1, hu.2⟩
  obtain ⟨y,hy,hyT⟩ := intermediate_value_Icc hB ((ang_cont B).mono hab) ⟨hAT,hTB⟩
  have hy1 : 1 ≤ y := (le_max_right Y 1).trans hy.1
  have hg : polar (eig (halfarg y)) = exp ((θ : ℂ) * I) := by
    rw [polar_eig y (zero_le_one.trans hy1), hyT]
    have he : ((T - Real.pi/4 : ℝ) : ℂ) * I = (θ : ℂ) * I + (m : ℂ) * (2 * (Real.pi : ℂ) * I) := by dsimp [T]; push_cast; ring
    rw [he, exp_add, exp_nat_mul, exp_two_pi_mul_I, one_pow, mul_one]
  have hyU : halfarg y ∈ U := by norm_num [halfarg, U, mul_re]
  have hnot : halfarg y ∉ V := by
    intro hh
    exact not_lt_of_ge hy1 (by simpa [halfarg, mul_im] using hh.2)
  have hmem : eig (halfarg y) ∈ Metric.ball (eig x) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hpolar (z : ℂ) : (‖z‖ : ℂ) * polar z = z := by
      by_cases hz : z = 0
      · simp [hz]
      unfold polar
      field_simp [ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]
    have h1 := (hpolar (eig (halfarg y))).symm
    rw [hg] at h1
    rw [h1, ← norm_mul_exp_arg_mul_I (eig x), ← sub_mul, norm_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs, norm_exp]
    have he : (((eig x).arg : ℂ) * I).re = 0 := by simp [mul_re]
    rw [he, Real.exp_zero, mul_one, hxEq]
    exact (Real.dist_eq _ _).symm ▸ hY y ((le_max_left Y 1).trans hy.1)
  obtain ⟨w, hw, he⟩ := hd hmem
  have hh : w = halfarg y := by
    by_contra hn
    exact h w (halfarg y) hw.1.1 hw.1.2 hyU.1 hyU.2 hn he
  exact hnot (hh ▸ hw)

lemma not_power {s t : ℂ} (hst : s ≠ t) (c a : ℂ) :
    ∃ x : ℝ, 0 < x ∧ (x : ℂ) ^ (s-1) + (x : ℂ) ^ (t-1) ≠ c * (x : ℂ) ^ a := by
  by_contra! h
  have hc : c = 2 := by simpa [one_add_one_eq_two] using (h 1 zero_lt_one).symm
  have he (u : ℝ) : exp ((u : ℂ) * (s-1)) + exp ((u : ℂ) * (t-1)) = 2 * exp ((u : ℂ) * a) := by
    have hh := h (Real.exp u) (Real.exp_pos u)
    simp only [pospow _ (Real.exp_pos u), Real.log_exp, hc] at hh
    exact hh
  have hev (u : ℝ) : exp ((u : ℂ) * (s-1)) = exp ((u : ℂ) * (t-1)) := by
    have hh := he (u+u)
    simp only [ofReal_add, add_mul, exp_add] at hh
    have hh' := he u
    have hsq : (exp ((u : ℂ) * (s-1)) - exp ((u : ℂ) * (t-1))) ^ 2 = 0 := by
      linear_combination 2 * hh - (exp ((u : ℂ) * (s-1)) + exp ((u : ℂ) * (t-1)) + 2 * exp ((u : ℂ) * a)) * hh'
    apply sub_eq_zero.mp
    simpa [pow_two] using hsq
  have hd (b : ℂ) : HasDerivAt (fun u : ℝ => exp ((u : ℂ) * b)) b 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const b |>.cexp
  have hab := (hd (s-1)).unique (by simpa only [hev] using hd (t-1))
  apply hst
  linear_combination hab
end OMA.S_mo_414562

open OMA.S_mo_414562

theorem OMA.solution : type_of% @OMA.S_mo_414562.main := by
  obtain ⟨s,t,hs,hs',ht,ht',hst,he⟩ := eig_collision
  let f (s : ℂ) (x : ℝ) := (x : ℂ) ^ (s-1)
  have hc (s : ℂ) : ContinuousOn (f s) (Ioi 0) := by
    have hEq : EqOn (f s) (fun x => exp ((Real.log x : ℂ) * (s-1))) (Ioi 0) := fun x hx => pospow _ hx
    apply ContinuousOn.congr _ hEq
    exact (continuous_exp.comp_continuousOn ((continuous_ofReal.comp_continuousOn Real.continuousOn_log).mono (fun x hx => ne_of_gt hx) |>.mul continuousOn_const))
  refine ⟨fun x => f s x + f t x, eig s, mul_ne_zero (Gamma_ne_zero_of_re_pos hs) (exp_ne_zero _), (hc s).add (hc t), ?_, not_power hst⟩
  intro x hx
  obtain ⟨hi, hl⟩ := power_eigen s hs hs' x hx
  obtain ⟨hj, hm⟩ := power_eigen t ht ht' x hx
  have hk : kernel (fun u => f s u + f t u) x = fun u => kernel (f s) x u + kernel (f t) x u := by
    funext u
    simp only [kernel, add_mul]
  rw [hk]
  constructor
  · exact fun R hR => (hi R hR).add (hj R hR)
  · have hlim := hl.add hm
    rw [← he] at hlim
    simp only [← mul_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (intervalIntegral.integral_add (hi R hR) (hj R hR)).symm
