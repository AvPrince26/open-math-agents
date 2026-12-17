import OMAStatements.S_mo_383425
import Mathlib

open OMA.S_mo_383425 MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.Restricted

abbrev X := EuclideanSpace ℂ (Fin 2)
def D : Set X := Metric.ball 0 1
noncomputable def rho (x : X) : ℝ := ‖x‖ ^ 2 - 1

lemma fdr (x : X) : fderiv ℝ rho x = (2 : ℝ) • innerSL ℝ x := by
  unfold rho
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (1 : ℝ)
  convert h.fderiv using 1 <;> simp [two_smul]

lemma fdr2 (x : X) : fderiv ℝ (fderiv ℝ rho) x = (2 : ℝ) • (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ) := by
  let L : X →L[ℝ] X →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ
  have he : fderiv ℝ rho = L := by
    funext y
    rw [fdr]
    rfl
  rw [he]
  exact L.fderiv

lemma hess (x w : X) : iteratedFDeriv ℝ 2 rho x ![w,w] = 2 * ‖w‖ ^ 2 := by
  rw [iteratedFDeriv_two_apply, fdr2]
  change (2 : ℝ) * inner ℝ w w = _
  rw [real_inner_self_eq_norm_sq]

lemma domain : IsStrictlyPseudoconvexDomain D := by
  refine ⟨Metric.isOpen_ball, (convex_ball (0 : X) 1).isConnected (Metric.nonempty_ball.mpr zero_lt_one),
    Metric.isBounded_ball, rho, (ContDiff.norm_sq ℝ contDiff_id).sub contDiff_const, ?_, ?_, ?_⟩
  · ext x
    simp only [D, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq, rho]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  · intro z hz hn
    have hs := Metric.frontier_ball_subset_sphere hz
    have hz' : ‖z‖ = 1 := by simpa [dist_zero_right] using hs
    have h := congrArg (fun A : X →L[ℝ] ℝ => A z) hn
    rw [fdr] at h
    change (2 : ℝ) * inner ℝ z z = 0 at h
    rw [real_inner_self_eq_norm_sq, hz'] at h
    norm_num at h
  · intro z _ w hw _ _
    rw [hess, hess]
    positivity

lemma logMean {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ f (Metric.closedBall 0 1)) :
    Real.posLog ‖f 0‖ ≤ Real.circleAverage (fun t => Real.posLog ‖f t‖) 0 1 := by
  have hp : 0 ≤ Real.circleAverage (fun t => Real.posLog ‖f t‖) 0 1 :=
    Real.circleAverage_nonneg_of_nonneg fun _ _ => Real.posLog_nonneg
  by_cases h : f 0 = 0
  · simpa [h] using hp
  change max 0 (Real.log ‖f 0‖) ≤ _
  refine max_le hp ?_
  have hm : AnalyticOnNhd ℂ f (Metric.closedBall 0 |(1 : ℝ)|) := by simpa using ha
  have hi := (hm.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hc : CircleIntegrable (fun t => Real.posLog ‖f t‖) 0 1 := by
    apply ContinuousOn.circleIntegrable (by norm_num)
    exact Real.continuous_posLog.comp_continuousOn (ha.mono Metric.sphere_subset_closedBall).continuousOn.norm
  refine le_trans ?_ (Real.circleAverage_mono hi hc fun t _ => le_max_right _ _)
  rw [hm.circleAverage_log_norm one_ne_zero h]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro t
  by_cases ht : t ∈ Metric.closedBall (0 : ℂ) |(1 : ℝ)|
  · apply mul_nonneg
    · exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hm t
    · have ht' : ‖(0 : ℂ) - t‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using ht
      by_cases hz : t = 0
      · simp [hz]
      simpa using Real.log_nonneg ((one_le_inv₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz)))).mpr ht')
  · rw [MeromorphicOn.divisor_def, if_neg (fun h' => ht h'.2)]
    simp

lemma period_pos : 0 < 2 * Real.pi := by positivity

lemma sub_le (a b : ℝ≥0∞) : (a : EReal) - (b : EReal) ≤ (a : EReal) := by
  have hb : (0 : EReal) ≤ (b : EReal) := by exact_mod_cast (show 0 ≤ b from bot_le)
  have hn : -(b : EReal) ≤ 0 := by simpa only [neg_zero] using (EReal.neg_le_neg_iff.mpr hb)
  calc
    _ ≤ (a : EReal) + 0 := by change (a : EReal) + -(b : EReal) ≤ _; gcongr
    _ = _ := add_zero _

lemma cm_upper {f : ℝ → EReal} {g : ℝ → ℝ≥0∞}
    (hg : ∀ θ, (max (f θ) 0).toENNReal ≤ g θ) :
    circleMean f ≤ ((∫⁻ θ in Ioc 0 (2 * Real.pi), g θ) / ENNReal.ofReal (2 * Real.pi) : ℝ≥0∞) := by
  unfold circleMean
  refine (sub_le _ _).trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_)
  gcongr with θ
  exact hg θ

lemma cm_eq {g : ℂ → ℝ} (hi : CircleIntegrable g 0 1) (hn : ∀ t, 0 ≤ g t) :
    circleMean (fun θ => (g (Complex.exp ((θ : ℂ) * Complex.I)) : EReal)) =
    ((Real.circleAverage g 0 1 : ℝ) : EReal) := by
  have he (θ : ℝ) : circleMap 0 1 θ = Complex.exp ((θ : ℂ) * Complex.I) := by simp [circleMap]
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le period_pos.le]
  simp only [smul_eq_mul]
  have hi' : IntegrableOn (fun θ => g (circleMap 0 1 θ)) (Ioc 0 (2 * Real.pi)) := hi.1
  have hI : 0 ≤ ∫ θ in Ioc 0 (2 * Real.pi), g (circleMap 0 1 θ) := integral_nonneg fun _ => hn _
  have hE : ENNReal.ofReal (∫ θ in Ioc 0 (2 * Real.pi), g (circleMap 0 1 θ)) =
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (g (circleMap 0 1 θ)) :=
    ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun _ => hn _)
  have h1 (θ : ℝ) : (max (g (circleMap 0 1 θ) : EReal) 0).toENNReal = ENNReal.ofReal (g (circleMap 0 1 θ)) := by
    rw [max_eq_left (EReal.coe_nonneg.mpr (hn _))]
    simp
  have h2 (θ : ℝ) : (max (-(g (circleMap 0 1 θ) : EReal)) 0).toENNReal = 0 := by
    have ht := EReal.neg_le_neg_iff.mpr (EReal.coe_nonneg.mpr (hn (circleMap 0 1 θ)))
    rw [max_eq_right (by simpa only [neg_zero] using ht)]
    simp
  simp only [circleMean, ← he, h1, h2, lintegral_zero, ENNReal.zero_div, EReal.coe_ennreal_zero, sub_zero, ← hE, ← ENNReal.ofReal_div_of_pos period_pos, EReal.coe_ennreal_ofReal]
  rw [max_eq_left (div_nonneg hI period_pos.le), div_eq_inv_mul]

noncomputable def hol (e : ℝ) (z : ℂ) : ℂ := 2 / (1 + (e : ℂ) - z) - 1
noncomputable def W (e : ℝ) (z : ℂ) : ℝ := (hol e z).re
noncomputable def A (z : ℂ) : ℝ := 2 / ‖1 - z‖ ^ 2
noncomputable def obst (x : X) : ℝ := W 0 (x 0) + Real.posLog (‖x 1‖ * Real.exp (A (x 0)))
noncomputable def F (e : ℝ) (x : X) : ℂ := x 1 * Complex.exp (hol e (x 0) / (e : ℂ))
noncomputable def compU (e : ℝ) (x : X) : ℝ := e * Real.posLog ‖F e x‖

lemma coord_lt {x : X} (hx : x ∈ D) (i : Fin 2) : ‖x i‖ < 1 :=
  (PiLp.norm_apply_le x i).trans_lt (by simpa [D] using hx)

lemma den_ne {e : ℝ} {z : ℂ} (he : 0 ≤ e) (hz : ‖z‖ < 1) : 1 + (e : ℂ) - z ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp at hh
  linarith [Complex.re_le_norm z]

lemma Wform {z : ℂ} (hz : z ≠ 1) : W 0 z = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  have hn : ‖1 - z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.symm))
  have hd : ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    simp [Complex.normSq_eq_norm_sq]
    ring
  have hf : W 0 z = (2 * (1 - z.re)) / ‖1 - z‖ ^ 2 - 1 := by
    simp [W, hol, Complex.div_re, Complex.normSq_eq_norm_sq]
  rw [hf, sub_eq_iff_eq_add, div_add_one hn]
  congr 1
  linarith

lemma Wpos {z : ℂ} (hz : ‖z‖ < 1) : 0 ≤ W 0 z := by
  have hn : z ≠ 1 := by intro hh; simp [hh] at hz
  rw [Wform hn]
  exact div_nonneg (by nlinarith [norm_nonneg z]) (by positivity)

lemma den_bound {e : ℝ} {z : ℂ} (he : 0 ≤ e) (hz : ‖z‖ < 1) : ‖1 - z‖ ≤ ‖1 + (e : ℂ) - z‖ := by
  rw [← abs_of_nonneg (norm_nonneg (1 - z)), ← abs_of_nonneg (norm_nonneg (1 + (e : ℂ) - z)), ← sq_le_sq]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
  nlinarith [mul_nonneg he (show 0 ≤ 1 - z.re by linarith [Complex.re_le_norm z])]

lemma Wbound {e : ℝ} {z : ℂ} (he : 0 ≤ e) (hz : ‖z‖ < 1) : W e z ≤ W 0 z + e * A z := by
  have h0 : 1 - z ≠ 0 := by simpa using den_ne (e := 0) (by norm_num) hz
  have hn := den_ne he hz
  have hrewrite : hol e z - hol 0 z = -(2 * (e : ℂ)) / ((1 - z) * (1 + (e : ℂ) - z)) := by
    simp only [hol, Complex.ofReal_zero, add_zero]
    field_simp
    ring
  have h0p := norm_pos_iff.mpr h0
  have h := Complex.re_le_norm (hol e z - hol 0 z)
  rw [hrewrite, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he] at h
  norm_num at h
  have hd := den_bound he hz
  have hd' : ‖1 - z‖ ^ 2 ≤ ‖1 - z‖ * ‖1 + (e : ℂ) - z‖ := by nlinarith [mul_le_mul_of_nonneg_left hd h0p.le]
  have hl := div_le_div_of_nonneg_left (show 0 ≤ 2 * e by positivity) (by positivity : 0 < ‖1 - z‖ ^ 2) hd'
  rw [← hrewrite, Complex.sub_re] at h
  change W e z - W 0 z ≤ _ at h
  linarith [h.trans hl, show e * A z = 2 * e / ‖1 - z‖ ^ 2 by unfold A; ring]

lemma normF {e : ℝ} {x : X} : ‖F e x‖ = ‖x 1‖ * Real.exp (W e (x 0) / e) := by
  simp [F, W, Complex.norm_exp, Complex.div_ofReal_re]

lemma formU {e : ℝ} (he : 0 < e) {x : X} (hw : x 1 ≠ 0) :
    compU e x = max 0 (W e (x 0) + e * Real.log ‖x 1‖) := by
  rw [compU, normF]
  change e * max 0 (Real.log (‖x 1‖ * Real.exp (W e (x 0) / e))) = _
  rw [Real.log_mul (norm_ne_zero_iff.mpr hw) (Real.exp_ne_zero _), Real.log_exp, mul_max_of_nonneg _ _ he.le, mul_zero, mul_add, mul_div_cancel₀ _ he.ne']
  rw [add_comm]

lemma obstCont : ContinuousOn obst D := by
  have p (i : Fin 2) : Continuous (fun x : X => x i) := by fun_prop
  have hh : ContinuousOn (fun x : X => hol 0 (x 0)) D := by
    apply ContinuousOn.sub _ continuousOn_const
    apply continuousOn_const.div (continuousOn_const.sub (p 0).continuousOn)
    exact fun x hx => den_ne (by norm_num) (coord_lt hx 0)
  have hc : ContinuousOn (fun x : X => W 0 (x 0)) D := Complex.continuous_re.comp_continuousOn hh
  apply hc.add
  apply Real.continuous_posLog.comp_continuousOn
  apply (p 1).norm.continuousOn.mul
  apply Real.continuous_exp.comp_continuousOn
  apply continuousOn_const.div ((continuousOn_const.sub (p 0).continuousOn).norm.pow 2)
  intro x hx
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (by simpa using den_ne (e := 0) (by norm_num) (coord_lt hx 0)))

lemma psh {e : ℝ} (he : 0 < e) : IsPSH D (fun x => (compU e x : EReal)) := by
  refine ⟨fun _ _ => EReal.coe_ne_top _, ?_, ?_⟩
  · have p (i : Fin 2) : Continuous (fun x : X => x i) := by fun_prop
    have hh : ContinuousOn (fun x : X => hol e (x 0)) D := by
      apply ContinuousOn.sub _ continuousOn_const
      apply continuousOn_const.div (continuousOn_const.sub (p 0).continuousOn)
      exact fun x hx => den_ne he.le (coord_lt hx 0)
    have hf : ContinuousOn (F e) D := (p 1).continuousOn.mul (Complex.continuous_exp.comp_continuousOn (hh.div_const _))
    exact (continuous_coe_real_ereal.comp_continuousOn (continuousOn_const.mul (Real.continuous_posLog.comp_continuousOn hf.norm))).upperSemicontinuousOn
  · intro x _ w hw
    let f (t : ℂ) := F e (x + t • w)
    have ha : AnalyticOnNhd ℂ f (Metric.closedBall 0 1) := by
      intro t ht
      have ht' : ‖t‖ ≤ 1 := by simpa using ht
      have hz : 1 + (e : ℂ) - (x + t • w) 0 ≠ 0 := den_ne he.le (coord_lt (hw t ht') 0)
      have hp (i : Fin 2) : AnalyticAt ℂ (fun s : ℂ => (x + s • w) i) t := by
        change AnalyticAt ℂ (fun s : ℂ => x i + s * w i) t
        fun_prop
      exact (hp 1).mul ((((analyticAt_const.div (analyticAt_const.sub (hp 0)) hz).sub analyticAt_const).div_const).cexp)
    let g (t : ℂ) := e * Real.posLog ‖f t‖
    have hg : ContinuousOn g (Metric.sphere 0 1) :=
      continuousOn_const.mul (Real.continuous_posLog.comp_continuousOn (ha.mono Metric.sphere_subset_closedBall).continuousOn.norm)
    change (compU e x : EReal) ≤ circleMean (fun θ => (g (Complex.exp ((θ : ℂ) * Complex.I)) : EReal))
    rw [cm_eq (hg.circleIntegrable (by norm_num)) (fun _ => mul_nonneg he.le Real.posLog_nonneg), EReal.coe_le_coe_iff]
    have hh := mul_le_mul_of_nonneg_left (logMean ha) he.le
    have heq : g 0 = compU e x := by simp [g, f, compU]
    rw [← heq]
    simpa [g, ← smul_eq_mul, Real.circleAverage_fun_smul] using hh

lemma compObst {e : ℝ} (he : 0 < e) (he' : e ≤ 1) {x : X} (hx : x ∈ D) : compU e x ≤ obst x := by
  have hz := coord_lt hx 0
  have ho : 0 ≤ obst x := add_nonneg (Wpos hz) Real.posLog_nonneg
  by_cases hw : x 1 = 0
  · simpa [compU, F, hw] using ho
  rw [formU he hw, max_le_iff]
  refine ⟨ho, ?_⟩
  have h := Wbound he.le hz
  unfold obst
  change _ ≤ W 0 (x 0) + max 0 (Real.log (‖x 1‖ * Real.exp (A (x 0))))
  rw [Real.log_mul (norm_ne_zero_iff.mpr hw) (Real.exp_ne_zero _), Real.log_exp]
  have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (Real.log ‖x 1‖ + A (x 0))) he.le
  have h2 := mul_le_mul_of_nonneg_right he' (le_max_left 0 (Real.log ‖x 1‖ + A (x 0)))
  linarith

lemma compBound {e : ℝ} (he : 0 < e) {x : X} (hx : x ∈ D) : compU e x ≤ 2 / e := by
  have hp : 0 ≤ 2 / e := by positivity
  by_cases hw : x 1 = 0
  · simpa [compU, F, hw] using hp
  rw [formU he hw, max_le_iff]
  refine ⟨hp, ?_⟩
  have hlog := Real.log_nonpos (norm_nonneg (x 1)) (coord_lt hx 1).le
  let d : ℂ := 1 + (e : ℂ) - x 0
  have hd : e ≤ ‖d‖ := by
    have h := Complex.re_le_norm d
    simp only [d, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re] at h
    linarith [Complex.re_le_norm (x 0), coord_lt hx 0]
  have hh := Complex.re_le_norm (2 / d)
  rw [norm_div] at hh
  norm_num at hh
  have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) he hd
  change (2 / d).re - 1 + e * Real.log ‖x 1‖ ≤ 2 / e
  linarith [hh.trans h, mul_nonpos_of_nonneg_of_nonpos he.le hlog]

noncomputable def small (n : ℕ) : ℝ := (↑n + 2)⁻¹
lemma small_pos (n : ℕ) : 0 < small n := by unfold small; positivity
lemma small_lt (n : ℕ) : small n < 1 := by
  unfold small
  apply inv_lt_one_of_one_lt₀
  linarith [Nat.cast_nonneg (α := ℝ) n]
lemma small_lim : Tendsto small atTop (𝓝 0) := by
  unfold small
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma ae_exp : ∀ᵐ θ : ℝ ∂(volume.restrict (Ioc 0 (2 * Real.pi))),
    Complex.exp ((θ : ℂ) * Complex.I) ≠ 1 := by
  have h : ∀ᵐ θ : ℝ ∂volume, θ ∉ Set.range (fun k : ℤ => (k : ℝ) * (2 * Real.pi)) :=
    (Set.countable_range _).ae_notMem volume
  filter_upwards [ae_restrict_of_ae h] with θ hθ he
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he
  apply hθ
  refine ⟨k, ?_⟩
  simpa [Complex.mul_im, Complex.mul_re] using (congrArg Complex.im hk).symm

noncomputable def radial (n : ℕ) (θ : ℝ) : ℂ := ((1 - small n : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

lemma radnorm (n : ℕ) (θ : ℝ) : ‖radial n θ‖ < 1 := by
  rw [radial, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (small_lt n).le)]
  simp [Complex.norm_exp, Complex.mul_re, small_pos]

lemma integ_lim (M : ℝ) :
    Tendsto (fun n => ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (min M (W 0 (radial n θ)))) atTop (𝓝 0) := by
  have hp : ∫⁻ _ : ℝ in Ioc 0 (2 * Real.pi), (0 : ℝ≥0∞) = 0 := lintegral_zero
  rw [← hp]
  apply tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal M)
  · intro n
    unfold W hol radial
    fun_prop
  · intro n
    exact Eventually.of_forall fun θ => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · simp only [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_lt_top _ _).ne
  · filter_upwards [ae_exp] with θ hθ
    let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hn : ‖z‖ = 1 := by simp [z, Complex.norm_exp, Complex.mul_re]
    have hr : Tendsto (fun n => radial n θ) atTop (𝓝 z) := by
      have h1 : Tendsto (fun n => (1 : ℝ) - small n) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub small_lim
      simpa [radial, z] using (Complex.continuous_ofReal.tendsto _ |>.comp h1).mul (tendsto_const_nhds (x := z))
    have hw : ContinuousAt (W 0) z := by
      unfold W hol
      have hh : (1 : ℂ) + (↑(0 : ℝ) : ℂ) - z ≠ 0 := by simpa using sub_ne_zero.mpr hθ.symm
      exact Complex.continuous_re.continuousAt.comp ((continuousAt_const.div (continuousAt_const.sub continuousAt_id) hh).sub continuousAt_const)
    have hW : W 0 z = 0 := by rw [Wform (show z ≠ 1 from hθ), hn]; norm_num
    have hc : Continuous (fun a : ℝ => min M a) := continuous_const.min continuous_id
    have hh := (hc.tendsto (W 0 z)).comp (hw.tendsto.comp hr)
    have hz0 : ENNReal.ofReal (min M 0) = 0 := ENNReal.ofReal_eq_zero.mpr (min_le_right _ _)
    simpa only [Function.comp_def, hW, hz0] using (ENNReal.continuous_ofReal.tendsto _).comp hh

noncomputable def line (i : Fin 2) (z : ℂ) : X := EuclideanSpace.single i z
lemma lnorm (i : Fin 2) (z : ℂ) : ‖line i z‖ = ‖z‖ := by simp [line]
lemma lzero (i : Fin 2) : line i 0 = 0 := by simp [line]
lemma lsmul (i : Fin 2) (t z : ℂ) : t • line i z = line i (t*z) := by
  ext j
  by_cases h : i = j <;> simp [line, h]
lemma lap (i j : Fin 2) (z : ℂ) : line i z j = if i = j then z else 0 := by simp [line, eq_comm]
lemma lcont (i : Fin 2) : Continuous (line i) := by
  have hi : Isometry (line i) := by
    intro a b
    exact PiLp.edist_single_same _ _ _ _ _
  exact hi.continuous
lemma lmem (i : Fin 2) {z : ℂ} (hz : ‖z‖ < 1) : line i z ∈ D := by simpa [D, lnorm] using hz
lemma zeroD : (0 : X) ∈ D := by simp [D]

lemma ew (x : EReal) (a : ℝ) (h : x ≤ (a : EReal)) (ha : 0 ≤ a) : (max x 0).toENNReal ≤ ENNReal.ofReal a := by
  have h' : max x 0 ≤ (a : EReal) := max_le h (EReal.coe_nonneg.mpr ha)
  simpa using EReal.toENNReal_le_toENNReal h'

noncomputable def env : X → EReal := V D (fun x => (obst x : EReal))

lemma env_zero : env 0 ≤ 0 := by
  apply sSup_le
  rintro _ ⟨u, hu, hle, ⟨M, hM⟩, rfl⟩
  let B := max M 0
  let g (n : ℕ) (θ : ℝ) := ENNReal.ofReal (min B (W 0 (radial n θ)))
  have hlim : Tendsto (fun n => ((∫⁻ θ in Ioc 0 (2 * Real.pi), g n θ) / ENNReal.ofReal (2 * Real.pi) : ℝ≥0∞)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.div_const (integ_lim B) (b := ENNReal.ofReal (2 * Real.pi))
      (Or.inr (ne_of_gt (ENNReal.ofReal_pos.mpr period_pos)))
    simpa [g] using h
  have hu0 (n : ℕ) : u 0 ≤ ((∫⁻ θ in Ioc 0 (2 * Real.pi), g n θ) / ENNReal.ofReal (2 * Real.pi) : ℝ≥0∞) := by
    let v := line 0 ((1 - small n : ℝ) : ℂ)
    have hv (t : ℂ) (ht : ‖t‖ ≤ 1) : 0 + t • v ∈ D := by
      rw [zero_add, lsmul]
      apply lmem
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (small_lt n).le)]
      calc
        _ ≤ 1 * (1 - small n) := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (small_lt n).le)
        _ < 1 := by linarith [small_pos n]
    refine (hu.2.2 0 zeroD v hv).trans (cm_upper ?_)
    intro θ
    have heq : (0 : X) + Complex.exp ((θ : ℂ) * Complex.I) • v = line 0 (radial n θ) := by
      simp only [zero_add, v, lsmul, radial, mul_comm]
    rw [heq]
    have hy := lmem 0 (radnorm n θ)
    have hφ : obst (line 0 (radial n θ)) = W 0 (radial n θ) := by simp [obst, lap]
    change (max (u (line 0 (radial n θ))) 0).toENNReal ≤ ENNReal.ofReal (min B (W 0 (radial n θ)))
    apply ew
    · rcases le_total B (W 0 (radial n θ)) with hb | hb
      · rw [min_eq_left hb]
        exact (hM _ hy).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
      · rw [min_eq_right hb]
        simpa [hφ] using hle _ hy
    · exact le_min (le_max_right _ _) (Wpos (radnorm n θ))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa only [Function.comp_def, EReal.coe_ennreal_zero] using (continuous_coe_ennreal_ereal.tendsto 0).comp hlim) hu0

lemma env_line {z : ℂ} (hz' : z ≠ 0) : (1 : EReal) ≤ env (line 1 z) := by
  let x := line 1 z
  have hw : x 1 ≠ 0 := by simpa [x, lap] using hz'
  have hx0 : x 0 = 0 := by simp [x, lap]
  have hh : ContinuousAt (fun e : ℝ => W e 0 + e * Real.log ‖x 1‖) 0 := by
    apply ContinuousAt.add _ (continuous_id.mul continuous_const).continuousAt
    unfold W hol
    apply Complex.continuous_re.continuousAt.comp
    apply ContinuousAt.sub _ continuousAt_const
    apply continuousAt_const.div _ (by norm_num)
    fun_prop
  have hlim : Tendsto (fun n => (compU (small n) x : EReal)) atTop (𝓝 (1 : EReal)) := by
    have hh0 : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0 := continuousAt_const
    have h' := (Tendsto.max hh0.tendsto hh.tendsto).comp small_lim
    have h1 : W 0 0 = 1 := by norm_num [W, hol, Complex.div_re, Complex.normSq_apply]
    have ht : Tendsto (fun n => max 0 (W (small n) 0 + small n * Real.log ‖x 1‖)) atTop (𝓝 (1 : ℝ)) := by
      simpa [Function.comp_def, h1] using h'
    refine ((continuous_coe_real_ereal.tendsto (1 : ℝ)).comp ht).congr fun n => ?_
    change (↑(max 0 (W (small n) 0 + small n * Real.log ‖x 1‖)) : EReal) = ↑(compU (small n) x)
    rw [formU (small_pos n) hw, hx0]
  refine le_of_tendsto_of_tendsto' hlim tendsto_const_nhds fun n => ?_
  apply le_sSup
  refine ⟨fun y => (compU (small n) y : EReal), psh (small_pos n), ?_, ?_, rfl⟩
  · exact fun y hy => EReal.coe_le_coe_iff.mpr (compObst (small_pos n) (small_lt n).le hy)
  · exact ⟨2 / small n, fun y hy => EReal.coe_le_coe_iff.mpr (compBound (small_pos n) hy)⟩

end OMA.Restricted

open OMA.Restricted

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383425.main) := by
  intro h
  have husc : UpperSemicontinuousOn env D := h 2 D _ domain
    (continuous_coe_real_ereal.comp_continuousOn obstCont).upperSemicontinuousOn
  have hev := husc 0 zeroD 1 (env_zero.trans_lt (by norm_num))
  have ht : Tendsto (fun n : ℕ => line 1 ((small n : ℝ) : ℂ)) atTop (𝓝[D] (0 : X)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => lmem 1 ?_⟩
    · simpa only [Function.comp_def, Complex.ofReal_zero, lzero] using
        ((lcont 1).tendsto (0 : ℂ)).comp ((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp small_lim)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (small_pos n).le]
      exact small_lt n
  obtain ⟨n, hn⟩ := (ht.eventually hev).exists
  exact (not_lt_of_ge (env_line (by exact_mod_cast (small_pos n).ne'))) hn
