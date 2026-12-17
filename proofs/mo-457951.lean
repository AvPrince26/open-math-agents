import OMAStatements.S_mo_457951
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory ProbabilityTheory
namespace OMA.S_mo_457951

lemma norm_lincomb_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (x y : E) :
    ‖a • x + b • y‖ ≤ ‖x‖ + ‖y‖ := by
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul]
  exact add_le_add (by simpa using mul_le_mul_of_nonneg_right ha (norm_nonneg x))
    (by simpa using mul_le_mul_of_nonneg_right hb (norm_nonneg y))

lemma gaussianStein {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (μ : Measure E) [IsGaussian μ] (hc : (∫ x, x ∂μ) = 0)
    (L : E →L[ℝ] ℝ) (g : E → ℝ) (hg : ContDiff ℝ 1 g) (B : ℝ) (hB : 0 ≤ B)
    (hgB : ∀ x, ‖g x‖ ≤ B) (hDB : ∀ x, ‖fderiv ℝ g x‖ ≤ B) :
    (∫ x, L x * g x ∂μ) = ∫ p : E × E, L p.2 * fderiv ℝ g p.1 p.2 ∂(μ.prod μ) := by
  let ν := μ.prod μ
  let A := fun (u : ℝ) (p : E × E) => Real.cos u • p.1 + Real.sin u • p.2
  let C := fun (u : ℝ) (p : E × E) => -Real.sin u • p.1 + Real.cos u • p.2
  let M := fun p : E × E => ‖p.1‖ + ‖p.2‖
  let F := fun u p => g (A u p) * L (C u p)
  let G := fun u p => (fderiv ℝ g (A u p)) (C u p) * L (C u p) - g (A u p) * L (A u p)
  have hi : Integrable (fun x : E => x) μ := IsGaussian.integrable_fun_id
  have hi2 : Integrable (fun x : E => ‖x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp IsGaussian.memLp_two_fun_id
  have hM : Integrable M ν := (hi.norm.comp_fst μ).add (hi.norm.comp_snd μ)
  have hM2 : Integrable (fun p => M p ^ 2) ν := by
    have hm : Continuous M := continuous_fst.norm.add continuous_snd.norm
    have h := ((hi2.comp_fst μ).add (hi2.comp_snd μ)).const_mul (2 : ℝ)
    refine h.mono' (hm.pow 2).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun p => by
      change ‖M p ^ 2‖ ≤ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp [M]
      nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)])
  have hA (u : ℝ) : Continuous (A u) := (continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)
  have hC (u : ℝ) : Continuous (C u) := (continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)
  have hFc (u : ℝ) : Continuous (F u) := (hg.continuous.comp (hA u)).mul (L.continuous.comp (hC u))
  have hGc (u : ℝ) : Continuous (G u) := by
    have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
    exact (((hg'.comp (hA u)).clm_apply (hC u)).mul (L.continuous.comp (hC u))).sub
      ((hg.continuous.comp (hA u)).mul (L.continuous.comp (hA u)))
  have hAc (u : ℝ) (p : E × E) : ‖A u p‖ ≤ M p :=
    norm_lincomb_le _ _ (Real.abs_cos_le_one u) (Real.abs_sin_le_one u) _ _
  have hCc (u : ℝ) (p : E × E) : ‖C u p‖ ≤ M p :=
    norm_lincomb_le _ _ (by simpa only [norm_neg, Real.norm_eq_abs] using Real.abs_sin_le_one u)
      (Real.abs_cos_le_one u) _ _
  have hb (p : E × E) : 0 ≤ M p := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hFa (u : ℝ) (p : E × E) : ‖F u p‖ ≤ B * (‖L‖ * M p) := by
    rw [show F u p = g (A u p) * L (C u p) from rfl, norm_mul]
    exact mul_le_mul (hgB _) ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCc u p) (norm_nonneg _)))
      (norm_nonneg _) hB
  have hGa (u : ℝ) (p : E × E) : ‖G u p‖ ≤ (B * ‖L‖) * M p ^ 2 + (B * ‖L‖) * M p := by
    have h₁ : ‖fderiv ℝ g (A u p) (C u p)‖ ≤ B * M p :=
      ((fderiv ℝ g (A u p)).le_opNorm _).trans (mul_le_mul (hDB _) (hCc u p) (norm_nonneg _) hB)
    have h₂ : ‖L (C u p)‖ ≤ ‖L‖ * M p :=
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCc u p) (norm_nonneg _))
    have h₃ : ‖L (A u p)‖ ≤ ‖L‖ * M p :=
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hAc u p) (norm_nonneg _))
    unfold G
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (B * M p) * (‖L‖ * M p) + B * (‖L‖ * M p) :=
        add_le_add (mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg hB (hb p)))
          (mul_le_mul (hgB _) h₃ (norm_nonneg _) hB)
      _ = _ := by ring
  have hdiff (u : ℝ) (p : E × E) : HasDerivAt (fun v => F v p) (G u p) u := by
    have ha : HasDerivAt (fun v => A v p) (C u p) u :=
      ((Real.hasDerivAt_cos u).smul_const p.1).add ((Real.hasDerivAt_sin u).smul_const p.2)
    have hc' : HasDerivAt (fun v => C v p) (-A u p) u := by
      have he : -A u p = (-Real.cos u) • p.1 + (-Real.sin u) • p.2 := by
        simp [A, neg_add_rev, neg_smul, add_comm]
      rw [he]
      exact ((Real.hasDerivAt_sin u).neg.smul_const p.1).add ((Real.hasDerivAt_cos u).smul_const p.2)
    have hdg := ((hg.differentiable (by norm_num) (A u p)).hasFDerivAt).comp_hasDerivAt u ha
    have hdl := (L.hasFDerivAt (x := C u p)).comp_hasDerivAt u hc'
    have h := hdg.mul hdl
    change HasDerivAt (fun v => F v p)
      (fderiv ℝ g (A u p) (C u p) * L (C u p) + g (A u p) * L (-A u p)) u at h
    simpa only [G, map_neg, mul_neg, sub_eq_add_neg] using h
  have hFi : Integrable (F 0) ν :=
    ((hM.const_mul ‖L‖).const_mul B).mono' (hFc 0).aestronglyMeasurable
      (Filter.Eventually.of_forall (hFa 0))
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (s := Set.univ) (x₀ := (0 : ℝ)) (F := F) (F' := G) Filter.univ_mem
    (Filter.Eventually.of_forall (fun u => (hFc u).aestronglyMeasurable)) hFi
    (hGc 0).aestronglyMeasurable (Filter.Eventually.of_forall (fun p u _ => hGa u p))
    ((hM2.const_mul (B * ‖L‖)).add (hM.const_mul (B * ‖L‖)))
    (Filter.Eventually.of_forall (fun p u _ => hdiff u p)))
  have hconst (u : ℝ) : (∫ p, F u p ∂ν) = ∫ p, g p.1 * L p.2 ∂ν := by
    let K := fun p : E × E => g p.1 * L p.2
    have hK : Continuous K := (hg.continuous.comp continuous_fst).mul (L.continuous.comp continuous_snd)
    have hm := IsGaussian.map_rotation_eq_self (μ := μ) hc u
    have hh := integral_map (μ := ν) (ContinuousLinearMap.rotation (E := E) u).continuous.aemeasurable
      (f := K) hK.aestronglyMeasurable
    rw [show ν.map (ContinuousLinearMap.rotation u) = ν from hm] at hh
    simpa only [ContinuousLinearMap.rotation_apply, K, F, A, C] using hh.symm
  have hz : (∫ p, G 0 p ∂ν) = 0 := by
    have h := hder.2
    simp_rw [hconst] at h
    exact h.unique (hasDerivAt_const _ _)
  have h₁ : Integrable (fun p : E × E => g p.1 * L p.1) ν := by
    refine ((hi.norm.comp_fst μ).const_mul (B * ‖L‖)).mono'
      (((hg.continuous.comp continuous_fst).mul (L.continuous.comp continuous_fst)).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall (fun p => by
      rw [norm_mul]
      exact (mul_le_mul (hgB _) (L.le_opNorm _) (norm_nonneg _) hB).trans_eq (mul_assoc _ _ _).symm)
  have h₂ : G 0 = fun p => fderiv ℝ g p.1 p.2 * L p.2 - g p.1 * L p.1 := by
    funext p
    simp [G, A, C]
  have h₃ : Integrable (fun p : E × E => fderiv ℝ g p.1 p.2 * L p.2) ν := by
    refine (hder.1.add h₁).congr (Filter.Eventually.of_forall (fun p => ?_))
    simp only [Pi.add_apply, h₂, sub_add_cancel]
  rw [h₂, integral_sub h₃ h₁] at hz
  have hh := (sub_eq_zero.mp hz).symm
  have hfst := integral_fun_fst (μ := μ) (ν := μ) (fun x => g x * L x)
  simp [Measure.real] at hfst
  simpa only [mul_comm] using hfst.symm.trans hh

lemma steinKernel (μ : Measure Path) [IsGaussian μ] (hc : (∫ x, x ∂μ) = 0)
    (g : Path → ℝ) (hg : ContDiff ℝ 1 g) (k : Path × unitInterval → ℝ) (hk : Continuous k)
    (B : ℝ) (hB : 0 ≤ B) (hDB : ∀ x, ‖fderiv ℝ g x‖ ≤ B)
    (hkB : ∀ p, ‖k p‖ ≤ B)
    (hdensity : ∀ x h, fderiv ℝ g x h = ∫ s : unitInterval, k (x, s) * h s)
    (t : unitInterval)
    (hstein : (∫ x, x t * g x ∂μ) = ∫ p : Path × Path, p.2 t * fderiv ℝ g p.1 p.2 ∂(μ.prod μ)) :
    (∫ x, x t * g x ∂μ) = ∫ s : unitInterval, covariance (fun x : Path => x t) (fun x : Path => x s) μ * (∫ x, k (x, s) ∂μ) := by
  let ev (s : unitInterval) : Path →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ s
  let w := fun y : Path => y t • y
  let v : Path := ∫ y, w y ∂μ
  have hi : Integrable (fun y : Path => y) μ := IsGaussian.integrable_fun_id
  have hi2 : Integrable (fun y : Path => ‖y‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp IsGaussian.memLp_two_fun_id
  have hwc : Continuous w := (ev t).continuous.smul continuous_id
  have hwn (y : Path) : ‖w y‖ ≤ ‖y‖ ^ 2 := by
    rw [show w y = y t • y from rfl, norm_smul, pow_two]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm y t) (norm_nonneg y)
  have hwi : Integrable w μ := hi2.mono' hwc.aestronglyMeasurable (Filter.Eventually.of_forall hwn)
  have hv (s : unitInterval) : v s = covariance (fun x : Path => x t) (fun x : Path => x s) μ := by
    have he (r : unitInterval) : (∫ x : Path, x r ∂μ) = 0 := by
      change (∫ x : Path, ev r x ∂μ) = 0
      rw [(ev r).integral_comp_comm hi, hc, map_zero]
    unfold covariance
    simp only [he, sub_zero]
    change ev s (∫ y, w y ∂μ) = _
    rw [← (ev s).integral_comp_comm hwi]
    congr 1
  have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hP : Integrable (fun p : Path × Path => p.2 t * fderiv ℝ g p.1 p.2) (μ.prod μ) := by
    refine ((hi2.comp_snd μ).const_mul B).mono'
      (((ev t).continuous.comp continuous_snd).mul ((hg'.comp continuous_fst).clm_apply continuous_snd)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun p => by
      rw [norm_mul]
      calc
        _ ≤ ‖p.2‖ * (B * ‖p.2‖) := mul_le_mul (ContinuousMap.norm_coe_le_norm _ _)
          (((fderiv ℝ g p.1).le_opNorm p.2).trans (mul_le_mul_of_nonneg_right (hDB _) (norm_nonneg _)))
          (norm_nonneg _) (norm_nonneg _)
        _ = _ := by change _ = B * ‖p.2‖ ^ 2; ring)
  have hinner (x : Path) : (∫ y : Path, y t * fderiv ℝ g x y ∂μ) = fderiv ℝ g x v := by
    rw [show v = ∫ y, w y ∂μ from rfl, ← (fderiv ℝ g x).integral_comp_comm hwi]
    congr 1
    funext y
    simp [w, map_smul, smul_eq_mul]
  have hQ : Integrable (Function.uncurry (fun (x : Path) (s : unitInterval) => k (x, s) * v s)) (μ.prod volume) := by
    have hm : Continuous (Function.uncurry (fun (x : Path) (s : unitInterval) => k (x, s) * v s)) :=
      hk.mul (v.continuous.comp continuous_snd)
    refine (integrable_const (B * ‖v‖)).mono' hm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun p => by
      change ‖k p * v p.2‖ ≤ B * ‖v‖
      rw [norm_mul]
      exact mul_le_mul (hkB _) (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) hB)
  rw [hstein, integral_prod _ hP]
  simp_rw [hinner, hdensity]
  rw [integral_integral_swap hQ]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun s => by
    dsimp only
    rw [integral_mul_const, hv, mul_comm])

end OMA.S_mo_457951

theorem OMA.solution : type_of% @OMA.S_mo_457951.main := by
  intro μ hμ hc g hg k hk B hB hgB hDB hkB hdensity t
  exact OMA.S_mo_457951.steinKernel μ hc g hg k hk B hB hDB hkB hdensity t
    (OMA.S_mo_457951.gaussianStein μ hc (ContinuousMap.evalCLM ℝ t) g hg B hB hgB hDB)