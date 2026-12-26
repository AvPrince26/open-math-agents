import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The Mellin bounds are adapted from the companion proof for large-height zero counting.

namespace OMA.FiroozbakhtFiniteRHLow

open Real Complex MeasureTheory Set

private noncomputable def xi (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1


private lemma xi_eq_mul_zeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hre : 0 < s.re) :
    xi s = s * (s - 1) * Complex.Gammaℝ s * riemannZeta s := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hcrz : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero hs0]
    exact (div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hre)).symm
  have h0 : completedRiemannZeta₀ s = completedRiemannZeta s + 1 / s + 1 / (1 - s) := by
    have := completedRiemannZeta_eq s
    linear_combination -this
  unfold xi
  rw [h0, hcrz]
  field_simp [hs0, h1s]
  ring

private lemma f_modif_nonneg_real {x : ℝ} (hx : 0 < x) :
    let P := HurwitzZeta.hurwitzEvenFEPair 0
    (P.f_modif x).im = 0 ∧ 0 ≤ (P.f_modif x).re := by
  intro P
  have hgt1 : ∀ y : ℝ, 1 < y → (P.f_modif y).im = 0 ∧ 0 ≤ (P.f_modif y).re := by
    intro y hy
    have hnot : y ∉ Set.Ioo (0 : ℝ) 1 := Set.notMem_Ioo_of_ge hy.le
    have hmem : y ∈ Set.Ioi (1 : ℝ) := hy
    have hval : P.f_modif y = ((HurwitzZeta.evenKernel 0 y - 1 : ℝ) : ℂ) := by
      simp [P, WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, hmem, hnot]
    rw [hval, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    have hsum := HurwitzZeta.hasSum_int_evenKernel₀ (0 : ℝ) (by linarith : 0 < y)
    have hzero : ((0 : ℝ) : UnitAddCircle) = 0 := rfl
    simp only [hzero, ↓reduceIte] at hsum
    exact hsum.nonneg fun n => by split_ifs <;> positivity
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · have hinv_gt1 : 1 < 1 / x := (one_lt_div hx).mpr hx1
    have hfe := P.hf_modif_FE (1 / x) (by positivity)
    rw [one_div_one_div] at hfe
    have hsym : P.g_modif (1 / x) = P.f_modif (1 / x) := by
      change P.symm.f_modif (1 / x) = P.f_modif (1 / x)
      rw [show P.symm = P from HurwitzZeta.hurwitzEvenFEPair_zero_symm]
    rw [hsym] at hfe
    have hk : P.k = 1 / 2 := rfl
    have heps : P.ε = 1 := rfl
    rw [hk, heps, one_mul, smul_eq_mul] at hfe
    obtain ⟨him, hre⟩ := hgt1 (1 / x) hinv_gt1
    rw [hfe, Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, him]
    exact ⟨by ring, by nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 1 / x) (1 / 2 : ℝ)]⟩
  · have h1 : P.f_modif 1 = 0 := by
      simp [WeakFEPair.f_modif]
    simp [h1]
  · exact hgt1 x hx1

private lemma norm_completedRiemannZeta₀_le_re (s : ℂ) :
    ‖completedRiemannZeta₀ s‖ ≤ (completedRiemannZeta₀ (s.re : ℂ)).re := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  have hdef : ∀ z : ℂ, completedRiemannZeta₀ z = (mellin P.f_modif (z / 2)) / 2 := fun _ => rfl
  rw [hdef s, hdef (s.re : ℂ)]
  have hdiv : ((mellin P.f_modif ((s.re : ℂ) / 2)) / 2).re =
      (mellin P.f_modif ((s.re : ℂ) / 2)).re / 2 := by
    simp
  rw [norm_div, Complex.norm_ofNat, hdiv]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hint_re : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (((s.re : ℂ) / 2) - 1) • P.f_modif x)
      (Set.Ioi 0) volume := (P.isStrongFEPair_toStrongFEPair.hasMellin _).1
  have hle1 : ‖mellin P.f_modif (s / 2)‖ ≤
      ∫ x in Set.Ioi (0 : ℝ), ‖(x : ℂ) ^ (s / 2 - 1) • P.f_modif x‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have heq : (∫ x in Set.Ioi (0 : ℝ), ‖(x : ℂ) ^ (s / 2 - 1) • P.f_modif x‖) =
      (mellin P.f_modif ((s.re : ℂ) / 2)).re := by
    rw [mellin, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_re]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    obtain ⟨him, hre⟩ := f_modif_nonneg_real hx
    have hcpow_norm : ‖(x : ℂ) ^ (s / 2 - 1)‖ = x ^ (s.re / 2 - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp
    have hf_norm : ‖P.f_modif x‖ = (P.f_modif x).re := by
      have him' : (P.f_modif x).im = 0 := him
      have hre' : 0 ≤ (P.f_modif x).re := hre
      have hreal : P.f_modif x = ((P.f_modif x).re : ℂ) := by
        apply Complex.ext
        · simp
        · simpa using him'
      conv_lhs => rw [hreal]
      rw [Complex.norm_real, Real.norm_of_nonneg hre']
    have hcpow_real : ((x : ℂ) ^ (((s.re : ℂ) / 2) - 1)) = ((x ^ (s.re / 2 - 1) : ℝ) : ℂ) := by
      rw [show ((s.re : ℂ) / 2 - 1) = ((s.re / 2 - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hx.le]
    rw [norm_smul, hcpow_norm, hf_norm, Complex.reCLM_apply, smul_eq_mul, hcpow_real,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact hle1.trans_eq heq

private lemma completedRiemannZeta₀_two_re_le :
    (completedRiemannZeta₀ (2 : ℂ)).re ≤ 1 / 42 := by
  have hcrz : completedRiemannZeta 2 = (Real.pi : ℂ) / 6 := by
    have h2 : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two
    have hg : Complex.Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
      rw [Complex.Gammaℝ_def, show (-(2 : ℂ) / 2) = -1 by ring,
        show ((2 : ℂ) / 2) = 1 by ring, Complex.Gamma_one, mul_one, Complex.cpow_neg_one]
    have hne : Complex.Gammaℝ 2 ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
    have hmul : completedRiemannZeta 2 = riemannZeta 2 * Complex.Gammaℝ 2 := by
      rw [riemannZeta_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
      exact (div_mul_cancel₀ _ hne).symm
    rw [hmul, h2, hg]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  have h0 : completedRiemannZeta₀ 2 = completedRiemannZeta 2 + 1 / 2 + 1 / (1 - 2) := by
    have := completedRiemannZeta_eq (2 : ℂ)
    linear_combination -this
  rw [h0, hcrz]
  norm_num
  linarith [Real.pi_lt_d4]

private lemma completedRiemannZeta₀_re_le_two_of_mem {σ : ℝ} (hlo : -1 ≤ σ) (hhi : σ ≤ 2) :
    (completedRiemannZeta₀ (σ : ℂ)).re ≤ 1 / 21 := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  have hint : ∀ r : ℝ, IntegrableOn (fun x : ℝ => x ^ (r / 2 - 1) * (P.f_modif x).re)
      (Set.Ioi 0) volume := by
    intro r
    have h1 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (((r : ℂ) / 2) - 1) • P.f_modif x)
        (Set.Ioi 0) volume := (P.isStrongFEPair_toStrongFEPair.hasMellin _).1
    have h2 : IntegrableOn (fun x : ℝ => Complex.reCLM ((x : ℂ) ^ (((r : ℂ) / 2) - 1) • P.f_modif x))
        (Set.Ioi 0) volume := Complex.reCLM.integrable_comp h1
    refine h2.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx_pos : 0 < x := hx
    have hcpow : ((x : ℂ) ^ (((r : ℂ) / 2) - 1)) = ((x ^ (r / 2 - 1) : ℝ) : ℂ) := by
      rw [show ((r : ℂ) / 2 - 1) = ((r / 2 - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hx_pos.le]
    simp [Complex.reCLM_apply, smul_eq_mul, hcpow]
  have hre_eq : ∀ r : ℝ, (completedRiemannZeta₀ (r : ℂ)).re =
      (∫ x in Set.Ioi (0 : ℝ), x ^ (r / 2 - 1) * (P.f_modif x).re) / 2 := by
    intro r
    have h1 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (((r : ℂ) / 2) - 1) • P.f_modif x)
        (Set.Ioi 0) volume := (P.isStrongFEPair_toStrongFEPair.hasMellin _).1
    change ((mellin P.f_modif ((r : ℂ) / 2)) / 2).re = _
    rw [show ((mellin P.f_modif ((r : ℂ) / 2)) / 2).re =
        (mellin P.f_modif ((r : ℂ) / 2)).re / 2 by simp]
    congr 1
    rw [mellin, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM h1]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx_pos : 0 < x := hx
    have hcpow : ((x : ℂ) ^ (((r : ℂ) / 2) - 1)) = ((x ^ (r / 2 - 1) : ℝ) : ℂ) := by
      rw [show ((r : ℂ) / 2 - 1) = ((r / 2 - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hx_pos.le]
    simp [Complex.reCLM_apply, smul_eq_mul, hcpow]
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
      x ^ (σ / 2 - 1) * (P.f_modif x).re ≤
        x ^ ((2 : ℝ) / 2 - 1) * (P.f_modif x).re + x ^ ((-1 : ℝ) / 2 - 1) * (P.f_modif x).re := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hf_nn : 0 ≤ (P.f_modif x).re := (f_modif_nonneg_real hx_pos).2
    have hpow : x ^ (σ / 2 - 1) ≤ x ^ ((2 : ℝ) / 2 - 1) + x ^ ((-1 : ℝ) / 2 - 1) := by
      by_cases hx1 : x ≤ 1
      · have h1 := Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 (by linarith : (-1 : ℝ) / 2 - 1 ≤ σ / 2 - 1)
        have h0 : 0 ≤ x ^ ((2 : ℝ) / 2 - 1) := Real.rpow_nonneg hx_pos.le _
        exact le_add_of_nonneg_of_le h0 h1
      · push Not at hx1
        have h1 := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : σ / 2 - 1 ≤ (2 : ℝ) / 2 - 1)
        have h0 : 0 ≤ x ^ ((-1 : ℝ) / 2 - 1) := Real.rpow_nonneg hx_pos.le _
        exact le_add_of_le_of_nonneg h1 h0
    nlinarith
  have hint_le :
      (∫ x in Set.Ioi (0 : ℝ), x ^ (σ / 2 - 1) * (P.f_modif x).re) ≤
        (∫ x in Set.Ioi (0 : ℝ), x ^ ((2 : ℝ) / 2 - 1) * (P.f_modif x).re) +
        (∫ x in Set.Ioi (0 : ℝ), x ^ ((-1 : ℝ) / 2 - 1) * (P.f_modif x).re) := by
    rw [← MeasureTheory.integral_add (hint 2) (hint (-1))]
    exact MeasureTheory.setIntegral_mono_on (hint σ) ((hint 2).add (hint (-1)))
      measurableSet_Ioi hpt
  have hsym : completedRiemannZeta₀ ((-1 : ℝ) : ℂ) = completedRiemannZeta₀ ((2 : ℝ) : ℂ) := by
    have := completedRiemannZeta₀_one_sub (2 : ℂ)
    norm_num at this ⊢
    exact this
  have hle_sum : (completedRiemannZeta₀ (σ : ℂ)).re ≤
      (completedRiemannZeta₀ ((2 : ℝ) : ℂ)).re + (completedRiemannZeta₀ ((-1 : ℝ) : ℂ)).re := by
    rw [hre_eq σ, hre_eq 2, hre_eq (-1)]
    linarith
  rw [hsym] at hle_sum
  have h2le : (completedRiemannZeta₀ ((2 : ℝ) : ℂ)).re ≤ 1 / 42 := by
    simpa using completedRiemannZeta₀_two_re_le
  linarith

theorem lowStrip (s : ℂ) (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (ht : |s.im| ≤ 4) : riemannZeta s ≠ 0 := by
  intro hz
  have s₀ : s ≠ 0 := by
    intro e
    simpa [e] using h₀
  have s₁ : s ≠ 1 := by
    intro e
    simpa [e] using h₁
  have hprod : s * (s - 1) * completedRiemannZeta₀ s = -1 := by
    have hxi : xi s = 0 := by rw [xi_eq_mul_zeta s₀ s₁ h₀, hz, mul_zero]
    exact eq_neg_of_add_eq_zero_left hxi
  have hreg : ‖completedRiemannZeta₀ s‖ ≤ 1 / 21 :=
    (norm_completedRiemannZeta₀_le_re s).trans
      (completedRiemannZeta₀_re_le_two_of_mem (by linarith) (by linarith))
  have hy : s.im ^ 2 ≤ (4 : ℝ) ^ 2 := by
    rw [← sq_abs s.im]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hu₀ : 0 ≤ s.re * (1 - s.re) := mul_nonneg h₀.le (by linarith)
  have hu₁ : s.re * (1 - s.re) ≤ 1 / 4 := by nlinarith [sq_nonneg (s.re - 1 / 2)]
  let d := s.re * (1 - s.re) - s.im ^ 2
  have hd₀ : -16 ≤ d := by dsimp [d]; linarith
  have hd₁ : d ≤ 16 := by dsimp [d]; linarith [sq_nonneg s.im]
  have hd : d ^ 2 ≤ (16 : ℝ) ^ 2 := by
    rw [← sq_abs d]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, hd₁⟩) 2
  have hsq : ‖s * (s - 1)‖ ^ 2 = d ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero]
    dsimp [d]
    ring
  have hfac : ‖s * (s - 1)‖ < 21 := by
    by_contra! hb
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21) hb 2
    linarith only [hp, hsq, hd, hy]
  have hm := congrArg (fun z : ℂ => ‖z‖) hprod
  change ‖s * (s - 1) * completedRiemannZeta₀ s‖ = ‖(-1 : ℂ)‖ at hm
  rw [norm_mul, norm_neg, norm_one] at hm
  have hb := mul_le_mul_of_nonneg_left hreg (norm_nonneg (s * (s - 1)))
  linarith

end OMA.FiroozbakhtFiniteRHLow

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1_H4_R1_H1_R1.H1 :=
  OMA.FiroozbakhtFiniteRHLow.lowStrip
