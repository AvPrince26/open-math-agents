import OMAReductions.R_arxiv_2603_29973_R1_H3_R1
import Mathlib

open OMA.S_arxiv_2603_29973 MeasureTheory Filter Topology intervalIntegral
open scoped BigOperators Polynomial

namespace Arxiv260329973H1

private lemma integral_exp_int (m : ℤ) :
    (∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) =
    if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [if_neg hm]
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hm'
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) = 1 := by
      have heq : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [h1]

private lemma integral_trinomial_complex (n : ℕ) (b c : ℤ) (r : ℂ)
    (hr : r ^ 2 = (c : ℂ)) (hr0 : r ≠ 0) :
    (∫ x in (0 : ℝ)..1, ((b : ℂ) + 2 * r * (Real.cos (2 * Real.pi * x) : ℂ)) ^ n) =
    (trinomial n b c : ℂ) := by
  let P : ℤ[X] := (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) ^ n
  have hdeg : P.natDegree ≤ 2 * n := by
    have h1 : (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c : ℤ[X]).natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_mul_le) (by simp)
    exact (Polynomial.natDegree_pow_le).trans (by have := Nat.mul_le_mul_left n h1; omega)
  have hpoint : ∀ x : ℝ,
      ((b : ℂ) + 2 * r * (Real.cos (2 * Real.pi * x) : ℂ)) ^ n =
      ∑ m ∈ Finset.range (2 * n + 1),
        ((P.coeff m : ℂ) * r ^ ((m : ℤ) - n)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
    intro x
    let z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    have hcos : 2 * (Real.cos (2 * Real.pi * x) : ℂ) = z + z⁻¹ := by
      rw [Complex.ofReal_cos, Complex.cos, ← Complex.exp_neg]
      have harg1 : ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) := by
        push_cast; ring
      have harg2 : -((2 * Real.pi * x : ℝ) : ℂ) * Complex.I = -(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by
        push_cast; ring
      rw [harg1, harg2]
      dsimp only [z]
      ring
    have hbase : (b : ℂ) + 2 * r * (Real.cos (2 * Real.pi * x) : ℂ) =
        (r * z)⁻¹ * ((r * z) ^ 2 + (b : ℂ) * (r * z) + (c : ℂ)) := by
      have h1 : 2 * r * (Real.cos (2 * Real.pi * x) : ℂ) = r * (z + z⁻¹) := by
        rw [← hcos]; ring
      rw [h1, ← hr]
      field_simp [hr0, hz0]
      ring
    have heval : ((r * z) ^ 2 + (b : ℂ) * (r * z) + (c : ℂ)) ^ n =
        Polynomial.eval₂ (Int.castRingHom ℂ) (r * z) P := by
      dsimp only [P]
      simp only [Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom]
    rw [hbase, mul_pow, heval, Polynomial.eval₂_eq_sum_range' (f := Int.castRingHom ℂ) (by omega : P.natDegree < 2 * n + 1)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hpow : (r * z)⁻¹ ^ n * (r * z) ^ m =
        r ^ ((m : ℤ) - n) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
      have hrz0 : r * z ≠ 0 := mul_ne_zero hr0 hz0
      rw [inv_pow, ← zpow_natCast (r * z) n, ← zpow_neg, ← zpow_natCast (r * z) m,
          ← zpow_add₀ hrz0, show -(n : ℤ) + (m : ℤ) = (m : ℤ) - n by ring, mul_zpow]
      congr 1
      dsimp only [z]
      rw [← Complex.exp_int_mul]
      congr 1; push_cast; ring
    simp only [Int.coe_castRingHom]
    linear_combination (P.coeff m : ℂ) * hpow
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_exp_int]
    rw [Finset.sum_eq_single n]
    · simp only [sub_self, zpow_zero, mul_one, ↓reduceIte]
      rfl
    · intro m _ hmn
      have hne : (m : ℤ) - n ≠ 0 := by omega
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · intro m _
    refine Continuous.intervalIntegrable ?_ 0 1
    fun_prop

private lemma trinomial_two_one (k : ℕ) : trinomial k 2 1 = (Nat.choose (2 * k) k : ℤ) := by
  unfold trinomial
  have hfac : (Polynomial.X ^ 2 + Polynomial.C (2 : ℤ) * Polynomial.X + Polynomial.C (1 : ℤ)) =
      (Polynomial.X + 1) ^ 2 := by
    simp only [map_one, map_ofNat]
    ring
  rw [hfac, ← pow_mul, mul_comm 2 k, Polynomial.coeff_X_add_one_pow]

private lemma norm_w_le (s t v : ℝ) :
    ‖(2 + 2 * (Real.cos (2 * Real.pi * s) : ℂ)) *
      (19 + 2 * Complex.I * (Real.sqrt 20 : ℂ) * (Real.cos (2 * Real.pi * t) : ℂ)) *
      (9 + 2 * Complex.I * (Real.sqrt 5 : ℂ) * (Real.cos (2 * Real.pi * v) : ℂ)) ^ 2 / (-40804 : ℂ)‖ ≤
    (21 / 101 : ℝ) := by
  have h1 : ‖(2 + 2 * (Real.cos (2 * Real.pi * s) : ℂ))‖ ≤ 4 := by
    have heq : (2 + 2 * (Real.cos (2 * Real.pi * s) : ℂ)) = ((2 + 2 * Real.cos (2 * Real.pi * s) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    have hc := Real.abs_cos_le_one (2 * Real.pi * s)
    rw [abs_le] at hc ⊢
    constructor <;> linarith
  have h2 : ‖(19 + 2 * Complex.I * (Real.sqrt 20 : ℂ) * (Real.cos (2 * Real.pi * t) : ℂ))‖ ≤ 21 := by
    have hsq : ‖(19 + 2 * Complex.I * (Real.sqrt 20 : ℂ) * (Real.cos (2 * Real.pi * t) : ℂ))‖ ^ 2 ≤ 21 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (19 + 2 * Complex.I * (Real.sqrt 20 : ℂ) * (Real.cos (2 * Real.pi * t) : ℂ)).re = 19 := by
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      have him : (19 + 2 * Complex.I * (Real.sqrt 20 : ℂ) * (Real.cos (2 * Real.pi * t) : ℂ)).im =
          2 * Real.sqrt 20 * Real.cos (2 * Real.pi * t) := by
        simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      rw [hre, him]
      have hs20 : Real.sqrt 20 ^ 2 = 20 := Real.sq_sqrt (by norm_num)
      have hc2 : Real.cos (2 * Real.pi * t) ^ 2 ≤ 1 := Real.cos_sq_le_one _
      nlinarith
    nlinarith [norm_nonneg (19 + 2 * Complex.I * (Real.sqrt 20 : ℂ) * (Real.cos (2 * Real.pi * t) : ℂ))]
  have h3 : ‖(9 + 2 * Complex.I * (Real.sqrt 5 : ℂ) * (Real.cos (2 * Real.pi * v) : ℂ)) ^ 2‖ ≤ 101 := by
    rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]
    have hre : (9 + 2 * Complex.I * (Real.sqrt 5 : ℂ) * (Real.cos (2 * Real.pi * v) : ℂ)).re = 9 := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    have him : (9 + 2 * Complex.I * (Real.sqrt 5 : ℂ) * (Real.cos (2 * Real.pi * v) : ℂ)).im =
        2 * Real.sqrt 5 * Real.cos (2 * Real.pi * v) := by
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hre, him]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hc2 : Real.cos (2 * Real.pi * v) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    nlinarith
  have hden : ‖(-40804 : ℂ)‖ = 40804 := by
    rw [show (-40804 : ℂ) = ((-40804 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [norm_div, norm_mul, norm_mul, hden]
  have hnum : ‖(2 + 2 * (Real.cos (2 * Real.pi * s) : ℂ))‖ *
      ‖(19 + 2 * Complex.I * (Real.sqrt 20 : ℂ) * (Real.cos (2 * Real.pi * t) : ℂ))‖ *
      ‖(9 + 2 * Complex.I * (Real.sqrt 5 : ℂ) * (Real.cos (2 * Real.pi * v) : ℂ)) ^ 2‖ ≤ 4 * 21 * 101 := by
    gcongr
  linarith

private lemma hasSum_lin_geom {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => (16 * (k : ℂ) + 3) * z ^ k) ((3 + 13 * z) / (1 - z) ^ 2) := by
  have h1z : 1 - z ≠ 0 := by
    intro h0
    have hzeq : z = 1 := by linear_combination -h0
    rw [hzeq, norm_one] at hz
    exact lt_irrefl 1 hz
  have hgeom : HasSum (fun k : ℕ => z ^ k) (1 - z)⁻¹ := hasSum_geometric_of_norm_lt_one hz
  have hkgeom : HasSum (fun k : ℕ => (k : ℂ) * z ^ k) (z / (1 - z) ^ 2) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hpart : ∀ N : ℕ,
          (1 - z) ^ 2 * (∑ k ∈ Finset.range N, (k : ℂ) * z ^ k) =
          z - (N : ℂ) * z ^ N + ((N : ℂ) - 1) * z ^ (N + 1) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          push_cast
          rw [pow_succ z N, pow_succ z (N + 1)]
          ring
      have hlim_zero : Tendsto (fun N : ℕ => (N : ℂ) * z ^ N) atTop (𝓝 0) := by
        have hsum : Summable (fun N : ℕ => (N : ℝ) * ‖z‖ ^ N) := by
          simpa using summable_pow_mul_geometric_of_norm_lt_one (r := ‖z‖) 1 (by simpa using hz)
        have htz : Tendsto (fun N : ℕ => ‖(N : ℂ) * z ^ N‖) atTop (𝓝 0) := by
          simpa [norm_mul, norm_pow] using hsum.tendsto_atTop_zero
        exact tendsto_zero_iff_norm_tendsto_zero.mpr htz
      have hlim_pow : Tendsto (fun N : ℕ => z ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz
      have hlim_rhs : Tendsto (fun N : ℕ => z - (N : ℂ) * z ^ N + ((N : ℂ) - 1) * z ^ (N + 1))
          atTop (𝓝 z) := by
        have h1 : Tendsto (fun N : ℕ => ((N : ℂ) - 1) * z ^ (N + 1)) atTop (𝓝 0) := by
          have heq : (fun N : ℕ => ((N : ℂ) - 1) * z ^ (N + 1)) =
              fun N : ℕ => z * ((N : ℂ) * z ^ N) - z * z ^ N := by
            ext N; rw [pow_succ]; ring
          rw [heq]
          simpa using (hlim_zero.const_mul z).sub (hlim_pow.const_mul z)
        simpa using ((tendsto_const_nhds (x := z)).sub hlim_zero).add h1
      have hdiv := hlim_rhs.div_const ((1 - z) ^ 2)
      refine hdiv.congr fun N => ?_
      rw [← hpart N]
      field_simp [h1z]
    · have hsum : Summable (fun k : ℕ => (k : ℝ) * ‖z‖ ^ k) := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one (r := ‖z‖) 1 (by simpa using hz)
      exact hsum.congr fun k => by simp [norm_pow]
  have hcomb := (hkgeom.mul_left 16).add (hgeom.mul_left 3)
  have hval : 16 * (z / (1 - z) ^ 2) + 3 * (1 - z)⁻¹ = (3 + 13 * z) / (1 - z) ^ 2 := by
    field_simp [h1z]; ring
  rw [hval] at hcomb
  exact hcomb.congr_fun fun k => by ring

end Arxiv260329973H1

theorem OMA.solution : OMA.R_arxiv_2603_29973_R1_H3_R1.H1 := by
  unfold OMA.R_arxiv_2603_29973_R1_H3_R1.H1
  intro w
  let f1 (s : ℝ) : ℂ := 2 + 2 * (Real.cos (2 * Real.pi * s) : ℂ)
  let f2 (t : ℝ) : ℂ := 19 + 2 * Complex.I * (Real.sqrt 20 : ℂ) * (Real.cos (2 * Real.pi * t) : ℂ)
  let f3 (v : ℝ) : ℂ := 9 + 2 * Complex.I * (Real.sqrt 5 : ℂ) * (Real.cos (2 * Real.pi * v) : ℂ)
  have hw_eq : ∀ s t v, w s t v = f1 s * f2 t * f3 v ^ 2 / (-40804 : ℂ) := fun _ _ _ => rfl
  let r0 : ℝ := 21 / 101
  have hr0_lt : r0 < 1 := by norm_num [r0]
  have hr0_nn : 0 ≤ r0 := by norm_num [r0]
  have hw_bound : ∀ s t v, ‖w s t v‖ ≤ r0 := fun s t v => Arxiv260329973H1.norm_w_le s t v
  let B (k : ℕ) : ℝ := (16 * (k : ℝ) + 3) * r0 ^ k
  have hB_sum : Summable B := by
    have h0 := (summable_geometric_of_norm_lt_one (show ‖r0‖ < 1 by rw [Real.norm_eq_abs, abs_of_nonneg hr0_nn]; exact hr0_lt)).mul_left 3
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖r0‖ < 1 by rw [Real.norm_eq_abs, abs_of_nonneg hr0_nn]; exact hr0_lt)).mul_left 16
    exact (h1.add h0).congr fun k => by dsimp [B]; ring
  -- Pointwise HasSum for real part
  have hpoint_hasSum : ∀ s t v : ℝ,
      HasSum (fun k : ℕ => (((16 * (k : ℂ) + 3) * w s t v ^ k)).re)
        (((3 + 13 * w s t v) / (1 - w s t v) ^ 2).re) := by
    intro s t v
    have hlt : ‖w s t v‖ < 1 := lt_of_le_of_lt (hw_bound s t v) hr0_lt
    exact Complex.reCLM.hasSum (Arxiv260329973H1.hasSum_lin_geom hlt)
  have hterm_bound : ∀ (k : ℕ) (s t v : ℝ),
      ‖(((16 * (k : ℂ) + 3) * w s t v ^ k)).re‖ ≤ B k := by
    intro k s t v
    calc ‖(((16 * (k : ℂ) + 3) * w s t v ^ k)).re‖
        ≤ ‖(16 * (k : ℂ) + 3) * w s t v ^ k‖ := Complex.abs_re_le_norm _
      _ = ‖(16 * (k : ℂ) + 3)‖ * ‖w s t v‖ ^ k := by rw [norm_mul, norm_pow]
      _ ≤ (16 * (k : ℝ) + 3) * r0 ^ k := by
          have h1 : ‖(16 * (k : ℂ) + 3)‖ = 16 * (k : ℝ) + 3 := by
            rw [show (16 * (k : ℂ) + 3) = ((16 * (k : ℝ) + 3 : ℝ) : ℂ) by push_cast; ring,
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          rw [h1]
          gcongr
          exact hw_bound s t v
  -- Swap ∫ v and ∑'
  have hv_swap : ∀ s t : ℝ,
      HasSum (fun k : ℕ => ∫ v in (0 : ℝ)..1, (((16 * (k : ℂ) + 3) * w s t v ^ k)).re)
        (∫ v in (0 : ℝ)..1, ((3 + 13 * w s t v) / (1 - w s t v) ^ 2).re) := by
    intro s t
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => B k)
      (fun k => (by fun_prop : Continuous fun v : ℝ =>
        (((16 * (k : ℂ) + 3) * w s t v ^ k)).re).aestronglyMeasurable)
      (fun k => ae_of_all _ fun v _ => hterm_bound k s t v)
      (ae_of_all _ fun _ _ => hB_sum)
      intervalIntegrable_const
      (ae_of_all _ fun v _ => hpoint_hasSum s t v)
  have hv_bound : ∀ (k : ℕ) (s t : ℝ),
      ‖∫ v in (0 : ℝ)..1, (((16 * (k : ℂ) + 3) * w s t v ^ k)).re‖ ≤ B k := by
    intro k s t
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun v => (((16 * (k : ℂ) + 3) * w s t v ^ k)).re) (C := B k)
      (fun v _ => hterm_bound k s t v)
    simpa using h
  -- Evaluate the v-integral explicitly as a continuous function of (s, t)
  have hv_eval : ∀ (k : ℕ) (s t : ℝ),
      (∫ v in (0 : ℝ)..1, (((16 * (k : ℂ) + 3) * w s t v ^ k)).re) =
      (((16 * (k : ℂ) + 3) * (f1 s ^ k * f2 t ^ k / (-40804 : ℂ) ^ k) *
        (trinomial (2 * k) 9 (-5) : ℂ))).re := by
    intro k s t
    have hint : IntervalIntegrable (fun v : ℝ => (16 * (k : ℂ) + 3) * w s t v ^ k) volume 0 1 :=
      (by fun_prop : Continuous fun v : ℝ => (16 * (k : ℂ) + 3) * w s t v ^ k).intervalIntegrable 0 1
    rw [show (∫ v in (0 : ℝ)..1, (((16 * (k : ℂ) + 3) * w s t v ^ k)).re) =
        (∫ v in (0 : ℝ)..1, (16 * (k : ℂ) + 3) * w s t v ^ k).re from
        Complex.reCLM.intervalIntegral_comp_comm hint]
    congr 1
    have hfac : ∀ v : ℝ, (16 * (k : ℂ) + 3) * w s t v ^ k =
        ((16 * (k : ℂ) + 3) * (f1 s ^ k * f2 t ^ k / (-40804 : ℂ) ^ k)) * f3 v ^ (2 * k) := by
      intro v; rw [hw_eq, div_pow, mul_pow, mul_pow, ← pow_mul]; ring
    simp_rw [hfac, intervalIntegral.integral_const_mul]
    congr 1
    have hr5 : (Complex.I * (Real.sqrt 5 : ℂ)) ^ 2 = ((-5 : ℤ) : ℂ) := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      push_cast; ring
    have hr5_ne : Complex.I * (Real.sqrt 5 : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
    have h3 := Arxiv260329973H1.integral_trinomial_complex (2 * k) 9 (-5) (Complex.I * (Real.sqrt 5 : ℂ)) hr5 hr5_ne
    simpa [f3, mul_assoc] using h3
  -- Swap ∫ t and ∑'
  have ht_swap : ∀ s : ℝ,
      HasSum (fun k : ℕ => ∫ t in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (((16 * (k : ℂ) + 3) * w s t v ^ k)).re)
        (∫ t in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ((3 + 13 * w s t v) / (1 - w s t v) ^ 2).re) := by
    intro s
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => B k)
      (fun k => by
        simp_rw [hv_eval k s]
        exact (by fun_prop : Continuous fun t : ℝ =>
          (((16 * (k : ℂ) + 3) * (f1 s ^ k * f2 t ^ k / (-40804 : ℂ) ^ k) *
            (trinomial (2 * k) 9 (-5) : ℂ))).re).aestronglyMeasurable)
      (fun k => ae_of_all _ fun t _ => hv_bound k s t)
      (ae_of_all _ fun _ _ => hB_sum)
      intervalIntegrable_const
      (ae_of_all _ fun t _ => hv_swap s t)
  have ht_bound : ∀ (k : ℕ) (s : ℝ),
      ‖∫ t in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (((16 * (k : ℂ) + 3) * w s t v ^ k)).re‖ ≤ B k := by
    intro k s
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t => ∫ v in (0 : ℝ)..1, (((16 * (k : ℂ) + 3) * w s t v ^ k)).re) (C := B k)
      (fun t _ => hv_bound k s t)
    simpa using h
  have ht_eval : ∀ (k : ℕ) (s : ℝ),
      (∫ t in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (((16 * (k : ℂ) + 3) * w s t v ^ k)).re) =
      (((16 * (k : ℂ) + 3) * (f1 s ^ k / (-40804 : ℂ) ^ k) *
        (trinomial k 19 (-20) : ℂ) * (trinomial (2 * k) 9 (-5) : ℂ))).re := by
    intro k s
    simp_rw [hv_eval k s]
    have hint : IntervalIntegrable (fun t : ℝ =>
        (16 * (k : ℂ) + 3) * (f1 s ^ k * f2 t ^ k / (-40804 : ℂ) ^ k) *
          (trinomial (2 * k) 9 (-5) : ℂ)) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ => _).intervalIntegrable 0 1
    rw [show (∫ t in (0 : ℝ)..1, (((16 * (k : ℂ) + 3) * (f1 s ^ k * f2 t ^ k / (-40804 : ℂ) ^ k) *
          (trinomial (2 * k) 9 (-5) : ℂ))).re) =
        (∫ t in (0 : ℝ)..1, (16 * (k : ℂ) + 3) * (f1 s ^ k * f2 t ^ k / (-40804 : ℂ) ^ k) *
          (trinomial (2 * k) 9 (-5) : ℂ)).re from
        Complex.reCLM.intervalIntegral_comp_comm hint]
    congr 1
    have hfac : ∀ t : ℝ, (16 * (k : ℂ) + 3) * (f1 s ^ k * f2 t ^ k / (-40804 : ℂ) ^ k) *
        (trinomial (2 * k) 9 (-5) : ℂ) =
        ((16 * (k : ℂ) + 3) * (f1 s ^ k / (-40804 : ℂ) ^ k) * (trinomial (2 * k) 9 (-5) : ℂ)) * f2 t ^ k := by
      intro t; ring
    simp_rw [hfac, intervalIntegral.integral_const_mul]
    have hr20 : (Complex.I * (Real.sqrt 20 : ℂ)) ^ 2 = ((-20 : ℤ) : ℂ) := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      push_cast; ring
    have hr20_ne : Complex.I * (Real.sqrt 20 : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
    have h2 := Arxiv260329973H1.integral_trinomial_complex k 19 (-20) (Complex.I * (Real.sqrt 20 : ℂ)) hr20 hr20_ne
    rw [show (∫ t in (0 : ℝ)..1, f2 t ^ k) = (trinomial k 19 (-20) : ℂ) by simpa [f2, mul_assoc] using h2]
    ring
  -- Swap ∫ s and ∑'
  have hs_swap :
      HasSum (fun k : ℕ => ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          (((16 * (k : ℂ) + 3) * w s t v ^ k)).re)
        (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          ((3 + 13 * w s t v) / (1 - w s t v) ^ 2).re) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => B k)
      (fun k => by
        simp_rw [ht_eval k]
        exact (by fun_prop : Continuous fun s : ℝ =>
          (((16 * (k : ℂ) + 3) * (f1 s ^ k / (-40804 : ℂ) ^ k) *
            (trinomial k 19 (-20) : ℂ) * (trinomial (2 * k) 9 (-5) : ℂ))).re).aestronglyMeasurable)
      (fun k => ae_of_all _ fun s _ => ht_bound k s)
      (ae_of_all _ fun _ _ => hB_sum)
      intervalIntegrable_const
      (ae_of_all _ fun s _ => ht_swap s)
  -- Evaluate the s-integral as term ... k
  have hs_eval : ∀ k : ℕ,
      (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        (((16 * (k : ℂ) + 3) * w s t v ^ k)).re) =
      term 16 3 19 (-20) 9 (-5) (-((202 : ℝ) ^ 2)) k := by
    intro k
    simp_rw [ht_eval k]
    have hint : IntervalIntegrable (fun s : ℝ =>
        (16 * (k : ℂ) + 3) * (f1 s ^ k / (-40804 : ℂ) ^ k) *
          (trinomial k 19 (-20) : ℂ) * (trinomial (2 * k) 9 (-5) : ℂ)) volume 0 1 :=
      (by fun_prop : Continuous fun s : ℝ => _).intervalIntegrable 0 1
    rw [show (∫ s in (0 : ℝ)..1, (((16 * (k : ℂ) + 3) * (f1 s ^ k / (-40804 : ℂ) ^ k) *
          (trinomial k 19 (-20) : ℂ) * (trinomial (2 * k) 9 (-5) : ℂ))).re) =
        (∫ s in (0 : ℝ)..1, (16 * (k : ℂ) + 3) * (f1 s ^ k / (-40804 : ℂ) ^ k) *
          (trinomial k 19 (-20) : ℂ) * (trinomial (2 * k) 9 (-5) : ℂ)).re from
        Complex.reCLM.intervalIntegral_comp_comm hint]
    have hfac : ∀ s : ℝ, (16 * (k : ℂ) + 3) * (f1 s ^ k / (-40804 : ℂ) ^ k) *
        (trinomial k 19 (-20) : ℂ) * (trinomial (2 * k) 9 (-5) : ℂ) =
        ((16 * (k : ℂ) + 3) * (trinomial k 19 (-20) : ℂ) * (trinomial (2 * k) 9 (-5) : ℂ) /
          (-40804 : ℂ) ^ k) * f1 s ^ k := by
      intro s; ring
    simp_rw [hfac, intervalIntegral.integral_const_mul]
    have h1 := Arxiv260329973H1.integral_trinomial_complex k 2 1 (1 : ℂ) (by norm_num) (by norm_num)
    rw [Arxiv260329973H1.trinomial_two_one k] at h1
    rw [show (∫ s in (0 : ℝ)..1, f1 s ^ k) = ((Nat.choose (2 * k) k : ℕ) : ℂ) by
      simpa [f1, mul_one] using h1]
    have hreal : ((16 * (k : ℂ) + 3) * (trinomial k 19 (-20) : ℂ) * (trinomial (2 * k) 9 (-5) : ℂ) /
        (-40804 : ℂ) ^ k) * ((Nat.choose (2 * k) k : ℕ) : ℂ) =
        ((term 16 3 19 (-20) 9 (-5) (-((202 : ℝ) ^ 2)) k : ℝ) : ℂ) := by
      unfold term
      push_cast
      have h40804 : (-40804 : ℂ) = -((202 : ℂ) ^ 2) := by norm_num
      rw [h40804]
      ring
    rw [hreal, Complex.ofReal_re]
  simp_rw [hs_eval] at hs_swap
  exact hs_swap.tsum_eq
