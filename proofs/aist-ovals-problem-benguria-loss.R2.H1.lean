import OMAReductions.R_aist_ovals_problem_benguria_loss_R2

/-!
# Proof of the Benguria-Loss Ovals Conjecture

Source: https://arxiv.org/abs/2609.10775 (problem statement)
Proof follows:
- Durvudkhan Suragan, *A Proof of the Ovals Conjecture*, arXiv:2611.31665 (2026)
- Jochen Denzler, *Existence and Regularity for a Curvature Dependent Variational Problem*,
  arXiv:1301.6322 (2013) / Trans. Amer. Math. Soc. 367 (2015), 3829-3845

This file is a self-contained Lean 4 / Mathlib formalization proving that for every m >= 2,
every smooth 2*pi-periodic unit-speed curve gamma : R -> EuclideanSpace R (Fin m), and every
smooth 2*pi-periodic test function phi : R -> R,
  integral_0^{2*pi} phi(s)^2 ds <= integral_0^{2*pi} (phi'(s)^2 + ||gamma''(s)||^2 * phi(s)^2) ds.
-/

open scoped BigOperators Real
open Filter Topology MeasureTheory Set intervalIntegral

namespace OvalsProof

/-! ### Helper: Linear 2x2 ODE Existence, Uniqueness, and Grönwall Bounds -/

section LinearODE

/-- Picard iteration for a linear ODE X' = A(t) X + g(t) on [t0, t1]. -/
lemma exists_linear_ode_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {d : ℝ} (hd : 0 ≤ d) (A : ℝ → E →L[ℝ] E) (g : ℝ → E) (x₀ : E)
    (hA : ContinuousOn A (Icc 0 d)) (hg : ContinuousOn g (Icc 0 d)) :
    ∃ x : ℝ → E, ContinuousOn x (Icc 0 d) ∧ x 0 = x₀ ∧
      ∀ t ∈ Icc 0 d, HasDerivWithinAt x (A t (x t) + g t) (Icc 0 d) t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  set L : ℝ := max M 1
  have hL_pos : 0 < L := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hA_bd : ∀ t ∈ Icc 0 d, ‖A t‖ ≤ L := fun t ht => (hM t ht).trans (le_max_left M 1)
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set C0 : ℝ := max G 0
  have hC0_nn : 0 ≤ C0 := le_max_right G 0
  let step : (ℝ → E) → (ℝ → E) := fun y t =>
    x₀ + ∫ s in (0 : ℝ)..t, (A s (y s) + g s)
  let seq : ℕ → (ℝ → E) := fun n => Nat.rec (fun _ => x₀) (fun _ y => step y) n
  have hseq_cont : ∀ n, ContinuousOn (seq n) (Icc 0 d) := by
    intro n
    induction n with
    | zero => exact continuousOn_const
    | succ n ih =>
      have hmid : ContinuousOn (fun s => A s (seq n s) + g s) (Icc 0 d) :=
        (hA.clm_apply ih).add hg
      have hint_d : IntervalIntegrable (fun s => A s (seq n s) + g s) volume 0 d :=
        (hmid.mono (by rw [uIcc_of_le hd])).intervalIntegrable
      have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (by rw [uIcc_of_le hd]; exact hmid.integrableOn_Icc)
      rw [uIcc_of_le hd] at hprim
      exact continuousOn_const.add hprim
  set B : ℝ := L * ‖x₀‖ + C0
  have hB_nn : 0 ≤ B := by positivity
  have hdiff_bd : ∀ n t, t ∈ Icc 0 d →
      ‖seq (n + 1) t - seq n t‖ ≤ B * L ^ n * t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      change ‖(x₀ + ∫ s in (0 : ℝ)..t, (A s x₀ + g s)) - x₀‖ ≤ _
      simp only [add_sub_cancel_left, pow_zero, mul_one]
      have hbd : ∀ s ∈ uIoc (0 : ℝ) t, ‖A s x₀ + g s‖ ≤ B := by
        intro s hs
        rw [uIoc_of_le ht.1] at hs
        have hsm : s ∈ Icc 0 d := ⟨hs.1.le, hs.2.trans ht.2⟩
        calc ‖A s x₀ + g s‖ ≤ ‖A s x₀‖ + ‖g s‖ := norm_add_le _ _
          _ ≤ ‖A s‖ * ‖x₀‖ + C0 := add_le_add (ContinuousLinearMap.le_opNorm _ _)
              ((hG s hsm).trans (le_max_left G 0))
          _ ≤ L * ‖x₀‖ + C0 := add_le_add_left
              (mul_le_mul_of_nonneg_right (hA_bd s hsm) (norm_nonneg _)) _
      simpa [Real.norm_of_nonneg ht.1, abs_of_nonneg ht.1] using
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    | succ n ih =>
      intro t ht
      change ‖(x₀ + ∫ s in (0 : ℝ)..t, (A s (seq (n + 1) s) + g s)) -
          (x₀ + ∫ s in (0 : ℝ)..t, (A s (seq n s) + g s))‖ ≤ _
      have hi1 : IntervalIntegrable (fun s => A s (seq (n + 1) s) + g s) volume 0 t :=
        (((hA.clm_apply (hseq_cont (n + 1))).add hg).mono
          (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun s => A s (seq n s) + g s) volume 0 t :=
        (((hA.clm_apply (hseq_cont n)).add hg).mono
          (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
      have hsub : (x₀ + ∫ s in (0 : ℝ)..t, (A s (seq (n + 1) s) + g s)) -
          (x₀ + ∫ s in (0 : ℝ)..t, (A s (seq n s) + g s)) =
          ∫ s in (0 : ℝ)..t, A s (seq (n + 1) s - seq n s) := by
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
        congr 1; ext s; simp [map_sub]
      rw [hsub]
      have hni : IntervalIntegrable (fun s => ‖A s (seq (n + 1) s - seq n s)‖) volume 0 t :=
        (((hA.clm_apply ((hseq_cont (n + 1)).sub (hseq_cont n))).norm).mono
          (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
      have hpi : IntervalIntegrable
          (fun s => B * L ^ (n + 1) * s ^ (n + 1) / ((n + 1).factorial : ℝ)) volume 0 t :=
        (by fun_prop : Continuous _).intervalIntegrable 0 t
      calc ‖∫ s in (0 : ℝ)..t, A s (seq (n + 1) s - seq n s)‖
          ≤ ∫ s in (0 : ℝ)..t, ‖A s (seq (n + 1) s - seq n s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, B * L ^ (n + 1) * s ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            refine intervalIntegral.integral_mono_on ht.1 hni hpi fun s hs => ?_
            have hsm : s ∈ Icc 0 d := ⟨hs.1, hs.2.trans ht.2⟩
            calc ‖A s (seq (n + 1) s - seq n s)‖
                ≤ ‖A s‖ * ‖seq (n + 1) s - seq n s‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ L * (B * L ^ n * s ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
                  mul_le_mul (hA_bd s hsm) (ih s hsm) (norm_nonneg _) hL_pos.le
              _ = B * L ^ (n + 1) * s ^ (n + 1) / ((n + 1).factorial : ℝ) := by ring
        _ = B * L ^ (n + 1) * t ^ (n + 2) / ((n + 2).factorial : ℝ) := by
            rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]
            simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ]
            push_cast
            have h1 : (n + 2 : ℝ) ≠ 0 := by positivity
            have h2 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
            field_simp [h1, h2]
  have hsum : Summable (fun n : ℕ => B * L ^ n * d ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    have he := (Real.summable_pow_div_factorial (L * d)).comp_injective Nat.succ_injective
    refine (he.mul_left (B / L)).congr fun n => ?_
    have hLne : L ≠ 0 := hL_pos.ne'
    change B / L * ((L * d) ^ (n + 1) / ((n + 1).factorial : ℝ)) = _
    rw [pow_succ, mul_pow, pow_succ]
    field_simp [hLne]
  have hcauchy : ∀ t ∈ Icc 0 d, CauchySeq (fun n => seq n t) := by
    intro t ht
    refine cauchySeq_of_summable_dist <|
      Summable.of_nonneg_of_le (fun _ => dist_nonneg) (fun n => ?_) hsum
    rw [dist_eq_norm, norm_sub_rev]
    exact (hdiff_bd n t ht).trans <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 _) (by positivity)) (by positivity)
  let x : ℝ → E := fun t => if t ∈ Icc 0 d then limUnder atTop (fun n => seq n t) else x₀
  have htend_pt : ∀ t ∈ Icc 0 d, Tendsto (fun n => seq n t) atTop (𝓝 (x t)) := by
    intro t ht
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hcauchy t ht)
    simp only [x, ht, ↓reduceIte, hy.limUnder_eq]
    exact hy
  have hunif : TendstoUniformlyOn seq x atTop (Icc 0 d) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htail : Tendsto (fun N => ∑' n : ℕ,
        B * L ^ (N + n) * d ^ (N + n + 1) / ((N + n + 1).factorial : ℝ)) atTop (𝓝 0) := by
      have h0 := hsum.tendsto_sum_tsum_nat
      have h1 : Tendsto (fun N => (∑' n, B * L ^ n * d ^ (n + 1) / ((n + 1).factorial : ℝ)) -
          ∑ k ∈ Finset.range N, B * L ^ k * d ^ (k + 1) / ((k + 1).factorial : ℝ)) atTop (𝓝 0) := by
        have := (tendsto_const_nhds (x := ∑' n, B * L ^ n * d ^ (n + 1) / ((n + 1).factorial : ℝ))).sub h0
        simpa using this
      refine h1.congr fun N => ?_
      have heq := hsum.sum_add_tsum_nat_add N
      have hcomm : (∑' n : ℕ, B * L ^ (N + n) * d ^ (N + n + 1) / ((N + n + 1).factorial : ℝ)) =
          (∑' n : ℕ, B * L ^ (n + N) * d ^ (n + N + 1) / ((n + N + 1).factorial : ℝ)) :=
        tsum_congr fun n => by rw [add_comm N n]
      linarith
    filter_upwards [htail.eventually (gt_mem_nhds hε)] with N hN t ht
    rw [dist_eq_norm]
    have hbd_m : ∀ m, ‖seq (N + m) t - seq N t‖ ≤
        ∑ k ∈ Finset.range m, B * L ^ (N + k) * d ^ (N + k + 1) / ((N + k + 1).factorial : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        calc ‖seq (N + (m + 1)) t - seq N t‖
            = ‖(seq (N + m + 1) t - seq (N + m) t) + (seq (N + m) t - seq N t)‖ := by
              rw [show N + (m + 1) = N + m + 1 by omega]; congr 1; abel
          _ ≤ ‖seq (N + m + 1) t - seq (N + m) t‖ + ‖seq (N + m) t - seq N t‖ := norm_add_le _ _
          _ ≤ B * L ^ (N + m) * d ^ (N + m + 1) / ((N + m + 1).factorial : ℝ) +
              ∑ k ∈ Finset.range m, B * L ^ (N + k) * d ^ (N + k + 1) / ((N + k + 1).factorial : ℝ) :=
              add_le_add ((hdiff_bd (N + m) t ht).trans <| div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 _) (by positivity))
                (by positivity)) ih
          _ = ∑ k ∈ Finset.range (m + 1),
              B * L ^ (N + k) * d ^ (N + k + 1) / ((N + k + 1).factorial : ℝ) := by
              rw [Finset.sum_range_succ, add_comm]
    have hle_tsum : ‖x t - seq N t‖ ≤
        ∑' k : ℕ, B * L ^ (N + k) * d ^ (N + k + 1) / ((N + k + 1).factorial : ℝ) :=
      le_of_tendsto (((htend_pt t ht).comp (tendsto_add_atTop_nat N)).sub_const _).norm
        (Eventually.of_forall fun m => by
          change ‖seq (m + N) t - seq N t‖ ≤ _
          rw [show m + N = N + m by omega]
          exact (hbd_m m).trans <|
            (hsum.comp_injective (add_right_injective N)).sum_le_tsum _ (fun _ _ => by positivity))
    exact lt_of_le_of_lt hle_tsum hN
  have hx_cont : ContinuousOn x (Icc 0 d) :=
    hunif.continuousOn (Frequently.of_forall hseq_cont)
  have hx0 : x 0 = x₀ := by
    refine tendsto_nhds_unique (htend_pt 0 ⟨le_rfl, hd⟩) <| tendsto_const_nhds.congr fun n => ?_
    cases n with
    | zero => rfl
    | succ n => change x₀ = x₀ + ∫ s in (0 : ℝ)..0, _; simp
  have hx_int : ∀ t ∈ Icc 0 d, x t = x₀ + ∫ s in (0 : ℝ)..t, (A s (x s) + g s) := by
    intro t ht
    have hlim_eq : ∀ n, seq (n + 1) t = x₀ + ∫ s in (0 : ℝ)..t, (A s (seq n s) + g s) :=
      fun _ => rfl
    have hlim_int : Tendsto (fun n => ∫ s in (0 : ℝ)..t, (A s (seq n s) + g s))
        atTop (𝓝 (∫ s in (0 : ℝ)..t, (A s (x s) + g s))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hden : 0 < L * (d + 1) := by positivity
      obtain ⟨N, hN⟩ := Metric.tendstoUniformlyOn_iff.mp hunif (ε / (L * (d + 1)))
        (div_pos hε hden) |>.exists_forall_of_atTop
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      have hi1 : IntervalIntegrable (fun s => A s (seq n s) + g s) volume 0 t :=
        (((hA.clm_apply (hseq_cont n)).add hg).mono
          (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun s => A s (x s) + g s) volume 0 t :=
        (((hA.clm_apply hx_cont).add hg).mono
          (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hbd : ∀ s ∈ uIoc (0 : ℝ) t, ‖(A s (seq n s) + g s) - (A s (x s) + g s)‖ ≤
          ε / (d + 1) := by
        intro s hs
        rw [uIoc_of_le ht.1] at hs
        have hsm : s ∈ Icc 0 d := ⟨hs.1.le, hs.2.trans ht.2⟩
        rw [add_sub_add_right_eq_sub, ← map_sub]
        calc ‖A s (seq n s - x s)‖ ≤ ‖A s‖ * ‖seq n s - x s‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ L * (ε / (L * (d + 1))) := by
              refine mul_le_mul (hA_bd s hsm) ?_ (norm_nonneg _) hL_pos.le
              rw [← dist_eq_norm, dist_comm]
              exact (hN n hn s hsm).le
          _ = ε / (d + 1) := by
              have hLne : L ≠ 0 := hL_pos.ne'
              field_simp [hLne]
      calc ‖∫ s in (0 : ℝ)..t, ((A s (seq n s) + g s) - (A s (x s) + g s))‖
          ≤ (ε / (d + 1)) * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ = (ε / (d + 1)) * t := by rw [sub_zero, abs_of_nonneg ht.1]
        _ ≤ (ε / (d + 1)) * d := mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ < (ε / (d + 1)) * (d + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = ε := div_mul_cancel₀ ε (by linarith)
    exact tendsto_nhds_unique ((htend_pt t ht).comp (tendsto_add_atTop_nat 1))
      ((tendsto_const_nhds.add hlim_int).congr (fun n => (hlim_eq n).symm))
  refine ⟨x, hx_cont, hx0, fun t ht => ?_⟩
  have hmid : ContinuousOn (fun s => A s (x s) + g s) (Icc 0 d) :=
    (hA.clm_apply hx_cont).add hg
  have hprim : HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, (A s (x s) + g s))
      (A t (x t) + g t) (Icc 0 d) t := by
    let Fext : ℝ → E := fun s => A (max 0 (min d s)) (x (max 0 (min d s))) + g (max 0 (min d s))
    have hFext_cont : Continuous Fext :=
      hmid.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        (fun s => ⟨le_max_left _ _, max_le hd (min_le_left _ _)⟩)
    have hFext_eq : ∀ s ∈ Icc 0 d, Fext s = A s (x s) + g s := fun s hs => by
      simp [Fext, min_eq_right hs.2, max_eq_right hs.1]
    have hda : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, Fext s) (Fext t) t :=
      intervalIntegral.integral_hasDerivAt_right (hFext_cont.intervalIntegrable 0 t)
        (hFext_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hFext_cont.continuousAt
    have hd_w : HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, Fext s) (A t (x t) + g t) (Icc 0 d) t := by
      rw [← hFext_eq t ht]; exact hda.hasDerivWithinAt
    refine hd_w.congr (fun u hu => ?_) ?_
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hu.1] at hs
      exact (hFext_eq s ⟨hs.1, hs.2.trans hu.2⟩).symm
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      exact (hFext_eq s ⟨hs.1, hs.2.trans ht.2⟩).symm
  exact (hprim.const_add x₀).congr (fun u hu => hx_int u hu) (hx_int t ht)

/-- FTC derivative for a primitive of a ContinuousOn function on [a, b]. -/
lemma hasDerivWithinAt_integral_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {a b t : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u => ∫ s in a..u, f s) (f t) (Icc a b) t := by
  let fext : ℝ → E := fun s => f (max a (min b s))
  have hfc : Continuous fext :=
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (fun s => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩)
  have hfeq : ∀ s ∈ Icc a b, fext s = f s := fun s hs => by
    simp [fext, min_eq_right hs.2, max_eq_right hs.1]
  have hda : HasDerivAt (fun u => ∫ s in a..u, fext s) (fext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable a t)
      (hfc.stronglyMeasurableAtFilter volume (𝓝 t)) hfc.continuousAt
  have hdw : HasDerivWithinAt (fun u => ∫ s in a..u, fext s) (f t) (Icc a b) t := by
    rw [← hfeq t ht]; exact hda.hasDerivWithinAt
  refine hdw.congr (fun u hu => ?_) ?_
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hu.1] at hs
    exact (hfeq s ⟨hs.1, hs.2.trans hu.2⟩).symm
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    exact (hfeq s ⟨hs.1, hs.2.trans ht.2⟩).symm

/-- Linear 2x2 ODE on any closed interval [t0, t1]. -/
lemma exists_linear_ode_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {t₀ t₁ : ℝ} (hle : t₀ ≤ t₁) (A : ℝ → E →L[ℝ] E) (g : ℝ → E) (x₀ : E)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hg : ContinuousOn g (Icc t₀ t₁)) :
    ∃ x : ℝ → E, ContinuousOn x (Icc t₀ t₁) ∧ x t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (A t (x t) + g t) (Icc t₀ t₁) t := by
  have hA' : ContinuousOn (fun s => A (t₀ + s)) (Icc 0 (t₁ - t₀)) :=
    hA.comp (continuousOn_const.add continuousOn_id) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hg' : ContinuousOn (fun s => g (t₀ + s)) (Icc 0 (t₁ - t₀)) :=
    hg.comp (continuousOn_const.add continuousOn_id) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  obtain ⟨y, hyc, hy0, hyd⟩ := exists_linear_ode_Icc (sub_nonneg.mpr hle) _ _ x₀ hA' hg'
  refine ⟨fun t => y (t - t₀), ?_, by simpa using hy0, ?_⟩
  · exact hyc.comp (continuousOn_id.sub continuousOn_const)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  · intro t ht
    have hshift : HasDerivWithinAt (fun u : ℝ => u - t₀) 1 (Icc t₀ t₁) t :=
      (hasDerivWithinAt_id t (Icc t₀ t₁)).sub_const t₀
    have ht_in : t - t₀ ∈ Icc 0 (t₁ - t₀) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₀⟩
    have hd := HasDerivWithinAt.scomp (𝕜 := ℝ) t (hyd (t - t₀) ht_in) hshift
      (fun u hu => (⟨sub_nonneg.mpr hu.1, sub_le_sub_right hu.2 t₀⟩ : u - t₀ ∈ Icc 0 (t₁ - t₀)))
    simpa [Function.comp_def, add_sub_cancel] using hd

/-- Backward linear ODE on [t0, t1] with terminal condition x(t1) = x1. -/
lemma exists_linear_ode_rev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {t₀ t₁ : ℝ} (hle : t₀ ≤ t₁) (A : ℝ → E →L[ℝ] E) (g : ℝ → E) (x₁ : E)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hg : ContinuousOn g (Icc t₀ t₁)) :
    ∃ x : ℝ → E, ContinuousOn x (Icc t₀ t₁) ∧ x t₁ = x₁ ∧
      ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (A t (x t) + g t) (Icc t₀ t₁) t := by
  have hmap : MapsTo (fun s : ℝ => t₁ - s) (Icc 0 (t₁ - t₀)) (Icc t₀ t₁) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hA' : ContinuousOn (fun s => -(A (t₁ - s))) (Icc 0 (t₁ - t₀)) :=
    (hA.comp (continuousOn_const.sub continuousOn_id) hmap).neg
  have hg' : ContinuousOn (fun s => -(g (t₁ - s))) (Icc 0 (t₁ - t₀)) :=
    (hg.comp (continuousOn_const.sub continuousOn_id) hmap).neg
  obtain ⟨y, hyc, hy0, hyd⟩ := exists_linear_ode_Icc (sub_nonneg.mpr hle) _ _ x₁ hA' hg'
  refine ⟨fun t => y (t₁ - t), ?_, by simpa using hy0, ?_⟩
  · exact hyc.comp (continuousOn_const.sub continuousOn_id)
      (fun t ht => ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 t₁⟩)
  · intro t ht
    have hrev : HasDerivWithinAt (fun u : ℝ => t₁ - u) (-1) (Icc t₀ t₁) t := by
      have h := (hasDerivWithinAt_const t (Icc t₀ t₁) t₁).sub (hasDerivWithinAt_id t (Icc t₀ t₁))
      rwa [zero_sub] at h
    have ht_in : t₁ - t ∈ Icc 0 (t₁ - t₀) := ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 t₁⟩
    have hd := HasDerivWithinAt.scomp (𝕜 := ℝ) t (hyd (t₁ - t) ht_in) hrev
      (fun u hu => ⟨sub_nonneg.mpr hu.2, sub_le_sub_left hu.1 t₁⟩)
    rw [sub_sub_cancel, neg_apply, neg_one_smul] at hd
    exact hd.congr_deriv (by dsimp only; abel)

/-- Uniqueness for linear ODE on [t0, t1] via Grönwall. -/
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

end LinearODE

/-! ### Part 5A: Suragan's Monotonicity Lemma for the Stopped Integral -/

section SuraganLemma

/-- The 2x2 matrix F(a) as a continuous linear map on ℝ × ℝ. -/
noncomputable def matF (a : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (a • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((a / 4 - 3 / (4 * a)) • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The derivative F'(a) as a continuous linear map on ℝ × ℝ. -/
noncomputable def matF' (a : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearMap.snd ℝ ℝ ℝ |>.prod
    ((1 / 4 + 3 / (4 * a ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The negative transpose -F(a)^T on ℝ × ℝ. -/
noncomputable def matNegFT (a : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-(a / 4 - 3 / (4 * a))) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-a) • ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp] lemma matF_apply (a : ℝ) (x : ℝ × ℝ) :
    matF a x = (a * x.2, (a / 4 - 3 / (4 * a)) * x.1) := rfl

@[simp] lemma matF'_apply (a : ℝ) (x : ℝ × ℝ) :
    matF' a x = (x.2, (1 / 4 + 3 / (4 * a ^ 2)) * x.1) := rfl

@[simp] lemma matNegFT_apply (a : ℝ) (x : ℝ × ℝ) :
    matNegFT a x = (-(a / 4 - 3 / (4 * a)) * x.2, -a * x.1) := rfl

lemma continuousOn_matF {s : Set ℝ} {a : ℝ → ℝ} (ha : ContinuousOn a s)
    (hpos : ∀ t ∈ s, 0 < a t) : ContinuousOn (fun t => matF (a t)) s := by
  let C1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
  let C2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have heq : ∀ t, matF (a t) = a t • C1 + (a t / 4 - 3 / (4 * a t)) • C2 := by
    intro t; ext <;> simp [C1, C2]
  have h2 : ContinuousOn (fun t => a t / 4 - 3 / (4 * a t)) s :=
    (ha.div_const 4).sub (continuousOn_const.div (continuousOn_const.mul ha)
      (fun t ht => mul_ne_zero (by norm_num) (hpos t ht).ne'))
  exact ((ha.smul continuousOn_const).add (h2.smul continuousOn_const)).congr (fun t _ => heq t)

lemma continuousOn_matNegFT {s : Set ℝ} {a : ℝ → ℝ} (ha : ContinuousOn a s)
    (hpos : ∀ t ∈ s, 0 < a t) : ContinuousOn (fun t => matNegFT (a t)) s := by
  let C1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
  let C2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have heq : ∀ t, matNegFT (a t) = (-(a t / 4 - 3 / (4 * a t))) • C1 + (-a t) • C2 := by
    intro t; ext <;> simp [C1, C2]
  have h1 : ContinuousOn (fun t => -(a t / 4 - 3 / (4 * a t))) s :=
    ((ha.div_const 4).sub (continuousOn_const.div (continuousOn_const.mul ha)
      (fun t ht => mul_ne_zero (by norm_num) (hpos t ht).ne'))).neg
  exact ((h1.smul continuousOn_const).add (ha.neg.smul continuousOn_const)).congr (fun t _ => heq t)

/-- Linear ODE system u' = a*p, p' = (a/4 - 3/(4*a))*u on [0, d]. -/
def IsScalarSol (a : ℝ → ℝ) (u p : ℝ → ℝ) (d : ℝ) : Prop :=
  ∀ t ∈ Icc 0 d,
    HasDerivWithinAt (fun s => (u s, p s)) (matF (a t) (u t, p t)) (Icc 0 d) t

/-- First zero time in (0, d], or d if none. -/
noncomputable def firstZero (u : ℝ → ℝ) (d : ℝ) : ℝ :=
  sInf ({t ∈ Ioc 0 d | u t = 0} ∪ {d})

lemma hasDerivWithinAt_fst' {f g : ℝ → ℝ} {a b : ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt (fun x => (f x, g x)) (a, b) s t) : HasDerivWithinAt f a s t := by
  have := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h
  simpa [Function.comp_def] using this

lemma hasDerivWithinAt_snd' {f g : ℝ → ℝ} {a b : ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt (fun x => (f x, g x)) (a, b) s t) : HasDerivWithinAt g b s t := by
  have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h
  simpa [Function.comp_def] using this

lemma antitoneOn_Icc_hd {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hnp : ∀ x ∈ Ioo a b, f' x ≤ 0) : AntitoneOn f (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => by
      have hi : x ∈ Ioo a b := by simpa [interior_Icc] using hx
      exact ((hd x (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hi : x ∈ Ioo a b := by simpa [interior_Icc] using hx
      rw [((hd x (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2)).deriv]
      exact hnp x hi)

lemma monotoneOn_Icc_hd {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hnn : ∀ x ∈ Ioo a b, 0 ≤ f' x) : MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => by
      have hi : x ∈ Ioo a b := by simpa [interior_Icc] using hx
      exact ((hd x (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hi : x ∈ Ioo a b := by simpa [interior_Icc] using hx
      rw [((hd x (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2)).deriv]
      exact hnn x hi)

lemma antitoneOn_Ico_hd {f f' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Ico a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ Ioo a b, f' x ≤ 0) : AntitoneOn f (Ico a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ico a b) hc
    (fun x hx => by
      have hi : x ∈ Ioo a b := by simpa [interior_Ico] using hx
      exact (hd x hi).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hi : x ∈ Ioo a b := by simpa [interior_Ico] using hx
      rw [(hd x hi).deriv]
      exact hnp x hi)

lemma antitoneOn_Ioo_hd {f f' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Ioo a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ Ioo a b, f' x ≤ 0) : AntitoneOn f (Ioo a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioo a b) hc
    (fun x hx => by
      have hi : x ∈ Ioo a b := by simpa [interior_Ioo] using hx
      exact (hd x hi).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hi : x ∈ Ioo a b := by simpa [interior_Ioo] using hx
      rw [(hd x hi).deriv]
      exact hnp x hi)

lemma strictMonoOn_Icc_hd {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hp : ∀ x ∈ Ioo a b, 0 < f' x) : StrictMonoOn f (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => by
      have hi : x ∈ Ioo a b := by simpa [interior_Icc] using hx
      rw [((hd x (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2)).deriv]
      exact hp x hi)

lemma firstZero_spec {u : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hcont : ContinuousOn u (Icc 0 d)) (hu0 : 0 < u 0) :
    firstZero u d ∈ Ioc 0 d ∧
    (∀ t ∈ Ico 0 (firstZero u d), 0 < u t) ∧
    (u (firstZero u d) = 0 ∨ firstZero u d = d) := by
  set S : Set ℝ := {t ∈ Ioc 0 d | u t = 0} ∪ {d} with hS_def
  have hSne : S.Nonempty := ⟨d, Or.inr rfl⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht => by rcases ht with h | heq <;> [exact h.1.1.le; exact heq ▸ hd.le]⟩
  have hT_le : firstZero u d ≤ d := csInf_le hSbdd (Or.inr rfl)
  have hnhd : ∀ᶠ t in 𝓝[Icc 0 d] 0, 0 < u t :=
    (hcont 0 ⟨le_rfl, hd.le⟩).eventually (lt_mem_nhds hu0)
  rw [nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff] at hnhd
  obtain ⟨δ, hδ, hpos_δ⟩ := hnhd
  have hT_ge : min δ d ≤ firstZero u d := by
    refine le_csInf hSne fun t ht => ?_
    rcases ht with ⟨htI, hut⟩ | heq
    · by_contra hlt
      push Not at hlt
      have ht_lt : t < δ := lt_of_lt_of_le hlt (min_le_left δ d)
      have := hpos_δ (by rw [Real.dist_eq, sub_zero, abs_of_pos htI.1]; exact ht_lt)
        ⟨htI.1.le, htI.2⟩
      linarith
    · rw [heq]; exact min_le_right δ d
  have hT_pos : 0 < firstZero u d := lt_of_lt_of_le (lt_min hδ hd) hT_ge
  have hSclosed : IsClosed S := by
    have h1 : S = (Icc 0 d ∩ u ⁻¹' {0}) ∪ {d} := by
      rw [hS_def]; ext t; constructor
      · rintro (⟨⟨h0, h1⟩, hu⟩ | heq)
        · exact Or.inl ⟨⟨h0.le, h1⟩, hu⟩
        · exact Or.inr heq
      · rintro (⟨⟨h0, h1⟩, hu⟩ | heq)
        · rcases h0.eq_or_lt with h0e | hp
          · rw [← h0e] at hu; exact absurd hu hu0.ne'
          · exact Or.inl ⟨⟨hp, h1⟩, hu⟩
        · exact Or.inr heq
    rw [h1]
    exact (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).union isClosed_singleton
  refine ⟨⟨hT_pos, hT_le⟩, ?_, ?_⟩
  · intro t ht
    by_contra hle
    push Not at hle
    obtain ⟨s, hs, hus⟩ := intermediate_value_Icc' ht.1
      (hcont.mono (Icc_subset_Icc_right (ht.2.le.trans hT_le))) ⟨hle, hu0.le⟩
    have hs_pos : 0 < s := by
      rcases hs.1.eq_or_lt with h0e | hp
      · rw [← h0e] at hus; exact absurd hus hu0.ne'
      · exact hp
    have hs_mem : s ∈ S := Or.inl ⟨⟨hs_pos, hs.2.trans (ht.2.le.trans hT_le)⟩, hus⟩
    have := csInf_le hSbdd hs_mem
    change firstZero u d ≤ s at this
    linarith [ht.2, hs.2]
  · rcases hSclosed.csInf_mem hSne hSbdd with ⟨_, hu⟩ | heq
    · exact Or.inl hu
    · exact Or.inr heq

lemma scalarSol_fst_deriv {a u p : ℝ → ℝ} {d : ℝ} (h : IsScalarSol a u p d) :
    ∀ t ∈ Icc 0 d, HasDerivWithinAt u (a t * p t) (Icc 0 d) t :=
  fun t ht => hasDerivWithinAt_fst' (h t ht)

lemma scalarSol_snd_deriv {a u p : ℝ → ℝ} {d : ℝ} (h : IsScalarSol a u p d) :
    ∀ t ∈ Icc 0 d, HasDerivWithinAt p ((a t / 4 - 3 / (4 * a t)) * u t) (Icc 0 d) t :=
  fun t ht => hasDerivWithinAt_snd' (h t ht)

lemma scalarSol_continuousOn {a u p : ℝ → ℝ} {d : ℝ} (h : IsScalarSol a u p d) :
    ContinuousOn u (Icc 0 d) ∧ ContinuousOn p (Icc 0 d) :=
  ⟨fun t ht => (scalarSol_fst_deriv h t ht).continuousWithinAt,
   fun t ht => (scalarSol_snd_deriv h t ht).continuousWithinAt⟩

lemma scalarSol_unique_at {a u₁ p₁ u₂ p₂ : ℝ → ℝ} {d t₀ : ℝ} (_hd : 0 ≤ d)
    (ha : ContinuousOn a (Icc 0 d)) (hapos : ∀ t ∈ Icc 0 d, 0 < a t)
    (h₁ : IsScalarSol a u₁ p₁ d) (h₂ : IsScalarSol a u₂ p₂ d)
    (ht₀ : t₀ ∈ Icc 0 d) (hu : u₁ t₀ = u₂ t₀) (hp : p₁ t₀ = p₂ t₀) :
    ∀ t ∈ Icc 0 d, u₁ t = u₂ t ∧ p₁ t = p₂ t := by
  -- Forward uniqueness on [t0, d]
  have hfwd : EqOn (fun t => (u₁ t, p₁ t)) (fun t => (u₂ t, p₂ t)) (Icc t₀ d) := by
    refine linear_ode_unique_Icc ht₀.2 (fun t => matF (a t)) (fun _ => (0, 0))
      ((continuousOn_matF ha hapos).mono (Icc_subset_Icc_left ht₀.1))
      (fun t ht => by simpa using (h₁ t ⟨ht₀.1.trans ht.1, ht.2⟩).mono (Icc_subset_Icc_left ht₀.1))
      (fun t ht => by simpa using (h₂ t ⟨ht₀.1.trans ht.1, ht.2⟩).mono (Icc_subset_Icc_left ht₀.1))
      (Prod.ext hu hp : (u₁ t₀, p₁ t₀) = (u₂ t₀, p₂ t₀))
  -- Backward uniqueness on [0, t0] via s ↦ t0 - s
  have hbwd : EqOn (fun t => (u₁ t, p₁ t)) (fun t => (u₂ t, p₂ t)) (Icc 0 t₀) := by
    have hmap : MapsTo (fun s : ℝ => t₀ - s) (Icc 0 t₀) (Icc 0 d) :=
      fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
    have hrev_eq : EqOn (fun s => (u₁ (t₀ - s), p₁ (t₀ - s)))
        (fun s => (u₂ (t₀ - s), p₂ (t₀ - s))) (Icc 0 t₀) := by
      refine linear_ode_unique_Icc ht₀.1 (fun s => -(matF (a (t₀ - s)))) (fun _ => (0, 0))
        (((continuousOn_matF ha hapos).comp (continuousOn_const.sub continuousOn_id) hmap).neg)
        (fun s hs => ?_) (fun s hs => ?_) (by simpa using (Prod.ext hu hp : (u₁ t₀, p₁ t₀) = (u₂ t₀, p₂ t₀)))
      · have hrev : HasDerivWithinAt (fun r : ℝ => t₀ - r) (-1) (Icc 0 t₀) s := by
          have := (hasDerivWithinAt_const s (Icc 0 t₀) t₀).sub (hasDerivWithinAt_id s (Icc 0 t₀))
          rwa [zero_sub] at this
        have hcomp := HasDerivWithinAt.scomp (𝕜 := ℝ) s (h₁ (t₀ - s) (hmap hs)) hrev hmap
        rw [neg_one_smul] at hcomp; simpa [Function.comp_def] using hcomp
      · have hrev : HasDerivWithinAt (fun r : ℝ => t₀ - r) (-1) (Icc 0 t₀) s := by
          have := (hasDerivWithinAt_const s (Icc 0 t₀) t₀).sub (hasDerivWithinAt_id s (Icc 0 t₀))
          rwa [zero_sub] at this
        have hcomp := HasDerivWithinAt.scomp (𝕜 := ℝ) s (h₂ (t₀ - s) (hmap hs)) hrev hmap
        rw [neg_one_smul] at hcomp; simpa [Function.comp_def] using hcomp
    intro t ht
    have hmem : t₀ - t ∈ Icc 0 t₀ := ⟨sub_nonneg.mpr ht.2, sub_le_self t₀ ht.1⟩
    have := hrev_eq hmem
    simp only [sub_sub_cancel] at this
    exact this
  intro t ht
  by_cases hle : t₀ ≤ t
  · have := hfwd ⟨hle, ht.2⟩; exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · have := hbwd ⟨ht.1, (lt_of_not_ge hle).le⟩; exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- At a first zero T in (0, d] of a solution with u(0) > 0, we have p(T) < 0. -/
lemma scalarSol_p_neg_at_zero {a u p : ℝ → ℝ} {d T : ℝ} (hd : 0 < d)
    (ha : ContinuousOn a (Icc 0 d)) (hapos : ∀ t ∈ Icc 0 d, 0 < a t)
    (hsol : IsScalarSol a u p d) (hu0 : 0 < u 0)
    (hT : T ∈ Ioc 0 d) (hpos : ∀ t ∈ Ico 0 T, 0 < u t) (huT : u T = 0) :
    p T < 0 := by
  have hp_ne : p T ≠ 0 := by
    intro hpT
    have hzero : IsScalarSol a (fun _ => 0) (fun _ => 0) d := fun t _ => by
      have hc : HasDerivWithinAt (fun _ : ℝ => ((0 : ℝ), (0 : ℝ))) 0 (Icc 0 d) t :=
        hasDerivWithinAt_const t (Icc 0 d) ((0 : ℝ), (0 : ℝ))
      convert hc using 1; ext <;> simp
    have heq := scalarSol_unique_at hd.le ha hapos hsol hzero ⟨hT.1.le, hT.2⟩ huT hpT 0 ⟨le_rfl, hd.le⟩
    linarith [heq.1]
  have hp_le : p T ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have hud : HasDerivWithinAt u (a T * p T) (Icc 0 d) T := scalarSol_fst_deriv hsol T ⟨hT.1.le, hT.2⟩
    have hpos_d : 0 < a T * p T := mul_pos (hapos T ⟨hT.1.le, hT.2⟩) hgt
    -- u(T - h) < u(T) = 0 for small h > 0, contradicting hpos
    have hslope : Tendsto (fun t => (t - T)⁻¹ * (u t - u T)) (𝓝[Icc 0 d \ {T}] T) (𝓝 (a T * p T)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hud).congr (fun t => by simp [slope_def_field]; ring)
    have : (𝓝[Ico 0 T] T).NeBot := right_nhdsWithin_Ico_neBot hT.1
    have hsub : Ico 0 T ⊆ Icc 0 d \ {T} := fun t ht => ⟨⟨ht.1, ht.2.le.trans hT.2⟩, ht.2.ne⟩
    have hev := (hslope.mono_left (nhdsWithin_mono T hsub)).eventually (lt_mem_nhds hpos_d)
    obtain ⟨t, ht_pos, ht_mem⟩ := (hev.and self_mem_nhdsWithin).exists
    rw [huT, sub_zero] at ht_pos
    have hneg_t : t - T < 0 := sub_neg.mpr ht_mem.2
    have hneg : u t < 0 := by
      have := mul_lt_mul_of_neg_left ht_pos hneg_t
      rw [← mul_assoc, mul_inv_cancel₀ hneg_t.ne, one_mul, mul_zero] at this
      exact this
    linarith [hpos t ht_mem]
  exact lt_of_le_of_ne hp_le hp_ne

/-- Riccati bound: if p(0)/u(0) <= 1/2 and u > 0 on [0, T), then p(t)/u(t) <= 1/2 on [0, T). -/
lemma scalarSol_slope_le_half {a u p : ℝ → ℝ} {d T : ℝ}
    (hapos : ∀ t ∈ Icc 0 d, 0 < a t) (hsol : IsScalarSol a u p d)
    (hT : T ∈ Ioc 0 d) (hpos : ∀ t ∈ Ico 0 T, 0 < u t)
    (hinit : p 0 / u 0 ≤ 1 / 2) :
    ∀ t ∈ Ico 0 T, p t / u t ≤ 1 / 2 := by
  intro t₁ ht₁
  by_contra hgt
  push Not at hgt
  let q : ℝ → ℝ := fun t => p t / u t
  have hq_cont : ContinuousOn q (Icc 0 t₁) := by
    have ⟨huc, hpc⟩ := scalarSol_continuousOn hsol
    exact (hpc.mono (Icc_subset_Icc_right (ht₁.2.le.trans hT.2))).div
      (huc.mono (Icc_subset_Icc_right (ht₁.2.le.trans hT.2)))
      (fun t ht => (hpos t ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩).ne')
  -- Let t₀ = sSup {t ∈ [0, t₁] | q t ≤ 1/2}
  let S : Set ℝ := {t ∈ Icc 0 t₁ | q t ≤ 1 / 2}
  have hSne : S.Nonempty := ⟨0, ⟨le_rfl, ht₁.1⟩, hinit⟩
  have hSbdd : BddAbove S := ⟨t₁, fun t ht => ht.1.2⟩
  have hSclosed : IsClosed S :=
    hq_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hSclosed.csSup_mem hSne hSbdd
  have ht₀_lt : t₀ < t₁ := by
    rcases ht₀_mem.1.2.eq_or_lt with heq | hlt
    · rw [heq] at ht₀_mem; linarith [ht₀_mem.2]
    · exact hlt
  have hgt_after : ∀ t ∈ Ioc t₀ t₁, 1 / 2 < q t := by
    intro t ht
    by_contra hle
    push Not at hle
    have := le_csSup hSbdd ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩
    linarith [ht.1]
  have hqt₀ : q t₀ = 1 / 2 := by
    refine le_antisymm ht₀_mem.2 ?_
    have hlim : Tendsto q (𝓝[Ioc t₀ t₁] t₀) (𝓝 (q t₀)) :=
      (hq_cont t₀ ht₀_mem.1).mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht₀_mem.1.1))
    have : (𝓝[Ioc t₀ t₁] t₀).NeBot := left_nhdsWithin_Ioc_neBot ht₀_lt
    exact ge_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun t ht => (hgt_after t ht).le)
  have ht₀_Icc : t₀ ∈ Icc 0 d := ⟨ht₀_mem.1.1, ht₀_lt.le.trans (ht₁.2.le.trans hT.2)⟩
  have hut₀_pos : 0 < u t₀ := hpos t₀ ⟨ht₀_mem.1.1, ht₀_lt.trans ht₁.2⟩
  have hat₀_pos : 0 < a t₀ := hapos t₀ ht₀_Icc
  have hqd : HasDerivWithinAt q (a t₀ * (1 / 4 - 3 / (4 * a t₀ ^ 2) - (q t₀) ^ 2)) (Icc 0 d) t₀ := by
    have hud := scalarSol_fst_deriv hsol t₀ ht₀_Icc
    have hpd := scalarSol_snd_deriv hsol t₀ ht₀_Icc
    refine (hpd.div hud hut₀_pos.ne').congr_deriv ?_
    have hu_ne : u t₀ ≠ 0 := hut₀_pos.ne'
    have ha_ne : a t₀ ≠ 0 := hat₀_pos.ne'
    change ((a t₀ / 4 - 3 / (4 * a t₀)) * u t₀ * u t₀ - p t₀ * (a t₀ * p t₀)) / u t₀ ^ 2 =
      a t₀ * (1 / 4 - 3 / (4 * a t₀ ^ 2) - (p t₀ / u t₀) ^ 2)
    field_simp [hu_ne, ha_ne]
  have hneg_d : a t₀ * (1 / 4 - 3 / (4 * a t₀ ^ 2) - (q t₀) ^ 2) < 0 := by
    rw [hqt₀]
    have : 1 / 4 - 3 / (4 * a t₀ ^ 2) - (1 / 2 : ℝ) ^ 2 = -(3 / (4 * a t₀ ^ 2)) := by ring
    rw [this]
    have : 0 < 3 / (4 * a t₀ ^ 2) := by positivity
    nlinarith
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hqd
  have hsub : Ioc t₀ t₁ ⊆ Icc 0 d \ {t₀} :=
    fun t ht => ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2.trans (ht₁.2.le.trans hT.2)⟩, ht.1.ne'⟩
  have : (𝓝[Ioc t₀ t₁] t₀).NeBot := left_nhdsWithin_Ioc_neBot ht₀_lt
  have hev := (hslope.mono_left (nhdsWithin_mono t₀ hsub)).eventually (gt_mem_nhds hneg_d)
  obtain ⟨t, ht_neg, ht_mem⟩ := (hev.and self_mem_nhdsWithin).exists
  rw [slope_def_field] at ht_neg
  have hnum_pos : 0 < q t - q t₀ := by linarith [hgt_after t ht_mem]
  have hden_pos : 0 < t - t₀ := sub_pos.mpr ht_mem.1
  linarith [div_pos hnum_pos hden_pos]

/-- Positivity of the sensitivity kernel K(t) in Suragan's Lemma 2.1. -/
lemma kernel_pos {a u p ψ₁ ψ₂ : ℝ → ℝ} {d T t : ℝ} (_hd : 0 < d)
    (ha : ContinuousOn a (Icc 0 d)) (hapos : ∀ s ∈ Icc 0 d, 0 < a s)
    (hsol : IsScalarSol a u p d) (_hu0 : 0 < u 0) (hinit : p 0 / u 0 ≤ 1 / 2)
    (hT : T ∈ Ioc 0 d) (hpos : ∀ s ∈ Ico 0 T, 0 < u s)
    (hψ : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun r => (ψ₁ r, ψ₂ r))
        (matNegFT (a s) (ψ₁ s, ψ₂ s) + (-2 * a s * u s, 0)) (Icc 0 T) s)
    (hψT : ψ₁ T = 0 ∧ ψ₂ T = 0)
    (ht : t ∈ Ico 0 T) :
    0 < (u t) ^ 2 + (ψ₁ t * p t + ψ₂ t * ((1 / 4 + 3 / (4 * (a t) ^ 2)) * u t)) := by
  have ht_Icc : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
  have hsubT : Icc t T ⊆ Icc 0 d := fun s hs => ⟨ht.1.trans hs.1, hs.2.trans hT.2⟩
  have hsub0T : Icc 0 T ⊆ Icc 0 d := Icc_subset_Icc_right hT.2
  have hU_pos : 0 < u t := hpos t ht
  set U : ℝ := u t
  set L : ℝ := p t / u t
  have hL_le : L ≤ 1 / 2 := scalarSol_slope_le_half hapos hsol hT hpos hinit t ht
  have hat_pos : 0 < a t := hapos t ⟨ht.1, ht.2.le.trans hT.2⟩
  -- Build fundamental basis y, v on [t, T] solving u' = a*p, p' = (a/4 - 3/(4a))*u
  have ha_tT : ContinuousOn a (Icc t T) := ha.mono hsubT
  have hpos_tT : ∀ s ∈ Icc t T, 0 < a s := fun s hs => hapos s (hsubT hs)
  obtain ⟨Ypair, hYc, hY0, hYd⟩ := exists_linear_ode_on ht.2.le (fun s => matF (a s))
    (fun _ => (0, 0)) (1, L) (continuousOn_matF ha_tT hpos_tT) continuousOn_const
  obtain ⟨Vpair, hVc, hV0, hVd⟩ := exists_linear_ode_on ht.2.le (fun s => matF (a s))
    (fun _ => (0, 0)) (0, 1) (continuousOn_matF ha_tT hpos_tT) continuousOn_const
  let y : ℝ → ℝ := fun s => (Ypair s).1
  let yp : ℝ → ℝ := fun s => (Ypair s).2
  let v : ℝ → ℝ := fun s => (Vpair s).1
  let vp : ℝ → ℝ := fun s => (Vpair s).2
  have hy_d : ∀ s ∈ Icc t T, HasDerivWithinAt y (a s * yp s) (Icc t T) s :=
    fun s hs => by simpa [y, yp] using hasDerivWithinAt_fst' (hYd s hs)
  have hyp_d : ∀ s ∈ Icc t T, HasDerivWithinAt yp ((a s / 4 - 3 / (4 * a s)) * y s) (Icc t T) s :=
    fun s hs => by simpa [y, yp] using hasDerivWithinAt_snd' (hYd s hs)
  have hv_d : ∀ s ∈ Icc t T, HasDerivWithinAt v (a s * vp s) (Icc t T) s :=
    fun s hs => by simpa [v, vp] using hasDerivWithinAt_fst' (hVd s hs)
  have hvp_d : ∀ s ∈ Icc t T, HasDerivWithinAt vp ((a s / 4 - 3 / (4 * a s)) * v s) (Icc t T) s :=
    fun s hs => by simpa [v, vp] using hasDerivWithinAt_snd' (hVd s hs)
  have hy_t : y t = 1 := congrArg Prod.fst hY0
  have hyp_t : yp t = L := congrArg Prod.snd hY0
  have hv_t : v t = 0 := congrArg Prod.fst hV0
  have hvp_t : vp t = 1 := congrArg Prod.snd hV0
  -- Identify u = U * y on [t, T]
  have hu_eq : ∀ s ∈ Icc t T, u s = U * y s := by
    have heq : EqOn (fun s => (u s, p s)) (fun s => (U * y s, U * yp s)) (Icc t T) := by
      refine linear_ode_unique_Icc ht.2.le (fun s => matF (a s)) (fun _ => (0, 0))
        (continuousOn_matF ha_tT hpos_tT)
        (fun s hs => by simpa using (hsol s (hsubT hs)).mono hsubT)
        (fun s hs => by
          have hd := (hYd s hs).const_smul U
          refine hd.congr_deriv ?_
          ext <;> simp [y, yp] <;> ring)
        (Prod.ext (by simp [U, hy_t]) (by simp [U, L, hyp_t, mul_div_cancel₀ _ hU_pos.ne']))
    exact fun s hs => congrArg Prod.fst (heq hs)
  have hy_pos : ∀ s ∈ Ico t T, 0 < y s := by
    intro s hs
    have h1 := hpos s ⟨ht.1.trans hs.1, hs.2⟩
    rw [hu_eq s ⟨hs.1, hs.2.le⟩] at h1
    exact pos_of_mul_pos_right h1 hU_pos.le
  have hy_nn : ∀ s ∈ Icc t T, 0 ≤ y s := fun s hs => by
    rcases hs.2.eq_or_lt with heq | hlt
    · rw [heq]
      have hcont : ContinuousOn y (Icc t T) := fun r hr => (hy_d r hr).continuousWithinAt
      have hlim : Tendsto y (𝓝[Ico t T] T) (𝓝 (y T)) := (hcont T ⟨ht.2.le, le_rfl⟩).mono Ico_subset_Icc_self
      have : (𝓝[Ico t T] T).NeBot := right_nhdsWithin_Ico_neBot ht.2
      exact ge_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun r hr => (hy_pos r hr).le)
    · exact (hy_pos s ⟨hs.1, hlt⟩).le
  -- Wronskian y * vp - yp * v = 1 on [t, T]
  have hwronsk : ∀ s ∈ Icc t T, y s * vp s - yp s * v s = 1 := by
    have hd0 : ∀ s ∈ Icc t T, HasDerivWithinAt (fun r => y r * vp r - yp r * v r) 0 (Icc t T) s := by
      intro s hs
      exact (((hy_d s hs).mul (hvp_d s hs)).sub ((hyp_d s hs).mul (hv_d s hs))).congr_deriv (by ring)
    have hmono1 : MonotoneOn (fun r => y r * vp r - yp r * v r) (Icc t T) :=
      monotoneOn_Icc_hd hd0 (fun _ _ => le_rfl)
    have hmono2 : AntitoneOn (fun r => y r * vp r - yp r * v r) (Icc t T) :=
      antitoneOn_Icc_hd hd0 (fun _ _ => le_rfl)
    intro s hs
    have h1 := hmono1 ⟨le_rfl, ht.2.le⟩ hs hs.1
    have h2 := hmono2 ⟨le_rfl, ht.2.le⟩ hs hs.1
    have hval0 : y t * vp t - yp t * v t = 1 := by simp [hy_t, hvp_t, hyp_t, hv_t]
    linarith
  -- v / y = ∫_t^s a / y^2 on [t, T)
  have hvy_eq : ∀ s ∈ Ico t T, v s / y s = ∫ x in t..s, a x / (y x) ^ 2 := by
    intro s hs
    have hd : ∀ r ∈ Icc t s, HasDerivWithinAt (fun x => v x / y x) (a r / (y r) ^ 2) (Icc t s) r := by
      intro r hr
      have hrm : r ∈ Ico t T := ⟨hr.1, lt_of_le_of_lt hr.2 hs.2⟩
      have h1 := ((hv_d r ⟨hr.1, hrm.2.le⟩).div (hy_d r ⟨hr.1, hrm.2.le⟩) (hy_pos r hrm).ne').mono
        (Icc_subset_Icc_right hs.2.le)
      refine h1.congr_deriv ?_
      have hw := hwronsk r ⟨hr.1, hrm.2.le⟩
      have hyne : y r ≠ 0 := (hy_pos r hrm).ne'
      field_simp [hyne]
      rw [show vp r * y r - v r * yp r = y r * vp r - yp r * v r by ring, hw, mul_one]
    have hint : IntervalIntegrable (fun x => a x / (y x) ^ 2) volume t s := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs.1]
      have hyc : ContinuousOn y (Icc t T) := fun r hr => (hy_d r hr).continuousWithinAt
      exact (ha_tT.mono (Icc_subset_Icc_right hs.2.le)).div
        ((hyc.mono (Icc_subset_Icc_right hs.2.le)).pow 2)
        (fun r hr => pow_ne_zero 2 (hy_pos r ⟨hr.1, lt_of_le_of_lt hr.2 hs.2⟩).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (fun r hr => (hd r hr).continuousWithinAt)
      (fun r hr => (hd r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
      hint
    simpa [hv_t, hy_t] using hftc.symm
  have hv_pos : ∀ s ∈ Ioo t T, 0 < v s := by
    intro s hs
    have heq := hvy_eq s ⟨hs.1.le, hs.2⟩
    have hcont_f : ContinuousOn (fun x => a x / (y x) ^ 2) (Icc t s) :=
      have hyc : ContinuousOn y (Icc t T) := fun r hr => (hy_d r hr).continuousWithinAt
      (ha_tT.mono (Icc_subset_Icc_right hs.2.le)).div
        ((hyc.mono (Icc_subset_Icc_right hs.2.le)).pow 2)
        (fun r hr => pow_ne_zero 2 (hy_pos r ⟨hr.1, lt_of_le_of_lt hr.2 hs.2⟩).ne')
    have hint_pos : 0 < ∫ x in t..s, a x / (y x) ^ 2 :=
      intervalIntegral.integral_pos hs.1 hcont_f
        (fun x hx => div_nonneg (hpos_tT x ⟨hx.1.le, hx.2.trans hs.2.le⟩).le (sq_nonneg _))
        ⟨t, ⟨le_rfl, hs.1.le⟩, div_pos (hpos_tT t ⟨le_rfl, ht.2.le⟩) (by simp [hy_t])⟩
    rw [← heq] at hint_pos
    have h1 : 0 < v s / y s * y s := mul_pos hint_pos (hy_pos s ⟨hs.1.le, hs.2⟩)
    rwa [div_mul_cancel₀ _ (hy_pos s ⟨hs.1.le, hs.2⟩).ne'] at h1
  have hv_nn : ∀ s ∈ Icc t T, 0 ≤ v s := fun s hs => by
    rcases hs.1.eq_or_lt with h1e | h1
    · rw [← h1e, hv_t]
    · rcases hs.2.eq_or_lt with h2e | h2
      · rw [h2e]
        have hcont : ContinuousOn v (Icc t T) := fun r hr => (hv_d r hr).continuousWithinAt
        have : (𝓝[Ioo t T] T).NeBot := right_nhdsWithin_Ioo_neBot ht.2
        exact ge_of_tendsto ((hcont T ⟨ht.2.le, le_rfl⟩).mono Ioo_subset_Icc_self)
          (eventually_of_mem self_mem_nhdsWithin fun r hr => (hv_pos r hr).le)
      · exact (hv_pos s ⟨h1, h2⟩).le
  -- Adjoint identity: ψ(t) · Z(t) = 2 ∫_t^T a u Z_1
  set B0 : ℝ := 1 / 4 - L ^ 2
  set c2 : ℝ := B0 + 3 / (4 * (a t) ^ 2)
  let Z1 : ℝ → ℝ := fun s => U * (L * y s + c2 * v s)
  let Z2 : ℝ → ℝ := fun s => U * (L * yp s + c2 * vp s)
  have hZ_d : ∀ s ∈ Icc t T,
      HasDerivWithinAt Z1 (a s * Z2 s) (Icc t T) s ∧
      HasDerivWithinAt Z2 ((a s / 4 - 3 / (4 * a s)) * Z1 s) (Icc t T) s := by
    intro s hs
    constructor
    · exact ((((hy_d s hs).const_mul L).add ((hv_d s hs).const_mul c2)).const_mul U).congr_deriv (by
        change U * (L * (a s * yp s) + c2 * (a s * vp s)) = a s * (U * (L * yp s + c2 * vp s))
        ring)
    · exact ((((hyp_d s hs).const_mul L).add ((hvp_d s hs).const_mul c2)).const_mul U).congr_deriv (by
        change U * (L * ((a s / 4 - 3 / (4 * a s)) * y s) + c2 * ((a s / 4 - 3 / (4 * a s)) * v s)) =
          (a s / 4 - 3 / (4 * a s)) * (U * (L * y s + c2 * v s))
        ring)
  have hZ_t : Z1 t = p t ∧ Z2 t = (1 / 4 + 3 / (4 * (a t) ^ 2)) * U := by
    constructor
    · change U * (L * y t + c2 * v t) = p t
      rw [hy_t, hv_t, mul_one, mul_zero, add_zero]
      exact mul_div_cancel₀ _ hU_pos.ne'
    · change U * (L * yp t + c2 * vp t) = (1 / 4 + 3 / (4 * (a t) ^ 2)) * U
      rw [hyp_t, hvp_t, mul_one]; simp only [c2, B0]; ring
  have hadj_eq : ψ₁ t * Z1 t + ψ₂ t * Z2 t = 2 * ∫ s in t..T, a s * u s * Z1 s := by
    have hψ1_d : ∀ s ∈ Icc t T,
        HasDerivWithinAt ψ₁ (-(a s / 4 - 3 / (4 * a s)) * ψ₂ s - 2 * a s * u s) (Icc t T) s :=
      fun s hs => by
        have := (hasDerivWithinAt_fst' (hψ s ⟨ht.1.trans hs.1, hs.2⟩)).mono (Icc_subset_Icc_left ht.1)
        simpa [sub_eq_add_neg] using this
    have hψ2_d : ∀ s ∈ Icc t T,
        HasDerivWithinAt ψ₂ (-a s * ψ₁ s) (Icc t T) s :=
      fun s hs => by
        have := (hasDerivWithinAt_snd' (hψ s ⟨ht.1.trans hs.1, hs.2⟩)).mono (Icc_subset_Icc_left ht.1)
        simpa using this
    have hdot_d : ∀ s ∈ Icc t T,
        HasDerivWithinAt (fun r => ψ₁ r * Z1 r + ψ₂ r * Z2 r) (-2 * a s * u s * Z1 s) (Icc t T) s := by
      intro s hs
      exact (((hψ1_d s hs).mul (hZ_d s hs).1).add ((hψ2_d s hs).mul (hZ_d s hs).2)).congr_deriv (by ring)
    have hint_dot : IntervalIntegrable (fun s => -2 * a s * u s * Z1 s) volume t T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.2.le]
      exact (((continuousOn_const.mul ha_tT).mul
        ((scalarSol_continuousOn hsol).1.mono hsubT)).mul
        (fun s hs => (hZ_d s hs).1.continuousWithinAt))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le
      (fun s hs => (hdot_d s hs).continuousWithinAt)
      (fun s hs => (hdot_d s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      hint_dot
    simp only [hψT.1, hψT.2, zero_mul, add_zero, zero_sub] at hftc
    have hneg : ∫ s in t..T, -2 * a s * u s * Z1 s = -(2 * ∫ s in t..T, a s * u s * Z1 s) := by
      have : (fun s => -2 * a s * u s * Z1 s) = fun s => -(2 * (a s * u s * Z1 s)) := by ext s; ring
      rw [this, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    linarith
  -- Rewrite K(t) = U^2 * (S + (3 / (2 * a(t)^2)) * ∫_t^T a y v)
  let σ : ℝ → ℝ := fun s => ∫ x in t..s, a x
  have hσ_d : ∀ s ∈ Icc t T, HasDerivWithinAt σ (a s) (Icc t T) s :=
    fun s hs => hasDerivWithinAt_integral_Icc ht.2.le ha_tT hs
  have hσ_t : σ t = 0 := by simp [σ]
  have hσ_nn : ∀ s ∈ Icc t T, 0 ≤ σ s := fun s hs =>
    intervalIntegral.integral_nonneg hs.1 (fun x hx => (hpos_tT x ⟨hx.1, hx.2.trans hs.2⟩).le)
  have hσ_pos : ∀ s ∈ Ioc t T, 0 < σ s := fun s hs =>
    intervalIntegral.integral_pos hs.1 (ha_tT.mono (Icc_subset_Icc_right hs.2))
      (fun x hx => (hpos_tT x ⟨hx.1.le, hx.2.trans hs.2⟩).le)
      ⟨t, ⟨le_rfl, hs.1.le⟩, hat_pos⟩
  -- Comparison functions Y0, V0
  let Y0 : ℝ → ℝ := fun s => Real.cosh (σ s / 2) + 2 * L * Real.sinh (σ s / 2)
  let Y0p : ℝ → ℝ := fun s => (1 / 2) * Real.sinh (σ s / 2) + L * Real.cosh (σ s / 2)
  let V0 : ℝ → ℝ := fun s => 2 * Real.sinh (σ s / 2)
  let V0p : ℝ → ℝ := fun s => Real.cosh (σ s / 2)
  have hY0_d : ∀ s ∈ Icc t T, HasDerivWithinAt Y0 (a s * Y0p s) (Icc t T) s := by
    intro s hs
    have hsh := (Real.hasDerivAt_sinh (σ s / 2)).comp_hasDerivWithinAt s ((hσ_d s hs).div_const 2)
    have hch := (Real.hasDerivAt_cosh (σ s / 2)).comp_hasDerivWithinAt s ((hσ_d s hs).div_const 2)
    exact (hch.add (hsh.const_mul (2 * L))).congr_deriv (by
      change Real.sinh (σ s / 2) * (a s / 2) + 2 * L * (Real.cosh (σ s / 2) * (a s / 2)) =
        a s * ((1 / 2) * Real.sinh (σ s / 2) + L * Real.cosh (σ s / 2))
      ring)
  have hY0p_d : ∀ s ∈ Icc t T, HasDerivWithinAt Y0p (a s / 4 * Y0 s) (Icc t T) s := by
    intro s hs
    have hsh := (Real.hasDerivAt_sinh (σ s / 2)).comp_hasDerivWithinAt s ((hσ_d s hs).div_const 2)
    have hch := (Real.hasDerivAt_cosh (σ s / 2)).comp_hasDerivWithinAt s ((hσ_d s hs).div_const 2)
    exact ((hsh.const_mul (1 / 2)).add (hch.const_mul L)).congr_deriv (by
      change (1 / 2) * (Real.cosh (σ s / 2) * (a s / 2)) + L * (Real.sinh (σ s / 2) * (a s / 2)) =
        a s / 4 * (Real.cosh (σ s / 2) + 2 * L * Real.sinh (σ s / 2))
      ring)
  have hV0_d : ∀ s ∈ Icc t T, HasDerivWithinAt V0 (a s * V0p s) (Icc t T) s := by
    intro s hs
    have hsh := (Real.hasDerivAt_sinh (σ s / 2)).comp_hasDerivWithinAt s ((hσ_d s hs).div_const 2)
    exact (hsh.const_mul 2).congr_deriv (by
      change 2 * (Real.cosh (σ s / 2) * (a s / 2)) = a s * Real.cosh (σ s / 2)
      ring)
  have hV0p_d : ∀ s ∈ Icc t T, HasDerivWithinAt V0p (a s / 4 * V0 s) (Icc t T) s := by
    intro s hs
    have hch := (Real.hasDerivAt_cosh (σ s / 2)).comp_hasDerivWithinAt s ((hσ_d s hs).div_const 2)
    exact hch.congr_deriv (by
      change Real.sinh (σ s / 2) * (a s / 2) = a s / 4 * (2 * Real.sinh (σ s / 2))
      ring)
  have hY0_t : Y0 t = 1 := by simp [Y0, hσ_t]
  have hY0p_t : Y0p t = L := by simp [Y0p, hσ_t]
  have hV0_t : V0 t = 0 := by simp [V0, hσ_t]
  have hV0p_t : V0p t = 1 := by simp [V0p, hσ_t]
  have hY0p_eq : ∀ s, Y0p s = L * Y0 s + B0 * V0 s := by
    intro s; simp only [Y0p, Y0, V0, B0]; ring
  have hY0_cont : ContinuousOn Y0 (Icc t T) := fun s hs => (hY0_d s hs).continuousWithinAt
  have hY0p_cont : ContinuousOn Y0p (Icc t T) := fun s hs => (hY0p_d s hs).continuousWithinAt
  have hV0_cont : ContinuousOn V0 (Icc t T) := fun s hs => (hV0_d s hs).continuousWithinAt
  have hV0_pos : ∀ s ∈ Ioc t T, 0 < V0 s := fun s hs => by
    simp only [V0]
    exact mul_pos two_pos (Real.sinh_pos_iff.mpr (by linarith [hσ_pos s hs]))
  -- Prove Y0 > 0 on [t, T) and y ≤ Y0 on [t, T]
  have hY0_pos : ∀ s ∈ Ico t T, 0 < Y0 s := by
    by_contra hnot
    push Not at hnot
    obtain ⟨s₀, hs₀, hY0_le⟩ := hnot
    set S0 : Set ℝ := {s ∈ Icc t s₀ | Y0 s ≤ 0}
    have hS0ne : S0.Nonempty := ⟨s₀, ⟨hs₀.1, le_rfl⟩, hY0_le⟩
    have hS0bdd : BddBelow S0 := ⟨t, fun s hs => hs.1.1⟩
    have hS0cl : IsClosed S0 :=
      (hY0_cont.mono (Icc_subset_Icc_right hs₀.2.le)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set s₁ : ℝ := sInf S0
    have hs₁_mem : s₁ ∈ S0 := hS0cl.csInf_mem hS0ne hS0bdd
    have hs₁_gt : t < s₁ := by
      rcases hs₁_mem.1.1.eq_or_lt with heq | hlt
      · rw [← heq] at hs₁_mem; linarith [hs₁_mem.2, hY0_t]
      · exact hlt
    have hY0_pos_pre : ∀ s ∈ Ico t s₁, 0 < Y0 s := by
      intro s hs
      by_contra hle; push Not at hle
      have := csInf_le hS0bdd ⟨⟨hs.1, hs.2.le.trans hs₁_mem.1.2⟩, hle⟩
      linarith [hs.2]
    have hWY_d : ∀ s ∈ Icc t s₁,
        HasDerivWithinAt (fun r => Y0 r * yp r - Y0p r * y r) (-(3 / (4 * a s)) * Y0 s * y s) (Icc t s₁) s := by
      intro s hs
      have hsm : s ∈ Icc t T := ⟨hs.1, hs.2.trans (hs₁_mem.1.2.trans hs₀.2.le)⟩
      refine ((((hY0_d s hsm).mul (hyp_d s hsm)).sub ((hY0p_d s hsm).mul (hy_d s hsm))).mono
        (Icc_subset_Icc_right (hs₁_mem.1.2.trans hs₀.2.le))).congr_deriv ?_
      have ha_ne : a s ≠ 0 := (hpos_tT s hsm).ne'
      field_simp [ha_ne]; ring
    have hWY_np : ∀ s ∈ Ico t s₁, Y0 s * yp s - Y0p s * y s ≤ 0 := by
      have hanti := antitoneOn_Icc_hd hWY_d (fun s hi => by
        have hsm : s ∈ Icc t T := ⟨hi.1.le, hi.2.le.trans (hs₁_mem.1.2.trans hs₀.2.le)⟩
        have ha_pos := hpos_tT s hsm
        have h1 := hY0_pos_pre s ⟨hi.1.le, hi.2⟩
        have h2 := hy_pos s ⟨hi.1.le, lt_of_lt_of_le hi.2 hs₁_mem.1.2 |>.trans hs₀.2⟩
        have h3 : 0 ≤ 3 / (4 * a s) * Y0 s * y s := by positivity
        linarith)
      intro s hs
      have := hanti ⟨le_rfl, hs₁_gt.le⟩ ⟨hs.1, hs.2.le⟩ hs.1
      simpa [hY0_t, hyp_t, hY0p_t, hy_t] using this
    have hratio_anti : AntitoneOn (fun s => y s / Y0 s) (Ico t s₁) := by
      refine antitoneOn_Ico_hd
        (fun s hs =>
          let hsm : s ∈ Icc t T := ⟨hs.1, hs.2.le.trans (hs₁_mem.1.2.trans hs₀.2.le)⟩
          (((hy_d s hsm).div (hY0_d s hsm) (hY0_pos_pre s hs).ne').mono
            (fun r hr => ⟨hr.1, hr.2.le.trans (hs₁_mem.1.2.trans hs₀.2.le)⟩)).continuousWithinAt)
        (fun s hi => by
          have hsm : s ∈ Icc t T := ⟨hi.1.le, hi.2.le.trans (hs₁_mem.1.2.trans hs₀.2.le)⟩
          exact ((hy_d s hsm).div (hY0_d s hsm) (hY0_pos_pre s ⟨hi.1.le, hi.2⟩).ne').hasDerivAt
            (Icc_mem_nhds hi.1 (lt_of_lt_of_le hi.2 (hs₁_mem.1.2.trans hs₀.2.le))))
        (fun s hi => by
          have hsm : s ∈ Icc t T := ⟨hi.1.le, hi.2.le.trans (hs₁_mem.1.2.trans hs₀.2.le)⟩
          have hw := hWY_np s ⟨hi.1.le, hi.2⟩
          have ha_pos := hpos_tT s hsm
          have hnum : a s * yp s * Y0 s - y s * (a s * Y0p s) = a s * (Y0 s * yp s - Y0p s * y s) := by ring
          rw [hnum]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha_pos.le hw) (sq_nonneg _))
    have hy_le_pre : ∀ s ∈ Ico t s₁, y s ≤ Y0 s := fun s hs => by
      have := hratio_anti ⟨le_rfl, hs₁_gt⟩ hs hs.1
      simp only [hy_t, hY0_t, div_one] at this
      exact (div_le_one (hY0_pos_pre s hs)).mp this
    have : (𝓝[Ico t s₁] s₁).NeBot := right_nhdsWithin_Ico_neBot hs₁_gt
    have hy_cont : ContinuousOn y (Icc t T) := fun s hs => (hy_d s hs).continuousWithinAt
    have hlim_sub : Tendsto (fun s => Y0 s - y s) (𝓝[Ico t s₁] s₁) (𝓝 (Y0 s₁ - y s₁)) :=
      ((hY0_cont s₁ ⟨hs₁_gt.le, hs₁_mem.1.2.trans hs₀.2.le⟩).sub
        (hy_cont s₁ ⟨hs₁_gt.le, hs₁_mem.1.2.trans hs₀.2.le⟩)).mono
        (fun s hs => ⟨hs.1, hs.2.le.trans (hs₁_mem.1.2.trans hs₀.2.le)⟩)
    have hge := ge_of_tendsto hlim_sub (eventually_of_mem self_mem_nhdsWithin fun s hs => sub_nonneg.mpr (hy_le_pre s hs))
    have hy_s1_pos : 0 < y s₁ := hy_pos s₁ ⟨hs₁_gt.le, lt_of_le_of_lt hs₁_mem.1.2 hs₀.2⟩
    linarith [hs₁_mem.2]
  have hy_le_Y0 : ∀ s ∈ Ico t T, y s ≤ Y0 s := by
    have hWY_d : ∀ s ∈ Icc t T,
        HasDerivWithinAt (fun r => Y0 r * yp r - Y0p r * y r) (-(3 / (4 * a s)) * Y0 s * y s) (Icc t T) s := by
      intro s hs
      refine (((hY0_d s hs).mul (hyp_d s hs)).sub ((hY0p_d s hs).mul (hy_d s hs))).congr_deriv ?_
      have ha_ne : a s ≠ 0 := (hpos_tT s hs).ne'
      field_simp [ha_ne]; ring
    have hanti := antitoneOn_Icc_hd hWY_d (fun s hi => by
      have ha_pos := hpos_tT s (Ioo_subset_Icc_self hi)
      have h1 := hY0_pos s ⟨hi.1.le, hi.2⟩
      have h2 := hy_pos s ⟨hi.1.le, hi.2⟩
      have h3 : 0 ≤ 3 / (4 * a s) * Y0 s * y s := by positivity
      linarith)
    have hWY_np : ∀ s ∈ Ico t T, Y0 s * yp s - Y0p s * y s ≤ 0 := fun s hs => by
      have := hanti ⟨le_rfl, ht.2.le⟩ ⟨hs.1, hs.2.le⟩ hs.1
      simpa [hY0_t, hyp_t, hY0p_t, hy_t] using this
    have hratio_anti : AntitoneOn (fun s => y s / Y0 s) (Ico t T) := by
      refine antitoneOn_Ico_hd
        (fun s hs => (((hy_d s (Ico_subset_Icc_self hs)).div (hY0_d s (Ico_subset_Icc_self hs))
          (hY0_pos s hs).ne').mono Ico_subset_Icc_self).continuousWithinAt)
        (fun s hi => ((hy_d s (Ioo_subset_Icc_self hi)).div (hY0_d s (Ioo_subset_Icc_self hi))
          (hY0_pos s ⟨hi.1.le, hi.2⟩).ne').hasDerivAt (Icc_mem_nhds hi.1 hi.2))
        (fun s hi => by
          have hw := hWY_np s ⟨hi.1.le, hi.2⟩
          have ha_pos := hpos_tT s (Ioo_subset_Icc_self hi)
          have hnum : a s * yp s * Y0 s - y s * (a s * Y0p s) = a s * (Y0 s * yp s - Y0p s * y s) := by ring
          rw [hnum]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha_pos.le hw) (sq_nonneg _))
    intro s hs
    have := hratio_anti ⟨le_rfl, ht.2⟩ hs hs.1
    simp only [hy_t, hY0_t, div_one] at this
    exact (div_le_one (hY0_pos s hs)).mp this
  -- Prove v ≤ V0 on [t, T)
  have hv_le_V0 : ∀ s ∈ Ico t T, v s ≤ V0 s := by
    have hWV_d : ∀ s ∈ Icc t T,
        HasDerivWithinAt (fun r => V0 r * vp r - V0p r * v r) (-(3 / (4 * a s)) * V0 s * v s) (Icc t T) s := by
      intro s hs
      refine (((hV0_d s hs).mul (hvp_d s hs)).sub ((hV0p_d s hs).mul (hv_d s hs))).congr_deriv ?_
      have ha_ne : a s ≠ 0 := (hpos_tT s hs).ne'
      field_simp [ha_ne]; ring
    have hanti := antitoneOn_Icc_hd hWV_d (fun s hi => by
      have ha_pos := hpos_tT s (Ioo_subset_Icc_self hi)
      have h1 := hV0_pos s ⟨hi.1, hi.2.le⟩
      have h2 := hv_pos s hi
      have h3 : 0 ≤ 3 / (4 * a s) * V0 s * v s := by positivity
      linarith)
    have hWV_np : ∀ s ∈ Ico t T, V0 s * vp s - V0p s * v s ≤ 0 := fun s hs => by
      have := hanti ⟨le_rfl, ht.2.le⟩ ⟨hs.1, hs.2.le⟩ hs.1
      simpa [hV0_t, hvp_t, hV0p_t, hv_t] using this
    have hratio_anti : AntitoneOn (fun s => v s / V0 s) (Ioo t T) := by
      refine antitoneOn_Ioo_hd
        (fun s hs => (((hv_d s (Ioo_subset_Icc_self hs)).div (hV0_d s (Ioo_subset_Icc_self hs))
          (hV0_pos s ⟨hs.1, hs.2.le⟩).ne').mono Ioo_subset_Icc_self).continuousWithinAt)
        (fun s hi => ((hv_d s (Ioo_subset_Icc_self hi)).div (hV0_d s (Ioo_subset_Icc_self hi))
          (hV0_pos s ⟨hi.1, hi.2.le⟩).ne').hasDerivAt (Icc_mem_nhds hi.1 hi.2))
        (fun s hi => by
          have hw := hWV_np s ⟨hi.1.le, hi.2⟩
          have ha_pos := hpos_tT s (Ioo_subset_Icc_self hi)
          have hnum : a s * vp s * V0 s - v s * (a s * V0p s) = a s * (V0 s * vp s - V0p s * v s) := by ring
          rw [hnum]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha_pos.le hw) (sq_nonneg _))
    -- Limit of v(s)/V0(s) as s -> t+ is 1
    have hlim_one : Tendsto (fun s => v s / V0 s) (𝓝[Ioo t T] t) (𝓝 1) := by
      have hv_sl : Tendsto (fun s => (v s - v t) / (s - t)) (𝓝[Ioo t T] t) (𝓝 (a t)) := by
        have h := (hasDerivWithinAt_iff_tendsto_slope.mp (hv_d t ⟨le_rfl, ht.2.le⟩)).mono_left
          (nhdsWithin_mono t fun s hs => ⟨Ioo_subset_Icc_self hs, hs.1.ne'⟩)
        rw [hvp_t, mul_one] at h
        exact h.congr (fun s => by simp [slope_def_field])
      have hV0_sl : Tendsto (fun s => (V0 s - V0 t) / (s - t)) (𝓝[Ioo t T] t) (𝓝 (a t)) := by
        have h := (hasDerivWithinAt_iff_tendsto_slope.mp (hV0_d t ⟨le_rfl, ht.2.le⟩)).mono_left
          (nhdsWithin_mono t fun s hs => ⟨Ioo_subset_Icc_self hs, hs.1.ne'⟩)
        rw [hV0p_t, mul_one] at h
        exact h.congr (fun s => by simp [slope_def_field])
      have hdiv := hv_sl.div hV0_sl hat_pos.ne'
      rw [div_self hat_pos.ne'] at hdiv
      refine hdiv.congr' (eventually_of_mem self_mem_nhdsWithin fun s hs => ?_)
      simp only [hv_t, hV0_t, sub_zero]
      exact div_div_div_cancel_right₀ (sub_pos.mpr hs.1).ne' _ _
    intro s hs
    rcases hs.1.eq_or_lt with h1e | hgt
    · rw [← h1e, hv_t, hV0_t]
    · have : (𝓝[Ioo t T] t).NeBot := left_nhdsWithin_Ioo_neBot ht.2
      have hle1 : v s / V0 s ≤ 1 := by
        refine ge_of_tendsto hlim_one ?_
        filter_upwards [mem_nhdsWithin.mpr ⟨Iio s, isOpen_Iio, hgt, fun r hr => (⟨hr.2.1, hr.1⟩ : r ∈ Ioo t s)⟩] with r hr
        exact hratio_anti ⟨hr.1, hr.2.trans hs.2⟩ ⟨hgt, hs.2⟩ hr.2.le
      exact (div_le_one (hV0_pos s ⟨hgt, hs.2.le⟩)).mp hle1
  -- Show S := 1 + 2 ∫_t^T a (L y^2 + B0 y v) >= 0 in 3 cases
  let intS : ℝ → ℝ := fun s => a s * (L * (y s) ^ 2 + B0 * y s * v s)
  have hintS : IntervalIntegrable intS volume t T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.2.le]
    have hyc : ContinuousOn y (Icc t T) := fun s hs => (hy_d s hs).continuousWithinAt
    have hvc : ContinuousOn v (Icc t T) := fun s hs => (hv_d s hs).continuousWithinAt
    exact ha_tT.mul ((continuousOn_const.mul (hyc.pow 2)).add
      ((continuousOn_const.mul hyc).mul hvc))
  have hS_nn : 0 ≤ 1 + 2 * ∫ s in t..T, intS s := by
    -- Helper: ∫_t^T 2 * a * Y0 * Y0p = Y0(T)^2 - 1
    have hY0sq_int : 2 * ∫ s in t..T, a s * Y0 s * Y0p s = (Y0 T) ^ 2 - 1 := by
      have hd : ∀ s ∈ Icc t T, HasDerivWithinAt (fun r => (Y0 r) ^ 2) (2 * (a s * Y0 s * Y0p s)) (Icc t T) s := by
        intro s hs
        exact ((hY0_d s hs).pow 2).congr_deriv (by ring)
      have hi : IntervalIntegrable (fun s => 2 * (a s * Y0 s * Y0p s)) volume t T := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht.2.le]
        exact continuousOn_const.mul ((ha_tT.mul hY0_cont).mul hY0p_cont)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le
        (fun s hs => (hd s hs).continuousWithinAt)
        (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
        hi
      rw [← intervalIntegral.integral_const_mul, hftc, hY0_t]; ring
    by_cases hL0 : 0 ≤ L
    · -- Case 1: 0 ≤ L ≤ 1/2
      have hB0_nn : 0 ≤ B0 := by
        have hfac : B0 = (1 / 2 - L) * (1 / 2 + L) := by dsimp only [B0]; ring
        rw [hfac]; exact mul_nonneg (by linarith) (by linarith)
      have hge0 : 0 ≤ ∫ s in t..T, intS s :=
        intervalIntegral.integral_nonneg ht.2.le fun s hs => by
          have ha_nn := (hpos_tT s hs).le
          have hy_n := hy_nn s hs
          have hv_n := hv_nn s hs
          simp only [intS]; positivity
      linarith
    · push Not at hL0
      by_cases hLm : L ≤ -1 / 2
      · -- Case 2: L ≤ -1/2
        have hB0_np : B0 ≤ 0 := by
          have hfac : B0 = (1 / 2 - L) * (1 / 2 + L) := by dsimp only [B0]; ring
          rw [hfac]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        have hmono : ∫ s in t..T, a s * Y0 s * Y0p s ≤ ∫ s in t..T, intS s := by
          have hhi : IntervalIntegrable (fun s => a s * Y0 s * Y0p s) volume t T := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [uIcc_of_le ht.2.le]
            exact (ha_tT.mul hY0_cont).mul hY0p_cont
          have hy_le_T : ∀ s ∈ Icc t T, y s ≤ Y0 s := fun s hs => by
            rcases hs.2.eq_or_lt with heq | hlt
            · rw [heq]
              have : (𝓝[Ico t T] T).NeBot := right_nhdsWithin_Ico_neBot ht.2
              have hyc : ContinuousOn y (Icc t T) := fun r hr => (hy_d r hr).continuousWithinAt
              have hsub := ge_of_tendsto (((hY0_cont T ⟨ht.2.le, le_rfl⟩).sub (hyc T ⟨ht.2.le, le_rfl⟩)).mono Ico_subset_Icc_self)
                (eventually_of_mem self_mem_nhdsWithin fun r hr => sub_nonneg.mpr (hy_le_Y0 r hr))
              exact sub_nonneg.mp hsub
            · exact hy_le_Y0 s ⟨hs.1, hlt⟩
          have hv_le_T : ∀ s ∈ Icc t T, v s ≤ V0 s := fun s hs => by
            rcases hs.2.eq_or_lt with heq | hlt
            · rw [heq]
              have : (𝓝[Ico t T] T).NeBot := right_nhdsWithin_Ico_neBot ht.2
              have hvc : ContinuousOn v (Icc t T) := fun r hr => (hv_d r hr).continuousWithinAt
              have hsub := ge_of_tendsto (((hV0_cont T ⟨ht.2.le, le_rfl⟩).sub (hvc T ⟨ht.2.le, le_rfl⟩)).mono Ico_subset_Icc_self)
                (eventually_of_mem self_mem_nhdsWithin fun r hr => sub_nonneg.mpr (hv_le_V0 r hr))
              exact sub_nonneg.mp hsub
            · exact hv_le_V0 s ⟨hs.1, hlt⟩
          have hY0_nn_T : ∀ s ∈ Icc t T, 0 ≤ Y0 s := fun s hs => (hy_nn s hs).trans (hy_le_T s hs)
          refine intervalIntegral.integral_mono_on ht.2.le hhi hintS fun s hs => ?_
          have hy1 := hy_le_T s hs
          have hv1 := hv_le_T s hs
          have hy0 := hy_nn s hs
          have hv0 := hv_nn s hs
          have ha_nn := (hpos_tT s hs).le
          have hY0n := hY0_nn_T s hs
          simp only [intS, hY0p_eq]
          have h1 : L * (Y0 s) ^ 2 ≤ L * (y s) ^ 2 :=
            mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hy0 hy1 2) hL0.le
          have h2 : B0 * (Y0 s * V0 s) ≤ B0 * (y s * v s) :=
            mul_le_mul_of_nonpos_left (mul_le_mul hy1 hv1 hv0 hY0n) hB0_np
          have hsum : L * (Y0 s) ^ 2 + B0 * (Y0 s * V0 s) ≤ L * (y s) ^ 2 + B0 * (y s * v s) :=
            add_le_add h1 h2
          calc a s * Y0 s * (L * Y0 s + B0 * V0 s)
              = a s * (L * (Y0 s) ^ 2 + B0 * (Y0 s * V0 s)) := by ring
            _ ≤ a s * (L * (y s) ^ 2 + B0 * (y s * v s)) := mul_le_mul_of_nonneg_left hsum ha_nn
            _ = a s * (L * (y s) ^ 2 + B0 * y s * v s) := by ring
        linarith [sq_nonneg (Y0 T)]
      · -- Case 3: -1/2 < L < 0
        push Not at hLm
        have hB0_pos : 0 < B0 := by
          have hfac : B0 = (1 / 2 - L) * (1 / 2 + L) := by dsimp only [B0]; ring
          rw [hfac]; exact mul_pos (by linarith) (by linarith)
        have hY0_all_pos : ∀ s ∈ Icc t T, 0 < Y0 s := fun s hs => by
          simp only [Y0]
          have hsh_nn : 0 ≤ Real.sinh (σ s / 2) := Real.sinh_nonneg_iff.mpr (by linarith [hσ_nn s hs])
          have hlt : Real.sinh (σ s / 2) < Real.cosh (σ s / 2) := by
            rw [Real.cosh_eq, Real.sinh_eq]
            linarith [Real.exp_pos (-(σ s / 2))]
          have h1 : -(Real.sinh (σ s / 2)) ≤ 2 * L * Real.sinh (σ s / 2) := by
            have := mul_le_mul_of_nonneg_right (show (-1 : ℝ) ≤ 2 * L by linarith) hsh_nn
            rwa [neg_one_mul] at this
          linarith
        -- V0/Y0 = ∫_t^s a / Y0^2 ≤ ∫_t^s a / y^2 = v/y
        have hV0Y0_le : ∀ s ∈ Ico t T, V0 s / Y0 s ≤ v s / y s := by
          intro s hs
          have hd : ∀ r ∈ Icc t s, HasDerivWithinAt (fun x => V0 x / Y0 x) (a r / (Y0 r) ^ 2) (Icc t s) r := by
            intro r hr
            have hrm : r ∈ Icc t T := ⟨hr.1, hr.2.trans hs.2.le⟩
            have h1 := ((hV0_d r hrm).div (hY0_d r hrm) (hY0_all_pos r hrm).ne').mono
              (Icc_subset_Icc_right hs.2.le)
            refine h1.congr_deriv ?_
            have hY0ne : Y0 r ≠ 0 := (hY0_all_pos r hrm).ne'
            have hcs : Real.cosh (σ r / 2) ^ 2 - Real.sinh (σ r / 2) ^ 2 = 1 :=
              Real.cosh_sq_sub_sinh_sq _
            simp only [Y0, Y0p, V0, V0p]
            field_simp [hY0ne]
            rw [show a r * (Real.cosh (σ r / 2) * (Real.cosh (σ r / 2) + 2 * L * Real.sinh (σ r / 2)) -
                Real.sinh (σ r / 2) * (Real.sinh (σ r / 2) + 2 * Real.cosh (σ r / 2) * L)) =
                a r * (Real.cosh (σ r / 2) ^ 2 - Real.sinh (σ r / 2) ^ 2) by ring,
              hcs, mul_one]
          have hi1 : IntervalIntegrable (fun x => a x / (Y0 x) ^ 2) volume t s := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [uIcc_of_le hs.1]
            exact (ha_tT.mono (Icc_subset_Icc_right hs.2.le)).div
              ((hY0_cont.mono (Icc_subset_Icc_right hs.2.le)).pow 2)
              (fun r hr => pow_ne_zero 2 (hY0_all_pos r ⟨hr.1, hr.2.trans hs.2.le⟩).ne')
          have hi2 : IntervalIntegrable (fun x => a x / (y x) ^ 2) volume t s := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [uIcc_of_le hs.1]
            have hyc : ContinuousOn y (Icc t T) := fun r hr => (hy_d r hr).continuousWithinAt
            exact (ha_tT.mono (Icc_subset_Icc_right hs.2.le)).div
              ((hyc.mono (Icc_subset_Icc_right hs.2.le)).pow 2)
              (fun r hr => pow_ne_zero 2 (hy_pos r ⟨hr.1, lt_of_le_of_lt hr.2 hs.2⟩).ne')
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
            (fun r hr => (hd r hr).continuousWithinAt)
            (fun r hr => (hd r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
            hi1
          have hV0Y0_eq : V0 s / Y0 s = ∫ x in t..s, a x / (Y0 x) ^ 2 := by
            simpa [hV0_t, hY0_t] using hftc.symm
          rw [hV0Y0_eq, hvy_eq s hs]
          exact intervalIntegral.integral_mono_on hs.1 hi1 hi2 fun x hx =>
            div_le_div_of_nonneg_left (hpos_tT x ⟨hx.1, hx.2.trans hs.2.le⟩).le
              (pow_pos (hy_pos x ⟨hx.1, lt_of_le_of_lt hx.2 hs.2⟩) 2)
              (pow_le_pow_left₀ (hy_pos x ⟨hx.1, lt_of_le_of_lt hx.2 hs.2⟩).le
                (hy_le_Y0 x ⟨hx.1, lt_of_le_of_lt hx.2 hs.2⟩) 2)
        -- Lower bound intS(s) ≥ min 0 (a(s) * Y0(s) * Y0p(s))
        have hmin_le : ∀ s ∈ Ico t T, min 0 (a s * Y0 s * Y0p s) ≤ intS s := by
          intro s hs
          have hslope_ge : Y0p s / Y0 s ≤ L + B0 * (v s / y s) := by
            have heq : Y0p s / Y0 s = L + B0 * (V0 s / Y0 s) := by
              rw [hY0p_eq]; field_simp [(hY0_all_pos s ⟨hs.1, hs.2.le⟩).ne']
            rw [heq]
            exact add_le_add_right (mul_le_mul_of_nonneg_left (hV0Y0_le s hs) hB0_pos.le) L
          have hintS_eq : intS s = a s * (y s) ^ 2 * (L + B0 * (v s / y s)) := by
            simp only [intS]; field_simp [(hy_pos s hs).ne']
          rw [hintS_eq]
          have ha_nn := (hpos_tT s ⟨hs.1, hs.2.le⟩).le
          by_cases hneg : L + B0 * (v s / y s) ≤ 0
          · have hY0p_np : Y0p s ≤ 0 := by
              have := (div_le_iff₀ (hY0_all_pos s ⟨hs.1, hs.2.le⟩)).mp (hslope_ge.trans hneg)
              linarith
            have hsq : (y s) ^ 2 ≤ (Y0 s) ^ 2 :=
              pow_le_pow_left₀ (hy_pos s hs).le (hy_le_Y0 s hs) 2
            have h1 : a s * Y0 s * Y0p s ≤ a s * (y s) ^ 2 * (L + B0 * (v s / y s)) := by
              have h2 : a s * (Y0 s) ^ 2 * (Y0p s / Y0 s) = a s * Y0 s * Y0p s := by
                field_simp [(hY0_all_pos s ⟨hs.1, hs.2.le⟩).ne']
              rw [← h2]
              have h3 : (y s) ^ 2 * (Y0p s / Y0 s) ≤ (y s) ^ 2 * (L + B0 * (v s / y s)) :=
                mul_le_mul_of_nonneg_left hslope_ge (sq_nonneg _)
              have h4 : (Y0 s) ^ 2 * (Y0p s / Y0 s) ≤ (y s) ^ 2 * (Y0p s / Y0 s) :=
                mul_le_mul_of_nonpos_right hsq (div_nonpos_of_nonpos_of_nonneg hY0p_np (hY0_all_pos s ⟨hs.1, hs.2.le⟩).le)
              have h5 : (Y0 s) ^ 2 * (Y0p s / Y0 s) ≤ (y s) ^ 2 * (L + B0 * (v s / y s)) := h4.trans h3
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_left h5 ha_nn
            exact (min_le_right 0 _).trans h1
          · push Not at hneg
            exact (min_le_left 0 _).trans (by positivity)
        -- Split at unique zero of Y0p (since Y0p is strictly increasing from L < 0)
        have hY0p_strict : StrictMonoOn Y0p (Icc t T) :=
          strictMonoOn_Icc_hd hY0p_d (fun s hi =>
            mul_pos (div_pos (hpos_tT s (Ioo_subset_Icc_self hi)) (by norm_num))
              (hY0_all_pos s (Ioo_subset_Icc_self hi)))
        have hlo_int : IntervalIntegrable (fun s => min 0 (a s * Y0 s * Y0p s)) volume t T := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le ht.2.le]
          exact continuousOn_const.inf ((ha_tT.mul hY0_cont).mul hY0p_cont)
        have hmin_le_T : ∀ s ∈ Icc t T, min 0 (a s * Y0 s * Y0p s) ≤ intS s := fun s hs => by
          rcases hs.2.eq_or_lt with heq | hlt
          · rw [heq]
            have : (𝓝[Ico t T] T).NeBot := right_nhdsWithin_Ico_neBot ht.2
            have hcont_lo : ContinuousOn (fun r => min 0 (a r * Y0 r * Y0p r)) (Icc t T) :=
              continuousOn_const.inf ((ha_tT.mul hY0_cont).mul hY0p_cont)
            have hyc : ContinuousOn y (Icc t T) := fun r hr => (hy_d r hr).continuousWithinAt
            have hvc : ContinuousOn v (Icc t T) := fun r hr => (hv_d r hr).continuousWithinAt
            have hcont_intS : ContinuousOn intS (Icc t T) :=
              ha_tT.mul ((continuousOn_const.mul (hyc.pow 2)).add ((continuousOn_const.mul hyc).mul hvc))
            have hsub := ge_of_tendsto (((hcont_intS T ⟨ht.2.le, le_rfl⟩).sub (hcont_lo T ⟨ht.2.le, le_rfl⟩)).mono Ico_subset_Icc_self)
              (eventually_of_mem self_mem_nhdsWithin fun r hr => sub_nonneg.mpr (hmin_le r hr))
            exact sub_nonneg.mp hsub
          · exact hmin_le s ⟨hs.1, hlt⟩
        have hmin_int_ge : ∫ s in t..T, min 0 (a s * Y0 s * Y0p s) ≤ ∫ s in t..T, intS s :=
          intervalIntegral.integral_mono_on ht.2.le hlo_int hintS hmin_le_T
        -- Compute 1 + 2 * ∫ min 0 (a * Y0 * Y0p) ≥ 0 using Y0p increasing!
        by_cases hT_np : Y0p T ≤ 0
        · have heq : ∫ s in t..T, min 0 (a s * Y0 s * Y0p s) = ∫ s in t..T, a s * Y0 s * Y0p s := by
            refine intervalIntegral.integral_congr fun s hs => ?_
            rw [uIcc_of_le ht.2.le] at hs
            exact min_eq_right (mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg (hpos_tT s hs).le (hY0_all_pos s hs).le)
              ((hY0p_strict.monotoneOn hs ⟨ht.2.le, le_rfl⟩ hs.2).trans hT_np))
          linarith [sq_nonneg (Y0 T)]
        · push Not at hT_np
          have h0_in : (0 : ℝ) ∈ Icc (Y0p t) (Y0p T) := by rw [hY0p_t]; exact ⟨hL0.le, hT_np.le⟩
          obtain ⟨sstar, hsstar, hY0p_star⟩ := intermediate_value_Icc ht.2.le hY0p_cont h0_in
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (hlo_int.mono_set (by rw [uIcc_of_le hsstar.1, uIcc_of_le ht.2.le]; exact Icc_subset_Icc_right hsstar.2))
            (hlo_int.mono_set (by rw [uIcc_of_le hsstar.2, uIcc_of_le ht.2.le]; exact Icc_subset_Icc_left hsstar.1))
          have hleft : ∫ s in t..sstar, min 0 (a s * Y0 s * Y0p s) = ∫ s in t..sstar, a s * Y0 s * Y0p s := by
            refine intervalIntegral.integral_congr fun s hs => ?_
            rw [uIcc_of_le hsstar.1] at hs
            have hsm : s ∈ Icc t T := ⟨hs.1, hs.2.trans hsstar.2⟩
            exact min_eq_right (mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg (hpos_tT s hsm).le (hY0_all_pos s hsm).le)
              ((hY0p_strict.monotoneOn hsm hsstar hs.2).trans_eq hY0p_star))
          have hright : ∫ s in sstar..T, min 0 (a s * Y0 s * Y0p s) = 0 := by
            have : ∫ s in sstar..T, min 0 (a s * Y0 s * Y0p s) = ∫ s in sstar..T, (0 : ℝ) := by
              refine intervalIntegral.integral_congr fun s hs => ?_
              rw [uIcc_of_le hsstar.2] at hs
              have hsm : s ∈ Icc t T := ⟨hsstar.1.trans hs.1, hs.2⟩
              exact min_eq_left (mul_nonneg
                (mul_nonneg (hpos_tT s hsm).le (hY0_all_pos s hsm).le)
                (hY0p_star.symm.trans_le (hY0p_strict.monotoneOn hsstar hsm hs.1)))
            simpa using this
          have hleft_val : 2 * ∫ s in t..sstar, a s * Y0 s * Y0p s = (Y0 sstar) ^ 2 - 1 := by
            have hd : ∀ s ∈ Icc t sstar, HasDerivWithinAt (fun r => (Y0 r) ^ 2) (2 * (a s * Y0 s * Y0p s)) (Icc t sstar) s := by
              intro s hs
              exact (((hY0_d s ⟨hs.1, hs.2.trans hsstar.2⟩).pow 2).mono (Icc_subset_Icc_right hsstar.2)).congr_deriv (by ring)
            have hi : IntervalIntegrable (fun s => 2 * (a s * Y0 s * Y0p s)) volume t sstar := by
              refine ContinuousOn.intervalIntegrable ?_
              rw [uIcc_of_le hsstar.1]
              exact continuousOn_const.mul (((ha_tT.mul hY0_cont).mul hY0p_cont).mono (Icc_subset_Icc_right hsstar.2))
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsstar.1
              (fun s hs => (hd s hs).continuousWithinAt)
              (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
              hi
            rw [← intervalIntegral.integral_const_mul, hftc, hY0_t]; ring
          linarith [sq_nonneg (Y0 sstar)]
  -- Combine S >= 0 with strictly positive integral ∫_t^T a * y * v > 0
  have hint_yv_pos : 0 < ∫ s in t..T, a s * y s * v s := by
    have hcont_yv : ContinuousOn (fun s => a s * y s * v s) (Icc t T) :=
      (ha_tT.mul (fun s hs => (hy_d s hs).continuousWithinAt)).mul
        (fun s hs => (hv_d s hs).continuousWithinAt)
    have hmid : (t + T) / 2 ∈ Ioo t T := ⟨by linarith [ht.2], by linarith [ht.2]⟩
    exact intervalIntegral.integral_pos ht.2 hcont_yv
      (fun s hs => mul_nonneg (mul_nonneg (hpos_tT s ⟨hs.1.le, hs.2⟩).le (hy_nn s ⟨hs.1.le, hs.2⟩))
        (hv_nn s ⟨hs.1.le, hs.2⟩))
      ⟨(t + T) / 2, ⟨hmid.1.le, hmid.2.le⟩,
        mul_pos (mul_pos (hpos_tT _ ⟨hmid.1.le, hmid.2.le⟩) (hy_pos _ ⟨hmid.1.le, hmid.2⟩))
          (hv_pos _ hmid)⟩
  have hK_eq : (u t) ^ 2 + (ψ₁ t * p t + ψ₂ t * ((1 / 4 + 3 / (4 * (a t) ^ 2)) * u t)) =
      U ^ 2 * ((1 + 2 * ∫ s in t..T, intS s) + 3 / (2 * (a t) ^ 2) * ∫ s in t..T, a s * y s * v s) := by
    rw [← hZ_t.1, ← hZ_t.2, hadj_eq]
    have hi_term : ∫ s in t..T, a s * u s * Z1 s =
        U ^ 2 * ((∫ s in t..T, intS s) + 3 / (4 * (a t) ^ 2) * ∫ s in t..T, a s * y s * v s) := by
      have hi_yv : IntervalIntegrable (fun s => a s * y s * v s) volume t T := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht.2.le]
        exact (ha_tT.mul (fun s hs => (hy_d s hs).continuousWithinAt)).mul
          (fun s hs => (hv_d s hs).continuousWithinAt)
      rw [← intervalIntegral.integral_const_mul (3 / (4 * (a t) ^ 2)),
        ← intervalIntegral.integral_add hintS (hi_yv.const_mul _),
        ← intervalIntegral.integral_const_mul (U ^ 2)]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.2.le] at hs
      rw [hu_eq s hs]
      simp only [Z1, intS, c2]; ring
    rw [hi_term]; ring
  rw [hK_eq]
  have hterm2 : 0 < 3 / (2 * (a t) ^ 2) * ∫ s in t..T, a s * y s * v s := by positivity
  exact mul_pos (sq_pos_of_pos hU_pos) (by linarith)

/-- Grönwall bound for a function with f(0) = 0 and ‖f'(t)‖ ≤ K * ‖f(t)‖ + ε on [0, d]. -/
lemma gronwall_zero_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d K ε : ℝ} (hd : 0 ≤ d) (hK : 0 < K) (hε : 0 ≤ ε)
    {f f' : ℝ → E}
    (hf : ∀ t ∈ Icc 0 d, HasDerivWithinAt f (f' t) (Icc 0 d) t)
    (h0 : f 0 = 0)
    (hbd : ∀ t ∈ Icc 0 d, ‖f' t‖ ≤ K * ‖f t‖ + ε) :
    ∀ t ∈ Icc 0 d, ‖f t‖ ≤ ε * d * Real.exp (K * d) := by
  let Kn : NNReal := ⟨K, hK.le⟩
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := Kn) (ε := ε)
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    (by simp [h0])
    (fun t ht => hbd t ⟨ht.1, ht.2.le⟩)
  intro t ht
  have h1 : ‖f t‖ ≤ gronwallBound 0 K ε t := by
    have h0' := hgron t ht
    rw [sub_zero] at h0'
    exact h0'
  rw [gronwallBound_of_K_ne_0 hK.ne'] at h1
  simp only [zero_mul, zero_add] at h1
  have hexp_le : Real.exp (K * t) - 1 ≤ K * t * Real.exp (K * t) := by
    have h := Real.add_one_le_exp (-(K * t))
    have hpos := Real.exp_pos (K * t)
    have hmul := mul_le_mul_of_nonneg_right h hpos.le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have h2 : ε / K * (Real.exp (K * t) - 1) ≤ ε * t * Real.exp (K * t) := by
    calc ε / K * (Real.exp (K * t) - 1)
        ≤ ε / K * (K * t * Real.exp (K * t)) :=
          mul_le_mul_of_nonneg_left hexp_le (div_nonneg hε hK.le)
      _ = ε * t * Real.exp (K * t) := by field_simp [hK.ne']
  have h3 : ε * t * Real.exp (K * t) ≤ ε * d * Real.exp (K * d) := by
    have hexp_mono : Real.exp (K * t) ≤ Real.exp (K * d) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK.le)
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht.2 hε) hexp_mono (Real.exp_pos _).le (mul_nonneg hε hd)
  exact h1.trans (h2.trans h3)

private lemma main_integrand_err {h bt at_ ut ut' wt Mb Ma MX C1 C2 : ℝ}
    (hMb : 0 ≤ Mb) (hMa : 0 ≤ Ma) (hMX : 0 ≤ MX) (_hC1 : 0 ≤ C1) (_hC2 : 0 ≤ C2)
    (hh1 : |h| ≤ 1) (hbt : |bt| ≤ Mb) (hat : |at_| ≤ Ma) (hut : |ut| ≤ MX)
    (hd1 : |ut' - ut| ≤ C1 * |h|) (hd2 : |ut' - ut - h * wt| ≤ C2 * h ^ 2) :
    |((at_ + h * bt) * ut' ^ 2 - at_ * ut ^ 2) - h * (bt * ut ^ 2 + 2 * at_ * ut * wt)| ≤
      (Mb * C1 ^ 2 + 2 * Mb * MX * C1 + Ma * C1 ^ 2 + 2 * Ma * MX * C2) * h ^ 2 := by
  have halg : ((at_ + h * bt) * ut' ^ 2 - at_ * ut ^ 2) - h * (bt * ut ^ 2 + 2 * at_ * ut * wt) =
      h * bt * (ut' - ut) ^ 2 + 2 * h * bt * ut * (ut' - ut) +
      at_ * (ut' - ut) ^ 2 + 2 * at_ * ut * (ut' - ut - h * wt) := by ring
  rw [halg]
  have hsq1 : (ut' - ut) ^ 2 ≤ C1 ^ 2 * h ^ 2 := by
    calc (ut' - ut) ^ 2 = |ut' - ut| ^ 2 := (sq_abs _).symm
      _ ≤ (C1 * |h|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd1 2
      _ = C1 ^ 2 * h ^ 2 := by rw [mul_pow, sq_abs]
  have ht1 : |h * bt * (ut' - ut) ^ 2| ≤ Mb * C1 ^ 2 * h ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ut' - ut))]
    calc |h| * |bt| * (ut' - ut) ^ 2
        ≤ 1 * Mb * (C1 ^ 2 * h ^ 2) :=
          mul_le_mul (mul_le_mul hh1 hbt (abs_nonneg _) zero_le_one) hsq1 (sq_nonneg _) (by positivity)
      _ = Mb * C1 ^ 2 * h ^ 2 := by ring
  have ht2 : |2 * h * bt * ut * (ut' - ut)| ≤ 2 * Mb * MX * C1 * h ^ 2 := by
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |h| * |bt| * |ut| * |ut' - ut|
        ≤ 2 * |h| * Mb * MX * (C1 * |h|) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hbt (by positivity)) hut (abs_nonneg _) (by positivity))
            hd1 (abs_nonneg _) (by positivity)
      _ = 2 * Mb * MX * C1 * |h| ^ 2 := by ring
      _ = 2 * Mb * MX * C1 * h ^ 2 := by rw [sq_abs]
  have ht3 : |at_ * (ut' - ut) ^ 2| ≤ Ma * C1 ^ 2 * h ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (ut' - ut))]
    calc |at_| * (ut' - ut) ^ 2
        ≤ Ma * (C1 ^ 2 * h ^ 2) := mul_le_mul hat hsq1 (sq_nonneg _) hMa
      _ = Ma * C1 ^ 2 * h ^ 2 := by ring
  have ht4 : |2 * at_ * ut * (ut' - ut - h * wt)| ≤ 2 * Ma * MX * C2 * h ^ 2 := by
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |at_| * |ut| * |ut' - ut - h * wt|
        ≤ 2 * Ma * MX * (C2 * h ^ 2) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hat (by norm_num)) hut (abs_nonneg _) (by positivity))
            hd2 (abs_nonneg _) (by positivity)
      _ = 2 * Ma * MX * C2 * h ^ 2 := by ring
  have t1 := abs_add_le (h * bt * (ut' - ut) ^ 2 + 2 * h * bt * ut * (ut' - ut) + at_ * (ut' - ut) ^ 2)
    (2 * at_ * ut * (ut' - ut - h * wt))
  have t2 := abs_add_le (h * bt * (ut' - ut) ^ 2 + 2 * h * bt * ut * (ut' - ut)) (at_ * (ut' - ut) ^ 2)
  have t3 := abs_add_le (h * bt * (ut' - ut) ^ 2) (2 * h * bt * ut * (ut' - ut))
  linarith only [t1, t2, t3, ht1, ht2, ht3, ht4]

set_option maxHeartbeats 1200000 in
/-- Suragan's Lemma 2.1: strict monotonicity of the stopped integral M_d(a) = ∫_0^{T_a} a u^2 dt. -/
lemma stopped_mass_strict_mono {d : ℝ} (hd : 0 < d) {a₀ a₁ : ℝ → ℝ}
    (ha₀ : ContinuousOn a₀ (Icc 0 d)) (ha₁ : ContinuousOn a₁ (Icc 0 d))
    (hpos₀ : ∀ t ∈ Icc 0 d, 0 < a₀ t)
    (hle : ∀ t ∈ Icc 0 d, a₀ t ≤ a₁ t)
    {u₀ p₀ u₁ p₁ : ℝ → ℝ} (hu_init : 0 < u₀ 0) (hp_init : p₀ 0 / u₀ 0 ≤ 1 / 2)
    (hsol₀ : IsScalarSol a₀ u₀ p₀ d) (hsol₁ : IsScalarSol a₁ u₁ p₁ d)
    (hu_eq : u₁ 0 = u₀ 0) (hp_eq : p₁ 0 = p₀ 0)
    (hstrict : ∃ t ∈ Ico 0 (firstZero u₀ d), a₀ t < a₁ t) :
    ∫ t in (0 : ℝ)..firstZero u₀ d, a₀ t * (u₀ t) ^ 2 <
    ∫ t in (0 : ℝ)..firstZero u₁ d, a₁ t * (u₁ t) ^ 2 := by
  let b : ℝ → ℝ := fun t => a₁ t - a₀ t
  have hb_cont : ContinuousOn b (Icc 0 d) := ha₁.sub ha₀
  have hb_nn : ∀ t ∈ Icc 0 d, 0 ≤ b t := fun t ht => sub_nonneg.mpr (hle t ht)
  let aFam : ℝ → ℝ → ℝ := fun η t => a₀ t + η * b t
  have haFam_cont : ∀ η, ContinuousOn (aFam η) (Icc 0 d) := fun η =>
    ha₀.add (continuousOn_const.mul hb_cont)
  -- Uniform positive lower and upper bounds for a₀, a₁, b
  have hne_Icc : (Icc 0 d).Nonempty := ⟨0, le_rfl, hd.le⟩
  obtain ⟨tm, htm_mem, htm_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc ha₀
  obtain ⟨tM, _, htM_max⟩ := isCompact_Icc.exists_isMaxOn hne_Icc ha₁
  obtain ⟨tb, _, htb_max⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hb_cont
  set ma : ℝ := a₀ tm
  set Ma : ℝ := a₁ tM
  set Mb : ℝ := b tb
  have hma_pos : 0 < ma := hpos₀ tm htm_mem
  have hMa_pos : 0 < Ma := lt_of_lt_of_le hma_pos ((htm_min htm_mem).trans ((hle tm htm_mem).trans (htM_max htm_mem)))
  have hMb_nn : 0 ≤ Mb := (hb_nn tm htm_mem).trans (htb_max htm_mem)
  have haFam_lb : ∀ η ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d, ma ≤ aFam η t := fun η hη t ht => by
    have hnn : 0 ≤ η * b t := mul_nonneg hη.1 (hb_nn t ht)
    have hmin : ma ≤ a₀ t := htm_min ht
    dsimp only [aFam]; linarith
  have haFam_ub : ∀ η ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d, aFam η t ≤ Ma := fun η hη t ht => by
    have h1 : η * b t ≤ b t := mul_le_of_le_one_left (hb_nn t ht) hη.2
    have h2 : aFam η t ≤ a₁ t := by dsimp only [aFam, b] at *; linarith
    exact h2.trans (htM_max ht)
  have haFam_pos : ∀ η ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d, 0 < aFam η t :=
    fun η hη t ht => lt_of_lt_of_le hma_pos (haFam_lb η hη t ht)
  have hb_bd : ∀ t ∈ Icc 0 d, |b t| ≤ Mb := fun t ht => by
    rw [abs_of_nonneg (hb_nn t ht)]; exact htb_max ht
  -- Build solution family X η = (u η, p η) for η ∈ [0, 1]
  have hex : ∀ η : ℝ, ∃ X : ℝ → ℝ × ℝ, η ∈ Icc (0 : ℝ) 1 →
      ContinuousOn X (Icc 0 d) ∧ X 0 = (u₀ 0, p₀ 0) ∧
      IsScalarSol (aFam η) (fun t => (X t).1) (fun t => (X t).2) d := by
    intro η
    by_cases hη : η ∈ Icc (0 : ℝ) 1
    · obtain ⟨X, hXc, hX0, hXd⟩ := exists_linear_ode_Icc hd.le (fun t => matF (aFam η t))
        (fun _ => (0, 0)) (u₀ 0, p₀ 0) (continuousOn_matF (haFam_cont η) (haFam_pos η hη)) continuousOn_const
      refine ⟨X, fun _ => ⟨hXc, hX0, fun t ht => ?_⟩⟩
      simpa [add_zero] using hXd t ht
    · exact ⟨fun _ => (0, 0), fun h => absurd h hη⟩
  choose Xfam hXfam using hex
  let uFam : ℝ → ℝ → ℝ := fun η t => (Xfam η t).1
  let pFam : ℝ → ℝ → ℝ := fun η t => (Xfam η t).2
  let TFam : ℝ → ℝ := fun η => firstZero (uFam η) d
  let MFam : ℝ → ℝ := fun η => ∫ t in (0 : ℝ)..TFam η, aFam η t * (uFam η t) ^ 2
  -- Identify endpoints η = 0 and η = 1
  have hX0_eq : ∀ t ∈ Icc 0 d, uFam 0 t = u₀ t ∧ pFam 0 t = p₀ t := by
    have h0m : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have ha0 : aFam 0 = a₀ := by ext t; simp [aFam]
    have hsol' : IsScalarSol a₀ (uFam 0) (pFam 0) d := by simpa [ha0] using (hXfam 0 h0m).2.2
    exact scalarSol_unique_at hd.le ha₀ hpos₀ hsol' hsol₀ ⟨le_rfl, hd.le⟩
      (congrArg Prod.fst (hXfam 0 h0m).2.1) (congrArg Prod.snd (hXfam 0 h0m).2.1)
  have hX1_eq : ∀ t ∈ Icc 0 d, uFam 1 t = u₁ t ∧ pFam 1 t = p₁ t := by
    have h1m : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    have ha1 : aFam 1 = a₁ := by ext t; simp [aFam, b]
    have hsol' : IsScalarSol a₁ (uFam 1) (pFam 1) d := by simpa [ha1] using (hXfam 1 h1m).2.2
    have hpos₁ : ∀ t ∈ Icc 0 d, 0 < a₁ t := fun t ht => lt_of_lt_of_le (hpos₀ t ht) (hle t ht)
    exact scalarSol_unique_at hd.le ha₁ hpos₁ hsol' hsol₁ ⟨le_rfl, hd.le⟩
      ((congrArg Prod.fst (hXfam 1 h1m).2.1).trans hu_eq.symm)
      ((congrArg Prod.snd (hXfam 1 h1m).2.1).trans hp_eq.symm)
  have hT0_eq : TFam 0 = firstZero u₀ d := by
    dsimp only [TFam, firstZero]
    congr 1; ext t; constructor
    · rintro (⟨ht, hu⟩ | heq)
      · exact Or.inl ⟨ht, (hX0_eq t ⟨ht.1.le, ht.2⟩).1 ▸ hu⟩
      · exact Or.inr heq
    · rintro (⟨ht, hu⟩ | heq)
      · exact Or.inl ⟨ht, (hX0_eq t ⟨ht.1.le, ht.2⟩).1.symm ▸ hu⟩
      · exact Or.inr heq
  have hT1_eq : TFam 1 = firstZero u₁ d := by
    dsimp only [TFam, firstZero]
    congr 1; ext t; constructor
    · rintro (⟨ht, hu⟩ | heq)
      · exact Or.inl ⟨ht, (hX1_eq t ⟨ht.1.le, ht.2⟩).1 ▸ hu⟩
      · exact Or.inr heq
    · rintro (⟨ht, hu⟩ | heq)
      · exact Or.inl ⟨ht, (hX1_eq t ⟨ht.1.le, ht.2⟩).1.symm ▸ hu⟩
      · exact Or.inr heq
  have hM0_eq : MFam 0 = ∫ t in (0 : ℝ)..firstZero u₀ d, a₀ t * (u₀ t) ^ 2 := by
    dsimp only [MFam]; rw [hT0_eq]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (firstZero_spec hd (scalarSol_continuousOn hsol₀).1 hu_init).1.1.le] at ht
    have htm : t ∈ Icc 0 d := ⟨ht.1, ht.2.trans (firstZero_spec hd (scalarSol_continuousOn hsol₀).1 hu_init).1.2⟩
    simp [aFam, (hX0_eq t htm).1]
  have hM1_eq : MFam 1 = ∫ t in (0 : ℝ)..firstZero u₁ d, a₁ t * (u₁ t) ^ 2 := by
    have hu1_init : 0 < u₁ 0 := by rwa [hu_eq]
    dsimp only [MFam]; rw [hT1_eq]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (firstZero_spec hd (scalarSol_continuousOn hsol₁).1 hu1_init).1.1.le] at ht
    have htm : t ∈ Icc 0 d := ⟨ht.1, ht.2.trans (firstZero_spec hd (scalarSol_continuousOn hsol₁).1 hu1_init).1.2⟩
    simp [aFam, b, (hX1_eq t htm).1]
  -- Uniform norm bounds on matF, matF', difference, and Taylor remainder
  set KF : ℝ := max (max Ma (Ma / 4 + 3 / (4 * ma))) 1
  have hKF_pos : 0 < KF := lt_of_lt_of_le one_pos (le_max_right _ _)
  set CF' : ℝ := max (1 / 4 + 3 / (4 * ma ^ 2)) 1
  have hCF'_pos : 0 < CF' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hmatF_bd : ∀ η ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d, ∀ v : ℝ × ℝ,
      ‖matF (aFam η t) v‖ ≤ KF * ‖v‖ := by
    intro η hη t ht v
    have hap := haFam_pos η hη t ht
    have hal := haFam_lb η hη t ht
    have hau := haFam_ub η hη t ht
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change |aFam η t * v.2| ≤ KF * ‖v‖
      rw [abs_mul, abs_of_pos hap]
      have h1 : aFam η t ≤ KF := hau.trans ((le_max_left _ _).trans (le_max_left _ _))
      exact mul_le_mul h1 (norm_snd_le v) (abs_nonneg _) hKF_pos.le
    · change |(aFam η t / 4 - 3 / (4 * aFam η t)) * v.1| ≤ KF * ‖v‖
      rw [abs_mul]
      have hcoef : |aFam η t / 4 - 3 / (4 * aFam η t)| ≤ Ma / 4 + 3 / (4 * ma) := by
        have h1 : |aFam η t / 4 - 3 / (4 * aFam η t)| ≤ |aFam η t / 4| + |3 / (4 * aFam η t)| := abs_sub _ _
        have h2 : |aFam η t / 4| = aFam η t / 4 := abs_of_nonneg (by positivity)
        have h3 : |3 / (4 * aFam η t)| = 3 / (4 * aFam η t) := abs_of_nonneg (by positivity)
        have h4 : 3 / (4 * aFam η t) ≤ 3 / (4 * ma) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        linarith
      have h5 : |aFam η t / 4 - 3 / (4 * aFam η t)| ≤ KF :=
        hcoef.trans ((le_max_right _ _).trans (le_max_left _ _))
      exact mul_le_mul h5 (norm_fst_le v) (abs_nonneg _) hKF_pos.le
  have hmatF'_bd : ∀ η ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d, ∀ v : ℝ × ℝ,
      ‖matF' (aFam η t) v‖ ≤ CF' * ‖v‖ := by
    intro η hη t ht v
    have hal := haFam_lb η hη t ht
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change |v.2| ≤ CF' * ‖v‖
      calc |v.2| = 1 * |v.2| := (one_mul _).symm
        _ ≤ CF' * ‖v‖ := mul_le_mul (le_max_right _ _) (norm_snd_le v) (abs_nonneg _) hCF'_pos.le
    · change |(1 / 4 + 3 / (4 * (aFam η t) ^ 2)) * v.1| ≤ CF' * ‖v‖
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsq : ma ^ 2 ≤ (aFam η t) ^ 2 := pow_le_pow_left₀ hma_pos.le hal 2
      have hdiv : 3 / (4 * (aFam η t) ^ 2) ≤ 3 / (4 * ma ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have hc : 1 / 4 + 3 / (4 * (aFam η t) ^ 2) ≤ CF' :=
        (by linarith : 1 / 4 + 3 / (4 * (aFam η t) ^ 2) ≤ 1 / 4 + 3 / (4 * ma ^ 2)).trans (le_max_left _ _)
      exact mul_le_mul hc (norm_fst_le v) (abs_nonneg _) hCF'_pos.le
  have hmatF_diff_bd : ∀ η ∈ Icc (0 : ℝ) 1, ∀ η' ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d, ∀ v : ℝ × ℝ,
      ‖matF (aFam η' t) v - matF (aFam η t) v‖ ≤ |η' - η| * (Mb * CF') * ‖v‖ := by
    intro η hη η' hη' t ht v
    have hap := haFam_pos η hη t ht
    have hap' := haFam_pos η' hη' t ht
    have hal := haFam_lb η hη t ht
    have hal' := haFam_lb η' hη' t ht
    have hda : aFam η' t - aFam η t = (η' - η) * b t := by dsimp only [aFam]; ring
    have hbb := hb_bd t ht
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change |aFam η' t * v.2 - aFam η t * v.2| ≤ _
      rw [show aFam η' t * v.2 - aFam η t * v.2 = (η' - η) * b t * v.2 by rw [← hda]; ring,
        abs_mul, abs_mul]
      have h1 : |η' - η| * |b t| ≤ |η' - η| * Mb := mul_le_mul_of_nonneg_left hbb (abs_nonneg _)
      have h2 : |η' - η| * Mb ≤ |η' - η| * (Mb * CF') := by
        have : Mb ≤ Mb * CF' := le_mul_of_one_le_right hMb_nn (le_max_right _ _)
        exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
      exact mul_le_mul (h1.trans h2) (norm_snd_le v) (abs_nonneg _) (by positivity)
    · change |(aFam η' t / 4 - 3 / (4 * aFam η' t)) * v.1 - (aFam η t / 4 - 3 / (4 * aFam η t)) * v.1| ≤ _
      have heq : (aFam η' t / 4 - 3 / (4 * aFam η' t)) - (aFam η t / 4 - 3 / (4 * aFam η t)) =
          (η' - η) * b t * (1 / 4 + 3 / (4 * (aFam η' t * aFam η t))) := by
        have h1 : aFam η' t ≠ 0 := hap'.ne'
        have h2 : aFam η t ≠ 0 := hap.ne'
        rw [← hda]; field_simp [h1, h2]; ring
      rw [show (aFam η' t / 4 - 3 / (4 * aFam η' t)) * v.1 - (aFam η t / 4 - 3 / (4 * aFam η t)) * v.1 =
          (η' - η) * b t * (1 / 4 + 3 / (4 * (aFam η' t * aFam η t))) * v.1 by
          rw [← sub_mul, heq],
        abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (show 0 ≤ 1 / 4 + 3 / (4 * (aFam η' t * aFam η t)) by positivity)]
      have hprod : ma ^ 2 ≤ aFam η' t * aFam η t := by
        rw [sq]; exact mul_le_mul hal' hal hma_pos.le hap'.le
      have hc : 1 / 4 + 3 / (4 * (aFam η' t * aFam η t)) ≤ CF' :=
        (add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) _).trans
          (le_max_left _ _)
      have h1 : |η' - η| * |b t| * (1 / 4 + 3 / (4 * (aFam η' t * aFam η t))) ≤ |η' - η| * (Mb * CF') := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hbb hc (by positivity) hMb_nn) (abs_nonneg _)
      exact mul_le_mul h1 (norm_fst_le v) (abs_nonneg _) (by positivity)
  have hmatF_tay_bd : ∀ η ∈ Icc (0 : ℝ) 1, ∀ η' ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d, ∀ v : ℝ × ℝ,
      ‖matF (aFam η' t) v - matF (aFam η t) v - ((η' - η) * b t) • matF' (aFam η t) v‖ ≤
        (η' - η) ^ 2 * (Mb ^ 2 * (3 / (4 * ma ^ 3))) * ‖v‖ := by
    intro η hη η' hη' t ht v
    have hap := haFam_pos η hη t ht
    have hap' := haFam_pos η' hη' t ht
    have hal := haFam_lb η hη t ht
    have hal' := haFam_lb η' hη' t ht
    have hda : aFam η' t - aFam η t = (η' - η) * b t := by dsimp only [aFam]; ring
    have hbb := hb_bd t ht
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change |aFam η' t * v.2 - aFam η t * v.2 - (η' - η) * b t * v.2| ≤ _
      have hz : aFam η' t * v.2 - aFam η t * v.2 - (η' - η) * b t * v.2 = 0 := by
        rw [show aFam η' t * v.2 - aFam η t * v.2 = (aFam η' t - aFam η t) * v.2 by ring, hda]; ring
      rw [hz, abs_zero]; positivity
    · change |(aFam η' t / 4 - 3 / (4 * aFam η' t)) * v.1 - (aFam η t / 4 - 3 / (4 * aFam η t)) * v.1 -
          (η' - η) * b t * ((1 / 4 + 3 / (4 * (aFam η t) ^ 2)) * v.1)| ≤ _
      have heq : (aFam η' t / 4 - 3 / (4 * aFam η' t)) - (aFam η t / 4 - 3 / (4 * aFam η t)) -
          (η' - η) * b t * (1 / 4 + 3 / (4 * (aFam η t) ^ 2)) =
          -(3 * (η' - η) ^ 2 * (b t) ^ 2 / (4 * (aFam η' t * (aFam η t) ^ 2))) := by
        have h1 : aFam η' t ≠ 0 := hap'.ne'
        have h2 : aFam η t ≠ 0 := hap.ne'
        rw [← hda]
        field_simp [h1, h2]; ring
      have hsub : (aFam η' t / 4 - 3 / (4 * aFam η' t)) * v.1 - (aFam η t / 4 - 3 / (4 * aFam η t)) * v.1 -
          (η' - η) * b t * ((1 / 4 + 3 / (4 * (aFam η t) ^ 2)) * v.1) =
          -(3 * (η' - η) ^ 2 * (b t) ^ 2 / (4 * (aFam η' t * (aFam η t) ^ 2))) * v.1 := by
        calc _ = ((aFam η' t / 4 - 3 / (4 * aFam η' t)) - (aFam η t / 4 - 3 / (4 * aFam η t)) -
              (η' - η) * b t * (1 / 4 + 3 / (4 * (aFam η t) ^ 2))) * v.1 := by ring
          _ = _ := by rw [heq]
      rw [hsub, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      have hden : ma ^ 3 ≤ aFam η' t * (aFam η t) ^ 2 := by
        have hsq : ma ^ 2 ≤ (aFam η t) ^ 2 := pow_le_pow_left₀ hma_pos.le hal 2
        calc ma ^ 3 = ma * ma ^ 2 := by ring
          _ ≤ aFam η' t * (aFam η t) ^ 2 := mul_le_mul hal' hsq (by positivity) hap'.le
      have hbt2 : (b t) ^ 2 ≤ Mb ^ 2 := by
        have := pow_le_pow_left₀ (hb_nn t ht) (htb_max ht) 2; exact this
      have hc : 3 * (η' - η) ^ 2 * (b t) ^ 2 / (4 * (aFam η' t * (aFam η t) ^ 2)) ≤
          (η' - η) ^ 2 * (Mb ^ 2 * (3 / (4 * ma ^ 3))) := by
        calc 3 * (η' - η) ^ 2 * (b t) ^ 2 / (4 * (aFam η' t * (aFam η t) ^ 2))
            ≤ 3 * (η' - η) ^ 2 * Mb ^ 2 / (4 * (aFam η' t * (aFam η t) ^ 2)) :=
              div_le_div_of_nonneg_right (by exact mul_le_mul_of_nonneg_left hbt2 (by positivity)) (by positivity)
          _ ≤ 3 * (η' - η) ^ 2 * Mb ^ 2 / (4 * ma ^ 3) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          _ = (η' - η) ^ 2 * (Mb ^ 2 * (3 / (4 * ma ^ 3))) := by ring
      exact mul_le_mul hc (norm_fst_le v) (abs_nonneg _) (by positivity)
  -- Uniform bound on ‖Xfam η t‖
  obtain ⟨MX0, hMX0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hXfam 0 ⟨le_rfl, zero_le_one⟩).1
  set MX : ℝ := max (max MX0 0) 1 + Mb * CF' * max (max MX0 0) 1 * d * Real.exp (KF * d)
  have hMX_pos : 0 < MX := by
    have h1 : (0 : ℝ) < max (max MX0 0) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have h2 : 0 ≤ Mb * CF' * max (max MX0 0) 1 * d * Real.exp (KF * d) := by positivity
    linarith
  have hX_bd : ∀ η ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d, ‖Xfam η t‖ ≤ MX := by
    intro η hη t ht
    set M0 : ℝ := max (max MX0 0) 1
    have hM0_nn : 0 ≤ M0 := (le_max_right MX0 0).trans (le_max_left _ _)
    have hX0_b : ∀ s ∈ Icc 0 d, ‖Xfam 0 s‖ ≤ M0 := fun s hs =>
      (hMX0 s hs).trans ((le_max_left MX0 0).trans (le_max_left _ _))
    have hdiff_d : ∀ s ∈ Icc 0 d, HasDerivWithinAt (fun r => Xfam η r - Xfam 0 r)
        (matF (aFam η s) (Xfam η s - Xfam 0 s) +
          (matF (aFam η s) (Xfam 0 s) - matF (aFam 0 s) (Xfam 0 s))) (Icc 0 d) s := by
      intro s hs
      refine (((hXfam η hη).2.2 s hs).sub ((hXfam 0 ⟨le_rfl, zero_le_one⟩).2.2 s hs)).congr_deriv ?_
      rw [map_sub]; abel
    have hgron := gronwall_zero_bound hd.le hKF_pos (by positivity : 0 ≤ Mb * CF' * M0)
      hdiff_d (by simp [(hXfam η hη).2.1, (hXfam 0 ⟨le_rfl, zero_le_one⟩).2.1])
      (fun s hs => by
        have h1 := hmatF_bd η hη s hs (Xfam η s - Xfam 0 s)
        have h2 := hmatF_diff_bd 0 ⟨le_rfl, zero_le_one⟩ η hη s hs (Xfam 0 s)
        rw [sub_zero, abs_of_nonneg hη.1] at h2
        have h3 : η * (Mb * CF') * ‖Xfam 0 s‖ ≤ Mb * CF' * M0 := by
          calc η * (Mb * CF') * ‖Xfam 0 s‖
              ≤ 1 * (Mb * CF') * M0 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hη.2 (by positivity)) (hX0_b s hs) (norm_nonneg _) (by positivity)
            _ = Mb * CF' * M0 := by ring
        calc ‖matF (aFam η s) (Xfam η s - Xfam 0 s) +
              (matF (aFam η s) (Xfam 0 s) - matF (aFam 0 s) (Xfam 0 s))‖
            ≤ ‖matF (aFam η s) (Xfam η s - Xfam 0 s)‖ +
              ‖matF (aFam η s) (Xfam 0 s) - matF (aFam 0 s) (Xfam 0 s)‖ := norm_add_le _ _
          _ ≤ KF * ‖Xfam η s - Xfam 0 s‖ + Mb * CF' * M0 := add_le_add h1 (h2.trans h3))
      t ht
    calc ‖Xfam η t‖ = ‖Xfam 0 t + (Xfam η t - Xfam 0 t)‖ := by abel_nf
      _ ≤ ‖Xfam 0 t‖ + ‖Xfam η t - Xfam 0 t‖ := norm_add_le _ _
      _ ≤ M0 + Mb * CF' * M0 * d * Real.exp (KF * d) := add_le_add (hX0_b t ht) hgron
  -- Uniform Lipschitz bound ‖Xfam η' t - Xfam η t‖ ≤ C1 * |η' - η|
  set C1 : ℝ := Mb * CF' * MX * d * Real.exp (KF * d)
  have hC1_nn : 0 ≤ C1 := by positivity
  have hX_lip : ∀ η ∈ Icc (0 : ℝ) 1, ∀ η' ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d,
      ‖Xfam η' t - Xfam η t‖ ≤ C1 * |η' - η| := by
    intro η hη η' hη' t ht
    have hdiff_d : ∀ s ∈ Icc 0 d, HasDerivWithinAt (fun r => Xfam η' r - Xfam η r)
        (matF (aFam η s) (Xfam η' s - Xfam η s) +
          (matF (aFam η' s) (Xfam η' s) - matF (aFam η s) (Xfam η' s))) (Icc 0 d) s := by
      intro s hs
      refine (((hXfam η' hη').2.2 s hs).sub ((hXfam η hη).2.2 s hs)).congr_deriv ?_
      rw [map_sub]; abel
    have hgron := gronwall_zero_bound hd.le hKF_pos (by positivity : 0 ≤ |η' - η| * (Mb * CF') * MX)
      hdiff_d (by simp [(hXfam η' hη').2.1, (hXfam η hη).2.1])
      (fun s hs => by
        have h1 := hmatF_bd η hη s hs (Xfam η' s - Xfam η s)
        have h2 := hmatF_diff_bd η hη η' hη' s hs (Xfam η' s)
        have h3 : |η' - η| * (Mb * CF') * ‖Xfam η' s‖ ≤ |η' - η| * (Mb * CF') * MX :=
          mul_le_mul_of_nonneg_left (hX_bd η' hη' s hs) (by positivity)
        calc ‖matF (aFam η s) (Xfam η' s - Xfam η s) +
              (matF (aFam η' s) (Xfam η' s) - matF (aFam η s) (Xfam η' s))‖
            ≤ ‖matF (aFam η s) (Xfam η' s - Xfam η s)‖ +
              ‖matF (aFam η' s) (Xfam η' s) - matF (aFam η s) (Xfam η' s)‖ := norm_add_le _ _
          _ ≤ KF * ‖Xfam η' s - Xfam η s‖ + |η' - η| * (Mb * CF') * MX := add_le_add h1 (h2.trans h3))
      t ht
    calc ‖Xfam η' t - Xfam η t‖
        ≤ |η' - η| * (Mb * CF') * MX * d * Real.exp (KF * d) := hgron
      _ = C1 * |η' - η| := by dsimp only [C1]; ring
  -- Main step: HasDerivWithinAt MFam (∫_0^{T_η} b K_η) (Icc 0 1) η and positivity
  have hderiv_M : ∀ η ∈ Icc (0 : ℝ) 1,
      ∃ gη : ℝ, HasDerivWithinAt MFam gη (Icc 0 1) η ∧ 0 ≤ gη ∧
      (η = 0 → 0 < gη) := by
    intro η hη
    set u := uFam η
    set p := pFam η
    set a := aFam η
    set T := TFam η
    have hsol : IsScalarSol a u p d := (hXfam η hη).2.2
    have huc : ContinuousOn u (Icc 0 d) := (scalarSol_continuousOn hsol).1
    have hpc : ContinuousOn p (Icc 0 d) := (scalarSol_continuousOn hsol).2
    have hu0 : 0 < u 0 := by
      have : u 0 = u₀ 0 := congrArg Prod.fst (hXfam η hη).2.1
      rwa [this]
    have hp0 : p 0 / u 0 ≤ 1 / 2 := by
      have h1 : u 0 = u₀ 0 := congrArg Prod.fst (hXfam η hη).2.1
      have h2 : p 0 = p₀ 0 := congrArg Prod.snd (hXfam η hη).2.1
      rwa [h1, h2]
    have ⟨hT_mem, hT_pos_u, hT_end⟩ := firstZero_spec hd huc hu0
    have hsub0T : Icc 0 T ⊆ Icc 0 d := Icc_subset_Icc_right hT_mem.2
    -- Sensitivity W = (w, q) solving W' = F(a) W + b F'(a) X, W 0 = 0
    have hgW_cont : ContinuousOn (fun t => b t • matF' (a t) (Xfam η t)) (Icc 0 d) := by
      let C1' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
      let C2' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
      have heq : ∀ t, matF' (a t) = C1' + (1 / 4 + 3 / (4 * (a t) ^ 2)) • C2' := by
        intro t; ext <;> simp [C1', C2']
      have hcoef : ContinuousOn (fun t => 1 / 4 + 3 / (4 * (a t) ^ 2)) (Icc 0 d) :=
        continuousOn_const.add (continuousOn_const.div (continuousOn_const.mul ((haFam_cont η).pow 2))
          (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero 2 (haFam_pos η hη t ht).ne')))
      have hF'_cont : ContinuousOn (fun t => matF' (a t)) (Icc 0 d) :=
        (continuousOn_const.add (hcoef.smul continuousOn_const)).congr (fun t _ => heq t)
      exact hb_cont.smul (hF'_cont.clm_apply (hXfam η hη).1)
    obtain ⟨W, hWc, hW0, hWd⟩ := exists_linear_ode_Icc hd.le (fun t => matF (a t))
      (fun t => b t • matF' (a t) (Xfam η t)) (0, 0)
      (continuousOn_matF (haFam_cont η) (haFam_pos η hη)) hgW_cont
    let w : ℝ → ℝ := fun t => (W t).1
    let q : ℝ → ℝ := fun t => (W t).2
    -- Quadratic remainder bound: ‖Xfam η' t - Xfam η t - (η' - η) • W t‖ ≤ C2 * (η' - η)^2
    set C2 : ℝ := (Mb * CF' * C1 + Mb ^ 2 * (3 / (4 * ma ^ 3)) * MX) * d * Real.exp (KF * d)
    have hX_tay : ∀ η' ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d,
        ‖Xfam η' t - Xfam η t - (η' - η) • W t‖ ≤ C2 * (η' - η) ^ 2 := by
      intro η' hη' t ht
      let h : ℝ := η' - η
      have hrem_d : ∀ s ∈ Icc 0 d, HasDerivWithinAt (fun r => Xfam η' r - Xfam η r - h • W r)
          (matF (a s) (Xfam η' s - Xfam η s - h • W s) +
            ((matF (aFam η' s) (Xfam η' s - Xfam η s) - matF (a s) (Xfam η' s - Xfam η s)) +
             (matF (aFam η' s) (Xfam η s) - matF (a s) (Xfam η s) - (h * b s) • matF' (a s) (Xfam η s))))
          (Icc 0 d) s := by
        intro s hs
        have h1 := (((hXfam η' hη').2.2 s hs).sub ((hXfam η hη).2.2 s hs)).sub ((hWd s hs).const_smul h)
        refine h1.congr_deriv ?_
        simp only [smul_add, smul_smul, map_sub, map_smul]; abel
      have hε_nn : 0 ≤ h ^ 2 * (Mb * CF' * C1 + Mb ^ 2 * (3 / (4 * ma ^ 3)) * MX) := by positivity
      have hgron := gronwall_zero_bound hd.le hKF_pos hε_nn hrem_d
        (by simp [(hXfam η' hη').2.1, (hXfam η hη).2.1, hW0])
        (fun s hs => by
          have hb1 := hmatF_bd η hη s hs (Xfam η' s - Xfam η s - h • W s)
          have hb2 := hmatF_diff_bd η hη η' hη' s hs (Xfam η' s - Xfam η s)
          have hb2' : |h| * (Mb * CF') * ‖Xfam η' s - Xfam η s‖ ≤ h ^ 2 * (Mb * CF' * C1) := by
            calc |h| * (Mb * CF') * ‖Xfam η' s - Xfam η s‖
                ≤ |h| * (Mb * CF') * (C1 * |h|) :=
                  mul_le_mul_of_nonneg_left (hX_lip η hη η' hη' s hs) (by positivity)
              _ = |h| ^ 2 * (Mb * CF' * C1) := by ring
              _ = h ^ 2 * (Mb * CF' * C1) := by rw [sq_abs]
          have hb3 := hmatF_tay_bd η hη η' hη' s hs (Xfam η s)
          have hb3' : h ^ 2 * (Mb ^ 2 * (3 / (4 * ma ^ 3))) * ‖Xfam η s‖ ≤
              h ^ 2 * (Mb ^ 2 * (3 / (4 * ma ^ 3)) * MX) := by
            calc h ^ 2 * (Mb ^ 2 * (3 / (4 * ma ^ 3))) * ‖Xfam η s‖
                ≤ h ^ 2 * (Mb ^ 2 * (3 / (4 * ma ^ 3))) * MX :=
                  mul_le_mul_of_nonneg_left (hX_bd η hη s hs) (by positivity)
              _ = h ^ 2 * (Mb ^ 2 * (3 / (4 * ma ^ 3)) * MX) := by ring
          calc ‖matF (a s) (Xfam η' s - Xfam η s - h • W s) +
                ((matF (aFam η' s) (Xfam η' s - Xfam η s) - matF (a s) (Xfam η' s - Xfam η s)) +
                 (matF (aFam η' s) (Xfam η s) - matF (a s) (Xfam η s) - (h * b s) • matF' (a s) (Xfam η s)))‖
              ≤ ‖matF (a s) (Xfam η' s - Xfam η s - h • W s)‖ +
                (‖matF (aFam η' s) (Xfam η' s - Xfam η s) - matF (a s) (Xfam η' s - Xfam η s)‖ +
                 ‖matF (aFam η' s) (Xfam η s) - matF (a s) (Xfam η s) - (h * b s) • matF' (a s) (Xfam η s)‖) :=
                (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
            _ ≤ KF * ‖Xfam η' s - Xfam η s - h • W s‖ +
                h ^ 2 * (Mb * CF' * C1 + Mb ^ 2 * (3 / (4 * ma ^ 3)) * MX) := by
                have := add_le_add (hb2.trans hb2') (hb3.trans hb3')
                linarith)
        t ht
      calc ‖Xfam η' t - Xfam η t - h • W t‖
          ≤ h ^ 2 * (Mb * CF' * C1 + Mb ^ 2 * (3 / (4 * ma ^ 3)) * MX) * d * Real.exp (KF * d) := hgron
        _ = C2 * (η' - η) ^ 2 := by dsimp only [C2, h]; ring
    -- Adjoint ψ = (ψ₁, ψ₂) on [0, T] with ψ(T) = (0, 0)
    have hgu_cont : ContinuousOn (fun t => ((-2 * a t * u t, (0 : ℝ)) : ℝ × ℝ)) (Icc 0 T) :=
      (((continuousOn_const.mul (haFam_cont η)).mul huc).mono hsub0T).prodMk continuousOn_const
    obtain ⟨ψ, hψc, hψT, hψd⟩ := exists_linear_ode_rev hT_mem.1.le
      (fun t => matNegFT (a t)) (fun t => (-2 * a t * u t, 0)) (0, 0)
      (continuousOn_matNegFT ((haFam_cont η).mono hsub0T) (fun t ht => haFam_pos η hη t (hsub0T ht)))
      hgu_cont
    let ψ₁ : ℝ → ℝ := fun t => (ψ t).1
    let ψ₂ : ℝ → ℝ := fun t => (ψ t).2
    let K : ℝ → ℝ := fun t =>
      (u t) ^ 2 + (ψ₁ t * p t + ψ₂ t * ((1 / 4 + 3 / (4 * (a t) ^ 2)) * u t))
    have hK_cont : ContinuousOn K (Icc 0 T) := by
      have hψ1c : ContinuousOn ψ₁ (Icc 0 T) := fun t ht => (hasDerivWithinAt_fst' (hψd t ht)).continuousWithinAt
      have hψ2c : ContinuousOn ψ₂ (Icc 0 T) := fun t ht => (hasDerivWithinAt_snd' (hψd t ht)).continuousWithinAt
      have haT : ContinuousOn a (Icc 0 T) := (haFam_cont η).mono hsub0T
      have huT : ContinuousOn u (Icc 0 T) := huc.mono hsub0T
      have hpT : ContinuousOn p (Icc 0 T) := hpc.mono hsub0T
      exact (huT.pow 2).add ((hψ1c.mul hpT).add
        (hψ2c.mul ((continuousOn_const.add (continuousOn_const.div (continuousOn_const.mul (haT.pow 2))
          (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero 2 (haFam_pos η hη t (hsub0T ht)).ne')))).mul huT)))
    have hK_pos : ∀ t ∈ Ico 0 T, 0 < K t := fun t ht =>
      kernel_pos hd (haFam_cont η) (haFam_pos η hη) hsol hu0 hp0 hT_mem hT_pos_u
        (fun s hs => hψd s hs)
        ⟨congrArg Prod.fst hψT, congrArg Prod.snd hψT⟩ ht
    have hK_nn : ∀ t ∈ Icc 0 T, 0 ≤ K t := fun t ht => by
      rcases ht.2.eq_or_lt with heq | hlt
      · rw [heq]
        have : (𝓝[Ico 0 T] T).NeBot := right_nhdsWithin_Ico_neBot hT_mem.1
        exact ge_of_tendsto ((hK_cont T ⟨hT_mem.1.le, le_rfl⟩).mono Ico_subset_Icc_self)
          (eventually_of_mem self_mem_nhdsWithin fun s hs => (hK_pos s hs).le)
      · exact (hK_pos t ⟨ht.1, hlt⟩).le
    set gη : ℝ := ∫ t in (0 : ℝ)..T, b t * K t
    have hgη_nn : 0 ≤ gη := intervalIntegral.integral_nonneg hT_mem.1.le fun t ht =>
      mul_nonneg (hb_nn t (hsub0T ht)) (hK_nn t ht)
    -- Adjoint identity: ∫_0^T (b u^2 + 2 a u w) = gη
    have hadj_eq : ∫ t in (0 : ℝ)..T, (b t * (u t) ^ 2 + 2 * a t * u t * w t) = gη := by
      have hdot_d : ∀ t ∈ Icc 0 T,
          HasDerivWithinAt (fun s => ψ₁ s * w s + ψ₂ s * q s)
            (-2 * a t * u t * w t +
              b t * (ψ₁ t * p t + ψ₂ t * ((1 / 4 + 3 / (4 * (a t) ^ 2)) * u t))) (Icc 0 T) t := by
        intro t ht
        have hψ1d := hasDerivWithinAt_fst' (hψd t ht)
        have hψ2d := hasDerivWithinAt_snd' (hψd t ht)
        have hwd := (hasDerivWithinAt_fst' (hWd t (hsub0T ht))).mono hsub0T
        have hqd := (hasDerivWithinAt_snd' (hWd t (hsub0T ht))).mono hsub0T
        exact ((hψ1d.mul hwd).add (hψ2d.mul hqd)).congr_deriv (by
          simp only [matNegFT_apply, matF_apply, matF'_apply,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul, w, ψ₁, ψ₂, u, p]
          ring)
      have hint_dot : IntervalIntegrable (fun t =>
          -2 * a t * u t * w t +
            b t * (ψ₁ t * p t + ψ₂ t * ((1 / 4 + 3 / (4 * (a t) ^ 2)) * u t))) volume 0 T := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hT_mem.1.le]
        have hψ1c : ContinuousOn ψ₁ (Icc 0 T) := fun t ht => (hasDerivWithinAt_fst' (hψd t ht)).continuousWithinAt
        have hψ2c : ContinuousOn ψ₂ (Icc 0 T) := fun t ht => (hasDerivWithinAt_snd' (hψd t ht)).continuousWithinAt
        have hwc : ContinuousOn w (Icc 0 T) := fun t ht => ((hasDerivWithinAt_fst' (hWd t (hsub0T ht))).mono hsub0T).continuousWithinAt
        have haT : ContinuousOn a (Icc 0 T) := (haFam_cont η).mono hsub0T
        have huT : ContinuousOn u (Icc 0 T) := huc.mono hsub0T
        have hpT : ContinuousOn p (Icc 0 T) := hpc.mono hsub0T
        have hbT : ContinuousOn b (Icc 0 T) := hb_cont.mono hsub0T
        exact (((continuousOn_const.mul haT).mul huT).mul hwc).add
          (hbT.mul ((hψ1c.mul hpT).add (hψ2c.mul ((continuousOn_const.add
            (continuousOn_const.div (continuousOn_const.mul (haT.pow 2))
              (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero 2 (haFam_pos η hη t (hsub0T ht)).ne')))).mul huT))))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT_mem.1.le
        (fun t ht => (hdot_d t ht).continuousWithinAt)
        (fun t ht => (hdot_d t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        hint_dot
      have hw0 : w 0 = 0 := congrArg Prod.fst hW0
      have hq0 : q 0 = 0 := congrArg Prod.snd hW0
      have hψ1T : ψ₁ T = 0 := congrArg Prod.fst hψT
      have hψ2T : ψ₂ T = 0 := congrArg Prod.snd hψT
      rw [hψ1T, hψ2T, hw0, hq0] at hftc
      simp only [zero_mul, mul_zero, add_zero, sub_self] at hftc
      have hi_1 : IntervalIntegrable (fun t => b t * (u t) ^ 2 + 2 * a t * u t * w t) volume 0 T := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hT_mem.1.le]
        have hwc : ContinuousOn w (Icc 0 T) := fun t ht => ((hasDerivWithinAt_fst' (hWd t (hsub0T ht))).mono hsub0T).continuousWithinAt
        exact ((hb_cont.mono hsub0T).mul ((huc.mono hsub0T).pow 2)).add
          (((continuousOn_const.mul ((haFam_cont η).mono hsub0T)).mul (huc.mono hsub0T)).mul hwc)
      have hi_2 : IntervalIntegrable (fun t => b t * K t) volume 0 T :=
        (((hb_cont.mono hsub0T).mul hK_cont).mono (by rw [uIcc_of_le hT_mem.1.le])).intervalIntegrable
      have hsub_int := intervalIntegral.integral_sub hi_2 hi_1
      have hcongr : ∫ t in (0 : ℝ)..T, (b t * K t - (b t * (u t) ^ 2 + 2 * a t * u t * w t)) =
          ∫ t in (0 : ℝ)..T, (-2 * a t * u t * w t +
            b t * (ψ₁ t * p t + ψ₂ t * ((1 / 4 + 3 / (4 * (a t) ^ 2)) * u t))) :=
        intervalIntegral.integral_congr fun t _ => by dsimp only [K]; ring
      linarith
    -- Main integral remainder bound: |∫_0^T (a' u'^2 - a u^2) - h gη| ≤ Cmain * h^2
    have hC2_nn : 0 ≤ C2 := mul_nonneg (mul_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg hMb_nn hCF'_pos.le) hC1_nn)
      (mul_nonneg (mul_nonneg (sq_nonneg Mb) (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg hma_pos.le 3)))) hMX_pos.le))
      hd.le) (Real.exp_pos _).le
    set Cmain : ℝ := d * (Mb * C1 ^ 2 + 2 * Mb * MX * C1 + Ma * C1 ^ 2 + 2 * Ma * MX * C2)
    have hmain_bd : ∀ η' ∈ Icc (0 : ℝ) 1,
        |(∫ t in (0 : ℝ)..T, (aFam η' t * (uFam η' t) ^ 2 - a t * (u t) ^ 2)) - (η' - η) * gη| ≤
          Cmain * (η' - η) ^ 2 := by
      intro η' hη'
      set h : ℝ := η' - η
      have hi_lhs : IntervalIntegrable (fun t => aFam η' t * (uFam η' t) ^ 2 - a t * (u t) ^ 2) volume 0 T :=
        ((((haFam_cont η').mul ((scalarSol_continuousOn (hXfam η' hη').2.2).1.pow 2)).sub
          ((haFam_cont η).mul (huc.pow 2))).mono (by rw [uIcc_of_le hT_mem.1.le]; exact hsub0T)).intervalIntegrable
      have hi_rhs : IntervalIntegrable (fun t => h * (b t * (u t) ^ 2 + 2 * a t * u t * w t)) volume 0 T := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hT_mem.1.le]
        have hwc : ContinuousOn w (Icc 0 T) := fun t ht => ((hasDerivWithinAt_fst' (hWd t (hsub0T ht))).mono hsub0T).continuousWithinAt
        exact continuousOn_const.mul (((hb_cont.mono hsub0T).mul ((huc.mono hsub0T).pow 2)).add
          (((continuousOn_const.mul ((haFam_cont η).mono hsub0T)).mul (huc.mono hsub0T)).mul hwc))
      rw [← hadj_eq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi_lhs hi_rhs]
      have hpw : ∀ t ∈ uIoc (0 : ℝ) T,
          ‖(aFam η' t * (uFam η' t) ^ 2 - a t * (u t) ^ 2) - h * (b t * (u t) ^ 2 + 2 * a t * u t * w t)‖ ≤
            (Mb * C1 ^ 2 + 2 * Mb * MX * C1 + Ma * C1 ^ 2 + 2 * Ma * MX * C2) * h ^ 2 := by
        intro t ht
        rw [uIoc_of_le hT_mem.1.le] at ht
        have htm : t ∈ Icc 0 d := ⟨ht.1.le, ht.2.trans hT_mem.2⟩
        rw [Real.norm_eq_abs, show aFam η' t = a t + h * b t by dsimp only [aFam, a, h]; ring]
        have hC2_nn : 0 ≤ C2 := mul_nonneg (mul_nonneg (add_nonneg
          (mul_nonneg (mul_nonneg hMb_nn hCF'_pos.le) hC1_nn)
          (mul_nonneg (mul_nonneg (sq_nonneg Mb) (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg hma_pos.le 3)))) hMX_pos.le))
          hd.le) (Real.exp_pos _).le
        exact main_integrand_err hMb_nn hMa_pos.le hMX_pos.le hC1_nn hC2_nn
          (abs_le.mpr ⟨by linarith only [hη.1, hη.2, hη'.1, hη'.2], by linarith only [hη.1, hη.2, hη'.1, hη'.2]⟩)
          (hb_bd t htm)
          (by rw [abs_of_pos (haFam_pos η hη t htm)]; exact haFam_ub η hη t htm)
          ((norm_fst_le (Xfam η t)).trans (hX_bd η hη t htm))
          ((norm_fst_le (Xfam η' t - Xfam η t)).trans (hX_lip η hη η' hη' t htm))
          ((norm_fst_le (Xfam η' t - Xfam η t - h • W t)).trans (hX_tay η' hη' t htm))
      have hnb := intervalIntegral.norm_integral_le_of_norm_le_const hpw
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT_mem.1.le] at hnb
      have hcoef_nn : 0 ≤ Mb * C1 ^ 2 + 2 * Mb * MX * C1 + Ma * C1 ^ 2 + 2 * Ma * MX * C2 :=
        add_nonneg (add_nonneg (add_nonneg (mul_nonneg hMb_nn (sq_nonneg C1))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMb_nn) hMX_pos.le) hC1_nn))
          (mul_nonneg hMa_pos.le (sq_nonneg C1)))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMa_pos.le) hMX_pos.le) hC2_nn)
      calc _ ≤ (Mb * C1 ^ 2 + 2 * Mb * MX * C1 + Ma * C1 ^ 2 + 2 * Ma * MX * C2) * h ^ 2 * T := hnb
        _ ≤ (Mb * C1 ^ 2 + 2 * Mb * MX * C1 + Ma * C1 ^ 2 + 2 * Ma * MX * C2) * h ^ 2 * d :=
            mul_le_mul_of_nonneg_left hT_mem.2 (mul_nonneg hcoef_nn (sq_nonneg h))
        _ = Cmain * h ^ 2 := by dsimp only [Cmain]; ring
    -- Tail bound: ∃ δh > 0, Ctail ≥ 0 such that |∫_T^{T_{η'}} a' u'^2| ≤ Ctail * |η' - η|^3 for |η' - η| ≤ δh
    have htail : ∃ δh > 0, ∃ Ctail ≥ 0, ∀ η' ∈ Icc (0 : ℝ) 1, |η' - η| ≤ δh →
        |∫ t in T..TFam η', aFam η' t * (uFam η' t) ^ 2| ≤ Ctail * |η' - η| ^ 3 := by
      by_cases huT_zero : u T = 0
      · -- Case u(T) = 0, so p(T) < 0 and u'(T) = a(T) p(T) < 0
        have hpT_neg : p T < 0 := scalarSol_p_neg_at_zero hd (haFam_cont η) (haFam_pos η hη) hsol hu0 hT_mem hT_pos_u huT_zero
        have haT_pos : 0 < a T := haFam_pos η hη T ⟨hT_mem.1.le, hT_mem.2⟩
        set c : ℝ := -(a T * p T) / 2
        have hc_pos : 0 < c := by
          dsimp only [c]
          have hneg : a T * p T < 0 := mul_neg_of_pos_of_neg haT_pos hpT_neg
          linarith only [hneg]
        have hup_cont : ContinuousOn (fun t => a t * p t) (Icc 0 d) := (haFam_cont η).mul hpc
        have hnhd := (hup_cont T ⟨hT_mem.1.le, hT_mem.2⟩).eventually
          (gt_mem_nhds (by dsimp only [c]; have hneg := mul_neg_of_pos_of_neg haT_pos hpT_neg; linarith only [hneg] : a T * p T < -c))
        rw [nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff] at hnhd
        obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hnhd
        set δ : ℝ := min (δ₀ / 2) (T / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith only [hδ₀_pos]) (by linarith only [hT_mem.1])
        have hTδ_pos : 0 < T - δ := by linarith only [min_le_right (δ₀ / 2) (T / 2), hT_mem.1]
        have hu_neg_deriv : ∀ t ∈ Icc 0 d, |t - T| ≤ δ → a t * p t ≤ -c := fun t ht hdt =>
          (hδ₀ (by rw [Real.dist_eq]; linarith only [hdt, min_le_left (δ₀ / 2) (T / 2), hδ₀_pos]) ht).le
        obtain ⟨tpos, htpos_mem, htpos_min⟩ := isCompact_Icc.exists_isMinOn
          (⟨0, le_rfl, hTδ_pos.le⟩ : (Icc 0 (T - δ)).Nonempty)
          (huc.mono (Icc_subset_Icc_right (by linarith only [hδ_pos, hT_mem.2])))
        set m : ℝ := u tpos
        have hm_pos : 0 < m := hT_pos_u tpos ⟨htpos_mem.1, by linarith only [htpos_mem.2, hδ_pos]⟩
        set δh : ℝ := min (m / (2 * (C1 + 1))) (min (c / (2 * (Mb * MX + Ma * C1 + 1))) (c * δ / (4 * (C1 + 1))))
        have hδh_pos : 0 < δh := by positivity
        set Ctail : ℝ := Ma * max (C1 ^ 2 * (2 * C1 / c)) ((Ma * MX * C1 / c) ^ 2 * (C1 / c))
        refine ⟨δh, hδh_pos, Ctail, by positivity, fun η' hη' hhl => ?_⟩
        set h : ℝ := η' - η
        have hh1 : |h| * C1 < m / 2 := by
          have : |h| ≤ m / (2 * (C1 + 1)) := hhl.trans (min_le_left _ _)
          have hpos1 : 0 < C1 + 1 := by positivity
          calc |h| * C1 ≤ m / (2 * (C1 + 1)) * C1 := mul_le_mul_of_nonneg_right this hC1_nn
            _ < m / (2 * (C1 + 1)) * (C1 + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
            _ = m / 2 := by field_simp [hpos1.ne']
        have hh2 : |h| * (Mb * MX + Ma * C1) ≤ c / 2 := by
          have : |h| ≤ c / (2 * (Mb * MX + Ma * C1 + 1)) :=
            hhl.trans ((min_le_right _ _).trans (min_le_left _ _))
          have hpos2 : 0 < Mb * MX + Ma * C1 + 1 := by positivity
          calc |h| * (Mb * MX + Ma * C1)
              ≤ c / (2 * (Mb * MX + Ma * C1 + 1)) * (Mb * MX + Ma * C1 + 1) :=
                mul_le_mul this (by linarith) (by positivity) (by positivity)
            _ = c / 2 := by field_simp [hpos2.ne']
        have hh3 : 2 * C1 * |h| / c < δ := by
          have : |h| ≤ c * δ / (4 * (C1 + 1)) :=
            hhl.trans ((min_le_right _ _).trans (min_le_right _ _))
          have hpos3 : 0 < C1 + 1 := by positivity
          have : 2 * C1 * |h| ≤ 2 * (C1 + 1) * (c * δ / (4 * (C1 + 1))) :=
            mul_le_mul (by linarith) this (abs_nonneg _) (by positivity)
          have hval : 2 * (C1 + 1) * (c * δ / (4 * (C1 + 1))) = c * δ / 2 := by field_simp [hpos3.ne']; ring
          rw [div_lt_iff₀ hc_pos]; linarith only [this, hval, mul_pos hc_pos hδ_pos]
        have hu'_neg : ∀ t ∈ Icc 0 d, |t - T| ≤ δ → aFam η' t * pFam η' t ≤ -c / 2 := by
          intro t ht hdt
          have h1 := hu_neg_deriv t ht hdt
          have hu_err : |pFam η' t - p t| ≤ C1 * |h| := (norm_snd_le _).trans (hX_lip η hη η' hη' t ht)
          have hp_b : |pFam η' t| ≤ MX := (norm_snd_le _).trans (hX_bd η' hη' t ht)
          have ha_b : |a t| ≤ Ma := by rw [abs_of_pos (haFam_pos η hη t ht)]; exact haFam_ub η hη t ht
          have hda_eq : aFam η' t - a t = h * b t := by dsimp only [aFam, a, h]; ring
          have hdiff : |aFam η' t * pFam η' t - a t * p t| ≤ |h| * (Mb * MX + Ma * C1) := by
            calc |aFam η' t * pFam η' t - a t * p t|
                = |(aFam η' t - a t) * pFam η' t + a t * (pFam η' t - p t)| := by ring_nf
              _ ≤ |(aFam η' t - a t) * pFam η' t| + |a t * (pFam η' t - p t)| := abs_add_le _ _
              _ = |h| * |b t| * |pFam η' t| + |a t| * |pFam η' t - p t| := by rw [hda_eq, abs_mul, abs_mul, abs_mul]
              _ ≤ |h| * Mb * MX + Ma * (C1 * |h|) := add_le_add
                  (mul_le_mul (mul_le_mul_of_nonneg_left (hb_bd t ht) (abs_nonneg h)) hp_b (abs_nonneg _)
                    (mul_nonneg (abs_nonneg h) hMb_nn))
                  (mul_le_mul ha_b hu_err (abs_nonneg _) hMa_pos.le)
              _ = |h| * (Mb * MX + Ma * C1) := by ring
          have := abs_le.mp hdiff
          linarith only [h1, hh2, this.2]
        have hsol' : IsScalarSol (aFam η') (uFam η') (pFam η') d := (hXfam η' hη').2.2
        have hu'0 : 0 < uFam η' 0 := by rwa [show uFam η' 0 = u₀ 0 from congrArg Prod.fst (hXfam η' hη').2.1]
        have ⟨hT'_mem, hT'_pos_u, hT'_end⟩ := firstZero_spec hd (scalarSol_continuousOn hsol').1 hu'0
        have hT'_gt : T - δ < TFam η' := by
          by_contra hle'
          push Not at hle'
          have hzero : uFam η' (TFam η') = 0 := by
            rcases hT'_end with hz | heq
            · exact hz
            · linarith [hT_mem.2, hδ_pos]
          have htm' : TFam η' ∈ Icc 0 (T - δ) := ⟨hT'_mem.1.le, hle'⟩
          have hu_lb : m ≤ u (TFam η') := htpos_min htm'
          have hu_err : |uFam η' (TFam η') - u (TFam η')| ≤ C1 * |h| :=
            (norm_fst_le _).trans (hX_lip η hη η' hη' (TFam η') ⟨hT'_mem.1.le, hT'_mem.2⟩)
          have := abs_le.mp hu_err
          linarith
        by_cases hge : T ≤ TFam η'
        · -- Subcase T ≤ T'
          have hlen : TFam η' - T ≤ 2 * C1 * |h| / c := by
            by_contra hgt'
            push Not at hgt'
            set t1 : ℝ := T + 2 * C1 * |h| / c
            have ht1_lt : t1 < TFam η' := by dsimp only [t1]; linarith
            have ht1_d : t1 ≤ d := ht1_lt.le.trans hT'_mem.2
            have ht1_δ : t1 - T ≤ δ := by dsimp only [t1]; linarith [hh3]
            have hanti := antitoneOn_Icc_hd (f := fun r => uFam η' r + (c / 2) * r)
              (f' := fun r => aFam η' r * pFam η' r + c / 2)
              (a := T) (b := t1)
              (fun r hr => (((scalarSol_fst_deriv hsol' r ⟨by linarith [hr.1, hT_mem.1], hr.2.trans ht1_d⟩).add
                ((hasDerivWithinAt_id r (Icc 0 d)).const_mul (c / 2))).mono
                (fun s hs => ⟨by linarith [hs.1, hT_mem.1], hs.2.trans ht1_d⟩)).congr_deriv (by ring))
              (fun r hr => by
                have := hu'_neg r ⟨by linarith [hr.1, hT_mem.1], hr.2.le.trans ht1_d⟩
                  (abs_le.mpr ⟨by linarith [hr.1, hδ_pos], by linarith [hr.2, ht1_δ]⟩)
                linarith)
            have hle_t1 : T ≤ t1 := by
              dsimp only [t1]; linarith only [div_nonneg (mul_nonneg (by linarith only [hC1_nn] : 0 ≤ 2 * C1) (abs_nonneg h)) hc_pos.le]
            have hle_val := hanti ⟨le_rfl, hle_t1⟩ ⟨hle_t1, le_rfl⟩ hle_t1
            have hu'T : uFam η' T ≤ C1 * |h| := by
              have hu_err : |uFam η' T - u T| ≤ C1 * |h| :=
                (norm_fst_le _).trans (hX_lip η hη η' hη' T ⟨hT_mem.1.le, hT_mem.2⟩)
              rw [huT_zero, sub_zero] at hu_err; exact (abs_le.mp hu_err).2
            have hpos1 : 0 < uFam η' t1 := hT'_pos_u t1 ⟨by dsimp only [t1]; linarith [hT_mem.1, (show 0 ≤ 2 * C1 * |h| / c by positivity)], ht1_lt⟩
            have hcalc : (c / 2) * (t1 - T) = C1 * |h| := by dsimp only [t1]; field_simp [hc_pos.ne']; ring
            linarith
          have hpw : ∀ t ∈ uIoc T (TFam η'), ‖aFam η' t * (uFam η' t) ^ 2‖ ≤ Ma * (C1 * |h|) ^ 2 := by
            intro t ht
            rw [uIoc_of_le hge] at ht
            have htm : t ∈ Icc 0 d := ⟨by linarith [ht.1, hT_mem.1], ht.2.trans hT'_mem.2⟩
            have hu_nn : 0 ≤ uFam η' t := by
              rcases ht.2.eq_or_lt with heq | hlt
              · rw [heq]
                have : (𝓝[Ico 0 (TFam η')] (TFam η')).NeBot := right_nhdsWithin_Ico_neBot hT'_mem.1
                exact ge_of_tendsto (((scalarSol_continuousOn hsol').1 (TFam η') ⟨hT'_mem.1.le, hT'_mem.2⟩).mono
                  (fun s hs => ⟨hs.1, hs.2.le.trans hT'_mem.2⟩))
                  (eventually_of_mem self_mem_nhdsWithin fun s hs => (hT'_pos_u s hs).le)
              · exact (hT'_pos_u t ⟨htm.1, hlt⟩).le
            have hanti := antitoneOn_Icc_hd (f := uFam η') (f' := fun r => aFam η' r * pFam η' r)
              (a := T) (b := t)
              (fun r hr => (scalarSol_fst_deriv hsol' r ⟨by linarith [hr.1, hT_mem.1], hr.2.trans htm.2⟩).mono
                (fun s hs => ⟨by linarith [hs.1, hT_mem.1], hs.2.trans htm.2⟩))
              (fun r hr => by
                have := hu'_neg r ⟨by linarith [hr.1, hT_mem.1], hr.2.le.trans htm.2⟩
                  (abs_le.mpr ⟨by linarith [hr.1, hδ_pos], by linarith [hr.2, ht.2, hlen, hh3]⟩)
                linarith)
            have hu_le : uFam η' t ≤ C1 * |h| := by
              have h1 := hanti ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1.le
              have hu_err : |uFam η' T - u T| ≤ C1 * |h| :=
                (norm_fst_le _).trans (hX_lip η hη η' hη' T ⟨hT_mem.1.le, hT_mem.2⟩)
              rw [huT_zero, sub_zero] at hu_err; exact h1.trans (abs_le.mp hu_err).2
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (haFam_pos η' hη' t htm).le (sq_nonneg _))]
            exact mul_le_mul (haFam_ub η' hη' t htm) (pow_le_pow_left₀ hu_nn hu_le 2) (sq_nonneg _) hMa_pos.le
          have hnb := intervalIntegral.norm_integral_le_of_norm_le_const hpw
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hge)] at hnb
          calc |∫ t in T..TFam η', aFam η' t * (uFam η' t) ^ 2|
              ≤ Ma * (C1 * |h|) ^ 2 * (TFam η' - T) := hnb
            _ ≤ Ma * (C1 * |h|) ^ 2 * (2 * C1 * |h| / c) :=
                mul_le_mul_of_nonneg_left hlen (by positivity)
            _ = Ma * (C1 ^ 2 * (2 * C1 / c)) * |h| ^ 3 := by ring
            _ ≤ Ctail * |h| ^ 3 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hMa_pos.le) (by positivity)
        · -- Subcase T' < T
          push Not at hge
          have hu'T'_zero : uFam η' (TFam η') = 0 := by
            rcases hT'_end with hz | heq
            · exact hz
            · linarith [hT_mem.2]
          have hlen : T - TFam η' ≤ C1 * |h| / c := by
            have hanti := antitoneOn_Icc_hd (f := fun r => u r + c * r)
              (f' := fun r => a r * p r + c) (a := TFam η') (b := T)
              (fun r hr => (((scalarSol_fst_deriv hsol r ⟨by linarith [hr.1, hT'_mem.1], hr.2.trans hT_mem.2⟩).add
                ((hasDerivWithinAt_id r (Icc 0 d)).const_mul c)).mono
                (fun s hs => ⟨by linarith [hs.1, hT'_mem.1], hs.2.trans hT_mem.2⟩)).congr_deriv (by ring))
              (fun r hr => by
                have := hu_neg_deriv r ⟨by linarith [hr.1, hT'_mem.1], hr.2.le.trans hT_mem.2⟩
                  (abs_le.mpr ⟨by linarith [hr.1, hT'_gt], by linarith [hr.2, hδ_pos]⟩)
                linarith)
            have hle_val := hanti ⟨le_rfl, hge.le⟩ ⟨hge.le, le_rfl⟩ hge.le
            have hu_err : |uFam η' (TFam η') - u (TFam η')| ≤ C1 * |h| :=
              (norm_fst_le _).trans (hX_lip η hη η' hη' (TFam η') ⟨hT'_mem.1.le, hT'_mem.2⟩)
            rw [hu'T'_zero, zero_sub, abs_neg] at hu_err
            rw [le_div_iff₀ hc_pos]; linarith [(abs_le.mp hu_err).2, huT_zero]
          have hpw : ∀ t ∈ uIoc (TFam η') T, ‖aFam η' t * (uFam η' t) ^ 2‖ ≤ Ma * (Ma * MX * C1 / c * |h|) ^ 2 := by
            intro t ht
            rw [uIoc_of_le hge.le] at ht
            have htm : t ∈ Icc 0 d := ⟨by linarith [ht.1, hT'_mem.1], ht.2.trans hT_mem.2⟩
            have hlip_u : |uFam η' t| ≤ Ma * MX * (t - TFam η') := by
              have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := uFam η')
                (f' := fun r => aFam η' r * pFam η' r) (s := Icc (TFam η') T) (C := Ma * MX)
                (fun r hr => (scalarSol_fst_deriv hsol' r ⟨by linarith [hr.1, hT'_mem.1], hr.2.trans hT_mem.2⟩).mono
                  (fun s hs => ⟨by linarith [hs.1, hT'_mem.1], hs.2.trans hT_mem.2⟩))
                (fun r hr => by
                  have hrm : r ∈ Icc 0 d := ⟨by linarith [hr.1, hT'_mem.1], hr.2.trans hT_mem.2⟩
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (haFam_pos η' hη' r hrm)]
                  exact mul_le_mul (haFam_ub η' hη' r hrm)
                    ((norm_snd_le _).trans (hX_bd η' hη' r hrm)) (abs_nonneg _) hMa_pos.le)
                (convex_Icc _ _) ⟨le_rfl, hge.le⟩ ⟨ht.1.le, ht.2⟩
              simpa [hu'T'_zero, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht.1)] using hmv
            have hu_bd' : |uFam η' t| ≤ Ma * MX * C1 / c * |h| := by
              calc |uFam η' t| ≤ Ma * MX * (t - TFam η') := hlip_u
                _ ≤ Ma * MX * (T - TFam η') := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
                _ ≤ Ma * MX * (C1 * |h| / c) := mul_le_mul_of_nonneg_left hlen (by positivity)
                _ = Ma * MX * C1 / c * |h| := by ring
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (haFam_pos η' hη' t htm).le (sq_nonneg _))]
            have hsq : (uFam η' t) ^ 2 ≤ (Ma * MX * C1 / c * |h|) ^ 2 := by
              calc (uFam η' t) ^ 2 = |uFam η' t| ^ 2 := (sq_abs _).symm
                _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hu_bd' 2
            exact mul_le_mul (haFam_ub η' hη' t htm) hsq (sq_nonneg _) hMa_pos.le
          rw [intervalIntegral.integral_symm, abs_neg]
          have hnb := intervalIntegral.norm_integral_le_of_norm_le_const hpw
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hge.le)] at hnb
          calc |∫ t in TFam η'..T, aFam η' t * (uFam η' t) ^ 2|
              ≤ Ma * (Ma * MX * C1 / c * |h|) ^ 2 * (T - TFam η') := hnb
            _ ≤ Ma * (Ma * MX * C1 / c * |h|) ^ 2 * (C1 * |h| / c) :=
                mul_le_mul_of_nonneg_left hlen (by positivity)
            _ = Ma * ((Ma * MX * C1 / c) ^ 2 * (C1 / c)) * |h| ^ 3 := by ring
            _ ≤ Ctail * |h| ^ 3 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hMa_pos.le) (by positivity)
      · -- Case u(T) ≠ 0, so T = d and u(d) > 0
        have hT_eq_d : firstZero u d = d := hT_end.resolve_left huT_zero
        have hu_d_pos : 0 < u d := by
          have hge : 0 ≤ u d := by
            have : (𝓝[Ico 0 d] d).NeBot := right_nhdsWithin_Ico_neBot hd
            exact ge_of_tendsto ((huc d ⟨hd.le, le_rfl⟩).mono Ico_subset_Icc_self)
              (eventually_of_mem self_mem_nhdsWithin fun s hs => (hT_pos_u s (by rw [hT_eq_d]; exact hs)).le)
          exact lt_of_le_of_ne hge (by intro hz; exact huT_zero (by change u (firstZero u d) = 0; rw [hT_eq_d, ← hz]))
        obtain ⟨tm0, htm0_mem, htm0_min⟩ := isCompact_Icc.exists_isMinOn
          (⟨0, le_rfl, hd.le⟩ : (Icc 0 d).Nonempty) huc
        have hm0_pos : 0 < u tm0 := by
          rcases htm0_mem.2.eq_or_lt with heq | hlt
          · rwa [heq]
          · exact hT_pos_u tm0 ⟨htm0_mem.1, by rwa [hT_eq_d]⟩
        set δh : ℝ := u tm0 / (2 * (C1 + 1))
        have hC1_1_pos : 0 < C1 + 1 := by linarith only [hC1_nn]
        have hδh_pos : 0 < δh := div_pos hm0_pos (by linarith only [hC1_1_pos])
        refine ⟨δh, hδh_pos, 0, le_rfl, fun η' hη' hhl => ?_⟩
        have hT'_eq : TFam η' = d := by
          have hall_pos : ∀ t ∈ Icc 0 d, 0 < uFam η' t := fun t ht => by
            have h1 : u tm0 ≤ u t := htm0_min ht
            have h2 : |uFam η' t - u t| ≤ C1 * |η' - η| := (norm_fst_le _).trans (hX_lip η hη η' hη' t ht)
            have h3 : |η' - η| * C1 < u tm0 / 2 := by
              have hstep1 : |η' - η| * C1 ≤ δh * C1 := mul_le_mul_of_nonneg_right hhl hC1_nn
              have hstep2 : δh * C1 < δh * (C1 + 1) := mul_lt_mul_of_pos_left (by linarith only []) hδh_pos
              have hstep3 : δh * (C1 + 1) = u tm0 / 2 := by
                have hne1 : (C1 + 1) ≠ 0 := hC1_1_pos.ne'
                dsimp only [δh]; field_simp [hne1]
              linarith only [hstep1, hstep2, hstep3]
            have h4 : -(C1 * |η' - η|) ≤ uFam η' t - u t := (abs_le.mp h2).1
            linarith only [h1, h3, h4, hm0_pos, mul_comm C1 |η' - η|]
          dsimp only [TFam, firstZero]
          have hset : ({t ∈ Ioc 0 d | uFam η' t = 0} ∪ {d}) = {d} := by
            ext t; simp only [mem_union, mem_ofPred_eq, mem_singleton_iff, or_iff_right_iff_imp]
            rintro ⟨ht, hz⟩; exact absurd hz (hall_pos t ⟨ht.1.le, ht.2⟩).ne'
          rw [hset, csInf_singleton]
        change |∫ t in firstZero u d..TFam η', aFam η' t * uFam η' t ^ 2| ≤ 0 * |η' - η| ^ 3
        rw [hT_eq_d, hT'_eq, intervalIntegral.integral_same, abs_zero, zero_mul]
    obtain ⟨δh, hδh_pos, Ctail, hCtail_nn, htail_bd⟩ := htail
    have hCmain_nn : 0 ≤ Cmain := by
      have h1 : 0 ≤ Mb * C1 ^ 2 := mul_nonneg hMb_nn (sq_nonneg C1)
      have h2 : 0 ≤ 2 * Mb * MX * C1 := mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hMb_nn) hMX_pos.le) hC1_nn
      have h3 : 0 ≤ Ma * C1 ^ 2 := mul_nonneg hMa_pos.le (sq_nonneg C1)
      have h4 : 0 ≤ 2 * Ma * MX * C2 := mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hMa_pos.le) hMX_pos.le) hC2_nn
      exact mul_nonneg hd.le (by linarith only [h1, h2, h3, h4])
    refine ⟨gη, ?_, hgη_nn, ?_⟩
    · rw [hasDerivWithinAt_iff_tendsto_slope]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      set δf : ℝ := min δh (min 1 (ε / (2 * (Cmain + Ctail + 1))))
      have hδf_pos : 0 < δf :=
        lt_min hδh_pos (lt_min one_pos (div_pos hε (by linarith only [hCmain_nn, hCtail_nn])))
      refine ⟨δf, hδf_pos, fun η' ⟨hη', hne⟩ hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hne' : η' - η ≠ 0 := sub_ne_zero.mpr hne
      have hle_δh : |η' - η| ≤ δh := hdist.le.trans (min_le_left _ _)
      have hle_1 : |η' - η| ≤ 1 := hdist.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hsplit : MFam η' - MFam η =
          (∫ t in (0 : ℝ)..T, (aFam η' t * (uFam η' t) ^ 2 - a t * (u t) ^ 2)) +
          ∫ t in T..TFam η', aFam η' t * (uFam η' t) ^ 2 := by
        have hsol' := (hXfam η' hη').2.2
        have hu'0 : 0 < uFam η' 0 := by rwa [show uFam η' 0 = u₀ 0 from congrArg Prod.fst (hXfam η' hη').2.1]
        have hT' := (firstZero_spec hd (scalarSol_continuousOn hsol').1 hu'0).1
        have hi' : ContinuousOn (fun t => aFam η' t * (uFam η' t) ^ 2) (Icc 0 d) :=
          (haFam_cont η').mul ((scalarSol_continuousOn hsol').1.pow 2)
        have hi : ContinuousOn (fun t => a t * (u t) ^ 2) (Icc 0 d) := (haFam_cont η).mul (huc.pow 2)
        have h1 : IntervalIntegrable (fun t => aFam η' t * (uFam η' t) ^ 2) volume 0 T :=
          (hi'.mono (by rw [uIcc_of_le hT_mem.1.le]; exact hsub0T)).intervalIntegrable
        have h2 : IntervalIntegrable (fun t => aFam η' t * (uFam η' t) ^ 2) volume T (TFam η') :=
          (hi'.mono (by
            intro s hs
            rw [mem_uIcc] at hs
            rcases hs with ⟨l, r⟩ | ⟨l, r⟩
            · exact ⟨hT_mem.1.le.trans l, r.trans hT'.2⟩
            · exact ⟨hT'.1.le.trans l, r.trans hT_mem.2⟩)).intervalIntegrable
        have h3 : IntervalIntegrable (fun t => a t * (u t) ^ 2) volume 0 T :=
          (hi.mono (by rw [uIcc_of_le hT_mem.1.le]; exact hsub0T)).intervalIntegrable
        have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
        rw [intervalIntegral.integral_sub h1 h3]
        dsimp only [MFam]; linarith only [hadj]
      rw [slope_def_field, show (MFam η' - MFam η) / (η' - η) - gη =
          ((∫ t in (0 : ℝ)..T, (aFam η' t * (uFam η' t) ^ 2 - a t * (u t) ^ 2)) - (η' - η) * gη +
           ∫ t in T..TFam η', aFam η' t * (uFam η' t) ^ 2) / (η' - η) by
          rw [hsplit]; field_simp [hne']; ring,
        abs_div]
      have hnum : |((∫ t in (0 : ℝ)..T, (aFam η' t * (uFam η' t) ^ 2 - a t * (u t) ^ 2)) - (η' - η) * gη) +
          ∫ t in T..TFam η', aFam η' t * (uFam η' t) ^ 2| ≤ (Cmain + Ctail) * |η' - η| ^ 2 := by
        have h1 := hmain_bd η' hη'
        rw [← sq_abs] at h1
        have h2 := htail_bd η' hη' hle_δh
        have h3 : |η' - η| ^ 3 ≤ |η' - η| ^ 2 := by
          calc |η' - η| ^ 3 = |η' - η| ^ 2 * |η' - η| := by ring
            _ ≤ |η' - η| ^ 2 * 1 := mul_le_mul_of_nonneg_left hle_1 (sq_nonneg _)
            _ = |η' - η| ^ 2 := mul_one _
        exact (abs_add_le _ _).trans
          ((add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left h3 hCtail_nn))).trans_eq (by ring))
      calc _ ≤ (Cmain + Ctail) * |η' - η| ^ 2 / |η' - η| :=
            div_le_div_of_nonneg_right hnum (abs_nonneg _)
        _ = (Cmain + Ctail) * |η' - η| := by
            have habs : |η' - η| ≠ 0 := abs_ne_zero.mpr hne'
            field_simp [habs]
        _ < ε := by
            have hlt : |η' - η| < ε / (2 * (Cmain + Ctail + 1)) :=
              lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
            have hpos : 0 < Cmain + Ctail + 1 := by linarith only [hCmain_nn, hCtail_nn]
            calc (Cmain + Ctail) * |η' - η|
                ≤ (Cmain + Ctail + 1) * |η' - η| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
              _ < (Cmain + Ctail + 1) * (ε / (2 * (Cmain + Ctail + 1))) := mul_lt_mul_of_pos_left hlt hpos
              _ = ε / 2 := by field_simp [hpos.ne']
              _ < ε := by linarith
    · intro hη0
      obtain ⟨ts, hts, hlt⟩ := hstrict
      have hts' : ts ∈ Ico 0 T := by
        dsimp only [T]; rwa [hη0, hT0_eq]
      exact intervalIntegral.integral_pos hT_mem.1 ((hb_cont.mono hsub0T).mul hK_cont)
        (fun t ht => mul_nonneg (hb_nn t (hsub0T ⟨ht.1.le, ht.2⟩)) (hK_nn t ⟨ht.1.le, ht.2⟩))
        ⟨ts, ⟨hts'.1, hts'.2.le⟩, mul_pos (sub_pos.mpr hlt) (hK_pos ts hts')⟩
  -- Conclude M_d(0) < M_d(1) from monotonicity and positive derivative at 0
  rw [← hM0_eq, ← hM1_eq]
  have hmono : MonotoneOn MFam (Icc 0 1) :=
    monotoneOn_Icc_hd
      (f' := fun η => if hη : η ∈ Icc (0 : ℝ) 1 then (hderiv_M η hη).choose else 0)
      (fun η hη => by simp only [dif_pos hη]; exact (hderiv_M η hη).choose_spec.1)
      (fun η hi => by
        have hm : η ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hi
        simp only [dif_pos hm]; exact (hderiv_M η hm).choose_spec.2.1)
  obtain ⟨g0, hg0_d, _, hg0_p⟩ := hderiv_M 0 ⟨le_rfl, zero_le_one⟩
  have hg0_pos : 0 < g0 := hg0_p rfl
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hg0_d).mono_left
    (nhdsWithin_mono 0 fun x (hx : x ∈ Ioc (0 : ℝ) 1) => ⟨⟨hx.1.le, hx.2⟩, hx.1.ne'⟩)
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioc_neBot zero_lt_one
  obtain ⟨ε, hε_pos, hε_mem⟩ := ((hslope.eventually (lt_mem_nhds hg0_pos)).and self_mem_nhdsWithin).exists
  rw [slope_def_field, sub_zero] at hε_pos
  have hM_lt : MFam 0 < MFam ε := by
    have := mul_pos hε_pos hε_mem.1
    rw [div_mul_cancel₀ _ hε_mem.1.ne'] at this
    linarith
  exact lt_of_lt_of_le hM_lt (hmono ⟨hε_mem.1.le, hε_mem.2⟩ ⟨zero_le_one, le_rfl⟩ hε_mem.2)

end SuraganLemma

/-! ### Part 5C: Suragan's Half-Turn Comparison & No Forced Closed Orbit -/

section SuraganThm

private lemma hda_comp_add {f : ℝ → ℝ} {f' : ℝ} (t₀ s : ℝ) (hf : HasDerivAt f f' (t₀ + s)) :
    HasDerivAt (fun u => f (t₀ + u)) f' s := by
  simpa [Function.comp_def, one_smul] using HasDerivAt.scomp (𝕜 := ℝ) s hf ((hasDerivAt_id s).const_add t₀)

private lemma hda_comp_sub {f : ℝ → ℝ} {f' : ℝ} (t₀ s : ℝ) (hf : HasDerivAt f f' (t₀ - s)) :
    HasDerivAt (fun u => f (t₀ - u)) (-f') s := by
  have hrv : HasDerivAt (fun u : ℝ => t₀ - u) (-1) s := by
    have := (hasDerivAt_const s t₀).sub (hasDerivAt_id s); rwa [zero_sub] at this
  simpa [Function.comp_def, neg_one_smul] using HasDerivAt.scomp (𝕜 := ℝ) s hf hrv

private lemma hda_neg {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun u => -f u) (-f') s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  refine hf.neg.congr fun t => ?_
  simp only [smul_eq_mul]; ring

private lemma hda_const_sub {f : ℝ → ℝ} {f' : ℝ} (c s : ℝ) (hf : HasDerivAt f f' s) :
    HasDerivAt (fun u => c - f u) (-f') s := by
  simpa [sub_eq_add_neg] using (hda_neg hf).const_add c

private lemma hda_comp_add_right {f : ℝ → ℝ} {f' : ℝ} (P s : ℝ) (hf : HasDerivAt f f' (s + P)) :
    HasDerivAt (fun u => f (u + P)) f' s := by
  simpa [Function.comp_def, one_smul] using HasDerivAt.scomp (𝕜 := ℝ) s hf ((hasDerivAt_id s).add_const P)

/-- Planar forced harmonic oscillator Y'' + Y = -c ∇H(Y), where H(Y) = Y₁ / ‖Y‖. -/
def IsForcedOsc (c : ℝ) (Y₁ Y₂ : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt Y₁ (deriv Y₁ t) t ∧ HasDerivAt Y₂ (deriv Y₂ t) t ∧
    HasDerivAt (deriv Y₁)
      (-Y₁ t - c * (Y₂ t) ^ 2 / (Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2)) ^ 3) t ∧
    HasDerivAt (deriv Y₂)
      (-Y₂ t + c * (Y₁ t * Y₂ t) / (Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2)) ^ 3) t

lemma IsForcedOsc.cont {c : ℝ} {Y₁ Y₂ : ℝ → ℝ} (h : IsForcedOsc c Y₁ Y₂) :
    Continuous Y₁ ∧ Continuous Y₂ :=
  ⟨continuous_iff_continuousAt.mpr fun t => (h t).1.continuousAt,
   continuous_iff_continuousAt.mpr fun t => (h t).2.1.continuousAt⟩

lemma IsForcedOsc.cont_d1 {c : ℝ} {Y₁ Y₂ : ℝ → ℝ} (h : IsForcedOsc c Y₁ Y₂) :
    Continuous (deriv Y₁) ∧ Continuous (deriv Y₂) :=
  ⟨continuous_iff_continuousAt.mpr fun t => (h t).2.2.1.continuousAt,
   continuous_iff_continuousAt.mpr fun t => (h t).2.2.2.continuousAt⟩

lemma IsForcedOsc.shift {c : ℝ} {Y₁ Y₂ : ℝ → ℝ} (h : IsForcedOsc c Y₁ Y₂) (t₀ : ℝ) :
    IsForcedOsc c (fun t => Y₁ (t₀ + t)) (fun t => Y₂ (t₀ + t)) := by
  have hsh : ∀ s, HasDerivAt (fun u : ℝ => t₀ + u) 1 s := fun s =>
    by simpa using (hasDerivAt_id s).const_add t₀
  have hcomp : ∀ {f : ℝ → ℝ} {f' s : ℝ}, HasDerivAt f f' (t₀ + s) →
      HasDerivAt (fun u => f (t₀ + u)) f' s := fun {f f' s} hf => by
    have := HasDerivAt.scomp (𝕜 := ℝ) s hf (hsh s)
    simpa [Function.comp_def, one_smul] using this
  have hd1 : ∀ s, deriv (fun u => Y₁ (t₀ + u)) s = deriv Y₁ (t₀ + s) := fun s => (hcomp (h (t₀ + s)).1).deriv
  have hd2 : ∀ s, deriv (fun u => Y₂ (t₀ + u)) s = deriv Y₂ (t₀ + s) := fun s => (hcomp (h (t₀ + s)).2.1).deriv
  intro t
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd1]; exact hcomp (h (t₀ + t)).1
  · rw [hd2]; exact hcomp (h (t₀ + t)).2.1
  · rw [show deriv (fun u => Y₁ (t₀ + u)) = fun s => deriv Y₁ (t₀ + s) from funext hd1]
    exact hcomp (h (t₀ + t)).2.2.1
  · rw [show deriv (fun u => Y₂ (t₀ + u)) = fun s => deriv Y₂ (t₀ + s) from funext hd2]
    exact hcomp (h (t₀ + t)).2.2.2

lemma IsForcedOsc.rev_reflectY {c : ℝ} {Y₁ Y₂ : ℝ → ℝ} (h : IsForcedOsc c Y₁ Y₂) (t₀ : ℝ) :
    IsForcedOsc c (fun t => Y₁ (t₀ - t)) (fun t => -Y₂ (t₀ - t)) := by
  have hrv : ∀ s, HasDerivAt (fun u : ℝ => t₀ - u) (-1) s := fun s => by
    have := (hasDerivAt_const s t₀).sub (hasDerivAt_id s)
    rwa [zero_sub] at this
  have hcomp : ∀ {f : ℝ → ℝ} {f' s : ℝ}, HasDerivAt f f' (t₀ - s) →
      HasDerivAt (fun u => f (t₀ - u)) (-f') s := fun {f f' s} hf => by
    have := HasDerivAt.scomp (𝕜 := ℝ) s hf (hrv s)
    simpa [Function.comp_def, neg_one_smul] using this
  have hd1 : ∀ s, deriv (fun u => Y₁ (t₀ - u)) s = -deriv Y₁ (t₀ - s) := fun s => (hcomp (h (t₀ - s)).1).deriv
  have hd2 : ∀ s, deriv (fun u => -Y₂ (t₀ - u)) s = deriv Y₂ (t₀ - s) := fun s => by
    have := (hcomp (h (t₀ - s)).2.1).neg.deriv; rwa [neg_neg] at this
  intro t
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd1]; exact hcomp (h (t₀ - t)).1
  · rw [hd2]; exact hda_neg (hcomp (h (t₀ - t)).2.1) |>.congr_deriv (neg_neg _)
  · rw [show deriv (fun u => Y₁ (t₀ - u)) = fun s => -deriv Y₁ (t₀ - s) from funext hd1]
    exact (hda_neg (hcomp (h (t₀ - t)).2.2.1)).congr_deriv (by simp; ring)
  · rw [show deriv (fun u => -Y₂ (t₀ - u)) = fun s => deriv Y₂ (t₀ - s) from funext hd2]
    exact (hcomp (h (t₀ - t)).2.2.2).congr_deriv (by simp; ring)

lemma IsForcedOsc.neg {c : ℝ} {Y₁ Y₂ : ℝ → ℝ} (h : IsForcedOsc c Y₁ Y₂) :
    IsForcedOsc (-c) (fun t => -Y₁ t) (fun t => -Y₂ t) := by
  intro t
  have hd1 : deriv (fun u => -Y₁ u) = fun s => -deriv Y₁ s := funext fun s => (hda_neg (h s).1).deriv
  have hd2 : deriv (fun u => -Y₂ u) = fun s => -deriv Y₂ s := funext fun s => (hda_neg (h s).2.1).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd1]; exact hda_neg (h t).1
  · rw [hd2]; exact hda_neg (h t).2.1
  · rw [hd1]; exact (hda_neg (h t).2.2.1).congr_deriv (by simp; ring)
  · rw [hd2]; exact (hda_neg (h t).2.2.2).congr_deriv (by simp; ring)

lemma IsForcedOsc.scale {c α : ℝ} (hα : 0 < α) {Y₁ Y₂ : ℝ → ℝ} (h : IsForcedOsc c Y₁ Y₂) :
    IsForcedOsc (α ^ 2 * c) (fun t => α * Y₁ t) (fun t => α * Y₂ t) := by
  intro t
  have hd1 : deriv (fun u => α * Y₁ u) = fun s => α * deriv Y₁ s :=
    funext fun s => ((h s).1.const_mul α).deriv
  have hd2 : deriv (fun u => α * Y₂ u) = fun s => α * deriv Y₂ s :=
    funext fun s => ((h s).2.1.const_mul α).deriv
  have hsq : Real.sqrt ((α * Y₁ t) ^ 2 + (α * Y₂ t) ^ 2) =
      α * Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) := by
    rw [show (α * Y₁ t) ^ 2 + (α * Y₂ t) ^ 2 = α ^ 2 * ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd1]; exact (h t).1.const_mul α
  · rw [hd2]; exact (h t).2.1.const_mul α
  · rw [hd1]; refine ((h t).2.2.1.const_mul α).congr_deriv ?_
    rw [hsq]
    by_cases hr : Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) = 0
    · simp [hr]
    · field_simp [hα.ne', hr]
  · rw [hd2]; refine ((h t).2.2.2.const_mul α).congr_deriv ?_
    rw [hsq]
    by_cases hr : Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) = 0
    · simp [hr]
    · field_simp [hα.ne', hr]

lemma forced_energy_const {c : ℝ} {Y₁ Y₂ : ℝ → ℝ} (h : IsForcedOsc c Y₁ Y₂)
    (hne : ∀ t, 0 < (Y₁ t) ^ 2 + (Y₂ t) ^ 2) :
    ∀ t, (Y₁ t) ^ 2 + (Y₂ t) ^ 2 + (deriv Y₁ t) ^ 2 + (deriv Y₂ t) ^ 2 +
      2 * c * (Y₁ t / Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2)) =
      (Y₁ 0) ^ 2 + (Y₂ 0) ^ 2 + (deriv Y₁ 0) ^ 2 + (deriv Y₂ 0) ^ 2 +
      2 * c * (Y₁ 0 / Real.sqrt ((Y₁ 0) ^ 2 + (Y₂ 0) ^ 2)) := by
  let E : ℝ → ℝ := fun t => (Y₁ t) ^ 2 + (Y₂ t) ^ 2 + (deriv Y₁ t) ^ 2 + (deriv Y₂ t) ^ 2 +
    2 * c * (Y₁ t / Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2))
  have hd : ∀ t, HasDerivAt E 0 t := by
    intro t
    have ⟨h1, h2, h1', h2'⟩ := h t
    set r := Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (hne t)
    have hr_sq : r ^ 2 = (Y₁ t) ^ 2 + (Y₂ t) ^ 2 := Real.sq_sqrt (hne t).le
    have hsum_d : HasDerivAt (fun s => (Y₁ s) ^ 2 + (Y₂ s) ^ 2)
        (2 * Y₁ t * deriv Y₁ t + 2 * Y₂ t * deriv Y₂ t) t :=
      ((h1.pow 2).add (h2.pow 2)).congr_deriv (by ring)
    have hr_d : HasDerivAt (fun s => Real.sqrt ((Y₁ s) ^ 2 + (Y₂ s) ^ 2))
        ((Y₁ t * deriv Y₁ t + Y₂ t * deriv Y₂ t) / r) t :=
      (hsum_d.sqrt (hne t).ne').congr_deriv (by change _ / (2 * r) = _ / r; field_simp [hr_pos.ne'])
    have hH_d := (h1.div hr_d hr_pos.ne').const_mul (2 * c)
    have hkin_d := (hsum_d.add (h1'.pow 2)).add (h2'.pow 2)
    refine (hkin_d.add hH_d).congr_deriv ?_
    have hr_ne : r ≠ 0 := hr_pos.ne'
    change (2 * Y₁ t * deriv Y₁ t + 2 * Y₂ t * deriv Y₂ t +
        2 * (deriv Y₁ t) ^ 1 * (-Y₁ t - c * (Y₂ t) ^ 2 / r ^ 3) +
        2 * (deriv Y₂ t) ^ 1 * (-Y₂ t + c * (Y₁ t * Y₂ t) / r ^ 3)) +
        2 * c * ((deriv Y₁ t * r - Y₁ t * ((Y₁ t * deriv Y₁ t + Y₂ t * deriv Y₂ t) / r)) / r ^ 2) = 0
    simp only [pow_one]
    field_simp [hr_ne]
    rw [hr_sq]; ring
  intro t
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- Derivative of polar angle satisfies r * θ' = -Y₁' sin θ + Y₂' cos θ. -/
lemma polar_deriv_eq {Y₁ Y₂ θ : ℝ → ℝ} {t : ℝ}
    (h1 : HasDerivAt Y₁ (deriv Y₁ t) t) (h2 : HasDerivAt Y₂ (deriv Y₂ t) t)
    (hr_pos : 0 < (Y₁ t) ^ 2 + (Y₂ t) ^ 2)
    (hθ_d : HasDerivAt θ (deriv θ t) t)
    (hpol : ∀ s,
      Y₁ s = Real.sqrt ((Y₁ s) ^ 2 + (Y₂ s) ^ 2) * Real.cos (θ s) ∧
      Y₂ s = Real.sqrt ((Y₁ s) ^ 2 + (Y₂ s) ^ 2) * Real.sin (θ s)) :
    Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) * deriv θ t =
      -deriv Y₁ t * Real.sin (θ t) + deriv Y₂ t * Real.cos (θ t) := by
  set r : ℝ → ℝ := fun s => Real.sqrt ((Y₁ s) ^ 2 + (Y₂ s) ^ 2)
  set v : ℝ := deriv Y₁ t * Real.cos (θ t) + deriv Y₂ t * Real.sin (θ t)
  have hrp : 0 < r t := Real.sqrt_pos.mpr hr_pos
  have hsum_d : HasDerivAt (fun s => (Y₁ s) ^ 2 + (Y₂ s) ^ 2)
      (2 * Y₁ t * deriv Y₁ t + 2 * Y₂ t * deriv Y₂ t) t :=
    ((h1.pow 2).add (h2.pow 2)).congr_deriv (by ring)
  have hr_d : HasDerivAt r v t :=
    (hsum_d.sqrt hr_pos.ne').congr_deriv (by
      have h1e := (hpol t).1; have h2e := (hpol t).2
      change (2 * Y₁ t * deriv Y₁ t + 2 * Y₂ t * deriv Y₂ t) / (2 * r t) = v
      have hnum : 2 * Y₁ t * deriv Y₁ t + 2 * Y₂ t * deriv Y₂ t = 2 * r t * v := by
        have h1e' : Y₁ t = r t * Real.cos (θ t) := h1e
        have h2e' : Y₂ t = r t * Real.sin (θ t) := h2e
        generalize hr_eq : r t = R_
        rw [hr_eq] at h1e' h2e'
        rw [h1e', h2e']; dsimp only [v]; ring
      change (2 * Y₁ t * deriv Y₁ t + 2 * Y₂ t * deriv Y₂ t) / (2 * r t) = v
      rw [hnum]; field_simp [hrp.ne'])
  have h1' : deriv Y₁ t = v * Real.cos (θ t) - r t * deriv θ t * Real.sin (θ t) := by
    have hd : HasDerivAt (fun s => r s * Real.cos (θ s))
        (v * Real.cos (θ t) - r t * deriv θ t * Real.sin (θ t)) t :=
      (hr_d.mul ((Real.hasDerivAt_cos (θ t)).comp t hθ_d)).congr_deriv (by simp only [Function.comp_apply]; ring)
    have heq : (fun s => r s * Real.cos (θ s)) = Y₁ := funext fun s => (hpol s).1.symm
    have hdv := hd.deriv
    rw [heq] at hdv; exact hdv
  have h2' : deriv Y₂ t = v * Real.sin (θ t) + r t * deriv θ t * Real.cos (θ t) := by
    have hd : HasDerivAt (fun s => r s * Real.sin (θ s))
        (v * Real.sin (θ t) + r t * deriv θ t * Real.cos (θ t)) t :=
      (hr_d.mul ((Real.hasDerivAt_sin (θ t)).comp t hθ_d)).congr_deriv (by simp only [Function.comp_apply]; ring)
    have heq : (fun s => r s * Real.sin (θ s)) = Y₂ := funext fun s => (hpol s).2.symm
    have hdv := hd.deriv
    rw [heq] at hdv; exact hdv
  rw [h1', h2']
  linear_combination -(r t * deriv θ t * Real.cos_sq_add_sin_sq (θ t))

/-- Levi-Civita square-root coordinate satisfies the scalar ODE with a(t) = 1 / r(t). -/
lemma levi_civita_sol {c h : ℝ} {Y₁ Y₂ θ : ℝ → ℝ}
    (hosc : IsForcedOsc c Y₁ Y₂)
    (hr_pos_sq : ∀ t, 0 < (Y₁ t) ^ 2 + (Y₂ t) ^ 2)
    (hθ_d : ∀ t, HasDerivAt θ (deriv θ t) t)
    (hpol : ∀ t,
      Y₁ t = Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) * Real.cos (θ t) ∧
      Y₂ t = Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) * Real.sin (θ t))
    (hE : ∀ t,
      (Y₁ t) ^ 2 + (Y₂ t) ^ 2 + (deriv Y₁ t) ^ 2 + (deriv Y₂ t) ^ 2 +
        2 * c * Real.cos (θ t) = 1 - 2 * c) :
    let r : ℝ → ℝ := fun t => Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2)
    let v : ℝ → ℝ := fun t => deriv Y₁ t * Real.cos (θ t) + deriv Y₂ t * Real.sin (θ t)
    let z : ℝ → ℝ := fun t => -deriv Y₁ t * Real.sin (θ t) + deriv Y₂ t * Real.cos (θ t)
    let u : ℝ → ℝ := fun t => Real.sqrt (r t) * Real.sin (θ t / 2)
    let p : ℝ → ℝ := fun t => (Real.sqrt (r t) / 2) * (v t * Real.sin (θ t / 2) + z t * Real.cos (θ t / 2))
    IsScalarSol (fun t => 1 / r t) u p h := by
  intro r v z u p t _
  have ⟨h1, h2, h1', h2'⟩ := hosc t
  have hrp : 0 < r t := Real.sqrt_pos.mpr (hr_pos_sq t)
  have hrsq : (r t) ^ 2 = (Y₁ t) ^ 2 + (Y₂ t) ^ 2 := Real.sq_sqrt (hr_pos_sq t).le
  have hY1 : Y₁ t = r t * Real.cos (θ t) := (hpol t).1
  have hY2 : Y₂ t = r t * Real.sin (θ t) := (hpol t).2
  have hcs : Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t)
  have hsum_d : HasDerivAt (fun s => (Y₁ s) ^ 2 + (Y₂ s) ^ 2)
      (2 * Y₁ t * deriv Y₁ t + 2 * Y₂ t * deriv Y₂ t) t :=
    ((h1.pow 2).add (h2.pow 2)).congr_deriv (by ring)
  have hr_d : HasDerivAt r (v t) t :=
    (hsum_d.sqrt (hr_pos_sq t).ne').congr_deriv (by
      change (2 * Y₁ t * deriv Y₁ t + 2 * Y₂ t * deriv Y₂ t) / (2 * r t) = v t
      rw [hY1, hY2]; dsimp only [v]; field_simp [hrp.ne'])
  have hθ'_eq : deriv θ t = z t / r t := by
    have := polar_deriv_eq h1 h2 (hr_pos_sq t) (hθ_d t) hpol
    exact (eq_div_iff hrp.ne').mpr (by linarith only [this])
  have hY1'_pol : deriv Y₁ t = v t * Real.cos (θ t) - z t * Real.sin (θ t) := by
    dsimp only [v, z]
    linear_combination -(deriv Y₁ t * hcs)
  have hY2'_pol : deriv Y₂ t = v t * Real.sin (θ t) + z t * Real.cos (θ t) := by
    dsimp only [v, z]
    linear_combination -(deriv Y₂ t * hcs)
  have hv_d : HasDerivAt v ((z t) ^ 2 / r t - r t) t := by
    have hd := (h1'.mul ((Real.hasDerivAt_cos (θ t)).comp t (hθ_d t))).add
      (h2'.mul ((Real.hasDerivAt_sin (θ t)).comp t (hθ_d t)))
    refine hd.congr_deriv ?_
    have hrne : r t ≠ 0 := hrp.ne'
    change (-Y₁ t - c * (Y₂ t) ^ 2 / (r t) ^ 3) * Real.cos (θ t) +
        deriv Y₁ t * (-Real.sin (θ t) * deriv θ t) +
        ((-Y₂ t + c * (Y₁ t * Y₂ t) / (r t) ^ 3) * Real.sin (θ t) +
        deriv Y₂ t * (Real.cos (θ t) * deriv θ t)) = (z t) ^ 2 / r t - r t
    rw [hY1, hY2, hθ'_eq]; dsimp only [z]
    field_simp [hrne]
    linear_combination -(r t ^ 2 * hcs)
  have hz_d : HasDerivAt z (c * Real.sin (θ t) / r t - v t * z t / r t) t := by
    have hd := (h1'.neg.mul ((Real.hasDerivAt_sin (θ t)).comp t (hθ_d t))).add
      (h2'.mul ((Real.hasDerivAt_cos (θ t)).comp t (hθ_d t)))
    refine hd.congr_deriv ?_
    have hrne : r t ≠ 0 := hrp.ne'
    change -(-Y₁ t - c * (Y₂ t) ^ 2 / (r t) ^ 3) * Real.sin (θ t) +
        (-deriv Y₁ t) * (Real.cos (θ t) * deriv θ t) +
        ((-Y₂ t + c * (Y₁ t * Y₂ t) / (r t) ^ 3) * Real.cos (θ t) +
        deriv Y₂ t * (-Real.sin (θ t) * deriv θ t)) = c * Real.sin (θ t) / r t - v t * z t / r t
    rw [hY1, hY2, hθ'_eq]; dsimp only [v, z]
    field_simp [hrne]
    linear_combination c * Real.sin (θ t) * hcs
  have hsq_r_d : HasDerivAt (fun s => Real.sqrt (r s)) (v t / (2 * Real.sqrt (r t))) t :=
    hr_d.sqrt hrp.ne'
  have hw_d : HasDerivAt (fun s => θ s / 2) (z t / (2 * r t)) t :=
    ((hθ_d t).div_const 2).congr_deriv (by rw [hθ'_eq]; ring)
  have hsinw_d := (Real.hasDerivAt_sin (θ t / 2)).comp t hw_d
  have hcosw_d := (Real.hasDerivAt_cos (θ t / 2)).comp t hw_d
  have hu_d : HasDerivAt u ((1 / r t) * p t) t := by
    refine (hsq_r_d.mul hsinw_d).congr_deriv ?_
    have hsr_pos : 0 < Real.sqrt (r t) := Real.sqrt_pos.mpr hrp
    have hsr_sq : (Real.sqrt (r t)) ^ 2 = r t := Real.sq_sqrt hrp.le
    simp only [Function.comp_apply, p]
    field_simp [hrp.ne', hsr_pos.ne']
    rw [hsr_sq]; ring
  have hp_d : HasDerivAt p (((1 / r t) / 4 - 3 / (4 * (1 / r t))) * u t) t := by
    have hbr := (hv_d.mul hsinw_d).add (hz_d.mul hcosw_d)
    refine ((hsq_r_d.div_const 2).mul hbr).congr_deriv ?_
    have hsr_pos : 0 < Real.sqrt (r t) := Real.sqrt_pos.mpr hrp
    have hsr_sq : (Real.sqrt (r t)) ^ 2 = r t := Real.sq_sqrt hrp.le
    have henergy : (v t) ^ 2 + (z t) ^ 2 = 1 - 2 * c * (1 + Real.cos (θ t)) - (r t) ^ 2 := by
      have h1e := hE t
      have hkin : (v t) ^ 2 + (z t) ^ 2 = (deriv Y₁ t) ^ 2 + (deriv Y₂ t) ^ 2 := by
        rw [hY1'_pol, hY2'_pol]
        linear_combination ((v t) ^ 2 + (z t) ^ 2) * hcs.symm
      rw [hkin, ← hrsq] at *
      linarith only [h1e]
    have htrig : 2 * Real.sin (θ t) * Real.cos (θ t / 2) = 2 * (1 + Real.cos (θ t)) * Real.sin (θ t / 2) := by
      have hs : Real.sin (θ t) = 2 * Real.sin (θ t / 2) * Real.cos (θ t / 2) := by
        have := Real.sin_two_mul (θ t / 2); rwa [show 2 * (θ t / 2) = θ t by ring] at this
      have hc : Real.cos (θ t) = 2 * Real.cos (θ t / 2) ^ 2 - 1 := by
        have := Real.cos_two_mul (θ t / 2); rwa [show 2 * (θ t / 2) = θ t by ring] at this
      rw [hs, hc]; ring
    simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, u]
    have henergy' : v t ^ 2 + z t ^ 2 = 1 - 2 * c * (1 + Real.cos (θ t)) - r t ^ 2 := henergy
    generalize hv_eq : v t = V
    generalize hz_eq : z t = Z
    generalize hrt_eq : r t = R_
    rw [hv_eq, hz_eq, hrt_eq] at henergy'
    rw [hrt_eq] at hsr_sq hrp
    have hsr_pos' : 0 < Real.sqrt R_ := Real.sqrt_pos.mpr hrp
    field_simp [hrp.ne', hsr_pos'.ne']
    rw [hsr_sq]
    linear_combination (4 * R_) * (Real.sin (θ t / 2) * henergy' + c * htrig)
  exact (hu_d.prodMk hp_d).hasDerivWithinAt

/-- Reference free harmonic oscillator polar description on [0, π]. -/
lemma reference_polar {r₀ v₀ z₀ : ℝ} (hr₀ : 0 < r₀) (hz₀ : 0 < z₀)
    (hunit : r₀ ^ 2 + v₀ ^ 2 + z₀ ^ 2 = 1) :
    let Q₁ : ℝ → ℝ := fun t => -r₀ * Real.cos t - v₀ * Real.sin t
    let Q₂ : ℝ → ℝ := fun t => -z₀ * Real.sin t
    let R : ℝ → ℝ := fun t => Real.sqrt ((Q₁ t) ^ 2 + (Q₂ t) ^ 2)
    let θ₀ : ℝ → ℝ := fun t => Real.pi + ∫ s in (0 : ℝ)..t, r₀ * z₀ / (R s) ^ 2
    IsForcedOsc 0 Q₁ Q₂ ∧
    (∀ t, 0 < (Q₁ t) ^ 2 + (Q₂ t) ^ 2) ∧
    (∀ t, HasDerivAt θ₀ (deriv θ₀ t) t ∧ 0 < deriv θ₀ t) ∧
    (∀ t, Q₁ t = R t * Real.cos (θ₀ t) ∧ Q₂ t = R t * Real.sin (θ₀ t)) ∧
    (∀ t, (Q₁ t) ^ 2 + (Q₂ t) ^ 2 + (deriv Q₁ t) ^ 2 + (deriv Q₂ t) ^ 2 = 1) ∧
    θ₀ 0 = Real.pi ∧ θ₀ Real.pi = 2 * Real.pi ∧
    (∀ t ∈ Ioo (0 : ℝ) Real.pi, θ₀ t ∈ Ioo Real.pi (2 * Real.pi)) := by
  intro Q₁ Q₂ R θ₀
  have hQ1d : ∀ t, HasDerivAt Q₁ (r₀ * Real.sin t - v₀ * Real.cos t) t := fun t =>
    (((Real.hasDerivAt_cos t).const_mul (-r₀)).sub ((Real.hasDerivAt_sin t).const_mul v₀)).congr_deriv (by ring)
  have hQ2d : ∀ t, HasDerivAt Q₂ (-z₀ * Real.cos t) t := fun t =>
    ((Real.hasDerivAt_sin t).const_mul (-z₀)).congr_deriv (by ring)
  have hdQ1 : deriv Q₁ = fun t => r₀ * Real.sin t - v₀ * Real.cos t := funext fun t => (hQ1d t).deriv
  have hdQ2 : deriv Q₂ = fun t => -z₀ * Real.cos t := funext fun t => (hQ2d t).deriv
  have hosc : IsForcedOsc 0 Q₁ Q₂ := fun t => by
    refine ⟨by rw [hdQ1]; exact hQ1d t, by rw [hdQ2]; exact hQ2d t, ?_, ?_⟩
    · rw [hdQ1]
      refine (((Real.hasDerivAt_sin t).const_mul r₀).sub ((Real.hasDerivAt_cos t).const_mul v₀)).congr_deriv ?_
      simp [Q₁]; ring
    · rw [hdQ2]
      refine ((Real.hasDerivAt_cos t).const_mul (-z₀)).congr_deriv ?_
      simp [Q₂]
  have hne : ∀ t, 0 < (Q₁ t) ^ 2 + (Q₂ t) ^ 2 := by
    intro t
    by_cases hs : Real.sin t = 0
    · have hc : Real.cos t ^ 2 = 1 := by linarith only [Real.cos_sq_add_sin_sq t, show Real.sin t ^ 2 = 0 by simp [hs]]
      have hq1 : (Q₁ t) ^ 2 = r₀ ^ 2 := by dsimp only [Q₁]; rw [hs]; simp; linear_combination r₀ ^ 2 * hc
      linarith only [hq1, sq_pos_of_pos hr₀, sq_nonneg (Q₂ t)]
    · have hq2 : 0 < (Q₂ t) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr hz₀.ne') hs)
      linarith only [hq2, sq_nonneg (Q₁ t)]
  have hR_pos : ∀ t, 0 < R t := fun t => Real.sqrt_pos.mpr (hne t)
  have hR_sq : ∀ t, (R t) ^ 2 = (Q₁ t) ^ 2 + (Q₂ t) ^ 2 := fun t => Real.sq_sqrt (hne t).le
  have hR_cont : Continuous R :=
    Continuous.sqrt ((hosc.cont.1.pow 2).add (hosc.cont.2.pow 2))
  have hf_cont : Continuous (fun s => r₀ * z₀ / (R s) ^ 2) :=
    continuous_const.div (hR_cont.pow 2) (fun s => pow_ne_zero 2 (hR_pos s).ne')
  have hθd : ∀ t, HasDerivAt θ₀ (r₀ * z₀ / (R t) ^ 2) t := fun t => by
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hf_cont.continuousAt
    exact (hasDerivAt_const t Real.pi).add hftc |>.congr_deriv (by ring)
  have hθ_deriv : ∀ t, deriv θ₀ t = r₀ * z₀ / (R t) ^ 2 := fun t => (hθd t).deriv
  have hθ0_0 : θ₀ 0 = Real.pi := by simp [θ₀]
  have hθ_mono : StrictMono θ₀ :=
    strictMono_of_deriv_pos fun t => by rw [hθ_deriv t]; exact div_pos (mul_pos hr₀ hz₀) (sq_pos_of_pos (hR_pos t))
  have hdet : ∀ t, Q₁ t * deriv Q₂ t - Q₂ t * deriv Q₁ t = r₀ * z₀ := fun t => by
    rw [hdQ1, hdQ2]; dsimp only [Q₁, Q₂]
    linear_combination r₀ * z₀ * Real.cos_sq_add_sin_sq t
  have hpol : ∀ t, Q₁ t = R t * Real.cos (θ₀ t) ∧ Q₂ t = R t * Real.sin (θ₀ t) := by
    let g₁ : ℝ → ℝ := fun t => (Q₁ t / R t) * Real.cos (θ₀ t) + (Q₂ t / R t) * Real.sin (θ₀ t)
    let g₂ : ℝ → ℝ := fun t => -(Q₁ t / R t) * Real.sin (θ₀ t) + (Q₂ t / R t) * Real.cos (θ₀ t)
    have hunit_d : ∀ t,
        HasDerivAt (fun s => Q₁ s / R s) (-(Q₂ t) * (r₀ * z₀) / (R t) ^ 3) t ∧
        HasDerivAt (fun s => Q₂ s / R s) (Q₁ t * (r₀ * z₀) / (R t) ^ 3) t := by
      intro t
      have hsum_d : HasDerivAt (fun s => (Q₁ s) ^ 2 + (Q₂ s) ^ 2)
          (2 * Q₁ t * deriv Q₁ t + 2 * Q₂ t * deriv Q₂ t) t :=
        (((hosc t).1.pow 2).add ((hosc t).2.1.pow 2)).congr_deriv (by ring)
      have hRd : HasDerivAt R ((Q₁ t * deriv Q₁ t + Q₂ t * deriv Q₂ t) / R t) t :=
        (hsum_d.sqrt (hne t).ne').congr_deriv (by
          change (2 * Q₁ t * deriv Q₁ t + 2 * Q₂ t * deriv Q₂ t) / (2 * R t) = _ / R t
          field_simp [(hR_pos t).ne'])
      constructor
      · refine ((hosc t).1.div hRd (hR_pos t).ne').congr_deriv ?_
        field_simp [(hR_pos t).ne']; rw [hR_sq t]
        linear_combination -(Q₂ t * hdet t)
      · refine ((hosc t).2.1.div hRd (hR_pos t).ne').congr_deriv ?_
        field_simp [(hR_pos t).ne']; rw [hR_sq t]
        linear_combination Q₁ t * hdet t
    have hg1d : ∀ t, HasDerivAt g₁ 0 t := fun t => by
      have ⟨hu1, hu2⟩ := hunit_d t
      refine ((hu1.mul ((Real.hasDerivAt_cos (θ₀ t)).comp t (hθd t))).add
        (hu2.mul ((Real.hasDerivAt_sin (θ₀ t)).comp t (hθd t)))).congr_deriv ?_
      simp only [Function.comp_apply]; field_simp [(hR_pos t).ne']; ring
    have hg2d : ∀ t, HasDerivAt g₂ 0 t := fun t => by
      have ⟨hu1, hu2⟩ := hunit_d t
      refine ((hu1.neg.mul ((Real.hasDerivAt_sin (θ₀ t)).comp t (hθd t))).add
        (hu2.mul ((Real.hasDerivAt_cos (θ₀ t)).comp t (hθd t)))).congr_deriv ?_
      simp only [Function.comp_apply, Pi.neg_apply]; field_simp [(hR_pos t).ne']; ring
    have hg1_0 : g₁ 0 = 1 := by
      simp [g₁, Q₁, Q₂, R, hθ0_0, Real.sqrt_sq hr₀.le, hr₀.ne']
    have hg2_0 : g₂ 0 = 0 := by
      simp [g₂, Q₁, Q₂, R, hθ0_0]
    intro t
    have h1 : g₁ t = 1 := (is_const_of_deriv_eq_zero (fun s => (hg1d s).differentiableAt) (fun s => (hg1d s).deriv) t 0).trans hg1_0
    have h2 : g₂ t = 0 := (is_const_of_deriv_eq_zero (fun s => (hg2d s).differentiableAt) (fun s => (hg2d s).deriv) t 0).trans hg2_0
    have hcs := Real.cos_sq_add_sin_sq (θ₀ t)
    have hq1r : Q₁ t / R t = Real.cos (θ₀ t) := by
      dsimp only [g₁, g₂] at h1 h2
      linear_combination Real.cos (θ₀ t) * h1 - Real.sin (θ₀ t) * h2 - (Q₁ t / R t) * hcs
    have hq2r : Q₂ t / R t = Real.sin (θ₀ t) := by
      dsimp only [g₁, g₂] at h1 h2
      linear_combination Real.sin (θ₀ t) * h1 + Real.cos (θ₀ t) * h2 - (Q₂ t / R t) * hcs
    exact ⟨by rw [← hq1r, mul_div_cancel₀ _ (hR_pos t).ne'],
           by rw [← hq2r, mul_div_cancel₀ _ (hR_pos t).ne']⟩
  have hE : ∀ t, (Q₁ t) ^ 2 + (Q₂ t) ^ 2 + (deriv Q₁ t) ^ 2 + (deriv Q₂ t) ^ 2 = 1 := fun t => by
    rw [hdQ1, hdQ2]; dsimp only [Q₁, Q₂]
    linear_combination (r₀ ^ 2 + v₀ ^ 2 + z₀ ^ 2) * Real.cos_sq_add_sin_sq t + hunit
  have hθ_in : ∀ t ∈ Ioo (0 : ℝ) Real.pi, θ₀ t ∈ Ioo Real.pi (2 * Real.pi) := by
    intro t ht
    refine ⟨hθ0_0 ▸ hθ_mono ht.1, ?_⟩
    by_contra hge
    push Not at hge
    obtain ⟨s, hs, hθs⟩ := intermediate_value_Icc ht.1.le
      (continuous_iff_continuousAt.mpr fun x => (hθd x).continuousAt).continuousOn
      ⟨by linarith only [hθ0_0, Real.pi_pos], hge⟩
    have hs_pos : 0 < s := by
      rcases hs.1.eq_or_lt with h0 | hp
      · exfalso; rw [← h0, hθ0_0] at hθs; linarith only [hθs, Real.pi_pos]
      · exact hp
    have hs_lt : s < Real.pi := lt_of_le_of_lt hs.2 ht.2
    have hsin_eq : Q₂ s = 0 := by rw [(hpol s).2, hθs, Real.sin_two_pi, mul_zero]
    have hsin_neg : Q₂ s < 0 := by
      dsimp only [Q₂]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hz₀) (Real.sin_pos_of_pos_of_lt_pi hs_pos hs_lt)
    linarith only [hsin_eq, hsin_neg]
  have hθ_pi : θ₀ Real.pi = 2 * Real.pi := by
    have hθ_cont : Continuous θ₀ := continuous_iff_continuousAt.mpr fun x => (hθd x).continuousAt
    have hle : θ₀ Real.pi ≤ 2 * Real.pi := by
      have : (𝓝[Ioo (0 : ℝ) Real.pi] Real.pi).NeBot := right_nhdsWithin_Ioo_neBot Real.pi_pos
      exact le_of_tendsto (hθ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_of_mem self_mem_nhdsWithin fun s hs => (hθ_in s hs).2.le)
    have hgt : Real.pi < θ₀ Real.pi :=
      (hθ_in (Real.pi / 2) ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩).1.trans
        (hθ_mono (by linarith only [Real.pi_pos]))
    have hsin0 : Real.sin (θ₀ Real.pi) = 0 := by
      have : R Real.pi * Real.sin (θ₀ Real.pi) = 0 := by rw [← (hpol Real.pi).2]; simp [Q₂]
      exact (mul_eq_zero.mp this).resolve_left (hR_pos Real.pi).ne'
    rcases hle.eq_or_lt with heq | hlt
    · exact heq
    · exfalso
      have hneg : Real.sin (θ₀ Real.pi) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (x := θ₀ Real.pi - Real.pi) (by linarith only [hgt]) (by linarith only [hlt])
        rw [Real.sin_sub_pi] at this; linarith only [this]
      linarith only [hsin0, hneg]
  exact ⟨hosc, hne, fun t => ⟨by rw [hθ_deriv t]; exact hθd t, by rw [hθ_deriv t]; exact div_pos (mul_pos hr₀ hz₀) (sq_pos_of_pos (hR_pos t))⟩,
    hpol, hE, hθ0_0, hθ_pi, hθ_in⟩

/-- Suragan's radial comparison identity: R(t)^2 - r(t)^2 = 2c ∫_0^t sin^2(t-x) (-sin θ(x) θ'(x)) dx. -/
lemma radial_comparison {c h : ℝ} {Y₁ Y₂ θ Q₁ Q₂ : ℝ → ℝ} (hh : 0 < h)
    (hosc : IsForcedOsc c Y₁ Y₂) (hoscQ : IsForcedOsc 0 Q₁ Q₂)
    (hr_pos_sq : ∀ t, 0 < (Y₁ t) ^ 2 + (Y₂ t) ^ 2)
    (hθ_d : ∀ t, HasDerivAt θ (deriv θ t) t)
    (hθ_pos : ∀ t ∈ Icc 0 h, 0 < deriv θ t)
    (hθ_0 : θ 0 = Real.pi) (hθ_h : θ h = 2 * Real.pi)
    (hpol : ∀ t,
      Y₁ t = Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) * Real.cos (θ t) ∧
      Y₂ t = Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) * Real.sin (θ t))
    (hEY : ∀ t,
      (Y₁ t) ^ 2 + (Y₂ t) ^ 2 + (deriv Y₁ t) ^ 2 + (deriv Y₂ t) ^ 2 + 2 * c * Real.cos (θ t) = 1 - 2 * c)
    (hEQ : ∀ t,
      (Q₁ t) ^ 2 + (Q₂ t) ^ 2 + (deriv Q₁ t) ^ 2 + (deriv Q₂ t) ^ 2 = 1)
    (hinit : Q₁ 0 = Y₁ 0 ∧ Q₂ 0 = Y₂ 0 ∧ deriv Q₁ 0 = deriv Y₁ 0 ∧ deriv Q₂ 0 = deriv Y₂ 0) :
    ∀ t ∈ Ioc 0 h,
      let r2 := (Y₁ t) ^ 2 + (Y₂ t) ^ 2
      let R2 := (Q₁ t) ^ 2 + (Q₂ t) ^ 2
      (0 < c → r2 < R2) ∧ (c < 0 → R2 < r2) := by
  let D : ℝ → ℝ := fun t => ((Q₁ t) ^ 2 + (Q₂ t) ^ 2) - ((Y₁ t) ^ 2 + (Y₂ t) ^ 2)
  let D' : ℝ → ℝ := fun t => 2 * (Q₁ t * deriv Q₁ t + Q₂ t * deriv Q₂ t - Y₁ t * deriv Y₁ t - Y₂ t * deriv Y₂ t)
  have hDd : ∀ t, HasDerivAt D (D' t) t := fun t =>
    ((((hoscQ t).1.pow 2).add ((hoscQ t).2.1.pow 2)).sub
      (((hosc t).1.pow 2).add ((hosc t).2.1.pow 2))).congr_deriv (by dsimp only [D']; ring)
  have hD'd : ∀ t, HasDerivAt D' (4 * c * (1 + Real.cos (θ t)) - 4 * D t) t := fun t => by
    have ⟨h1, h2, h1', h2'⟩ := hosc t
    have ⟨q1, q2, q1', q2'⟩ := hoscQ t
    have hraw := (((q1.mul q1').add (q2.mul q2')).sub (h1.mul h1')).sub (h2.mul h2')
    refine (hraw.const_mul 2).congr_deriv ?_
    set r := Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2)
    have hrp : 0 < r := Real.sqrt_pos.mpr (hr_pos_sq t)
    have hY_perp : Y₁ t * (-(Y₂ t) ^ 2 / r ^ 3) + Y₂ t * (Y₁ t * Y₂ t / r ^ 3) = 0 := by ring
    have hD_rhs : 2 * ((deriv Q₁ t * deriv Q₁ t + Q₁ t * (-Q₁ t - 0 * (Q₂ t) ^ 2 / Real.sqrt ((Q₁ t) ^ 2 + (Q₂ t) ^ 2) ^ 3) +
        (deriv Q₂ t * deriv Q₂ t + Q₂ t * (-Q₂ t + 0 * (Q₁ t * Q₂ t) / Real.sqrt ((Q₁ t) ^ 2 + (Q₂ t) ^ 2) ^ 3))) -
        (deriv Y₁ t * deriv Y₁ t + Y₁ t * (-Y₁ t - c * (Y₂ t) ^ 2 / r ^ 3)) -
        (deriv Y₂ t * deriv Y₂ t + Y₂ t * (-Y₂ t + c * (Y₁ t * Y₂ t) / r ^ 3))) =
        2 * (((deriv Q₁ t) ^ 2 + (deriv Q₂ t) ^ 2 - (Q₁ t) ^ 2 - (Q₂ t) ^ 2) -
             ((deriv Y₁ t) ^ 2 + (deriv Y₂ t) ^ 2 - (Y₁ t) ^ 2 - (Y₂ t) ^ 2)) := by
      have hrne : r ≠ 0 := hrp.ne'
      simp only [zero_mul, zero_div, sub_zero, add_zero]
      field_simp [hrne]; ring
    rw [hD_rhs]
    have e1 := hEQ t
    have e2 := hEY t
    dsimp only [D]
    linarith only [e1, e2]
  let W : ℝ → ℝ := fun t => D' t * Real.cos (2 * t) + 2 * D t * Real.sin (2 * t)
  let Z : ℝ → ℝ := fun t => -(D' t) * Real.sin (2 * t) + 2 * D t * Real.cos (2 * t)
  have h2t : ∀ t, HasDerivAt (fun s : ℝ => 2 * s) 2 t := fun t => (hasDerivAt_id t).const_mul 2 |>.congr_deriv (by ring)
  have hWd : ∀ t, HasDerivAt W (4 * c * (1 + Real.cos (θ t)) * Real.cos (2 * t)) t := fun t =>
    (((hD'd t).mul ((Real.hasDerivAt_cos (2 * t)).comp t (h2t t))).add
      (((hDd t).const_mul 2).mul ((Real.hasDerivAt_sin (2 * t)).comp t (h2t t)))).congr_deriv
      (by simp only [Function.comp_apply]; ring)
  have hZd : ∀ t, HasDerivAt Z (-(4 * c * (1 + Real.cos (θ t)) * Real.sin (2 * t))) t := fun t =>
    ((((hD'd t).neg).mul ((Real.hasDerivAt_sin (2 * t)).comp t (h2t t))).add
      (((hDd t).const_mul 2).mul ((Real.hasDerivAt_cos (2 * t)).comp t (h2t t)))).congr_deriv
      (by simp only [Function.comp_apply, Pi.neg_apply]; ring)
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun t => (hθ_d t).continuousAt
  have hθ'_cont : Continuous (deriv θ) := by
    have heq : deriv θ = fun t => (-deriv Y₁ t * Real.sin (θ t) + deriv Y₂ t * Real.cos (θ t)) /
        Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) := funext fun t => by
      have := polar_deriv_eq (hosc t).1 (hosc t).2.1 (hr_pos_sq t) (hθ_d t) hpol
      exact (eq_div_iff (Real.sqrt_pos.mpr (hr_pos_sq t)).ne').mpr (by linarith only [this])
    rw [heq]
    exact (((hosc.cont_d1.1.neg.mul (Real.continuous_sin.comp hθ_cont)).add
      (hosc.cont_d1.2.mul (Real.continuous_cos.comp hθ_cont)))).div
      (Continuous.sqrt ((hosc.cont.1.pow 2).add (hosc.cont.2.pow 2)))
      (fun t => (Real.sqrt_pos.mpr (hr_pos_sq t)).ne')
  have hW0 : W 0 = 0 := by simp [W, D, D', hinit.1, hinit.2.1, hinit.2.2.1, hinit.2.2.2]
  have hZ0 : Z 0 = 0 := by simp [Z, D, D', hinit.1, hinit.2.1, hinit.2.2.1, hinit.2.2.2]
  have hθ_in : ∀ x ∈ Ioo 0 h, θ x ∈ Ioo Real.pi (2 * Real.pi) := by
    have hsm : StrictMonoOn θ (Icc 0 h) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 h) hθ_cont.continuousOn
        (fun x hx => hθ_pos x (Ioo_subset_Icc_self (by simpa [interior_Icc] using hx)))
    intro x hx
    exact ⟨hθ_0 ▸ hsm ⟨le_rfl, hh.le⟩ (Ioo_subset_Icc_self hx) hx.1,
           hθ_h ▸ hsm (Ioo_subset_Icc_self hx) ⟨hh.le, le_rfl⟩ hx.2⟩
  intro t ht
  have hW_eq : W t = ∫ x in (0 : ℝ)..t, 4 * c * (1 + Real.cos (θ x)) * Real.cos (2 * x) := by
    have hi : IntervalIntegrable (fun x => 4 * c * (1 + Real.cos (θ x)) * Real.cos (2 * x)) volume 0 t :=
      (by fun_prop : Continuous _).intervalIntegrable 0 t
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hWd x) hi
    rw [hW0, sub_zero] at this; exact this.symm
  have hZ_eq : Z t = ∫ x in (0 : ℝ)..t, -(4 * c * (1 + Real.cos (θ x)) * Real.sin (2 * x)) := by
    have hi : IntervalIntegrable (fun x => -(4 * c * (1 + Real.cos (θ x)) * Real.sin (2 * x))) volume 0 t :=
      (by fun_prop : Continuous _).intervalIntegrable 0 t
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hZd x) hi
    rw [hZ0, sub_zero] at this; exact this.symm
  have hD_int1 : D t = 2 * c * ∫ x in (0 : ℝ)..t, (1 + Real.cos (θ x)) * Real.sin (2 * (t - x)) := by
    have hcomb : 2 * D t = W t * Real.sin (2 * t) + Z t * Real.cos (2 * t) := by
      dsimp only [W, Z]
      linear_combination -(2 * D t * Real.cos_sq_add_sin_sq (2 * t))
    rw [hW_eq, hZ_eq, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable 0 t)
        ((by fun_prop : Continuous _).intervalIntegrable 0 t)] at hcomb
    have hcongr : ∫ x in (0 : ℝ)..t,
        (4 * c * (1 + Real.cos (θ x)) * Real.cos (2 * x) * Real.sin (2 * t) +
         -(4 * c * (1 + Real.cos (θ x)) * Real.sin (2 * x)) * Real.cos (2 * t)) =
        4 * c * ∫ x in (0 : ℝ)..t, (1 + Real.cos (θ x)) * Real.sin (2 * (t - x)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [show 2 * (t - x) = 2 * t - 2 * x by ring, Real.sin_sub]; ring
    rw [hcongr] at hcomb
    linarith only [hcomb]
  have hD_ibp : ∫ x in (0 : ℝ)..t, (1 + Real.cos (θ x)) * Real.sin (2 * (t - x)) =
      ∫ x in (0 : ℝ)..t, Real.sin (t - x) ^ 2 * (-Real.sin (θ x) * deriv θ x) := by
    have hfd : ∀ x, HasDerivAt (fun s => (1 + Real.cos (θ s)) * Real.sin (t - s) ^ 2)
        (Real.sin (t - x) ^ 2 * (-Real.sin (θ x) * deriv θ x) -
         (1 + Real.cos (θ x)) * Real.sin (2 * (t - x))) x := fun x => by
      have h1 := ((Real.hasDerivAt_cos (θ x)).comp x (hθ_d x)).const_add 1
      have hsub : HasDerivAt (fun s : ℝ => t - s) (-1) x := by
        have := (hasDerivAt_const x t).sub (hasDerivAt_id x)
        rwa [zero_sub] at this
      have h2 := ((Real.hasDerivAt_sin (t - x)).comp x hsub).pow 2
      refine (h1.mul h2).congr_deriv ?_
      have h2s : Real.sin (2 * (t - x)) = 2 * Real.sin (t - x) * Real.cos (t - x) := Real.sin_two_mul _
      simp only [Function.comp_apply, Pi.pow_apply, h2s]; ring
    have hi1 : IntervalIntegrable (fun x => Real.sin (t - x) ^ 2 * (-Real.sin (θ x) * deriv θ x)) volume 0 t :=
      (by fun_prop : Continuous _).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun x => (1 + Real.cos (θ x)) * Real.sin (2 * (t - x))) volume 0 t :=
      (by fun_prop : Continuous _).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hfd x) (hi1.sub hi2)
    rw [intervalIntegral.integral_sub hi1 hi2] at hftc
    simp only [sub_self, Real.sin_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
      sub_zero, hθ_0, Real.cos_pi, add_neg_cancel, zero_mul, sub_zero] at hftc
    linarith only [hftc]
  have hI_pos : 0 < ∫ x in (0 : ℝ)..t, Real.sin (t - x) ^ 2 * (-Real.sin (θ x) * deriv θ x) := by
    have hcont_I : ContinuousOn (fun x => Real.sin (t - x) ^ 2 * (-Real.sin (θ x) * deriv θ x)) (Icc 0 t) :=
      (by fun_prop : Continuous _).continuousOn
    have hnn : ∀ x ∈ Ioc 0 t, 0 ≤ Real.sin (t - x) ^ 2 * (-Real.sin (θ x) * deriv θ x) := fun x hx => by
      have hxm : x ∈ Icc 0 h := ⟨hx.1.le, hx.2.trans ht.2⟩
      have hsin_np : Real.sin (θ x) ≤ 0 := by
        rcases (hx.2.trans ht.2).eq_or_lt with heq | hlt
        · rw [heq, hθ_h, Real.sin_two_pi]
        · have hi := hθ_in x ⟨hx.1, hlt⟩
          have hp := Real.sin_pos_of_pos_of_lt_pi (x := θ x - Real.pi) (by linarith only [hi.1]) (by linarith only [hi.2])
          rw [Real.sin_sub_pi] at hp; linarith only [hp]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (neg_nonneg.mpr hsin_np) (hθ_pos x hxm).le)
    set δ := min (t / 2) (Real.pi / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith only [ht.1]) (by linarith only [Real.pi_pos])
    set x₀ := t - δ
    have hx₀_pos : 0 < x₀ := by dsimp only [x₀]; linarith only [min_le_left (t / 2) (Real.pi / 2), ht.1]
    have hx₀_lt : x₀ < t := by dsimp only [x₀]; linarith only [hδ_pos]
    have hx₀_sin : 0 < Real.sin (t - x₀) := by
      have : t - x₀ = δ := by dsimp only [x₀]; ring
      rw [this]
      exact Real.sin_pos_of_pos_of_lt_pi hδ_pos (lt_of_le_of_lt (min_le_right _ _) (by linarith only [Real.pi_pos]))
    have hx₀_θ : θ x₀ ∈ Ioo Real.pi (2 * Real.pi) := hθ_in x₀ ⟨hx₀_pos, hx₀_lt.trans_le ht.2⟩
    have hx₀_sinθ : 0 < -Real.sin (θ x₀) := by
      have hp := Real.sin_pos_of_pos_of_lt_pi (x := θ x₀ - Real.pi) (by linarith only [hx₀_θ.1]) (by linarith only [hx₀_θ.2])
      rw [Real.sin_sub_pi] at hp; linarith only [hp]
    exact intervalIntegral.integral_pos ht.1 hcont_I hnn
      ⟨x₀, ⟨hx₀_pos.le, hx₀_lt.le⟩,
        mul_pos (sq_pos_of_pos hx₀_sin) (mul_pos hx₀_sinθ (hθ_pos x₀ ⟨hx₀_pos.le, hx₀_lt.le.trans ht.2⟩))⟩
  have hD_eq : D t = 2 * c * ∫ x in (0 : ℝ)..t, Real.sin (t - x) ^ 2 * (-Real.sin (θ x) * deriv θ x) := by
    rw [hD_int1, hD_ibp]
  constructor
  · intro hc
    have hpos : 0 < D t := by rw [hD_eq]; exact mul_pos (mul_pos two_pos hc) hI_pos
    dsimp only [D] at hpos; linarith only [hpos]
  · intro hc
    have hneg : D t < 0 := by rw [hD_eq]; exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hc) hI_pos
    dsimp only [D] at hneg; linarith only [hneg]

/-- Suragan's Proposition 2.2: half-turn mass comparison with the free harmonic reference. -/
lemma prop_half_turn {c h : ℝ} {Y₁ Y₂ θ : ℝ → ℝ} (hc : c ≠ 0) (hh : 0 < h)
    (hosc : IsForcedOsc c Y₁ Y₂)
    (hr_pos_sq : ∀ t, 0 < (Y₁ t) ^ 2 + (Y₂ t) ^ 2)
    (hθ_d : ∀ t, HasDerivAt θ (deriv θ t) t)
    (hθ_pos : ∀ t ∈ Icc 0 h, 0 < deriv θ t)
    (hθ_0 : θ 0 = Real.pi) (hθ_h : θ h = 2 * Real.pi)
    (hpol : ∀ t,
      Y₁ t = Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) * Real.cos (θ t) ∧
      Y₂ t = Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) * Real.sin (θ t)) :
    let r : ℝ → ℝ := fun t => Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2)
    let r₀ : ℝ := r 0
    let v₀ : ℝ := deriv Y₁ 0 * Real.cos (θ 0) + deriv Y₂ 0 * Real.sin (θ 0)
    let z₀ : ℝ := -deriv Y₁ 0 * Real.sin (θ 0) + deriv Y₂ 0 * Real.cos (θ 0)
    let Q₁ : ℝ → ℝ := fun t => -r₀ * Real.cos t - v₀ * Real.sin t
    let Q₂ : ℝ → ℝ := fun t => -z₀ * Real.sin t
    let R : ℝ → ℝ := fun t => Real.sqrt ((Q₁ t) ^ 2 + (Q₂ t) ^ 2)
    let M : ℝ := (1 / 2) * ∫ t in (0 : ℝ)..h, (1 - Y₁ t / r t)
    let M₀ : ℝ := (1 / 2) * ∫ t in (0 : ℝ)..Real.pi, (1 - Q₁ t / R t)
    (0 < c → M₀ < M) ∧ (c < 0 → M < M₀) := by
  intro r r₀ v₀ z₀ Q₁ Q₂ R M M₀
  -- Normalize E(0) + 2c = 1 by scaling (Y₁, Y₂) by α = 1 / √(E(0) + 2c)
  set E_init : ℝ := (Y₁ 0) ^ 2 + (Y₂ 0) ^ 2 + (deriv Y₁ 0) ^ 2 + (deriv Y₂ 0) ^ 2
  have hE_pos : 0 < E_init := by
    dsimp only [E_init]
    linarith only [hr_pos_sq 0, sq_nonneg (deriv Y₁ 0), sq_nonneg (deriv Y₂ 0)]
  set α : ℝ := 1 / Real.sqrt E_init
  have hα_pos : 0 < α := div_pos one_pos (Real.sqrt_pos.mpr hE_pos)
  let c' : ℝ := α ^ 2 * c
  let Z₁ : ℝ → ℝ := fun t => α * Y₁ t
  let Z₂ : ℝ → ℝ := fun t => α * Y₂ t
  let rZ : ℝ → ℝ := fun t => Real.sqrt ((Z₁ t) ^ 2 + (Z₂ t) ^ 2)
  have hrZ_eq : ∀ t, rZ t = α * r t := fun t => by
    dsimp only [rZ, Z₁, Z₂, r]
    rw [show (α * Y₁ t) ^ 2 + (α * Y₂ t) ^ 2 = α ^ 2 * ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα_pos.le]
  have hoscZ : IsForcedOsc c' Z₁ Z₂ := hosc.scale hα_pos
  have hneZ : ∀ t, 0 < (Z₁ t) ^ 2 + (Z₂ t) ^ 2 := fun t => by
    dsimp only [Z₁, Z₂]
    rw [show (α * Y₁ t) ^ 2 + (α * Y₂ t) ^ 2 = α ^ 2 * ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) by ring]
    exact mul_pos (sq_pos_of_pos hα_pos) (hr_pos_sq t)
  have hpolZ : ∀ t, Z₁ t = rZ t * Real.cos (θ t) ∧ Z₂ t = rZ t * Real.sin (θ t) := fun t => by
    rw [hrZ_eq t]; exact ⟨by dsimp only [Z₁]; rw [(hpol t).1]; ring, by dsimp only [Z₂]; rw [(hpol t).2]; ring⟩
  have hdZ1 : deriv Z₁ 0 = α * deriv Y₁ 0 := ((hosc 0).1.const_mul α).deriv
  have hdZ2 : deriv Z₂ 0 = α * deriv Y₂ 0 := ((hosc 0).2.1.const_mul α).deriv
  have hEZ : ∀ t, (Z₁ t) ^ 2 + (Z₂ t) ^ 2 + (deriv Z₁ t) ^ 2 + (deriv Z₂ t) ^ 2 +
      2 * c' * Real.cos (θ t) = 1 - 2 * c' := by
    intro t
    have he := forced_energy_const hoscZ hneZ t
    have hH : ∀ s, Z₁ s / rZ s = Real.cos (θ s) := fun s => by
      rw [(hpolZ s).1, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hneZ s)).ne']
    change (Z₁ t) ^ 2 + (Z₂ t) ^ 2 + (deriv Z₁ t) ^ 2 + (deriv Z₂ t) ^ 2 + 2 * c' * (Z₁ t / rZ t) =
      (Z₁ 0) ^ 2 + (Z₂ 0) ^ 2 + (deriv Z₁ 0) ^ 2 + (deriv Z₂ 0) ^ 2 + 2 * c' * (Z₁ 0 / rZ 0) at he
    rw [hH t, hH 0, hθ_0, Real.cos_pi] at he
    have hnorm : (Z₁ 0) ^ 2 + (Z₂ 0) ^ 2 + (deriv Z₁ 0) ^ 2 + (deriv Z₂ 0) ^ 2 = 1 := by
      rw [hdZ1, hdZ2]; dsimp only [Z₁, Z₂, α]
      have hsq : (1 / Real.sqrt E_init) ^ 2 = 1 / E_init := by
        rw [div_pow, one_pow, Real.sq_sqrt hE_pos.le]
      calc (1 / Real.sqrt E_init * Y₁ 0) ^ 2 + (1 / Real.sqrt E_init * Y₂ 0) ^ 2 +
            (1 / Real.sqrt E_init * deriv Y₁ 0) ^ 2 + (1 / Real.sqrt E_init * deriv Y₂ 0) ^ 2
          = (1 / Real.sqrt E_init) ^ 2 * E_init := by dsimp only [E_init]; ring
        _ = (1 / E_init) * E_init := by rw [hsq]
        _ = 1 := one_div_mul_cancel hE_pos.ne'
    linarith only [he, hnorm]
  -- Initial data of normalized Z and reference QZ
  set rZ₀ := rZ 0
  set vZ₀ := deriv Z₁ 0 * Real.cos (θ 0) + deriv Z₂ 0 * Real.sin (θ 0)
  set zZ₀ := -deriv Z₁ 0 * Real.sin (θ 0) + deriv Z₂ 0 * Real.cos (θ 0)
  have hrZ₀_pos : 0 < rZ₀ := Real.sqrt_pos.mpr (hneZ 0)
  have hzZ₀_pos : 0 < zZ₀ := by
    have := polar_deriv_eq (hoscZ 0).1 (hoscZ 0).2.1 (hneZ 0) (hθ_d 0) hpolZ
    change rZ₀ * deriv θ 0 = zZ₀ at this
    rw [← this]; exact mul_pos hrZ₀_pos (hθ_pos 0 ⟨le_rfl, hh.le⟩)
  have hunitZ : rZ₀ ^ 2 + vZ₀ ^ 2 + zZ₀ ^ 2 = 1 := by
    have h0 := hEZ 0
    rw [hθ_0, Real.cos_pi] at h0
    have hcs := Real.cos_sq_add_sin_sq (θ 0)
    have hkin : vZ₀ ^ 2 + zZ₀ ^ 2 = (deriv Z₁ 0) ^ 2 + (deriv Z₂ 0) ^ 2 := by
      dsimp only [vZ₀, zZ₀]; linear_combination ((deriv Z₁ 0) ^ 2 + (deriv Z₂ 0) ^ 2) * hcs
    have hrsq : rZ₀ ^ 2 = (Z₁ 0) ^ 2 + (Z₂ 0) ^ 2 := Real.sq_sqrt (hneZ 0).le
    linarith only [h0, hkin, hrsq]
  let QZ₁ : ℝ → ℝ := fun t => -rZ₀ * Real.cos t - vZ₀ * Real.sin t
  let QZ₂ : ℝ → ℝ := fun t => -zZ₀ * Real.sin t
  let RZ : ℝ → ℝ := fun t => Real.sqrt ((QZ₁ t) ^ 2 + (QZ₂ t) ^ 2)
  let θ₀ : ℝ → ℝ := fun t => Real.pi + ∫ s in (0 : ℝ)..t, rZ₀ * zZ₀ / (RZ s) ^ 2
  have ⟨hoscQZ, hneQZ, hθ₀_d, hpolQZ, hEQZ, hθ₀_0, hθ₀_pi, hθ₀_in⟩ := reference_polar hrZ₀_pos hzZ₀_pos hunitZ
  have hinitQZ : QZ₁ 0 = Z₁ 0 ∧ QZ₂ 0 = Z₂ 0 ∧ deriv QZ₁ 0 = deriv Z₁ 0 ∧ deriv QZ₂ 0 = deriv Z₂ 0 := by
    have hz1 : Z₁ 0 = -rZ₀ := by rw [(hpolZ 0).1, hθ_0, Real.cos_pi]; ring
    have hz2 : Z₂ 0 = 0 := by rw [(hpolZ 0).2, hθ_0, Real.sin_pi]; ring
    have hv_eq : vZ₀ = -deriv Z₁ 0 := by dsimp only [vZ₀]; rw [hθ_0, Real.cos_pi, Real.sin_pi]; ring
    have hz_eq : zZ₀ = -deriv Z₂ 0 := by dsimp only [zZ₀]; rw [hθ_0, Real.cos_pi, Real.sin_pi]; ring
    have dq1 : deriv QZ₁ 0 = -vZ₀ := by
      have := (((Real.hasDerivAt_cos 0).const_mul (-rZ₀)).sub ((Real.hasDerivAt_sin 0).const_mul vZ₀)).deriv
      simp [QZ₁] at this ⊢
    have dq2 : deriv QZ₂ 0 = -zZ₀ := by
      have := ((Real.hasDerivAt_sin 0).const_mul (-zZ₀)).deriv
      simp [QZ₂] at this ⊢
    exact ⟨by simp [QZ₁, hz1], by simp [QZ₂, hz2], by rw [dq1, hv_eq]; ring, by rw [dq2, hz_eq]; ring⟩
  have hrad := radial_comparison hh hoscZ hoscQZ hneZ hθ_d hθ_pos hθ_0 hθ_h hpolZ hEZ hEQZ hinitQZ
  -- Set common horizon d = max h π and build a_ref, a_ext
  set d : ℝ := max h Real.pi
  have hd_pos : 0 < d := lt_of_lt_of_le hh (le_max_left _ _)
  have hh_le_d : h ≤ d := le_max_left _ _
  have hpi_le_d : Real.pi ≤ d := le_max_right _ _
  have hRZ_pos : ∀ t, 0 < RZ t := fun t => Real.sqrt_pos.mpr (hneQZ t)
  have hrZ_pos : ∀ t, 0 < rZ t := fun t => Real.sqrt_pos.mpr (hneZ t)
  have hRZ_cont : Continuous RZ := Continuous.sqrt ((hoscQZ.cont.1.pow 2).add (hoscQZ.cont.2.pow 2))
  have hrZ_cont : Continuous rZ := Continuous.sqrt ((hoscZ.cont.1.pow 2).add (hoscZ.cont.2.pow 2))
  let a_ref : ℝ → ℝ := fun t => 1 / RZ t
  let a_ext : ℝ → ℝ := fun t => if t ≤ h then 1 / rZ t else (1 / rZ h) * (RZ h / RZ t)
  have ha_ref_cont : ContinuousOn a_ref (Icc 0 d) :=
    (continuous_const.div hRZ_cont (fun t => (hRZ_pos t).ne')).continuousOn
  have ha_ref_pos : ∀ t ∈ Icc 0 d, 0 < a_ref t := fun t _ => div_pos one_pos (hRZ_pos t)
  have ha_ext_cont : ContinuousOn a_ext (Icc 0 d) := by
    have hsplit : Icc 0 d = Icc 0 h ∪ Icc h d := (Icc_union_Icc_eq_Icc hh.le hh_le_d).symm
    rw [hsplit]
    have hc1 : ContinuousOn a_ext (Icc 0 h) :=
      ((continuousOn_const (c := (1 : ℝ))).div hrZ_cont.continuousOn (fun t _ => (hrZ_pos t).ne')).congr
        (fun t ht => by simp [a_ext, ht.2])
    have hc2 : ContinuousOn a_ext (Icc h d) :=
      ((continuousOn_const (c := (1 : ℝ) / rZ h)).mul ((continuousOn_const (c := RZ h)).div hRZ_cont.continuousOn (fun t _ => (hRZ_pos t).ne'))).congr
        (fun t ht => by
          dsimp only [a_ext]; split_ifs with hth
          · have heq : t = h := le_antisymm hth ht.1
            subst heq; simp only [Pi.mul_apply, Pi.div_apply]; field_simp [(hRZ_pos t).ne']
          · rfl)
    exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
  have ha_ext_pos : ∀ t ∈ Icc 0 d, 0 < a_ext t := fun t _ => by
    dsimp only [a_ext]; split_ifs
    · exact div_pos one_pos (hrZ_pos t)
    · exact mul_pos (div_pos one_pos (hrZ_pos h)) (div_pos (hRZ_pos h) (hRZ_pos t))
  -- Build Levi-Civita solutions (u₀, p₀) for QZ and (u_ext, p_ext) for a_ext
  have hsol_Z := levi_civita_sol (h := h) hoscZ hneZ hθ_d hpolZ hEZ
  have hsol_QZ := levi_civita_sol (h := d) hoscQZ hneQZ (fun t => (hθ₀_d t).1) hpolQZ
    (fun t => by simpa only [mul_zero, zero_mul, add_zero, sub_zero] using hEQZ t)
  let uZ : ℝ → ℝ := fun t => Real.sqrt (rZ t) * Real.sin (θ t / 2)
  let pZ : ℝ → ℝ := fun t => (Real.sqrt (rZ t) / 2) *
    ((deriv Z₁ t * Real.cos (θ t) + deriv Z₂ t * Real.sin (θ t)) * Real.sin (θ t / 2) +
     (-deriv Z₁ t * Real.sin (θ t) + deriv Z₂ t * Real.cos (θ t)) * Real.cos (θ t / 2))
  let u₀ : ℝ → ℝ := fun t => Real.sqrt (RZ t) * Real.sin (θ₀ t / 2)
  let p₀ : ℝ → ℝ := fun t => (Real.sqrt (RZ t) / 2) *
    ((deriv QZ₁ t * Real.cos (θ₀ t) + deriv QZ₂ t * Real.sin (θ₀ t)) * Real.sin (θ₀ t / 2) +
     (-deriv QZ₁ t * Real.sin (θ₀ t) + deriv QZ₂ t * Real.cos (θ₀ t)) * Real.cos (θ₀ t / 2))
  obtain ⟨Xext, _, hXext0, hXextd⟩ := exists_linear_ode_Icc hd_pos.le (fun t => matF (a_ext t))
    (fun _ => (0, 0)) (uZ 0, pZ 0) (continuousOn_matF ha_ext_cont ha_ext_pos) continuousOn_const
  let u_ext : ℝ → ℝ := fun t => (Xext t).1
  let p_ext : ℝ → ℝ := fun t => (Xext t).2
  have hsol_ext : IsScalarSol a_ext u_ext p_ext d := fun t ht => by simpa [add_zero] using hXextd t ht
  have hθ₀_0' : θ₀ 0 = Real.pi := hθ₀_0
  have hθ₀_pi' : θ₀ Real.pi = 2 * Real.pi := hθ₀_pi
  have hu_eq_init : uZ 0 = u₀ 0 ∧ pZ 0 = p₀ 0 := by
    have hr0_eq : rZ 0 = RZ 0 := by dsimp only [rZ, RZ]; rw [hinitQZ.1, hinitQZ.2.1]
    constructor
    · dsimp only [uZ, u₀]; rw [hr0_eq, hθ_0, hθ₀_0']
    · dsimp only [pZ, p₀]; rw [hr0_eq, hθ_0, hθ₀_0', hinitQZ.2.2.1, hinitQZ.2.2.2]
  have hu_init_pos : 0 < u₀ 0 := by
    dsimp only [u₀]; rw [hθ₀_0', Real.sin_pi_div_two, mul_one]; exact Real.sqrt_pos.mpr (hRZ_pos 0)
  have hp_init_le : p₀ 0 / u₀ 0 ≤ 1 / 2 := by
    have hval : p₀ 0 / u₀ 0 = vZ₀ / 2 := by
      dsimp only [p₀, u₀]; rw [hθ₀_0', Real.sin_pi_div_two, Real.cos_pi_div_two]
      rw [show -deriv QZ₁ 0 * Real.sin Real.pi + deriv QZ₂ 0 * Real.cos Real.pi = zZ₀ by simp [hinitQZ.2.2.2, zZ₀, hθ_0]]
      rw [show deriv QZ₁ 0 * Real.cos Real.pi + deriv QZ₂ 0 * Real.sin Real.pi = vZ₀ by simp [hinitQZ.2.2.1, vZ₀, hθ_0]]
      have hsr_ne : Real.sqrt (RZ 0) ≠ 0 := (Real.sqrt_pos.mpr (hRZ_pos 0)).ne'
      simp only [mul_one, mul_zero, add_zero]
      field_simp [hsr_ne]
    rw [hval]
    have hv_lt : vZ₀ < 1 := by
      have hsq : vZ₀ ^ 2 < 1 := by linarith only [hunitZ, sq_pos_of_pos hrZ₀_pos, sq_nonneg zZ₀]
      nlinarith only [hsq]
    linarith only [hv_lt]
  -- Identify u_ext = uZ on [0, h]
  have huext_eq_Z : ∀ t ∈ Icc 0 h, u_ext t = uZ t := by
    have hsol_ext_h : IsScalarSol (fun t => 1 / rZ t) u_ext p_ext h := fun t ht => by
      have := (hsol_ext t ⟨ht.1, ht.2.trans hh_le_d⟩).mono (Icc_subset_Icc_right hh_le_d)
      simpa [a_ext, ht.2] using this
    intro t ht
    exact (scalarSol_unique_at hh.le (continuous_const.div hrZ_cont (fun s => (hrZ_pos s).ne')).continuousOn
      (fun s _ => div_pos one_pos (hrZ_pos s)) hsol_ext_h hsol_Z ⟨le_rfl, hh.le⟩
      (congrArg Prod.fst hXext0) (congrArg Prod.snd hXext0) t ht).1
  -- Identify firstZero u_ext d = h and firstZero u₀ d = π
  have hθ_in : ∀ t ∈ Ioo 0 h, θ t ∈ Ioo Real.pi (2 * Real.pi) := by
    have hsm : StrictMonoOn θ (Icc 0 h) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 h)
        (continuous_iff_continuousAt.mpr fun t => (hθ_d t).continuousAt).continuousOn
        (fun t ht => hθ_pos t (Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)))
    intro t ht
    exact ⟨hθ_0 ▸ hsm ⟨le_rfl, hh.le⟩ (Ioo_subset_Icc_self ht) ht.1,
           hθ_h ▸ hsm (Ioo_subset_Icc_self ht) ⟨hh.le, le_rfl⟩ ht.2⟩
  have hfz_ext : firstZero u_ext d = h := by
    have hmem : h ∈ {t ∈ Ioc 0 d | u_ext t = 0} ∪ {d} :=
      Or.inl ⟨⟨hh, hh_le_d⟩, by rw [huext_eq_Z h ⟨hh.le, le_rfl⟩]; simp [uZ, hθ_h]⟩
    have hbdd : BddBelow ({t ∈ Ioc 0 d | u_ext t = 0} ∪ {d}) :=
      ⟨0, fun t ht => by rcases ht with h1 | h2 <;> [exact h1.1.1.le; exact h2 ▸ hd_pos.le]⟩
    refine le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨d, hmem |> fun _ => Or.inr rfl⟩ fun t ht => ?_)
    rcases ht with ⟨htI, hz⟩ | heq
    · by_contra hlt; push Not at hlt
      have hpos_u : 0 < u_ext t := by
        rw [huext_eq_Z t ⟨htI.1.le, hlt.le⟩]
        have hi := hθ_in t ⟨htI.1, hlt⟩
        exact mul_pos (Real.sqrt_pos.mpr (hrZ_pos t))
          (Real.sin_pos_of_pos_of_lt_pi (by linarith only [hi.1, Real.pi_pos]) (by linarith only [hi.2]))
      linarith only [hz, hpos_u]
    · rw [heq]; exact hh_le_d
  have hfz_ref : firstZero u₀ d = Real.pi := by
    have hmem : Real.pi ∈ {t ∈ Ioc 0 d | u₀ t = 0} ∪ {d} :=
      Or.inl ⟨⟨Real.pi_pos, hpi_le_d⟩, by dsimp only [u₀]; rw [hθ₀_pi', mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sin_pi, mul_zero]⟩
    have hbdd : BddBelow ({t ∈ Ioc 0 d | u₀ t = 0} ∪ {d}) :=
      ⟨0, fun t ht => by rcases ht with h1 | h2 <;> [exact h1.1.1.le; exact h2 ▸ hd_pos.le]⟩
    refine le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨d, Or.inr rfl⟩ fun t ht => ?_)
    rcases ht with ⟨htI, hz⟩ | heq
    · by_contra hlt; push Not at hlt
      have hi := hθ₀_in t ⟨htI.1, hlt⟩
      have hpos_u : 0 < u₀ t := mul_pos (Real.sqrt_pos.mpr (hRZ_pos t))
        (Real.sin_pos_of_pos_of_lt_pi (by linarith only [hi.1, Real.pi_pos]) (by linarith only [hi.2]))
      linarith only [hz, hpos_u]
    · rw [heq]; exact hpi_le_d
  -- Identify the two stopped integrals with M and M₀
  have hM_eq : ∫ t in (0 : ℝ)..firstZero u_ext d, a_ext t * (u_ext t) ^ 2 = M := by
    rw [hfz_ext]; dsimp only [M]; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hh.le] at ht
    rw [huext_eq_Z t ht]; simp only [a_ext, ht.2, if_true, uZ, mul_pow, Real.sq_sqrt (hrZ_pos t).le]
    have hsin2 : Real.sin (θ t / 2) ^ 2 = (1 - Real.cos (θ t)) / 2 := by
      have := Real.cos_two_mul (θ t / 2); rw [show 2 * (θ t / 2) = θ t by ring] at this
      linarith only [this, Real.cos_sq_add_sin_sq (θ t / 2)]
    have hH_eq : Y₁ t / r t = Real.cos (θ t) := by
      rw [(hpol t).1, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hr_pos_sq t)).ne']
    rw [hH_eq, hsin2]; field_simp [(hrZ_pos t).ne']
  have hM₀_eq : ∫ t in (0 : ℝ)..firstZero u₀ d, a_ref t * (u₀ t) ^ 2 = M₀ := by
    rw [hfz_ref]; dsimp only [M₀]; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [a_ref, u₀, mul_pow, Real.sq_sqrt (hRZ_pos t).le]
    have hsin2 : Real.sin (θ₀ t / 2) ^ 2 = (1 - Real.cos (θ₀ t)) / 2 := by
      have := Real.cos_two_mul (θ₀ t / 2); rw [show 2 * (θ₀ t / 2) = θ₀ t by ring] at this
      linarith only [this, Real.cos_sq_add_sin_sq (θ₀ t / 2)]
    have hQZ_eq : QZ₁ t / RZ t = Real.cos (θ₀ t) := by
      have h1 : QZ₁ t = RZ t * Real.cos (θ₀ t) := (hpolQZ t).1
      rw [h1, mul_div_cancel_left₀ _ (hRZ_pos t).ne']
    have hQ_scale : Q₁ t / R t = QZ₁ t / RZ t := by
      have hv_s : vZ₀ = α * v₀ := by dsimp only [vZ₀, v₀]; rw [hdZ1, hdZ2]; ring
      have hz_s : zZ₀ = α * z₀ := by dsimp only [zZ₀, z₀]; rw [hdZ1, hdZ2]; ring
      have hr_s : rZ₀ = α * r₀ := hrZ_eq 0
      have hq1_s : QZ₁ t = α * Q₁ t := by dsimp only [QZ₁, Q₁]; rw [hr_s, hv_s]; ring
      have hq2_s : QZ₂ t = α * Q₂ t := by dsimp only [QZ₂, Q₂]; rw [hz_s]; ring
      have hR_s : RZ t = α * R t := by
        dsimp only [RZ, R]; rw [hq1_s, hq2_s, show (α * Q₁ t) ^ 2 + (α * Q₂ t) ^ 2 = α ^ 2 * ((Q₁ t) ^ 2 + (Q₂ t) ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα_pos.le]
      rw [hq1_s, hR_s, mul_div_mul_left _ _ hα_pos.ne']
    rw [hQ_scale, hQZ_eq, hsin2]; field_simp [(hRZ_pos t).ne']
  -- Apply stopped_mass_strict_mono for both signs of c
  have hmid : h / 2 ∈ Ioc 0 h := ⟨by linarith only [hh], by linarith only [hh]⟩
  constructor
  · intro hc_pos
    have hc'_pos : 0 < c' := mul_pos (sq_pos_of_pos hα_pos) hc_pos
    have hle : ∀ t ∈ Icc 0 d, a_ref t ≤ a_ext t := fun t ht => by
      dsimp only [a_ref, a_ext]; split_ifs with hth
      · rcases ht.1.eq_or_lt with h0 | hp
        · rw [← h0, show rZ 0 = RZ 0 by dsimp only [rZ, RZ]; rw [hinitQZ.1, hinitQZ.2.1]]
        · have hlt := (hrad t ⟨hp, hth⟩).1 hc'_pos
          exact (div_le_div_of_nonneg_left zero_le_one (hrZ_pos t) (Real.sqrt_le_sqrt hlt.le))
      · have hlt := (hrad h ⟨hh, le_rfl⟩).1 hc'_pos
        have hr_lt : rZ h < RZ h := Real.sqrt_lt_sqrt (hneZ h).le hlt
        calc 1 / RZ t = 1 * (1 / RZ t) := (one_mul _).symm
          _ ≤ (RZ h / rZ h) * (1 / RZ t) :=
              mul_le_mul_of_nonneg_right ((one_le_div (hrZ_pos h)).mpr hr_lt.le) (div_pos one_pos (hRZ_pos t)).le
          _ = (1 / rZ h) * (RZ h / RZ t) := by ring
    have hstr : ∃ t ∈ Ico 0 (firstZero u₀ d), a_ref t < a_ext t := by
      refine ⟨min (h / 2) (Real.pi / 2), ⟨le_min (by linarith only [hh]) (by linarith only [Real.pi_pos]),
        by rw [hfz_ref]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith only [Real.pi_pos])⟩, ?_⟩
      set ts := min (h / 2) (Real.pi / 2)
      have hts_pos : 0 < ts := lt_min (by linarith only [hh]) (by linarith only [Real.pi_pos])
      have hts_le : ts ≤ h := (min_le_left _ _).trans (by linarith only [hh])
      have hlt := (hrad ts ⟨hts_pos, hts_le⟩).1 hc'_pos
      dsimp only [a_ref, a_ext]; rw [if_pos hts_le]
      exact div_lt_div_of_pos_left one_pos (hrZ_pos ts) (Real.sqrt_lt_sqrt (hneZ ts).le hlt)
    rw [← hM₀_eq, ← hM_eq]
    have hsol_QZ' : IsScalarSol a_ref u₀ p₀ d := hsol_QZ
    exact stopped_mass_strict_mono hd_pos ha_ref_cont ha_ext_cont ha_ref_pos hle
      hu_init_pos hp_init_le hsol_QZ' hsol_ext ((huext_eq_Z 0 ⟨le_rfl, hh.le⟩).trans hu_eq_init.1)
      ((congrArg Prod.snd hXext0).trans hu_eq_init.2) hstr
  · intro hc_neg
    have hc'_neg : c' < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hα_pos) hc_neg
    have hle : ∀ t ∈ Icc 0 d, a_ext t ≤ a_ref t := fun t ht => by
      dsimp only [a_ref, a_ext]; split_ifs with hth
      · rcases ht.1.eq_or_lt with h0 | hp
        · rw [← h0, show rZ 0 = RZ 0 by dsimp only [rZ, RZ]; rw [hinitQZ.1, hinitQZ.2.1]]
        · have hlt := (hrad t ⟨hp, hth⟩).2 hc'_neg
          exact div_le_div_of_nonneg_left zero_le_one (hRZ_pos t) (Real.sqrt_le_sqrt hlt.le)
      · have hlt := (hrad h ⟨hh, le_rfl⟩).2 hc'_neg
        have hr_lt : RZ h < rZ h := Real.sqrt_lt_sqrt (hneQZ h).le hlt
        calc (1 / rZ h) * (RZ h / RZ t)
            = (RZ h / rZ h) * (1 / RZ t) := by ring
          _ ≤ 1 * (1 / RZ t) :=
              mul_le_mul_of_nonneg_right ((div_le_one (hrZ_pos h)).mpr hr_lt.le) (div_pos one_pos (hRZ_pos t)).le
          _ = 1 / RZ t := one_mul _
    have hstr : ∃ t ∈ Ico 0 (firstZero u_ext d), a_ext t < a_ref t := by
      refine ⟨h / 2, ⟨by linarith only [hh], by rw [hfz_ext]; linarith only [hh]⟩, ?_⟩
      have hlt := (hrad (h / 2) hmid).2 hc'_neg
      dsimp only [a_ref, a_ext]; rw [if_pos hmid.2]
      exact div_lt_div_of_pos_left one_pos (hRZ_pos (h / 2)) (Real.sqrt_lt_sqrt (hneQZ (h / 2)).le hlt)
    rw [← hM_eq, ← hM₀_eq]
    have hu_ext_pos : 0 < u_ext 0 := by rw [huext_eq_Z 0 ⟨le_rfl, hh.le⟩, hu_eq_init.1]; exact hu_init_pos
    have hp_ext_le : p_ext 0 / u_ext 0 ≤ 1 / 2 := by
      rw [show u_ext 0 = uZ 0 from congrArg Prod.fst hXext0, show p_ext 0 = pZ 0 from congrArg Prod.snd hXext0,
        hu_eq_init.1, hu_eq_init.2]; exact hp_init_le
    have hsol_QZ' : IsScalarSol a_ref u₀ p₀ d := hsol_QZ
    exact stopped_mass_strict_mono hd_pos ha_ext_cont ha_ref_cont ha_ext_pos hle
      hu_ext_pos hp_ext_le hsol_ext hsol_QZ' ((huext_eq_Z 0 ⟨le_rfl, hh.le⟩).trans hu_eq_init.1).symm
      ((congrArg Prod.snd hXext0).trans hu_eq_init.2).symm hstr

/-- Helper: sum of the two half-turn masses of a periodic forced oscillator. -/
private lemma periodic_half_turn_cmp {c P : ℝ} {Y₁ Y₂ θ : ℝ → ℝ} (hc : c ≠ 0) (hP : 0 < P)
    (hosc : IsForcedOsc c Y₁ Y₂)
    (hper1 : Function.Periodic Y₁ P) (hper2 : Function.Periodic Y₂ P)
    (hr_pos_sq : ∀ t, 0 < (Y₁ t) ^ 2 + (Y₂ t) ^ 2)
    (hθ_d : ∀ t, HasDerivAt θ (deriv θ t) t)
    (hθ_pos : ∀ t, 0 < deriv θ t)
    (hθ_turn : ∀ t, θ (t + P) = θ t + 2 * Real.pi)
    (hpol : ∀ t,
      Y₁ t = Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) * Real.cos (θ t) ∧
      Y₂ t = Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) * Real.sin (θ t)) :
    let J := ∫ t in (0 : ℝ)..P, Y₁ t / Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2)
    (0 < c → 2 * Real.pi < P - J) ∧ (c < 0 → P - J < 2 * Real.pi) := by
  intro J
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun t => (hθ_d t).continuousAt
  have hθ_mono : StrictMono θ := strictMono_of_deriv_pos hθ_pos
  -- Find t₀ with θ t₀ = π
  have hθ_z : ∀ k : ℤ, θ (k * P) = θ 0 + k * (2 * Real.pi) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : (((n : ℤ) + 1 : ℤ) : ℝ) * P = ((n : ℤ) : ℝ) * P + P := by push_cast; ring
      rw [h1, hθ_turn, ih]; push_cast; ring
    | pred n ih =>
      have hturn := hθ_turn (((-(n : ℤ) - 1 : ℤ) : ℝ) * P)
      have h1 : ((-(n : ℤ) - 1 : ℤ) : ℝ) * P + P = ((-(n : ℤ) : ℤ) : ℝ) * P := by push_cast; ring
      rw [h1, ih] at hturn
      push_cast at hturn ⊢; linarith only [hturn]
  obtain ⟨k₁, hk₁⟩ := exists_int_gt ((Real.pi - θ 0) / (2 * Real.pi))
  obtain ⟨k₂, hk₂⟩ := exists_int_lt ((Real.pi - θ 0) / (2 * Real.pi))
  have hθ_k₁ : Real.pi < θ (k₁ * P) := by
    rw [hθ_z]; have := (div_lt_iff₀ (by linarith only [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi)).mp hk₁
    linarith only [this]
  have hθ_k₂ : θ (k₂ * P) < Real.pi := by
    rw [hθ_z]; have := (lt_div_iff₀ (by linarith only [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi)).mp hk₂
    linarith only [this]
  have hk_le : (k₂ : ℝ) * P ≤ (k₁ : ℝ) * P := by
    by_contra hgt; push Not at hgt
    linarith only [hθ_mono hgt, hθ_k₁, hθ_k₂]
  obtain ⟨t₀, _, hθ_t₀⟩ := intermediate_value_Icc hk_le hθ_cont.continuousOn ⟨hθ_k₂.le, hθ_k₁.le⟩
  have hθ_t₀P : θ (t₀ + P) = 3 * Real.pi := by rw [hθ_turn, hθ_t₀]; ring
  obtain ⟨t₁, ht₁_mem, hθ_t₁⟩ := intermediate_value_Icc (by linarith only [hP] : t₀ ≤ t₀ + P)
    hθ_cont.continuousOn (show (2 * Real.pi) ∈ Icc (θ t₀) (θ (t₀ + P)) by
      rw [hθ_t₀, hθ_t₀P]; exact ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩)
  have hh₁ : 0 < t₁ - t₀ := by
    rcases ht₁_mem.1.eq_or_lt with heq | hlt
    · exfalso; rw [← heq] at hθ_t₁; linarith only [hθ_t₀, hθ_t₁, Real.pi_pos]
    · linarith only [hlt]
  have hh₂ : 0 < t₀ + P - t₁ := by
    rcases ht₁_mem.2.eq_or_lt with heq | hlt
    · exfalso; rw [heq] at hθ_t₁; linarith only [hθ_t₀P, hθ_t₁, Real.pi_pos]
    · linarith only [hlt]
  -- Arc 1: forward from t₀ to t₁
  have hp1 := prop_half_turn (Y₁ := fun s => Y₁ (t₀ + s)) (Y₂ := fun s => Y₂ (t₀ + s))
    (θ := fun s => θ (t₀ + s)) hc hh₁ (hosc.shift t₀) (fun s => hr_pos_sq (t₀ + s))
    (fun s => by
      have hd : deriv (fun u => θ (t₀ + u)) s = deriv θ (t₀ + s) := (hda_comp_add t₀ s (hθ_d (t₀ + s))).deriv
      rw [hd]; exact hda_comp_add t₀ s (hθ_d (t₀ + s)))
    (fun s _ => by
      have hd : deriv (fun u => θ (t₀ + u)) s = deriv θ (t₀ + s) := (hda_comp_add t₀ s (hθ_d (t₀ + s))).deriv
      rw [hd]; exact hθ_pos (t₀ + s))
    (by simp [hθ_t₀])
    (by rw [show t₀ + (t₁ - t₀) = t₁ by ring]; exact hθ_t₁)
    (fun s => hpol (t₀ + s))
  -- Arc 2: backward + y-reflected from t₀ + P to t₁
  have hp2 := prop_half_turn (Y₁ := fun s => Y₁ (t₀ + P - s)) (Y₂ := fun s => -Y₂ (t₀ + P - s))
    (θ := fun s => 4 * Real.pi - θ (t₀ + P - s)) hc hh₂ (hosc.rev_reflectY (t₀ + P))
    (fun s => by simpa [neg_sq] using hr_pos_sq (t₀ + P - s))
    (fun s => by
      have hds : HasDerivAt (fun u => 4 * Real.pi - θ (t₀ + P - u)) (deriv θ (t₀ + P - s)) s :=
        (hda_const_sub (4 * Real.pi) s (hda_comp_sub (t₀ + P) s (hθ_d (t₀ + P - s)))).congr_deriv (neg_neg _)
      rw [hds.deriv]; exact hds)
    (fun s _ => by
      have hds : HasDerivAt (fun u => 4 * Real.pi - θ (t₀ + P - u)) (deriv θ (t₀ + P - s)) s :=
        (hda_const_sub (4 * Real.pi) s (hda_comp_sub (t₀ + P) s (hθ_d (t₀ + P - s)))).congr_deriv (neg_neg _)
      rw [hds.deriv]; exact hθ_pos (t₀ + P - s))
    (by simp only [sub_zero]; rw [hθ_t₀P]; ring)
    (by rw [show t₀ + P - (t₀ + P - t₁) = t₁ by ring, hθ_t₁]; ring)
    (fun s => by
      have hcs1 : Real.cos (4 * Real.pi - θ (t₀ + P - s)) = Real.cos (θ (t₀ + P - s)) := by
        rw [show 4 * Real.pi - θ (t₀ + P - s) = (-(θ (t₀ + P - s)) + 2 * Real.pi) + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_neg]
      have hsn1 : Real.sin (4 * Real.pi - θ (t₀ + P - s)) = -Real.sin (θ (t₀ + P - s)) := by
        rw [show 4 * Real.pi - θ (t₀ + P - s) = (-(θ (t₀ + P - s)) + 2 * Real.pi) + 2 * Real.pi by ring,
          Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_neg]
      have hsq1 : (-Y₂ (t₀ + P - s)) ^ 2 = (Y₂ (t₀ + P - s)) ^ 2 := neg_sq _
      rw [hsq1, hcs1, hsn1]
      have hp := hpol (t₀ + P - s)
      exact ⟨hp.1, (congrArg Neg.neg hp.2).trans (by ring)⟩)
  -- Show M₀(Arc1) + M₀(Arc2) = π
  have hM0_sum :
      let r₀ := Real.sqrt ((Y₁ t₀) ^ 2 + (Y₂ t₀) ^ 2)
      let v₀ := deriv Y₁ t₀ * Real.cos (θ t₀) + deriv Y₂ t₀ * Real.sin (θ t₀)
      let z₀ := -deriv Y₁ t₀ * Real.sin (θ t₀) + deriv Y₂ t₀ * Real.cos (θ t₀)
      let Q₁ : ℝ → ℝ := fun t => -r₀ * Real.cos t - v₀ * Real.sin t
      let Q₂ : ℝ → ℝ := fun t => -z₀ * Real.sin t
      let R : ℝ → ℝ := fun t => Real.sqrt ((Q₁ t) ^ 2 + (Q₂ t) ^ 2)
      (1 / 2) * (∫ s in (0 : ℝ)..Real.pi, (1 - Q₁ s / R s)) +
      (1 / 2) * (∫ s in (0 : ℝ)..Real.pi, (1 - Q₁ (-s) / R (-s))) = Real.pi := by
    intro r₀ v₀ z₀ Q₁ Q₂ R
    have hneg_sub : ∫ s in (0 : ℝ)..Real.pi, (1 - Q₁ (-s) / R (-s)) =
        ∫ s in (-Real.pi)..(0 : ℝ), (1 - Q₁ s / R s) := by
      have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) (fun s => 1 - Q₁ s / R s)
      simpa [neg_zero] using this
    rw [hneg_sub, ← mul_add (1 / 2 : ℝ), add_comm]
    have hR_pos : ∀ s, 0 < R s := by
      have hd1_t0 : deriv Y₁ t₀ = -v₀ := by dsimp only [v₀]; rw [hθ_t₀, Real.cos_pi, Real.sin_pi]; ring
      have hr0_pos : 0 < r₀ := Real.sqrt_pos.mpr (hr_pos_sq t₀)
      have hz0_pos : 0 < z₀ := by
        have := polar_deriv_eq (hosc t₀).1 (hosc t₀).2.1 (hr_pos_sq t₀) (hθ_d t₀) hpol
        change r₀ * deriv θ t₀ = z₀ at this
        rw [← this]; exact mul_pos hr0_pos (hθ_pos t₀)
      intro s
      by_cases hs : Real.sin s = 0
      · have hc2 : Real.cos s ^ 2 = 1 := by linarith only [Real.cos_sq_add_sin_sq s, show Real.sin s ^ 2 = 0 by simp [hs]]
        have hq1 : (Q₁ s) ^ 2 = r₀ ^ 2 := by dsimp only [Q₁]; rw [hs]; simp; linear_combination r₀ ^ 2 * hc2
        exact Real.sqrt_pos.mpr (by linarith only [hq1, sq_pos_of_pos hr0_pos, sq_nonneg (Q₂ s)])
      · exact Real.sqrt_pos.mpr (by linarith only [sq_pos_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr hz0_pos.ne') hs), sq_nonneg (Q₁ s)])
    have hR_cont : Continuous R := Continuous.sqrt (by fun_prop : Continuous _)
    have hf_cont : Continuous (fun s => 1 - Q₁ s / R s) :=
      continuous_const.sub ((by fun_prop : Continuous _).div hR_cont (fun s => (hR_pos s).ne'))
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-Real.pi) 0) (hf_cont.intervalIntegrable 0 Real.pi)]
    have hanti : ∀ s, Q₁ (s + Real.pi) / R (s + Real.pi) = -(Q₁ s / R s) := fun s => by
      have h1 : Q₁ (s + Real.pi) = -Q₁ s := by dsimp only [Q₁]; rw [Real.cos_add_pi, Real.sin_add_pi]; ring
      have h2 : Q₂ (s + Real.pi) = -Q₂ s := by dsimp only [Q₂]; rw [Real.sin_add_pi]; ring
      have h3 : R (s + Real.pi) = R s := by dsimp only [R]; rw [h1, h2]; simp
      rw [h1, h3, neg_div]
    have hq_cont : Continuous (fun s => Q₁ s / R s) :=
      (by fun_prop : Continuous Q₁).div hR_cont (fun s => (hR_pos s).ne')
    have hsum_zero : ∫ s in (-Real.pi)..Real.pi, Q₁ s / R s = 0 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hq_cont.intervalIntegrable (-Real.pi) 0) (hq_cont.intervalIntegrable 0 Real.pi)]
      have hshift : ∫ s in (0 : ℝ)..Real.pi, Q₁ s / R s =
          ∫ s in (-Real.pi)..(0 : ℝ), Q₁ (s + Real.pi) / R (s + Real.pi) := by
        simpa using (intervalIntegral.integral_comp_add_right (fun s => Q₁ s / R s) Real.pi (a := -Real.pi) (b := 0)).symm
      rw [hshift]
      have hneg : ∫ s in (-Real.pi)..(0 : ℝ), Q₁ (s + Real.pi) / R (s + Real.pi) =
          -(∫ s in (-Real.pi)..(0 : ℝ), Q₁ s / R s) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun s _ => hanti s
      rw [hneg]; ring
    have hsub := intervalIntegral.integral_sub (continuous_const (y := (1 : ℝ)) |>.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
      (hq_cont.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
    have hsub' : ∫ s in (-Real.pi)..Real.pi, (1 - Q₁ s / R s) =
        (∫ _ in (-Real.pi)..Real.pi, (1 : ℝ)) - ∫ s in (-Real.pi)..Real.pi, Q₁ s / R s := hsub
    rw [hsub', hsum_zero, sub_zero, intervalIntegral.integral_const, smul_eq_mul]
    ring
  -- Match Arc2's reference mass with ∫ Q₁(-s)/R(-s)
  have hM0_arc_eq :
      let r₀ := Real.sqrt ((Y₁ t₀) ^ 2 + (Y₂ t₀) ^ 2)
      let v₀ := deriv Y₁ t₀ * Real.cos (θ t₀) + deriv Y₂ t₀ * Real.sin (θ t₀)
      let z₀ := -deriv Y₁ t₀ * Real.sin (θ t₀) + deriv Y₂ t₀ * Real.cos (θ t₀)
      let Q₁ : ℝ → ℝ := fun t => -r₀ * Real.cos t - v₀ * Real.sin t
      let Q₂ : ℝ → ℝ := fun t => -z₀ * Real.sin t
      let R : ℝ → ℝ := fun t => Real.sqrt ((Q₁ t) ^ 2 + (Q₂ t) ^ 2)
      (1 / 2) * ∫ s in (0 : ℝ)..Real.pi, (1 - (-Real.sqrt ((Y₁ (t₀ + P - 0)) ^ 2 + (-Y₂ (t₀ + P - 0)) ^ 2) * Real.cos s -
        (deriv (fun u => Y₁ (t₀ + P - u)) 0 * Real.cos (4 * Real.pi - θ (t₀ + P - 0)) +
         deriv (fun u => -Y₂ (t₀ + P - u)) 0 * Real.sin (4 * Real.pi - θ (t₀ + P - 0))) * Real.sin s) /
        Real.sqrt ((-Real.sqrt ((Y₁ (t₀ + P - 0)) ^ 2 + (-Y₂ (t₀ + P - 0)) ^ 2) * Real.cos s -
          (deriv (fun u => Y₁ (t₀ + P - u)) 0 * Real.cos (4 * Real.pi - θ (t₀ + P - 0)) +
           deriv (fun u => -Y₂ (t₀ + P - u)) 0 * Real.sin (4 * Real.pi - θ (t₀ + P - 0))) * Real.sin s) ^ 2 +
          (-(-deriv (fun u => Y₁ (t₀ + P - u)) 0 * Real.sin (4 * Real.pi - θ (t₀ + P - 0)) +
            deriv (fun u => -Y₂ (t₀ + P - u)) 0 * Real.cos (4 * Real.pi - θ (t₀ + P - 0))) * Real.sin s) ^ 2)) =
      (1 / 2) * ∫ s in (0 : ℝ)..Real.pi, (1 - Q₁ (-s) / R (-s)) := by
    intro r₀ v₀ z₀ Q₁ Q₂ R
    have hpd1 : deriv Y₁ (t₀ + P) = deriv Y₁ t₀ := by
      have heq : (fun u => Y₁ (u + P)) = Y₁ := funext hper1
      have hdv := (hda_comp_add_right P t₀ (hosc (t₀ + P)).1).deriv
      rw [heq] at hdv; exact hdv.symm
    have hpd2 : deriv Y₂ (t₀ + P) = deriv Y₂ t₀ := by
      have heq : (fun u => Y₂ (u + P)) = Y₂ := funext hper2
      have hdv := (hda_comp_add_right P t₀ (hosc (t₀ + P)).2.1).deriv
      rw [heq] at hdv; exact hdv.symm
    have hrv1 : deriv (fun u => Y₁ (t₀ + P - u)) 0 = -deriv Y₁ t₀ := by
      have hdv := (hda_comp_sub (t₀ + P) 0 (by rw [sub_zero]; exact (hosc (t₀ + P)).1)).deriv
      rwa [hpd1] at hdv
    have hrv2 : deriv (fun u => -Y₂ (t₀ + P - u)) 0 = deriv Y₂ t₀ := by
      have hdv := (hda_neg (hda_comp_sub (t₀ + P) 0 (by rw [sub_zero]; exact (hosc (t₀ + P)).2.1))).deriv
      rw [neg_neg] at hdv; rwa [hpd2] at hdv
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hθa : 4 * Real.pi - θ (t₀ + P - 0) = Real.pi := by simp only [sub_zero]; rw [hθ_t₀P]; ring
    have hr_eq : Real.sqrt ((Y₁ (t₀ + P - 0)) ^ 2 + (-Y₂ (t₀ + P - 0)) ^ 2) = r₀ := by
      simp [sub_zero, hper1 t₀, hper2 t₀, r₀]
    rw [hr_eq, hrv1, hrv2, hθa, Real.cos_pi, Real.sin_pi]
    have hv_eq : v₀ = -deriv Y₁ t₀ := by dsimp only [v₀]; rw [hθ_t₀, Real.cos_pi, Real.sin_pi]; ring
    have hz_eq : z₀ = -deriv Y₂ t₀ := by dsimp only [z₀]; rw [hθ_t₀, Real.cos_pi, Real.sin_pi]; ring
    simp only [Q₁, Q₂, R, hv_eq, hz_eq, Real.cos_neg, Real.sin_neg]
    ring_nf
  -- Show M₀(Arc1) = (1/2) ∫ Q₁/R
  have hM0_arc1_eq :
      let r₀ := Real.sqrt ((Y₁ t₀) ^ 2 + (Y₂ t₀) ^ 2)
      let v₀ := deriv Y₁ t₀ * Real.cos (θ t₀) + deriv Y₂ t₀ * Real.sin (θ t₀)
      let z₀ := -deriv Y₁ t₀ * Real.sin (θ t₀) + deriv Y₂ t₀ * Real.cos (θ t₀)
      let Q₁ : ℝ → ℝ := fun t => -r₀ * Real.cos t - v₀ * Real.sin t
      let Q₂ : ℝ → ℝ := fun t => -z₀ * Real.sin t
      let R : ℝ → ℝ := fun t => Real.sqrt ((Q₁ t) ^ 2 + (Q₂ t) ^ 2)
      (1 / 2) * ∫ s in (0 : ℝ)..Real.pi, (1 - (-Real.sqrt ((Y₁ (t₀ + 0)) ^ 2 + (Y₂ (t₀ + 0)) ^ 2) * Real.cos s -
        (deriv (fun u => Y₁ (t₀ + u)) 0 * Real.cos (θ (t₀ + 0)) +
         deriv (fun u => Y₂ (t₀ + u)) 0 * Real.sin (θ (t₀ + 0))) * Real.sin s) /
        Real.sqrt ((-Real.sqrt ((Y₁ (t₀ + 0)) ^ 2 + (Y₂ (t₀ + 0)) ^ 2) * Real.cos s -
          (deriv (fun u => Y₁ (t₀ + u)) 0 * Real.cos (θ (t₀ + 0)) +
           deriv (fun u => Y₂ (t₀ + u)) 0 * Real.sin (θ (t₀ + 0))) * Real.sin s) ^ 2 +
          (-(-deriv (fun u => Y₁ (t₀ + u)) 0 * Real.sin (θ (t₀ + 0)) +
            deriv (fun u => Y₂ (t₀ + u)) 0 * Real.cos (θ (t₀ + 0))) * Real.sin s) ^ 2)) =
      (1 / 2) * ∫ s in (0 : ℝ)..Real.pi, (1 - Q₁ s / R s) := by
    intro r₀ v₀ z₀ Q₁ Q₂ R
    have hd1 : deriv (fun u => Y₁ (t₀ + u)) 0 = deriv Y₁ t₀ :=
      (hda_comp_add t₀ 0 (by simpa [add_zero] using (hosc t₀).1)).deriv
    have hd2 : deriv (fun u => Y₂ (t₀ + u)) 0 = deriv Y₂ t₀ :=
      (hda_comp_add t₀ 0 (by simpa [add_zero] using (hosc t₀).2.1)).deriv
    simp [hd1, hd2, add_zero, r₀, v₀, z₀, Q₁, Q₂, R]
  -- Show M(Arc1) + M(Arc2) = (P - J) / 2
  have hM_sum :
      (1 / 2) * (∫ s in (0 : ℝ)..(t₁ - t₀), (1 - Y₁ (t₀ + s) / Real.sqrt ((Y₁ (t₀ + s)) ^ 2 + (Y₂ (t₀ + s)) ^ 2))) +
      (1 / 2) * (∫ s in (0 : ℝ)..(t₀ + P - t₁), (1 - Y₁ (t₀ + P - s) / Real.sqrt ((Y₁ (t₀ + P - s)) ^ 2 + (-Y₂ (t₀ + P - s)) ^ 2))) =
      (P - J) / 2 := by
    let f : ℝ → ℝ := fun t => 1 - Y₁ t / Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2)
    have hf_cont : Continuous f :=
      continuous_const.sub (hosc.cont.1.div (Continuous.sqrt ((hosc.cont.1.pow 2).add (hosc.cont.2.pow 2)))
        (fun t => (Real.sqrt_pos.mpr (hr_pos_sq t)).ne'))
    have hf_per : Function.Periodic f P := fun t => by simp [f, hper1 t, hper2 t]
    have h1 : ∫ s in (0 : ℝ)..(t₁ - t₀), f (t₀ + s) = ∫ t in t₀..t₁, f t := by
      have := intervalIntegral.integral_comp_add_left f t₀ (a := 0) (b := t₁ - t₀)
      rwa [add_zero, add_sub_cancel] at this
    have h2 : ∫ s in (0 : ℝ)..(t₀ + P - t₁), (1 - Y₁ (t₀ + P - s) / Real.sqrt ((Y₁ (t₀ + P - s)) ^ 2 + (-Y₂ (t₀ + P - s)) ^ 2)) =
        ∫ t in t₁..(t₀ + P), f t := by
      have := intervalIntegral.integral_comp_sub_left f (t₀ + P) (a := 0) (b := t₀ + P - t₁)
      rw [sub_zero, sub_sub_cancel] at this
      simpa [f] using this
    rw [show (1 / 2) * (∫ s in (0 : ℝ)..(t₁ - t₀), (1 - Y₁ (t₀ + s) / Real.sqrt ((Y₁ (t₀ + s)) ^ 2 + (Y₂ (t₀ + s)) ^ 2))) =
        (1 / 2) * (∫ t in t₀..t₁, f t) from congrArg ((1 / 2) * ·) h1,
      show (1 / 2) * (∫ s in (0 : ℝ)..(t₀ + P - t₁), (1 - Y₁ (t₀ + P - s) / Real.sqrt ((Y₁ (t₀ + P - s)) ^ 2 + (-Y₂ (t₀ + P - s)) ^ 2))) =
        (1 / 2) * (∫ t in t₁..(t₀ + P), f t) from congrArg ((1 / 2) * ·) h2,
      ← mul_add (1 / 2 : ℝ),
      intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable t₀ t₁) (hf_cont.intervalIntegrable t₁ (t₀ + P))]
    have hper_eq : ∫ t in t₀..(t₀ + P), f t = ∫ t in (0 : ℝ)..P, f t := by
      simpa [zero_add] using hf_per.intervalIntegral_add_eq t₀ 0
    rw [hper_eq]
    dsimp only [f, J]
    have hq_c : Continuous (fun t => Y₁ t / Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2)) :=
      hosc.cont.1.div (Continuous.sqrt ((hosc.cont.1.pow 2).add (hosc.cont.2.pow 2)))
        (fun t => (Real.sqrt_pos.mpr (hr_pos_sq t)).ne')
    have hsub : ∫ t in (0 : ℝ)..P, (1 - Y₁ t / Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2)) =
        (∫ _ in (0 : ℝ)..P, (1 : ℝ)) - ∫ t in (0 : ℝ)..P, Y₁ t / Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) :=
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 P) (hq_c.intervalIntegrable 0 P)
    rw [hsub, intervalIntegral.integral_const, smul_eq_mul]
    ring
  constructor
  · intro hc_pos
    have s1 := hp1.1 hc_pos
    have s2 := hp2.1 hc_pos
    dsimp only at s1 s2 hM0_arc1_eq hM0_arc_eq hM0_sum
    have hsum_lt : Real.pi < (P - J) / 2 := calc
      Real.pi = _ := hM0_sum.symm
      _ = _ := by rw [← hM0_arc1_eq, ← hM0_arc_eq]
      _ < _ := add_lt_add s1 s2
      _ = (P - J) / 2 := hM_sum
    linarith only [hsum_lt]
  · intro hc_neg
    have s1 := hp1.2 hc_neg
    have s2 := hp2.2 hc_neg
    dsimp only at s1 s2 hM0_arc1_eq hM0_arc_eq hM0_sum
    have hsum_gt : (P - J) / 2 < Real.pi := calc
      (P - J) / 2 = _ := hM_sum.symm
      _ < _ := add_lt_add s1 s2
      _ = _ := by rw [hM0_arc1_eq, hM0_arc_eq]
      _ = Real.pi := hM0_sum
    linarith only [hsum_gt]

/-- Suragan's Theorem 3.1 (m = 1): no periodic orbit of the forced harmonic oscillator
    with nonzero forcing and strictly monotone polar angle making one turn can have zero mean direction. -/
theorem suragan_no_forced_closed_orbit {c P : ℝ} {Y₁ Y₂ θ : ℝ → ℝ} (hc : c ≠ 0) (hP : 0 < P)
    (hosc : IsForcedOsc c Y₁ Y₂)
    (hper1 : Function.Periodic Y₁ P) (hper2 : Function.Periodic Y₂ P)
    (hr_pos_sq : ∀ t, 0 < (Y₁ t) ^ 2 + (Y₂ t) ^ 2)
    (hθ_d : ∀ t, HasDerivAt θ (deriv θ t) t)
    (hθ_pos : ∀ t, 0 < deriv θ t)
    (hθ_turn : ∀ t, θ (t + P) = θ t + 2 * Real.pi)
    (hpol : ∀ t,
      Y₁ t = Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) * Real.cos (θ t) ∧
      Y₂ t = Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) * Real.sin (θ t)) :
    ∫ t in (0 : ℝ)..P, Y₁ t / Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2) ≠ 0 := by
  have haux : ∀ {c' : ℝ} {Z₁ Z₂ θZ : ℝ → ℝ}, 0 < c' →
      IsForcedOsc c' Z₁ Z₂ → Function.Periodic Z₁ P → Function.Periodic Z₂ P →
      (∀ t, 0 < (Z₁ t) ^ 2 + (Z₂ t) ^ 2) →
      (∀ t, HasDerivAt θZ (deriv θZ t) t) → (∀ t, 0 < deriv θZ t) →
      (∀ t, θZ (t + P) = θZ t + 2 * Real.pi) →
      (∀ t, Z₁ t = Real.sqrt ((Z₁ t) ^ 2 + (Z₂ t) ^ 2) * Real.cos (θZ t) ∧
            Z₂ t = Real.sqrt ((Z₁ t) ^ 2 + (Z₂ t) ^ 2) * Real.sin (θZ t)) →
      ∫ t in (0 : ℝ)..P, Z₁ t / Real.sqrt ((Z₁ t) ^ 2 + (Z₂ t) ^ 2) < 0 := by
    intro c' Z₁ Z₂ θZ hc' hoscZ hp1 hp2 hneZ hθZd hθZp hθZt hpolZ
    have h1 := (periodic_half_turn_cmp hc'.ne' hP hoscZ hp1 hp2 hneZ hθZd hθZp hθZt hpolZ).1 hc'
    have h2 := (periodic_half_turn_cmp (neg_ne_zero.mpr hc'.ne') hP hoscZ.neg
      (fun t => by simp [hp1 t]) (fun t => by simp [hp2 t])
      (fun t => by simpa [neg_sq] using hneZ t)
      (θ := fun t => θZ t + Real.pi)
      (fun t => by
        have hd : deriv (fun u => θZ u + Real.pi) t = deriv θZ t := ((hθZd t).add_const Real.pi).deriv
        rw [hd]; exact (hθZd t).add_const Real.pi)
      (fun t => by
        have hd : deriv (fun u => θZ u + Real.pi) t = deriv θZ t := ((hθZd t).add_const Real.pi).deriv
        rw [hd]; exact hθZp t)
      (fun t => by rw [hθZt t]; ring)
      (fun t => by
        have hp := hpolZ t
        simp only [neg_sq, Real.cos_add_pi, Real.sin_add_pi]
        exact ⟨(congrArg Neg.neg hp.1).trans (by ring), (congrArg Neg.neg hp.2).trans (by ring)⟩)).2 (neg_lt_zero.mpr hc')
    have hJneg : ∫ t in (0 : ℝ)..P, (-Z₁ t) / Real.sqrt ((-Z₁ t) ^ 2 + (-Z₂ t) ^ 2) =
        -(∫ t in (0 : ℝ)..P, Z₁ t / Real.sqrt ((Z₁ t) ^ 2 + (Z₂ t) ^ 2)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [neg_div]
    rw [hJneg] at h2
    linarith only [h1, h2]
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hlt := haux (neg_pos.mpr hneg) hosc.neg
      (fun t => by simp [hper1 t]) (fun t => by simp [hper2 t])
      (fun t => by simpa [neg_sq] using hr_pos_sq t)
      (θZ := fun t => θ t + Real.pi)
      (fun t => by
        have hd : deriv (fun u => θ u + Real.pi) t = deriv θ t := ((hθ_d t).add_const Real.pi).deriv
        rw [hd]; exact (hθ_d t).add_const Real.pi)
      (fun t => by
        have hd : deriv (fun u => θ u + Real.pi) t = deriv θ t := ((hθ_d t).add_const Real.pi).deriv
        rw [hd]; exact hθ_pos t)
      (fun t => by rw [hθ_turn t]; ring)
      (fun t => by
        have hp := hpol t
        simp only [neg_sq, Real.cos_add_pi, Real.sin_add_pi]
        exact ⟨(congrArg Neg.neg hp.1).trans (by ring), (congrArg Neg.neg hp.2).trans (by ring)⟩)
    have hJneg : ∫ t in (0 : ℝ)..P, (-Y₁ t) / Real.sqrt ((-Y₁ t) ^ 2 + (-Y₂ t) ^ 2) =
        -(∫ t in (0 : ℝ)..P, Y₁ t / Real.sqrt ((Y₁ t) ^ 2 + (Y₂ t) ^ 2)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [neg_div]
    rw [hJneg] at hlt
    linarith only [hlt]
  · exact (haux hpos hosc hper1 hper2 hr_pos_sq hθ_d hθ_pos hθ_turn hpol).ne

end SuraganThm

end OvalsProof

theorem OMA.solution : OMA.R_aist_ovals_problem_benguria_loss_R2.H1 := by
  intro c P Y₁ Y₂ θ hc hP hosc hp1 hp2 hsq hθd hθp hθt hpol
  exact OvalsProof.suragan_no_forced_closed_orbit hc hP hosc hp1 hp2 hsq hθd hθp hθt hpol
