import OMAStatements.S_mo_429261
import Mathlib

namespace OMA
open Set MeasureTheory Filter S_mo_429261
open scoped Topology NNReal RealInnerProductSpace

lemma avgBound (n : ℕ) {g : ℝ → ℝ} {B : ℝ} (h : ∀ t ∈ Icc (0:ℝ) 1, ‖g t‖ ≤ B) :
    ‖∫ t in (0:ℝ)..1, t^n * g t‖ ≤ B := by
  have H : ∀ t ∈ uIoc (0:ℝ) 1, ‖t^n * g t‖ ≤ B := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans (h t ⟨ht.1.le,ht.2⟩)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const H

lemma avgCont (n : ℕ) {g : ℝ → ℝ} (hg : Continuous g) (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B) :
    Continuous (fun s : ℝ => ∫ t in (0:ℝ)..1, t^n * g (s*t^2)) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply continuous_of_dominated (bound := fun _ => B)
  · intro x
    exact (show Continuous (fun a : ℝ => a ^ n * g (x * a ^ 2)) by fun_prop).aestronglyMeasurable
  · intro x
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))] with t ht
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans (hB _)
  · exact integrable_const _
  · exact .of_forall fun t => by fun_prop

lemma avgDiff (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (C : ℝ)
    (hC : ∀ x, ‖deriv g x‖ ≤ C) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ t in (0:ℝ)..1, t^n * g (s*t^2))
      (∫ t in (0:ℝ)..1, t^n * (deriv g (s*t^2) * t^2)) s := by
  let F : ℝ → ℝ → ℝ := fun s t => t^n * g (s*t^2)
  let G : ℝ → ℝ → ℝ := fun s t => t^n * (deriv g (s*t^2) * t^2)
  have hgc := hg.continuous
  have hgd := hg.continuous_deriv (by norm_num)
  have hm (a : ℝ) : Continuous (F a) := by dsimp [F]; fun_prop
  have hm' (a : ℝ) : Continuous (G a) := by dsimp [G]; fun_prop
  simp only [intervalIntegral.integral_of_le zero_le_one]
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun _ => C) (μ := volume.restrict (Ioc (0:ℝ) 1)) (x₀ := s)
    (Filter.univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 s)
    (.of_forall fun x => (hm x).aestronglyMeasurable)
    ((hm s).integrableOn_Ioc) ((hm' s).aestronglyMeasurable)
  apply (H ?_ (integrable_const _) ?_).2
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))] with t ht
    intro x _
    change ‖t^n * (deriv g (x*t^2) * t^2)‖ ≤ C
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg ht.1.le _), Real.norm_of_nonneg (sq_nonneg t)]
    have H1 : t^n ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have H2 : t^2 ≤ 1 := pow_le_one₀ ht.1.le ht.2
    exact (mul_le_of_le_one_left (by positivity) H1).trans ((mul_le_of_le_one_right (norm_nonneg _) H2).trans (hC _))
  · exact .of_forall fun t x _ => by
      simpa only [F, G, id_eq, Function.comp_apply, one_mul] using
        (((hg.differentiable (by norm_num) _).hasDerivAt.comp x
          ((hasDerivAt_id x).mul_const (t^2))).const_mul (t^n))

lemma expIntBound {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ s, ‖g s‖ ≤ K * Real.exp (c * |s|)) (s : ℝ) :
    ‖∫ t in (0:ℝ)..s, g t‖ ≤ K / c * Real.exp (c * |s|) := by
  have posCase (g : ℝ → ℝ) (hg : Continuous g) (h : ∀ t ≥ 0, ‖g t‖ ≤ K * Real.exp (c*t))
      (r : ℝ) (hr : 0 ≤ r) : ‖∫ t in (0:ℝ)..r, g t‖ ≤ K / c * Real.exp (c*r) := by
    have HD (t : ℝ) : HasDerivAt (fun t => K/c * Real.exp (c*t)) (K * Real.exp (c*t)) t := by
      have he : K / c * (Real.exp (c * t) * c) = K * Real.exp (c*t) := by field_simp
      simpa only [id_eq,mul_one,he] using (((hasDerivAt_id t).const_mul c).exp.const_mul (K/c))
    have hEc : Continuous (fun t : ℝ => K * Real.exp (c*t)) := by fun_prop
    calc
      _ ≤ ∫ t in (0:ℝ)..r, ‖g t‖ := intervalIntegral.norm_integral_le_integral_norm hr
      _ ≤ ∫ t in (0:ℝ)..r, K * Real.exp (c*t) := by
        apply intervalIntegral.integral_mono_on hr (hg.norm.intervalIntegrable _ _) (hEc.intervalIntegrable _ _)
        exact fun t ht => h t ht.1
      _ = K / c * Real.exp (c*r) - K/c * Real.exp (c*0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => HD t) (hEc.intervalIntegrable _ _)
      _ ≤ _ := sub_le_self _ (by positivity)
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs]
    exact posCase g hg (fun t ht => by simpa [abs_of_nonneg ht] using h t) s hs
  · rw [abs_of_neg (lt_of_not_ge hs), intervalIntegral.integral_symm s 0, norm_neg]
    have H := posCase (fun t => g (-t)) (by fun_prop) (fun t ht => by simpa [abs_of_nonneg ht] using h (-t)) (-s) (by linarith)
    rw [intervalIntegral.integral_comp_neg] at H
    simpa using H

abbrev BCF := BoundedContinuousFunction ℝ ℝ

lemma weightedFixed (n : ℕ) (a : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) {L : ℝ≥0} (hL : LipschitzWith L g) :
    ∃ z : ℝ → ℝ, Continuous z ∧ z 0 = a ∧ ∀ s, HasDerivAt z (∫ t in (0:ℝ)..1, t^n * g (z (s*t^2))) s := by
  let c : ℝ := 2 * L + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let lift (y : BCF) (s : ℝ) := a + Real.exp (c * |s|) * y s
  have hlift (y : BCF) : Continuous (lift y) := by
    have := y.continuous
    dsimp [lift]; fun_prop
  let A (y : BCF) (s : ℝ) := ∫ t in (0:ℝ)..1, t^n * g (lift y (s*t^2))
  have hA (y : BCF) : Continuous (A y) := avgCont n (hg.comp (hlift y)) B (fun _ => hB _)
  have hAb (y : BCF) (s : ℝ) : ‖A y s‖ ≤ B := avgBound n (fun t ht => hB _)
  have hD (y : BCF) (s : ℝ) : HasDerivAt (fun s => ∫ t in (0:ℝ)..s, A y t) (A y s) s :=
    intervalIntegral.integral_hasDerivAt_right ((hA y).intervalIntegrable _ _) (hA y).stronglyMeasurable.stronglyMeasurableAtFilter (hA y).continuousAt
  let P (y : BCF) (s : ℝ) := Real.exp (-(c * |s|)) * ∫ t in (0:ℝ)..s, A y t
  have hPc (y : BCF) : Continuous (P y) := by
    have H : Continuous (fun s : ℝ => ∫ t in (0:ℝ)..s, A y t) := continuous_iff_continuousAt.mpr fun s => (hD y s).continuousAt
    dsimp [P]; fun_prop
  have hPb (y : BCF) (s : ℝ) : ‖P y s‖ ≤ B/c := by
    have H := expIntBound hc hB0 (hA y) (fun t => (hAb y t).trans
      (le_mul_of_one_le_right hB0 (Real.one_le_exp (by positivity)))) s
    change ‖Real.exp (-(c * |s|)) * (∫ t in (0:ℝ)..s, A y t)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ Real.exp (-(c * |s|)) * (B / c * Real.exp (c * |s|)) := mul_le_mul_of_nonneg_left H (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; simp
  let T (y : BCF) : BCF :=
    BoundedContinuousFunction.mkOfBound ⟨P y, hPc y⟩ (2 * (B/c)) (fun s t => by
      rw [dist_eq_norm]
      change ‖P y s - P y t‖ ≤ _
      linarith [norm_sub_le (P y s) (P y t), hPb y s, hPb y t])
  have hT : ContractingWith (1/2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y w => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro s
    change ‖P y s - P w s‖ ≤ ((1/2 : ℝ≥0) : ℝ) * ‖y - w‖
    have H (u : ℝ) : ‖A y u - A w u‖ ≤ L * ‖y-w‖ * Real.exp (c*|u|) := by
      have hy : Continuous (fun t : ℝ => t^n * g (lift y (u*t^2))) := by fun_prop
      have hw : Continuous (fun t : ℝ => t^n * g (lift w (u*t^2))) := by fun_prop
      dsimp only [A]
      rw [← intervalIntegral.integral_sub (hy.intervalIntegrable _ _) (hw.intervalIntegrable _ _)]
      simp only [← mul_sub]
      apply avgBound n
      intro t ht
      have H1 := hL.norm_sub_le (lift y (u*t^2)) (lift w (u*t^2))
      have H2 : Real.exp (c * |u*t^2|) ≤ Real.exp (c*|u|) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)) hc.le)
      have H3 := BoundedContinuousFunction.norm_coe_le_norm (y-w) (u*t^2)
      change ‖y (u*t^2) - w (u*t^2)‖ ≤ ‖y-w‖ at H3
      dsimp only [lift] at H1
      rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at H1
      refine H1.trans ?_
      calc
        _ ≤ (L : ℝ) * (Real.exp (c*|u|) * ‖y-w‖) := by gcongr
        _ = _ := by ring
    have H' := expIntBound hc (show 0 ≤ (L : ℝ) * ‖y-w‖ by positivity) ((hA y).sub (hA w)) H s
    change ‖Real.exp (-(c * |s|)) * (∫ t in (0:ℝ)..s, A y t) - Real.exp (-(c * |s|)) * (∫ t in (0:ℝ)..s, A w t)‖ ≤ _
    rw [← mul_sub, ← intervalIntegral.integral_sub ((hA y).intervalIntegrable _ _) ((hA w).intervalIntegrable _ _),
      norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ Real.exp (-(c * |s|)) * (L * ‖y-w‖ / c * Real.exp (c*|s|)) := mul_le_mul_of_nonneg_left H' (Real.exp_pos _).le
      _ = L * ‖y-w‖ / c := by rw [mul_left_comm, ← Real.exp_add]; simp
      _ ≤ _ := by
        rw [div_le_iff₀ hc]
        push_cast
        dsimp [c]
        nlinarith [norm_nonneg (y-w)]
  obtain ⟨y, hy, _⟩ := hT.exists_fixedPoint (0 : BCF) (edist_ne_top _ _)
  have he (s : ℝ) : lift y s = a + ∫ t in (0:ℝ)..s, A y t := by
    have H := congrArg (fun z : BCF => z s) hy
    change P y s = y s at H
    dsimp only [lift]
    rw [← H]
    dsimp only [P]
    rw [← mul_assoc, ← Real.exp_add]
    simp
  refine ⟨lift y, hlift y, by rw [he]; simp, ?_⟩
  intro s
  change HasDerivAt (lift y) (A y s) s
  rw [funext he]
  exact (hD y s).const_add a

lemma radialODE (n : ℕ) (a : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) {L : ℝ≥0} (hL : LipschitzWith L g) :
    ∃ z : ℝ → ℝ, ContDiff ℝ 2 z ∧ z 0 = a ∧
      ∀ s, 4*s*deriv (deriv z) s + 2*(n+1:ℕ)*deriv z s = 2*g (z s) := by
  obtain ⟨z,hz,hza,H⟩ := weightedFixed n a hg.continuous hB hL
  let h := g ∘ z
  have hh : Continuous h := hg.continuous.comp hz
  have hhB (s : ℝ) : ‖h s‖ ≤ B := hB _
  have hD (s : ℝ) : deriv z s = ∫ t in (0:ℝ)..1, t^n * h (s*t^2) := (H s).deriv
  have hzB (s : ℝ) : ‖deriv z s‖ ≤ B := by
    rw [hD]; exact avgBound n (fun _ _ => hhB _)
  have hdz : Differentiable ℝ z := fun s => (H s).differentiableAt
  have hz1 : ContDiff ℝ 1 z := contDiff_one_iff_deriv.mpr ⟨hdz, by
    simp only [funext hD]; exact avgCont n hh B hhB⟩
  have hh1 : ContDiff ℝ 1 h := hg.comp hz1
  have hhh (s : ℝ) : ‖deriv h s‖ ≤ L*B := by
    have HD := ((hg.differentiable (by norm_num) (z s)).hasDerivAt.comp s (hdz s).hasDerivAt).deriv
    change deriv h s = _ at HD
    rw [HD,norm_mul]
    exact mul_le_mul (norm_deriv_le_of_lipschitz hL) (hzB s) (norm_nonneg _) L.coe_nonneg
  have hdd (s : ℝ) : HasDerivAt (deriv z) (∫ t in (0:ℝ)..1, t^n * (deriv h (s*t^2) * t^2)) s := by
    rw [funext hD]
    exact avgDiff n hh1 _ hhh s
  have hddEq (s : ℝ) : deriv (deriv z) s = ∫ t in (0:ℝ)..1, t^(n+2) * deriv h (s*t^2) := by
    rw [(hdd s).deriv]
    congr 1
    funext t
    rw [pow_add]; ring
  have hz2 : ContDiff ℝ 2 z := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num]
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨hdz, by simp, contDiff_one_iff_deriv.mpr ⟨fun s => (hdd s).differentiableAt, ?_⟩⟩
    rw [funext hddEq]
    exact avgCont _ (hh1.continuous_deriv (by norm_num)) _ hhh
  refine ⟨z,hz2,hza,fun s => ?_⟩
  let G (t : ℝ) := (n+1:ℕ)* (t^n * h (s*t^2)) + (2*s)*(t^(n+2) * deriv h (s*t^2))
  have hG (t : ℝ) : HasDerivAt (fun t : ℝ => t^(n+1)*h (s*t^2)) (G t) t := by
    have H1 := (hasDerivAt_id t).pow (n+1)
    have H2 := ((hasDerivAt_id t).pow 2).const_mul s
    have H3 := ((hh1.differentiable (by norm_num) _).hasDerivAt.comp t H2)
    have H4 := H1.mul H3
    change HasDerivAt (fun t : ℝ => t^(n+1)*h (s*t^2)) _ t at H4
    convert H4 using 1
    simp [G, pow_succ] <;> ring
  have hdC := hh1.continuous_deriv (by norm_num)
  have hG1 : Continuous (fun t : ℝ => t^n * h (s*t^2)) := by fun_prop
  have hG2 : Continuous (fun t : ℝ => t^(n+2) * deriv h (s*t^2)) := by fun_prop
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
    ((show Continuous G by dsimp [G]; fun_prop).intervalIntegrable (0:ℝ) 1)
  simp only [one_pow, mul_one, one_mul, zero_pow (Nat.succ_ne_zero n), zero_mul, sub_zero] at hInt
  dsimp only [G] at hInt
  rw [intervalIntegral.integral_add ((hG1.const_mul _).intervalIntegrable _ _) ((hG2.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hD, ← hddEq] at hInt
  change _ = g (z s) at hInt
  linear_combination 2*hInt

lemma makeCutoff (β p l u : ℝ) (hl : 0 < l) (hlu : l < u) :
    ∃ (g : ℝ → ℝ) (B : ℝ) (L : ℝ≥0), ContDiff ℝ 1 g ∧ (∀ x, ‖g x‖ ≤ B) ∧ LipschitzWith L g ∧
       ∀ x ∈ Icc l u, 2 * g x = β * x - x ^ p := by
  let T (x : ℝ) := l/2 + Real.smoothTransition ((x-l/2)/(l/2)) * Real.smoothTransition (u+1-x) * (x-l/2)
  have hT : ContDiff ℝ 1 T := by dsimp [T]; fun_prop
  have Tlo (x : ℝ) (hx : x ≤ l/2) : T x = l/2 := by
    have H : (x-l/2)/(l/2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by positivity)
    simp [T, Real.smoothTransition.zero_of_nonpos H]
  have Thi (x : ℝ) (hx : u+1 ≤ x) : T x = l/2 := by
    simp [T, Real.smoothTransition.zero_of_nonpos (show u+1-x ≤ 0 by linarith)]
  have hTp (x : ℝ) : 0 < T x := by
    by_cases h : x ≤ l/2
    · rw [Tlo _ h]; positivity
    · have hh : 0 ≤ x-l/2 := by linarith
      have H := mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg ((x-l/2)/(l/2)))
        (Real.smoothTransition.nonneg (u+1-x))) hh
      dsimp [T]; linarith
  let g (x : ℝ) := (β * T x - T x ^ p) / 2
  have hpT : ContDiff ℝ 1 (fun x => T x ^ p) := hT.rpow_const_of_ne (fun x => (hTp x).ne')
  have hg : ContDiff ℝ 1 g := by dsimp [g]; fun_prop
  have gglo : ∀ x ≤ l/2, g x = g (l/2) := by
    intro x hx
    simp [g, Tlo x hx, Tlo (l/2) le_rfl]
  have gghi : ∀ x ≥ u+1, g x = g (l/2) := by
    intro x hx
    simp [g, Thi x hx, Tlo (l/2) le_rfl]
  have hh : l/2 ≤ u+1 := by linarith
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := l/2) (b := u+1)).exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := l/2) (b := u+1)).exists_bound_of_continuousOn
    (hg.continuous_deriv (by norm_num)).continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM (l/2) ⟨le_rfl,hh⟩)
  have dBound (x : ℝ) : ‖deriv g x‖ ≤ M := by
    by_cases h : x ∈ Icc (l/2) (u+1)
    · exact hM x h
    have H : g =ᶠ[𝓝 x] fun _ => g (l/2) := by
      by_cases h' : x < l/2
      · exact (gt_mem_nhds h').mono (fun y hy => gglo y (le_of_lt hy))
      · have h'' : u+1 < x := lt_of_not_ge (fun e => h ⟨le_of_not_gt h',e⟩)
        exact (lt_mem_nhds h'').mono (fun y hy => gghi y (le_of_lt hy))
    rw [H.deriv_eq, deriv_const, norm_zero]
    exact M0
  refine ⟨g,B,⟨M,M0⟩, hg, ?_, ?_, ?_⟩
  · intro x
    by_cases h : x ∈ Icc (l/2) (u+1)
    · exact hB x h
    by_cases h' : x < l/2
    · rw [gglo _ h'.le]; exact hB _ ⟨le_rfl,hh⟩
    · rw [gghi _ (le_of_lt (lt_of_not_ge (fun e => h ⟨le_of_not_gt h',e⟩)))]; exact hB _ ⟨le_rfl,hh⟩
  · exact lipschitzWith_of_nnnorm_deriv_le (hg.differentiable (by norm_num)) dBound
  · intro x hx
    have h1 : 1 ≤ (x-l/2)/(l/2) := by rw [le_div_iff₀ (by positivity : 0 < l/2)]; linarith [hx.1]
    have h2 : 1 ≤ u+1-x := by linarith [hx.2]
    have he : T x = x := by
      simp [T, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]
    dsimp only [g]
    rw [he]
    ring

lemma energyTrap {d : ℕ} (hd : 1 ≤ d) (β p : ℝ) (hp : 1 < p)
    {g : ℝ → ℝ} (hg : Continuous g) {l c u : ℝ} (hl : 0 < l) (hlc : l < c) (hcu : c < u)
    (heq : c ^ (p-1) = β) (hgu : ∀ x ∈ Icc l u, 2*g x = β*x - x^p)
    (exist : ∀ a : ℝ, ∃ z : ℝ → ℝ, ContDiff ℝ 2 z ∧ z 0 = a ∧
        ∀ s, 4*s*deriv (deriv z) s + 2*d*deriv z s = 2*g (z s)) :
    ∃ z : ℝ → ℝ, ContDiff ℝ 2 z ∧ (∀ s ≥ 0, 0 < z s) ∧ deriv z 0 ≠ 0 ∧
        ∀ s ≥ 0, 4*s*deriv (deriv z) s + 2*d*deriv z s = β * z s - z s ^ p := by
  let V (x : ℝ) := ∫ t in c..x, -2 * g t
  have hVc : Continuous (fun x => -2*g x) := by fun_prop
  have hV (x : ℝ) : HasDerivAt V (-2*g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hVc.intervalIntegrable _ _) hVc.stronglyMeasurable.stronglyMeasurableAtFilter hVc.continuousAt
  have hVcont : Continuous V := continuous_iff_continuousAt.mpr fun x => (hV x).continuousAt
  have hsign (x : ℝ) (hx : x ∈ Icc l u) : -2 * g x = x * (x^(p-1) - β) := by
    have hxp : 0 < x := lt_of_lt_of_le hl hx.1
    have H := Real.rpow_add hxp 1 (p-1)
    rw [show 1 + (p-1) = p by ring, Real.rpow_one] at H
    nlinarith only [H, hgu x hx]
  have hneg (x : ℝ) (hx : x ∈ Ioo l c) : -2*g x < 0 := by
    rw [hsign x ⟨hx.1.le, (hx.2.trans hcu).le⟩, ← heq]
    exact mul_neg_of_pos_of_neg (hl.trans hx.1)
      (sub_neg.mpr (Real.rpow_lt_rpow (hl.trans hx.1).le hx.2 (by linarith)))
  have hpos (x : ℝ) (hx : x ∈ Ioo c u) : 0 < -2*g x := by
    rw [hsign x ⟨(hlc.trans hx.1).le, hx.2.le⟩, ← heq]
    exact mul_pos (hl.trans (hlc.trans hx.1))
      (sub_pos.mpr (Real.rpow_lt_rpow (hl.trans hlc).le hx.1 (by linarith)))
  have hanti : StrictAntiOn V (Icc l c) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hVcont.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hV x).deriv]
    exact hneg x hx
  have hmono : StrictMonoOn V (Icc c u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hVcont.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hV x).deriv]
    exact hpos x hx
  have hcV : V c < min (V l) (V u) := lt_min
    (hanti ⟨le_rfl,hlc.le⟩ ⟨hlc.le,le_rfl⟩ hlc) (hmono ⟨le_rfl,hcu.le⟩ ⟨hcu.le,le_rfl⟩ hcu)
  have Ha : ∀ᶠ a in 𝓝[<] c, a ∈ Ioo l c ∧ V a < min (V l) (V u) := by
    have H1 : ∀ᶠ a in 𝓝[<] c, l < a := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hlc)
    have H2 : ∀ᶠ a in 𝓝[<] c, a < c := self_mem_nhdsWithin
    have H3 : ∀ᶠ a in 𝓝[<] c, V a < min (V l) (V u) :=
      mem_nhdsWithin_of_mem_nhds ((hVcont.continuousAt : ContinuousAt V c) (gt_mem_nhds hcV))
    filter_upwards [H1,H2,H3] with a ha hb hc
    exact ⟨⟨ha,hb⟩,hc⟩
  obtain ⟨a,ha,haV⟩ := Ha.exists
  obtain ⟨z,hz,hza,hode⟩ := exist a
  have hz1 : ContDiff ℝ 1 (deriv z) := hz.deriv'
  let E (s : ℝ) := 2*s*(deriv z s)^2 + V (z s)
  have hE (s : ℝ) : HasDerivAt E ((2-2*d)*(deriv z s)^2) s := by
    have H1 := (hz.differentiable (by norm_num) s).hasDerivAt
    have H2 := (hz1.differentiable (by norm_num) s).hasDerivAt
    have HH := (((hasDerivAt_id s).const_mul 2).mul (H2.pow 2)).add ((hV (z s)).comp s H1)
    have HH' : HasDerivAt E _ s := HH
    convert HH' using 1
    simp only [id_eq, Pi.pow_apply]
    linear_combination -(deriv z s) * hode s
  have hEcont : Continuous E := continuous_iff_continuousAt.mpr fun x => (hE x).continuousAt
  have hEm : AntitoneOn E (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hEcont.continuousOn
    · exact fun x hx => (hE x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hE x).deriv]
      have hdd : (1:ℝ) ≤ d := by exact_mod_cast hd
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hVal (s : ℝ) (hs : 0 ≤ s) : V (z s) < min (V l) (V u) := by
    have H := hEm (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr hs) hs
    dsimp [E] at H
    simp only [mul_zero,zero_mul,zero_add,hza] at H
    have H' : 0 ≤ 2*s*(deriv z s)^2 := by positivity
    linarith
  have hRange (s : ℝ) (hs : 0 ≤ s) : z s ∈ Ioo l u := by
    constructor
    · by_contra! h
      have hm : l ∈ Icc (z s) (z 0) := ⟨h, hza ▸ ha.1.le⟩
      obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc' hs hz.continuous.continuousOn hm
      have H := hVal t ht.1
      rw [ht'] at H
      exact (not_lt_of_ge (min_le_left _ _)) H
    · by_contra! h
      have hm : u ∈ Icc (z 0) (z s) := ⟨hza ▸ (ha.2.trans hcu).le,h⟩
      obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc hs hz.continuous.continuousOn hm
      have H := hVal t ht.1
      rw [ht'] at H
      exact (not_lt_of_ge (min_le_right _ _)) H
  refine ⟨z,hz,fun s hs => hl.trans (hRange s hs).1,?_,fun s hs => (hode s).trans (hgu _ (Ioo_subset_Icc_self (hRange s hs)))⟩
  intro h
  have H := hode 0
  rw [h, hza] at H
  have ha' := hneg a ha
  linarith

lemma radialLap {d : ℕ} (z : ℝ → ℝ) (hz : ContDiff ℝ 2 z) (x : Euclidean d) :
    Laplacian.laplacian (fun y : Euclidean d => z (‖y‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * deriv (deriv z) (‖x‖ ^ 2) + 2 * d * deriv z (‖x‖ ^ 2) := by
  let u := fun y : Euclidean d => z (‖y‖ ^ 2)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hu : ContDiff ℝ 2 u := hz.comp (contDiff_norm_sq ℝ)
  have hz' : ContDiff ℝ 1 (deriv z) := hz.deriv'
  have hfirst (v : Euclidean d) : (fun y => fderiv ℝ u y v) = fun y => deriv z (‖y‖ ^ 2) * (2 * ⟪y,v⟫) := by
    funext y
    have H := ((hz.differentiable (by norm_num) (‖y‖ ^ 2)).hasDerivAt.hasFDerivAt).comp y
      ((hasStrictFDerivAt_norm_sq y).hasFDerivAt)
    change fderiv ℝ u y v = _
    change HasFDerivAt u _ y at H
    rw [H.fderiv]
    simp [ContinuousLinearMap.comp_apply]
    ring
  have hsecond (v : Euclidean d) : (fderiv ℝ (fderiv ℝ u) x) v v =
      4 * (⟪x,v⟫)^2 * deriv (deriv z) (‖x‖ ^ 2) + 2 * ‖v‖ ^ 2 * deriv z (‖x‖ ^ 2) := by
    have H := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
    have h := congrArg (fun A : Euclidean d →L[ℝ] ℝ => A v) H.fderiv
    change fderiv ℝ (fun y => fderiv ℝ u y v) x v = (fderiv ℝ (fderiv ℝ u) x) v v at h
    rw [hfirst] at h
    rw [← h]
    have D := ((hz'.differentiable (by norm_num) (‖x‖ ^ 2)).hasDerivAt.hasFDerivAt).comp x
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt)
    have Q := (HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_const v x)).const_mul 2
    have R := D.mul Q
    change HasFDerivAt (fun y => deriv z (‖y‖ ^ 2) * (2 * ⟪y,v⟫)) _ x at R
    rw [R.fderiv]
    simp [ContinuousLinearMap.comp_apply, real_inner_self_eq_norm_sq, fderivInnerCLM_apply]
    ring
  change Laplacian.laplacian u x = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsecond, b.orthonormal.norm_eq_one, one_pow]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, b.sum_sq_inner_left]
  simp
  ring

lemma varRadial {d : ℕ} (z : ℝ → ℝ) (hz : ContDiff ℝ 2 z) (hn : deriv z 0 ≠ 0) (v : Euclidean d) (hv : v ≠ 0) :
    ∃ t : ℝ, z (‖t • v‖ ^ 2) ≠ z 0 := by
  by_contra! H
  have he (s : ℝ) (hs : s ∈ Ici 0) : z s = z 0 := by
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have H' := H (Real.sqrt s / ‖v‖)
    rwa [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hpos.le),
      div_mul_cancel₀ _ hpos.ne', Real.sq_sqrt hs] at H'
  have hD : HasDerivWithinAt z 0 (Ici 0) 0 :=
    (hasDerivAt_const (0:ℝ) (z 0)).hasDerivWithinAt.congr he rfl
  have hu : UniqueDiffWithinAt ℝ (Ici (0:ℝ)) 0 := uniqueDiffOn_Ici 0 0 (Set.mem_Ici.mpr le_rfl)
  exact hn (((hz.differentiable (by norm_num) 0).hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans (hD.derivWithin hu))
end OMA

open OMA OMA.S_mo_429261

theorem OMA.solution : type_of% @OMA.S_mo_429261.main := by
  intro d hd β hβ
  let p : ℝ := ((d:ℝ)+2)/((d:ℝ)-2)
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 1 < p := by
    dsimp [p]
    rw [lt_div_iff₀ (show 0 < (d:ℝ)-2 by linarith)]
    linarith
  let c := β ^ (1/(p-1))
  have hc : 0 < c := Real.rpow_pos_of_pos hβ _
  have hcβ : c^(p-1) = β := by
    have hh : (1/(p-1))*(p-1) = 1 := by field_simp [show p-1 ≠ 0 by linarith]
    dsimp [c]
    rw [← Real.rpow_mul hβ.le, hh, Real.rpow_one]
  obtain ⟨g,B,L,hg,hB,hL,hgEq⟩ := makeCutoff β p (c/2) (2*c) (by positivity) (by linarith)
  obtain ⟨z,hz,hzp,hzn,hEq⟩ := energyTrap (show 1 ≤ d by omega) β p hp hg.continuous
    (l := c/2) (c := c) (u := 2*c) (by positivity) (by linarith) (by linarith) hcβ hgEq (fun a => by
      have hd0 : d-1+1 = d := by omega
      simpa only [hd0] using radialODE (d-1) a hg hB hL)
  refine ⟨fun x : Euclidean d => z (‖x‖^2), hz.comp (contDiff_norm_sq ℝ), fun x => hzp _ (sq_nonneg _), ?_, ?_⟩
  · intro x
    rw [radialLap z hz x, hEq _ (sq_nonneg _)]
    change -(β * z (‖x‖^2) - z (‖x‖^2)^p) + β*z (‖x‖^2) = z (‖x‖^2)^p
    ring
  · intro v hv
    obtain ⟨t,ht⟩ := varRadial z hz hzn v hv
    exact ⟨0,t, by simpa using ht⟩