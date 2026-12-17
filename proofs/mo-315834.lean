import OMAStatements.S_mo_315834
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace OMA.Mo315834

open Set Filter
open scoped Topology

noncomputable def q (x : ℝ) : ℝ := (1 + x^2)⁻¹
noncomputable def r (x : ℝ) : ℝ := x * q x
noncomputable def g (x : ℝ) : ℝ := 1 - q x
noncomputable def v (x : ℝ) : ℝ := 2 * r x * q x
noncomputable def w (x : ℝ) : ℝ := 2 * (q x - 2 * r x^2) * q x - 2 * r x * v x
noncomputable def p (t : ℝ) : ℝ := 8*t^3 - 9*t^2 + 3*t
noncomputable def a (t : ℝ) : ℝ := 24*t^2 - 18*t + 3
noncomputable def f (x : ℝ) : ℝ := p (g x)
noncomputable def d (x : ℝ) : ℝ := a (g x) * v x
noncomputable def e (x : ℝ) : ℝ := (48*g x - 18) * (v x)^2 + a (g x) * w x

lemma den_pos (x : ℝ) : 0 < 1+x^2 := by positivity

lemma q_der (x : ℝ) : HasDerivAt q (-v x) x := by
  have h := ((hasDerivAt_id x).pow 2).const_add 1
  convert! h.inv (ne_of_gt (den_pos x)) using 1 <;> try rfl
  unfold v r q
  simp only [Pi.pow_apply, id_eq, div_eq_mul_inv, ← inv_pow]
  ring

lemma r_der (x : ℝ) : HasDerivAt r (q x - 2*r x^2) x := by
  convert! (hasDerivAt_id x).mul (q_der x) using 1
  unfold v r
  simp only [id_eq]
  ring

lemma g_der (x : ℝ) : HasDerivAt g (v x) x := by
  convert! (q_der x).const_sub 1 using 1 <;> first | rfl | simp only [neg_neg]

lemma v_der (x : ℝ) : HasDerivAt v (w x) x := by
  convert! ((r_der x).const_mul 2).mul (q_der x) using 1
  unfold w
  ring

lemma f_der (x : ℝ) : HasDerivAt f (d x) x := by
  convert! ((((g_der x).pow 3).const_mul 8).sub (((g_der x).pow 2).const_mul 9)).add ((g_der x).const_mul 3) using 1
  unfold d a
  ring

lemma d_der (x : ℝ) : HasDerivAt d (e x) x := by
  convert! (((((g_der x).pow 2).const_mul 24).sub ((g_der x).const_mul 18)).add_const 3).mul (v_der x) using 1 <;> try rfl
  unfold e a
  simp only [Pi.sub_apply, Pi.pow_apply]
  ring

lemma f_global (x : ℝ) (hx : x ≠ 0) : f 0 < f x := by
  have hg : 0 < g x := by
    unfold g q
    rw [sub_pos, ← one_div]
    apply (div_lt_iff₀ (den_pos x)).2
    have := sq_pos_of_ne_zero hx
    linarith
  have h0 : f 0 = 0 := by norm_num [f,p,g,q]
  rw [h0]
  change 0 < p (g x)
  have hp (t : ℝ) : p t = t * (8*(t-9/16)^2 + 15/32) := by unfold p; ring
  rw [hp]
  exact mul_pos hg (by positivity)

lemma f_local (x : ℝ) (hx : g x = 1/2) : IsLocalMin f x := by
  have hn : ∀ᶠ y in 𝓝 x, g y ∈ Ioi (1/8 : ℝ) :=
    (g_der x).continuousAt.eventually_mem (Ioi_mem_nhds (by rw [hx]; norm_num))
  filter_upwards [hn] with y hy
  change (1/8 : ℝ) < g y at hy
  change p (g x) ≤ p (g y)
  rw [hx]
  have hp (t : ℝ) : p t - p (1/2) = (t-1/2)^2*(8*t-1) := by unfold p; ring
  apply sub_nonneg.mp
  rw [hp]
  exact mul_nonneg (sq_nonneg _) (by linarith)

lemma f_notconvex : ¬ ConvexOn ℝ univ f := by
  rintro ⟨_, hc⟩
  have h := @hc 0 (mem_univ _) 1 (mem_univ _) (1/2) (1/2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [smul_eq_mul, f, p, g, q] at h

lemma q_bounds (x : ℝ) : 0 ≤ q x ∧ q x ≤ 1 := by
  unfold q
  refine ⟨inv_nonneg.mpr (den_pos x).le, ?_⟩
  rw [← one_div]
  apply (div_le_iff₀ (den_pos x)).2
  nlinarith [sq_nonneg x]

lemma abs_q (x : ℝ) : |q x| ≤ 1 := by
  rw [abs_of_nonneg (q_bounds x).1]
  exact (q_bounds x).2

lemma abs_r (x : ℝ) : |r x| ≤ 1 := by
  unfold r q
  rw [← div_eq_mul_inv, abs_div, abs_of_pos (den_pos x)]
  apply (div_le_iff₀ (den_pos x)).2
  nlinarith [sq_nonneg (|x| - 1/2), sq_abs x]

lemma abs_g (x : ℝ) : |g x| ≤ 1 := by
  obtain ⟨hl, hu⟩ := q_bounds x
  unfold g
  rw [abs_of_nonneg (by linarith)]
  linarith

lemma prod_bound {s t S T : ℝ} (hs : |s| ≤ S) (ht : |t| ≤ T) : |s*t| ≤ S*T := by
  rw [abs_mul]
  exact mul_le_mul hs ht (abs_nonneg _) ((abs_nonneg _).trans hs)

lemma diff_bound {s t S T : ℝ} (hs : |s| ≤ S) (ht : |t| ≤ T) : |s-t| ≤ S+T := by
  have h := abs_add_le s (-t)
  rw [← sub_eq_add_neg, abs_neg] at h
  exact h.trans (add_le_add hs ht)

lemma abs_v (x : ℝ) : |v x| ≤ 2 := by
  have h := prod_bound (prod_bound (show |(2:ℝ)| ≤ 2 by norm_num) (abs_r x)) (abs_q x)
  simpa [v] using h

lemma abs_w (x : ℝ) : |w x| ≤ 10 := by
  have hr : |r x^2| ≤ 1 := by simpa [pow_two] using prod_bound (abs_r x) (abs_r x)
  have h2 : |(2:ℝ)| ≤ 2 := by norm_num
  have h := diff_bound (prod_bound (prod_bound h2 (diff_bound (abs_q x) (prod_bound h2 hr))) (abs_q x))
    (prod_bound (prod_bound h2 (abs_r x)) (abs_v x))
  norm_num at h
  exact h

lemma abs_a (x : ℝ) : |a (g x)| ≤ 45 := by
  have hg : |g x^2| ≤ 1 := by simpa [pow_two] using prod_bound (abs_g x) (abs_g x)
  have h := diff_bound (prod_bound (show |(24:ℝ)| ≤ 24 by norm_num) hg)
    (prod_bound (show |(18:ℝ)| ≤ 18 by norm_num) (abs_g x))
  have hh := (abs_add_le (24*g x^2 - 18*g x) 3).trans
    (add_le_add h (show |(3:ℝ)| ≤ 3 by norm_num))
  norm_num at hh
  exact hh

lemma d_bound (x : ℝ) : ‖d x‖ ≤ 90 := by
  rw [Real.norm_eq_abs, d, abs_mul]
  have h := prod_bound (abs_a x) (abs_v x)
  norm_num at h
  exact h

lemma e_bound (x : ℝ) : ‖e x‖ ≤ 1000 := by
  rw [Real.norm_eq_abs, e]
  have h1 := diff_bound (prod_bound (show |(48:ℝ)| ≤ 48 by norm_num) (abs_g x))
    (show |(18:ℝ)| ≤ 18 by norm_num)
  have h2 : |v x^2| ≤ 4 := by
    have h := prod_bound (abs_v x) (abs_v x)
    norm_num [pow_two] at h ⊢
    exact h
  refine (abs_add_le _ _).trans ((add_le_add (prod_bound h1 h2) (prod_bound (abs_a x) (abs_w x))).trans ?_)
  norm_num

end OMA.Mo315834

open OMA.Mo315834 in
theorem OMA.solution : type_of% @OMA.S_mo_315834.main := by
  have hd : deriv f = d := funext fun x => (f_der x).deriv
  have he : deriv d = e := funext fun x => (d_der x).deriv
  have hdd : Differentiable ℝ d := fun x => (d_der x).differentiableAt
  refine ⟨f, fun x => (f_der x).differentiableAt, hd ▸ hdd, f_notconvex, f_global, ?_, ?_, ?_⟩
  · exact ⟨1, -1, by norm_num, by norm_num, by norm_num,
      f_local 1 (by norm_num [g, q]), f_local (-1) (by norm_num [g, q])⟩
  · exact ⟨90, by rw [hd]; exact d_bound⟩
  · refine ⟨1000, ?_⟩
    rw [hd]
    apply lipschitzWith_of_nnnorm_deriv_le hdd
    intro x
    rw [he]
    exact_mod_cast e_bound x
