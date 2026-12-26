import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

-- Step mo-364543.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction mo-364543.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1
-- Credit: @remuonageru

open Finset OMA.S_mo_364543
open scoped RealInnerProductSpace

/-- The terms on the upper side of the cut cancel in pairs. -/
private lemma cut_sum (S : Finset E) (F : E → E → ℝ) (p : E → Prop)
    [DecidablePred p] [DecidablePred (fun x => ¬ p x)]
    (h : ∀ y ∈ S, ∑ x ∈ S, F x y = 0) (ha : ∀ x y, F x y = -F y x) :
    ∑ x ∈ S.filter p, ∑ y ∈ S.filter (fun z => ¬ p z), F x y = 0 := by
  let T := S.filter fun z => ¬ p z
  have cancel : (∑ x ∈ T, ∑ y ∈ T, F x y) = -(∑ x ∈ T, ∑ y ∈ T, F x y) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => ha x y
  have total : (∑ x ∈ S, ∑ y ∈ T, F x y) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun y hy => h y (mem_filter.mp hy).1
  have split := sum_filter_add_sum_filter_not S p (fun x => ∑ y ∈ T, F x y)
  change (∑ x ∈ S.filter p, ∑ y ∈ T, F x y) = 0
  change (∑ x ∈ S.filter p, ∑ y ∈ T, F x y) + (∑ x ∈ T, ∑ y ∈ T, F x y) = _ at split
  linarith

private lemma dir_length {a b : E} (h : a ≠ b) : ‖direction a b‖ = 1 := by
  have hb : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm)
  rw [direction, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hb]

theorem OMA.solution : OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H1 := by
  classical
  intro S w hs hw hb u hu v hv t hlow hhigh
  let d := direction u v
  let p (x : E) := ⟪d, x⟫ < t
  let A := S.filter p
  let B := S.filter fun x => t ≤ ⟪d, x⟫
  let C := A ×ˢ B
  let F (x y : E) := w x y * ⟪d, direction x y⟫
  change ⟪d, u⟫ < t at hlow
  change t ≤ ⟪d, v⟫ at hhigh
  change w u v ≤ ((C.filter fun e => w e.1 e.2 < 0).card : ℝ)
  have hd : ‖d‖ = 1 := dir_length (fun e => (lt_of_lt_of_le hlow hhigh).ne (congrArg _ e))
  have bal (y) (hy : y ∈ S) : ∑ x ∈ S, F x y = 0 := by
    have h : ∑ x ∈ S, w x y • direction x y = 0 := hb y hy
    have a := congrArg (fun z : E => ⟪d, z⟫) h
    simpa only [inner_sum, real_inner_smul_right, inner_zero_right] using a
  have anti (x y) : F x y = -F y x := by
    have rev : direction x y = -direction y x := by
      unfold direction
      rw [← neg_sub y x, norm_neg, smul_neg, neg_neg]
    unfold F
    rw [hs x y, rev, inner_neg_right, mul_neg]
  have zero : ∑ e ∈ C, F e.1 e.2 = 0 := by
    have eq : B = S.filter (fun x => ¬ p x) := by simp [B, p, not_lt]
    unfold C
    rw [sum_product, eq]
    exact cut_sum S F p bal anti
  -- Each negative edge costs at most one. Adding this cost makes every term nonnegative.
  let cost (e : E × E) : ℝ := if w e.1 e.2 < 0 then 1 else 0
  have pos (e : E × E) (he : e ∈ C) : 0 ≤ F e.1 e.2 + cost e := by
    obtain ⟨hx, hy⟩ := mem_product.mp he
    have hlt : ⟪d, e.1⟫ < ⟪d, e.2⟫ := lt_of_lt_of_le (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have hne : e.1 ≠ e.2 := fun h => hlt.ne (congrArg _ h)
    have upper := norm_inner_le_norm (𝕜 := ℝ) d (direction e.1 e.2)
    rw [hd, dir_length hne, one_mul, Real.norm_eq_abs] at upper
    have lo : 0 ≤ ⟪d, direction e.1 e.2⟫ := by
      rw [direction, real_inner_smul_right, inner_sub_right]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hlt.le)
    unfold F cost
    split
    · have bound := mul_le_mul_of_nonneg_right (hw e.1 e.2) lo
      linarith only [bound, (abs_le.mp upper).2]
    · exact add_nonneg (mul_nonneg (by linarith) lo) le_rfl
  have hmem : (u, v) ∈ C :=
    mem_product.mpr ⟨mem_filter.mpr ⟨hu, hlow⟩, mem_filter.mpr ⟨hv, hhigh⟩⟩
  have h := single_le_sum pos hmem
  have self : F u v = w u v := by
    change w u v * ⟪d, d⟫ = _
    rw [real_inner_self_eq_norm_sq, hd, one_pow, mul_one]
  have nonneg : 0 ≤ cost (u,v) := by unfold cost; split <;> norm_num
  rw [sum_add_distrib, zero, zero_add] at h
  change F u v + cost (u,v) ≤ _ at h
  rw [self] at h
  unfold cost at h
  rw [sum_boole] at h
  exact le_trans (le_add_of_nonneg_right nonneg) h
