import OMAStatements.S_wp_eden_s_conjecture_nonempty
import Mathlib

open OMA.S_wp_eden_s_conjecture_nonempty
open Filter Metric Topology
open scoped BigOperators Matrix

-- ============================================================================
-- Section 0: Small helpers for Lean v4.33.1
-- ============================================================================

private noncomputable def vec5 (a b c d e : ℝ) : E 5 :=
  WithLp.toLp 2 ![a, b, c, d, e]

@[simp] private lemma vec5_0 (a b c d e : ℝ) : vec5 a b c d e 0 = a := rfl
@[simp] private lemma vec5_1 (a b c d e : ℝ) : vec5 a b c d e 1 = b := rfl
@[simp] private lemma vec5_2 (a b c d e : ℝ) : vec5 a b c d e 2 = c := rfl
@[simp] private lemma vec5_3 (a b c d e : ℝ) : vec5 a b c d e 3 = d := rfl
@[simp] private lemma vec5_4 (a b c d e : ℝ) : vec5 a b c d e 4 = e := rfl

private lemma hasDerivAt_of_left_right {f : ℝ → ℝ} {a L : ℝ}
    (hl : HasDerivWithinAt f L (Set.Iic a) a)
    (hr : HasDerivWithinAt f L (Set.Ici a) a) :
    HasDerivAt f L a := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := a)]
  exact hl.union hr

private lemma norm_sq_E5 (x : E 5) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma abs_coord_le_norm (x : E 5) (j : Fin 5) : |x j| ≤ ‖x‖ := by
  have hsq : x j ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_E5]
    fin_cases j <;> dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)]
  nlinarith [sq_abs (x j), abs_nonneg (x j), norm_nonneg x]

private lemma exists_perm_of_map_univ_eq {n : ℕ} {f g : Fin n → ℝ}
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, f (σ i) = g i := by
  have hcard : ∀ v : ℝ,
      Fintype.card {i : Fin n // f i = v} = Fintype.card {i : Fin n // g i = v} := by
    intro v
    have hc := congrArg (Multiset.count v) h
    have hcnt : ∀ k : Fin n → ℝ,
        Multiset.count v (Multiset.map k Finset.univ.val) =
          Fintype.card {i : Fin n // k i = v} := fun k => by
      rw [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def, Fintype.card_subtype]
      congr 1; ext i; simp [eq_comm]
    rw [hcnt f, hcnt g] at hc
    exact hc
  let ef : (v : ℝ) → {i : Fin n // g i = v} ≃ {i : Fin n // f i = v} :=
    fun v => Fintype.equivOfCardEq (hcard v).symm
  let e : Fin n ≃ Fin n :=
    (Equiv.sigmaFiberEquiv g).symm.trans ((Equiv.sigmaCongrRight ef).trans (Equiv.sigmaFiberEquiv f))
  refine ⟨e, fun i => ?_⟩
  exact (ef (g i) ⟨i, rfl⟩).2

-- ============================================================================
-- Section 1: Elementary C¹ radial profile hRad and 5D vector field F
-- ============================================================================

private noncomputable def g (r : ℝ) : ℝ :=
  if r ≤ 2 * Real.pi then -Real.sin r else 2 * Real.pi - r

private noncomputable def hRad (u : ℝ) : ℝ :=
  if u < 0 then -1 + u / 6
  else if u = 0 then -1
  else if u ≤ (2 * Real.pi) ^ 2 then -Real.sin (Real.sqrt u) / Real.sqrt u
  else (2 * Real.pi - Real.sqrt u) / Real.sqrt u

private noncomputable def hRad' (u : ℝ) : ℝ :=
  if u ≤ 0 then (1 : ℝ) / 6
  else if u ≤ (2 * Real.pi) ^ 2 then
    (Real.sin (Real.sqrt u) - Real.sqrt u * Real.cos (Real.sqrt u)) / (2 * u * Real.sqrt u)
  else -Real.pi / (u * Real.sqrt u)

private lemma sin_taylor_bounds {r : ℝ} (hr : 0 ≤ r) :
    r - r ^ 3 / 6 ≤ Real.sin r ∧ Real.sin r ≤ r - r ^ 3 / 6 + r ^ 5 / 120 := by
  have hcos_lb : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    let p : ℝ → ℝ := fun s => Real.cos s - 1 + s ^ 2 / 2
    have hp_d : ∀ s : ℝ, HasDerivAt p (s - Real.sin s) s := fun s =>
      (((Real.hasDerivAt_cos s).sub_const 1).add ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by ring)
    have hm : MonotoneOn p (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hp_d s).continuousAt.continuousWithinAt)
        (fun s _ => (hp_d s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Ici] at hs
          rw [(hp_d s).deriv]
          linarith [Real.sin_le (le_of_lt hs)])
    have := hm (Set.mem_Ici.mpr le_rfl) ht ht
    simp [p] at this
    linarith
  have hsin_lb : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := by
    intro t ht
    let q : ℝ → ℝ := fun s => Real.sin s - s + s ^ 3 / 6
    have hq_d : ∀ s : ℝ, HasDerivAt q (Real.cos s - 1 + s ^ 2 / 2) s := fun s =>
      (((Real.hasDerivAt_sin s).sub (hasDerivAt_id s)).add ((hasDerivAt_pow 3 s).div_const 6)).congr_deriv (by ring)
    have hm : MonotoneOn q (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hq_d s).continuousAt.continuousWithinAt)
        (fun s _ => (hq_d s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Ici] at hs
          rw [(hq_d s).deriv]
          linarith [hcos_lb s (le_of_lt hs)])
    have := hm (Set.mem_Ici.mpr le_rfl) ht ht
    simp [q] at this
    linarith
  refine ⟨hsin_lb r hr, ?_⟩
  have hcos_ub : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    intro t ht
    let p : ℝ → ℝ := fun s => 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s
    have hp_d : ∀ s : ℝ, HasDerivAt p (Real.sin s - s + s ^ 3 / 6) s := fun s =>
      ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring)
    have hm : MonotoneOn p (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hp_d s).continuousAt.continuousWithinAt)
        (fun s _ => (hp_d s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Ici] at hs
          rw [(hp_d s).deriv]
          linarith [hsin_lb s (le_of_lt hs)])
    have := hm (Set.mem_Ici.mpr le_rfl) ht ht
    simp [p] at this
    linarith
  let q : ℝ → ℝ := fun s => s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s
  have hq_d : ∀ s : ℝ, HasDerivAt q (1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s) s := fun s =>
    ((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
      ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)).congr_deriv (by ring)
  have hm : MonotoneOn q (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hq_d s).continuousAt.continuousWithinAt)
      (fun s _ => (hq_d s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Ici] at hs
        rw [(hq_d s).deriv]
        linarith [hcos_ub s (le_of_lt hs)])
  have := hm (Set.mem_Ici.mpr le_rfl) hr hr
  simp [q] at this
  linarith

private lemma sin_sub_mul_cos_bounds {r : ℝ} (hr : 0 ≤ r) :
    r ^ 3 / 3 - r ^ 5 / 30 ≤ Real.sin r - r * Real.cos r ∧
    Real.sin r - r * Real.cos r ≤ r ^ 3 / 3 := by
  constructor
  · let f : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x - x ^ 3 / 3 + x ^ 5 / 30
    have hf_d : ∀ x : ℝ, HasDerivAt f (x * Real.sin x - x ^ 2 + x ^ 4 / 6) x := fun x =>
      ((((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))).sub
        ((hasDerivAt_pow 3 x).div_const 3)).add ((hasDerivAt_pow 5 x).div_const 30)).congr_deriv (by dsimp; ring)
    have hm : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hf_d x).continuousAt.continuousWithinAt)
        (fun x _ => (hf_d x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Ici] at hx
          rw [(hf_d x).deriv]
          have hx0 : 0 < x := Set.mem_Ioi.mp hx
          have := (sin_taylor_bounds (le_of_lt hx0)).1
          nlinarith)
    have := hm (Set.mem_Ici.mpr le_rfl) hr hr
    simp [f] at this
    linarith
  · let f : ℝ → ℝ := fun x => x ^ 3 / 3 - (Real.sin x - x * Real.cos x)
    have hf_d : ∀ x : ℝ, HasDerivAt f (x ^ 2 - x * Real.sin x) x := fun x =>
      (((hasDerivAt_pow 3 x).div_const 3).sub
        ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)))).congr_deriv (by dsimp; ring)
    have hm : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hf_d x).continuousAt.continuousWithinAt)
        (fun x _ => (hf_d x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Ici] at hx
          rw [(hf_d x).deriv]
          have hx0 : 0 < x := Set.mem_Ioi.mp hx
          have := Real.sin_le (le_of_lt hx0)
          nlinarith)
    have := hm (Set.mem_Ici.mpr le_rfl) hr hr
    simp [f] at this
    linarith

private lemma hRad'_eq_zero : hRad' 0 = 1 / 6 := by simp [hRad']

private lemma hRad'_eq_sq : hRad' ((2 * Real.pi) ^ 2) = -1 / (8 * Real.pi ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < (2 * Real.pi) ^ 2 := by positivity
  simp only [hRad', not_le.mpr hpos, ↓reduceIte, le_rfl,
    Real.sqrt_sq (by linarith : 0 ≤ 2 * Real.pi), Real.sin_two_pi, Real.cos_two_pi]
  field_simp [ne_of_gt hpi]
  ring

private lemma continuous_hRad' : Continuous hRad' := by
  rw [continuous_iff_continuousAt]
  intro u
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < (2 * Real.pi) ^ 2 := by positivity
  by_cases h1 : u < 0
  · have hc0 : ContinuousAt (fun _ : ℝ => (1 : ℝ) / 6) u := continuousAt_const
    refine hc0.congr ?_
    filter_upwards [isOpen_Iio.mem_nhds h1] with v hv
    have hv' : v ≤ 0 := le_of_lt (Set.mem_Iio.mp hv)
    simp [hRad', hv']
  · by_cases h2 : u = 0
    · subst h2
      rw [continuousAt_iff_continuous_left'_right']
      constructor
      · have hc0 : ContinuousWithinAt (fun _ : ℝ => (1 : ℝ) / 6) (Set.Iio 0) 0 := continuousWithinAt_const
        refine hc0.congr (fun v hv => ?_) (by simp [hRad'])
        simp [hRad', le_of_lt (Set.mem_Iio.mp hv)]
      · rw [ContinuousWithinAt, hRad'_eq_zero, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        refine ⟨min ((2 * Real.pi) ^ 2) (60 * ε), lt_min hsq (by positivity), fun v hv hdist => ?_⟩
        simp only [Set.mem_Ioi] at hv
        rw [Real.dist_eq, sub_zero, abs_of_pos hv] at hdist
        have hv_le : v ≤ (2 * Real.pi) ^ 2 := le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _))
        have hv_sm : v < 60 * ε := lt_of_lt_of_le hdist (min_le_right _ _)
        have hr_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
        have hr_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt (le_of_lt hv)
        have hval : hRad' v = (Real.sin (Real.sqrt v) - Real.sqrt v * Real.cos (Real.sqrt v)) /
            (2 * Real.sqrt v ^ 3) := by
          simp only [hRad', not_le.mpr hv, ↓reduceIte, hv_le]
          rw [show Real.sqrt v ^ 3 = v * Real.sqrt v by
            calc Real.sqrt v ^ 3 = Real.sqrt v ^ 2 * Real.sqrt v := by ring
            _ = v * Real.sqrt v := by rw [hr_sq]]
          ring
        rw [Real.dist_eq, hval]
        have ⟨hlb, hub⟩ := sin_sub_mul_cos_bounds (le_of_lt hr_pos)
        have hden : 0 < 2 * Real.sqrt v ^ 3 := by positivity
        have hup : (Real.sin (Real.sqrt v) - Real.sqrt v * Real.cos (Real.sqrt v)) /
            (2 * Real.sqrt v ^ 3) ≤ 1 / 6 := by
          rw [div_le_iff₀ hden]; linarith
        have hlo : 1 / 6 - v / 60 ≤
            (Real.sin (Real.sqrt v) - Real.sqrt v * Real.cos (Real.sqrt v)) /
            (2 * Real.sqrt v ^ 3) := by
          rw [le_div_iff₀ hden]
          have : Real.sqrt v ^ 5 = v * Real.sqrt v ^ 3 := by calc Real.sqrt v ^ 5 = Real.sqrt v ^ 2 * Real.sqrt v ^ 3 := by ring
            _ = v * Real.sqrt v ^ 3 := by rw [hr_sq]
          nlinarith
        rw [abs_lt]; constructor <;> linarith
    · have hpos : 0 < u := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      by_cases h3 : u < (2 * Real.pi) ^ 2
      · have hc : ContinuousAt
            (fun v => (Real.sin (Real.sqrt v) - Real.sqrt v * Real.cos (Real.sqrt v)) /
              (2 * v * Real.sqrt v)) u := by
          refine ContinuousAt.div ?_ ?_ (by positivity)
          · exact (Real.continuous_sin.comp Real.continuous_sqrt).continuousAt.sub
              (Real.continuous_sqrt.continuousAt.mul (Real.continuous_cos.comp Real.continuous_sqrt).continuousAt)
          · exact (continuous_const.mul continuous_id).continuousAt.mul Real.continuous_sqrt.continuousAt
        refine hc.congr ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hpos, h3⟩] with v hv
        simp [hRad', not_le.mpr hv.1, le_of_lt hv.2]
      · by_cases h4 : u = (2 * Real.pi) ^ 2
        · subst h4
          rw [continuousAt_iff_continuous_left'_right']
          constructor
          · have hden_pos : 2 * (2 * Real.pi) ^ 2 * Real.sqrt ((2 * Real.pi) ^ 2) ≠ 0 := by
              rw [Real.sqrt_sq (by linarith : 0 ≤ 2 * Real.pi)]; positivity
            have hc : ContinuousWithinAt
                (fun v => (Real.sin (Real.sqrt v) - Real.sqrt v * Real.cos (Real.sqrt v)) /
                  (2 * v * Real.sqrt v)) (Set.Iio ((2 * Real.pi) ^ 2)) ((2 * Real.pi) ^ 2) := by
              refine (ContinuousAt.div (f := fun v : ℝ => Real.sin (Real.sqrt v) - Real.sqrt v * Real.cos (Real.sqrt v)) (g := fun v : ℝ => 2 * v * Real.sqrt v) ?_ ?_ hden_pos).continuousWithinAt
              · exact (Real.continuous_sin.comp Real.continuous_sqrt).continuousAt.sub
                  (Real.continuous_sqrt.continuousAt.mul (Real.continuous_cos.comp Real.continuous_sqrt).continuousAt)
              · exact (continuous_const.mul continuous_id).continuousAt.mul Real.continuous_sqrt.continuousAt
            refine hc.congr_of_eventuallyEq ?_ (by simp [hRad', not_le.mpr hsq])
            filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hsq), self_mem_nhdsWithin] with v hv1 hv2
            have hv2' : v ≤ (2 * Real.pi) ^ 2 := le_of_lt (Set.mem_Iio.mp hv2)
            simp [hRad', not_le.mpr (Set.mem_Ioi.mp hv1), hv2']
          · have hden_pos : (2 * Real.pi) ^ 2 * Real.sqrt ((2 * Real.pi) ^ 2) ≠ 0 := by
              rw [Real.sqrt_sq (by linarith : 0 ≤ 2 * Real.pi)]; positivity
            have hc : ContinuousWithinAt
                (fun v => -Real.pi / (v * Real.sqrt v)) (Set.Ioi ((2 * Real.pi) ^ 2)) ((2 * Real.pi) ^ 2) :=
              (ContinuousAt.div continuousAt_const
                (continuous_id.continuousAt.mul Real.continuous_sqrt.continuousAt) hden_pos).continuousWithinAt
            have hval_sq : -Real.pi / ((2 * Real.pi) ^ 2 * Real.sqrt ((2 * Real.pi) ^ 2)) =
                hRad' ((2 * Real.pi) ^ 2) := by
              rw [hRad'_eq_sq, Real.sqrt_sq (by linarith : 0 ≤ 2 * Real.pi)]
              field_simp [ne_of_gt hpi]; ring
            rw [ContinuousWithinAt, ← hval_sq]
            refine hc.tendsto.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with v hv
            have hgt : (2 * Real.pi) ^ 2 < v := Set.mem_Ioi.mp hv
            simp [hRad', not_le.mpr (lt_trans hsq hgt), not_le.mpr hgt]
        · have hgt : (2 * Real.pi) ^ 2 < u := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
          have hu_pos : 0 < u := lt_trans hsq hgt
          have hc : ContinuousAt (fun v => -Real.pi / (v * Real.sqrt v)) u :=
            ContinuousAt.div continuousAt_const
              (continuous_id.continuousAt.mul Real.continuous_sqrt.continuousAt)
              (ne_of_gt (mul_pos hu_pos (Real.sqrt_pos.mpr hu_pos)))
          refine hc.congr ?_
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with v hv
          have hv' : (2 * Real.pi) ^ 2 < v := Set.mem_Ioi.mp hv
          simp [hRad', not_le.mpr (lt_trans hsq hv'), not_le.mpr hv']

private lemma hasDerivAt_hRad (u : ℝ) : HasDerivAt hRad (hRad' u) u := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < (2 * Real.pi) ^ 2 := by positivity
  by_cases h1 : u < 0
  · have hd : HasDerivAt (fun v => -1 + v / 6) (1 / 6) u :=
      ((hasDerivAt_const u (-1 : ℝ)).add ((hasDerivAt_id u).div_const 6)).congr_deriv (by ring)
    rw [show hRad' u = 1 / 6 by simp [hRad', le_of_lt h1]]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds h1] with v hv
    simp [hRad, Set.mem_Iio.mp hv]
  · by_cases h2 : u = 0
    · subst h2
      rw [hRad'_eq_zero]
      refine hasDerivAt_of_left_right ?_ ?_
      · have hd : HasDerivWithinAt (fun v : ℝ => -1 + v / 6) ((1 : ℝ) / 6) (Set.Iic 0) 0 :=
          (((hasDerivAt_const (0 : ℝ) (-1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).div_const (6 : ℝ))).congr_deriv
            (by norm_num)).hasDerivWithinAt
        refine hd.congr (fun v hv => ?_) (by simp [hRad])
        by_cases hlt : v < 0
        · simp [hRad, hlt]
        · have hv0 : v = 0 := le_antisymm hv (not_lt.mp hlt)
          subst hv0; simp [hRad]
      · rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        refine ⟨min ((2 * Real.pi) ^ 2) (120 * ε), lt_min hsq (by positivity), fun v hv hdist => ?_⟩
        have hv_pos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv.2)
        rw [Real.dist_eq, sub_zero, abs_of_pos hv_pos] at hdist
        have hv_le : v ≤ (2 * Real.pi) ^ 2 := le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _))
        have hv_sm : v < 120 * ε := lt_of_lt_of_le hdist (min_le_right _ _)
        have hr_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
        have hr_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt (le_of_lt hv_pos)
        have hslope : slope hRad 0 v = (Real.sqrt v - Real.sin (Real.sqrt v)) / Real.sqrt v ^ 3 := by
          simp only [slope_def_field, hRad, not_lt.mpr (le_of_lt hv_pos), ne_of_gt hv_pos, ↓reduceIte,
            hv_le, sub_zero, sub_neg_eq_add, show ¬(0 : ℝ) < 0 from lt_irrefl 0]
          rw [show v = Real.sqrt v ^ 2 from hr_sq.symm, Real.sqrt_sq (le_of_lt hr_pos)]
          field_simp [ne_of_gt hr_pos]
          ring
        rw [Real.dist_eq, hslope]
        have ⟨hlb, hub⟩ := sin_taylor_bounds (le_of_lt hr_pos)
        have hden : 0 < Real.sqrt v ^ 3 := by positivity
        have hup : (Real.sqrt v - Real.sin (Real.sqrt v)) / Real.sqrt v ^ 3 ≤ 1 / 6 := by
          rw [div_le_iff₀ hden]; linarith
        have hlo : 1 / 6 - v / 120 ≤ (Real.sqrt v - Real.sin (Real.sqrt v)) / Real.sqrt v ^ 3 := by
          rw [le_div_iff₀ hden]
          have : Real.sqrt v ^ 5 = v * Real.sqrt v ^ 3 := by calc Real.sqrt v ^ 5 = Real.sqrt v ^ 2 * Real.sqrt v ^ 3 := by ring
            _ = v * Real.sqrt v ^ 3 := by rw [hr_sq]
          nlinarith
        rw [abs_lt]; constructor <;> linarith
    · have hpos : 0 < u := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      by_cases h3 : u < (2 * Real.pi) ^ 2
      · have hr_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hpos
        have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt (ne_of_gt hpos)
        have h1' := ((Real.hasDerivAt_sin (Real.sqrt u)).comp u hs).neg
        have hd : HasDerivAt (fun v => -Real.sin (Real.sqrt v) / Real.sqrt v)
            ((Real.sin (Real.sqrt u) - Real.sqrt u * Real.cos (Real.sqrt u)) / (2 * u * Real.sqrt u)) u :=
          (h1'.div hs (ne_of_gt hr_pos)).congr_deriv (by
            have hsq' : Real.sqrt u ^ 2 = u := Real.sq_sqrt (le_of_lt hpos)
            dsimp only [Function.comp_apply, Pi.neg_apply]
            field_simp [ne_of_gt hr_pos, ne_of_gt hpos]
            rw [hsq']; ring)
        rw [show hRad' u = (Real.sin (Real.sqrt u) - Real.sqrt u * Real.cos (Real.sqrt u)) / (2 * u * Real.sqrt u)
          by simp [hRad', not_le.mpr hpos, le_of_lt h3]]
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hpos, h3⟩] with v hv
        simp [hRad, not_lt.mpr (le_of_lt hv.1), ne_of_gt hv.1, le_of_lt hv.2]
      · by_cases h4 : u = (2 * Real.pi) ^ 2
        · subst h4
          rw [hRad'_eq_sq]
          have hr_sq : Real.sqrt ((2 * Real.pi) ^ 2) = 2 * Real.pi := Real.sqrt_sq (by linarith)
          have hs : HasDerivAt Real.sqrt (1 / (2 * (2 * Real.pi))) ((2 * Real.pi) ^ 2) :=
            (Real.hasDerivAt_sqrt (ne_of_gt hsq)).congr_deriv (by rw [hr_sq])
          refine hasDerivAt_of_left_right ?_ ?_
          · have h1' := ((Real.hasDerivAt_sin (Real.sqrt ((2 * Real.pi) ^ 2))).comp _ hs).neg
            have hd : HasDerivAt (fun v => -Real.sin (Real.sqrt v) / Real.sqrt v)
                (-1 / (8 * Real.pi ^ 2)) ((2 * Real.pi) ^ 2) :=
              (h1'.div hs (by rw [hr_sq]; positivity)).congr_deriv (by
                dsimp only [Function.comp_apply, Pi.neg_apply]
                rw [hr_sq, Real.sin_two_pi, Real.cos_two_pi]
                field_simp [ne_of_gt hpi]; ring)
            refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_
              (by simp [hRad, not_lt.mpr (le_of_lt hsq), ne_of_gt hsq])
            filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hsq), self_mem_nhdsWithin] with v hv1 hv2
            have hv2' : v ≤ (2 * Real.pi) ^ 2 := Set.mem_Iic.mp hv2
            simp [hRad, not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hv1)), ne_of_gt (Set.mem_Ioi.mp hv1), hv2']
          · have h1' := (hasDerivAt_const ((2 * Real.pi) ^ 2) (2 * Real.pi)).sub hs
            have hd : HasDerivAt (fun v => (2 * Real.pi - Real.sqrt v) / Real.sqrt v)
                (-1 / (8 * Real.pi ^ 2)) ((2 * Real.pi) ^ 2) :=
              (h1'.div hs (by rw [hr_sq]; positivity)).congr_deriv (by
                dsimp only [Pi.sub_apply]
                rw [hr_sq]
                field_simp [ne_of_gt hpi]; ring)
            refine hd.hasDerivWithinAt.congr (fun v hv => ?_)
              (by simp [hRad, not_lt.mpr (le_of_lt hsq), ne_of_gt hsq, hr_sq, Real.sin_two_pi])
            by_cases heq : v = (2 * Real.pi) ^ 2
            · subst heq
              simp [hRad, not_lt.mpr (le_of_lt hsq), ne_of_gt hsq, hr_sq, Real.sin_two_pi]
            · have hgt : (2 * Real.pi) ^ 2 < v := lt_of_le_of_ne hv (Ne.symm heq)
              simp [hRad, not_lt.mpr (le_of_lt (lt_trans hsq hgt)), ne_of_gt (lt_trans hsq hgt), not_le.mpr hgt]
        · have hgt : (2 * Real.pi) ^ 2 < u := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
          have hr_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hpos
          have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt (ne_of_gt hpos)
          have h1' := (hasDerivAt_const u (2 * Real.pi)).sub hs
          have hd : HasDerivAt (fun v => (2 * Real.pi - Real.sqrt v) / Real.sqrt v)
              (-Real.pi / (u * Real.sqrt u)) u :=
            (h1'.div hs (ne_of_gt hr_pos)).congr_deriv (by
              dsimp only [Pi.sub_apply]
              have hsq' : Real.sqrt u ^ 2 = u := Real.sq_sqrt (le_of_lt hpos)
              field_simp [ne_of_gt hr_pos, ne_of_gt hpos]
              rw [hsq']; ring)
          rw [show hRad' u = -Real.pi / (u * Real.sqrt u) by simp [hRad', not_le.mpr hpos, not_le.mpr hgt]]
          refine hd.congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with v hv
          have hv' : (2 * Real.pi) ^ 2 < v := Set.mem_Ioi.mp hv
          simp [hRad, not_lt.mpr (le_of_lt (lt_trans hsq hv')), ne_of_gt (lt_trans hsq hv'), not_le.mpr hv']

private lemma contDiff_hRad : ContDiff ℝ 1 hRad := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u => (hasDerivAt_hRad u).differentiableAt, ?_⟩
  rw [show deriv hRad = hRad' from funext fun u => (hasDerivAt_hRad u).deriv]
  exact continuous_hRad'

private noncomputable def F (x : E 5) : E 5 :=
  vec5
    (hRad (x 0 ^ 2 + x 1 ^ 2) * x 0 - x 1)
    (hRad (x 0 ^ 2 + x 1 ^ 2) * x 1 + x 0)
    (hRad (x 2 ^ 2 + x 3 ^ 2) * x 2 - Real.sqrt 2 * x 3)
    (hRad (x 2 ^ 2 + x 3 ^ 2) * x 3 + Real.sqrt 2 * x 2)
    (-4 * x 4)

private lemma contDiff_F : ContDiff ℝ 1 F := by
  have hc : ∀ j : Fin 5, ContDiff ℝ 1 (fun x : E 5 => x j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hu1 : ContDiff ℝ 1 (fun x : E 5 => hRad (x 0 ^ 2 + x 1 ^ 2)) :=
    contDiff_hRad.comp (((hc 0).pow 2).add ((hc 1).pow 2))
  have hu2 : ContDiff ℝ 1 (fun x : E 5 => hRad (x 2 ^ 2 + x 3 ^ 2)) :=
    contDiff_hRad.comp (((hc 2).pow 2).add ((hc 3).pow 2))
  have hpi : ContDiff ℝ 1 (fun x : E 5 => (F x).ofLp) := contDiff_pi.mpr fun i => by
    fin_cases i
    · exact (hu1.mul (hc 0)).sub (hc 1)
    · exact (hu1.mul (hc 1)).add (hc 0)
    · exact (hu2.mul (hc 2)).sub (contDiff_const.mul (hc 3))
    · exact (hu2.mul (hc 3)).add (contDiff_const.mul (hc 2))
    · exact contDiff_const.mul (hc 4)
  exact (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearMap.contDiff.comp hpi

-- ============================================================================
-- Section 2: Explicit global flow phi and nonempty global attractor K
-- ============================================================================

private noncomputable def psi (t r : ℝ) : ℝ :=
  if r ≤ 0 then 0
  else if r < Real.pi then 2 * Real.arctan (Real.exp (-t) * Real.tan (r / 2))
  else if r = Real.pi then Real.pi
  else if r < 2 * Real.pi then
    2 * Real.pi - 2 * Real.arctan (Real.exp (-t) * Real.tan ((2 * Real.pi - r) / 2))
  else 2 * Real.pi + (r - 2 * Real.pi) * Real.exp (-t)

private noncomputable def scale (t r : ℝ) : ℝ :=
  if r ≤ 0 then Real.exp (-t) else psi t r / r

private noncomputable def phi (t : ℝ) (x : E 5) : E 5 :=
  let r1 := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  let r2 := Real.sqrt (x 2 ^ 2 + x 3 ^ 2)
  let s1 := scale t r1
  let s2 := scale t r2
  let c1 := Real.cos t
  let sn1 := Real.sin t
  let c2 := Real.cos (Real.sqrt 2 * t)
  let sn2 := Real.sin (Real.sqrt 2 * t)
  vec5
    (s1 * (c1 * x 0 - sn1 * x 1))
    (s1 * (sn1 * x 0 + c1 * x 1))
    (s2 * (c2 * x 2 - sn2 * x 3))
    (s2 * (sn2 * x 2 + c2 * x 3))
    (Real.exp (-4 * t) * x 4)

private lemma psi_zero {r : ℝ} (hr : 0 ≤ r) : psi 0 r = r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold psi
  split_ifs with h1 h2 h3 h4
  · linarith
  · have hpos : 0 < r := not_le.mp h1
    rw [neg_zero, Real.exp_zero, one_mul, Real.arctan_tan (by linarith) (by linarith)]; ring
  · exact h3.symm
  · have hgt : Real.pi < r := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3)
    rw [neg_zero, Real.exp_zero, one_mul, Real.arctan_tan (by linarith) (by linarith)]; ring
  · rw [neg_zero, Real.exp_zero, mul_one]; ring

private lemma psi_range_lt_pi {t r : ℝ} (hr0 : 0 < r) (hr1 : r < Real.pi) :
    0 < psi t r ∧ psi t r < Real.pi := by
  have htan : 0 < Real.tan (r / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hu : 0 < Real.exp (-t) * Real.tan (r / 2) := by positivity
  simp only [psi, not_le.mpr hr0, ↓reduceIte, hr1]
  exact ⟨by linarith [Real.arctan_pos.mpr hu],
    by linarith [Real.arctan_lt_pi_div_two (Real.exp (-t) * Real.tan (r / 2))]⟩

private lemma psi_range_gt_pi {t r : ℝ} (hr1 : Real.pi < r) (hr2 : r < 2 * Real.pi) :
    Real.pi < psi t r ∧ psi t r < 2 * Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr0 : 0 < r := by linarith
  have htan : 0 < Real.tan ((2 * Real.pi - r) / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hu : 0 < Real.exp (-t) * Real.tan ((2 * Real.pi - r) / 2) := by positivity
  simp only [psi, not_le.mpr hr0, ↓reduceIte, not_lt.mpr (le_of_lt hr1), ne_of_gt hr1, hr2]
  exact ⟨by linarith [Real.arctan_lt_pi_div_two (Real.exp (-t) * Real.tan ((2 * Real.pi - r) / 2))],
    by linarith [Real.arctan_pos.mpr hu]⟩

private lemma psi_nonneg {t r : ℝ} : 0 ≤ psi t r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases h1 : r ≤ 0
  · simp [psi, h1]
  · have hr0 : 0 < r := not_le.mp h1
    by_cases h2 : r < Real.pi
    · exact le_of_lt (psi_range_lt_pi hr0 h2).1
    · by_cases h3 : r = Real.pi
      · simp [psi, not_le.mpr hpi, h3, le_of_lt hpi]
      · have hgt : Real.pi < r := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3)
        by_cases h4 : r < 2 * Real.pi
        · linarith [(psi_range_gt_pi (t := t) hgt h4).1]
        · simp only [psi, h1, h2, h3, h4, ↓reduceIte]
          linarith [mul_nonneg (by linarith : 0 ≤ r - 2 * Real.pi) (le_of_lt (Real.exp_pos (-t)))]

private lemma psi_pos {t r : ℝ} (hr : 0 < r) : 0 < psi t r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases h2 : r < Real.pi
  · exact (psi_range_lt_pi hr h2).1
  · by_cases h3 : r = Real.pi
    · subst h3; simp [psi, not_le.mpr hr, hpi]
    · have hgt : Real.pi < r := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3)
      by_cases h4 : r < 2 * Real.pi
      · linarith [(psi_range_gt_pi (t := t) hgt h4).1]
      · simp only [psi, not_le.mpr hr, h2, h3, h4, ↓reduceIte]
        linarith [mul_nonneg (by linarith : 0 ≤ r - 2 * Real.pi) (le_of_lt (Real.exp_pos (-t)))]

private lemma psi_le_2pi_iff {t r : ℝ} : psi t r ≤ 2 * Real.pi ↔ r ≤ 2 * Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases h1 : r ≤ 0
  · simp [psi, h1]; exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · have hr0 : 0 < r := not_le.mp h1
    by_cases h2 : r < Real.pi
    · exact ⟨fun _ => by linarith, fun _ => by linarith [(psi_range_lt_pi (t := t) hr0 h2).2]⟩
    · by_cases h3 : r = Real.pi
      · subst h3; simp [psi, not_le.mpr hpi]
      · have hgt : Real.pi < r := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3)
        by_cases h4 : r < 2 * Real.pi
        · exact ⟨fun _ => le_of_lt h4, fun _ => le_of_lt (psi_range_gt_pi (t := t) hgt h4).2⟩
        · have hge : 2 * Real.pi ≤ r := not_lt.mp h4
          simp only [psi, h1, h2, h3, h4, ↓reduceIte]
          constructor
          · intro h; nlinarith [Real.exp_pos (-t)]
          · intro h; have : r = 2 * Real.pi := le_antisymm h hge; rw [this]; simp

private lemma psi_fixed_iff {t r : ℝ} (ht : 0 < t) (hr0 : 0 ≤ r) (hr2 : r ≤ 2 * Real.pi) :
    psi t r = r ↔ r = 0 ∨ r = Real.pi ∨ r = 2 * Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  constructor
  · intro hfix
    by_cases h0 : r = 0
    · exact Or.inl h0
    · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
      by_cases hlt : r < Real.pi
      · exfalso
        have htan : 0 < Real.tan (r / 2) :=
          Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
        have hsm : Real.exp (-t) * Real.tan (r / 2) < Real.tan (r / 2) := by nlinarith
        have harc : Real.arctan (Real.exp (-t) * Real.tan (r / 2)) < r / 2 := by
          calc Real.arctan (Real.exp (-t) * Real.tan (r / 2))
              < Real.arctan (Real.tan (r / 2)) := Real.arctan_strictMono hsm
          _ = r / 2 := Real.arctan_tan (by linarith) (by linarith)
        simp only [psi, not_le.mpr hrpos, hlt, ↓reduceIte] at hfix
        linarith
      · by_cases heq : r = Real.pi
        · exact Or.inr (Or.inl heq)
        · have hgt : Real.pi < r := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          by_cases hlt2 : r < 2 * Real.pi
          · exfalso
            have htan : 0 < Real.tan ((2 * Real.pi - r) / 2) :=
              Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
            have hsm : Real.exp (-t) * Real.tan ((2 * Real.pi - r) / 2) <
                Real.tan ((2 * Real.pi - r) / 2) := by nlinarith
            have harc : Real.arctan (Real.exp (-t) * Real.tan ((2 * Real.pi - r) / 2)) <
                (2 * Real.pi - r) / 2 := by
              calc Real.arctan (Real.exp (-t) * Real.tan ((2 * Real.pi - r) / 2))
                  < Real.arctan (Real.tan ((2 * Real.pi - r) / 2)) := Real.arctan_strictMono hsm
              _ = (2 * Real.pi - r) / 2 := Real.arctan_tan (by linarith) (by linarith)
            simp only [psi, not_le.mpr hrpos, hlt, heq, hlt2, ↓reduceIte] at hfix
            linarith
          · exact Or.inr (Or.inr (le_antisymm hr2 (not_lt.mp hlt2)))
  · rintro (rfl | rfl | rfl)
    · simp [psi]
    · simp [psi, not_le.mpr hpi]
    · simp [psi, not_le.mpr (by linarith : 0 < 2 * Real.pi),
        not_lt.mpr (by linarith : Real.pi ≤ 2 * Real.pi),
        ne_of_gt (by linarith : Real.pi < 2 * Real.pi)]

private lemma psi_add (s t r : ℝ) : psi (s + t) r = psi s (psi t r) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases h1 : r ≤ 0
  · simp [psi, h1]
  · have hr0 : 0 < r := not_le.mp h1
    by_cases h2 : r < Real.pi
    · have ⟨hp0, hp1⟩ := psi_range_lt_pi (t := t) hr0 h2
      have hpr : psi t r = 2 * Real.arctan (Real.exp (-t) * Real.tan (r / 2)) := by
        simp [psi, h1, h2]
      rw [hpr] at hp0 hp1
      simp only [psi, h1, h2, not_le.mpr hp0, hp1, ↓reduceIte]
      have htan_eq : Real.tan (2 * Real.arctan (Real.exp (-t) * Real.tan (r / 2)) / 2) =
          Real.exp (-t) * Real.tan (r / 2) := by
        rw [show 2 * Real.arctan (Real.exp (-t) * Real.tan (r / 2)) / 2 =
          Real.arctan (Real.exp (-t) * Real.tan (r / 2)) by ring, Real.tan_arctan]
      rw [htan_eq, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    · by_cases h3 : r = Real.pi
      · subst h3; simp [psi, not_le.mpr hpi]
      · have hgt : Real.pi < r := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3)
        by_cases h4 : r < 2 * Real.pi
        · have ⟨hp1, hp2⟩ := psi_range_gt_pi (t := t) hgt h4
          have hp0 : 0 < psi t r := by linarith
          have hpr : psi t r = 2 * Real.pi - 2 * Real.arctan (Real.exp (-t) * Real.tan ((2 * Real.pi - r) / 2)) := by
            simp [psi, h1, h2, h3, h4]
          rw [hpr] at hp0 hp1 hp2
          simp only [psi, h1, h2, h3, h4, not_le.mpr hp0, not_lt.mpr (le_of_lt hp1), ne_of_gt hp1, hp2, ↓reduceIte]
          have hsub : 2 * Real.pi - (2 * Real.pi - 2 * Real.arctan (Real.exp (-t) * Real.tan ((2 * Real.pi - r) / 2))) =
              2 * Real.arctan (Real.exp (-t) * Real.tan ((2 * Real.pi - r) / 2)) := by ring
          rw [hsub, show 2 * Real.arctan (Real.exp (-t) * Real.tan ((2 * Real.pi - r) / 2)) / 2 =
            Real.arctan (Real.exp (-t) * Real.tan ((2 * Real.pi - r) / 2)) by ring,
            Real.tan_arctan, ← mul_assoc, ← Real.exp_add]
          congr 3; ring
        · have hge : 2 * Real.pi ≤ r := not_lt.mp h4
          have hpr : psi t r = 2 * Real.pi + (r - 2 * Real.pi) * Real.exp (-t) := by
            simp [psi, h1, h2, h3, h4]
          have hp_ge : 2 * Real.pi ≤ 2 * Real.pi + (r - 2 * Real.pi) * Real.exp (-t) := by
            linarith [mul_nonneg (by linarith : 0 ≤ r - 2 * Real.pi) (le_of_lt (Real.exp_pos (-t)))]
          simp only [psi, h1, h2, h3, h4, not_le.mpr (by linarith : 0 < 2 * Real.pi + (r - 2 * Real.pi) * Real.exp (-t)),
            not_lt.mpr (by linarith : Real.pi ≤ 2 * Real.pi + (r - 2 * Real.pi) * Real.exp (-t)),
            ne_of_gt (by linarith : Real.pi < 2 * Real.pi + (r - 2 * Real.pi) * Real.exp (-t)),
            not_lt.mpr hp_ge, ↓reduceIte]
          have hexp : Real.exp (-(s + t)) = Real.exp (-t) * Real.exp (-s) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring

private lemma phi_coord_norm_sq (t a b ω : ℝ) :
    let r := Real.sqrt (a ^ 2 + b ^ 2)
    let s := scale t r
    (s * (Real.cos (ω * t) * a - Real.sin (ω * t) * b)) ^ 2 +
    (s * (Real.sin (ω * t) * a + Real.cos (ω * t) * b)) ^ 2 = psi t r ^ 2 := by
  intro r s
  have hcs : Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hsq_eq : (Real.cos (ω * t) * a - Real.sin (ω * t) * b) ^ 2 +
      (Real.sin (ω * t) * a + Real.cos (ω * t) * b) ^ 2 = a ^ 2 + b ^ 2 := by nlinarith
  calc
    (s * (Real.cos (ω * t) * a - Real.sin (ω * t) * b)) ^ 2 +
        (s * (Real.sin (ω * t) * a + Real.cos (ω * t) * b)) ^ 2
        = s ^ 2 * ((Real.cos (ω * t) * a - Real.sin (ω * t) * b) ^ 2 +
            (Real.sin (ω * t) * a + Real.cos (ω * t) * b) ^ 2) := by ring
    _ = s ^ 2 * (a ^ 2 + b ^ 2) := by rw [hsq_eq]
    _ = (s * r) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    _ = psi t r ^ 2 := by
        congr 1
        by_cases hr : r = 0
        · simp [s, scale, hr, psi]
        · have hpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
          simp [s, scale, not_le.mpr hpos, ne_of_gt hpos]

private lemma phi_zero (x : E 5) : phi 0 x = x := by
  have hs : ∀ r : ℝ, 0 ≤ r → scale 0 r = 1 := fun r hr => by
    by_cases hr0 : r = 0
    · subst hr0; simp [scale]
    · have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      simp [scale, not_le.mpr hp, psi_zero hr, ne_of_gt hp]
  ext i
  fin_cases i <;> simp [phi, hs _ (Real.sqrt_nonneg _)]

private lemma phi_add (s t : ℝ) (x : E 5) : phi (s + t) x = phi s (phi t x) := by
  have hsqrt_pair : ∀ (a b ω : ℝ),
      Real.sqrt ((scale t (Real.sqrt (a ^ 2 + b ^ 2)) * (Real.cos (ω * t) * a - Real.sin (ω * t) * b)) ^ 2 +
                 (scale t (Real.sqrt (a ^ 2 + b ^ 2)) * (Real.sin (ω * t) * a + Real.cos (ω * t) * b)) ^ 2) =
      psi t (Real.sqrt (a ^ 2 + b ^ 2)) := fun a b ω => by
    rw [phi_coord_norm_sq t a b ω, Real.sqrt_sq psi_nonneg]
  have hscale_add : ∀ r : ℝ, 0 ≤ r → scale s (psi t r) * scale t r = scale (s + t) r := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; simp only [scale, psi, le_rfl, ↓reduceIte, ← Real.exp_add]; congr 1; ring
    · have hpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hp : 0 < psi t r := psi_pos hpos
      simp only [scale, not_le.mpr hp, not_le.mpr hpos, ↓reduceIte]
      rw [psi_add]; field_simp [ne_of_gt hp, ne_of_gt hpos]
  ext i
  fin_cases i
  · dsimp [phi]
    rw [show Real.sqrt ((scale t (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) * (Real.cos t * x 0 - Real.sin t * x 1)) ^ 2 +
        (scale t (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) * (Real.sin t * x 0 + Real.cos t * x 1)) ^ 2) =
        psi t (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) from by simpa [one_mul] using hsqrt_pair (x 0) (x 1) 1]
    rw [Real.cos_add, Real.sin_add, ← hscale_add _ (Real.sqrt_nonneg _)]; ring
  · dsimp [phi]
    rw [show Real.sqrt ((scale t (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) * (Real.cos t * x 0 - Real.sin t * x 1)) ^ 2 +
        (scale t (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) * (Real.sin t * x 0 + Real.cos t * x 1)) ^ 2) =
        psi t (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) from by simpa [one_mul] using hsqrt_pair (x 0) (x 1) 1]
    rw [Real.cos_add, Real.sin_add, ← hscale_add _ (Real.sqrt_nonneg _)]; ring
  · dsimp [phi]
    rw [hsqrt_pair (x 2) (x 3) (Real.sqrt 2),
      show Real.sqrt 2 * (s + t) = Real.sqrt 2 * s + Real.sqrt 2 * t by ring,
      Real.cos_add, Real.sin_add, ← hscale_add _ (Real.sqrt_nonneg _)]; ring
  · dsimp [phi]
    rw [hsqrt_pair (x 2) (x 3) (Real.sqrt 2),
      show Real.sqrt 2 * (s + t) = Real.sqrt 2 * s + Real.sqrt 2 * t by ring,
      Real.cos_add, Real.sin_add, ← hscale_add _ (Real.sqrt_nonneg _)]; ring
  · dsimp [phi]
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma sin_two_arctan (u : ℝ) : Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [ne_of_gt hpos]
  rw [hsq]

private lemma hasDerivAt_psi (t r : ℝ) (hr : 0 ≤ r) :
    HasDerivAt (fun s => psi s r) (g (psi t r)) t := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases h1 : r ≤ 0
  · have hr0 : r = 0 := le_antisymm h1 hr
    subst hr0
    simp only [psi, le_rfl, ↓reduceIte, g, show (0 : ℝ) ≤ 2 * Real.pi by linarith, Real.sin_zero, neg_zero]
    exact hasDerivAt_const t 0
  · have hr0 : 0 < r := not_le.mp h1
    by_cases h2 : r < Real.pi
    · let u : ℝ → ℝ := fun s => Real.exp (-s) * Real.tan (r / 2)
      have hu_d : HasDerivAt u (-u t) t :=
        (((hasDerivAt_id t).neg.exp).mul_const (Real.tan (r / 2))).congr_deriv (by simp [u])
      have hd : HasDerivAt (fun s => 2 * Real.arctan (u s)) (-2 * u t / (1 + u t ^ 2)) t :=
        ((hu_d.arctan).const_mul 2).congr_deriv (by ring)
      have hg_eq : g (psi t r) = -2 * u t / (1 + u t ^ 2) := by
        have hlt2 : 2 * Real.arctan (u t) ≤ 2 * Real.pi := by linarith [Real.arctan_lt_pi_div_two (u t)]
        simp only [g, psi, h1, h2, ↓reduceIte, show 2 * Real.arctan (Real.exp (-t) * Real.tan (r / 2)) ≤ 2 * Real.pi from hlt2]
        change -Real.sin (2 * Real.arctan (u t)) = _
        rw [sin_two_arctan]; ring
      rw [hg_eq]
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [psi, h1, h2, u])
    · by_cases h3 : r = Real.pi
      · subst h3
        rw [show (fun s => psi s Real.pi) = fun _ => Real.pi from funext fun s => by simp [psi, not_le.mpr hpi],
          show g (psi t Real.pi) = 0 by simp [psi, g, not_le.mpr hpi, show Real.pi ≤ 2 * Real.pi by linarith]]
        exact hasDerivAt_const t Real.pi
      · have hgt : Real.pi < r := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3)
        by_cases h4 : r < 2 * Real.pi
        · let u : ℝ → ℝ := fun s => Real.exp (-s) * Real.tan ((2 * Real.pi - r) / 2)
          have htan : 0 < Real.tan ((2 * Real.pi - r) / 2) :=
            Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
          have hu_d : HasDerivAt u (-u t) t :=
            (((hasDerivAt_id t).neg.exp).mul_const (Real.tan ((2 * Real.pi - r) / 2))).congr_deriv (by simp [u])
          have hd : HasDerivAt (fun s => 2 * Real.pi - 2 * Real.arctan (u s))
              (2 * u t / (1 + u t ^ 2)) t :=
            ((hasDerivAt_const t (2 * Real.pi)).sub ((hu_d.arctan).const_mul 2)).congr_deriv (by ring)
          have hg_eq : g (psi t r) = 2 * u t / (1 + u t ^ 2) := by
            have hle2 : 2 * Real.pi - 2 * Real.arctan (u t) ≤ 2 * Real.pi := by
              linarith [Real.arctan_pos.mpr (by positivity : 0 < u t)]
            simp only [g, psi, h1, h2, h3, h4, ↓reduceIte]
            rw [if_pos hle2]
            have hsin : Real.sin (2 * Real.pi - 2 * Real.arctan (u t)) = -Real.sin (2 * Real.arctan (u t)) := by
              rw [show 2 * Real.pi - 2 * Real.arctan (u t) = -(2 * Real.arctan (u t)) + 2 * Real.pi by ring,
                Real.sin_add_two_pi, Real.sin_neg]
            change -Real.sin (2 * Real.pi - 2 * Real.arctan (u t)) = _
            rw [hsin, sin_two_arctan]; ring
          rw [hg_eq]
          exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [psi, h1, h2, h3, h4, u])
        · have hge : 2 * Real.pi ≤ r := not_lt.mp h4
          have hd : HasDerivAt (fun s => 2 * Real.pi + (r - 2 * Real.pi) * Real.exp (-s))
              (-(r - 2 * Real.pi) * Real.exp (-t)) t :=
            ((hasDerivAt_const t (2 * Real.pi)).add
              (((hasDerivAt_id t).neg.exp).const_mul (r - 2 * Real.pi))).congr_deriv (by dsimp; ring)
          have hg_eq : g (psi t r) = -(r - 2 * Real.pi) * Real.exp (-t) := by
            simp only [g, psi, h1, h2, h3, h4, ↓reduceIte]
            split_ifs with hle
            · have : r = 2 * Real.pi := by nlinarith [Real.exp_pos (-t)]
              subst this; simp
            · ring
          rw [hg_eq]
          exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [psi, h1, h2, h3, h4])

private lemma hRad_sq_eq_g_div {r : ℝ} (hr : 0 < r) : hRad (r ^ 2) = g r / r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu : 0 < r ^ 2 := by positivity
  simp only [hRad, not_lt.mpr (le_of_lt hu), ne_of_gt hu, ↓reduceIte, Real.sqrt_sq (le_of_lt hr), g]
  split_ifs with h1 h2
  · rfl
  · exfalso; exact h2 (by nlinarith)
  · exfalso; exact h1 (by nlinarith)
  · rfl

private lemma hasDerivAt_phi (t : ℝ) (x : E 5) :
    HasDerivAt (fun s => phi s x) (F (phi t x)) t := by
  have hpair : ∀ (a b ω : ℝ),
      let r := Real.sqrt (a ^ 2 + b ^ 2)
      HasDerivAt (fun s => scale s r * (Real.cos (ω * s) * a - Real.sin (ω * s) * b))
        (hRad (psi t r ^ 2) * (scale t r * (Real.cos (ω * t) * a - Real.sin (ω * t) * b)) -
          ω * (scale t r * (Real.sin (ω * t) * a + Real.cos (ω * t) * b))) t ∧
      HasDerivAt (fun s => scale s r * (Real.sin (ω * s) * a + Real.cos (ω * s) * b))
        (hRad (psi t r ^ 2) * (scale t r * (Real.sin (ω * t) * a + Real.cos (ω * t) * b)) +
          ω * (scale t r * (Real.cos (ω * t) * a - Real.sin (ω * t) * b))) t := by
    intro a b ω r
    by_cases hr : r = 0
    · have ha : a = 0 := by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2)]
      have hb : b = 0 := by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2)]
      subst ha hb; simp [hasDerivAt_const]
    · have hpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
      have hp : 0 < psi t r := psi_pos hpos
      have hs_d : HasDerivAt (fun s => scale s r) (g (psi t r) / r) t :=
        ((hasDerivAt_psi t r (le_of_lt hpos)).div_const r).congr_of_eventuallyEq
          (Eventually.of_forall fun s => by simp [scale, not_le.mpr hpos])
      have hc_d : HasDerivAt (fun s => Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t :=
        ((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).congr_deriv (by ring)
      have hsn_d : HasDerivAt (fun s => Real.sin (ω * s)) (ω * Real.cos (ω * t)) t :=
        ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).congr_deriv (by ring)
      have hg_eq : g (psi t r) / r = hRad (psi t r ^ 2) * scale t r := by
        rw [hRad_sq_eq_g_div hp]; simp only [scale, not_le.mpr hpos, ↓reduceIte]
        field_simp [ne_of_gt hp, ne_of_gt hpos]
      exact ⟨(hs_d.mul ((hc_d.mul_const a).sub (hsn_d.mul_const b))).congr_deriv (by dsimp; rw [hg_eq]; ring),
             (hs_d.mul ((hsn_d.mul_const a).add (hc_d.mul_const b))).congr_deriv (by dsimp; rw [hg_eq]; ring)⟩
  have hpiLp : HasDerivAt (fun s => (phi s x).ofLp) (F (phi t x)).ofLp t := by
    rw [hasDerivAt_pi]
    intro i
    have hp1 := hpair (x 0) (x 1) 1
    have hp2 := hpair (x 2) (x 3) (Real.sqrt 2)
    fin_cases i
    · have h0 := phi_coord_norm_sq t (x 0) (x 1) 1; simp only [one_mul] at h0
      simpa [phi, F, h0, one_mul] using hp1.1
    · have h0 := phi_coord_norm_sq t (x 0) (x 1) 1; simp only [one_mul] at h0
      simpa [phi, F, h0, one_mul] using hp1.2
    · simpa [phi, F, phi_coord_norm_sq t (x 2) (x 3) (Real.sqrt 2)] using hp2.1
    · simpa [phi, F, phi_coord_norm_sq t (x 2) (x 3) (Real.sqrt 2)] using hp2.2
    · exact ((((hasDerivAt_id t).const_mul (-4 : ℝ)).exp).mul_const (x 4)).congr_deriv
        (by dsimp [phi, F]; ring)
  exact (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpiLp

private def K : Set (E 5) :=
  {x | x 0 ^ 2 + x 1 ^ 2 ≤ (2 * Real.pi) ^ 2 ∧ x 2 ^ 2 + x 3 ^ 2 ≤ (2 * Real.pi) ^ 2 ∧ x 4 = 0}

private lemma isGlobalAttractor_K : IsGlobalAttractor phi K := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne : K.Nonempty := ⟨0, by simp [K]; positivity⟩
  have hclosed : IsClosed K := by
    have hc : ∀ j : Fin 5, Continuous (fun x : E 5 => x j) := fun j => (EuclideanSpace.proj j).continuous
    exact (isClosed_le (((hc 0).pow 2).add ((hc 1).pow 2)) continuous_const).inter
      ((isClosed_le (((hc 2).pow 2).add ((hc 3).pow 2)) continuous_const).inter
        (isClosed_eq (hc 4) continuous_const))
  have hbdd : Bornology.IsBounded K := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨4 * Real.pi, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : ‖x‖ ^ 2 ≤ (4 * Real.pi) ^ 2 := by rw [norm_sq_E5, hx.2.2]; nlinarith [hx.1, hx.2.1]
    nlinarith [norm_nonneg x]
  have hmem_iff : ∀ (t : ℝ) (x : E 5), phi t x ∈ K ↔ x ∈ K := by
    intro t x
    have h1 : (phi t x) 0 ^ 2 + (phi t x) 1 ^ 2 = psi t (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) ^ 2 := by
      have h := phi_coord_norm_sq t (x 0) (x 1) 1; simp only [one_mul] at h; exact h
    have h2 : (phi t x) 2 ^ 2 + (phi t x) 3 ^ 2 = psi t (Real.sqrt (x 2 ^ 2 + x 3 ^ 2)) ^ 2 := by
      exact phi_coord_norm_sq t (x 2) (x 3) (Real.sqrt 2)
    have hsq_iff : ∀ u : ℝ, 0 ≤ u →
        (psi t (Real.sqrt u) ^ 2 ≤ (2 * Real.pi) ^ 2 ↔ u ≤ (2 * Real.pi) ^ 2) := fun u hu => by
      have h1' : psi t (Real.sqrt u) ^ 2 ≤ (2 * Real.pi) ^ 2 ↔ psi t (Real.sqrt u) ≤ 2 * Real.pi :=
        ⟨fun h => by nlinarith [psi_nonneg (t := t) (r := Real.sqrt u)],
         fun h => by nlinarith [psi_nonneg (t := t) (r := Real.sqrt u)]⟩
      have h2' : Real.sqrt u ≤ 2 * Real.pi ↔ u ≤ (2 * Real.pi) ^ 2 :=
        ⟨fun h => by nlinarith [Real.sq_sqrt hu, Real.sqrt_nonneg u],
         fun h => by nlinarith [Real.sq_sqrt hu, Real.sqrt_nonneg u]⟩
      rw [h1', psi_le_2pi_iff, h2']
    simp only [K, Set.mem_ofPred_eq, h1, h2, hsq_iff _ (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2), hsq_iff _ (by positivity : 0 ≤ x 2 ^ 2 + x 3 ^ 2)]
    have h5 : (phi t x) 4 = 0 ↔ x 4 = 0 := by simp [phi]
    rw [h5]
  have hinv : ∀ t : ℝ, 0 ≤ t → phi t '' K = K := fun t _ => by
    ext y
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact (hmem_iff t x).mpr hx,
           fun hy => ⟨phi (-t) y, (hmem_iff (-t) y).mpr hy, by rw [← phi_add, add_neg_cancel, phi_zero]⟩⟩
  have hattr : ∀ B : Set (E 5), Bornology.IsBounded B → ∀ ε : ℝ, 0 < ε →
      ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ y ∈ B, infDist (phi t y) K < ε := by
    intro B hB ε hε
    obtain ⟨R0, hR0⟩ := hB.subset_closedBall 0
    let R := max R0 1
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right R0 1)
    obtain ⟨T0, hT0⟩ := exists_nat_gt (2 * R / ε)
    refine ⟨max 0 (T0 : ℝ), fun t ht y hy => ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
    have hy_norm : ‖y‖ ≤ R := le_trans (by simpa [dist_zero_right] using hR0 hy) (le_max_left _ _)
    let y' := phi t y
    let r1 := Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)
    let r2 := Real.sqrt (y' 2 ^ 2 + y' 3 ^ 2)
    let p1 := if r1 ≤ 2 * Real.pi then (1 : ℝ) else 2 * Real.pi / r1
    let p2 := if r2 ≤ 2 * Real.pi then (1 : ℝ) else 2 * Real.pi / r2
    let z : E 5 := vec5 (p1 * y' 0) (p1 * y' 1) (p2 * y' 2) (p2 * y' 3) 0
    have hp_bd : ∀ a b : ℝ,
        let r := Real.sqrt (a ^ 2 + b ^ 2)
        let p := if r ≤ 2 * Real.pi then (1 : ℝ) else 2 * Real.pi / r
        (p * a) ^ 2 + (p * b) ^ 2 ≤ (2 * Real.pi) ^ 2 := by
      intro a b r p
      by_cases hle : r ≤ 2 * Real.pi
      · simp only [p, hle, ↓reduceIte, one_mul]
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2), Real.sqrt_nonneg (a ^ 2 + b ^ 2)]
      · have hgt : 2 * Real.pi < r := not_le.mp hle
        have hr_pos : 0 < r := by linarith
        simp only [p, hle, ↓reduceIte]
        refine le_of_eq ?_
        calc (2 * Real.pi / r * a) ^ 2 + (2 * Real.pi / r * b) ^ 2
            = (2 * Real.pi / r) ^ 2 * (a ^ 2 + b ^ 2) := by ring
          _ = (2 * Real.pi / r) ^ 2 * r ^ 2 := by rw [Real.sq_sqrt (by positivity)]
          _ = (2 * Real.pi) ^ 2 := by field_simp [ne_of_gt hr_pos]
    have hzK : z ∈ K := ⟨hp_bd (y' 0) (y' 1), hp_bd (y' 2) (y' 3), rfl⟩
    have hdist_r : ∀ r : ℝ, r ≤ R → psi t r - 2 * Real.pi ≤ R * Real.exp (-t) := fun r hr => by
      by_cases hle : r ≤ 2 * Real.pi
      · linarith [(psi_le_2pi_iff (t := t)).mpr hle, mul_nonneg (le_of_lt hR_pos) (le_of_lt (Real.exp_pos (-t)))]
      · have hgt : 2 * Real.pi < r := not_le.mp hle
        have hpsi : psi t r = 2 * Real.pi + (r - 2 * Real.pi) * Real.exp (-t) := by
          simp [psi, not_le.mpr (by linarith : 0 < r), not_lt.mpr (by linarith : Real.pi ≤ r),
            ne_of_gt (by linarith : Real.pi < r), not_lt.mpr (le_of_lt hgt)]
        rw [hpsi]
        have hmul : (r - 2 * Real.pi) * Real.exp (-t) ≤ R * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos (-t)))
        linarith
    have hpair_diff : ∀ (a b : ℝ),
        let r := Real.sqrt (a ^ 2 + b ^ 2)
        let p := if r ≤ 2 * Real.pi then (1 : ℝ) else 2 * Real.pi / r
        r - 2 * Real.pi ≤ R * Real.exp (-t) →
        (a - p * a) ^ 2 + (b - p * b) ^ 2 ≤ (R * Real.exp (-t)) ^ 2 := by
      intro a b r p hle_r
      by_cases hle : r ≤ 2 * Real.pi
      · simp [p, hle]; positivity
      · have hgt : 2 * Real.pi < r := not_le.mp hle
        have hr_pos : 0 < r := by linarith
        simp only [p, hle, ↓reduceIte]
        have heq : (a - 2 * Real.pi / r * a) ^ 2 + (b - 2 * Real.pi / r * b) ^ 2 =
            (r - 2 * Real.pi) ^ 2 := by
          calc (a - 2 * Real.pi / r * a) ^ 2 + (b - 2 * Real.pi / r * b) ^ 2
              = (1 - 2 * Real.pi / r) ^ 2 * (a ^ 2 + b ^ 2) := by ring
            _ = (1 - 2 * Real.pi / r) ^ 2 * r ^ 2 := by rw [Real.sq_sqrt (by positivity)]
            _ = (r - 2 * Real.pi) ^ 2 := by field_simp [ne_of_gt hr_pos]
        rw [heq]; nlinarith
    have hr1_le : r1 - 2 * Real.pi ≤ R * Real.exp (-t) := by
      have hsq1 : r1 = psi t (Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) := by
        dsimp [r1, y', phi]
        have := phi_coord_norm_sq t (y 0) (y 1) 1
        simp only [one_mul] at this; rw [this, Real.sqrt_sq psi_nonneg]
      rw [hsq1]; refine hdist_r _ ?_
      have hle : y 0 ^ 2 + y 1 ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [norm_sq_E5]; nlinarith [sq_nonneg (y 2), sq_nonneg (y 3), sq_nonneg (y 4)]
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ y 0 ^ 2 + y 1 ^ 2),
        Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2), norm_nonneg y]
    have hr2_le : r2 - 2 * Real.pi ≤ R * Real.exp (-t) := by
      have hsq2 : r2 = psi t (Real.sqrt (y 2 ^ 2 + y 3 ^ 2)) := by
        dsimp [r2, y', phi]
        rw [phi_coord_norm_sq t (y 2) (y 3) (Real.sqrt 2), Real.sqrt_sq psi_nonneg]
      rw [hsq2]; refine hdist_r _ ?_
      have hle : y 2 ^ 2 + y 3 ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [norm_sq_E5]; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 4)]
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ y 2 ^ 2 + y 3 ^ 2),
        Real.sqrt_nonneg (y 2 ^ 2 + y 3 ^ 2), norm_nonneg y]
    have hdiff_sq : ‖y' - z‖ ^ 2 ≤ 3 * (R * Real.exp (-t)) ^ 2 := by
      rw [norm_sq_E5]
      simp only [PiLp.sub_apply, z, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, sub_zero]
      have hd1 := hpair_diff (y' 0) (y' 1) hr1_le
      have hd2 := hpair_diff (y' 2) (y' 3) hr2_le
      have hd5 : y' 4 ^ 2 ≤ (R * Real.exp (-t)) ^ 2 := by
        have hy4 : y' 4 = Real.exp (-4 * t) * y 4 := rfl
        rw [hy4]
        have h1 : Real.exp (-4 * t) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
        have h2 : |y 4| ≤ R := le_trans (abs_coord_le_norm y 4) hy_norm
        have : |Real.exp (-4 * t) * y 4| ≤ R * Real.exp (-t) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-4 * t) * |y 4| ≤ Real.exp (-t) * R := mul_le_mul h1 h2 (abs_nonneg _) (le_of_lt (Real.exp_pos _))
            _ = R * Real.exp (-t) := mul_comm _ _
        have hsq_le : |Real.exp (-4 * t) * y 4| ^ 2 ≤ (R * Real.exp (-t)) ^ 2 := by nlinarith [abs_nonneg (Real.exp (-4 * t) * y 4)]
        rwa [sq_abs] at hsq_le
      linarith
    have hsmall : 2 * R * Real.exp (-t) < ε := by
      have ht_gt : 2 * R / ε < t := lt_of_lt_of_le hT0 (le_trans (le_max_right _ _) ht)
      have h1 : 2 * R / ε < Real.exp t := lt_of_lt_of_le ht_gt (by linarith [Real.add_one_le_exp t])
      have h2 : 2 * R < ε * Real.exp t := by linarith [(div_lt_iff₀ hε).mp h1]
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (div_lt_iff₀ (Real.exp_pos t)).mpr h2
    have hdist_lt : dist y' z < ε := by
      rw [dist_eq_norm]
      have hnn : 0 ≤ 2 * R * Real.exp (-t) := by positivity
      have : ‖y' - z‖ ≤ 2 * R * Real.exp (-t) := by nlinarith [norm_nonneg (y' - z)]
      linarith
    exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hzK) hdist_lt
  exact ⟨hne, isCompact_of_isClosed_isBounded hclosed hbdd, hinv, hattr⟩

-- ============================================================================
-- Section 3: Derivatives of psi and phi t at r ∈ {0, pi, 2*pi}
-- ============================================================================

private lemma tendsto_slope_right_of_mvt {f f' : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Ico a b))
    (hder : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hlim : Tendsto f' (𝓝[>] a) (𝓝 L)) :
    Tendsto (fun x => (f x - f a) / (x - a)) (𝓝[>] a) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := hlim ε hε
  refine ⟨min δ (b - a), lt_min hδ (by linarith), fun x hx hxd => ?_⟩
  simp only [Set.mem_Ioi] at hx
  rw [Real.dist_eq, abs_of_pos (by linarith)] at hxd
  have hxb : x < b := by linarith [min_le_right δ (b - a)]
  have hcf : ContinuousOn f (Set.Icc a x) :=
    hcont.mono (fun y hy => ⟨hy.1, lt_of_le_of_lt hy.2 hxb⟩)
  have hdf : ∀ y ∈ Set.Ioo a x, HasDerivAt f (f' y) y :=
    fun y hy => hder y ⟨hy.1, lt_trans hy.2 hxb⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hx hcf hdf
  have hcd : dist c a < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hc.1])]
    linarith [hc.2, min_le_left δ (b - a)]
  rw [← hslope]
  exact hδf hc.1 hcd

private lemma tendsto_slope_left_of_mvt {f f' : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Ioc a b))
    (hder : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hlim : Tendsto f' (𝓝[<] b) (𝓝 L)) :
    Tendsto (fun x => (f x - f b) / (x - b)) (𝓝[<] b) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := hlim ε hε
  refine ⟨min δ (b - a), lt_min hδ (by linarith), fun x hx hxd => ?_⟩
  simp only [Set.mem_Iio] at hx
  rw [Real.dist_eq, abs_of_neg (by linarith)] at hxd
  have hax : a < x := by linarith [min_le_right δ (b - a)]
  have hcf : ContinuousOn f (Set.Icc x b) :=
    hcont.mono (fun y hy => ⟨lt_of_lt_of_le hax hy.1, hy.2⟩)
  have hdf : ∀ y ∈ Set.Ioo x b, HasDerivAt f (f' y) y :=
    fun y hy => hder y ⟨lt_trans hax hy.1, hy.2⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hx hcf hdf
  have hcd : dist c b < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith [hc.2])]
    linarith [hc.1, min_le_left δ (b - a)]
  have hsym : (f x - f b) / (x - b) = (f b - f x) / (b - x) := by
    field_simp [sub_ne_zero.mpr (ne_of_lt hx), sub_ne_zero.mpr (ne_of_gt hx)]; ring
  rw [hsym, ← hslope]
  exact hδf hc.2 hcd

private lemma psi_der_left (t x : ℝ) (hx0 : 0 < x) (hx1 : x < Real.pi) :
    HasDerivAt (psi t)
      (Real.exp (-t) / (Real.cos (x / 2) ^ 2 + Real.exp (-2 * t) * Real.sin (x / 2) ^ 2)) x := by
  have hcos : Real.cos (x / 2) ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have htan_d : HasDerivAt (fun y => Real.tan (y / 2)) (1 / (2 * Real.cos (x / 2) ^ 2)) x :=
    (HasDerivAt.comp x (Real.hasDerivAt_tan hcos) ((hasDerivAt_id x).div_const 2)).congr_deriv (by dsimp; ring)
  have hd : HasDerivAt (fun y => 2 * Real.arctan (Real.exp (-t) * Real.tan (y / 2)))
      (Real.exp (-t) / (Real.cos (x / 2) ^ 2 + Real.exp (-2 * t) * Real.sin (x / 2) ^ 2)) x :=
    (((htan_d.const_mul (Real.exp (-t))).arctan).const_mul 2).congr_deriv (by
      rw [Real.tan_eq_sin_div_cos]
      have h2 : Real.exp (-t) ^ 2 = Real.exp (-(2 * t)) := by rw [sq, ← Real.exp_add]; congr 1; ring
      field_simp [hcos]; rw [← h2]; ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩] with y hy
  simp [psi, not_le.mpr hy.1, hy.2]

private lemma psi_der_right (t x : ℝ) (hx1 : Real.pi < x) (hx2 : x < 2 * Real.pi) :
    HasDerivAt (psi t)
      (Real.exp (-t) / (Real.cos ((2 * Real.pi - x) / 2) ^ 2 +
        Real.exp (-2 * t) * Real.sin ((2 * Real.pi - x) / 2) ^ 2)) x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos : Real.cos ((2 * Real.pi - x) / 2) ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hin : HasDerivAt (fun y => (2 * Real.pi - y) / 2) (-1 / 2) x :=
    (((hasDerivAt_const x (2 * Real.pi)).sub (hasDerivAt_id x)).div_const 2).congr_deriv (by ring)
  have htan_d : HasDerivAt (fun y => Real.tan ((2 * Real.pi - y) / 2))
      (-1 / (2 * Real.cos ((2 * Real.pi - x) / 2) ^ 2)) x :=
    (HasDerivAt.comp x (Real.hasDerivAt_tan hcos) hin).congr_deriv (by ring)
  have hd : HasDerivAt (fun y => 2 * Real.pi - 2 * Real.arctan (Real.exp (-t) * Real.tan ((2 * Real.pi - y) / 2)))
      (Real.exp (-t) / (Real.cos ((2 * Real.pi - x) / 2) ^ 2 +
        Real.exp (-2 * t) * Real.sin ((2 * Real.pi - x) / 2) ^ 2)) x :=
    ((hasDerivAt_const x (2 * Real.pi)).sub (((htan_d.const_mul (Real.exp (-t))).arctan).const_mul 2)).congr_deriv (by
      rw [Real.tan_eq_sin_div_cos]
      have h2 : Real.exp (-t) ^ 2 = Real.exp (-(2 * t)) := by rw [sq, ← Real.exp_add]; congr 1; ring
      field_simp [hcos]; rw [← h2]; ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hx1, hx2⟩] with y hy
  have hy0 : 0 < y := by linarith [hy.1]
  simp [psi, not_le.mpr hy0, not_lt.mpr (le_of_lt hy.1), ne_of_gt hy.1, hy.2]

private lemma psi_cont_Ico_0 (t : ℝ) : ContinuousOn (psi t) (Set.Ico 0 Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    have hci : ContinuousWithinAt (psi t) (Set.Ici 0) 0 := by
      change Tendsto (psi t) (𝓝[≥] 0) (𝓝 (psi t 0))
      rw [show psi t 0 = 0 by simp [psi], ← nhdsGT_sup_nhdsWithin_singleton, tendsto_sup]
      refine ⟨?_, (tendsto_const_nhds (x := (0 : ℝ))).congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [Set.mem_singleton_iff.mp hy]; simp [psi])⟩
      have htend : Tendsto (fun y => 2 * Real.arctan (Real.exp (-t) * Real.tan (y / 2))) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun y => 2 * Real.arctan (Real.exp (-t) * Real.tan (y / 2))) 0 := by
          refine (continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))).continuousAt.comp
            ((Real.continuousAt_tan.mpr (by simp)).comp (continuous_id.div_const 2).continuousAt)
        simpa [Real.tan_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact htend.congr' (by filter_upwards [Ioo_mem_nhdsGT hpi] with y hy; simp [psi, not_le.mpr hy.1, hy.2])
    exact hci.mono (fun y hy => hy.1)
  · exact (psi_der_left t x (lt_of_le_of_ne hx.1 (Ne.symm hx0)) hx.2).continuousAt.continuousWithinAt

private lemma psi_cont_Ioc_pi (t : ℝ) : ContinuousOn (psi t) (Set.Ioc 0 Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  intro x hx
  by_cases hxp : x = Real.pi
  · subst hxp
    have hci : ContinuousWithinAt (psi t) (Set.Iic Real.pi) Real.pi := by
      change Tendsto (psi t) (𝓝[≤] Real.pi) (𝓝 (psi t Real.pi))
      rw [show psi t Real.pi = Real.pi by simp [psi, not_le.mpr hpi], ← nhdsLT_sup_nhdsWithin_singleton, tendsto_sup]
      refine ⟨?_, (tendsto_const_nhds (x := Real.pi)).congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [Set.mem_singleton_iff.mp hy]; simp [psi, not_le.mpr hpi])⟩
      have h1 : Tendsto (fun y => y / 2) (𝓝[<] Real.pi) (𝓝[<] (Real.pi / 2)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_id.div_const 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with y hy; exact Set.mem_Iio.mpr (by linarith [Set.mem_Iio.mp hy]))
      have h2 : Tendsto (fun y => Real.exp (-t) * Real.tan (y / 2)) (𝓝[<] Real.pi) atTop :=
        (Filter.Tendsto.const_mul_atTop (Real.exp_pos (-t)) Real.tendsto_tan_pi_div_two).comp h1
      have h3 : Tendsto (fun y => 2 * Real.arctan (Real.exp (-t) * Real.tan (y / 2))) (𝓝[<] Real.pi) (𝓝 Real.pi) := by
        have h' := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h2).const_mul 2
        rwa [show 2 * (Real.pi / 2) = Real.pi by ring] at h'
      exact h3.congr' (by filter_upwards [Ioo_mem_nhdsLT hpi] with y hy; simp [psi, not_le.mpr hy.1, hy.2])
    exact hci.mono (fun y hy => hy.2)
  · exact (psi_der_left t x hx.1 (lt_of_le_of_ne hx.2 hxp)).continuousAt.continuousWithinAt

private lemma psi_cont_Ico_pi (t : ℝ) : ContinuousOn (psi t) (Set.Ico Real.pi (2 * Real.pi)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  intro x hx
  by_cases hxp : x = Real.pi
  · subst hxp
    have hci : ContinuousWithinAt (psi t) (Set.Ici Real.pi) Real.pi := by
      change Tendsto (psi t) (𝓝[≥] Real.pi) (𝓝 (psi t Real.pi))
      rw [show psi t Real.pi = Real.pi by simp [psi, not_le.mpr hpi], ← nhdsGT_sup_nhdsWithin_singleton, tendsto_sup]
      refine ⟨?_, (tendsto_const_nhds (x := Real.pi)).congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [Set.mem_singleton_iff.mp hy]; simp [psi, not_le.mpr hpi])⟩
      have h1 : Tendsto (fun y => (2 * Real.pi - y) / 2) (𝓝[>] Real.pi) (𝓝[<] (Real.pi / 2)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by have h' : Tendsto (fun y : ℝ => (2 * Real.pi - y) / 2) (𝓝 Real.pi) (𝓝 ((2 * Real.pi - Real.pi) / 2)) :=
                (((continuous_const (y := 2 * Real.pi)).sub continuous_id).div_const 2).continuousAt.tendsto
              rw [show (2 * Real.pi - Real.pi) / 2 = Real.pi / 2 by ring] at h'
              exact h'.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with y hy; exact Set.mem_Iio.mpr (by linarith [Set.mem_Ioi.mp hy]))
      have h2 : Tendsto (fun y => Real.exp (-t) * Real.tan ((2 * Real.pi - y) / 2)) (𝓝[>] Real.pi) atTop :=
        (Filter.Tendsto.const_mul_atTop (Real.exp_pos (-t)) Real.tendsto_tan_pi_div_two).comp h1
      have h3 : Tendsto (fun y => 2 * Real.pi - 2 * Real.arctan (Real.exp (-t) * Real.tan ((2 * Real.pi - y) / 2)))
          (𝓝[>] Real.pi) (𝓝 Real.pi) := by
        have h' := (tendsto_const_nhds (x := 2 * Real.pi)).sub (((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h2).const_mul 2)
        rwa [show 2 * Real.pi - 2 * (Real.pi / 2) = Real.pi by ring] at h'
      exact h3.congr' (by
        filter_upwards [Ioo_mem_nhdsGT (by linarith : Real.pi < 2 * Real.pi)] with y hy
        have hy0 : 0 < y := by linarith [hy.1]
        simp [psi, not_le.mpr hy0, not_lt.mpr (le_of_lt hy.1), ne_of_gt hy.1, hy.2])
    exact hci.mono (fun y hy => hy.1)
  · exact (psi_der_right t x (lt_of_le_of_ne hx.1 (Ne.symm hxp)) hx.2).continuousAt.continuousWithinAt

private lemma psi_cont_Ioc_2pi (t : ℝ) : ContinuousOn (psi t) (Set.Ioc Real.pi (2 * Real.pi)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  intro x hx
  by_cases hx2 : x = 2 * Real.pi
  · subst hx2
    have hval : psi t (2 * Real.pi) = 2 * Real.pi := by
      simp [psi, not_le.mpr (by linarith : 0 < 2 * Real.pi),
        not_lt.mpr (by linarith : Real.pi ≤ 2 * Real.pi),
        ne_of_gt (by linarith : Real.pi < 2 * Real.pi)]
    have hci : ContinuousWithinAt (psi t) (Set.Iic (2 * Real.pi)) (2 * Real.pi) := by
      change Tendsto (psi t) (𝓝[≤] (2 * Real.pi)) (𝓝 (psi t (2 * Real.pi)))
      rw [hval, ← nhdsLT_sup_nhdsWithin_singleton, tendsto_sup]
      refine ⟨?_, (tendsto_const_nhds (x := 2 * Real.pi)).congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [Set.mem_singleton_iff.mp hy]; exact hval.symm)⟩
      have htan : Tendsto (fun y => Real.tan ((2 * Real.pi - y) / 2)) (𝓝[<] (2 * Real.pi)) (𝓝 0) := by
        have hc : ContinuousAt (fun y => Real.tan ((2 * Real.pi - y) / 2)) (2 * Real.pi) :=
          (Real.continuousAt_tan.mpr (by simp)).comp (((continuous_const (y := 2 * Real.pi)).sub continuous_id).div_const 2).continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have h3 : Tendsto (fun y => 2 * Real.pi - 2 * Real.arctan (Real.exp (-t) * Real.tan ((2 * Real.pi - y) / 2)))
          (𝓝[<] (2 * Real.pi)) (𝓝 (2 * Real.pi)) := by
        simpa using (tendsto_const_nhds (x := 2 * Real.pi)).sub
          ((Real.continuous_arctan.continuousAt.tendsto.comp (htan.const_mul (Real.exp (-t)))).const_mul 2)
      exact h3.congr' (by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : Real.pi < 2 * Real.pi)] with y hy
        have hy0 : 0 < y := by linarith [hy.1]
        simp [psi, not_le.mpr hy0, not_lt.mpr (le_of_lt hy.1), ne_of_gt hy.1, hy.2])
    exact hci.mono (fun y hy => hy.2)
  · exact (psi_der_right t x hx.1 (lt_of_le_of_ne hx.2 hx2)).continuousAt.continuousWithinAt

private lemma hasDerivWithinAt_psi_zero (t : ℝ) :
    HasDerivWithinAt (psi t) (Real.exp (-t)) (Set.Ici 0) 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlim : Tendsto
      (fun x => Real.exp (-t) / (Real.cos (x / 2) ^ 2 + Real.exp (-2 * t) * Real.sin (x / 2) ^ 2))
      (𝓝[>] 0) (𝓝 (Real.exp (-t))) := by
    have hc : ContinuousAt
        (fun x => Real.cos (x / 2) ^ 2 + Real.exp (-2 * t) * Real.sin (x / 2) ^ 2) 0 :=
      (((Real.continuous_cos.comp (continuous_id.div_const 2)).pow 2).add
        (continuous_const.mul ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2))).continuousAt
    have hden : Tendsto (fun x => Real.cos (x / 2) ^ 2 + Real.exp (-2 * t) * Real.sin (x / 2) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      have h' := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [show Real.cos (0 / 2) ^ 2 + Real.exp (-2 * t) * Real.sin (0 / 2) ^ 2 = 1 by simp] at h'
    have := (tendsto_const_nhds (x := Real.exp (-t)) (f := 𝓝[>] (0 : ℝ))).div hden one_ne_zero
    rwa [div_one] at this
  have hslope := tendsto_slope_right_of_mvt hpi (psi_cont_Ico_0 t) (fun x hx => psi_der_left t x hx.1 hx.2) hlim
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hset : (Set.Ici (0 : ℝ) \ {0}) = Set.Ioi 0 := by ext x; simp [lt_iff_le_and_ne, ne_comm]
  rw [hset]
  exact hslope.congr (fun x => by simp [slope_def_field])

private lemma hasDerivAt_psi_pi (t : ℝ) : HasDerivAt (psi t) (Real.exp t) Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hval : Real.exp (-t) / Real.exp (-2 * t) = Real.exp t := by rw [← Real.exp_sub]; congr 1; ring
  refine hasDerivAt_of_left_right ?_ ?_
  · have hlim : Tendsto
        (fun x => Real.exp (-t) / (Real.cos (x / 2) ^ 2 + Real.exp (-2 * t) * Real.sin (x / 2) ^ 2))
        (𝓝[<] Real.pi) (𝓝 (Real.exp t)) := by
      have hc : ContinuousAt
          (fun x => Real.cos (x / 2) ^ 2 + Real.exp (-2 * t) * Real.sin (x / 2) ^ 2) Real.pi :=
        (((Real.continuous_cos.comp (continuous_id.div_const 2)).pow 2).add
          (continuous_const.mul ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2))).continuousAt
      rw [← hval]
      have ht : Tendsto (fun x => Real.cos (x / 2) ^ 2 + Real.exp (-2 * t) * Real.sin (x / 2) ^ 2)
          (𝓝[<] Real.pi) (𝓝 (Real.exp (-2 * t))) := by
        simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.div ht (ne_of_gt (Real.exp_pos _))
    have hslope := tendsto_slope_left_of_mvt hpi (psi_cont_Ioc_pi t) (fun x hx => psi_der_left t x hx.1 hx.2) hlim
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hset : (Set.Iic Real.pi \ {Real.pi}) = Set.Iio Real.pi := by ext x; simp [lt_iff_le_and_ne]
    rw [hset]
    exact hslope.congr (fun x => by simp [slope_def_field])
  · have hlim : Tendsto
        (fun x => Real.exp (-t) / (Real.cos ((2 * Real.pi - x) / 2) ^ 2 +
          Real.exp (-2 * t) * Real.sin ((2 * Real.pi - x) / 2) ^ 2))
        (𝓝[>] Real.pi) (𝓝 (Real.exp t)) := by
      have hc : ContinuousAt
          (fun x => Real.cos ((2 * Real.pi - x) / 2) ^ 2 +
            Real.exp (-2 * t) * Real.sin ((2 * Real.pi - x) / 2) ^ 2) Real.pi :=
        (((Real.continuous_cos.comp (((continuous_const (y := 2 * Real.pi)).sub continuous_id).div_const 2)).pow 2).add
          (continuous_const.mul ((Real.continuous_sin.comp (((continuous_const (y := 2 * Real.pi)).sub continuous_id).div_const 2)).pow 2))).continuousAt
      rw [← hval]
      have ht : Tendsto (fun x => Real.cos ((2 * Real.pi - x) / 2) ^ 2 +
          Real.exp (-2 * t) * Real.sin ((2 * Real.pi - x) / 2) ^ 2)
          (𝓝[>] Real.pi) (𝓝 (Real.exp (-2 * t))) := by
        have hv : Real.cos ((2 * Real.pi - Real.pi) / 2) ^ 2 +
            Real.exp (-2 * t) * Real.sin ((2 * Real.pi - Real.pi) / 2) ^ 2 = Real.exp (-2 * t) := by
          rw [show (2 * Real.pi - Real.pi) / 2 = Real.pi / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
        have h' := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi Real.pi))
        rwa [show Real.cos ((2 * Real.pi - Real.pi) / 2) ^ 2 + Real.exp (-2 * t) * Real.sin ((2 * Real.pi - Real.pi) / 2) ^ 2 = Real.exp (-2 * t) from hv] at h'
      exact tendsto_const_nhds.div ht (ne_of_gt (Real.exp_pos _))
    have hslope := tendsto_slope_right_of_mvt (by linarith : Real.pi < 2 * Real.pi)
      (psi_cont_Ico_pi t) (fun x hx => psi_der_right t x hx.1 hx.2) hlim
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hset : (Set.Ici Real.pi \ {Real.pi}) = Set.Ioi Real.pi := by ext x; simp [lt_iff_le_and_ne, ne_comm]
    rw [hset]
    exact hslope.congr (fun x => by simp [slope_def_field])

private lemma hasDerivAt_psi_2pi (t : ℝ) : HasDerivAt (psi t) (Real.exp (-t)) (2 * Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine hasDerivAt_of_left_right ?_ ?_
  · have hlim : Tendsto
        (fun x => Real.exp (-t) / (Real.cos ((2 * Real.pi - x) / 2) ^ 2 +
          Real.exp (-2 * t) * Real.sin ((2 * Real.pi - x) / 2) ^ 2))
        (𝓝[<] (2 * Real.pi)) (𝓝 (Real.exp (-t))) := by
      have hc : ContinuousAt
          (fun x => Real.cos ((2 * Real.pi - x) / 2) ^ 2 +
            Real.exp (-2 * t) * Real.sin ((2 * Real.pi - x) / 2) ^ 2) (2 * Real.pi) :=
        (((Real.continuous_cos.comp (((continuous_const (y := 2 * Real.pi)).sub continuous_id).div_const 2)).pow 2).add
          (continuous_const.mul ((Real.continuous_sin.comp (((continuous_const (y := 2 * Real.pi)).sub continuous_id).div_const 2)).pow 2))).continuousAt
      have hden : Tendsto (fun x => Real.cos ((2 * Real.pi - x) / 2) ^ 2 + Real.exp (-2 * t) * Real.sin ((2 * Real.pi - x) / 2) ^ 2) (𝓝[<] (2 * Real.pi)) (𝓝 1) := by
        have h' := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (2 * Real.pi)))
        rwa [show Real.cos ((2 * Real.pi - 2 * Real.pi) / 2) ^ 2 + Real.exp (-2 * t) * Real.sin ((2 * Real.pi - 2 * Real.pi) / 2) ^ 2 = 1 by simp] at h'
      have := (tendsto_const_nhds (x := Real.exp (-t)) (f := 𝓝[<] (2 * Real.pi))).div hden one_ne_zero
      rwa [div_one] at this
    have hslope := tendsto_slope_left_of_mvt (by linarith : Real.pi < 2 * Real.pi)
      (psi_cont_Ioc_2pi t) (fun x hx => psi_der_right t x hx.1 hx.2) hlim
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hset : (Set.Iic (2 * Real.pi) \ {2 * Real.pi}) = Set.Iio (2 * Real.pi) := by
      ext x; simp [lt_iff_le_and_ne]
    rw [hset]
    exact hslope.congr (fun x => by simp [slope_def_field])
  · have hd : HasDerivAt (fun x => 2 * Real.pi + (x - 2 * Real.pi) * Real.exp (-t)) (Real.exp (-t)) (2 * Real.pi) :=
      ((hasDerivAt_const (2 * Real.pi) (2 * Real.pi)).add
        (((hasDerivAt_id (2 * Real.pi)).sub_const (2 * Real.pi)).mul_const (Real.exp (-t)))).congr_deriv (by ring)
    refine hd.hasDerivWithinAt.congr (fun x hx => ?_) (by
      simp [psi, not_le.mpr (by linarith : 0 < 2 * Real.pi), not_lt.mpr (by linarith : Real.pi ≤ 2 * Real.pi),
        ne_of_gt (by linarith : Real.pi < 2 * Real.pi)])
    have hx' : 2 * Real.pi ≤ x := hx
    simp [psi, not_le.mpr (by linarith : 0 < x), not_lt.mpr (by linarith : Real.pi ≤ x),
      ne_of_gt (by linarith : Real.pi < x), not_lt.mpr hx']

-- ============================================================================
-- Section 4: 2D block Fréchet derivatives and exact 5×5 A^T A spectra
-- ============================================================================

private noncomputable def linRot2CLM (ω t : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  { toFun := fun p => (Real.cos (ω * t) * p.1 - Real.sin (ω * t) * p.2,
                        Real.sin (ω * t) * p.1 + Real.cos (ω * t) * p.2)
    map_add' := fun h1 h2 => by ext <;> dsimp <;> ring
    map_smul' := fun c h => by ext <;> dsimp <;> ring
    cont := by fun_prop }

private noncomputable def linRad2 (x y a : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let r2 := x ^ 2 + y ^ 2
  let k := (a - 1) / r2
  { toFun := fun h => (h.1 + k * (x * h.1 + y * h.2) * x, h.2 + k * (x * h.1 + y * h.2) * y)
    map_add' := fun h1 h2 => by ext <;> dsimp <;> ring
    map_smul' := fun c h => by ext <;> dsimp <;> ring
    cont := by fun_prop }

private noncomputable def linBlk (t ω x y : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  if r = 0 then (Real.exp (-t)) • linRot2CLM ω t
  else if r = Real.pi then (linRot2CLM ω t).comp (linRad2 x y (Real.exp t))
  else (linRot2CLM ω t).comp (linRad2 x y (Real.exp (-t)))

private noncomputable def rad2 (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let s := scale t (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
  (s * p.1, s * p.2)

private lemma hasFDerivAt_rad2_zero (t : ℝ) :
    HasFDerivAt (rad2 t) (Real.exp (-t) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0, 0) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hd := hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_psi_zero t)
  have hset_z : (Set.Ici (0 : ℝ) \ {0}) = Set.Ioi 0 := by ext y; simp [lt_iff_le_and_ne, ne_comm]
  rw [hset_z] at hd
  rw [Metric.tendsto_nhdsWithin_nhds] at hd
  obtain ⟨δ, hδ, hδf⟩ := hd (c / 2) (by linarith)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (half_pos hδ)] with h hh
  simp only [Metric.mem_ball, dist_zero_right] at hh
  have hdiff_eq : rad2 t (0 + h) - rad2 t 0 - (Real.exp (-t) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) h =
      ((scale t (Real.sqrt (h.1 ^ 2 + h.2 ^ 2)) - Real.exp (-t)) * h.1,
       (scale t (Real.sqrt (h.1 ^ 2 + h.2 ^ 2)) - Real.exp (-t)) * h.2) := by
    ext <;> simp [rad2] <;> ring
  change ‖rad2 t ((0, 0) + h) - rad2 t (0, 0) - (Real.exp (-t) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) h‖ ≤ _
  rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, hdiff_eq]
  let r := Real.sqrt (h.1 ^ 2 + h.2 ^ 2)
  by_cases hr0 : r = 0
  · simp [r, hr0, scale, mul_nonneg (le_of_lt hc) (norm_nonneg h)]
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    have hr_lt : r < δ := by
      have h1 : |h.1| ≤ ‖h‖ := le_max_left _ _
      have h2 : |h.2| ≤ ‖h‖ := le_max_right _ _
      have hsq : r ^ 2 ≤ (2 * ‖h‖) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        have h1sq : h.1 ^ 2 ≤ ‖h‖ ^ 2 := by rw [← sq_abs h.1]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h2sq : h.2 ^ 2 ≤ ‖h‖ ^ 2 := by rw [← sq_abs h.2]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        linarith [sq_nonneg ‖h‖]
      nlinarith [Real.sqrt_nonneg (h.1 ^ 2 + h.2 ^ 2), norm_nonneg h]
    have hslope := hδf (Set.mem_Ioi.mpr hr_pos) (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt)
    have hsd : |scale t r - Real.exp (-t)| < c / 2 := by
      have heq : slope (psi t) 0 r = scale t r := by
        simp [slope_def_field, scale, not_le.mpr hr_pos, psi]
      simpa [Real.dist_eq, heq] using hslope
    have hnorm_le : ‖((scale t r - Real.exp (-t)) * h.1,
        (scale t r - Real.exp (-t)) * h.2)‖ ≤ |scale t r - Real.exp (-t)| * ‖h‖ := by
      refine max_le ?_ ?_
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
    have h1 : |scale t r - Real.exp (-t)| * ‖h‖ ≤ (c / 2) * ‖h‖ :=
      mul_le_mul_of_nonneg_right (le_of_lt hsd) (norm_nonneg h)
    linarith [mul_nonneg (le_of_lt hc) (norm_nonneg h)]

private lemma hasFDerivAt_rad2_fixed (t x y a : ℝ) (hr_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2))
    (hfix : psi t (Real.sqrt (x ^ 2 + y ^ 2)) = Real.sqrt (x ^ 2 + y ^ 2))
    (hder : HasDerivAt (psi t) a (Real.sqrt (x ^ 2 + y ^ 2))) :
    HasFDerivAt (rad2 t) (linRad2 x y a) (x, y) := by
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  have hu_pos : 0 < x ^ 2 + y ^ 2 := by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2)]
  let f1 : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let f2 : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hnormsq : HasFDerivAt (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2)
      ((2 * x) • f1 + (2 * y) • f2) (x, y) := by
    have h1 := f1.hasFDerivAt (x := (x, y))
    have h2 := f2.hasFDerivAt (x := (x, y))
    refine ((h1.pow 2).add (h2.pow 2)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro h; simp [f1, f2]
  have hrf : HasFDerivAt (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
      ((1 / r) • (x • f1 + y • f2)) (x, y) := by
    refine ((Real.hasDerivAt_sqrt (ne_of_gt hu_pos)).comp_hasFDerivAt (x, y) hnormsq).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro h; simp [f1, f2, r]; field_simp [ne_of_gt hr_pos]
  have hpsi_f : HasFDerivAt (fun p : ℝ × ℝ => psi t (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))
      (a • ((1 / r) • (x • f1 + y • f2))) (x, y) := by
    have hc : HasFDerivAt (psi t ∘ fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) _ (x, y) :=
      hder.comp_hasFDerivAt (x, y) hrf
    exact hc.congr_fderiv (ContinuousLinearMap.ext fun h => by simp [smul_eq_mul])
  have hsq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (le_of_lt hu_pos)
  have hs_f : HasFDerivAt (fun p : ℝ × ℝ => psi t (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
      (((a - 1) / (x ^ 2 + y ^ 2)) • (x • f1 + y • f2)) (x, y) := by
    have hinv_f : HasFDerivAt (fun p : ℝ × ℝ => (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))⁻¹)
        ((-(r ^ 2)⁻¹) • ((1 / r) • (x • f1 + y • f2))) (x, y) :=
      ((hasDerivAt_inv (ne_of_gt hr_pos)).comp_hasFDerivAt (x, y) hrf).congr_fderiv
        (ContinuousLinearMap.ext fun h => by simp [r])
    refine (hpsi_f.mul hinv_f).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro h
    have hf1 : f1 h = h.1 := rfl
    have hf2 : f2 h = h.2 := rfl
    simp only [hfix, smul_apply, add_apply, smul_eq_mul, hf1, hf2]
    change r * (-(r ^ 2)⁻¹ * (1 / r * (x * h.1 + y * h.2))) + r⁻¹ * (a * (1 / r * (x * h.1 + y * h.2))) =
      (a - 1) / (x ^ 2 + y ^ 2) * (x * h.1 + y * h.2)
    rw [← hsq]; field_simp [ne_of_gt hr_pos]; ring
  have hscale_eq : (fun p : ℝ × ℝ => scale t (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) =ᶠ[𝓝 (x, y)]
      (fun p : ℝ × ℝ => psi t (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by
    have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ^ 2 + p.2 ^ 2} :=
      isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))
    filter_upwards [hopen.mem_nhds hu_pos] with p hp
    simp [scale, not_le.mpr (Real.sqrt_pos.mpr hp)]
  have hsf := hs_f.congr_of_eventuallyEq hscale_eq
  refine ((hsf.mul (f1.hasFDerivAt (x := (x, y)))).prodMk
    (hsf.mul (f2.hasFDerivAt (x := (x, y))))).congr_fderiv ?_
  have hs0 : scale t r = 1 := by unfold scale; rw [if_neg (not_le.mpr hr_pos), hfix]; exact div_self (ne_of_gt hr_pos)
  apply ContinuousLinearMap.ext; intro h; apply Prod.ext
  · change scale t r * h.1 + x * ((a - 1) / (x ^ 2 + y ^ 2) * (x * h.1 + y * h.2)) =
      h.1 + (a - 1) / (x ^ 2 + y ^ 2) * (x * h.1 + y * h.2) * x
    rw [hs0]; ring
  · change scale t r * h.2 + y * ((a - 1) / (x ^ 2 + y ^ 2) * (x * h.1 + y * h.2)) =
      h.2 + (a - 1) / (x ^ 2 + y ^ 2) * (x * h.1 + y * h.2) * y
    rw [hs0]; ring

private lemma hasFDerivAt_blk (t ω x y : ℝ)
    (hr : Real.sqrt (x ^ 2 + y ^ 2) = 0 ∨ Real.sqrt (x ^ 2 + y ^ 2) = Real.pi ∨
      Real.sqrt (x ^ 2 + y ^ 2) = 2 * Real.pi) :
    HasFDerivAt (fun p : ℝ × ℝ => linRot2CLM ω t (rad2 t p)) (linBlk t ω x y) (x, y) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases hr with h0 | h1 | h2
  · have hx : x = 0 := by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2)]
    have hy : y = 0 := by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2)]
    subst hx hy
    have hd := (linRot2CLM ω t).hasFDerivAt.comp (0, 0) (hasFDerivAt_rad2_zero t)
    refine hd.congr_fderiv ?_
    ext h <;> simp [linBlk, linRot2CLM]
  · have hrpos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := by rw [h1]; exact hpi
    have hfix : psi t (Real.sqrt (x ^ 2 + y ^ 2)) = Real.sqrt (x ^ 2 + y ^ 2) := by
      rw [h1]; simp [psi, not_le.mpr hpi]
    have hder : HasDerivAt (psi t) (Real.exp t) (Real.sqrt (x ^ 2 + y ^ 2)) := by
      rw [h1]; exact hasDerivAt_psi_pi t
    have hd := (linRot2CLM ω t).hasFDerivAt.comp (x, y) (hasFDerivAt_rad2_fixed t x y (Real.exp t) hrpos hfix hder)
    refine hd.congr_fderiv ?_
    simp [linBlk, h1, ne_of_gt hpi]
  · have hrpos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := by rw [h2]; linarith
    have hfix : psi t (Real.sqrt (x ^ 2 + y ^ 2)) = Real.sqrt (x ^ 2 + y ^ 2) := by
      rw [h2]; simp [psi, not_le.mpr (by linarith : 0 < 2 * Real.pi),
        not_lt.mpr (by linarith : Real.pi ≤ 2 * Real.pi),
        ne_of_gt (by linarith : Real.pi < 2 * Real.pi)]
    have hder : HasDerivAt (psi t) (Real.exp (-t)) (Real.sqrt (x ^ 2 + y ^ 2)) := by
      rw [h2]; exact hasDerivAt_psi_2pi t
    have hd := (linRot2CLM ω t).hasFDerivAt.comp (x, y) (hasFDerivAt_rad2_fixed t x y (Real.exp (-t)) hrpos hfix hder)
    refine hd.congr_fderiv ?_
    have hne0 : 2 * Real.pi ≠ 0 := by linarith
    have hnep : 2 * Real.pi ≠ Real.pi := by linarith
    simp [linBlk, h2, hne0, hnep]

private noncomputable def linPhi5 (t : ℝ) (x : E 5) : E 5 →L[ℝ] E 5 :=
  let L1 := linBlk t 1 (x 0) (x 1)
  let L2 := linBlk t (Real.sqrt 2) (x 2) (x 3)
  let p0 : E 5 →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5))
  let p1 : E 5 →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).prod (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5))
  let e : (Fin 5 → ℝ) →L[ℝ] E 5 := (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearMap
  e.comp (ContinuousLinearMap.pi ![
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (L1.comp p0),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (L1.comp p0),
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (L2.comp p1),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (L2.comp p1),
    (Real.exp (-4 * t)) • EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)
  ])

private lemma fderiv_phi_eq (t : ℝ) (x : E 5)
    (hr1 : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = 0 ∨ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = Real.pi ∨
      Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = 2 * Real.pi)
    (hr2 : Real.sqrt (x 2 ^ 2 + x 3 ^ 2) = 0 ∨ Real.sqrt (x 2 ^ 2 + x 3 ^ 2) = Real.pi ∨
      Real.sqrt (x 2 ^ 2 + x 3 ^ 2) = 2 * Real.pi) :
    fderiv ℝ (phi t) x = linPhi5 t x := by
  let p0 : E 5 →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5))
  let p1 : E 5 →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).prod (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5))
  let e : (Fin 5 → ℝ) →L[ℝ] E 5 := (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearMap
  have hb1 : HasFDerivAt (fun y : E 5 => linRot2CLM 1 t (rad2 t (p0 y))) ((linBlk t 1 (x 0) (x 1)).comp p0) x :=
    HasFDerivAt.comp (g := fun p : ℝ × ℝ => linRot2CLM 1 t (rad2 t p)) x (hasFDerivAt_blk t 1 (x 0) (x 1) hr1) (p0.hasFDerivAt (x := x))
  have hb2 : HasFDerivAt (fun y : E 5 => linRot2CLM (Real.sqrt 2) t (rad2 t (p1 y)))
      ((linBlk t (Real.sqrt 2) (x 2) (x 3)).comp p1) x :=
    HasFDerivAt.comp (g := fun p : ℝ × ℝ => linRot2CLM (Real.sqrt 2) t (rad2 t p)) x (hasFDerivAt_blk t (Real.sqrt 2) (x 2) (x 3) hr2) (p1.hasFDerivAt (x := x))
  have hpi : HasFDerivAt (fun y : E 5 => (phi t y).ofLp)
      (ContinuousLinearMap.pi ![
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((linBlk t 1 (x 0) (x 1)).comp p0),
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((linBlk t 1 (x 0) (x 1)).comp p0),
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((linBlk t (Real.sqrt 2) (x 2) (x 3)).comp p1),
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((linBlk t (Real.sqrt 2) (x 2) (x 3)).comp p1),
        (Real.exp (-4 * t)) • EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)
      ]) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp x hb1
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => by
        simp [phi, linRot2CLM, rad2, p0, one_mul]; ring)
    · have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp x hb1
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => by
        simp [phi, linRot2CLM, rad2, p0, one_mul]; ring)
    · have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp x hb2
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => by
        simp [phi, linRot2CLM, rad2, p1]; ring)
    · have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp x hb2
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => by
        simp [phi, linRot2CLM, rad2, p1]; ring)
    · have h := ((Real.exp (-4 * t)) • EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).hasFDerivAt (x := x)
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
  exact (e.hasFDerivAt.comp x hpi).fderiv

private noncomputable def radEig (t r : ℝ) : ℝ × ℝ :=
  if r = 0 then (Real.exp (-t), Real.exp (-t))
  else if r = Real.pi then (Real.exp t, 1)
  else (Real.exp (-t), 1)

private noncomputable def radLogEig (r : ℝ) : ℝ × ℝ :=
  if r = 0 then (-1, -1)
  else if r = Real.pi then (1, 0)
  else (-1, 0)

private lemma linBlk_gram_spec (t ω x y : ℝ) :
    let r := Real.sqrt (x ^ 2 + y ^ 2)
    let L := linBlk t ω x y
    let a := (radEig t r).1; let b := (radEig t r).2
    let q00 : ℝ := if r = 0 then 1 else x / r
    let q01 : ℝ := if r = 0 then 0 else -y / r
    let q10 : ℝ := if r = 0 then 0 else y / r
    let q11 : ℝ := if r = 0 then 1 else x / r
    let B00 := (L (1, 0)).1; let B01 := (L (0, 1)).1
    let B10 := (L (1, 0)).2; let B11 := (L (0, 1)).2
    q00 ^ 2 + q10 ^ 2 = 1 ∧ q00 * q01 + q10 * q11 = 0 ∧ q01 ^ 2 + q11 ^ 2 = 1 ∧
    B00 * B00 + B10 * B10 = q00 ^ 2 * a ^ 2 + q01 ^ 2 * b ^ 2 ∧
    B00 * B01 + B10 * B11 = q00 * q10 * a ^ 2 + q01 * q11 * b ^ 2 ∧
    B01 * B01 + B11 * B11 = q10 ^ 2 * a ^ 2 + q11 ^ 2 * b ^ 2 := by
  intro r L a b q00 q01 q10 q11 B00 B01 B10 B11
  have hcs : Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  by_cases hr0 : r = 0
  · have ha : a = Real.exp (-t) ∧ b = Real.exp (-t) := by simp [a, b, radEig, hr0]
    have hB00 : B00 = Real.exp (-t) * Real.cos (ω * t) := by simp [B00, L, linBlk, r, hr0, linRot2CLM]
    have hB10 : B10 = Real.exp (-t) * Real.sin (ω * t) := by simp [B10, L, linBlk, r, hr0, linRot2CLM]
    have hB01 : B01 = Real.exp (-t) * (-Real.sin (ω * t)) := by simp [B01, L, linBlk, r, hr0, linRot2CLM]
    have hB11 : B11 = Real.exp (-t) * Real.cos (ω * t) := by simp [B11, L, linBlk, r, hr0, linRot2CLM]
    have hq : q00 = 1 ∧ q01 = 0 ∧ q10 = 0 ∧ q11 = 1 := by simp [q00, q01, q10, q11, hr0]
    rw [hB00, hB10, hB01, hB11, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, ha.1, ha.2]
    exact ⟨by ring, by ring, by ring, by linear_combination Real.exp (-t) ^ 2 * hcs, by ring, by linear_combination Real.exp (-t) ^ 2 * hcs⟩
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    have hsq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hne : x ^ 2 + y ^ 2 ≠ 0 := by nlinarith
    have hsub : ∀ α : ℝ,
        let M := (linRot2CLM ω t).comp (linRad2 x y α)
        (M (1, 0)).1 * (M (1, 0)).1 + (M (1, 0)).2 * (M (1, 0)).2 =
          (x / r) ^ 2 * α ^ 2 + (-y / r) ^ 2 * 1 ^ 2 ∧
        (M (1, 0)).1 * (M (0, 1)).1 + (M (1, 0)).2 * (M (0, 1)).2 =
          (x / r) * (y / r) * α ^ 2 + (-y / r) * (x / r) * 1 ^ 2 ∧
        (M (0, 1)).1 * (M (0, 1)).1 + (M (0, 1)).2 * (M (0, 1)).2 =
          (y / r) ^ 2 * α ^ 2 + (x / r) ^ 2 * 1 ^ 2 := by
      intro α M
      have hrot : ∀ u v : ℝ × ℝ,
          (linRot2CLM ω t u).1 * (linRot2CLM ω t v).1 +
          (linRot2CLM ω t u).2 * (linRot2CLM ω t v).2 = u.1 * v.1 + u.2 * v.2 := fun u v => by
        dsimp [linRot2CLM]; linear_combination (u.1 * v.1 + u.2 * v.2) * hcs
      refine ⟨?_, ?_, ?_⟩
      · rw [show M (1, 0) = linRot2CLM ω t (linRad2 x y α (1, 0)) from rfl, hrot]
        dsimp [linRad2]; field_simp [ne_of_gt hr_pos, hne]; rw [hsq]; ring
      · rw [show M (1, 0) = linRot2CLM ω t (linRad2 x y α (1, 0)) from rfl,
            show M (0, 1) = linRot2CLM ω t (linRad2 x y α (0, 1)) from rfl, hrot]
        dsimp [linRad2]; field_simp [ne_of_gt hr_pos, hne]; rw [hsq]; ring
      · rw [show M (0, 1) = linRot2CLM ω t (linRad2 x y α (0, 1)) from rfl, hrot]
        dsimp [linRad2]; field_simp [ne_of_gt hr_pos, hne]; rw [hsq]; ring
    have horth : (x / r) ^ 2 + (y / r) ^ 2 = 1 ∧ (x / r) * (-y / r) + (y / r) * (x / r) = 0 ∧
        (-y / r) ^ 2 + (x / r) ^ 2 = 1 :=
      ⟨by field_simp [ne_of_gt hr_pos]; linarith, by ring, by field_simp [ne_of_gt hr_pos]; linarith⟩
    have hq : q00 = x / r ∧ q01 = -y / r ∧ q10 = y / r ∧ q11 = x / r := by simp [q00, q01, q10, q11, hr0]
    rw [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]
    by_cases hrp : r = Real.pi
    · have hL : L = (linRot2CLM ω t).comp (linRad2 x y (Real.exp t)) := by simp [L, linBlk, r, hr0, hrp]
      have ha : a = Real.exp t ∧ b = 1 := by simp [a, b, radEig, hr0, hrp]
      have hspec := hsub (Real.exp t)
      rw [ha.1, ha.2]
      exact ⟨horth.1, horth.2.1, horth.2.2, by rw [show B00 = (L (1, 0)).1 from rfl, show B10 = (L (1, 0)).2 from rfl, hL]; exact hspec.1, by rw [show B00 = (L (1, 0)).1 from rfl, show B01 = (L (0, 1)).1 from rfl, show B10 = (L (1, 0)).2 from rfl, show B11 = (L (0, 1)).2 from rfl, hL]; exact hspec.2.1, by rw [show B01 = (L (0, 1)).1 from rfl, show B11 = (L (0, 1)).2 from rfl, hL]; exact hspec.2.2⟩
    · have hL : L = (linRot2CLM ω t).comp (linRad2 x y (Real.exp (-t))) := by simp [L, linBlk, r, hr0, hrp]
      have ha : a = Real.exp (-t) ∧ b = 1 := by simp [a, b, radEig, hr0, hrp]
      have hspec := hsub (Real.exp (-t))
      rw [ha.1, ha.2]
      exact ⟨horth.1, horth.2.1, horth.2.2, by rw [show B00 = (L (1, 0)).1 from rfl, show B10 = (L (1, 0)).2 from rfl, hL]; exact hspec.1, by rw [show B00 = (L (1, 0)).1 from rfl, show B01 = (L (0, 1)).1 from rfl, show B10 = (L (1, 0)).2 from rfl, show B11 = (L (0, 1)).2 from rfl, hL]; exact hspec.2.1, by rw [show B01 = (L (0, 1)).1 from rfl, show B11 = (L (0, 1)).2 from rfl, hL]; exact hspec.2.2⟩

private lemma gram_block5 (A Q : Matrix (Fin 5) (Fin 5) ℝ) (d : Fin 5 → ℝ)
    (q1_00 q1_01 q1_10 q1_11 q2_00 q2_01 q2_10 q2_11 : ℝ)
    (B1_00 B1_01 B1_10 B1_11 B2_00 B2_01 B2_10 B2_11 e4 : ℝ)
    (a0 a1 a2 a3 : ℝ)
    (hQ : Q = ![![q1_00, q1_01, 0, 0, 0], ![q1_10, q1_11, 0, 0, 0],
                ![0, 0, q2_00, q2_01, 0], ![0, 0, q2_10, q2_11, 0], ![0, 0, 0, 0, 1]])
    (hd : d = ![a0 ^ 2, a1 ^ 2, a2 ^ 2, a3 ^ 2, e4 ^ 2])
    (hA00 : A 0 0 = B1_00) (hA10 : A 1 0 = B1_10) (hA01 : A 0 1 = B1_01) (hA11 : A 1 1 = B1_11)
    (hA22 : A 2 2 = B2_00) (hA32 : A 3 2 = B2_10) (hA23 : A 2 3 = B2_01) (hA33 : A 3 3 = B2_11)
    (hA44 : A 4 4 = e4)
    (hA02 : A 0 2 = 0) (hA03 : A 0 3 = 0) (hA04 : A 0 4 = 0)
    (hA12 : A 1 2 = 0) (hA13 : A 1 3 = 0) (hA14 : A 1 4 = 0)
    (hA20 : A 2 0 = 0) (hA21 : A 2 1 = 0) (hA24 : A 2 4 = 0)
    (hA30 : A 3 0 = 0) (hA31 : A 3 1 = 0) (hA34 : A 3 4 = 0)
    (hA40 : A 4 0 = 0) (hA41 : A 4 1 = 0) (hA42 : A 4 2 = 0) (hA43 : A 4 3 = 0)
    (hb1_00 : B1_00 * B1_00 + B1_10 * B1_10 = q1_00 ^ 2 * a0 ^ 2 + q1_01 ^ 2 * a1 ^ 2)
    (hb1_01 : B1_00 * B1_01 + B1_10 * B1_11 = q1_00 * q1_10 * a0 ^ 2 + q1_01 * q1_11 * a1 ^ 2)
    (hb1_11 : B1_01 * B1_01 + B1_11 * B1_11 = q1_10 ^ 2 * a0 ^ 2 + q1_11 ^ 2 * a1 ^ 2)
    (hb2_00 : B2_00 * B2_00 + B2_10 * B2_10 = q2_00 ^ 2 * a2 ^ 2 + q2_01 ^ 2 * a3 ^ 2)
    (hb2_01 : B2_00 * B2_01 + B2_10 * B2_11 = q2_00 * q2_10 * a2 ^ 2 + q2_01 * q2_11 * a3 ^ 2)
    (hb2_11 : B2_01 * B2_01 + B2_11 * B2_11 = q2_10 ^ 2 * a2 ^ 2 + q2_11 ^ 2 * a3 ^ 2) :
    Aᴴ * A = Q * Matrix.diagonal d * Qᵀ := by
  have hQ00 : Q 0 0 = q1_00 := by rw [hQ]; rfl
  have hQ01 : Q 0 1 = q1_01 := by rw [hQ]; rfl
  have hQ02 : Q 0 2 = 0 := by rw [hQ]; rfl
  have hQ03 : Q 0 3 = 0 := by rw [hQ]; rfl
  have hQ04 : Q 0 4 = 0 := by rw [hQ]; rfl
  have hQ10 : Q 1 0 = q1_10 := by rw [hQ]; rfl
  have hQ11 : Q 1 1 = q1_11 := by rw [hQ]; rfl
  have hQ12 : Q 1 2 = 0 := by rw [hQ]; rfl
  have hQ13 : Q 1 3 = 0 := by rw [hQ]; rfl
  have hQ14 : Q 1 4 = 0 := by rw [hQ]; rfl
  have hQ20 : Q 2 0 = 0 := by rw [hQ]; rfl
  have hQ21 : Q 2 1 = 0 := by rw [hQ]; rfl
  have hQ22 : Q 2 2 = q2_00 := by rw [hQ]; rfl
  have hQ23 : Q 2 3 = q2_01 := by rw [hQ]; rfl
  have hQ24 : Q 2 4 = 0 := by rw [hQ]; rfl
  have hQ30 : Q 3 0 = 0 := by rw [hQ]; rfl
  have hQ31 : Q 3 1 = 0 := by rw [hQ]; rfl
  have hQ32 : Q 3 2 = q2_10 := by rw [hQ]; rfl
  have hQ33 : Q 3 3 = q2_11 := by rw [hQ]; rfl
  have hQ34 : Q 3 4 = 0 := by rw [hQ]; rfl
  have hQ40 : Q 4 0 = 0 := by rw [hQ]; rfl
  have hQ41 : Q 4 1 = 0 := by rw [hQ]; rfl
  have hQ42 : Q 4 2 = 0 := by rw [hQ]; rfl
  have hQ43 : Q 4 3 = 0 := by rw [hQ]; rfl
  have hQ44 : Q 4 4 = 1 := by rw [hQ]; rfl
  have hd0 : d 0 = a0 ^ 2 := by rw [hd]; rfl
  have hd1 : d 1 = a1 ^ 2 := by rw [hd]; rfl
  have hd2 : d 2 = a2 ^ 2 := by rw [hd]; rfl
  have hd3 : d 3 = a3 ^ 2 := by rw [hd]; rfl
  have hd4 : d 4 = e4 ^ 2 := by rw [hd]; rfl
  ext i j
  have hL : (Aᴴ * A) i j = A 0 i * A 0 j + A 1 i * A 1 j + A 2 i * A 2 j + A 3 i * A 3 j + A 4 i * A 4 j := by
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.conjTranspose_apply, star_trivial]
  have hR : (Q * Matrix.diagonal d * Qᵀ) i j =
      Q i 0 * d 0 * Q j 0 + Q i 1 * d 1 * Q j 1 + Q i 2 * d 2 * Q j 2 +
      Q i 3 * d 3 * Q j 3 + Q i 4 * d 4 * Q j 4 := by
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.diagonal_apply, Matrix.transpose_apply]
  rw [hL, hR]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      hA00, hA10, hA01, hA11, hA22, hA32, hA23, hA33, hA44,
      hA02, hA03, hA04, hA12, hA13, hA14,
      hA20, hA21, hA24, hA30, hA31, hA34,
      hA40, hA41, hA42, hA43,
      hQ00, hQ01, hQ02, hQ03, hQ04, hQ10, hQ11, hQ12, hQ13, hQ14,
      hQ20, hQ21, hQ22, hQ23, hQ24, hQ30, hQ31, hQ32, hQ33, hQ34,
      hQ40, hQ41, hQ42, hQ43, hQ44, hd0, hd1, hd2, hd3, hd4,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  · linear_combination hb1_00
  · linear_combination hb1_01
  · linear_combination hb1_01
  · linear_combination hb1_11
  · linear_combination hb2_00
  · linear_combination hb2_01
  · linear_combination hb2_01
  · linear_combination hb2_11
  · ring

private lemma ftle_eq_perm (t : ℝ) (ht : 0 < t) (x : E 5)
    (hr1 : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = 0 ∨ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = Real.pi ∨
      Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = 2 * Real.pi)
    (hr2 : Real.sqrt (x 2 ^ 2 + x 3 ^ 2) = 0 ∨ Real.sqrt (x 2 ^ 2 + x 3 ^ 2) = Real.pi ∨
      Real.sqrt (x 2 ^ 2 + x 3 ^ 2) = 2 * Real.pi) :
    let l0 := (radLogEig (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))).1
    let l1 := (radLogEig (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))).2
    let l2 := (radLogEig (Real.sqrt (x 2 ^ 2 + x 3 ^ 2))).1
    let l3 := (radLogEig (Real.sqrt (x 2 ^ 2 + x 3 ^ 2))).2
    ∃ σ : Equiv.Perm (Fin 5), ∀ i, ftle phi t x (σ i) = ![l0, l1, l2, l3, -4] i := by
  let r1 := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  let r2 := Real.sqrt (x 2 ^ 2 + x 3 ^ 2)
  have hL := fderiv_phi_eq t x hr1 hr2
  set A := mat (fderiv ℝ (phi t) x)
  have hA_eq : A = mat (linPhi5 t x) := by rw [show A = mat (fderiv ℝ (phi t) x) from rfl, hL]
  let q1_00 : ℝ := if r1 = 0 then 1 else x 0 / r1
  let q1_01 : ℝ := if r1 = 0 then 0 else -x 1 / r1
  let q1_10 : ℝ := if r1 = 0 then 0 else x 1 / r1
  let q1_11 : ℝ := if r1 = 0 then 1 else x 0 / r1
  let q2_00 : ℝ := if r2 = 0 then 1 else x 2 / r2
  let q2_01 : ℝ := if r2 = 0 then 0 else -x 3 / r2
  let q2_10 : ℝ := if r2 = 0 then 0 else x 3 / r2
  let q2_11 : ℝ := if r2 = 0 then 1 else x 2 / r2
  let Q : Matrix (Fin 5) (Fin 5) ℝ :=
    ![![q1_00, q1_01, 0, 0, 0],
      ![q1_10, q1_11, 0, 0, 0],
      ![0, 0, q2_00, q2_01, 0],
      ![0, 0, q2_10, q2_11, 0],
      ![0, 0, 0, 0, 1]]
  let a0 := (radEig t r1).1; let a1 := (radEig t r1).2
  let a2 := (radEig t r2).1; let a3 := (radEig t r2).2
  let d : Fin 5 → ℝ := ![a0 ^ 2, a1 ^ 2, a2 ^ 2, a3 ^ 2, Real.exp (-4 * t) ^ 2]
  obtain ⟨hq1_00, hq1_01, hq1_11, hb1_00, hb1_01, hb1_11⟩ := linBlk_gram_spec t 1 (x 0) (x 1)
  obtain ⟨hq2_00, hq2_01, hq2_11, hb2_00, hb2_01, hb2_11⟩ := linBlk_gram_spec t (Real.sqrt 2) (x 2) (x 3)
  have hQ_orth : Qᵀ * Q = 1 := by
    ext i j
    have hmul : (Qᵀ * Q) i j = Q 0 i * Q 0 j + Q 1 i * Q 1 j + Q 2 i * Q 2 j + Q 3 i * Q 3 j + Q 4 i * Q 4 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.transpose_apply]
    rw [hmul]
    fin_cases i <;> fin_cases j <;>
      simp only [Q, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
    · linear_combination hq1_00
    · linear_combination hq1_01
    · linear_combination hq1_01
    · linear_combination hq1_11
    · linear_combination hq2_00
    · linear_combination hq2_01
    · linear_combination hq2_01
    · linear_combination hq2_11
  let L1 := linBlk t 1 (x 0) (x 1)
  let L2 := linBlk t (Real.sqrt 2) (x 2) (x 3)
  have hA_ent : ∀ i j : Fin 5, A i j = (linPhi5 t x (EuclideanSpace.single j 1)) i := by
    intro i j
    rw [hA_eq]
    simp [mat, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  have hA_0 : ∀ j : Fin 5, A 0 j = (L1 ((EuclideanSpace.single j (1 : ℝ)) 0, (EuclideanSpace.single j (1 : ℝ)) 1)).1 :=
    fun j => by rw [hA_ent]; rfl
  have hA_1 : ∀ j : Fin 5, A 1 j = (L1 ((EuclideanSpace.single j (1 : ℝ)) 0, (EuclideanSpace.single j (1 : ℝ)) 1)).2 :=
    fun j => by rw [hA_ent]; rfl
  have hA_2 : ∀ j : Fin 5, A 2 j = (L2 ((EuclideanSpace.single j (1 : ℝ)) 2, (EuclideanSpace.single j (1 : ℝ)) 3)).1 :=
    fun j => by rw [hA_ent]; rfl
  have hA_3 : ∀ j : Fin 5, A 3 j = (L2 ((EuclideanSpace.single j (1 : ℝ)) 2, (EuclideanSpace.single j (1 : ℝ)) 3)).2 :=
    fun j => by rw [hA_ent]; rfl
  have hA_4 : ∀ j : Fin 5, A 4 j = Real.exp (-4 * t) * (EuclideanSpace.single j (1 : ℝ)) 4 :=
    fun j => by rw [hA_ent]; rfl
  have hL1z : L1 (0, 0) = (0, 0) := map_zero L1
  have hL2z : L2 (0, 0) = (0, 0) := map_zero L2
  have hA00 : A 0 0 = (L1 (1, 0)).1 := by rw [hA_0]; simp [PiLp.single_apply]
  have hA10 : A 1 0 = (L1 (1, 0)).2 := by rw [hA_1]; simp [PiLp.single_apply]
  have hA01 : A 0 1 = (L1 (0, 1)).1 := by rw [hA_0]; simp [PiLp.single_apply]
  have hA11 : A 1 1 = (L1 (0, 1)).2 := by rw [hA_1]; simp [PiLp.single_apply]
  have hA22 : A 2 2 = (L2 (1, 0)).1 := by rw [hA_2]; simp [PiLp.single_apply]
  have hA32 : A 3 2 = (L2 (1, 0)).2 := by rw [hA_3]; simp [PiLp.single_apply]
  have hA23 : A 2 3 = (L2 (0, 1)).1 := by rw [hA_2]; simp [PiLp.single_apply]
  have hA33 : A 3 3 = (L2 (0, 1)).2 := by rw [hA_3]; simp [PiLp.single_apply]
  have hA44 : A 4 4 = Real.exp (-4 * t) := by rw [hA_4]; simp
  have hA02 : A 0 2 = 0 := by rw [hA_0]; simp [hL1z]
  have hA03 : A 0 3 = 0 := by rw [hA_0]; simp [hL1z]
  have hA04 : A 0 4 = 0 := by rw [hA_0]; simp [hL1z]
  have hA12 : A 1 2 = 0 := by rw [hA_1]; simp [hL1z]
  have hA13 : A 1 3 = 0 := by rw [hA_1]; simp [hL1z]
  have hA14 : A 1 4 = 0 := by rw [hA_1]; simp [hL1z]
  have hA20 : A 2 0 = 0 := by rw [hA_2]; simp [hL2z]
  have hA21 : A 2 1 = 0 := by rw [hA_2]; simp [hL2z]
  have hA24 : A 2 4 = 0 := by rw [hA_2]; simp [hL2z]
  have hA30 : A 3 0 = 0 := by rw [hA_3]; simp [hL2z]
  have hA31 : A 3 1 = 0 := by rw [hA_3]; simp [hL2z]
  have hA34 : A 3 4 = 0 := by rw [hA_3]; simp [hL2z]
  have hA40 : A 4 0 = 0 := by rw [hA_4]; simp
  have hA41 : A 4 1 = 0 := by rw [hA_4]; simp
  have hA42 : A 4 2 = 0 := by rw [hA_4]; simp
  have hA43 : A 4 3 = 0 := by rw [hA_4]; simp
  have hG : Aᴴ * A = Q * Matrix.diagonal d * Qᵀ :=
    gram_block5 A Q d q1_00 q1_01 q1_10 q1_11 q2_00 q2_01 q2_10 q2_11
      (L1 (1, 0)).1 (L1 (0, 1)).1 (L1 (1, 0)).2 (L1 (0, 1)).2
      (L2 (1, 0)).1 (L2 (0, 1)).1 (L2 (1, 0)).2 (L2 (0, 1)).2
      (Real.exp (-4 * t)) a0 a1 a2 a3 rfl rfl
      hA00 hA10 hA01 hA11 hA22 hA32 hA23 hA33 hA44
      hA02 hA03 hA04 hA12 hA13 hA14
      hA20 hA21 hA24 hA30 hA31 hA34
      hA40 hA41 hA42 hA43
      hb1_00 hb1_01 hb1_11 hb2_00 hb2_01 hb2_11
  have hchar : (Aᴴ * A).charpoly = ∏ i : Fin 5, (Polynomial.X - Polynomial.C (d i)) := by
    rw [hG, Matrix.charpoly_mul_comm, ← mul_assoc, hQ_orth, one_mul, Matrix.charpoly_diagonal]
  have hHerm := Matrix.isHermitian_conjTranspose_mul_self A
  have hroots : Multiset.map hHerm.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
    have h1 := hHerm.roots_charpoly_eq_eigenvalues
    rw [hchar, Polynomial.roots_prod] at h1
    · simpa [Polynomial.roots_X_sub_C] using h1.symm
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (d i)
  obtain ⟨σ, hσ⟩ := exists_perm_of_map_univ_eq hroots
  refine ⟨σ, fun i => ?_⟩
  have heig : ftle phi t x (σ i) = Real.log (d i) / (2 * t) := by
    simp only [ftle, show mat (fderiv ℝ (phi t) x) = A from rfl, hσ i]
  rw [heig]
  have hlog_pair : ∀ r : ℝ,
      Real.log ((radEig t r).1 ^ 2) / (2 * t) = (radLogEig r).1 ∧
      Real.log ((radEig t r).2 ^ 2) / (2 * t) = (radLogEig r).2 := fun r => by
    have htne : 2 * t ≠ 0 := by linarith
    have hl_neg : Real.log (Real.exp (-t) ^ 2) / (2 * t) = -1 := by
      rw [← Real.exp_nat_mul, Real.log_exp]; field_simp [htne]; ring
    have hl_pos : Real.log (Real.exp t ^ 2) / (2 * t) = 1 := by
      rw [← Real.exp_nat_mul, Real.log_exp]; field_simp [htne]; ring
    have hl_one : Real.log ((1 : ℝ) ^ 2) / (2 * t) = 0 := by simp
    by_cases h0 : r = 0
    · simp only [radEig, radLogEig, h0, ↓reduceIte]; exact ⟨hl_neg, hl_neg⟩
    · by_cases hp : r = Real.pi
      · simp only [radEig, radLogEig, hp, Real.pi_ne_zero, ↓reduceIte]; exact ⟨hl_pos, hl_one⟩
      · simp only [radEig, radLogEig, h0, hp, ↓reduceIte]; exact ⟨hl_neg, hl_one⟩
  have h1 := hlog_pair r1
  have h2 := hlog_pair r2
  fin_cases i
  · exact h1.1
  · exact h1.2
  · exact h2.1
  · exact h2.2
  · change Real.log (Real.exp (-4 * t) ^ 2) / (2 * t) = -4
    rw [← Real.exp_nat_mul, Real.log_exp]
    field_simp [show 2 * t ≠ 0 by linarith]; ring

-- ============================================================================
-- Section 5: topSum, kaplanYorke, localLyapunovDim, and OMA.disproof
-- ============================================================================

private lemma topSum_comp_perm {n : ℕ} (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    topSum (lam ∘ σ) m = topSum lam m := by
  unfold topSum
  let e : {s : Finset (Fin n) // s.card = m} ≃ {s : Finset (Fin n) // s.card = m} :=
    { toFun := fun s => ⟨s.1.image σ, by rw [Finset.card_image_of_injective _ σ.injective, s.2]⟩
      invFun := fun s => ⟨s.1.image σ.symm, by rw [Finset.card_image_of_injective _ σ.symm.injective, s.2]⟩
      left_inv := fun s => Subtype.ext (by ext i; simp)
      right_inv := fun s => Subtype.ext (by ext i; simp) }
  refine Equiv.iSup_congr e fun s => ?_
  dsimp [e]
  rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]

private lemma topSum_fin5_eq (lam : Fin 5 → ℝ) (m : ℕ) (hm : m ≤ 5) (val : ℝ)
    (h1 : ∃ s : Finset (Fin 5), s.card = m ∧ ∑ i ∈ s, lam i = val)
    (h2 : ∀ s : Finset (Fin 5), s.card = m → ∑ i ∈ s, lam i ≤ val) :
    topSum lam m = val := by
  obtain ⟨s0, hs0c, hs0v⟩ := h1
  unfold topSum
  haveI : Nonempty {s : Finset (Fin 5) // s.card = m} := ⟨⟨s0, hs0c⟩⟩
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun s => h2 s.1 s.2
  · exact le_ciSup_of_le (Finite.bddAbove_range _) ⟨s0, hs0c⟩ (le_of_eq hs0v.symm)

private lemma topSum_v1100 (m : ℕ) (hm : m ≤ 5) :
    topSum ![1, 1, 0, 0, (-4 : ℝ)] m = ![0, 1, 2, 2, 2, -2] ⟨m, by omega⟩ := by
  interval_cases m
  · exact topSum_fin5_eq _ 0 (by omega) 0 ⟨∅, rfl, rfl⟩ fun s hs => by
      rw [Finset.card_eq_zero.mp hs]; simp
  · exact topSum_fin5_eq _ 1 (by omega) 1 ⟨{0}, rfl, by simp⟩ fun s hs => by
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs; fin_cases i <;> norm_num
  · exact topSum_fin5_eq _ 2 (by omega) 2 ⟨{0, 1}, rfl, by simp; norm_num⟩ fun s hs => by
      have : ∑ i ∈ s, (![1, 1, 0, 0, (-4 : ℝ)] : Fin 5 → ℝ) i ≤ ∑ i ∈ s, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => by fin_cases i <;> norm_num
      simp [hs] at this; linarith
  · exact topSum_fin5_eq _ 3 (by omega) 2 ⟨{0, 1, 2}, by decide, by simp; norm_num⟩ fun s hs => by
      have : ∑ i ∈ s, (![1, 1, 0, 0, (-4 : ℝ)] : Fin 5 → ℝ) i ≤
          ∑ i ∈ (Finset.univ : Finset (Fin 5)), max (![1, 1, 0, 0, (-4 : ℝ)] i) 0 := by
        calc ∑ i ∈ s, ![1, 1, 0, 0, (-4 : ℝ)] i
            ≤ ∑ i ∈ s, max (![1, 1, 0, 0, (-4 : ℝ)] i) 0 := Finset.sum_le_sum fun i _ => le_max_left _ _
          _ ≤ ∑ i ∈ Finset.univ, max (![1, 1, 0, 0, (-4 : ℝ)] i) 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun i => le_max_right _ _
      rw [Fin.sum_univ_five] at this; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at this; norm_num at this; linarith
  · exact topSum_fin5_eq _ 4 (by omega) 2 ⟨{0, 1, 2, 3}, by decide, by simp; norm_num⟩ fun s hs => by
      have : ∑ i ∈ s, (![1, 1, 0, 0, (-4 : ℝ)] : Fin 5 → ℝ) i ≤
          ∑ i ∈ (Finset.univ : Finset (Fin 5)), max (![1, 1, 0, 0, (-4 : ℝ)] i) 0 := by
        calc ∑ i ∈ s, ![1, 1, 0, 0, (-4 : ℝ)] i
            ≤ ∑ i ∈ s, max (![1, 1, 0, 0, (-4 : ℝ)] i) 0 := Finset.sum_le_sum fun i _ => le_max_left _ _
          _ ≤ ∑ i ∈ Finset.univ, max (![1, 1, 0, 0, (-4 : ℝ)] i) 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun i => le_max_right _ _
      rw [Fin.sum_univ_five] at this; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at this; norm_num at this; linarith
  · exact topSum_fin5_eq _ 5 (by omega) (-2) ⟨Finset.univ, rfl, by rw [Fin.sum_univ_five]; simp; norm_num⟩ fun s hs => by
      have := Finset.eq_univ_of_card s (by simpa using hs)
      subst this; rw [Fin.sum_univ_five]; simp; norm_num

private lemma topSum_v10mm (m : ℕ) (hm : m ≤ 5) :
    topSum ![1, 0, -1, -1, (-4 : ℝ)] m = ![0, 1, 1, 0, -1, -5] ⟨m, by omega⟩ := by
  interval_cases m
  · exact topSum_fin5_eq _ 0 (by omega) 0 ⟨∅, rfl, rfl⟩ fun s hs => by
      rw [Finset.card_eq_zero.mp hs]; simp
  · exact topSum_fin5_eq _ 1 (by omega) 1 ⟨{0}, rfl, by simp⟩ fun s hs => by
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs; fin_cases i <;> norm_num
  · exact topSum_fin5_eq _ 2 (by omega) 1 ⟨{0, 1}, rfl, by simp⟩ fun s hs => by
      have : ∑ i ∈ s, (![1, 0, -1, -1, (-4 : ℝ)] : Fin 5 → ℝ) i ≤
          ∑ i ∈ (Finset.univ : Finset (Fin 5)), max (![1, 0, -1, -1, (-4 : ℝ)] i) 0 := by
        calc ∑ i ∈ s, ![1, 0, -1, -1, (-4 : ℝ)] i
            ≤ ∑ i ∈ s, max (![1, 0, -1, -1, (-4 : ℝ)] i) 0 := Finset.sum_le_sum fun i _ => le_max_left _ _
          _ ≤ ∑ i ∈ Finset.univ, max (![1, 0, -1, -1, (-4 : ℝ)] i) 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun i => le_max_right _ _
      rw [Fin.sum_univ_five] at this; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at this; norm_num at this; linarith
  · exact topSum_fin5_eq _ 3 (by omega) 0 ⟨{0, 1, 2}, by decide, by simp⟩ fun s hs => by
      have hc : (sᶜ : Finset (Fin 5)).card = 2 := by rw [Finset.card_compl, hs]; decide
      have htot : ∑ i ∈ s, ![1, 0, -1, -1, (-4 : ℝ)] i + ∑ i ∈ sᶜ, ![1, 0, -1, -1, (-4 : ℝ)] i = -5 := by
        rw [Finset.sum_add_sum_compl, Fin.sum_univ_five]; simp; norm_num
      have hcompl_lb : -5 ≤ ∑ i ∈ sᶜ, ![1, 0, -1, -1, (-4 : ℝ)] i := by
        have h1 : ∀ i j : Fin 5, i ≠ j → -5 ≤ ![1, 0, -1, -1, (-4 : ℝ)] i + ![1, 0, -1, -1, (-4 : ℝ)] j := by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
        obtain ⟨i, j, hij, hs_eq⟩ := Finset.card_eq_two.mp hc
        rw [hs_eq, Finset.sum_pair hij]; exact h1 i j hij
      linarith
  · exact topSum_fin5_eq _ 4 (by omega) (-1) ⟨{0, 1, 2, 3}, by decide, by simp⟩ fun s hs => by
      have hc : (sᶜ : Finset (Fin 5)).card = 1 := by rw [Finset.card_compl, hs]; decide
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
      have htot : ∑ i ∈ s, ![1, 0, -1, -1, (-4 : ℝ)] i + ![1, 0, -1, -1, (-4 : ℝ)] j = -5 := by
        rw [← Finset.sum_singleton (f := ![1, 0, -1, -1, (-4 : ℝ)]) j, ← hj, Finset.sum_add_sum_compl,
          Fin.sum_univ_five]; simp; norm_num
      have : -4 ≤ ![1, 0, -1, -1, (-4 : ℝ)] j := by fin_cases j <;> norm_num
      linarith
  · exact topSum_fin5_eq _ 5 (by omega) (-5) ⟨Finset.univ, rfl, by rw [Fin.sum_univ_five]; simp; norm_num⟩ fun s hs => by
      have := Finset.eq_univ_of_card s (by simpa using hs)
      subst this; rw [Fin.sum_univ_five]; simp; norm_num

private lemma nonempty_card_fin5 {m : ℕ} (hm : m ≤ 5) :
    Nonempty {s : Finset (Fin 5) // s.card = m} := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 5))) (by simpa using hm)
  exact ⟨⟨s, hs⟩⟩

private lemma topSum_zero (lam : Fin 5 → ℝ) : topSum lam 0 = 0 :=
  topSum_fin5_eq lam 0 (by omega) 0 ⟨∅, rfl, rfl⟩ fun s hs => by rw [Finset.card_eq_zero.mp hs]; simp

private lemma topSum_v0mmm (m : ℕ) (hm : m ≤ 5) :
    topSum ![0, -1, -1, -1, (-4 : ℝ)] m ≤ 0 := by
  haveI := nonempty_card_fin5 hm
  unfold topSum
  refine ciSup_le fun s => ?_
  calc ∑ i ∈ s.1, ![0, -1, -1, -1, (-4 : ℝ)] i
      ≤ ∑ i ∈ s.1, (0 : ℝ) := Finset.sum_le_sum fun i _ => by fin_cases i <;> norm_num
_ = 0 := by simp

private lemma topSum_vmmmm (m : ℕ) (hm : m ≤ 5) :
    topSum ![-1, -1, -1, -1, (-4 : ℝ)] m ≤ if m = 0 then 0 else -1 := by
  by_cases hm0 : m = 0
  · subst hm0; simp [topSum_zero]
  · simp only [hm0, ↓reduceIte]
    haveI := nonempty_card_fin5 hm
    unfold topSum
    refine ciSup_le fun s => ?_
    have hpos : 0 < s.1.card := by rw [s.2]; omega
    calc ∑ i ∈ s.1, ![-1, -1, -1, -1, (-4 : ℝ)] i
        ≤ ∑ i ∈ s.1, (-1 : ℝ) := Finset.sum_le_sum fun i _ => by fin_cases i <;> norm_num
      _ = -(s.1.card : ℝ) := by simp
      _ ≤ -1 := by
        have : (1 : ℝ) ≤ (s.1.card : ℝ) := by exact_mod_cast hpos
        linarith

private lemma kaplanYorke_bounds (lam : Fin 5 → ℝ) :
    0 ≤ kaplanYorke lam ∧ kaplanYorke lam ≤ 5 := by
  let S := {d : ℝ | 0 ≤ d ∧ d ≤ (5 : ℕ) ∧
    0 ≤ topSum lam ⌊d⌋₊ + (d - ⌊d⌋₊) * (topSum lam (⌊d⌋₊ + 1) - topSum lam ⌊d⌋₊)}
  have h0 : (0 : ℝ) ∈ S := by simp [S, topSum_zero]
  have hbdd : BddAbove S := ⟨5, fun d hd => by exact_mod_cast hd.2.1⟩
  exact ⟨le_csSup hbdd h0, csSup_le ⟨0, h0⟩ fun d hd => by exact_mod_cast hd.2.1⟩

private lemma kaplanYorke_v1100 : kaplanYorke ![1, 1, 0, 0, (-4 : ℝ)] = 9 / 2 := by
  let lam : Fin 5 → ℝ := ![1, 1, 0, 0, -4]
  let S := {d : ℝ | 0 ≤ d ∧ d ≤ (5 : ℕ) ∧
    0 ≤ topSum lam ⌊d⌋₊ + (d - ⌊d⌋₊) * (topSum lam (⌊d⌋₊ + 1) - topSum lam ⌊d⌋₊)}
  have hmem : (9 / 2 : ℝ) ∈ S := by
    have hf : ⌊(9 / 2 : ℝ)⌋₊ = 4 := by
      exact (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [hf, topSum_v1100 4 (by omega), topSum_v1100 5 (by omega)]; norm_num
  have hbdd : BddAbove S := ⟨5, fun d hd => by exact_mod_cast hd.2.1⟩
  refine le_antisymm ?_ (le_csSup hbdd hmem)
  refine csSup_le ⟨9 / 2, hmem⟩ fun d hd => ?_
  have hd0 : 0 ≤ d := hd.1
  have hd5 : d ≤ 5 := by exact_mod_cast hd.2.1
  have hineq := hd.2.2
  by_cases hlt4 : d < 4
  · linarith
  · by_cases heq5 : d = 5
    · exfalso; subst heq5
      have hf : ⌊(5 : ℝ)⌋₊ = 5 := by exact (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
      rw [hf, topSum_v1100 5 (by omega)] at hineq; norm_num at hineq
    · have hf : ⌊d⌋₊ = 4 := (Nat.floor_eq_iff hd0).mpr ⟨by push_cast; linarith, by push_cast; linarith [lt_of_le_of_ne hd5 heq5]⟩
      rw [hf, topSum_v1100 4 (by omega), topSum_v1100 5 (by omega)] at hineq
      norm_num at hineq; linarith

private lemma kaplanYorke_v10mm_le : kaplanYorke ![1, 0, -1, -1, (-4 : ℝ)] ≤ 3 := by
  let lam : Fin 5 → ℝ := ![1, 0, -1, -1, -4]
  let S := {d : ℝ | 0 ≤ d ∧ d ≤ (5 : ℕ) ∧
    0 ≤ topSum lam ⌊d⌋₊ + (d - ⌊d⌋₊) * (topSum lam (⌊d⌋₊ + 1) - topSum lam ⌊d⌋₊)}
  have h0 : (0 : ℝ) ∈ S := by simp [S, topSum_zero]
  refine csSup_le ⟨0, h0⟩ fun d hd => ?_
  by_contra hgt; push Not at hgt
  have hd0 : 0 ≤ d := hd.1
  have hd5 : d ≤ 5 := by exact_mod_cast hd.2.1
  have hineq := hd.2.2
  by_cases hlt4 : d < 4
  · have hf : ⌊d⌋₊ = 3 := (Nat.floor_eq_iff hd0).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hf, topSum_v10mm 3 (by omega), topSum_v10mm 4 (by omega)] at hineq; norm_num at hineq; linarith
  · by_cases hlt5 : d < 5
    · have hf : ⌊d⌋₊ = 4 := (Nat.floor_eq_iff hd0).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hf, topSum_v10mm 4 (by omega), topSum_v10mm 5 (by omega)] at hineq; norm_num at hineq; linarith
    · have heq5 : d = 5 := le_antisymm hd5 (not_lt.mp hlt5)
      subst heq5
      have hf : ⌊(5 : ℝ)⌋₊ = 5 := (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
      rw [hf, topSum_v10mm 5 (by omega)] at hineq; norm_num at hineq

private lemma kaplanYorke_le_one_of_nonpos (lam : Fin 5 → ℝ)
    (h0 : ∀ m ≤ 5, topSum lam m ≤ 0) (h2 : ∀ m, 2 ≤ m → m ≤ 5 → topSum lam m < 0) :
    kaplanYorke lam ≤ 1 := by
  let S := {d : ℝ | 0 ≤ d ∧ d ≤ (5 : ℕ) ∧
    0 ≤ topSum lam ⌊d⌋₊ + (d - ⌊d⌋₊) * (topSum lam (⌊d⌋₊ + 1) - topSum lam ⌊d⌋₊)}
  have hmem0 : (0 : ℝ) ∈ S := by simp [S, topSum_zero]
  refine csSup_le ⟨0, hmem0⟩ fun d hd => ?_
  by_contra hgt; push Not at hgt
  have hd0 : 0 ≤ d := hd.1
  have hd5 : d ≤ 5 := by exact_mod_cast hd.2.1
  have hineq := hd.2.2
  by_cases hlt2 : d < 2
  · have hf : ⌊d⌋₊ = 1 := (Nat.floor_eq_iff hd0).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hf] at hineq
    have h1 := h0 1 (by omega)
    have h2' := h2 2 (by omega) (by omega)
    have hpos : 0 < d - (1 : ℝ) := by linarith
    have hle1 : d - (1 : ℝ) ≤ 1 := by linarith
    rw [Nat.cast_one] at hineq
    have hrew : topSum lam 1 + (d - 1) * (topSum lam 2 - topSum lam 1) =
        (2 - d) * topSum lam 1 + (d - 1) * topSum lam 2 := by ring
    rw [hrew] at hineq
    have ht1 : (2 - d) * topSum lam 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h1
    have ht2 : (d - 1) * topSum lam 2 < 0 := mul_neg_of_pos_of_neg hpos h2'
    linarith
  · by_cases heq5 : d = 5
    · subst heq5
      have hf : ⌊(5 : ℝ)⌋₊ = 5 := (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
      rw [hf] at hineq; simp only [Nat.cast_ofNat, sub_self, zero_mul, add_zero] at hineq; linarith [h2 5 (by omega) (by omega)]
    · have hfl_ge : 2 ≤ ⌊d⌋₊ := Nat.le_floor (by exact_mod_cast not_lt.mp hlt2)
      have hfl_lt : ⌊d⌋₊ < 5 := Nat.floor_lt hd0 |>.mpr (lt_of_le_of_ne hd5 heq5)
      have hf1 := h2 ⌊d⌋₊ hfl_ge (by omega)
      have hf2 := h2 (⌊d⌋₊ + 1) (by omega) (by omega)
      have hd_ge : (⌊d⌋₊ : ℝ) ≤ d := Nat.floor_le hd0
      have hd_lt : d - (⌊d⌋₊ : ℝ) < 1 := by linarith [Nat.lt_floor_add_one d]
      have hrew : topSum lam ⌊d⌋₊ + (d - (⌊d⌋₊ : ℝ)) * (topSum lam (⌊d⌋₊ + 1) - topSum lam ⌊d⌋₊) =
          (1 - (d - (⌊d⌋₊ : ℝ))) * topSum lam ⌊d⌋₊ + (d - (⌊d⌋₊ : ℝ)) * topSum lam (⌊d⌋₊ + 1) := by ring
      rw [hrew] at hineq
      have ht1 : (1 - (d - (⌊d⌋₊ : ℝ))) * topSum lam ⌊d⌋₊ < 0 := mul_neg_of_pos_of_neg (by linarith) hf1
      have ht2 : (d - (⌊d⌋₊ : ℝ)) * topSum lam (⌊d⌋₊ + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hf2)
      linarith

private lemma kaplanYorke_v0mmm_le : kaplanYorke ![0, -1, -1, -1, (-4 : ℝ)] ≤ 1 :=
  kaplanYorke_le_one_of_nonpos _ topSum_v0mmm fun m hm2 hm5 => by
    unfold topSum
    haveI : Nonempty {s : Finset (Fin 5) // s.card = m} := by
      have hc : m ≤ (Finset.univ : Finset (Fin 5)).card := by simpa using hm5
      obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq hc
      exact ⟨⟨s, hs⟩⟩
    obtain ⟨s, hs⟩ : ∃ s : {s : Finset (Fin 5) // s.card = m},
        (⨆ t : {s : Finset (Fin 5) // s.card = m}, ∑ i ∈ t.1, ![0, -1, -1, -1, (-4 : ℝ)] i) =
          ∑ i ∈ s.1, ![0, -1, -1, -1, (-4 : ℝ)] i := by
      have := Finite.exists_max (fun t : {s : Finset (Fin 5) // s.card = m} =>
        ∑ i ∈ t.1, ![0, -1, -1, -1, (-4 : ℝ)] i)
      obtain ⟨s, hs⟩ := this
      exact ⟨s, le_antisymm (ciSup_le hs) (le_ciSup_of_le (Finite.bddAbove_range _) s le_rfl)⟩
    rw [hs]
    have hcard : 2 ≤ s.1.card := by rw [s.2]; exact hm2
    have hne : (s.1.erase 0).Nonempty := by
      have : 1 ≤ (s.1.erase 0).card := by
        by_cases h0 : (0 : Fin 5) ∈ s.1
        · rw [Finset.card_erase_of_mem h0]; omega
        · rw [Finset.erase_eq_of_notMem h0]; omega
      exact Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hne
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    have hjs : j ∈ s.1 := (Finset.mem_erase.mp hj).2
    have hval : ![0, -1, -1, -1, (-4 : ℝ)] j ≤ -1 := by fin_cases j <;> simp_all <;> norm_num
    have hsplit : ∑ i ∈ s.1, ![0, -1, -1, -1, (-4 : ℝ)] i =
        ![0, -1, -1, -1, (-4 : ℝ)] j + ∑ i ∈ s.1.erase j, ![0, -1, -1, -1, (-4 : ℝ)] i :=
      (Finset.add_sum_erase s.1 _ hjs).symm
    have hrest : ∑ i ∈ s.1.erase j, ![0, -1, -1, -1, (-4 : ℝ)] i ≤ 0 :=
      le_trans (Finset.sum_le_sum (g := fun _ => (0 : ℝ)) fun i _ => by fin_cases i <;> norm_num) (by simp)
    linarith

private lemma kaplanYorke_vmmmm_le : kaplanYorke ![-1, -1, -1, -1, (-4 : ℝ)] ≤ 1 :=
  kaplanYorke_le_one_of_nonpos _
    (fun m hm => le_trans (topSum_vmmmm m hm) (by split_ifs <;> norm_num))
    (fun m hm2 hm5 => lt_of_le_of_lt (topSum_vmmmm m hm5) (by
      have : m ≠ 0 := by omega
      simp [this]))

private lemma localLyapunovDim_eq_of_perm (x : E 5) (v : Fin 5 → ℝ)
    (h : ∀ t : ℝ, 0 < t → ∃ σ : Equiv.Perm (Fin 5), ∀ i, ftle phi t x (σ i) = v i) :
    localLyapunovDim phi x = kaplanYorke v := by
  have hev : (fun t : ℝ => kaplanYorke (ftle phi t x)) =ᶠ[atTop] fun _ => kaplanYorke v := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    obtain ⟨σ, hσ⟩ := h t ht
    have hv : ftle phi t x ∘ σ = v := funext hσ
    have hts : ∀ m, topSum (ftle phi t x) m = topSum v m := fun m => by
      rw [← hv, topSum_comp_perm]
    simp only [kaplanYorke, hts]
  rw [localLyapunovDim, limsup_congr hev, limsup_const]

private lemma localLyapunovDim_le_five (x : E 5) : localLyapunovDim phi x ≤ 5 := by
  rw [localLyapunovDim]
  exact limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) fun t => (kaplanYorke_bounds _).1)
    (Eventually.of_forall fun t => (kaplanYorke_bounds _).2)

private lemma periodic_radius_and_zero {x : E 5} {T : ℝ} (hK : x ∈ K) (hT : 0 < T) (hfix : phi T x = x) :
    let r1 := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    let r2 := Real.sqrt (x 2 ^ 2 + x 3 ^ 2)
    (r1 = 0 ∨ r1 = Real.pi ∨ r1 = 2 * Real.pi) ∧
    (r2 = 0 ∨ r2 = Real.pi ∨ r2 = 2 * Real.pi) ∧
    (r1 = 0 ∨ r2 = 0) := by
  intro r1 r2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr1_le : r1 ≤ 2 * Real.pi := by
    nlinarith [hK.1, Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2), Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2)]
  have hr2_le : r2 ≤ 2 * Real.pi := by
    nlinarith [hK.2.1, Real.sq_sqrt (by positivity : 0 ≤ x 2 ^ 2 + x 3 ^ 2), Real.sqrt_nonneg (x 2 ^ 2 + x 3 ^ 2)]
  have hsq1 : psi T r1 = r1 := by
    have h1 := phi_coord_norm_sq T (x 0) (x 1) 1
    simp only [one_mul] at h1
    have h0' : (phi T x) 0 = x 0 := congrArg (fun v : E 5 => v 0) hfix
    have h1' : (phi T x) 1 = x 1 := congrArg (fun v : E 5 => v 1) hfix
    have : psi T r1 ^ 2 = r1 ^ 2 := by
      rw [← h1, show scale T (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) * (Real.cos T * x 0 - Real.sin T * x 1) = (phi T x) 0 from rfl,
          show scale T (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) * (Real.sin T * x 0 + Real.cos T * x 1) = (phi T x) 1 from rfl,
          h0', h1', Real.sq_sqrt (by positivity)]
    nlinarith [psi_nonneg (t := T) (r := r1), Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2)]
  have hsq2 : psi T r2 = r2 := by
    have h2 := phi_coord_norm_sq T (x 2) (x 3) (Real.sqrt 2)
    have h2' : (phi T x) 2 = x 2 := congrArg (fun v : E 5 => v 2) hfix
    have h3' : (phi T x) 3 = x 3 := congrArg (fun v : E 5 => v 3) hfix
    have : psi T r2 ^ 2 = r2 ^ 2 := by
      rw [← h2, show scale T (Real.sqrt (x 2 ^ 2 + x 3 ^ 2)) * (Real.cos (Real.sqrt 2 * T) * x 2 - Real.sin (Real.sqrt 2 * T) * x 3) = (phi T x) 2 from rfl,
          show scale T (Real.sqrt (x 2 ^ 2 + x 3 ^ 2)) * (Real.sin (Real.sqrt 2 * T) * x 2 + Real.cos (Real.sqrt 2 * T) * x 3) = (phi T x) 3 from rfl,
          h2', h3', Real.sq_sqrt (by positivity)]
    nlinarith [psi_nonneg (t := T) (r := r2), Real.sqrt_nonneg (x 2 ^ 2 + x 3 ^ 2)]
  have hf1 := (psi_fixed_iff hT (Real.sqrt_nonneg _) hr1_le).mp hsq1
  have hf2 := (psi_fixed_iff hT (Real.sqrt_nonneg _) hr2_le).mp hsq2
  refine ⟨hf1, hf2, ?_⟩
  by_contra hboth; push Not at hboth
  have hr1_pos : 0 < r1 := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hboth.1)
  have hr2_pos : 0 < r2 := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hboth.2)
  have hs1 : scale T r1 = 1 := by simp [scale, not_le.mpr hr1_pos, hsq1, ne_of_gt hr1_pos]
  have hs2 : scale T r2 = 1 := by simp [scale, not_le.mpr hr2_pos, hsq2, ne_of_gt hr2_pos]
  have hrot_id : ∀ a b θ : ℝ, a ^ 2 + b ^ 2 ≠ 0 →
      Real.cos θ * a - Real.sin θ * b = a → Real.sin θ * a + Real.cos θ * b = b →
      Real.cos θ = 1 ∧ Real.sin θ = 0 := fun a b θ hne hc1 hc2 => by
    have hcos_eq : (Real.cos θ - 1) * (a ^ 2 + b ^ 2) = 0 := by linear_combination a * hc1 + b * hc2
    have hsin_eq : Real.sin θ * (a ^ 2 + b ^ 2) = 0 := by linear_combination a * hc2 - b * hc1
    exact ⟨by linarith [(mul_eq_zero.mp hcos_eq).resolve_right hne],
           (mul_eq_zero.mp hsin_eq).resolve_right hne⟩
  have hr1_ne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2)]
  have hr2_ne : x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ x 2 ^ 2 + x 3 ^ 2)]
  have hc1 := hrot_id (x 0) (x 1) T hr1_ne
    (by have := congrArg (fun v : E 5 => v 0) hfix; dsimp [phi] at this; rw [hs1, one_mul] at this; exact this)
    (by have := congrArg (fun v : E 5 => v 1) hfix; dsimp [phi] at this; rw [hs1, one_mul] at this; exact this)
  have hc2 := hrot_id (x 2) (x 3) (Real.sqrt 2 * T) hr2_ne
    (by have := congrArg (fun v : E 5 => v 2) hfix; dsimp [phi] at this; rw [hs2, one_mul] at this; exact this)
    (by have := congrArg (fun v : E 5 => v 3) hfix; dsimp [phi] at this; rw [hs2, one_mul] at this; exact this)
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff T).mp hc1.1
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (Real.sqrt 2 * T)).mp hc2.1
  have hk_ne : (k : ℝ) ≠ 0 := by
    intro hk0; rw [hk0] at hk; simp at hk; linarith
  have hrat : Real.sqrt 2 = ((m : ℚ) / (k : ℚ) : ℚ) := by
    push_cast
    have hmul : Real.sqrt 2 * (k * (2 * Real.pi)) = m * (2 * Real.pi) := by rw [hk, hm]
    have h2pi : 2 * Real.pi ≠ 0 := by linarith
    have : Real.sqrt 2 * k = m := by nlinarith
    field_simp [hk_ne]; linarith
  exact irrational_sqrt_two ⟨(m : ℚ) / (k : ℚ), hrat.symm⟩

private lemma eq_zero_of_F_eq_zero {x : E 5} (hx : F x = 0) : x = 0 := by
  have h0 : hRad (x 0 ^ 2 + x 1 ^ 2) * x 0 - x 1 = 0 := congrArg (fun v : E 5 => v 0) hx
  have h1 : hRad (x 0 ^ 2 + x 1 ^ 2) * x 1 + x 0 = 0 := congrArg (fun v : E 5 => v 1) hx
  have h2 : hRad (x 2 ^ 2 + x 3 ^ 2) * x 2 - Real.sqrt 2 * x 3 = 0 := congrArg (fun v : E 5 => v 2) hx
  have h3 : hRad (x 2 ^ 2 + x 3 ^ 2) * x 3 + Real.sqrt 2 * x 2 = 0 := congrArg (fun v : E 5 => v 3) hx
  have h4 : -4 * x 4 = 0 := congrArg (fun v : E 5 => v 4) hx
  have hx01 : x 0 ^ 2 + x 1 ^ 2 = 0 := by linear_combination x 0 * h1 - x 1 * h0
  have hx23 : Real.sqrt 2 * (x 2 ^ 2 + x 3 ^ 2) = 0 := by linear_combination x 2 * h3 - x 3 * h2
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hx23' : x 2 ^ 2 + x 3 ^ 2 = 0 := (mul_eq_zero.mp hx23).resolve_left (ne_of_gt hs2)
  ext i; fin_cases i <;> dsimp <;> change _ = (0 : ℝ) <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_eden_s_conjecture_nonempty.main) := by
  intro hmain
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨x, hxK, hxstat, hxdim⟩ := hmain 5 F phi K contDiff_F phi_zero phi_add hasDerivAt_phi isGlobalAttractor_K
  let x0 : E 5 := vec5 Real.pi 0 Real.pi 0 0
  have hx0K : x0 ∈ K := ⟨by simp [x0]; nlinarith, by simp [x0]; nlinarith, rfl⟩
  have hdim_x0 : localLyapunovDim phi x0 = 9 / 2 := by
    rw [localLyapunovDim_eq_of_perm x0 ![1, 1, 0, 0, -4] (fun t ht => by
      have hr1 : Real.sqrt (x0 0 ^ 2 + x0 1 ^ 2) = Real.pi := by simp [x0, Real.sqrt_sq (le_of_lt hpi)]
      have hr2 : Real.sqrt (x0 2 ^ 2 + x0 3 ^ 2) = Real.pi := by simp [x0, Real.sqrt_sq (le_of_lt hpi)]
      obtain ⟨σ, hσ⟩ := ftle_eq_perm t ht x0 (Or.inr (Or.inl hr1)) (Or.inr (Or.inl hr2))
      have hswap : ∃ τ : Equiv.Perm (Fin 5), ∀ i, ![1, 0, 1, 0, (-4 : ℝ)] (τ i) = ![1, 1, 0, 0, (-4 : ℝ)] i :=
        ⟨Equiv.swap 1 2, fun i => by fin_cases i <;> simp [Equiv.swap_apply_def]⟩
      obtain ⟨τ, hτ⟩ := hswap
      refine ⟨τ.trans σ, fun i => ?_⟩
      simp only [Equiv.trans_apply]
      have := hσ (τ i)
      simp only [hr1, hr2, radLogEig, ne_of_gt hpi, ↓reduceIte] at this
      rw [this, hτ i])]
    exact kaplanYorke_v1100
  have hsup_ge : 9 / 2 ≤ sSup (localLyapunovDim phi '' K) := by
    rw [← hdim_x0]
    exact le_csSup ⟨5, by rintro _ ⟨y, _, rfl⟩; exact localLyapunovDim_le_five y⟩ ⟨x0, hx0K, rfl⟩
  have hdim_x_le : localLyapunovDim phi x ≤ 3 := by
    have hcase : ∀ (r1 r2 : ℝ),
        r1 = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) → r2 = Real.sqrt (x 2 ^ 2 + x 3 ^ 2) →
        (r1 = 0 ∨ r1 = Real.pi ∨ r1 = 2 * Real.pi) →
        (r2 = 0 ∨ r2 = Real.pi ∨ r2 = 2 * Real.pi) →
        (r1 = 0 ∨ r2 = 0) → localLyapunovDim phi x ≤ 3 := by
      intro r1 r2 hr1eq hr2eq hf1 hf2 hzero
      subst hr1eq hr2eq
      rcases hf1 with h1 | h1 | h1 <;> rcases hf2 with h2 | h2 | h2
      · rw [localLyapunovDim_eq_of_perm x ![-1, -1, -1, -1, -4] (fun t ht => by
          obtain ⟨σ, hσ⟩ := ftle_eq_perm t ht x (Or.inl h1) (Or.inl h2)
          refine ⟨σ, fun i => ?_⟩
          have := hσ i; simp only [h1, h2, radLogEig, ↓reduceIte] at this
          rw [this])]
        linarith [kaplanYorke_vmmmm_le]
      · rw [localLyapunovDim_eq_of_perm x ![1, 0, -1, -1, -4] (fun t ht => by
          obtain ⟨σ, hσ⟩ := ftle_eq_perm t ht x (Or.inl h1) (Or.inr (Or.inl h2))
          let τ : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 1 3
          refine ⟨τ.trans σ, fun i => ?_⟩
          have := hσ (τ i); simp only [h1, h2, radLogEig, ne_of_gt hpi, ↓reduceIte] at this
          rw [Equiv.trans_apply, this]; fin_cases i <;> simp [τ, Equiv.swap_apply_def])]
        exact kaplanYorke_v10mm_le
      · rw [localLyapunovDim_eq_of_perm x ![0, -1, -1, -1, -4] (fun t ht => by
          obtain ⟨σ, hσ⟩ := ftle_eq_perm t ht x (Or.inl h1) (Or.inr (Or.inr h2))
          let τ : Equiv.Perm (Fin 5) := Equiv.swap 0 3
          refine ⟨τ.trans σ, fun i => ?_⟩
          have := hσ (τ i)
          simp only [h1, h2, radLogEig, show 2 * Real.pi ≠ 0 by linarith,
            show 2 * Real.pi ≠ Real.pi by linarith, ↓reduceIte] at this
          rw [Equiv.trans_apply, this]; fin_cases i <;> simp [τ, Equiv.swap_apply_def])]
        linarith [kaplanYorke_v0mmm_le]
      · rw [localLyapunovDim_eq_of_perm x ![1, 0, -1, -1, -4] (fun t ht => by
          obtain ⟨σ, hσ⟩ := ftle_eq_perm t ht x (Or.inr (Or.inl h1)) (Or.inl h2)
          refine ⟨σ, fun i => ?_⟩
          have := hσ i; simp only [h1, h2, radLogEig, ne_of_gt hpi, ↓reduceIte] at this
          rw [this])]
        exact kaplanYorke_v10mm_le
      · exfalso; rcases hzero with h | h <;> linarith
      · exfalso; rcases hzero with h | h <;> linarith
      · rw [localLyapunovDim_eq_of_perm x ![0, -1, -1, -1, -4] (fun t ht => by
          obtain ⟨σ, hσ⟩ := ftle_eq_perm t ht x (Or.inr (Or.inr h1)) (Or.inl h2)
          let τ : Equiv.Perm (Fin 5) := Equiv.swap 0 1
          refine ⟨τ.trans σ, fun i => ?_⟩
          have := hσ (τ i)
          simp only [h1, h2, radLogEig, show 2 * Real.pi ≠ 0 by linarith,
            show 2 * Real.pi ≠ Real.pi by linarith, ↓reduceIte] at this
          rw [Equiv.trans_apply, this]; fin_cases i <;> simp [τ, Equiv.swap_apply_def])]
        linarith [kaplanYorke_v0mmm_le]
      · exfalso; rcases hzero with h | h <;> linarith
      · exfalso; rcases hzero with h | h <;> linarith
    rcases hxstat with hFx | ⟨_, ⟨T, hT, hfix⟩, _⟩
    · have hx0' := eq_zero_of_F_eq_zero hFx
      subst hx0'
      exact hcase 0 0 (by simp) (by simp) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · have ⟨hf1, hf2, hz⟩ := periodic_radius_and_zero hxK hT hfix
      exact hcase _ _ rfl rfl hf1 hf2 hz
  linarith
