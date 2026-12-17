import OMAStatements.S_mo_365457

open OMA.S_mo_365457

lemma OMA.straightAngle {k a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    comparisonAngle k a b (a + b) = Real.pi := by
  have hd : 0 < Real.sinh (k * a) * Real.sinh (k * b) :=
    mul_pos (Real.sinh_pos_iff.2 (mul_pos hk ha)) (Real.sinh_pos_iff.2 (mul_pos hk hb))
  rw [comparisonAngle, mul_add, Real.cosh_add, Real.arccos_eq_pi]
  apply (div_le_iff₀ hd).2
  ring_nf
  rfl

lemma OMA.splitAngle {k a c : ℝ} (hk : 0 < k) (ha : 0 < a) (hc : 0 < c) :
    0 < comparisonAngle k a a c := by
  have hs : 0 < Real.sinh (k * a) := Real.sinh_pos_iff.2 (mul_pos hk ha)
  have hcos : 1 < Real.cosh (k * c) := Real.one_lt_cosh.2 (mul_pos hk hc).ne'
  rw [comparisonAngle, Real.arccos_pos, div_lt_iff₀ (mul_pos hs hs), ← sq, ← sq]
  linarith [Real.cosh_sq_sub_sinh_sq (k * a)]

lemma OMA.noDoubleContact {X : Type} [MetricSpace X] {B : Set X} [Nonempty B]
    (hB : IsClosed B) {k : ℝ} (hk : 0 < k) (hcmp : FourPointComparison (Double B) k)
    {p x y : X} (hp : p ∈ B) (hx : x ∉ B) (hy : y ∉ B)
    (hline : dist x y = dist p x + dist p y) : False := by
  let i : Isometry (Subtype.val : B → X) := isometry_subtype_coe
  let L : X → Double B := Metric.toGlueL i i
  let R : X → Double B := Metric.toGlueR i i
  have hL (u v : X) : dist (L u) (L v) = dist u v :=
    (Metric.toGlueL_isometry i i).dist_eq u v
  have hR (u v : X) : dist (R u) (R v) = dist u v :=
    (Metric.toGlueR_isometry i i).dist_eq u v
  have hjoin : L p = R p := congrFun (Metric.toGlue_commute i i) (⟨p, hp⟩ : B)
  have hmix (u v : X) : dist (L u) (R v) = (⨅ b : B, dist u (b : X) + dist v (b : X)) := by
    change (⨅ b : B, dist u (b : X) + dist v (b : X)) + 0 = _
    exact add_zero _
  have hpx : 0 < dist p x := dist_pos.mpr (fun h => hx (h ▸ hp))
  have hpy : 0 < dist p y := dist_pos.mpr (fun h => hy (h ▸ hp))
  have hpz : dist (L p) (R x) = dist p x := by rw [hjoin, hR]
  have hyz : dist (L y) (R x) = dist p y + dist p x := by
    apply le_antisymm
    · calc
        dist (L y) (R x) ≤ dist (L y) (L p) + dist (L p) (R x) := dist_triangle _ _ _
        _ = _ := by rw [hL, hpz, dist_comm y p]
    · rw [add_comm, ← hline, dist_comm x y, hmix]
      exact le_ciInf (fun b => by simpa only [dist_comm x (b : X)] using dist_triangle y (b : X) x)
  have hzx : 0 < dist (R x) (L x) := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hB.isOpen_compl x hx
    rw [dist_comm, hmix]
    refine hε.trans_le (le_ciInf (fun b => ?_))
    have hb : ε ≤ dist x (b : X) := le_of_not_gt (fun h =>
      (hball (Metric.mem_ball.mpr ((dist_comm x (b : X)) ▸ h))) b.property)
    exact hb.trans (le_add_of_nonneg_right dist_nonneg)
  have h := hcmp (L p) (L x) (L y) (R x)
    (by rwa [hL]) (by rwa [hL]) (hpz.symm ▸ hpx)
  rw [hL p x, hL p y, hL x y, hpz, hyz, hline,
    OMA.straightAngle hk hpx hpy, OMA.straightAngle hk hpy hpx] at h
  linarith [OMA.splitAngle hk hpx hzx]

theorem OMA.solution : type_of% @OMA.S_mo_365457.main := by
  intro X m B hB hc h γ hg h0 h1 t ht hp
  obtain ⟨k, hk, hcmp⟩ := h
  have ha := hg t ht 0 (by norm_num [Set.mem_Icc])
  have hb := hg t ht 1 (by norm_num [Set.mem_Icc])
  rw [sub_zero, abs_of_nonneg ht.1] at ha
  rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at hb
  apply OMA.noDoubleContact hc hk hcmp hp h0 h1
  calc
    dist (γ 0) (γ 1) = t * dist (γ 0) (γ 1) + -(t - 1) * dist (γ 0) (γ 1) := by ring
    _ = _ := by rw [← ha, ← hb]