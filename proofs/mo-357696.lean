import OMAStatements.S_mo_357696
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.AbsMax

open OMA.S_mo_357696 Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal BigOperators Pointwise

noncomputable local instance : MeasurableSpace Plane := borel Plane
local instance : BorelSpace Plane := ⟨rfl⟩

lemma oma_root (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (closedBall 0 1))
    (h : ∀ w ∈ sphere (0 : ℂ) 1, ‖g 0‖ < ‖g w‖) : ∃ w ∈ ball 0 1, g w = 0 := by
  by_contra! hno
  have hn : ∀ w ∈ closedBall (0 : ℂ) 1, g w ≠ 0 := by
    intro w hw
    rcases (le_iff_lt_or_eq.mp (mem_closedBall.mp hw)) with hl | he
    · exact hno w (mem_ball.mpr hl)
    · exact norm_pos_iff.mp ((norm_nonneg _).trans_lt (h w (mem_sphere.mpr he)))
  obtain ⟨y, hy, hm⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    ⟨0, mem_closedBall_self (by norm_num)⟩ hg.continuousOn.norm
  have hyb : y ∈ ball (0 : ℂ) 1 := by
    rcases (le_iff_lt_or_eq.mp (mem_closedBall.mp hy)) with hl | he
    · exact mem_ball.mpr hl
    · exact False.elim ((not_lt_of_ge (hm (a := 0) (mem_closedBall_self (by norm_num)))) (h y (mem_sphere.mpr he)))
  have hi : DifferentiableOn ℂ (fun w => (g w)⁻¹) (closedBall 0 1) :=
    fun w hw => (hg w hw).inv (hn w hw)
  have hb : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hd : DiffContOnCl ℂ (fun w => (g w)⁻¹) (ball 0 1) := by
    refine ⟨hi.mono hb, ?_⟩
    rw [closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]
    exact hi.continuousOn
  have hm' : IsMaxOn (norm ∘ fun w => (g w)⁻¹) (ball 0 1) y := by
    intro w hw
    change ‖(g w)⁻¹‖ ≤ ‖(g y)⁻¹‖
    simp only [norm_inv]
    exact inv_anti₀ (norm_pos_iff.mpr (hn y hy)) (hm (hb hw))
  have he := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hd hyb hm'
  rw [closure_ball _ (by norm_num : (1:ℝ) ≠ 0)] at he
  have h1 := he (x := (1:ℂ)) (by simp [mem_closedBall])
  have h0 := he (x := (0:ℂ)) (by simp [mem_closedBall])
  simp only [norm_inv, Function.comp_apply] at h1 h0
  exact (ne_of_lt (h 1 (by simp))) (inv_injective (h0.trans h1.symm))

lemma oma_uniform {F : ℝ → Plane → ℂ} {R B ε : ℝ} (hB : B < R) (he : 0 < ε)
    (hc : ContinuousOn (fun q : ℝ × Plane => F q.1 q.2) (Ico 0 1 ×ˢ ball 0 R)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ closedBall 0 B, ‖F t z - F 0 z‖ < ε := by
  have hs : Icc (0:ℝ) (1/2) ×ˢ closedBall (0:Plane) B ⊆ Ico 0 1 ×ˢ ball 0 R := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    exact ⟨⟨ht.1, ht.2.trans_lt (by norm_num)⟩, mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hB)⟩
  have hu := (isCompact_Icc.prod (isCompact_closedBall (0:Plane) B)).uniformContinuousOn_of_continuous (hc.mono hs)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < min δ (1/2) :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_min hδ (by norm_num)))
  filter_upwards [hlt, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  intro z hz
  have htp := lt_min_iff.mp ht
  simpa only [dist_eq_norm] using hd (x := (t,z)) (y := (0,z))
    ⟨⟨ht0.le, htp.2.le⟩, hz⟩ ⟨⟨le_rfl, by norm_num⟩, hz⟩
    (by simpa [Prod.dist_eq, Real.dist_eq, abs_of_pos ht0, max_eq_left ht0.le] using htp.1)

lemma oma_cauchy {f : Plane → ℂ} {z : Plane} {r : ℝ≥0} {B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hd : ∀ x ∈ closedBall z r, DifferentiableAt ℂ f x)
    (hb : ∀ x ∈ closedBall z r, ‖f x‖ ≤ B) : ‖fderiv ℂ f z‖ ≤ B / r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hB r.coe_nonneg)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let u := (↑‖v‖ : ℂ)⁻¹ • v
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hun : ‖u‖ = 1 := by simp [u, norm_smul, Complex.norm_real, hnv.ne']
  have huv : (↑‖v‖ : ℂ) • u = v := by simp [u, smul_smul, hnv.ne']
  let L : ℂ →L[ℂ] Plane := (1 : ℂ →L[ℂ] ℂ).smulRight u
  let g := fun w : ℂ => f (z + L w)
  have hs (w : ℂ) (hw : w ∈ closedBall (0:ℂ) r) : z + L w ∈ closedBall z r := by
    simpa [mem_closedBall, dist_eq_norm, L, norm_smul, hun] using hw
  have hg : DifferentiableOn ℂ g (closedBall 0 r) := by
    intro w hw
    exact ((hd _ (hs w hw)).comp w ((differentiableAt_const (c := z)).add L.differentiableAt)).differentiableWithinAt
  have hp := (hg.hasFPowerSeriesOnBall hr).hasFPowerSeriesAt.hasFDerivAt
  have hlin : HasFDerivAt (fun w : ℂ => z + L w) L 0 := by
    have hh : ((fun _ : ℂ => z) + ⇑L) = (fun w : ℂ => z + L w) := rfl
    have ht : HasFDerivAt ((fun _ : ℂ => z) + ⇑L) (0 + L) 0 :=
      (hasFDerivAt_const z (0:ℂ)).add L.hasFDerivAt
    rwa [zero_add, hh] at ht
  have hzd : HasFDerivAt f (fderiv ℂ f z) ((fun w : ℂ => z + L w) 0) := by
    simpa only [map_zero, add_zero] using (hd z (mem_closedBall_self r.coe_nonneg)).hasFDerivAt
  have hEq : fderiv ℂ f z u = cauchyPowerSeries g 0 r 1 (fun _ => 1) := by
    have hcomp' : HasFDerivAt g ((fderiv ℂ f z).comp L) 0 := hzd.comp 0 hlin
    have he := congrArg (fun D : ℂ →L[ℂ] ℂ => D 1) (hcomp'.fderiv.symm.trans hp.fderiv)
    have hv : (![1] : Fin 1 → ℂ) = fun _ => 1 := by funext i; fin_cases i; rfl
    simpa [L, hv] using he
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    (f := fun θ => ‖g (circleMap 0 r θ)‖) (C := B) (fun θ _ => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      apply hb _ (hs _ _)
      exact sphere_subset_closedBall (circleMap_mem_sphere _ r.coe_nonneg _))
  have hpB : ‖cauchyPowerSeries g 0 r 1‖ ≤ B / (r:ℝ) := by
    refine (norm_cauchyPowerSeries_le g 0 r 1).trans ?_
    simp only [pow_one, abs_of_nonneg r.coe_nonneg, sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hI ⊢
    calc
      _ ≤ ((2 * Real.pi)⁻¹ * (B * (2 * Real.pi))) * (r:ℝ)⁻¹ := by
        gcongr
        exact (le_abs_self _).trans hI
      _ = B / (r:ℝ) := by rw [div_eq_mul_inv]; field_simp
  conv_lhs => rw [← huv, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hnv.le, hEq]
  rw [mul_comm (B / _)]
  exact mul_le_mul_of_nonneg_left ((by simp : ‖(cauchyPowerSeries g 0 r 1) (fun _ => 1)‖ ≤ ‖cauchyPowerSeries g 0 r 1‖).trans hpB) hnv.le

lemma oma_leading {f : Plane → ℂ} {R : ℝ} (hR : 0 < R) (ha : AnalyticAt ℂ f 0)
    (hz : f 0 = 0) (hd : fderiv ℂ f 0 = 0)
    (hi : ∀ z ∈ ball (0:Plane) R, f z = 0 → fderiv ℂ f z = 0 → z = 0) :
    ∃ (n : ℕ) (Q : Plane → ℂ) (M C ρ : ℝ), 2 ≤ n ∧ Continuous Q ∧
      (∃ v, Q v ≠ 0) ∧ (∀ a : ℂ, ∀ z, Q (a • z) = a ^ n * Q z) ∧
      0 ≤ M ∧ 0 < C ∧ 0 < ρ ∧ (∀ z, ‖Q z‖ ≤ M * ‖z‖ ^ n) ∧
      (∀ z, ‖z‖ < ρ → ‖f z - Q z‖ ≤ C * ‖z‖ ^ (n+1)) := by
  classical
  obtain ⟨p, hp⟩ := ha
  let q (n : ℕ) (z : Plane) := p n (fun _ => z)
  have hex : ∃ n, ∃ z, q n z ≠ 0 := by
    by_contra! hn
    have hev : f =ᶠ[𝓝 (0:Plane)] (fun _ => 0) := by
      filter_upwards [hp.eventually_hasSum_sub] with z hz'
      have hs : HasSum (fun n => q n (z - 0)) (f z) := hz'
      simp only [hn] at hs
      exact hs.unique hasSum_zero
    obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp hev
    let z : Plane := (min e R / 2 : ℝ) • (PiLp.single 2 (0 : Fin 2) (1:ℂ) : Plane)
    have hnz : z ≠ 0 := smul_ne_zero (by positivity) (by simp)
    have hnorm : ‖z‖ = min e R / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
    have hzr : z ∈ ball (0:Plane) R := by rw [mem_ball_zero_iff, hnorm]; linarith [min_le_right e R]
    have hze : z ∈ ball (0:Plane) e := by rw [mem_ball_zero_iff, hnorm]; linarith [min_le_left e R]
    have hloc : f =ᶠ[𝓝 z] (fun _ => 0) := mem_of_superset (isOpen_ball.mem_nhds hze) hball
    exact hnz (hi z hzr (hball hze) (by rw [hloc.fderiv_eq]; simp))
  let n := Nat.find hex
  have hbefore : ∀ i < n, ∀ z, q i z = 0 := by
    intro i hi' z
    by_contra h
    exact (Nat.find_min hex hi') ⟨z,h⟩
  have h0 (z : Plane) : q 0 z = 0 := (hp.coeff_zero _).trans hz
  have h1 (z : Plane) : q 1 z = 0 := by
    have h := congrArg (fun L : Plane →L[ℂ] ℂ => L z) (hp.hasFDerivAt.fderiv.symm.trans hd)
    have he : (![z] : Fin 1 → Plane) = fun _ => z := by funext i; fin_cases i; rfl
    simpa [q, he] using h
  have hn : 2 ≤ n := by
    have h' : ∃ z, q n z ≠ 0 := Nat.find_spec hex
    obtain ⟨z, hz'⟩ := h'
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with h | h | h
    · exact False.elim (hz' (h ▸ h0 z))
    · exact False.elim (hz' (h ▸ h1 z))
    · exact h
  have hpq (z : Plane) : p.partialSum (n+1) z = q n z := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]
    rw [Finset.sum_eq_zero (fun i hi => hbefore i (Finset.mem_range.mp hi) z), zero_add]
  obtain ⟨C, hCp, hC⟩ := (hp.isBigO_sub_partialSum_pow (n+1)).exists_pos
  obtain ⟨ρ, hρ, hbound⟩ := Metric.mem_nhds_iff.mp hC.bound
  refine ⟨n, q n, ‖p n‖, C, ρ, hn, ?_, Nat.find_spec hex, ?_, norm_nonneg _, hCp, hρ, ?_, ?_⟩
  · exact (p n).cont.comp (continuous_pi fun _ => continuous_id)
  · intro a z
    simp [q, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  · intro z
    simpa [q] using (p n).le_opNorm (fun _ => z)
  · intro z hz'
    have h := hbound (mem_ball_zero_iff.mpr hz')
    change ‖f (0+z) - p.partialSum (n+1) z‖ ≤ C * ‖‖z‖ ^ (n+1)‖ at h
    simpa [hpq, Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) _)] using h

lemma oma_covec (v : Plane) (hv : v ≠ 0) :
    ∃ (L : Plane →L[ℂ] ℂ) (u : Plane), L v = 0 ∧ L u = 1 := by
  let p (i : Fin 2) : Plane →L[ℂ] ℂ := EuclideanSpace.proj i
  have hex : ∃ i, p i v ≠ 0 := by
    by_contra! hn
    apply hv
    ext i
    exact hn i
  obtain ⟨i, hi⟩ := hex
  let j : Fin 2 := if i = 0 then 1 else 0
  have hji : j ≠ i := by fin_cases i <;> simp [j]
  let u : Plane := PiLp.single 2 j 1
  have hpi : p i u = 0 := PiLp.single_eq_of_ne (β := fun _ : Fin 2 => ℂ) 2 hji.symm 1
  have hpj : p j u = 1 := PiLp.single_eq_same 2 j 1
  refine ⟨p j - (p j v / p i v) • p i, u, ?_, ?_⟩
  · simp [smul_eq_mul, div_mul_cancel₀ _ hi]
  · simp [hpj, hpi]

lemma oma_gap {n : ℕ} {Q : Plane → ℂ} {u v : Plane} (hn : 0 < n) (hq : Continuous Q)
    (hs : ∀ a : ℂ, ∀ z, Q (a • z) = a ^ n * Q z) (hv : Q v ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x : ℂ, ‖x‖ < δ →
      ‖Q (x • u)‖ < ‖Q v‖/4 ∧ ∀ w : ℂ, ‖w‖ = 1 → ‖Q v‖ * (3/4) < ‖Q (x • u + w • v)‖ := by
  have hz : Q 0 = 0 := by simpa [zero_pow hn.ne'] using hs 0 v
  have hpos : 0 < ‖Q v‖/4 := by positivity
  have hsm : ∀ᶠ x : ℂ in 𝓝 0, ‖Q (x • u)‖ < ‖Q v‖/4 := by
    have h : Continuous (fun x : ℂ => ‖Q (x • u)‖) := (hq.comp (continuous_id.smul continuous_const)).norm
    apply (h.continuousAt.eventually (gt_mem_nhds ?_))
    simpa [hz] using hpos
  have hlg : ∀ᶠ x : ℂ in 𝓝 0, ‖Q v‖ * (3/4) < ‖Q (x • u + v)‖ := by
    have h : Continuous (fun x : ℂ => ‖Q (x • u + v)‖) := (hq.comp ((continuous_id.smul continuous_const).add continuous_const)).norm
    apply h.continuousAt.eventually (lt_mem_nhds ?_)
    simp only [zero_smul, zero_add]
    linarith [norm_pos_iff.mpr hv]
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp (hsm.and hlg)
  refine ⟨min e 1, lt_min he zero_lt_one, min_le_right .., ?_⟩
  intro x hx
  have hex : x ∈ ball (0:ℂ) e := mem_ball_zero_iff.mpr (hx.trans_le (min_le_left ..))
  refine ⟨(hball hex).1, ?_⟩
  intro w hw
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have hwy : ‖w⁻¹ * x‖ = ‖x‖ := by simp [norm_inv, hw]
  have hb : w⁻¹*x ∈ ball (0:ℂ) e := by rw [mem_ball_zero_iff, hwy]; exact mem_ball_zero_iff.mp hex
  have heq : w • ((w⁻¹*x) • u + v) = x • u + w • v := by simp [smul_add, smul_smul, hw0]
  rw [← heq, hs, norm_mul, norm_pow, hw, one_pow, one_mul]
  exact (hball hb).2

lemma oma_cover {f : Plane → ℂ} {u v : Plane} {L : Plane →L[ℂ] ℂ}
    (hu : L u = 1) (hv : L v = 0) {n : ℕ} {Q : Plane → ℂ} {δ K r R : ℝ}
    (hr : 0 < r) (hδ : δ ≤ 1) (hK : ‖u‖ + ‖v‖ ≤ K) (hrR : K*r < R)
    (hd : ∀ z ∈ ball (0:Plane) R, DifferentiableAt ℂ f z)
    (hgap : ∀ x : ℂ, ‖x‖ < δ →
      ‖Q (x • u)‖ < ‖Q v‖/4 ∧ ∀ w : ℂ, ‖w‖ = 1 → ‖Q v‖ * (3/4) < ‖Q (x • u + w • v)‖)
    (he : ∀ z : Plane, ‖z‖ ≤ K → ‖f ((r:ℂ) • z) - (r:ℂ)^n * Q z‖ ≤ ‖Q v‖/8 * r^n) :
    r • {x : ℂ | δ/2 < ‖x‖ ∧ ‖x‖ < δ} ⊆ L ''
      {z : Plane | (z ∈ closedBall (0:Plane) (K*r) ∧ f z = 0) ∧ δ*r/2 < ‖L z‖ ∧ ‖L z‖ < δ*r} := by
  rintro y ⟨x, hx, rfl⟩
  change δ/2 < ‖x‖ ∧ ‖x‖ < δ at hx
  let g (w : ℂ) := f ((r:ℂ) • (x • u + w • v))
  have hsize (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖x • u + w • v‖ ≤ K := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h := mul_le_mul_of_nonneg_right (hx.2.le.trans hδ) (norm_nonneg u)
    have h' := mul_le_mul_of_nonneg_right hw (norm_nonneg v)
    linarith
  have hball (w : ℂ) (hw : ‖w‖ ≤ 1) : (r:ℂ) • (x • u + w • v) ∈ closedBall (0:Plane) (K*r) := by
    rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm K]
    exact mul_le_mul_of_nonneg_left (hsize w hw) hr.le
  have hdiff : DifferentiableOn ℂ g (closedBall 0 1) := by
    intro w hw
    have hw' := hball w (mem_closedBall_zero_iff.mp hw)
    have hm := mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw').trans_lt hrR)
    let T : ℂ →L[ℂ] Plane := (r:ℂ) • (1 : ℂ →L[ℂ] ℂ).smulRight v
    have hlin : DifferentiableAt ℂ (fun w : ℂ => (r:ℂ) • (x • u + w • v)) w := by
      have hf : (fun w : ℂ => (r:ℂ) • (x • u + w • v)) = (fun _ => (r:ℂ) • (x • u)) + ⇑T := by
        funext y
        simp [T, smul_add]
      rw [hf]
      exact (differentiableAt_const _).add T.differentiableAt
    exact ((hd _ hm).comp w hlin).differentiableWithinAt
  obtain ⟨w, hw, hroot⟩ := oma_root g hdiff (fun w hw => by
    have hw' : ‖w‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hw
    have h0 : ‖g 0 - (r:ℂ)^n * Q (x • u)‖ ≤ ‖Q v‖/8 * r^n := by
      simpa [g] using he _ (hsize 0 (by simp))
    have hwerr := he _ (hsize w hw'.le)
    have hg := hgap x hx.2
    have hnp : 0 < r^n := by positivity
    have ha := norm_sub_norm_le (g 0) ((r:ℂ)^n * Q (x • u))
    have hb := norm_sub_norm_le ((r:ℂ)^n * Q (x • u + w • v)) (g w)
    rw [norm_sub_rev] at hb
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le] at ha hb
    change ‖g w - _‖ ≤ _ at hwerr
    nlinarith only [ha, hb, h0, hwerr, mul_lt_mul_of_pos_left hg.1 hnp,
      mul_lt_mul_of_pos_left (hg.2 w hw') hnp, mul_nonneg (norm_nonneg (Q v)) hnp.le])
  refine ⟨(r:ℂ) • (x • u + w • v), ⟨⟨hball w (mem_ball_zero_iff.mp hw).le, hroot⟩, ?_, ?_⟩, ?_⟩
  · simpa [map_smul, map_add, hu, hv, Real.norm_of_nonneg hr.le] using
      (show δ*r/2 < r*‖x‖ by nlinarith [mul_lt_mul_of_pos_left hx.1 hr])
  · simpa [map_smul, map_add, hu, hv, Real.norm_of_nonneg hr.le] using
      (show r*‖x‖ < δ*r by nlinarith [mul_lt_mul_of_pos_left hx.2 hr])
  · simp [map_smul, map_add, hu, hv, Complex.real_smul]

lemma oma_scaled {f g Q : Plane → ℂ} {n : ℕ} {C ρ H r m A : ℝ} (hn : 2 ≤ n)
    (hC : 0 ≤ C) (hr : 0 < r) (hr1 : r ≤ 1) (hH : 0 ≤ H) (hm : 0 ≤ m)
    (hsmall : H*r < ρ) (herr : C*H^(n+1)*r ≤ m/2)
    (herror : ∀ z, ‖z‖ < ρ → ‖f z - Q z‖ ≤ C * ‖z‖ ^ (n+1))
    (hQ : ∀ a : ℂ, ∀ z, Q (a • z) = a ^ n * Q z)
    (hclose : ∀ z ∈ closedBall 0 (H*r), ‖g z - f z‖ < (m/2)*r^n)
    (hQb : ∀ z, ‖Q z‖ ≤ A * ‖z‖^n) (hA : 0 ≤ A) :
    (∀ z ∈ closedBall 0 (H*r), ‖g z‖ ≤ (A*H^n+m)*r^2) ∧
    (∀ z, ‖z‖ ≤ H → ‖g ((r:ℂ) • z) - (r:ℂ)^n * Q z‖ ≤ m*r^n) := by
  have hnorm (z : Plane) (hz : z ∈ closedBall (0:Plane) (H*r)) := mem_closedBall_zero_iff.mp hz
  have h1 (z : Plane) (hz : z ∈ closedBall (0:Plane) (H*r)) : ‖g z - Q z‖ ≤ m*r^n := by
    have h0 := (herror z ((hnorm z hz).trans_lt hsmall)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm z hz) _) hC)
    have heq : C*(H*r)^(n+1) = (C*H^(n+1)*r)*r^n := by rw [mul_pow, pow_succ r]; ring
    rw [heq] at h0
    have hx := h0.trans (mul_le_mul_of_nonneg_right herr (pow_nonneg hr.le _))
    have heq : g z - Q z = (g z - f z) + (f z - Q z) := by abel
    rw [heq]
    linarith [norm_add_le (g z - f z) (f z - Q z), hclose z hz]
  refine ⟨?_, ?_⟩
  · intro z hz
    have h2 := (hQb z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm z hz) _) hA)
    rw [mul_pow, ← mul_assoc] at h2
    have h3 : ‖g z‖ ≤ (A*H^n+m)*r^n := by linarith [norm_sub_norm_le (g z) (Q z), h1 z hz]
    have hpow : r^n ≤ r^2 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
      rw [hd, pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hr1)
    exact h3.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  · intro z hz
    rw [← hQ]
    apply h1
    rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm H]
    exact mul_le_mul_of_nonneg_left hz hr.le

lemma oma_pick {R ρ H C m : ℝ} {n : ℕ} (hR : 0 < R) (hρ : 0 < ρ) (hH : 0 < H) (hC : 0 < C) (hm : 0 < m) :
    ∃ b : ℝ, 0 < b ∧ ∀ r : ℝ, 0 < r → r ≤ b → r ≤ 1 ∧ H*r < R ∧ H*r < ρ ∧ C*H^(n+1)*r ≤ m/2 := by
  let s := min R ρ / (2*H)
  let t := (m/2) / (C*H^(n+1))
  refine ⟨min 1 (min s t), by dsimp [s,t]; positivity, ?_⟩
  intro r hr hb
  have h1 := hb.trans (min_le_left _ _)
  have h2 : r ≤ s := (hb.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h3 : r ≤ t := (hb.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsr : r * (2*H) ≤ min R ρ := (le_div_iff₀ (by positivity)).mp h2
  have htr : r * (C*H^(n+1)) ≤ m/2 := (le_div_iff₀ (by positivity)).mp h3
  exact ⟨h1, by nlinarith [min_le_left R ρ], by nlinarith [min_le_right R ρ], by rwa [mul_comm]⟩

lemma oma_haus_pos {s : Set ℂ} (ho : IsOpen s) (hne : s.Nonempty) : 0 < μH[2] s := by
  have h := Complex.lipschitz_equivRealProd.hausdorffMeasure_image_le (d := 2) (by norm_num) s
  simp at h
  exact ((Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ ho).measure_pos volume (hne.image _)).trans_le h

lemma oma_mass {S : Set Plane} {D : Set ℂ} (L : Plane →L[ℂ] ℂ) {r A : ℝ}
    (hr : 0 < r) (hA : 0 < A) (hL : L ≠ 0) (hcover : r • D ⊆ L '' S) (hS : MeasurableSet S)
    (f : Plane → ℂ) (hd : ∀ z ∈ S, ‖fderiv ℂ f z‖ ≤ A*r) :
    μH[2] D / (ENNReal.ofReal ((‖L‖*A)^2)) ≤
      ∫⁻ z in S, (ENNReal.ofReal (‖fderiv ℂ f z‖ ^ 2))⁻¹ ∂μH[2] := by
  let I := ∫⁻ z in S, (ENNReal.ofReal (‖fderiv ℂ f z‖ ^ 2))⁻¹ ∂μH[2]
  let a := ENNReal.ofReal ((A*r)^2)
  have a0 : a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have h1 : a⁻¹ * μH[2] S ≤ I := by
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_mono_ae
    refine ae_restrict_of_forall_mem hS ?_
    intro z hz
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hd z hz) _))
  have h2 : μH[2] S ≤ a * I := by
    have h : a * (a⁻¹ * μH[2] S) ≤ a * I := by gcongr
    rwa [← mul_assoc, ENNReal.mul_inv_cancel a0 ENNReal.ofReal_ne_top, one_mul] at h
  have hscale : μH[2] (r • D) = ENNReal.ofReal (r^2) * μH[2] D := by
    have he : (⇑(AffineMap.homothety (0:ℂ) r)) = (fun z : ℂ => r • z) := by
      funext z
      simp [AffineMap.homothety_apply]
    have h := hausdorffMeasure_homothety_image (by norm_num : (0:ℝ) ≤ 2) (0:ℂ) hr.ne' D
    rw [he] at h
    change μH[2] (r • D) = _ at h
    simpa [ENNReal.rpow_natCast, ← ENNReal.ofReal_coe_nnreal, Real.norm_of_nonneg hr.le, ENNReal.ofReal_pow hr.le] using h
  have h3 : μH[2] (r • D) ≤ (↑‖L‖₊ : ℝ≥0∞)^2 * μH[2] S :=
    (measure_mono hcover).trans (by simpa using (L.lipschitz.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 2) S))
  rw [hscale] at h3
  have h4 := h3.trans (show (↑‖L‖₊ : ℝ≥0∞)^2 * μH[2] S ≤ (↑‖L‖₊ : ℝ≥0∞)^2 * (a * I) by gcongr)
  have he : (↑‖L‖₊ : ℝ≥0∞)^2 * a = ENNReal.ofReal (r^2) * ENNReal.ofReal ((‖L‖*A)^2) := by
    dsimp [a]
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ‖L‖ ^ 2 * _ = _
    rw [← ENNReal.ofReal_pow (norm_nonneg L), ← ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [← mul_assoc, he, mul_assoc] at h4
  have h5 := (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity : 0 < r^2))) ENNReal.ofReal_ne_top).mp h4
  have hp : 0 < (‖L‖ * A)^2 := by positivity
  exact (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top).mpr (by simpa only [mul_comm] using h5)

lemma oma_pack {R : ℝ} {F : ℝ → Plane → ℂ} {δ ρ : ℝ} {c : ℝ≥0∞} (P : Plane → ℂ)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hc : 0 < c)
    (hs : ∀ r : ℝ, 0 < r → r ≤ ρ → ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∃ S : Set Plane, MeasurableSet S ∧ S ⊆ {z | z ∈ ball (0:Plane) R ∧ F t z = 0} ∧
        (∀ z ∈ S, δ*r/2 < ‖P z‖ ∧ ‖P z‖ < δ*r) ∧
        c ≤ ∫⁻ z in S, (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹ ∂μH[2]) :
    Tendsto (fun t => gelFandLerayArea R (F t)) (𝓝[>] (0:ℝ)) (𝓝 ∞) := by
  classical
  let k := ENNReal.ofReal (Real.pi / 4)
  have hk : 0 < k := ENNReal.ofReal_pos.mpr (by positivity)
  have hinf := ENNReal.Tendsto.const_mul (a := k*c) ENNReal.tendsto_nat_nhds_top (Or.inl (by simp))
  rw [ENNReal.mul_top (ne_of_gt (ENNReal.mul_pos hk.ne' hc.ne'))] at hinf
  apply ENNReal.tendsto_nhds_top
  intro B
  obtain ⟨N, hN⟩ := ((ENNReal.tendsto_nhds_top_iff_nat.mp hinf) B).exists
  let r (i : ℕ) := ρ * (1/2:ℝ)^i
  have hpos (i : ℕ) : 0 < r i := by dsimp [r]; positivity
  have hle (i : ℕ) : r i ≤ ρ := by
    dsimp [r]
    exact mul_le_of_le_one_right hρ.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hp (i j : ℕ) (h : i < j) : δ * r j ≤ δ * r i / 2 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from h)
    have hh : (1/2:ℝ)^(i+1+d) ≤ (1/2:ℝ)^(i+1) := by
      rw [pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have hh' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hρ.le) hδ.le
    simpa [r, pow_succ, mul_assoc, div_eq_mul_inv, one_div] using hh'
  have hall := Filter.eventually_all.mpr (fun i : Fin N => hs (r i) (hpos i) (hle i))
  filter_upwards [hall] with t ht
  choose S hm hsub hsep hb using ht
  have hdis : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    have aux (i j : Fin N) (h : i < j) : Disjoint (S i) (S j) := by
      apply Set.disjoint_left.mpr
      intro z hi hj
      exact (not_lt_of_ge (hp i j h)) ((hsep i z hi).1.trans (hsep j z hj).2)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact aux i j h
    · exact (aux j i h).symm
  let W (z : Plane) := (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹
  have hmono := lintegral_mono_set (μ := (μH[2] : Measure Plane)) (f := W) (iUnion_subset hsub)
  rw [lintegral_iUnion hm hdis, tsum_fintype] at hmono
  have hsum := (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)).trans hmono
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  apply hN.trans_le
  rw [gelFandLerayArea, mul_assoc, mul_comm c]
  gcongr

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_357696.main := by
  intro R hR F hcont han hzero hdz hisol _
  obtain ⟨n, Q, M, C, ρ, hn, hqc, ⟨v, hv⟩, hqs, hM, hC, hρ, hQb, herror⟩ :=
    oma_leading hR (han 0 (by simp) 0 (mem_ball_self hR)) hzero hdz hisol
  have hn' : 0 < n := by omega
  have hv0 : v ≠ 0 := by
    intro h
    apply hv
    simpa [h, zero_pow hn'.ne'] using hqs 0 v
  obtain ⟨L, u, hLv, hLu⟩ := oma_covec v hv0
  have hL : L ≠ 0 := by intro h; simp [h] at hLu
  obtain ⟨δ, hδ, hδ1, hgap⟩ := oma_gap (u := u) hn' hqc hqs hv
  let D : Set ℂ := {x | δ/2 < ‖x‖ ∧ ‖x‖ < δ}
  have hD : 0 < μH[2] D := by
    apply oma_haus_pos ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    refine ⟨(↑(3*δ/4 : ℝ):ℂ), ?_⟩
    change δ/2 < ‖(↑(3*δ/4:ℝ):ℂ)‖ ∧ ‖(↑(3*δ/4:ℝ):ℂ)‖ < δ
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    constructor <;> linarith
  let K : ℝ := ‖u‖ + ‖v‖
  let H : ℝ := K+1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  let m := ‖Q v‖/8
  have hm : 0 < m := by dsimp [m]; positivity
  let A := M*H^n+m
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨b, hb, hsmall⟩ := oma_pick (n := n) hR hρ hH hC hm
  have hc : 0 < μH[2] D / ENNReal.ofReal ((‖L‖*A)^2) := ENNReal.div_pos hD.ne' ENNReal.ofReal_ne_top
  apply oma_pack L hδ hb hc
  intro r hr hrb
  obtain ⟨hr1, hrR, hrρ, hrerr⟩ := hsmall r hr hrb
  have hKR : K*r < R := by dsimp [H] at hrR; linarith
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ico 0 1 := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht0 ht1
    exact ⟨(show 0 < t from ht0).le, ht1⟩
  filter_upwards [ht, oma_uniform hrR (show 0 < m/2*r^n by positivity) hcont] with t ht hc
  have hd (z : Plane) (hz : z ∈ ball 0 R) : DifferentiableAt ℂ (F t) z := (han t ht z hz).differentiableAt
  obtain ⟨hbound, hscale⟩ := oma_scaled hn hC.le hr hr1 hH.le hm.le hrρ hrerr herror hqs hc hQb hM
  let S : Set Plane := {z | (z ∈ closedBall (0:Plane) (K*r) ∧ F t z = 0) ∧ δ*r/2 < ‖L z‖ ∧ ‖L z‖ < δ*r}
  have hsub : closedBall (0:Plane) (K*r) ⊆ ball 0 R := fun z hz => mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hKR)
  have hS : MeasurableSet S := by
    have hcl : IsClosed (closedBall (0:Plane) (K*r) ∩ F t ⁻¹' {0}) :=
      ((han t ht).continuousOn.mono hsub).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
    have ho : IsOpen {z : Plane | δ*r/2 < ‖L z‖ ∧ ‖L z‖ < δ*r} :=
      (isOpen_lt continuous_const L.continuous.norm).inter (isOpen_lt L.continuous.norm continuous_const)
    exact hcl.measurableSet.inter ho.measurableSet
  refine ⟨S, hS, fun z hz => ⟨hsub hz.1.1,hz.1.2⟩, fun z hz => hz.2, ?_⟩
  have hcov : r • D ⊆ L '' S := oma_cover hLu hLv hr hδ1 le_rfl hKR hd hgap
    (fun z hz => hscale z (hz.trans (by dsimp [H]; linarith)))
  refine oma_mass L hr hA hL hcov hS (F t) ?_
  intro z hz
  let r' : ℝ≥0 := ⟨r, hr.le⟩
  have hs (w : Plane) (hw : w ∈ closedBall z r') : w ∈ closedBall 0 (H*r) := by
    rw [mem_closedBall_zero_iff]
    have htri := dist_triangle w z (0:Plane)
    simp only [dist_zero_right] at htri
    have hz' := mem_closedBall_zero_iff.mp hz.1.1
    have hw' : dist w z ≤ r := mem_closedBall.mp hw
    dsimp [H]
    linarith
  have he := oma_cauchy (r := r') (B := A*r^2) (by exact hr) (by positivity)
    (fun w hw => hd w (mem_ball.mpr ((mem_closedBall.mp (hs w hw)).trans_lt hrR)))
    (fun w hw => hbound w (hs w hw))
  convert he using 1
  change A*r = A*r^2/r
  field_simp
