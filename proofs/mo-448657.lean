import OMAStatements.S_mo_448657
import Mathlib

-- Compactification of a rotating family of balls, followed by a cone.
open Set Filter Metric Topology
namespace OMA.Peano

lemma lc_quot {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [LocallyConnectedSpace A] {f : A → B} (hf : IsQuotientMap f) : LocallyConnectedSpace B := by
  apply locallyConnectedSpace_iff_connectedComponentIn_open.mpr
  intro U hU y hy
  apply hf.isCoinducing.isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hxu : x ∈ f ⁻¹' U := connectedComponentIn_subset U y hx
  have hsub : connectedComponentIn (f ⁻¹' U) x ⊆ f ⁻¹' connectedComponentIn U y := by
    have hs := hf.continuous.continuousOn.mapsTo_connectedComponentIn hxu
    have he : connectedComponentIn U y = connectedComponentIn U (f x) := connectedComponentIn_eq hx
    intro w hw
    change f w ∈ connectedComponentIn U y
    rw [he]
    exact connectedComponentIn_mono _ (image_preimage_subset f U) (hs hw)
  exact Filter.mem_of_superset (connectedComponentIn_mem_nhds ((hU.preimage hf.continuous).mem_nhds hxu)) hsub

lemma lc_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) : LocallyConnectedSpace s := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ball x ε, Metric.ball_mem_nhds x hε, ?_, hsub⟩
  let T := s ∩ ball (x : E) ε
  have hc : Convex ℝ T := hs.inter (convex_ball _ _)
  let e : T → s := fun z => ⟨z.val, z.property.1⟩
  have hr : range e = ball x ε := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact w.property.2
    · intro hz
      exact ⟨⟨z.val,z.property,hz⟩, rfl⟩
  rw [← hr]
  have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  exact isPreconnected_range (continuous_subtype_val.subtype_mk (fun w : T => w.property.1))

lemma preconn_preim {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : IsClosedMap f) (hfs : Function.Surjective f)
    (hfib : ∀ y, IsPreconnected (f ⁻¹' {y})) {s : Set B} (hs : IsPreconnected s) :
    IsPreconnected (f ⁻¹' s) := by
  classical
  intro u v hu hv huv hnu hnv
  by_contra hempty
  have hd : IsOpen ((f '' uᶜ)ᶜ) := (hf _ hu.isClosed_compl).isOpen_compl
  have he : IsOpen ((f '' vᶜ)ᶜ) := (hf _ hv.isClosed_compl).isOpen_compl
  have hdis (x : A) (hx : f x ∈ s) (hxu : x ∈ u) (hxv : x ∈ v) : False :=
    hempty ⟨x, hx, hxu, hxv⟩
  have hcover (y : B) (hy : y ∈ s) : f ⁻¹' {y} ⊆ u ∪ v := by
    intro w hw
    exact huv (show f w ∈ s from (mem_singleton_iff.mp hw).symm ▸ hy)
  have hall (y : B) (hy : y ∈ s) : f ⁻¹' {y} ⊆ u ∨ f ⁻¹' {y} ⊆ v := by
    by_contra h
    simp only [not_or, subset_def, not_forall] at h
    obtain ⟨⟨w, hw, hwu⟩, ⟨z, hz, hzv⟩⟩ := h
    obtain ⟨p, hp, hpu, hpv⟩ := hfib y u v hu hv (hcover y hy)
      ⟨z, hz, (hcover y hy hz).resolve_right hzv⟩
      ⟨w, hw, (hcover y hy hw).resolve_left hwu⟩
    exact hdis p (show f p ∈ s from (mem_singleton_iff.mp hp).symm ▸ hy) hpu hpv
  have hk (y : B) (w : Set A) : y ∈ (f '' wᶜ)ᶜ ↔ f ⁻¹' {y} ⊆ w := by
    constructor
    · intro hy x hx
      by_contra hh
      exact hy ⟨x, hh, mem_singleton_iff.mp hx⟩
    · rintro hy ⟨x, hx, heq⟩
      exact hx (hy (mem_singleton_iff.mpr heq))
  have hc : s ⊆ (f '' uᶜ)ᶜ ∪ (f '' vᶜ)ᶜ := fun y hy => (hall y hy).imp (hk y u).mpr (hk y v).mpr
  obtain ⟨a, ha, hau⟩ := hnu
  obtain ⟨b, hb, hbv⟩ := hnv
  have h1 : (s ∩ (f '' uᶜ)ᶜ).Nonempty := ⟨f a, ha, (hk _ _).mpr ((hall _ ha).resolve_right
    (fun h => hdis a ha hau (h rfl)))⟩
  have h2 : (s ∩ (f '' vᶜ)ᶜ).Nonempty := ⟨f b, hb, (hk _ _).mpr ((hall _ hb).resolve_left
    (fun h => hdis b hb (h rfl) hbv))⟩
  obtain ⟨y, hy, hyu, hyv⟩ := hs _ _ hd he hc h1 h2
  obtain ⟨x, rfl⟩ := hfs y
  exact hdis x hy ((hk _ _).mp hyu rfl) ((hk _ _).mp hyv rfl)

lemma lc_at_fiber {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [LocallyConnectedSpace B]
    {f : A → B} (hf : Continuous f) (hcl : IsClosedMap f) (hfs : Function.Surjective f)
    (hfib : ∀ y, IsPreconnected (f ⁻¹' {y})) (x : A)
    (hx : ∀ a, f a = f x → a = x) (U : Set A) (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, IsPreconnected V ∧ V ⊆ U := by
  obtain ⟨O,hOU,hO,hxO⟩ := mem_nhds_iff.mp hU
  have hK : IsOpen ((f '' Oᶜ)ᶜ) := (hcl _ hO.isClosed_compl).isOpen_compl
  have hxK : f x ∈ (f '' Oᶜ)ᶜ := by
    rintro ⟨a,ha,he⟩
    exact ha (by rwa [hx a he])
  obtain ⟨P,hP,hPc,hPK⟩ := locallyConnectedSpace_iff_connected_subsets.mp inferInstance
    (f x) _ (hK.mem_nhds hxK)
  refine ⟨f ⁻¹' P, hf.continuousAt.preimage_mem_nhds hP, preconn_preim hcl hfs hfib hPc, ?_⟩
  intro a ha
  apply hOU
  by_contra hn
  exact hPK ha ⟨a,hn,rfl⟩

abbrev E := WithLp 2 (ℝ × ℂ)
abbrev D := Metric.closedBall (0 : E) 1
abbrev V := ℂ × ℂ
abbrev W := ℝ × E × V
noncomputable def energy (z : V) : ℝ := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
abbrev S := {z : V // energy z = 1}

noncomputable def liftVec (v : E) (a : ℝ) : V := (⟨a, v.fst⟩, v.snd)
lemma energy_liftVec (v : E) (a : ℝ) : energy (liftVec v a) = a ^ 2 + ‖v‖ ^ 2 := by
  rw [energy, WithLp.prod_norm_sq_eq_of_L2, Complex.sq_norm]
  simp [liftVec, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
  ring
lemma cont_liftVec : Continuous (fun x : E × ℝ => liftVec x.1 x.2) := by
  have h : (fun x : E × ℝ => liftVec x.1 x.2) =
      fun x => ((x.2 : ℂ) + (x.1.fst : ℂ) * Complex.I, x.1.snd) := by
    funext x
    apply Prod.ext
    · apply Complex.ext <;> simp [liftVec, Complex.mul_re, Complex.mul_im]
    · rfl
  rw [h]
  fun_prop
noncomputable def factor (x : E) : ℝ := 2 * Real.sqrt (1 - ‖x‖ ^ 2)
noncomputable def sphereMap (x : E) : V := liftVec (factor x • x) (2 * ‖x‖ ^ 2 - 1)
lemma cont_sphereMap : Continuous sphereMap := by
  have hc : Continuous (fun x : E => (factor x • x, 2 * ‖x‖ ^ 2 - 1)) := by unfold factor; fun_prop
  exact cont_liftVec.comp hc
lemma disk_norm (x : D) : ‖(x : E)‖ ≤ 1 := by
  have h : dist (x : E) 0 ≤ 1 := x.property
  simpa only [dist_zero_right] using h
lemma sphereMap_mem {x : E} (h : ‖x‖ ≤ 1) : energy (sphereMap x) = 1 := by
  have hn := norm_nonneg x
  have hs : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith
  rw [sphereMap, energy_liftVec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, factor, mul_pow,
    Real.sq_sqrt hs]
  ring
noncomputable def lowerVec (z : V) : E := WithLp.toLp 2 (z.1.im, z.2)
lemma lowerVec_eq (z : V) : liftVec (lowerVec z) z.1.re = z := by
  apply Prod.ext
  · apply Complex.ext <;> rfl
  · rfl
lemma energy_lowerVec (z : V) : energy z = z.1.re ^ 2 + ‖lowerVec z‖ ^ 2 := by
  rw [← energy_liftVec, lowerVec_eq]
lemma sphereMap_surj (z : S) : ∃ x : D, sphereMap x = z := by
  have hz := z.property
  rw [energy_lowerVec] at hz
  have ha : (z : V).1.re ≤ 1 := by nlinarith [sq_nonneg ‖lowerVec z‖]
  by_cases he : (z : V).1.re = 1
  · have h0 : lowerVec z = 0 := by
      apply norm_eq_zero.mp
      rw [he] at hz
      nlinarith [norm_nonneg (lowerVec z)]
    let x : D := ⟨WithLp.toLp 2 (1, 0), by simp [dist_zero_right]⟩
    have hx : ‖(x : E)‖ = 1 := by simp [x]
    refine ⟨x, ?_⟩
    rw [sphereMap, factor, hx]
    norm_num
    rw [← lowerVec_eq (z : V), h0, he]
  · let b := 2 * Real.sqrt ((1 - (z : V).1.re) / 2)
    have hb : 0 < b := by
      dsimp [b]
      exact mul_pos (by norm_num) (Real.sqrt_pos.2 (by linarith [lt_of_le_of_ne ha he]))
    have hb2 : b ^ 2 = 2 * (1 - (z : V).1.re) := by
      dsimp [b]
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring
    let v : E := b⁻¹ • lowerVec z
    have hv : ‖v‖ ^ 2 = (1 + (z : V).1.re) / 2 := by
      dsimp [v]
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hb, mul_pow, inv_pow, ← div_eq_inv_mul]
      apply (div_eq_iff (pow_ne_zero _ hb.ne')).2
      rw [hb2]
      nlinarith
    have hvm : ‖v‖ ≤ 1 := by nlinarith [norm_nonneg v]
    refine ⟨⟨v, by simpa [dist_zero_right]⟩, ?_⟩
    change sphereMap v = _
    have hf : factor v = b := by
      unfold factor b
      rw [hv]
      congr 2
      ring
    have hw : b • v = lowerVec z := by simp [v, smul_smul, hb.ne']
    unfold sphereMap
    rw [hf, hw, hv, show 2 * ((1 + (z : V).1.re) / 2) - 1 = (z : V).1.re by ring]
    exact lowerVec_eq _
lemma sphere_rank : 1 < Module.rank ℝ E := by
  have h : Module.finrank ℝ E = 3 := by
    calc
      _ = Module.finrank ℝ (ℝ × ℂ) := (WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq
      _ = 3 := by rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
  rw [← Module.finrank_eq_rank, h]
  norm_num
lemma sphereMap_fiber (z : S) : IsPreconnected {x : E | ‖x‖ ≤ 1 ∧ sphereMap x = z} := by
  obtain ⟨x,hx⟩ := sphereMap_surj z
  have hr (v : E) : (sphereMap v).1.re = 2 * ‖v‖ ^ 2 - 1 := rfl
  have hn (v : E) (hv : sphereMap v = z) : ‖v‖ = ‖(x : E)‖ := by
    have he : (sphereMap v).1.re = (sphereMap x).1.re := by rw [hv, hx]
    rw [hr, hr] at he
    nlinarith [norm_nonneg v, norm_nonneg (x : E)]
  by_cases hb : ‖(x : E)‖ = 1
  · have he : {v : E | ‖v‖ ≤ 1 ∧ sphereMap v = z} = sphere 0 1 := by
      ext v
      change (‖v‖ ≤ 1 ∧ sphereMap v = z) ↔ dist v 0 = 1
      rw [dist_zero_right]
      refine ⟨fun h => (hn v h.2).trans hb, fun h => ⟨h.le, ?_⟩⟩
      rw [← hx]
      simp [sphereMap, factor, h, hb]
    rw [he]
    exact (isPathConnected_sphere sphere_rank _ (by norm_num : (0:ℝ) ≤ 1)).isConnected.isPreconnected
  · suffices he : {v : E | ‖v‖ ≤ 1 ∧ sphereMap v = z} = {(x : E)} by
      rw [he]
      exact isPreconnected_singleton
    ext v
    constructor
    · rintro ⟨hv, he⟩
      have hn' := hn v he
      have hb' : 0 < factor (x : E) := by
        unfold factor
        have hv' := lt_of_le_of_ne (disk_norm x) hb
        exact mul_pos (by norm_num) (Real.sqrt_pos.2 (by nlinarith [norm_nonneg (x : E)]))
      have hv' : factor v = factor (x : E) := by simp [factor, hn']
      have hc : factor (x : E) • v = factor (x : E) • (x : E) := by
        have hl (w : E) (a : ℝ) : lowerVec (liftVec w a) = w := by cases w; rfl
        have hh := congrArg lowerVec (he.trans hx.symm)
        simpa only [sphereMap, hl, hv'] using hh
      exact mem_singleton_iff.mpr (smul_right_injective _ hb'.ne' hc)
    · intro hv
      rw [mem_singleton_iff.mp hv]
      exact ⟨disk_norm x, hx⟩
lemma S_lc : LocallyConnectedSpace S := by
  have : LocallyConnectedSpace D := lc_convex (convex_closedBall (0:E) 1)
  have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:E) 1)
  let f : D → S := fun x => ⟨sphereMap x, sphereMap_mem (disk_norm x)⟩
  have hf : Continuous f := (cont_sphereMap.comp continuous_subtype_val).subtype_mk _
  exact lc_quot (hf.isClosedMap.isQuotientMap hf (fun z => (sphereMap_surj z).imp (fun x hx => Subtype.ext hx)))

noncomputable def rot (d : ℝ) (z : V) : V :=
  (Complex.exp ((d : ℂ) * Complex.I) * z.1, Complex.exp ((d : ℂ) * Complex.I) * z.2)
lemma rot_cont : Continuous (fun x : ℝ × V => rot x.1 x.2) := by unfold rot; fun_prop
lemma rot_add (a b : ℝ) (z : V) : rot a (rot b z) = rot (a+b) z := by
  simp [rot, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]
lemma rot_zero (z : V) : rot 0 z = z := by simp [rot]
lemma energy_rot (d : ℝ) (z : V) : energy (rot d z) = energy z := by
  simp [energy, rot, Complex.norm_exp_ofReal_mul_I]
lemma rot_inj (d : ℝ) : Function.Injective (rot d) := by
  intro z w h
  have h' := congrArg (rot (-d)) h
  simpa [rot_add, rot_zero] using h'
lemma rot_ne (z : S) {d : ℝ} (h : |d| < 1) (hd : d ≠ 0) : rot d z ≠ (z : V) := by
  intro he
  have he' : Complex.exp ((d : ℂ) * Complex.I) = 1 := by
    by_cases h1 : (z : V).1 = 0
    · have h2 : (z : V).2 ≠ 0 := by
        intro hh
        have hz := z.property
        simp [energy, h1, hh] at hz
      exact mul_right_cancel₀ h2 ((congrArg Prod.snd he).trans (one_mul _).symm)
    · exact mul_right_cancel₀ h1 ((congrArg Prod.fst he).trans (one_mul _).symm)
  have hs : Real.sin d = 0 := by simpa using congrArg Complex.im he'
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hp := Real.sin_pos_of_pos_of_lt_pi (x := -d) (by linarith) (by linarith [Real.pi_gt_three, neg_le_abs d])
    rw [Real.sin_neg, hs] at hp
    simp at hp
  · have hp := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_gt_three, le_abs_self d])
    linarith

noncomputable def age (r : ℝ) : ℝ := r⁻¹ - 1
noncomputable def phase (r : ℝ) (x : E) : V := rot (age r) (sphereMap x)
noncomputable def baseSet : Set W :=
  {x | x.1 ∈ Icc (0:ℝ) 1 ∧ ‖x.2.1‖ ≤ x.1 ∧ energy x.2.2 = 1 ∧
    (0 < x.1 → x.2.2 = phase x.1 (x.1⁻¹ • x.2.1))}
abbrev Y := ↥baseSet

set_option maxHeartbeats 3000000 in
lemma y_closed : IsClosed baseSet := by
  have hf (x : W) (hx : 0 < x.1) : ContinuousAt (fun x : W => phase x.1 (x.1⁻¹ • x.2.1)) x := by
    have h : ContinuousAt (fun x : W => x.1⁻¹) x := continuousAt_fst.inv₀ hx.ne'
    have hm : ContinuousAt (fun x : W => x.2.1) x := by fun_prop
    have hh : ContinuousAt (fun w : W => sphereMap (w.1⁻¹ • w.2.1)) x := cont_sphereMap.continuousAt.comp (h.smul hm)
    have ha : ContinuousAt (fun x : W => age x.1) x := h.sub continuousAt_const
    exact rot_cont.continuousAt.comp (ha.prodMk hh)
  have hc : IsClosed {x : W | 0 < x.1 → x.2.2 = phase x.1 (x.1⁻¹ • x.2.1)} := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change ¬ (0 < x.1 → x.2.2 = phase x.1 (x.1⁻¹ • x.2.1)) at hx
    have hx0 : 0 < x.1 := Classical.byContradiction fun hn => hx fun h => (hn h).elim
    have hn : x.2.2 ≠ phase x.1 (x.1⁻¹ • x.2.1) := fun he => hx fun _ => he
    have hOpen : IsOpen {z : V × V | z.1 ≠ z.2} := (isClosed_eq continuous_fst continuous_snd).isOpen_compl
    have hz : Continuous (fun w : W => w.2.2) := by fun_prop
    have hh := (hz.continuousAt.prodMk (hf x hx0)).preimage_mem_nhds (hOpen.mem_nhds hn)
    have hpos : {w : W | 0 < w.1} ∈ 𝓝 x := (isOpen_lt continuous_const continuous_fst).mem_nhds hx0
    filter_upwards [hpos, hh] with w hw hw'
    exact fun hw'' => hw' (hw'' hw)
  have h1 : IsClosed {x : W | x.1 ∈ Icc (0:ℝ) 1} := isClosed_Icc.preimage continuous_fst
  have h2 : IsClosed {x : W | ‖x.2.1‖ ≤ x.1} := isClosed_le (by fun_prop) continuous_fst
  have h3 : IsClosed {x : W | energy x.2.2 = 1} := isClosed_eq (by unfold energy; fun_prop) continuous_const
  exact h1.inter (h2.inter (h3.inter hc))
lemma sphere_bounded (z : V) (h : energy z = 1) : ‖z‖ ≤ 1 := by
  change max ‖z.1‖ ‖z.2‖ ≤ 1
  unfold energy at h
  exact max_le (by nlinarith [norm_nonneg z.1, sq_nonneg ‖z.2‖])
    (by nlinarith [norm_nonneg z.2, sq_nonneg ‖z.1‖])
instance y_compact : CompactSpace Y := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc.prod ((isCompact_closedBall (0:E) 1).prod (isCompact_closedBall (0:V) 1))).of_isClosed_subset y_closed
  rintro x ⟨h1,h2,h3,h4⟩
  exact ⟨h1, by simpa [dist_zero_right] using h2.trans h1.2, by simpa [dist_zero_right] using sphere_bounded x.2.2 h3⟩
noncomputable def live (r : ℝ) (q : E) : W := (r, r • q, phase r q)
noncomputable def rim (z : V) : W := (0,0,z)
lemma live_mem (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) (q : E) (hq : ‖q‖ ≤ 1) : live r q ∈ baseSet := by
  refine ⟨⟨hr.1.le,hr.2⟩, ?_, by simpa [live, phase, energy_rot] using sphereMap_mem hq, ?_⟩
  · change ‖r • q‖ ≤ r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    exact (mul_le_mul_of_nonneg_left hq hr.1.le).trans_eq (mul_one r)
  · intro _
    change phase r q = phase r (r⁻¹ • (r • q))
    rw [smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
lemma rim_mem (z : S) : rim z ∈ baseSet := by simp [rim, baseSet, z.property]
lemma live_eq (y : Y) (hy : 0 < (y : W).1) :
    live (y : W).1 ((y : W).1⁻¹ • (y : W).2.1) = y := by
  change ((y : W).1, (y : W).1 • ((y : W).1⁻¹ • (y : W).2.1), _) = y.val
  rw [smul_smul, mul_inv_cancel₀ hy.ne', one_smul, ← y.property.2.2.2 hy]
lemma y_rim_eq (y : Y) (hy : (y : W).1 = 0) : rim (y : W).2.2 = (y : W) := by
  have hm : (y : W).2.1 = 0 := norm_le_zero_iff.mp (y.property.2.1.trans_eq hy)
  exact Prod.ext hy.symm (Prod.ext hm.symm rfl)
lemma qnorm (y : Y) (hy : 0 < (y : W).1) : ‖(y : W).1⁻¹ • (y : W).2.1‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hy, ← div_eq_inv_mul, div_le_iff₀ hy, one_mul]
  exact y.property.2.1
noncomputable def proj (y : Y) : unitInterval × S :=
  (⟨(y : W).1, y.property.1⟩, ⟨(y : W).2.2, y.property.2.2.1⟩)
lemma proj_cont : Continuous proj := by unfold proj; fun_prop
lemma proj_surj : Function.Surjective proj := by
  rintro ⟨r,z⟩
  by_cases hr : (r:ℝ) = 0
  · refine ⟨⟨rim z, rim_mem z⟩, ?_⟩
    exact Prod.ext (Subtype.ext hr.symm) (Subtype.ext rfl)
  · have hr' : 0 < (r:ℝ) := lt_of_le_of_ne r.property.1 (Ne.symm hr)
    let z' : S := ⟨rot (-age r) z, (energy_rot _ _).trans z.property⟩
    obtain ⟨q,hq⟩ := sphereMap_surj z'
    refine ⟨⟨live r q, live_mem r ⟨hr',r.property.2⟩ q (disk_norm q)⟩, ?_⟩
    apply Prod.ext
    · exact Subtype.ext rfl
    apply Subtype.ext
    change rot (age r) (sphereMap q) = z.val
    rw [hq]
    change rot (age r) (rot (-age r) z.val) = z.val
    rw [rot_add, add_neg_cancel, rot_zero]
lemma proj_unique (x y : Y) (hx : (x : W).1 = 0) (hy : proj y = proj x) : y = x := by
  have hr : (y : W).1 = (x : W).1 := congrArg (fun z : unitInterval × S => (z.1 : ℝ)) hy
  have hz : (y : W).2.2 = (x : W).2.2 := congrArg (fun z : unitInterval × S => (z.2 : V)) hy
  apply Subtype.ext
  rw [← y_rim_eq y (hr.trans hx), ← y_rim_eq x hx, hz]
lemma live_cont {A : Type*} [TopologicalSpace A] {r : A → ℝ} {q : A → E}
    (hr : Continuous r) (hr0 : ∀ x, r x ≠ 0) (hq : Continuous q) :
    Continuous (fun x => live (r x) (q x)) := by
  exact hr.prodMk ((hr.smul hq).prodMk (rot_cont.comp (((hr.inv₀ hr0).sub continuous_const).prodMk (cont_sphereMap.comp hq))))
lemma proj_fiber (z : unitInterval × S) : IsPreconnected (proj ⁻¹' {z}) := by
  by_cases h0 : (z.1 : ℝ) = 0
  · obtain ⟨x,hx⟩ := proj_surj z
    subst z
    have hx0 : (x : W).1 = 0 := h0
    have he : proj ⁻¹' {proj x} = {x} := by
      ext y
      exact ⟨fun h => mem_singleton_iff.mpr (proj_unique x y hx0 h), fun h => by
        rw [mem_singleton_iff.mp h]; rfl⟩
    rw [he]
    exact isPreconnected_singleton
  · have hr : 0 < (z.1 : ℝ) := lt_of_le_of_ne z.1.property.1 (Ne.symm h0)
    let z' : S := ⟨rot (-age z.1) z.2, (energy_rot _ _).trans z.2.property⟩
    let T := {x : E | ‖x‖ ≤ 1 ∧ sphereMap x = z'}
    let e : T → Y := fun x => ⟨live z.1 x, live_mem z.1 ⟨hr,z.1.property.2⟩ x x.property.1⟩
    have he : range e = proj ⁻¹' {z} := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        apply mem_singleton_iff.mpr
        apply Prod.ext
        · exact Subtype.ext rfl
        apply Subtype.ext
        change rot (age z.1) (sphereMap x) = z.2.val
        rw [x.property.2]
        change rot (age z.1) (rot (-age z.1) z.2.val) = z.2.val
        rw [rot_add, add_neg_cancel, rot_zero]
      · intro hy
        have hy' : proj y = z := mem_singleton_iff.mp hy
        have h1 : (y:W).1 = (z.1:ℝ) := congrArg (fun z : unitInterval × S => (z.1:ℝ)) hy'
        have h2 : (y:W).2.2 = z.2.val := congrArg (fun z : unitInterval × S => (z.2:V)) hy'
        have hy0 : 0 < (y:W).1 := h1.symm ▸ hr
        let q := (y:W).1⁻¹ • (y:W).2.1
        have hp : sphereMap q = z' := by
          apply rot_inj (age z.1)
          change rot (age z.1) (sphereMap q) = rot (age z.1) (rot (-age z.1) z.2.val)
          rw [rot_add, add_neg_cancel, rot_zero, ← h1, ← h2]
          exact (y.property.2.2.2 hy0).symm
        refine ⟨⟨q,qnorm y hy0,hp⟩, Subtype.ext ?_⟩
        change live z.1 q = y.val
        rw [← h1]
        exact live_eq y hy0
    rw [← he]
    have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp (sphereMap_fiber z')
    exact isPreconnected_range ((live_cont continuous_const (fun _ : T => hr.ne') continuous_subtype_val).subtype_mk _)

abbrev PosParam := Ioc (0:ℝ) 1 × D
instance y_lc : LocallyConnectedSpace Y := by
  have : LocallyConnectedSpace unitInterval := lc_convex (convex_Icc _ _)
  have : LocallyConnectedSpace S := S_lc
  have : LocallyConnectedSpace D := lc_convex (convex_closedBall (0:E) 1)
  have : LocallyConnectedSpace (Ioc (0:ℝ) 1) := lc_convex (convex_Ioc _ _)
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro y U hU
  by_cases hy : (y:W).1 = 0
  · exact lc_at_fiber proj_cont proj_cont.isClosedMap proj_surj proj_fiber y (fun a ha => proj_unique y a hy ha) U hU
  · have hp : 0 < (y:W).1 := lt_of_le_of_ne y.property.1.1 (Ne.symm hy)
    let O : Set Y := {z | 0 < (z:W).1}
    let a : O := ⟨y,hp⟩
    let b : O → PosParam := fun z =>
      (⟨(z.val:W).1,z.property,z.val.property.1.2⟩,
       ⟨(z.val:W).1⁻¹ • (z.val:W).2.1, by simpa [dist_zero_right] using qnorm z.val z.property⟩)
    let e : PosParam → Y := fun x => ⟨live x.1 x.2,live_mem x.1 x.1.property x.2 (disk_norm x.2)⟩
    have ce : Continuous e := (live_cont (by fun_prop) (fun x : PosParam => x.1.property.1.ne') (by fun_prop)).subtype_mk _
    have cb : Continuous b := by
      have cr : Continuous (fun x : O => (x.val:W).1) := by fun_prop
      exact (cr.subtype_mk _).prodMk (((cr.inv₀ (fun x : O => (show 0 < (x.val:W).1 from x.property).ne')).smul
        (by fun_prop : Continuous (fun x : O => (x.val:W).2.1))).subtype_mk _)
    have hb (x : O) : e (b x) = x.val := Subtype.ext (live_eq x.val x.property)
    have hN : e ⁻¹' U ∈ 𝓝 (b a) := ce.continuousAt.preimage_mem_nhds (by rwa [hb a])
    obtain ⟨N,hN',hNc,hNU⟩ := locallyConnectedSpace_iff_connected_subsets.mp inferInstance (b a) _ hN
    refine ⟨e '' N, ?_, hNc.image e ce.continuousOn, image_subset_iff.mpr hNU⟩
    have hO : IsOpen O := isOpen_lt continuous_const (by fun_prop)
    have hsub : Subtype.val '' (b ⁻¹' N) ⊆ e '' N := by
      rintro z ⟨x,hx,rfl⟩
      exact ⟨b x,hx,hb x⟩
    exact Filter.mem_of_superset (hO.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds
      (cb.continuousAt.preimage_mem_nhds hN')) hsub

noncomputable def start : W := live 1 0
lemma start_mem : start ∈ baseSet := live_mem 1 (by norm_num) 0 (by simp)
noncomputable def delta (t : ℝ) : ℝ := t - 2/3
noncomputable def scale (t r : ℝ) : ℝ := (1 + delta t * r)⁻¹
noncomputable def squash (r : ℝ) : ℝ := max 0 (min 1 (3-4*r))
noncomputable def dial (t r : ℝ) : ℝ := max (min 1 (min (3 * |t-1/3|) (3 * (1-t)))) (max 0 (4*r-3))
lemma denom_pos (t r : unitInterval) : 0 < 1 + delta t * (r:ℝ) := by
  have hh := mul_nonneg t.property.1 r.property.1
  unfold delta
  nlinarith [r.property.2]
lemma scaled_le_one (t r : unitInterval) (hr : (r:ℝ) ≤ 1/2) : scale t r * (r:ℝ) ≤ 1 := by
  have hh := mul_nonneg t.property.1 r.property.1
  rw [scale, ← div_eq_inv_mul, div_le_iff₀ (denom_pos t r), one_mul]
  unfold delta
  nlinarith
lemma age_scaled (t r : unitInterval) (hr : 0 < (r:ℝ)) :
    age (scale t r * (r:ℝ)) = age r + delta t := by
  have hd := (denom_pos t r).ne'
  unfold age scale
  field_simp [hr.ne', hd]
  ring
lemma dial_mem (t r : unitInterval) : dial t r ∈ unitInterval := by
  exact ⟨le_max_of_le_right (le_max_left _ _), max_le (min_le_left _ _) (max_le (by norm_num) (by linarith [r.property.2]))⟩
lemma dial_zero (r : unitInterval) : dial 0 r = 1 := by
  apply le_antisymm (dial_mem 0 r).2
  unfold dial
  exact le_max_of_le_left (by norm_num)
lemma dial_at_start (t : unitInterval) : dial t 1 = 1 := by
  apply le_antisymm (dial_mem t 1).2
  unfold dial
  exact le_max_of_le_right (by norm_num)
lemma dial_top (r : unitInterval) : dial (2/3) r = 1 := by
  unfold dial
  apply le_antisymm (max_le (min_le_left _ _) (max_le (by norm_num) (by linarith [r.property.2])))
  exact le_max_of_le_left (by norm_num)

abbrev Ty := unitInterval × Y
noncomputable def param (y : Y) : unitInterval := ⟨(y : W).1, y.property.1⟩
noncomputable def radius (a : Ty) : ℝ := (a.2 : W).1
noncomputable def fac (a : Ty) : ℝ := scale a.1 (radius a)
noncomputable def ht (a : Ty) : ℝ := dial a.1 (radius a)
noncomputable def lowShift (a : Ty) : W :=
  (fac a * radius a, fac a • (a.2 : W).2.1, rot (delta a.1) (a.2 : W).2.2)
noncomputable def hiShift (a : Ty) : W :=
  live (min 1 (fac a * max (radius a) (1/2)))
    (squash (radius a) • ((max (radius a) (1/2))⁻¹ • (a.2 : W).2.1))
noncomputable def shift (a : Ty) : W :=
  if radius a ≤ 1/2 then lowShift a else hiShift a
lemma lowShift_eq (a : Ty) (hp : 0 < radius a) :
    lowShift a = live (fac a * radius a) ((radius a)⁻¹ • (a.2 : W).2.1) := by
  have hage : age (fac a * radius a) = age (radius a) + delta a.1 := age_scaled a.1 (param a.2) hp
  have hphase : (a.2 : W).2.2 = phase (radius a) ((radius a)⁻¹ • (a.2 : W).2.1) := a.2.property.2.2.2 hp
  apply Prod.ext
  · rfl
  apply Prod.ext
  · change fac a • (a.2 : W).2.1 = (fac a * radius a) • ((radius a)⁻¹ • (a.2 : W).2.1)
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
  · change rot (delta a.1) (a.2 : W).2.2 = phase (fac a * radius a) ((radius a)⁻¹ • (a.2 : W).2.1)
    rw [hphase]
    unfold phase
    rw [rot_add, hage, add_comm (delta a.1)]
lemma shift_cont : Continuous shift := by
  have hr : Continuous radius := by unfold radius; fun_prop
  have hd : Continuous (fun a : Ty => delta a.1) := by unfold delta; fun_prop
  have hf : Continuous fac := (continuous_const.add (hd.mul hr)).inv₀
    (fun a => (denom_pos a.1 (param a.2)).ne')
  have hz : Continuous (fun a : Ty => (a.2 : W).2.2) := by fun_prop
  have hq : Continuous (fun a : Ty => (a.2 : W).2.1) := by fun_prop
  have hlow : Continuous lowShift := (hf.mul hr).prodMk ((hf.smul hq).prodMk (rot_cont.comp (hd.prodMk hz)))
  have hR : Continuous (fun a => max (radius a) (1/2)) := hr.max continuous_const
  have hRp (a : Ty) : 0 < max (radius a) (1/2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hfp (a : Ty) : 0 < fac a := inv_pos.mpr (denom_pos a.1 (param a.2))
  have hSquash : Continuous (fun a : Ty => squash (radius a)) := by unfold squash; fun_prop
  have hhi : Continuous hiShift := live_cont (continuous_const.min (hf.mul hR))
    (fun a => (lt_min (by norm_num) (mul_pos (hfp a) (hRp a))).ne')
    (hSquash.smul ((hR.inv₀ (fun a => (hRp a).ne')).smul hq))
  apply Continuous.if_le hlow hhi hr continuous_const
  intro a ha
  have hle : fac a * radius a ≤ 1 := scaled_le_one a.1 (param a.2) ha.le
  rw [lowShift_eq a (by linarith), hiShift, max_eq_left ha.ge, min_eq_right hle]
  have hh : squash (radius a) = 1 := by rw [ha]; norm_num [squash]
  rw [hh, one_smul]
lemma shift_in (a : Ty) : shift a ∈ baseSet := by
  have hfac : 0 < fac a := inv_pos.mpr (denom_pos a.1 (param a.2))
  unfold shift
  split_ifs with hr
  · by_cases hz : radius a = 0
    · have hm : (a.2 : W).2.1 = 0 := norm_le_zero_iff.mp (a.2.property.2.1.trans_eq hz)
      have he : energy (rot (delta a.1) (a.2 : W).2.2) = 1 := by rw [energy_rot]; exact a.2.property.2.2.1
      have h := rim_mem ⟨_, he⟩
      simpa [lowShift, hz, hm, rim] using h
    · have hpos : 0 < radius a := lt_of_le_of_ne a.2.property.1.1 (Ne.symm hz)
      rw [lowShift_eq a hpos]
      exact live_mem _ ⟨mul_pos hfac hpos, scaled_le_one a.1 (param a.2) hr⟩ _ (qnorm a.2 hpos)
  · have hpos : 0 < radius a := by linarith
    unfold hiShift
    rw [max_eq_left (le_of_not_ge hr)]
    have hn := qnorm a.2 hpos
    change ‖(radius a)⁻¹ • (a.2 : W).2.1‖ ≤ 1 at hn
    have hq : ‖squash (radius a) • ((radius a)⁻¹ • (a.2 : W).2.1)‖ ≤ 1 := by
      have h0 : 0 ≤ squash (radius a) := le_max_left _ _
      have h1 : squash (radius a) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_one₀ h1 (norm_nonneg _) hn
    exact live_mem _ ⟨lt_min (by norm_num) (mul_pos hfac hpos), min_le_left _ _⟩ _ hq
lemma shift_start (a : Ty) (ht' : (a.1 : ℝ) = 1/3) (hr : 3/4 < radius a) : shift a = start := by
  rw [shift, if_neg (by linarith : ¬ radius a ≤ 1/2)]
  have hq : squash (radius a) = 0 := by
    unfold squash
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hfac : 1 ≤ fac a * radius a := by
    have hden : 0 < 1 + ((a.1:ℝ)-2/3) * radius a := denom_pos a.1 (param a.2)
    change 1 ≤ (1 + ((a.1:ℝ)-2/3) * radius a)⁻¹ * radius a
    rw [← div_eq_inv_mul, le_div_iff₀ hden, one_mul, ht']
    linarith
  rw [hiShift, start, hq, zero_smul, max_eq_left (by linarith : 1/2 ≤ radius a), min_eq_left hfac]
noncomputable def rawOut (a : Ty) : ℝ × W :=
  (ht a, if (a.1 : ℝ) ≤ 1/3 then ht a • start else ht a • shift a)
lemma out_cont : Continuous rawOut := by
  have h : Continuous ht := by unfold ht dial radius; fun_prop
  apply h.prodMk
  apply Continuous.if_le (h.smul continuous_const) (h.smul shift_cont) (by fun_prop) continuous_const
  intro a ha
  change ht a • start = ht a • shift a
  by_cases hr : 3/4 < radius a
  · rw [shift_start a ha hr]
  · have hh : ht a = 0 := by
      unfold ht dial
      rw [ha]
      have h0 : min (1:ℝ) (min (3 * |1/3-1/3|) (3 * (1-1/3))) = 0 := by norm_num
      rw [h0, max_eq_left (max_le le_rfl (by linarith))]
    simp [hh]
lemma scalar_eq {t r : unitInterval} (hr : 0 < (r:ℝ)) (he : scale t r * (r:ℝ) = r) :
    (t : ℝ) = 2/3 := by
  rw [scale, ← div_eq_inv_mul, div_eq_iff (denom_pos t r).ne'] at he
  have he' : (r:ℝ) * (delta t * (r:ℝ)) = 0 := by linarith
  have hd := (mul_eq_zero.mp ((mul_eq_zero.mp he').resolve_left hr.ne')).resolve_right hr.ne'
  unfold delta at hd
  linarith
lemma out_ne (a : Ty) : rawOut a ≠ ((a.1:ℝ), (a.1:ℝ) • (a.2:W)) := by
  intro he
  have ht' : ht a = (a.1:ℝ) := congrArg Prod.fst he
  have h0 : (a.1:ℝ) ≠ 0 := by
    intro h
    have hh : ht a = 1 := by unfold ht; rw [h]; exact dial_zero (param a.2)
    linarith
  have hn : (a.1:ℝ) ≠ 2/3 := by
    intro hh
    have h : ht a = 1 := by unfold ht; rw [hh]; exact dial_top (param a.2)
    linarith
  have hs := congrArg Prod.snd he
  change (if (a.1:ℝ) ≤ 1/3 then ht a • start else ht a • shift a) = _ at hs
  rw [ht'] at hs
  split_ifs at hs with h
  · have hh := smul_right_injective _ h0 hs
    have hr : radius a = 1 := (congrArg Prod.fst hh).symm
    have h1 : ht a = 1 := by unfold ht; rw [hr]; exact dial_at_start a.1
    linarith
  · have hm := smul_right_injective _ h0 hs
    have hr : (shift a).1 = radius a := congrArg Prod.fst hm
    by_cases hb : radius a ≤ 1/2
    · by_cases hr0 : radius a = 0
      · have hz : rot (delta a.1) (a.2:W).2.2 = (a.2:W).2.2 := by
          rw [shift, if_pos hb] at hm
          exact congrArg (fun x : W => x.2.2) hm
        have hδ : |delta a.1| < 1 := abs_lt.mpr ⟨by unfold delta; linarith [a.1.property.1], by unfold delta; linarith [a.1.property.2]⟩
        exact rot_ne ⟨_,a.2.property.2.2.1⟩ hδ (by unfold delta; exact sub_ne_zero.mpr hn) hz
      · have hp : 0 < radius a := lt_of_le_of_ne a.2.property.1.1 (Ne.symm hr0)
        rw [shift, if_pos hb] at hr
        exact hn (scalar_eq (t := a.1) (r := param a.2) hp hr)
    · have hpos : 0 < radius a := by linarith
      rw [shift, if_neg hb, hiShift, max_eq_left (le_of_not_ge hb)] at hr
      change min 1 (fac a * radius a) = radius a at hr
      rcases le_total (fac a * radius a) 1 with hh|hh
      · rw [min_eq_right hh] at hr
        exact hn (scalar_eq (t := a.1) (r := param a.2) hpos hr)
      · rw [min_eq_left hh] at hr
        have h1 : ht a = 1 := by unfold ht; rw [← hr]; exact dial_at_start a.1
        have h2 : (a.1:ℝ) = 1 := ht'.symm.trans h1
        have hh' : 1 ≤ (1 + ((a.1:ℝ)-2/3) * radius a)⁻¹ * radius a := hh
        rw [h2, ← hr] at hh'
        norm_num at hh'

universe u
lemma lift_counterexample {X : Type} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [LocallyConnectedSpace X] [ContractibleSpace X] (f : X → X) (hf : Continuous f)
    (hn : ∀ x, f x ≠ x) : ¬ (type_of% @OMA.S_mo_448657.main.{u}) := by
  letI : MetricSpace (ULift.{u} X) := MetricSpace.induced ULift.down ULift.down_injective inferInstance
  let e : ULift.{u} X ≃ₜ X := Homeomorph.ulift
  have : CompactSpace (ULift.{u} X) := ⟨by simpa only [e.symm.surjective.range_eq] using isCompact_range e.symm.continuous⟩
  have : ConnectedSpace (ULift.{u} X) := e.connectedSpace_iff.mpr inferInstance
  have : LocallyConnectedSpace (ULift.{u} X) := lc_quot e.symm.isQuotientMap
  have : ContractibleSpace (ULift.{u} X) := e.contractibleSpace
  intro h
  obtain ⟨x,hx⟩ := h (ULift.{u} X) (e.symm ∘ f ∘ e) (e.symm.continuous.comp (hf.comp e.continuous))
  exact hn (e x) (by simpa using congrArg e hx)
noncomputable def pack (a : Ty) : ℝ × W := (a.1, (a.1:ℝ) • (a.2:W))
abbrev Cone := ↥(range pack)
noncomputable def pack' (a : Ty) : Cone := ⟨pack a, mem_range_self _⟩
lemma pack_cont : Continuous pack := by unfold pack; fun_prop
lemma pack'_cont : Continuous pack' := pack_cont.subtype_mk _
lemma pack'_surj : Function.Surjective pack' := by
  rintro ⟨v,a,rfl⟩
  exact ⟨a,rfl⟩
instance cone_compact : CompactSpace Cone := isCompact_iff_compactSpace.mp (isCompact_range pack_cont)
lemma pack_quot : IsQuotientMap pack' := pack'_cont.isClosedMap.isQuotientMap pack'_cont pack'_surj
noncomputable def coneH (a : unitInterval × Cone) : Cone :=
  ⟨(1 - (a.1:ℝ)) • a.2.val, by
    rcases a with ⟨t,⟨_, ⟨s,y⟩,rfl⟩⟩
    have h0 : 0 ≤ 1 - (t:ℝ) := sub_nonneg.mpr t.property.2
    have h1 : 1 - (t:ℝ) ≤ 1 := by linarith [t.property.1]
    let r : unitInterval := ⟨(1 - (t:ℝ)) * (s:ℝ), mul_nonneg h0 s.property.1, mul_le_one₀ h1 s.property.1 s.property.2⟩
    refine ⟨(r,y), ?_⟩
    change ((1 - (t:ℝ)) * (s:ℝ), ((1 - (t:ℝ)) * (s:ℝ)) • (y:W)) =
      ((1 - (t:ℝ)) * (s:ℝ), (1 - (t:ℝ)) • ((s:ℝ) • (y:W)))
    rw [smul_smul]⟩
instance cone_contract : ContractibleSpace Cone := by
  apply (contractible_iff_id_nullhomotopic Cone).mpr
  refine ⟨pack' (0,⟨start,start_mem⟩), ⟨⟨coneH, ?_⟩, ?_, ?_⟩⟩
  · apply Continuous.subtype_mk
    change Continuous (fun a : unitInterval × Cone => (1 - (a.1:ℝ)) • a.2.val)
    fun_prop
  · intro x
    apply Subtype.ext
    change (1 - (0:ℝ)) • x.val = x.val
    simp
  · intro x
    apply Subtype.ext
    change (1 - (1:ℝ)) • x.val = ((0:ℝ), (0:ℝ) • start)
    simp only [sub_self, zero_smul]
    rfl
lemma out_mem (a : Ty) : rawOut a ∈ range pack := by
  let t : unitInterval := ⟨ht a, dial_mem a.1 (param a.2)⟩
  unfold rawOut
  split_ifs
  · exact ⟨(t, ⟨start,start_mem⟩), rfl⟩
  · exact ⟨(t, ⟨shift a,shift_in a⟩), rfl⟩
lemma out_zero (a : Ty) (ha : (a.1:ℝ) = 0) : rawOut a = (1,start) := by
  have hh : ht a = 1 := by unfold ht; rw [ha]; exact dial_zero (param a.2)
  simp [rawOut, ha, hh]
lemma cone_counter : ¬ (type_of% @OMA.S_mo_448657.main.{u}) := by
  have : LocallyConnectedSpace unitInterval := lc_convex (convex_Icc _ _)
  have : LocallyConnectedSpace Cone := lc_quot pack_quot
  classical
  choose g hg using pack'_surj
  let f : Cone → Cone := fun x => ⟨rawOut (g x), out_mem _⟩
  have hcomp (a : Ty) : f (pack' a) = ⟨rawOut a, out_mem a⟩ := by
    apply Subtype.ext
    change rawOut (g (pack' a)) = rawOut a
    have h := congrArg Subtype.val (hg (pack' a))
    have ht : ((g (pack' a)).1 : ℝ) = a.1 := congrArg Prod.fst h
    by_cases h0 : (a.1 : ℝ) = 0
    · rw [out_zero _ (ht.trans h0), out_zero _ h0]
    · congr 1
      apply Prod.ext
      · exact Subtype.ext ht
      · have hm : ((g (pack' a)).1 : ℝ) • ((g (pack' a)).2 : W) = (a.1 : ℝ) • (a.2 : W) := congrArg Prod.snd h
        rw [ht] at hm
        exact Subtype.ext (smul_right_injective _ h0 hm)
  have hcont : Continuous f := by
    apply pack_quot.continuous_iff.mpr
    exact (out_cont.subtype_mk out_mem).congr (fun a => (hcomp a).symm)
  apply lift_counterexample f hcont
  intro x
  obtain ⟨a,rfl⟩ := pack'_surj x
  intro h
  rw [hcomp] at h
  exact out_ne a (congrArg Subtype.val h)

end OMA.Peano

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448657.main) := by
  exact OMA.Peano.cone_counter
