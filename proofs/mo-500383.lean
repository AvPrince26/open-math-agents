import OMAStatements.S_mo_500383
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

-- Problem: Fadell-Neuwirth fibration for simplicial variant of Fulton-MacPherson compactification
-- Upstream: formal-conjectures statements/mo-500383.lean:0 (declaration OMA.S_mo_500383.main)

open OMA.S_mo_500383 Set MeasureTheory Filter
open scoped Topology

namespace OMA

section Calculus

variable {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma sinha_integral_cont {H : Y → ℝ → E} (hc : Continuous (Function.uncurry H)) :
    Continuous (fun y => ∫ t in (0 : ℝ)..1, H y t) := by
  have hslice (y : Y) : IntervalIntegrable (H y) volume 0 1 :=
    (hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  apply continuous_iff_continuousAt.mpr
  intro y
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hb : ∀ᶠ u in 𝓝 y, ∀ t ∈ Icc (0 : ℝ) 1, ‖H u t - H y t‖ < ε / 2 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have h : Continuous (fun p : Y × ℝ => H p.1 p.2 - H y p.2) :=
      hc.sub (hc.comp (continuous_const.prodMk continuous_snd))
    have hh := Metric.tendsto_nhds.mp (h.continuousAt (x := (y, t))) (ε / 2) (half_pos hε)
    simpa only [sub_self, dist_zero_right] using hh
  filter_upwards [hb] with u hu
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hslice u) (hslice y)]
  have hbnd : ‖∫ t in (0 : ℝ)..1, (H u t - H y t)‖ ≤ (ε / 2) * |(1 : ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le (by norm_num)] at ht
    exact (hu t ⟨ht.1.le, ht.2⟩).le
  norm_num at hbnd
  linarith

-- Average the derivative on the chord before applying it to the direction.
noncomputable def sinhaChord (D : Y → E → E →L[ℝ] E) (y : Y) (x w v : E) : E :=
  ∫ t in (0 : ℝ)..1, D y (w + t • (x - w)) v

lemma sinhaChord_cont {D : Y → E → E →L[ℝ] E}
    (hD : Continuous (fun p : Y × E => D p.1 p.2)) :
    Continuous (fun p : Y × E × E × E => sinhaChord D p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  apply sinha_integral_cont
  have hseg : Continuous (fun p : (Y × E × E × E) × ℝ =>
      p.1.2.2.1 + p.2 • (p.1.2.1 - p.1.2.2.1)) := by fun_prop
  exact (hD.comp (continuous_fst.fst.prodMk hseg)).clm_apply (by fun_prop)

lemma sinhaChord_diag {T : Type*} [CompleteSpace E] (D : T → E → E →L[ℝ] E) (y : T) (x v : E) :
    sinhaChord D y x x v = D y x v := by
  simp [sinhaChord]

lemma sinhaChord_eq [CompleteSpace E] {f : Y → E → E} {D : Y → E → E →L[ℝ] E}
    (hD : Continuous (fun p : Y × E => D p.1 p.2))
    (hf : ∀ y x, HasFDerivAt (f y) (D y x) x) (y : Y) (x w v : E) (r : ℝ)
    (hv : r • v = x - w) : r • sinhaChord D y x w v = f y x - f y w := by
  unfold sinhaChord
  rw [← intervalIntegral.integral_smul]
  simp only [← map_smul, hv]
  have hseg : Continuous (fun t : ℝ => w + t • (x - w)) := by fun_prop
  have hc : Continuous (fun t : ℝ => D y (w + t • (x - w)) (x - w)) :=
    (hD.comp (continuous_const.prodMk hseg)).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f y (w + s • (x - w)))
      (D y (w + t • (x - w)) (x - w)) t := by
    apply (hf y _).comp_hasDerivAt
    simpa using (HasDerivAt.smul_const (hasDerivAt_id t) (x - w)).const_add w
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 1)

lemma sinha_fderiv_inj {f g : E → E} (h : Function.LeftInverse g f) {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    Function.Injective (fderiv ℝ f x) := by
  have hh := hg.hasFDerivAt.comp x hf.hasFDerivAt
  have hgf : g ∘ f = id := funext h
  rw [hgf] at hh
  have he := hh.unique (hasFDerivAt_id x)
  intro u v huv
  have e := congrArg (fun k : E →L[ℝ] E => k u - k v) he
  apply sub_eq_zero.mp
  simpa [huv] using e.symm

end Calculus

section Lift

abbrev SE (m : ℕ) := EuclideanSpace ℝ (Fin m)
variable {m k : ℕ} {M : Set (SE m)} {Y : Type*} [TopologicalSpace Y]

noncomputable def sinhaIn (c : Conf M k) : SinhaCompact M k :=
  ⟨sinhaEmbed M k c, subset_closure (mem_range_self c)⟩

lemma sinhaIn_dense : DenseRange (sinhaIn (M := M) (k := k)) := by
  have h := (denseRange_inclusion_iff (s := range (sinhaEmbed M k)) subset_closure).mpr Subset.rfl
  apply h.mono
  rintro _ ⟨⟨v, c, rfl⟩, rfl⟩
  exact ⟨c, rfl⟩

def sinhaConfMap (f : SE m → SE m) (hj : Function.Injective f)
    (hm : ∀ x ∈ M, f x ∈ M) (c : Conf M k) : Conf M k :=
  ⟨fun i => ⟨f (c.1 i), hm _ (c.1 i).2⟩, fun _ _ h =>
    c.2 (Subtype.ext (hj (congrArg Subtype.val h)))⟩

lemma sinha_coords_cont : Continuous (fun z : SinhaCompact M k => z.1.1) :=
  continuous_fst.comp continuous_subtype_val

lemma sinha_pos_cont (i : Fin k) : Continuous (fun z : SinhaCompact M k => (z.1.1 i : SE m)) :=
  continuous_subtype_val.comp ((continuous_apply i).comp sinha_coords_cont)

lemma sinha_dir_cont (p : PairIdx k) : Continuous (fun z : SinhaCompact M k => (z.1.2 p : SE m)) :=
  continuous_subtype_val.comp ((continuous_apply p).comp (continuous_snd.comp continuous_subtype_val))

lemma sinha_pair_ne (c : Conf M k) (p : PairIdx k) : (c.1 p.1.1 : SE m) - c.1 p.1.2 ≠ 0 :=
  fun h => p.2 (c.2 (Subtype.ext (sub_eq_zero.mp h)))

lemma sinha_pair_eq (z : SinhaCompact M k) (p : PairIdx k) :
    ‖(z.1.1 p.1.1 : SE m) - z.1.1 p.1.2‖ • (z.1.2 p : SE m) =
      (z.1.1 p.1.1 : SE m) - z.1.1 p.1.2 := by
  have hc := (sinha_pos_cont (M := M) p.1.1).sub (sinha_pos_cont p.1.2)
  refine sinhaIn_dense.induction_on z (isClosed_eq (hc.norm.smul (sinha_dir_cont p)) hc) ?_
  intro c
  let d : SE m := (c.1 p.1.1 : SE m) - c.1 p.1.2
  change ‖d‖ • (‖d‖⁻¹ • d) = d
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sinha_pair_ne c p)), one_smul]

noncomputable def sinhaNormalize (v : SE m) : SE m := ‖v‖⁻¹ • v

lemma sinhaNormalize_smul (v : SE m) {r : ℝ} (hr : 0 < r) :
    sinhaNormalize (r • v) = sinhaNormalize v := by
  unfold sinhaNormalize
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hr.ne', mul_one]

set_option maxHeartbeats 600000 in
lemma sinha_lift (f : Y → SE m → SE m) (A : Y → SE m → SE m → SE m → SE m)
    (hc : Continuous (fun p : Y × SE m => f p.1 p.2))
    (hj : ∀ y, Function.Injective (f y)) (hm : ∀ y x, x ∈ M → f y x ∈ M)
    (hAc : Continuous (fun p : Y × SE m × SE m × SE m => A p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hdiag : ∀ y x v, v ≠ 0 → A y x x v ≠ 0)
    (hchord : ∀ y x w v (r : ℝ), r • v = x - w → r • A y x w v = f y x - f y w) :
    ∃ F : Y × SinhaCompact M k → SinhaCompact M k, Continuous F ∧
      (∀ y z i, ((F (y, z)).1.1 i : SE m) = f y (z.1.1 i)) ∧
      (∀ y c, F (y, sinhaIn c) = sinhaIn (sinhaConfMap (f y) (hj y) (hm y) c)) := by
  let B (q : Y × SinhaCompact M k) (p : PairIdx k) : SE m :=
    A q.1 (q.2.1.1 p.1.1) (q.2.1.1 p.1.2) (q.2.1.2 p)
  have hB (p : PairIdx k) : Continuous (fun q => B q p) :=
    hAc.comp (continuous_fst.prodMk (((sinha_pos_cont p.1.1).comp continuous_snd).prodMk
      (((sinha_pos_cont p.1.2).comp continuous_snd).prodMk ((sinha_dir_cont p).comp continuous_snd))))
  have hrel (q : Y × SinhaCompact M k) (p : PairIdx k) :
      ‖(q.2.1.1 p.1.1 : SE m) - q.2.1.1 p.1.2‖ • B q p =
      f q.1 (q.2.1.1 p.1.1) - f q.1 (q.2.1.1 p.1.2) :=
    hchord _ _ _ _ _ (sinha_pair_eq q.2 p)
  have hn (q : Y × SinhaCompact M k) (p : PairIdx k) : B q p ≠ 0 := by
    by_cases he : (q.2.1.1 p.1.1 : SE m) = q.2.1.1 p.1.2
    · have hv : ‖(q.2.1.2 p : SE m)‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using (q.2.1.2 p).2
      have hv' : (q.2.1.2 p : SE m) ≠ 0 := by
        intro h
        simp [h] at hv
      unfold B
      rw [he]
      exact hdiag _ _ _ hv'
    · intro h
      have hh := hrel q p
      rw [h, smul_zero] at hh
      exact he (hj q.1 (sub_eq_zero.mp hh.symm))
  let G (q : Y × SinhaCompact M k) : (Fin k → M) × (PairIdx k → Sphere m) :=
    (fun i => ⟨f q.1 (q.2.1.1 i), hm _ _ (q.2.1.1 i).2⟩,
     fun p => ⟨sinhaNormalize (B q p), by
       change dist (sinhaNormalize (B q p)) 0 = 1
       rw [dist_zero_right, sinhaNormalize, norm_smul, Real.norm_eq_abs,
         abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn q p))]⟩)
  have hG : Continuous G := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      apply Continuous.subtype_mk
      exact hc.comp (continuous_fst.prodMk ((sinha_pos_cont i).comp continuous_snd))
    · apply continuous_pi
      intro p
      apply Continuous.subtype_mk
      exact ((hB p).norm.inv₀ (fun q => norm_ne_zero_iff.mpr (hn q p))).smul (hB p)
  have hG_in (y : Y) (c : Conf M k) : G (y, sinhaIn c) = sinhaEmbed M k (sinhaConfMap (f y) (hj y) (hm y) c) := by
    refine Prod.ext rfl ?_
    funext p
    apply Subtype.ext
    change sinhaNormalize (B (y, sinhaIn c) p) =
      sinhaNormalize (f y (c.1 p.1.1) - f y (c.1 p.1.2))
    have hh := hrel (y, sinhaIn c) p
    change ‖(c.1 p.1.1 : SE m) - c.1 p.1.2‖ • B (y, sinhaIn c) p =
      f y (c.1 p.1.1) - f y (c.1 p.1.2) at hh
    rw [← hh, sinhaNormalize_smul _ (norm_pos_iff.mpr (sinha_pair_ne c p))]
  have hmem (q : Y × SinhaCompact M k) : G q ∈ closure (range (sinhaEmbed M k)) := by
    rcases q with ⟨y, z⟩
    have hGy : Continuous (fun z => G (y, z)) := hG.comp (continuous_const.prodMk continuous_id)
    refine sinhaIn_dense.induction_on z (isClosed_closure.preimage hGy) ?_
    intro c
    exact subset_closure ⟨_, (hG_in y c).symm⟩
  refine ⟨fun q => ⟨G q, hmem q⟩, hG.subtype_mk _, fun _ _ _ => rfl, ?_⟩
  intro y c
  exact Subtype.ext (hG_in y c)

end Lift

section Trivialization

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]

lemma sinha_trivial (U : Set P) (a : P) (p : X → P) (hp : Continuous p)
    (F G : U × X → X) (hF : Continuous F) (hG : Continuous G)
    (l : ∀ y z, G (y, F (y, z)) = z) (r : ∀ y z, F (y, G (y, z)) = z)
    (h : ∀ (y : U) (z : X), p z = a → p (F (y, z)) = y.1)
    (j : ∀ (y : U) (z : X), p z = y.1 → p (G (y, z)) = a) :
    ∃ e : (U × {z : X // p z = a}) ≃ₜ {z : X // p z ∈ U},
      ∀ (y : U) (z : {z : X // p z = a}), p (e (y, z)).1 = y.1 := by
  let base (z : {z : X // p z ∈ U}) : U := ⟨p z.1, z.2⟩
  have hb : Continuous base := (hp.comp continuous_subtype_val).subtype_mk _
  let fw (q : U × {z : X // p z = a}) : {z : X // p z ∈ U} :=
    ⟨F (q.1, q.2.1), (h q.1 q.2.1 q.2.2).symm ▸ q.1.2⟩
  let bw (z : {z : X // p z ∈ U}) : U × {z : X // p z = a} :=
    (base z, ⟨G (base z, z.1), j (base z) z.1 rfl⟩)
  have hbase (q : U × {z : X // p z = a}) : base (fw q) = q.1 :=
    Subtype.ext (h q.1 q.2.1 q.2.2)
  have hl (q : U × {z : X // p z = a}) : bw (fw q) = q := by
    apply Prod.ext (hbase q)
    apply Subtype.ext
    change G (base (fw q), F (q.1, q.2.1)) = q.2.1
    rw [hbase, l]
  let e : (U × {z : X // p z = a}) ≃ₜ {z : X // p z ∈ U} :=
    { toEquiv := ⟨fw, bw, hl, fun z => Subtype.ext (r (base z) z.1)⟩
      continuous_toFun := (hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      continuous_invFun := hb.prodMk ((hG.comp (hb.prodMk continuous_subtype_val)).subtype_mk _) }
  exact ⟨e, fun y z => h y z.1 z.2⟩

end Trivialization
end OMA

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_500383.main := by
  intro m n M a iso
  have hiφ (y : iso.U) : Function.Injective (iso.φ y) := Function.LeftInverse.injective (iso.ψ_φ y)
  have hiψ (y : iso.U) : Function.Injective (iso.ψ y) := Function.LeftInverse.injective (iso.φ_ψ y)
  have dφ (y : iso.U) (x : SE m) : Function.Injective (fderiv ℝ (iso.φ y) x) :=
    sinha_fderiv_inj (iso.ψ_φ y) (iso.diff_φ y x) (iso.diff_ψ y _)
  have dψ (y : iso.U) (x : SE m) : Function.Injective (fderiv ℝ (iso.ψ y) x) :=
    sinha_fderiv_inj (iso.φ_ψ y) (iso.diff_ψ y x) (iso.diff_φ y _)
  obtain ⟨F, hF, hFc, hFi⟩ := sinha_lift (k := n + 1) iso.φ
    (sinhaChord (fun y x => fderiv ℝ (iso.φ y) x)) iso.continuous_φ hiφ iso.φ_mem
    (sinhaChord_cont iso.continuous_fderiv_φ)
    (fun y x v hv => by rw [sinhaChord_diag]; exact fun h => hv (dφ y x (h.trans (map_zero _).symm)))
    (sinhaChord_eq iso.continuous_fderiv_φ (fun y x => (iso.diff_φ y x).hasFDerivAt))
  obtain ⟨G, hG, hGc, hGi⟩ := sinha_lift (k := n + 1) iso.ψ
    (sinhaChord (fun y x => fderiv ℝ (iso.ψ y) x)) iso.continuous_ψ hiψ iso.ψ_mem
    (sinhaChord_cont iso.continuous_fderiv_ψ)
    (fun y x v hv => by rw [sinhaChord_diag]; exact fun h => hv (dψ y x (h.trans (map_zero _).symm)))
    (sinhaChord_eq iso.continuous_fderiv_ψ (fun y x => (iso.diff_ψ y x).hasFDerivAt))
  have contF (y : iso.U) : Continuous (fun z => F (y, z)) := hF.comp (continuous_const.prodMk continuous_id)
  have contG (y : iso.U) : Continuous (fun z => G (y, z)) := hG.comp (continuous_const.prodMk continuous_id)
  have l (y : iso.U) (z : SinhaCompact M (n + 1)) : G (y, F (y, z)) = z := by
    refine sinhaIn_dense.induction_on z (isClosed_eq ((contG y).comp (contF y)) continuous_id) ?_
    intro c
    change G (y, F (y, sinhaIn c)) = sinhaIn c
    rw [hFi, hGi]
    apply congrArg sinhaIn
    apply Subtype.ext
    funext i
    exact Subtype.ext (iso.ψ_φ y (c.1 i))
  have r (y : iso.U) (z : SinhaCompact M (n + 1)) : F (y, G (y, z)) = z := by
    refine sinhaIn_dense.induction_on z (isClosed_eq ((contF y).comp (contG y)) continuous_id) ?_
    intro c
    change F (y, G (y, sinhaIn c)) = sinhaIn c
    rw [hGi, hFi]
    apply congrArg sinhaIn
    apply Subtype.ext
    funext i
    exact Subtype.ext (iso.φ_ψ y (c.1 i))
  have hp : Continuous (pr1 (M := M) (n := n)) := (continuous_apply 0).comp sinha_coords_cont
  refine sinha_trivial iso.U a pr1 hp F G hF hG l r ?_ ?_
  · intro y z hz
    apply Subtype.ext
    change ((F (y, z)).1.1 0 : SE m) = (y.1 : SE m)
    rw [hFc y z 0]
    change iso.φ y (pr1 z : SE m) = _
    rw [hz, iso.φ_base]
  · intro y z hz
    apply Subtype.ext
    change ((G (y, z)).1.1 0 : SE m) = (a : SE m)
    rw [hGc y z 0]
    change iso.ψ y (pr1 z : SE m) = _
    rw [hz, ← iso.φ_base y, iso.ψ_φ]