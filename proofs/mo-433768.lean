import OMAStatements.S_mo_433768
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Analysis.Convex.Cone.Extension

open OMA.S_mo_433768 MeasureTheory Filter
open scoped Topology BoundedContinuousFunction CompactlySupported

namespace OMA.Riesz

lemma pb {d k} (f : Test d k) (i : PartialIndex d k) (x : Space d) : |partialDerivative i f.1 x| ≤ testNorm f := by
  obtain ⟨M, hM, b⟩ := f.2.2
  apply le_csSup
  · exact ⟨M, by rintro _ ⟨j, y, rfl⟩; exact b j y⟩
  · exact ⟨i, x, rfl⟩

lemma nb {d k} (f : Test d k) {C : ℝ} (h : ∀ (i : PartialIndex d k) x, |partialDerivative i f.1 x| ≤ C) : testNorm f ≤ C := by
  apply csSup_le
  · let i : PartialIndex d k := ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩
    exact ⟨_, i, 0, rfl⟩
  · rintro _ ⟨i, x, rfl⟩
    exact h i x

lemma nonneg {d k} (f : Test d k) : 0 ≤ testNorm f :=
  (abs_nonneg _).trans (pb f ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩ 0)

lemma cd {d k} {f : Space d → ℝ} (hf : ContDiff ℝ (k : ℕ) f) (i : PartialIndex d k) : ContDiff ℝ (i.1.val : ℕ) f :=
  hf.of_le (by exact_mod_cast (Nat.le_of_lt_succ i.1.isLt))

lemma pcont {d k} {f : Space d → ℝ} (hf : ContDiff ℝ (k : ℕ) f) (i : PartialIndex d k) : Continuous (partialDerivative i f) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i.1.val => Space d) ℝ (fun j => EuclideanSpace.single (i.2 j) 1)).continuous.comp ((cd hf i).continuous_iteratedFDeriv le_rfl)

lemma pzero {d k} (i : PartialIndex d k) : partialDerivative i (0 : Space d → ℝ) = 0 := by
  funext x
  simp [partialDerivative]

lemma padd {d k} (i : PartialIndex d k) {f g : Space d → ℝ}
    (hf : ContDiff ℝ (k : ℕ) f) (hg : ContDiff ℝ (k : ℕ) g) :
    partialDerivative i (f + g) = partialDerivative i f + partialDerivative i g := by
  funext x
  unfold partialDerivative
  rw [iteratedFDeriv_add (cd hf i) (cd hg i)]
  rfl

lemma psmul {d k} (i : PartialIndex d k) (c : ℝ) {f : Space d → ℝ}
    (hf : ContDiff ℝ (k : ℕ) f) : partialDerivative i (c • f) = c • partialDerivative i f := by
  funext x
  unfold partialDerivative
  rw [iteratedFDeriv_const_smul_apply (cd hf i).contDiffAt]
  rfl

noncomputable def TS (d k : ℕ) : Submodule ℝ (Space d → ℝ) where
  carrier := {f | ContDiff ℝ (k : ℕ) f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : PartialIndex d k) x, |partialDerivative i f x| ≤ M}
  zero_mem' := ⟨contDiff_const, 0, le_rfl, fun i x => by rw [pzero]; simp⟩
  add_mem' := by
    rintro f g ⟨hf, A, hA, ha⟩ ⟨hg, B, hB, hb⟩
    refine ⟨hf.add hg, A+B, add_nonneg hA hB, fun i x => ?_⟩
    rw [padd i hf hg]
    exact (abs_add_le ..).trans (add_le_add (ha i x) (hb i x))
  smul_mem' := by
    rintro c f ⟨hf, A, hA, ha⟩
    refine ⟨hf.const_smul c, |c| * A, mul_nonneg (abs_nonneg _) hA, fun i x => ?_⟩
    rw [psmul i c hf]
    change |c * partialDerivative i f x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha i x) (abs_nonneg _)

abbrev toTS {d k : ℕ} (f : Test d k) : TS d k := ⟨f.1, f.2⟩
abbrev toTest {d k : ℕ} (f : TS d k) : Test d k := ⟨f.1, f.2⟩

noncomputable def mkBC {X : Type*} [TopologicalSpace X] (f : X → ℝ) (h : Continuous f)
    (b : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) : X →ᵇ ℝ where
  toContinuousMap := ⟨f, h⟩
  map_bounded' := by
    obtain ⟨C, hC⟩ := b
    exact ⟨C+C, fun x y => (dist_le_norm_add_norm _ _).trans (add_le_add (hC x) (hC y))⟩

noncomputable def component {d k} (f : Test d k) (i : PartialIndex d k) : Space d →ᵇ ℝ :=
  mkBC (partialDerivative i f.1) (pcont f.2.1 i) ⟨testNorm f, pb f i⟩

abbrev Ix (d k : ℕ) := Bool × PartialIndex d k
abbrev Amb (X I : Type*) [TopologicalSpace X] := I → X →ᵇ ℝ

noncomputable def J (d k : ℕ) : TS d k →ₗ[ℝ] Amb (Space d) (Ix d k) where
  toFun f i := if i.1 then -component (toTest f) i.2 else component (toTest f) i.2
  map_add' f g := by
    funext i
    apply BoundedContinuousFunction.ext
    intro x
    have h := congrFun (padd i.2 (toTest f).2.1 (toTest g).2.1) x
    rcases i with ⟨a, i⟩
    cases a
    · exact h
    · change partialDerivative i (f.1 + g.1) x = partialDerivative i f.1 x + partialDerivative i g.1 x at h
      change -partialDerivative i (f.1 + g.1) x = -partialDerivative i f.1 x + -partialDerivative i g.1 x
      rw [h, neg_add]
  map_smul' c f := by
    funext i
    apply BoundedContinuousFunction.ext
    intro x
    have h := congrFun (psmul i.2 c (toTest f).2.1) x
    rcases i with ⟨a, i⟩
    cases a
    · exact h
    · change partialDerivative i (c • f.1) x = c * partialDerivative i f.1 x at h
      change -partialDerivative i (c • f.1) x = c * -partialDerivative i f.1 x
      rw [h, mul_neg]

lemma j_inj (d k : ℕ) : Function.Injective (J d k) := by
  intro f g h
  apply Subtype.ext
  funext x
  let i : PartialIndex d k := ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩
  have he := congrArg (fun z : Amb (Space d) (Ix d k) => z (false,i) x) h
  change partialDerivative i f.1 x = partialDerivative i g.1 x at he
  simpa [partialDerivative, i] using he

lemma posval {X I : Type*} [TopologicalSpace X] [Fintype I]
    (f : Amb X I) (i : I) (x : X) : max (f i x) 0 ≤ ‖(f ⊔ 0 : Amb X I)‖ := by
  calc
    _ ≤ ‖(f ⊔ 0 : Amb X I) i x‖ := by
      change max (f i x) 0 ≤ |max (f i x) 0|
      exact le_abs_self _
    _ ≤ ‖(f ⊔ 0 : Amb X I) i‖ := BoundedContinuousFunction.norm_coe_le_norm _ _
    _ ≤ _ := norm_le_pi_norm _ _

lemma jbound {d k} (f : TS d k) : testNorm (toTest f) ≤ ‖(J d k f ⊔ 0 : Amb (Space d) (Ix d k))‖ := by
  apply nb
  intro i x
  rw [abs_eq_max_neg]
  exact max_le ((le_max_left _ _).trans (posval (J d k f) (false,i) x))
    ((le_max_left _ _).trans (posval (J d k f) (true,i) x))

lemma poshom {X I : Type*} [TopologicalSpace X] [Fintype I]
    (c : ℝ) (hc : 0 < c) (f : Amb X I) : ‖(c • f) ⊔ 0‖ = c * ‖(f ⊔ 0 : Amb X I)‖ := by
  have eq : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
    funext i
    apply BoundedContinuousFunction.ext
    intro x
    change max (c * f i x) 0 = c * max (f i x) 0
    rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos hc]

lemma posadd {X I : Type*} [TopologicalSpace X] [Fintype I] (f g : Amb X I) :
    ‖(f + g) ⊔ 0‖ ≤ ‖(f ⊔ 0 : Amb X I)‖ + ‖(g ⊔ 0 : Amb X I)‖ := by
  have hn : 0 ≤ ‖(f ⊔ 0 : Amb X I)‖ + ‖(g ⊔ 0 : Amb X I)‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg hn).2
  intro i
  apply (BoundedContinuousFunction.norm_le hn).2
  intro x
  change |max (f i x + g i x) 0| ≤ _
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (add_le_add ((le_max_left _ _).trans (posval f i x)) ((le_max_left _ _).trans (posval g i x))) hn

lemma posExtend {X I : Type*} [TopologicalSpace X] [Fintype I]
    (S : Submodule ℝ (Amb X I)) (L : S →ₗ[ℝ] ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ f : S, L f ≤ C * ‖(f.1 ⊔ 0 : Amb X I)‖) :
    ∃ G : Amb X I →ₗ[ℝ] ℝ, (∀ f : S, G f = L f) ∧
      (∀ f, G f ≤ C * ‖(f ⊔ 0 : Amb X I)‖) ∧ (∀ f, 0 ≤ f → 0 ≤ G f) := by
  let N (f : Amb X I) := C * ‖(f ⊔ 0 : Amb X I)‖
  have hom (c : ℝ) (hc : 0 < c) (f : Amb X I) : N (c • f) = c * N f := by
    dsimp only [N]
    rw [poshom c hc f]
    ring
  have add (f g : Amb X I) : N (f + g) ≤ N f + N g := by
    dsimp only [N]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (posadd f g) hC
  let P : Amb X I →ₗ.[ℝ] ℝ := ⟨S,L⟩
  obtain ⟨G, hG, hg⟩ := exists_extension_of_le_sublinear P N hom add hL
  refine ⟨G, hG, hg, fun f hf => ?_⟩
  have hh : (-f) ⊔ 0 = 0 := sup_eq_right.mpr (neg_nonpos.mpr hf)
  have H := hg (-f)
  change G (-f) ≤ C * ‖(-f) ⊔ 0‖ at H
  rwa [hh, norm_zero, mul_zero, map_neg, neg_nonpos] at H

noncomputable def forgetCS {X : Type*} [TopologicalSpace X] : C_c(X, ℝ) →ₗ[ℝ] (X →ᵇ ℝ) where
  toFun f := mkBC f f.continuous (f.hasCompactSupport.exists_bound_of_continuous f.continuous)
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

noncomputable def bump (d : ℕ) (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : Space d) := ⟨r, 2*r, hr, by linarith⟩

lemma posRMK {d : ℕ} (G : (Space d →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hG : ∀ f, 0 ≤ f → 0 ≤ G f) (C : ℝ)
    (hC : ∀ f, 0 ≤ f → ‖f‖ ≤ 1 → G f ≤ C) :
    ∃ μ : Measure (Space d), IsFiniteMeasure μ ∧ ∀ f : C_c(Space d, ℝ), G (forgetCS f) = ∫ x, f x ∂μ := by
  let Λ : C_c(Space d, ℝ) →ₚ[ℝ] ℝ := ⟨G.comp forgetCS, by
    intro f g h
    change G (forgetCS f) ≤ G (forgetCS g)
    rw [← sub_nonneg, ← map_sub]
    apply hG
    intro x
    exact sub_nonneg.mpr (h x)⟩
  refine ⟨RealRMK.rieszMeasure Λ, ⟨?_⟩, fun f => (RealRMK.integral_rieszMeasure Λ f).symm⟩
  have h (K : Set (Space d)) (hK : IsCompact K) : RealRMK.rieszMeasure Λ K ≤ ENNReal.ofReal C := by
    obtain ⟨r, hr⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
    let b := bump d (max r 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    let f : C_c(Space d, ℝ) := ⟨⟨b, b.continuous⟩, b.hasCompactSupport⟩
    have hfk : ∀ x ∈ K, f x = 1 := by
      intro x hx
      apply b.one_of_mem_closedBall
      change dist x 0 ≤ max r 1
      exact (by simpa using hr x hx : dist x 0 ≤ r).trans (le_max_left _ _)
    apply (RealRMK.rieszMeasure_le_of_eq_one Λ (fun x => b.nonneg) hK hfk).trans
    apply ENNReal.ofReal_le_ofReal
    exact hC _ (fun x => b.nonneg) ((BoundedContinuousFunction.norm_le (by norm_num)).2 (fun x => by
      change |b x| ≤ 1
      rw [abs_of_nonneg b.nonneg]; exact b.le_one))
  rw [Measure.Regular.innerRegular.measure_eq_iSup isOpen_univ]
  exact (iSup_le fun K => iSup_le fun _ => iSup_le fun hK => h K hK).trans_lt ENNReal.ofReal_lt_top

noncomputable def ins {X I : Type*} [TopologicalSpace X] [DecidableEq I] (i : I) : (X →ᵇ ℝ) →ₗ[ℝ] Amb X I where
  toFun f j := if j = i then f else 0
  map_add' f g := by funext j; by_cases h : j = i <;> simp [h]
  map_smul' c f := by funext j; by_cases h : j = i <;> simp [h]

lemma rmkAll {d : ℕ} {I : Type*} [Fintype I]
    (G : Amb (Space d) I →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ f, G f ≤ C * ‖(f ⊔ 0 : Amb (Space d) I)‖) (hp : ∀ f, 0 ≤ f → 0 ≤ G f) :
    ∃ μ : I → Measure (Space d), (∀ i, IsFiniteMeasure (μ i)) ∧
      ∀ f : I → C_c(Space d, ℝ), G (fun i => forgetCS (f i)) = ∑ i, ∫ x, f i x ∂μ i := by
  classical
  have he (i : I) := posRMK (G.comp (ins i)) (fun f hf => hp _ (fun j => by
    change 0 ≤ (if j = i then f else 0)
    split <;> simp_all)) C (fun f hf hn => by
    have hp' : 0 ≤ ins i f := fun j => by
      change 0 ≤ (if j = i then f else 0)
      split <;> simp_all
    have H := hb (ins i f)
    rw [sup_eq_left.mpr hp'] at H
    apply H.trans
    apply (mul_le_mul_of_nonneg_left _ hC).trans_eq (mul_one C)
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro j
    change ‖(if j = i then f else 0)‖ ≤ 1
    split <;> simp_all)
  choose μ hm hμ using he
  refine ⟨μ, hm, fun f => ?_⟩
  have eq : (∑ i, ins i (forgetCS (f i))) = (fun i => forgetCS (f i)) := by
    funext j
    rw [Finset.sum_apply]
    simp [ins]
  rw [← eq, map_sum]
  exact Finset.sum_congr rfl (fun i _ => hμ i (f i))

noncomputable def scale (d n : ℕ) : Space d →L[ℝ] Space d :=
  ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (Space d)

noncomputable def cut (d n : ℕ) : ContDiffBump (0 : Space d) := bump d (n+1) (by positivity)

lemma cut_eq (d n : ℕ) : (cut d n : Space d → ℝ) = (bump d 1 (by norm_num)) ∘ scale d n := by
  funext x
  simp only [Function.comp_apply, ContDiffBump.apply, cut, bump, sub_zero, scale, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inv_one, one_smul, mul_one, div_one]
  rw [mul_div_cancel_right₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]

lemma scale_norm (d n : ℕ) : ‖scale d n‖ ≤ 1 := by
  rw [scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_one₀ (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)) (norm_nonneg _) ContinuousLinearMap.norm_id_le

lemma smoothBound {d : ℕ} {f : Space d → ℝ} (hf : HasCompactSupport f) (hs : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  have h (j : ℕ) := (hf.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous (hs.continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.mpr le_top))
  choose C hC using h
  refine ⟨∑ j ∈ Finset.range (k+1), max (C j) 0, Finset.sum_nonneg (fun _ _ => le_max_right _ _), ?_⟩
  intro j hj x
  exact (hC j x).trans ((le_max_left _ _).trans (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))

lemma cut_bound (d k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n j : ℕ, j ≤ k → ∀ x,
    ‖iteratedFDeriv ℝ j (cut d n) x‖ ≤ C := by
  let b := bump d 1 (by norm_num)
  obtain ⟨C, hC, hb⟩ := smoothBound b.hasCompactSupport b.contDiff k
  refine ⟨C, hC, fun n j hj x => ?_⟩
  rw [cut_eq, (scale d n).iteratedFDeriv_comp_right (b.contDiff (n := (k : ℕ∞))) x (by exact_mod_cast hj)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j b (scale d n x)‖ * ∏ _l : Fin j, ‖scale d n‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ C * 1 := by
      gcongr
      · exact hb j hj _
      · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (scale_norm d n)
    _ = C := mul_one _

lemma pbound {d k} {f : Space d → ℝ} (i : PartialIndex d k) (x : Space d) :
    |partialDerivative i f x| ≤ ‖iteratedFDeriv ℝ i.1.val f x‖ := by
  simpa [partialDerivative, Real.norm_eq_abs, EuclideanSpace.norm_single] using
    (iteratedFDeriv ℝ i.1.val f x).le_opNorm (fun j => EuclideanSpace.single (i.2 j) (1 : ℝ))

lemma fullBound {d k : ℕ} (f : Test d k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j f.1 x‖ ≤ C := by
  classical
  let C : ℝ := ∑ j ∈ Finset.range (k+1), (Fintype.card (Fin j → Fin d) : ℝ) * testNorm f
  have hC (j : ℕ) : 0 ≤ (Fintype.card (Fin j → Fin d) : ℝ) * testNorm f := mul_nonneg (by positivity) (nonneg f)
  refine ⟨C, Finset.sum_nonneg (fun j _ => hC j), ?_⟩
  intro j hj x
  let T := iteratedFDeriv ℝ j f.1 x
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg (fun j _ => hC j))
  intro v
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hv (l : Fin j) : (∑ a : Fin d, (b.repr (v l) a) • b a) = v l := b.sum_repr _
  conv_lhs => rw [show v = (fun l => ∑ a : Fin d, (b.repr (v l) a) • b a) from funext (fun l => (hv l).symm)]
  change ‖T.toMultilinearMap (fun l => ∑ a : Fin d, (b.repr (v l) a) • b a)‖ ≤ _
  rw [MultilinearMap.map_sum]
  calc
    ‖∑ r : Fin j → Fin d, T.toMultilinearMap (fun l => b.repr (v l) (r l) • b (r l))‖ ≤
        ∑ r : Fin j → Fin d, ‖T.toMultilinearMap (fun l => b.repr (v l) (r l) • b (r l))‖ := norm_sum_le _ _
    _ ≤ ∑ _r : Fin j → Fin d, testNorm f * ∏ l, ‖v l‖ := by
      gcongr with r
      rw [MultilinearMap.map_smul_univ, norm_smul, norm_prod]
      have hb (a : Fin d) : b a = EuclideanSpace.single a (1 : ℝ) := EuclideanSpace.basisFun_apply (Fin d) ℝ a
      have hr (l : Fin j) : ‖b.repr (v l) (r l)‖ ≤ ‖v l‖ := by
        change ‖(EuclideanSpace.basisFun (Fin d) ℝ).repr (v l) (r l)‖ ≤ _
        rw [EuclideanSpace.basisFun_repr]
        exact PiLp.norm_apply_le (v l) (r l)
      have hT : ‖T.toMultilinearMap (fun l => b (r l))‖ ≤ testNorm f := by
        simp only [hb]
        exact pb f ⟨⟨j, Nat.lt_succ_of_le hj⟩, r⟩ x
      calc
        _ ≤ (∏ l, ‖v l‖) * testNorm f := by gcongr; exact hr _
        _ = _ := mul_comm _ _
    _ = ((Fintype.card (Fin j → Fin d) : ℝ) * testNorm f) * ∏ l, ‖v l‖ := by simp [mul_assoc]
    _ ≤ C * ∏ l, ‖v l‖ := by
      gcongr
      exact Finset.single_le_sum (fun a _ => hC a) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

lemma approx {d k} (f : Test d k) : ∃ (g : ℕ → Test d k) (B : ℝ),
    0 ≤ B ∧ (∀ n, HasCompactSupport (g n).1) ∧ (∀ n, testNorm (g n) ≤ B) ∧
    (∀ (i : PartialIndex d k) x, (fun n => partialDerivative i (g n).1 x) =ᶠ[atTop] (fun _ => partialDerivative i f.1 x)) := by
  obtain ⟨A, hA, hfa⟩ := fullBound f
  obtain ⟨D, hD, hcut⟩ := cut_bound d k
  let B : ℝ := ∑ j ∈ Finset.range (k+1), ∑ l ∈ Finset.range (j+1), (j.choose l : ℝ) * D * A
  have hs (j l : ℕ) : 0 ≤ (j.choose l : ℝ) * D * A := by positivity
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun l _ => hs j l))
  let u (n : ℕ) := fun x => cut d n x * f.1 x
  have hc (n : ℕ) : ContDiff ℝ (k : ℕ) (cut d n : Space d → ℝ) := (cut d n).contDiff (n := (k : ℕ∞))
  have hb (n : ℕ) (i : PartialIndex d k) x : |partialDerivative i (u n) x| ≤ B := by
    let j := i.1.val
    have hj : j ≤ k := Nat.le_of_lt_succ i.1.isLt
    apply (pbound i x).trans
    apply (norm_iteratedFDeriv_mul_le (hc n) f.2.1 x (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ k)).trans
    calc
      _ ≤ ∑ l ∈ Finset.range (j+1), (j.choose l : ℝ) * D * A := by
        apply Finset.sum_le_sum
        intro l hl
        have hl' := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
        gcongr
        · exact hcut n l (hl'.trans hj) x
        · exact hfa (j-l) ((Nat.sub_le ..).trans hj) x
      _ ≤ B := Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.range (a+1), (a.choose b : ℝ) * D * A)
        (fun a _ => Finset.sum_nonneg (fun b _ => hs a b)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  let g (n : ℕ) : Test d k := ⟨u n, (hc n).mul f.2.1, B, hB, hb n⟩
  refine ⟨g, B, hB, fun n => (cut d n).hasCompactSupport.mul_right, fun n => nb (g n) (hb n), ?_⟩
  intro i x
  obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop m] with n hn
  have hnx : x ∈ Metric.ball (0 : Space d) (cut d n).rIn := by
    change dist x 0 < (n : ℝ) + 1
    rw [dist_zero_right]
    linarith [show (m : ℝ) ≤ n by exact_mod_cast hn]
  have he : u n =ᶠ[𝓝 x] f.1 := by
    filter_upwards [(cut d n).eventuallyEq_one_of_mem_ball hnx] with y hy
    change cut d n y = 1 at hy
    simp [u, hy]
  change partialDerivative i (u n) x = partialDerivative i f.1 x
  unfold partialDerivative
  rw [(he.iteratedFDeriv ℝ i.1.val).eq_of_nhds]

abbrev Weights (d k : ℕ) := Ix d k → Measure (Space d)

noncomputable def sumInt {d k} (μ : Weights d k) (hμ : ∀ i, IsFiniteMeasure (μ i)) :
    Amb (Space d) (Ix d k) →ₗ[ℝ] ℝ where
  toFun z := ∑ i, ∫ x, z i x ∂μ i
  map_add' z w := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    letI := hμ i
    exact integral_add ((z i).integrable (μ i)) ((w i).integrable (μ i))
  map_smul' c z := by
    rw [smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_const_mul c (fun x => z i x)

noncomputable def realized {d k} (μ : Weights d k) (hμ : ∀ i, IsFiniteMeasure (μ i)) : TS d k →ₗ[ℝ] ℝ :=
  (sumInt μ hμ).comp (J d k)

lemma realized_eq {d k} (μ : Weights d k) (hμ : ∀ i, IsFiniteMeasure (μ i)) (f : TS d k) :
    realized μ hμ f = ∑ i : PartialIndex d k, ((∫ x, partialDerivative i f.1 x ∂μ (false,i)) -
      (∫ x, partialDerivative i f.1 x ∂μ (true,i))) := by
  change (∑ i : Ix d k, ∫ x, J d k f i x ∂μ i) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ x, -partialDerivative i f.1 x ∂μ (true,i)) + (∫ x, partialDerivative i f.1 x ∂μ (false,i)) = _
  rw [integral_neg, sub_eq_add_neg, add_comm]

lemma getWeights {d k} {σ : Test d k → ℝ} (h : HasRepresentation σ) :
    ∃ (μ : Weights d k) (hm : ∀ i, IsFiniteMeasure (μ i)), ∀ f : TS d k, σ (toTest f) = realized μ hm f := by
  obtain ⟨p, q, hpq, he⟩ := h
  let μ : Weights d k := fun i => if i.1 then q i.2 else p i.2
  have hm (i : Ix d k) : IsFiniteMeasure (μ i) := by
    rcases i with ⟨b,i⟩
    cases b
    · exact (hpq i).1
    · exact (hpq i).2
  exact ⟨μ, hm, fun f => (he (toTest f)).trans (realized_eq μ hm f).symm⟩

lemma realizedBound {d k} (μ : Weights d k) (hm : ∀ i, IsFiniteMeasure (μ i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : TS d k, |realized μ hm f| ≤ C * testNorm (toTest f) := by
  refine ⟨∑ i, (μ i).real Set.univ, Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg), fun f => ?_⟩
  change ‖∑ i : Ix d k, ∫ x, J d k f i x ∂μ i‖ ≤ _
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  letI := hm i
  apply (BoundedContinuousFunction.norm_integral_le_mul_norm (μ i) (J d k f i)).trans
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply (BoundedContinuousFunction.norm_le (nonneg (toTest f))).2
  intro x
  rcases i with ⟨b,i⟩
  cases b
  · exact pb (toTest f) i x
  · change |-partialDerivative i f.1 x| ≤ _
    rw [abs_neg]
    exact pb (toTest f) i x

lemma realizedLimit {d k} (μ : Weights d k) (hm : ∀ i, IsFiniteMeasure (μ i))
    (f : Test d k) (g : ℕ → Test d k) {B : ℝ} (hb : ∀ n, testNorm (g n) ≤ B)
    (he : ∀ (i : PartialIndex d k) x, (fun n => partialDerivative i (g n).1 x) =ᶠ[atTop] (fun _ => partialDerivative i f.1 x)) :
    Tendsto (fun n => realized μ hm (toTS (g n))) atTop (𝓝 (realized μ hm (toTS f))) := by
  have one (i : PartialIndex d k) (ν : Measure (Space d)) [IsFiniteMeasure ν] :
      Tendsto (fun n => ∫ x, partialDerivative i (g n).1 x ∂ν) atTop (𝓝 (∫ x, partialDerivative i f.1 x ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => B)
    · exact fun n => (pcont (g n).2.1 i).aestronglyMeasurable
    · exact integrable_const B
    · exact fun n => Eventually.of_forall (fun x => (pb (g n) i x).trans (hb n))
    · exact Eventually.of_forall (fun x => tendsto_const_nhds.congr' (he i x).symm)
  simp only [realized_eq]
  apply tendsto_finset_sum
  intro i _
  letI := hm (false,i)
  letI := hm (true,i)
  exact (one i (μ (false,i))).sub (one i (μ (true,i)))

lemma agreeCompact {d k} (ρ : TS d k →ₗ[ℝ] ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hρ : ∀ f : TS d k, ρ f ≤ C * testNorm (toTest f)) :
    ∃ (μ : Weights d k) (hm : ∀ i, IsFiniteMeasure (μ i)),
      ∀ f : TS d k, HasCompactSupport f.1 → ρ f = realized μ hm f := by
  let e := LinearEquiv.ofInjective (J d k) (j_inj d k)
  let L := ρ.comp e.symm.toLinearMap
  have hL (z : (J d k).range) : L z ≤ C * ‖(z.1 ⊔ 0 : Amb (Space d) (Ix d k))‖ := by
    have he : J d k (e.symm z) = z.1 := congrArg Subtype.val (e.apply_symm_apply z)
    exact (hρ (e.symm z)).trans (mul_le_mul_of_nonneg_left (he ▸ jbound (e.symm z)) hC)
  obtain ⟨G, hG, hb, hp⟩ := posExtend (J d k).range L C hC hL
  obtain ⟨μ, hm, hμ⟩ := rmkAll G hC hb hp
  refine ⟨μ, hm, fun f hf => ?_⟩
  have hJ (i : Ix d k) : HasCompactSupport (J d k f i : Space d → ℝ) := by
    let w (t : Space d [×i.2.1.val]→L[ℝ] ℝ) := t (fun j => EuclideanSpace.single (i.2.2 j) 1)
    have hP : HasCompactSupport (partialDerivative i.2 f.1) :=
      (hf.iteratedFDeriv (𝕜 := ℝ) i.2.1.val).comp_left (g := w) rfl
    rcases i with ⟨b,i⟩
    cases b
    · exact hP
    · exact hP.neg
  let v (i : Ix d k) : C_c(Space d, ℝ) := ⟨(J d k f i).toContinuousMap, hJ i⟩
  have hv : (fun i => forgetCS (v i)) = J d k f := by
    funext i
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  have he : G (J d k f) = ρ f := by
    have h := hG (e f)
    change G (J d k f) = ρ (e.symm (e f)) at h
    rwa [e.symm_apply_apply f] at h
  rw [← he, ← hv, hμ]
  rfl

end OMA.Riesz

open OMA.Riesz

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_433768.main := by
  classical
  intro d k hd hk ρ h
  have hs (n : ℕ) : ∃ (μ : Weights d k) (hm : ∀ i, IsFiniteMeasure (μ i)),
      ∀ f : TS d k, |realized μ hm f - ρ (toTest f)| ≤ (1 / ((n : ℝ) + 1)) * testNorm (toTest f) := by
    obtain ⟨σ, hσ, hb⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨μ, hm, he⟩ := getWeights hσ
    exact ⟨μ, hm, fun f => he f ▸ hb (toTest f)⟩
  choose μ hm hμ using hs
  have ht (f : TS d k) : Tendsto (fun n => realized (μ n) (hm n) f) atTop (𝓝 (ρ (toTest f))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by simpa [Real.dist_eq] using hμ n f)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (testNorm (toTest f)))
  let L : TS d k →ₗ[ℝ] ℝ :=
    { toFun := fun f => ρ (toTest f)
      map_add' := fun f g => tendsto_nhds_unique (ht (f+g)) (by
        simpa only [map_add] using (ht f).add (ht g))
      map_smul' := fun c f => tendsto_nhds_unique (ht (c • f)) (by
        simpa only [map_smul, smul_eq_mul, RingHom.id_apply] using (ht f).const_mul c) }
  obtain ⟨C, hC, hb⟩ := realizedBound (μ 0) (hm 0)
  have hL (f : TS d k) : L f ≤ (C+1) * testNorm (toTest f) := by
    have hh := (abs_le.mp (hμ 0 f)).1
    simp only [Nat.cast_zero, zero_add, div_one, one_mul] at hh
    have hz := (le_abs_self _).trans (hb f)
    change ρ (toTest f) ≤ _
    linarith
  obtain ⟨ν, hν, hcompact⟩ := agreeCompact L (C+1) (by positivity) hL
  have hall (f : Test d k) : ρ f = realized ν hν (toTS f) := by
    obtain ⟨g, B, hB, hg, hn, he⟩ := approx f
    have limν := realizedLimit ν hν f g hn he
    have hle (n : ℕ) : |realized (μ n) (hm n) (toTS f) - realized ν hν (toTS f)| ≤ (1 / ((n : ℝ) + 1)) * B := by
      have limμ := realizedLimit (μ n) (hm n) f g hn he
      apply le_of_tendsto ((limμ.sub limν).abs)
      apply Eventually.of_forall
      intro m
      rw [← hcompact (toTS (g m)) (hg m)]
      exact (hμ n (toTS (g m))).trans (mul_le_mul_of_nonneg_left (hn m) (by positivity))
    have heq := squeeze_zero (fun n => abs_nonneg (realized (μ n) (hm n) (toTS f) - realized ν hν (toTS f))) hle
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const B)
    exact tendsto_nhds_unique (ht (toTS f)) (tendsto_iff_dist_tendsto_zero.mpr (by simpa [Real.dist_eq] using heq))
  exact ⟨fun i => ν (false,i), fun i => ν (true,i), fun i => ⟨hν (false,i), hν (true,i)⟩,
    fun f => (hall f).trans (realized_eq ν hν (toTS f))⟩