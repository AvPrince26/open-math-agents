import OMAStatements.S_mo_479581
import Mathlib

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
namespace OMAAux

abbrev X := ℕ → Bool

noncomputable def a (n : ℕ) : Ioc (0 : ℝ) 1 :=
  ⟨if n % 2 = 0 then 1 else (1/2)^ (n+1), by
    split <;> constructor <;> first | positivity | exact le_rfl | exact pow_le_one₀ (by norm_num) (by norm_num)⟩

noncomputable def p (b : ℕ → Ioc (0 : ℝ) 1) (n : ℕ) : Icc (0 : ℝ) 1 :=
  ⟨(b n : ℝ) / (1 + b n), by
    have hb := (b n).2.1
    constructor
    · positivity
    · exact (div_le_one (by positivity)).2 (by linarith)⟩

noncomputable abbrev ber (r : Icc (0 : ℝ) 1) := bernoulliMeasure true false r
noncomputable abbrev P (q : ℕ → Icc (0 : ℝ) 1) : Measure X := Measure.infinitePi (fun n => ber (q n))
noncomputable abbrev μ := P (p a)

lemma a_cluster : MapClusterPt 0 atTop (fun n => (a n : ℝ)) := by
  have ht : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ _; omega) tendsto_id
  have ht' : Tendsto (fun n : ℕ => 2*n+1+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ _; omega) tendsto_id
  have h : Tendsto (fun n : ℕ => (a (2*n+1) : ℝ)) atTop (𝓝 0) := by
    convert (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) < 1)).comp ht' using 1
    funext n
    simp [a]
  exact ClusterPt.mono h.mapClusterPt (by simpa only [Filter.map_map, Function.comp_def] using Filter.map_mono (m := fun n => (a n : ℝ)) ht)

lemma mass_true (r : Icc (0 : ℝ) 1) : ber r {true} = ENNReal.ofReal r := by
  simp [ber, bernoulliMeasure, Measure.add_apply]
  change (↑(unitInterval.toNNReal r) : ℝ≥0∞) = ↑(Real.toNNReal (r : ℝ))
  apply congrArg (fun z : NNReal => (z : ℝ≥0∞))
  apply NNReal.eq
  rw [unitInterval.coe_toNNReal, Real.coe_toNNReal _ r.2.1]

lemma mass_false (r : Icc (0 : ℝ) 1) : ber r {false} = ENNReal.ofReal (1-r) := by
  simp [ber, bernoulliMeasure, Measure.add_apply]
  change (↑(unitInterval.toNNReal (unitInterval.symm r)) : ℝ≥0∞) = ↑(Real.toNNReal (1 - (r : ℝ)))
  apply congrArg (fun z : NNReal => (z : ℝ≥0∞))
  apply NNReal.eq
  rw [unitInterval.coe_toNNReal, Real.coe_toNNReal _ (sub_nonneg.mpr r.2.2)]
  rfl

lemma even_mass (n : ℕ) (h : n % 2 = 0) (b : Bool) : ber (p a n) {b} = 2⁻¹ := by
  cases b
  · rw [mass_false]
    norm_num [a, p, h, ENNReal.ofReal_div_of_pos]
  · rw [mass_true]
    norm_num [a, p, h, ENNReal.ofReal_div_of_pos]

lemma pos_mass (n : ℕ) (b : Bool) : ber (p a n) {b} ≠ 0 := by
  have hb := (a n).2.1
  cases b
  · rw [mass_false, ne_eq, ENNReal.ofReal_eq_zero]
    apply not_le.mpr
    change 0 < 1 - (a n : ℝ) / (1 + a n)
    exact sub_pos.mpr ((div_lt_one (by positivity)).2 (by linarith))
  · rw [mass_true, ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (by change 0 < (a n : ℝ) / (1 + a n); positivity)

lemma nonatomic : NullSingletonClass μ := by
  constructor
  intro x
  have lepow (n : ℕ) : μ {x} ≤ (2⁻¹ : ℝ≥0∞)^n := by
    let s := (Finset.range n).image (fun i => 2*i)
    calc
      μ {x} ≤ μ ((s : Set ℕ).pi (fun i => {x i})) := measure_mono (by simp [Set.singleton_subset_iff, Set.mem_pi])
      _ = _ := by
        change (Measure.infinitePi (fun i => ber (p a i))) ((s : Set ℕ).pi (fun i => {x i})) = _
        rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
        rw [Finset.prod_congr rfl (g := fun _ => (2⁻¹ : ℝ≥0∞))]
        · rw [Finset.prod_const, Finset.card_image_of_injective _ (by intro i j h; change 2*i = 2*j at h; omega), Finset.card_range]
        · intro i hi
          apply even_mass
          rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
          omega
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (Eventually.of_forall lepow)) bot_le

abbrev OddI := {i : ℕ // i % 2 ≠ 0}

def slice (s : Finset OddI) : Set X := {x | ∀ i : OddI, x i = decide (i ∈ s)}

lemma mslice (s : Finset OddI) : MeasurableSet (slice s) := by
  have h := MeasurableSet.iInter (fun i : OddI => (measurable_pi_apply (i : ℕ) : Measurable (fun x : X => x i)) (measurableSet_singleton (decide (i ∈ s))))
  convert h using 1
  ext x
  simp [slice]

lemma slice_conull : μ (⋃ s : Finset OddI, slice s)ᶜ = 0 := by
  classical
  let E (n : ℕ) : Set X := if n % 2 = 0 then ∅ else {x | x n = true}
  have hm (n : ℕ) : μ (E n) ≤ (2⁻¹ : ℝ≥0∞)^(n+1) := by
    by_cases hn : n % 2 = 0
    · simp [E, hn]
    have he : E n = (fun x : X => x n) ⁻¹' {true} := by simp [E, hn]; rfl
    rw [he, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton _)]
    change Measure.map (fun x : X => x n) (Measure.infinitePi (fun i => ber (p a i))) {true} ≤ _
    rw [Measure.infinitePi_map_eval, mass_true]
    have hn' := (a n).2.1
    calc
      ENNReal.ofReal ((p a n : ℝ)) ≤ ENNReal.ofReal (a n : ℝ) := by
        apply ENNReal.ofReal_le_ofReal
        exact div_le_self hn'.le (by linarith)
      _ = _ := by simp [a, hn, ENNReal.ofReal_pow, ENNReal.inv_pow]
  have hlim : μ (limsup E atTop) = 0 := by
    apply measure_limsup_atTop_eq_zero
    apply ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hm) ?_)
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    norm_num
    exact ENNReal.mul_lt_top (by simp) (by simp)
  apply measure_mono_null _ hlim
  intro x hx
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [iInf_eq_iInter, iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
  intro N
  by_contra! hN
  let S : Finset OddI := ((Finset.range N).subtype (fun i : ℕ => i % 2 ≠ 0)).filter (fun i => x i = true)
  apply hx
  apply Set.mem_iUnion.mpr ⟨S, ?_⟩
  intro i
  by_cases hi : i.val < N
  · cases hb : x i <;> simp [S, hi, hb]
  · have hz := hN i (by omega)
    simp [E, i.property] at hz
    simp [S, hi, hz]

lemma split_pi {ι : Type} (r : ι → Prop) [DecidablePred r]
    (m : ι → Measure Bool) [∀ i, IsProbabilityMeasure (m i)] :
    Measure.map (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Bool) r).symm
      ((Measure.infinitePi (fun i : {i // r i} => m i)).prod
       (Measure.infinitePi (fun i : {i // ¬ r i} => m i))) = Measure.infinitePi m := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  let l := s.subtype r
  let k := s.subtype (fun i => ¬ r i)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Bool) r
  change Measure.map e.symm _ _ = _
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  have he : e.symm ⁻¹' (↑s : Set ι).pi t =
      ((l : Set {i // r i}).pi (fun i => t i)) ×ˢ ((k : Set {i // ¬ r i}).pi (fun i => t i)) := by
    ext ⟨x,y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, l, k, Finset.mem_subtype]
    constructor
    · intro h
      constructor
      · intro i hi
        simpa [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, i.property] using h i hi
      · intro i hi
        simpa [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, i.property] using h i hi
    · rintro ⟨hx,hy⟩ i hi
      by_cases hr : r i
      · simpa [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hr] using hx ⟨i,hr⟩ hi
      · simpa [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hr] using hy ⟨i,hr⟩ hi
  rw [he, Measure.prod_prod,
    Measure.infinitePi_pi (fun i : Subtype r => m i) (s := l) (t := fun i => t i) (fun i _ => ht i),
    Measure.infinitePi_pi (fun i : {i // ¬r i} => m i) (s := k) (t := fun i => t i) (fun i _ => ht i)]
  dsimp only [l,k]
  rw [Finset.prod_subtype_eq_prod_filter (fun i => m i (t i)), Finset.prod_subtype_eq_prod_filter (fun i => m i (t i))]
  exact Finset.prod_filter_mul_prod_filter_not s r (fun i => m i (t i))

def bit (s : Finset ℕ) (i : ℕ) (b : Bool) := if i ∈ s then !b else b
lemma meas_bit (s : Finset ℕ) (i : ℕ) : Measurable (bit s i) := measurable_of_finite _

def flip (s : Finset ℕ) : X ≃ᵐ X where
  toFun x i := bit s i (x i)
  invFun x i := bit s i (x i)
  left_inv x := by funext i; by_cases hi : i ∈ s <;> simp [bit, hi]
  right_inv x := by funext i; by_cases hi : i ∈ s <;> simp [bit, hi]
  measurable_toFun := measurable_pi_lambda _ (fun i => (meas_bit s i).comp (measurable_pi_apply i))
  measurable_invFun := measurable_pi_lambda _ (fun i => (meas_bit s i).comp (measurable_pi_apply i))
lemma flip_apply (s : Finset ℕ) (x : X) (i : ℕ) : flip s x i = bit s i (x i) := rfl
lemma flip_sq (s : Finset ℕ) (x : X) : flip s (flip s x) = x := (flip s).left_inv x
lemma flip_comp (s t : Finset ℕ) : (flip s : X → X) ∘ flip t = flip (symmDiff s t) := by
  funext x i
  by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> simp [flip_apply, bit, Finset.mem_symmDiff, hi, hj]

lemma map_flip_ac (m : ℕ → Measure Bool) [∀ i, IsProbabilityMeasure (m i)]
    (h : ∀ i b, m i {b} ≠ 0) (s : Finset ℕ) :
    Measure.map (flip s) (Measure.infinitePi m) ≪ Measure.infinitePi m := by
  let m' (i : ℕ) := Measure.map (bit s i) (m i)
  have (i : ℕ) : IsProbabilityMeasure (m' i) := ⟨by
    change Measure.map (bit s i) (m i) univ = 1
    rw [Measure.map_apply (meas_bit s i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmap := Measure.infinitePi_map_pi m (meas_bit s)
  change Measure.map (flip s) _ = Measure.infinitePi m' at hmap
  rw [hmap, ← split_pi (fun i => i ∈ s) m', ← split_pi (fun i => i ∈ s) m]
  apply Measure.AbsolutelyContinuous.map
  swap
  · exact (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ => Bool) (fun i => i ∈ s)).symm.measurable
  have hr : (fun i : {i // i ∉ s} => m' i) = fun i : {i // i ∉ s} => m i := by
    funext i
    have hb : bit s i = id := by funext b; simp [bit, i.property]
    simp [m', hb]
  rw [hr]
  apply Measure.AbsolutelyContinuous.prod _ Measure.AbsolutelyContinuous.rfl
  intro A hz
  have hA : A = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hh : (Measure.infinitePi (fun i : {i // i ∈ s} => m i)) {x} ≤ 0 :=
      hz ▸ measure_mono (singleton_subset_iff.mpr hx)
    rw [Measure.infinitePi_singleton_of_fintype] at hh
    have hn : (∏ i : {i // i ∈ s}, m i {x i}) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => h i (x i))
    exact hn (nonpos_iff_eq_zero.mp hh)
  simp [hA]

lemma map_flip_eq (m : ℕ → Measure Bool) [∀ i, IsProbabilityMeasure (m i)]
    (s : Finset ℕ) (hs : ∀ i ∈ s, m i {true} = m i {false}) :
    Measure.map (flip s) (Measure.infinitePi m) = Measure.infinitePi m := by
  change Measure.map (fun (x : X) i => bit s i (x i)) _ = _
  rw [Measure.infinitePi_map_pi m (meas_bit s)]
  congr 1
  funext i
  by_cases hi : i ∈ s
  · apply Measure.ext_of_singleton
    intro b
    rw [Measure.map_apply (meas_bit s i) (measurableSet_singleton _)]
    have he : bit s i ⁻¹' {b} = {!b} := by
      ext c; cases c <;> cases b <;> simp [bit, hi]
    rw [he]
    cases b <;> simp [hs i hi]
  · have hb : bit s i = id := by funext b; simp [bit, hi]
    simp [hb]

def liftS (s : Finset OddI) : Finset ℕ := s.map ⟨Subtype.val, Subtype.val_injective⟩
lemma mem_lift (s : Finset OddI) (i : OddI) : i.val ∈ liftS s ↔ i ∈ s := by
  simp [liftS]
lemma not_lift_even (s : Finset OddI) {i : ℕ} (hi : i % 2 = 0) : i ∉ liftS s := by
  intro he
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp he
  exact j.property hi
lemma lift_symm (s t : Finset OddI) : liftS (symmDiff s t) = symmDiff (liftS s) (liftS t) := by
  ext i
  by_cases hi : i % 2 = 0
  · simp [not_lift_even _ hi, Finset.mem_symmDiff]
  · let j : OddI := ⟨i,hi⟩
    change j.val ∈ liftS (symmDiff s t) ↔ j.val ∈ symmDiff (liftS s) (liftS t)
    simp only [mem_lift, Finset.mem_symmDiff]

lemma pre_slice (s t : Finset OddI) : flip (liftS s) ⁻¹' slice t = slice (symmDiff s t) := by
  ext x
  simp only [Set.mem_preimage, slice, Set.mem_ofPred_eq, flip_apply, bit, mem_lift, Finset.mem_symmDiff]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> cases x i <;> simp [hi, hj]

lemma slices_disj {s t : Finset OddI} (hne : s ≠ t) : Disjoint (slice s) (slice t) := by
  refine Set.disjoint_left.mpr (fun x hx hy => hne ?_)
  ext i
  have h : decide (i ∈ s) = decide (i ∈ t) := (hx i).symm.trans (hy i)
  simpa using h

noncomputable def component (μ : Measure X) (s : Finset OddI) : Measure X :=
  Measure.map (flip (liftS s)) (μ.restrict (slice ∅))
noncomputable def refM (μ : Measure X) : Measure X := Measure.sum (component μ)

lemma component_univ (μ : Measure X) (s : Finset OddI) : component μ s univ = μ (slice ∅) := by
  rw [component, Measure.map_apply (flip _).measurable MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]

lemma component_support (μ : Measure X) (s : Finset OddI) : component μ s (slice s)ᶜ = 0 := by
  rw [component, Measure.map_apply (flip _).measurable (mslice _).compl, preimage_compl, pre_slice]
  simp [Measure.restrict_apply (mslice _).compl]

lemma ref_ac (μ : Measure X) (hac : ∀ s, Measure.map (flip s) μ ≪ μ) : refM μ ≪ μ := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hz
  rw [refM, Measure.sum_apply _ hA]
  apply ENNReal.tsum_eq_zero.mpr
  intro s
  exact (((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).map (flip (liftS s)).measurable).trans (hac _)) hz

lemma ac_ref (μ : Measure X) (hac : ∀ s, Measure.map (flip s) μ ≪ μ)
    (hcov : μ (⋃ s : Finset OddI, slice s)ᶜ = 0) : μ ≪ refM μ := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hAz
  rw [refM, Measure.sum_apply _ hA, ENNReal.tsum_eq_zero] at hAz
  have hpart (s : Finset OddI) : μ (A ∩ slice s) = 0 := by
    have hz := hAz s
    rw [component, Measure.map_apply (flip _).measurable hA,
      Measure.restrict_apply ((flip _).measurable hA)] at hz
    have hh : (flip (liftS s)) ⁻¹' (A ∩ slice s) = (flip (liftS s)) ⁻¹' A ∩ slice ∅ := by
      rw [Set.preimage_inter, pre_slice, symmDiff_self]
      rfl
    rw [← hh] at hz
    have hf : Measure.map (flip (liftS s)) μ (A ∩ slice s) = 0 := by
      rw [Measure.map_apply (flip _).measurable (hA.inter (mslice _)), hz]
    have he := (hac (liftS s)).map (flip (liftS s)).measurable
    rw [Measure.map_map (flip _).measurable (flip _).measurable, show (flip (liftS s) : X → X) ∘ flip (liftS s) = id from funext (flip_sq _), Measure.map_id] at he
    exact he hf
  refine measure_mono_null ?_ (measure_union_null (measure_iUnion_null hpart) hcov)
  intro x hx
  by_cases hm : x ∈ ⋃ s : Finset OddI, slice s
  · obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hm
    exact Or.inl (Set.mem_iUnion.mpr ⟨s,hx,hs⟩)
  · exact Or.inr hm

lemma ref_sfinite (μ : Measure X) [IsFiniteMeasure μ] : SigmaFinite (refM μ) := by
  let B := (⋃ s : Finset OddI, slice s)ᶜ
  apply Measure.sigmaFinite_of_countable (S := insert B (Set.range slice)) ((Set.countable_range _).insert _)
  · intro A hA
    rcases hA with rfl | ⟨s,rfl⟩
    · have hm : MeasurableSet B := (MeasurableSet.iUnion mslice).compl
      rw [refM, Measure.sum_apply _ hm]
      have hz : ∀ s, component μ s B = 0 := fun s =>
        measure_mono_null (compl_subset_compl.mpr (subset_iUnion slice s)) (component_support μ s)
      simp [hz]
    · rw [refM, Measure.sum_apply _ (mslice s), tsum_eq_single s]
      · exact lt_of_le_of_lt (measure_mono (subset_univ _)) (by rw [component_univ]; exact measure_lt_top _ _)
      · intro t ht
        exact measure_mono_null (fun _ hx hy => Set.disjoint_left.mp (slices_disj (Ne.symm ht)) hx hy) (component_support μ t)
  · ext x
    simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_range, Set.mem_univ, iff_true]
    by_cases h : x ∈ ⋃ s : Finset OddI, slice s
    · obtain ⟨s,hs⟩ := Set.mem_iUnion.mp h
      exact ⟨slice s, Or.inr ⟨s,rfl⟩, hs⟩
    · exact ⟨B, Or.inl rfl, h⟩

lemma ref_infinite (μ : Measure X) [IsProbabilityMeasure μ] (h : μ ≪ refM μ) : refM μ univ = ⊤ := by
  have : Infinite OddI := Infinite.of_injective
    (fun n : ℕ => (⟨2*n+1, by omega⟩ : OddI)) (by
      intro n m h
      have e := congrArg (fun i : OddI => i.val) h
      change 2*n+1 = 2*m+1 at e
      omega)
  have : Infinite (Finset OddI) := Infinite.of_injective _ Finset.singleton_injective
  rw [refM, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [component_univ]
  apply ENNReal.tsum_const_eq_top_of_ne_zero
  intro hz
  have hz' : refM μ univ = 0 := by simp [refM, Measure.sum_apply, component_univ, hz]
  have hh := h hz'
  simp at hh

lemma ref_odd (m : Measure X) (s : Finset OddI) : Measure.map (flip (liftS s)) (refM m) = refM m := by
  rw [refM, Measure.map_sum (flip _).measurable.aemeasurable]
  have he (t : Finset OddI) : Measure.map (flip (liftS s)) (component m t) = component m (symmDiff s t) := by
    simp only [component, Measure.map_map (flip _).measurable (flip _).measurable, flip_comp, lift_symm]
  simp_rw [he]
  ext A hA
  rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  let e : Finset OddI ≃ Finset OddI := ⟨symmDiff s, symmDiff s, symmDiff_symmDiff_cancel_left s, symmDiff_symmDiff_cancel_left s⟩
  exact e.tsum_eq (fun t => component m t A)

lemma ref_even (s : Finset ℕ) (hs : ∀ i ∈ s, i % 2 = 0) : Measure.map (flip s) (refM μ) = refM μ := by
  have hm : Measure.map (flip s) μ = μ := map_flip_eq (fun i => ber (p a i)) s (fun i hi => (even_mass i (hs i hi) true).trans (even_mass i (hs i hi) false).symm)
  have hb : (flip s) ⁻¹' slice ∅ = slice ∅ := by
    ext x
    change (∀ i : OddI, bit s i (x i) = decide (i ∈ (∅ : Finset OddI))) ↔ _
    have hi (i : OddI) : i.val ∉ s := fun h => i.property (hs _ h)
    simp [slice, bit, hi]
  have hr : Measure.map (flip s) (μ.restrict (slice ∅)) = μ.restrict (slice ∅) := by
    ext A hA
    rw [Measure.map_apply (flip s).measurable hA, Measure.restrict_apply ((flip s).measurable hA),
      Measure.restrict_apply hA, ← hb, ← Set.preimage_inter,
      ← Measure.map_apply (flip s).measurable (hA.inter (mslice _)), hm, hb]
  simp only [refM, Measure.map_sum (flip _).measurable.aemeasurable]
  congr 1
  funext t
  rw [component, Measure.map_map (flip _).measurable (flip _).measurable, flip_comp, symmDiff_comm, ← flip_comp,
    ← Measure.map_map (flip _).measurable (flip _).measurable, hr]

lemma ref_flip (s : Finset ℕ) : Measure.map (flip s) (refM μ) = refM μ := by
  let r := s.subtype (fun i => i % 2 ≠ 0)
  let l := s.filter (fun i => i % 2 = 0)
  have hl : ∀ i ∈ l, i % 2 = 0 := fun i hi => (Finset.mem_filter.mp hi).2
  have he : s = symmDiff l (liftS r) := by
    ext i
    by_cases hi : i % 2 = 0
    · simp [l, hi, Finset.mem_symmDiff, not_lift_even _ hi]
    · let j : OddI := ⟨i,hi⟩
      change j.val ∈ s ↔ j.val ∈ symmDiff l (liftS r)
      rw [Finset.mem_symmDiff, mem_lift]
      simp [l, r, j, hi]
  conv_lhs => rw [he, ← flip_comp, ← Measure.map_map (flip _).measurable (flip _).measurable, ref_odd, ref_even l hl]

lemma obstruction {X : Type} [MeasurableSpace X] {H : Subgroup (Equiv.Perm X)}
    (σ ν : Measure X) [IsProbabilityMeasure σ] [SigmaFinite ν] [ErgodicSMul H X σ]
    (hσ : σ ≪ ν) (hν : ν ≪ σ) (hinf : ν univ = ⊤)
    (hm : ∀ g : H, Measurable (g : Equiv.Perm X))
    (hp : ∀ g : H, Measure.map (g : Equiv.Perm X) ν = ν) : False := by
  let f := σ.rnDeriv ν
  have hmf : Measurable f := Measure.measurable_rnDeriv _ _
  have hwd : ν.withDensity f = σ := Measure.withDensity_rnDeriv_eq _ _ hσ
  have hi (g : H) : (fun x => f (g • x)) =ᵐ[σ] f := by
    let e : X ≃ᵐ X := ⟨g.val, hm g, hm g⁻¹⟩
    have hmp : Measure.map e σ = σ := by
      ext s hs
      rw [Measure.map_apply e.measurable hs]
      exact measure_preimage_smul σ g s
    have h := e.measurableEmbedding.rnDeriv_map σ ν
    rw [hmp, show Measure.map e ν = ν from hp g] at h
    exact hσ.ae_le h
  have ht : ∀ c : ℝ≥0∞, 0 < c → σ {x | c ≤ f x} = 0 := by
    intro c hc
    let s := {x | c ≤ f x}
    have hs : MeasurableSet s := measurableSet_le measurable_const hmf
    have he := aeconst_of_forall_preimage_smul_ae_eq H hs.nullMeasurableSet (fun g => by
      filter_upwards [hi g] with x hx
      change (c ≤ f (g • x)) = (c ≤ f x)
      rw [hx])
    rcases eventuallyConst_set.mp he with hfull | hem
    · exfalso
      have hnull : ν sᶜ = 0 := hν (ae_iff.mp hfull)
      have hv : ν s = ⊤ := by
        have hh := measure_add_measure_compl (μ := ν) hs
        rw [hnull, add_zero, hinf] at hh
        exact hh
      have hh : c * ν s ≤ σ s := by
        rw [← hwd, withDensity_apply _ hs, ← setLIntegral_const]
        exact setLIntegral_mono' hs (fun x hx => hx)
      rw [hv, ENNReal.mul_top hc.ne'] at hh
      exact (measure_lt_top σ s).ne (top_le_iff.mp hh)
    · have hh := ae_iff.mp hem
      calc
        σ {x | c ≤ f x} = σ {x | x ∈ s} := congrArg (fun t : Set X => σ t) (Set.ext (fun _ => Iff.rfl))
        _ = 0 := by simpa only [not_not] using hh
  have hfzero : f =ᵐ[σ] 0 := by
    have hv : ∀ᵐ x ∂σ, ∀ n : ℕ, ¬ (2⁻¹ : ℝ≥0∞)^n ≤ f x :=
      ae_all_iff.mpr (fun n => ae_iff.mpr (by simpa only [not_not] using ht _ (pos_iff_ne_zero.mpr (pow_ne_zero n (by norm_num)))))
    filter_upwards [hv] with x hx
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
      (Eventually.of_forall (fun n => (lt_of_not_ge (hx n)).le))) bot_le
  have hz : σ univ = 0 := by
    rw [← hwd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_congr_ae (hν.ae_le hfzero)]
    exact lintegral_zero
  simp at hz

lemma piecewise_mp {α : Type} [MeasurableSpace α] [MeasurableEq α]
    (ν : Measure α) (e : α ≃ᵐ α) (t : ℕ → α ≃ᵐ α)
    (hp : ∀ n, Measure.map (t n) ν = ν) (ht : ∀ x, ∃ n, e x = t n x) :
    Measure.map e ν = ν := by
  let s (n : ℕ) := {x | e x = t n x}
  let d := disjointed s
  have hd : ∀ n, MeasurableSet (d n) := MeasurableSet.disjointed (fun n => measurableSet_eq_fun e.measurable (t n).measurable)
  have hdis : Pairwise (Function.onFun Disjoint d) := disjoint_disjointed s
  have hu : ⋃ n, d n = univ := by
    rw [iUnion_disjointed]
    ext x
    simpa [s] using ht x
  have eqd (n : ℕ) (x : α) (hx : x ∈ d n) : e x = t n x := disjointed_le s n hx
  ext A hA
  rw [Measure.map_apply e.measurable hA]
  have h1 : e ⁻¹' A = ⋃ n, e ⁻¹' A ∩ d n := by rw [← inter_iUnion, hu, inter_univ]
  have h2 : A = ⋃ n, e '' (e ⁻¹' A ∩ d n) := by
    rw [← image_iUnion, ← h1, image_preimage_eq _ e.surjective]
  have hd' : Pairwise (Function.onFun Disjoint (fun n => e ⁻¹' A ∩ d n)) := fun i j hne =>
    (hdis hne).mono inter_subset_right inter_subset_right
  nth_rw 1 [h1]
  conv_rhs => rw [h2]
  rw [measure_iUnion hd' (fun n => (e.measurable hA).inter (hd n)),
      measure_iUnion (fun i j hne => (hd' hne).image (e.injective.injOn (s := univ)) (subset_univ _) (subset_univ _))
        (fun n => e.measurableEmbedding.measurableSet_image.mpr ((e.measurable hA).inter (hd n)))]
  congr 1
  funext n
  rw [Set.image_congr (fun x hx => eqd n x hx.2)]
  symm
  calc
    _ = (Measure.map (t n) ν) ((t n) '' (e ⁻¹' A ∩ d n)) := by rw [hp n]
    _ = _ := by rw [(t n).measurableEmbedding.map_apply, preimage_image_eq _ (t n).injective]

end OMAAux

open OMAAux

-- Problem: Existence of ergodic subgroup invariant to a product measure
-- Upstream: formal-conjectures statements/mo-479581.lean:0 (declaration OMA.S_mo_479581.main)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479581.main) := by
  classical
  intro h
  obtain ⟨q,H,h1,h2,h3,h4⟩ := h a a_cluster nonatomic
  change μ ≪ P q at h1
  change P q ≪ μ at h2
  have : ErgodicSMul H X (P q) := h4
  have hflip : ∀ s, Measure.map (flip s) μ ≪ μ := map_flip_ac (fun i => ber (p a i)) pos_mass
  have hac := ac_ref μ hflip slice_conull
  have : SigmaFinite (refM μ) := ref_sfinite μ
  apply obstruction (P q) (refM μ) (h2.trans hac) ((ref_ac μ hflip).trans h1) (ref_infinite μ hac) (fun g => (h3 g g.prop).1)
  intro g
  let e : X ≃ᵐ X := ⟨g.val, (h3 g g.prop).1, (h3 g⁻¹ (g⁻¹).prop).1⟩
  let t (n : ℕ) : X ≃ᵐ X := flip ((Encodable.decode (α := Finset ℕ) n).getD ∅)
  change Measure.map e (refM μ) = refM μ
  apply piecewise_mp _ e t (fun n => ref_flip _)
  intro x
  obtain ⟨π,hπ,hx⟩ := (h3 g g.prop).2 x
  let s : Finset ℕ := hπ.toFinset.filter (fun i => e x i ≠ x i)
  use Encodable.encode s
  change e x = flip ((Encodable.decode (Encodable.encode s)).getD ∅) x
  rw [Encodable.encodek]
  funext i
  change e x i = bit s i (x i)
  by_cases he : e x i = x i
  · simp [s, bit, he]
  · have hπi : π i ≠ i := by
      intro heq
      apply he
      change (g.val x) i = x i
      rw [hx i, heq]
    have his : i ∈ s := by simpa [s, he] using hπi
    rw [bit, if_pos his]
    cases hi : x i <;> cases hj : e x i <;> simp_all