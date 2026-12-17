import OMAStatements.S_mo_375916
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Instances.EReal.Lemmas

open OMA.S_mo_375916 MeasureTheory Set Filter
open scoped BigOperators Topology

namespace OMA
variable {α ι β : Type} [MeasurableSpace α] [Fintype ι] [Fintype β]
variable {μ : Measure α} [IsProbabilityMeasure μ]

lemma omp_word {T : α → α} (hT : Measurable T) {P : α → ι} (hP : IsObservation P)
    (k : ℕ) : IsObservation (word T P k) := by
  intro c
  have he : word T P k ⁻¹' {c} = ⋂ t : Fin k, (T^[t.val]) ⁻¹' (P ⁻¹' {c t}) := by
    ext x
    simp [word, funext_iff]
  rw [he]
  exact MeasurableSet.iInter fun t => (hT.iterate _) (hP (c t))

noncomputable def omp_crisp (P : α → ι) (i : ι) : α → ℝ := (P ⁻¹' {i}).indicator (fun _ => 1)

lemma omp_crisp_part (P : α → ι) (hP : IsObservation P) : IsPartitionOfUnity (omp_crisp P) := by
  classical
  refine ⟨fun i => measurable_const.indicator (hP i), ?_, ?_⟩
  · intro i x
    by_cases h : P x = i <;> simp [omp_crisp, h]
  · intro x
    rw [Finset.sum_eq_single (P x)]
    · simp [omp_crisp]
    · intro i hi hn
      simp [omp_crisp, Ne.symm hn]
    · simp

lemma omp_block_crisp (T : α → α) {n : ℕ} (P : α → Fin n) (k : ℕ) :
    block T (omp_crisp P) k = omp_crisp (word T P k) := by
  classical
  funext i x
  by_cases h : word T P k x = i
  · have ht (t : Fin k) : P (T^[t.val] x) = i t := congrFun h t
    simp [block, omp_crisp, h, ht]
  · obtain ⟨t, ht⟩ : ∃ t : Fin k, P (T^[t.val] x) ≠ i t := by
      by_contra! hh
      exact h (funext hh)
    rw [show omp_crisp (word T P k) i x = 0 by simp [omp_crisp, h]]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [omp_crisp, ht])

lemma omp_crisp_ent (P : α → ι) (hP : IsObservation P) :
    entropy μ (omp_crisp P) = observationEntropy μ P := by
  classical
  unfold entropy observationEntropy shannon
  refine Finset.sum_congr rfl fun i _ => ?_
  let s := P ⁻¹' {i}
  have hs : MeasurableSet s := hP i
  have hm : mass μ (omp_crisp P i) = μ.real s := by
    simp [mass, omp_crisp, ← show s = P ⁻¹' {i} from rfl, integral_indicator hs]
  rw [hm]
  let p := μ.real s
  change p * (∫ x, (omp_crisp P i x / p) * Real.log (omp_crisp P i x / p) ∂μ) = -(p * Real.log p)
  have he : (fun x => (omp_crisp P i x / p) * Real.log (omp_crisp P i x / p)) =
      s.indicator (fun _ => (1 / p) * Real.log (1 / p)) := by
    funext x
    change (s.indicator (fun _ => (1 : ℝ)) x / p) * Real.log (s.indicator (fun _ => (1 : ℝ)) x / p) = _
    by_cases hx : x ∈ s <;> simp [hx]
  rw [he, integral_indicator hs, setIntegral_const, smul_eq_mul]
  change p * (p * ((1 / p) * Real.log (1 / p))) = -(p * Real.log p)
  by_cases hp : p = 0
  · simp [hp]
  · rw [Real.log_div one_ne_zero hp, Real.log_one]
    field_simp
    ring

lemma omp_comp_int {g : α → ℝ} (hg : Measurable g) (hb : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    {φ : ℝ → ℝ} (hφ : Continuous φ) : Integrable (fun x => φ (g x)) μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  exact (integrable_const C).mono' (hφ.measurable.comp hg).aestronglyMeasurable
    (Eventually.of_forall fun x => hC (g x) (hb x))

lemma omp_symbol {g L : α → ℝ} (hg : Measurable g) (hb : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hL : Integrable (fun x => g x * L x) μ) (hLn : ∀ x, 0 ≤ L x)
    {r C : ℝ} (hr : 0 < r) (hC : 0 < C) (w : α → ℝ)
    (he : ∀ᵐ x ∂μ, 0 < w x ∧ g x * w x ≤ C * r ∧ L x = Real.log C - Real.log (w x)) :
    mass μ g * (∫ x, (g x / mass μ g) * Real.log (g x / mass μ g) ∂μ) ≤
      (∫ x, g x * L x ∂μ) + (r - mass μ g) := by
  let m := mass μ g
  have hm : 0 ≤ m := integral_nonneg fun x => (hb x).1
  have hi : Integrable g μ := omp_comp_int hg hb continuous_id
  change m * (∫ x, (g x / m) * Real.log (g x / m) ∂μ) ≤ _ + (r - m)
  rcases hm.eq_or_lt with hm | hm
  · rw [← hm, zero_mul, sub_zero]
    exact add_nonneg (integral_nonneg fun x => mul_nonneg (hb x).1 (hLn x)) hr.le
  have hix : Integrable (fun x => (g x / m) * Real.log (g x / m)) μ :=
    omp_comp_int hg hb (Real.continuous_mul_log.comp (continuous_id.div_const m))
  have hiy : Integrable (fun x => g x * (r / m - 1)) μ := hi.mul_const _
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ x, g x * L x + g x * (r / m - 1) ∂μ := by
      refine integral_mono_ae (hix.const_mul _) (hL.add hiy) ?_
      filter_upwards [he] with x hx
      rcases hx with ⟨hw, hgw, hLx⟩
      by_cases hz : g x = 0
      · simp [hz]
      have hgp : 0 < g x := lt_of_le_of_ne (hb x).1 (Ne.symm hz)
      have hd : g x / m ≤ C / w x * (r / m) := by
        rw [div_mul_div_comm]
        apply (div_le_div_iff₀ hm (mul_pos hw hm)).2
        nlinarith [mul_le_mul_of_nonneg_right hgw hm.le]
      have hl := Real.log_le_log (div_pos hgp hm) hd
      rw [Real.log_mul (div_ne_zero hC.ne' hw.ne') (div_ne_zero hr.ne' hm.ne'), Real.log_div hC.ne' hw.ne'] at hl
      have hb' := Real.log_le_sub_one_of_pos (div_pos hr hm)
      have hmul := mul_le_mul_of_nonneg_left (show Real.log (g x / m) ≤ L x + (r / m - 1) by linarith) hgp.le
      change m * ((g x / m) * Real.log (g x / m)) ≤ _
      rw [← mul_assoc, mul_div_cancel₀ _ hm.ne', mul_add] at *
      exact hmul
    _ = _ := by
      rw [integral_add hL hiy, integral_mul_const]
      change _ + m * (r / m - 1) = _
      congr 1
      field_simp

lemma omp_measure (P : α → β) (hP : IsObservation P) : ∑ c, μ.real (P ⁻¹' {c}) = 1 := by
  classical
  let s (c : β) := P ⁻¹' {c}
  have hu : ⋃ c ∈ (Finset.univ : Finset β), s c = univ := by ext x; simp [s]
  have hd : Pairwise (fun a b => Disjoint (s a) (s b)) := by
    intro a b hab
    exact (Set.disjoint_singleton.mpr hab).preimage P
  change ∑ c, (μ (s c)).toReal = 1
  have hh : μ (⋃ c ∈ (Finset.univ : Finset β), s c) = ∑ c, μ (s c) := by
    exact measure_biUnion_finset (by intro x hx y hy hxy; exact hd hxy) (fun c _ => hP c)
  rw [← ENNReal.toReal_sum (fun c _ => measure_ne_top μ (s c)), ← hh, hu]
  simp

lemma omp_ae (P : α → β) : ∀ᵐ x ∂μ, 0 < μ.real (P ⁻¹' {P x}) := by
  have hh (c : β) : ∀ᵐ x ∂μ, P x = c → 0 < μ.real (P ⁻¹' {c}) := by
    by_cases hc : 0 < μ.real (P ⁻¹' {c})
    · exact Eventually.of_forall fun _ _ => hc
    · have hz : μ (P ⁻¹' {c}) = 0 := (measureReal_eq_zero_iff (by finiteness)).mp (le_antisymm (le_of_not_gt hc) measureReal_nonneg)
      have ha : ∀ᵐ x ∂μ, x ∉ P ⁻¹' {c} := by
        rw [ae_iff]
        simpa only [not_not, Set.ofPred_mem_eq] using hz
      filter_upwards [ha] with x hx hxc
      exact (hx hxc).elim
  filter_upwards [ae_all_iff.mpr hh] with x hx using hx (P x) rfl

lemma omp_hint (P : α → β) (hP : IsObservation P) (C : ℝ) :
    (∫ x, Real.log C - Real.log (μ.real (P ⁻¹' {P x})) ∂μ) = observationEntropy μ P + Real.log C := by
  classical
  let s (c : β) := P ⁻¹' {c}
  let w (c : β) := μ.real (s c)
  let a (c : β) := (s c).indicator (fun _ => Real.log C - Real.log (w c))
  have ha : (fun x => Real.log C - Real.log (w (P x))) = fun x => ∑ c, a c x := by
    funext x
    rw [Finset.sum_eq_single (P x)]
    · simp [a, s]
    · intro c _ hc
      simp [a, s, Ne.symm hc]
    · simp
  change (∫ x, Real.log C - Real.log (w (P x)) ∂μ) = _
  rw [ha, integral_finsetSum _ (fun c _ => (integrable_const _).indicator (hP c))]
  have hia (c : β) : (∫ x, a c x ∂μ) = w c * (Real.log C - Real.log (w c)) := by
    simp [a, integral_indicator (show MeasurableSet (s c) from hP c), w, smul_eq_mul]
  simp only [hia, mul_sub, Finset.sum_sub_distrib]
  have hws : ∑ c, w c = 1 := omp_measure P hP
  rw [← Finset.sum_mul, hws, one_mul]
  change Real.log C - (∑ c, w c * Real.log (w c)) = (∑ c, -(w c * Real.log (w c))) + Real.log C
  rw [Finset.sum_neg_distrib]
  ring

lemma omp_channel (g : ι → α → ℝ) (hg : IsPartitionOfUnity g)
    (P : α → β) (hP : IsObservation P) (q : β → ι → ℝ)
    (hq : ∀ c i, 0 < q c i) (hsq : ∀ c, ∑ i, q c i = 1)
    {C : ℝ} (hC : 1 ≤ C) (hdom : ∀ x i, g i x ≤ C * q (P x) i) :
    entropy μ g ≤ observationEntropy μ P + Real.log C := by
  classical
  let s (c : β) := P ⁻¹' {c}
  let w (c : β) := μ.real (s c)
  let r (i : ι) := ∑ c, w c * q c i
  have hw0 (c : β) : 0 ≤ w c := measureReal_nonneg
  have hw1 (c : β) : w c ≤ 1 := by
    calc
      w c ≤ μ.real univ := measureReal_mono (subset_univ _)
      _ = 1 := by simp
  have hws : ∑ c, w c = 1 := omp_measure P hP
  have hr (i : ι) : 0 < r i := by
    obtain ⟨c, hc⟩ : ∃ c, 0 < w c := by
      by_contra! hn
      have hh := Finset.sum_nonpos (fun c _ => hn c : ∀ c ∈ Finset.univ, w c ≤ 0)
      linarith
    exact Finset.sum_pos' (fun c _ => mul_nonneg (hw0 c) (hq c i).le)
      ⟨c, Finset.mem_univ _, mul_pos hc (hq c i)⟩
  have hrs : ∑ i, r i = 1 := by
    dsimp [r]
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum, hsq, mul_one] using hws
  have hw_ae : ∀ᵐ x ∂μ, 0 < w (P x) := omp_ae P
  let L (x : α) := Real.log C - Real.log (w (P x))
  have hLn (x : α) : 0 ≤ L x := sub_nonneg.mpr ((Real.log_nonpos (hw0 _) (hw1 _)).trans (Real.log_nonneg hC))
  have hgB (i : ι) (x : α) : g i x ∈ Icc (0 : ℝ) 1 := by
    refine ⟨hg.2.1 i x, ?_⟩
    rw [← hg.2.2 x]
    exact Finset.single_le_sum (fun j _ => hg.2.1 j x) (Finset.mem_univ i)
  have hgi (i : ι) : Integrable (g i) μ := omp_comp_int (hg.1 i) (hgB i) continuous_id
  have hLi (i : ι) : Integrable (fun x => g i x * L x) μ := by
    let a (c : β) (x : α) := (s c).indicator (fun y => g i y * (Real.log C - Real.log (w c))) x
    have hh (c : β) : Integrable (a c) μ := ((hgi i).mul_const _).indicator (hP c)
    refine (integrable_finsetSum Finset.univ fun c _ => hh c).congr (Eventually.of_forall fun x => ?_)
    change ∑ c, a c x = _
    rw [Finset.sum_eq_single (P x)]
    · simp [a, s, L]
    · intro c _ hc
      simp [a, s, Ne.symm hc]
    · simp
  have hint : (∫ x, L x ∂μ) = observationEntropy μ P + Real.log C := omp_hint P hP C
  have hmass : ∑ i, mass μ (g i) = 1 := by
    unfold mass
    rw [← integral_finsetSum _ (fun i _ => hgi i)]
    simp [hg.2.2]
  unfold entropy
  calc
    _ ≤ ∑ i, ((∫ x, g i x * L x ∂μ) + (r i - mass μ (g i))) := by
      refine Finset.sum_le_sum fun i _ => omp_symbol (hg.1 i) (hgB i) (hLi i) hLn (hr i)
        (zero_lt_one.trans_le hC) (w ∘ P) ?_
      filter_upwards [hw_ae] with x hx
      refine ⟨hx, ?_, rfl⟩
      have hh : w (P x) * q (P x) i ≤ r i := Finset.single_le_sum
        (fun c _ => mul_nonneg (hw0 c) (hq c i).le) (Finset.mem_univ _)
      calc
        g i x * w (P x) ≤ (C * q (P x) i) * w (P x) := mul_le_mul_of_nonneg_right (hdom x i) hx.le
        _ = C * (w (P x) * q (P x) i) := by ring
        _ ≤ C * r i := mul_le_mul_of_nonneg_left hh (zero_le_one.trans hC)
    _ = observationEntropy μ P + Real.log C := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hrs, hmass, sub_self, add_zero,
        ← integral_finsetSum _ (fun i _ => hLi i), ← hint]
      congr 1
      funext x
      rw [← Finset.sum_mul, hg.2.2, one_mul]

lemma omp_prod {k : ℕ} (u : Fin k → ι → ℝ) (hu : ∀ t, ∑ i, u t i = 1) :
    ∑ a : Fin k → ι, ∏ t, u t (a t) = 1 := by
  classical
  have h := Finset.prod_univ_sum (t := fun _ : Fin k => (Finset.univ : Finset ι)) (f := u)
  simpa [hu] using h.symm

lemma omp_block_part {T : α → α} (hT : Measurable T) {n : ℕ} {f : Fin n → α → ℝ}
    (hf : IsPartitionOfUnity f) (k : ℕ) : IsPartitionOfUnity (block T f k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact Finset.measurable_prod _ fun t _ => (hf.1 (i t)).comp (hT.iterate _)
  · intro i x
    exact Finset.prod_nonneg fun t _ => hf.2.1 _ _
  · intro x
    exact omp_prod (fun t i => f i (T^[t.val] x)) (fun t => hf.2.2 _)

lemma omp_floor {g : α → ℝ} (hg : Measurable g) (hn : ∀ x, 0 ≤ g x) (a : ℕ) :
    MeasurableSet ((fun x => ⌊g x⌋₊) ⁻¹' {a}) := by
  have he : ((fun x => ⌊g x⌋₊) ⁻¹' {a}) = {x | (a : ℝ) ≤ g x} ∩ {x | g x < (a : ℝ) + 1} := by
    ext x
    exact Nat.floor_eq_iff (hn x)
  rw [he]
  exact (measurableSet_le measurable_const hg).inter (measurableSet_lt hg measurable_const)

lemma omp_quant {n : ℕ} [Nonempty α] {f : Fin n → α → ℝ} (hf : IsPartitionOfUnity f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (m : ℕ) (P : α → Fin m) (q : Fin m → Fin n → ℝ) (C : ℝ),
      IsObservation P ∧ (∀ c i, 0 < q c i) ∧ (∀ c, ∑ i, q c i = 1) ∧
        1 ≤ C ∧ Real.log C < ε ∧ ∀ x i, f i x ≤ C * q (P x) i := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have hn : 0 < n := by
    by_contra! hh
    have h : n = 0 := by omega
    subst n
    simpa using hf.2.2 x₀
  obtain ⟨K, hK⟩ := exists_nat_gt ((n : ℝ) / ε)
  let N := K + 1
  have hN : (0 : ℝ) < N := by dsimp [N]; positivity
  have hNε : (n : ℝ) / (N : ℝ) < ε := by
    have hh : (n : ℝ) / ε < N := hK.trans (by dsimp [N]; push_cast; linarith)
    exact (div_lt_iff₀ hN).2 (by have := (div_lt_iff₀ he).1 hh; linarith)
  have hb (i : Fin n) (x : α) : f i x ≤ 1 := by
    rw [← hf.2.2 x]
    exact Finset.single_le_sum (fun j _ => hf.2.1 j x) (Finset.mem_univ i)
  let B := Fin n → Fin (N+1)
  let e : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let P₀ (x : α) (i : Fin n) : Fin (N+1) := ⟨⌊(N : ℝ) * f i x⌋₊, by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    calc
      (N : ℝ) * f i x ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left (hb i x) hN.le
      _ = N := mul_one _⟩
  let u (c : B) (i : Fin n) : ℝ := ((c i).val + 1 : ℝ) / N
  let S (c : B) := ∑ i, u c i
  have hu (c : B) (i : Fin n) : 0 < u c i := div_pos (by positivity) hN
  have hS (c : B) : 0 < S c := by
    exact Finset.sum_pos' (fun i _ => (hu c i).le) ⟨⟨0, hn⟩, Finset.mem_univ _, hu c _⟩
  refine ⟨_, e ∘ P₀, fun c i => u (e.symm c) i / S (e.symm c), 1 + (n : ℝ) / N,
    ?_, fun c i => div_pos (hu _ _) (hS _), ?_, le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hN.le), ?_, ?_⟩
  · intro c
    have heq : (e ∘ P₀) ⁻¹' {c} = ⋂ i : Fin n, (fun x => ⌊(N : ℝ) * f i x⌋₊) ⁻¹' {(e.symm c i).val} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, Function.comp_apply, mem_iInter]
      constructor
      · intro h i
        have hh : P₀ x = e.symm c := by rw [← h, e.symm_apply_apply]
        exact congrArg Fin.val (congrFun hh i)
      · intro h
        have hh : P₀ x = e.symm c := funext fun i => Fin.ext (h i)
        rw [hh, e.apply_symm_apply]
    rw [heq]
    exact MeasurableSet.iInter fun i => omp_floor (measurable_const.mul (hf.1 i))
      (fun x => mul_nonneg hN.le (hf.2.1 i x)) _
  · intro c
    rw [← Finset.sum_div, div_self (hS _).ne']
  · have h := Real.log_le_sub_one_of_pos (show 0 < 1 + (n : ℝ) / N by positivity)
    linarith
  · intro x i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    have hu₀ (j : Fin n) : f j x ≤ u (P₀ x) j := by
      exact ((lt_div_iff₀ hN).2 (by rw [mul_comm]; exact Nat.lt_floor_add_one _)).le
    have hu₁ (j : Fin n) : u (P₀ x) j ≤ f j x + 1 / N := by
      apply (div_le_iff₀ hN).2
      have h := Nat.floor_le (mul_nonneg hN.le (hf.2.1 j x))
      change ((⌊(N : ℝ) * f j x⌋₊ : ℕ) : ℝ) + 1 ≤ _
      rw [add_mul, div_mul_cancel₀ _ hN.ne', mul_comm (f j x)]
      linarith
    have hs : S (P₀ x) ≤ 1 + (n : ℝ) / N := by
      calc
        _ ≤ ∑ j : Fin n, (f j x + 1 / (N : ℝ)) := Finset.sum_le_sum fun j _ => hu₁ j
        _ = _ := by rw [Finset.sum_add_distrib, hf.2.2]; simp [div_eq_mul_inv]
    refine (hu₀ i).trans ?_
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (hS _)).2
    rw [mul_comm (1 + (n : ℝ) / N)]
    exact mul_le_mul_of_nonneg_left hs (hu _ _).le

lemma omp_block_bound {T : α → α} (hT : Measurable T) {n m : ℕ} {f : Fin n → α → ℝ} (hf : IsPartitionOfUnity f)
    {P : α → Fin m} (hP : IsObservation P) (q : Fin m → Fin n → ℝ)
    (hq : ∀ c i, 0 < q c i) (hsq : ∀ c, ∑ i, q c i = 1)
    {C : ℝ} (hC : 1 ≤ C) (hdom : ∀ x i, f i x ≤ C * q (P x) i) (k : ℕ) :
    entropy μ (block T f k) ≤ observationEntropy μ (word T P k) + (k : ℝ) * Real.log C := by
  let Q (c : Fin k → Fin m) (i : Fin k → Fin n) := ∏ t, q (c t) (i t)
  rw [← Real.log_pow]
  refine omp_channel _ (omp_block_part hT hf k) _ (omp_word hT hP k) Q
    (fun c i => Finset.prod_pos fun t _ => hq _ _) (fun c => omp_prod (fun t => q (c t)) fun t => hsq _)
    (one_le_pow₀ hC) (fun x i => ?_)
  calc
    _ ≤ ∏ t : Fin k, C * q (word T P k x t) (i t) :=
      Finset.prod_le_prod (fun t _ => hf.2.1 _ _) (fun t _ => hdom _ _)
    _ = _ := by simp [Q, Finset.prod_mul_distrib]

lemma omp_rates {T : α → α} {n m : ℕ} {f : Fin n → α → ℝ} {P : α → Fin m} {δ : ℝ}
    (hb : ∀ k, entropy μ (block T f k) ≤ observationEntropy μ (word T P k) + (k : ℝ) * δ) :
    noisyRate μ T f ≤ ordinaryRate μ T P + (δ : EReal) := by
  unfold noisyRate ordinaryRate
  let u (k : ℕ) : EReal := ↑(observationEntropy μ (word T P (k+1)) / ((k : ℝ) + 1))
  have he (k : ℕ) : ((entropy μ (block T f (k+1)) / ((k : ℝ) + 1) : ℝ) : EReal) ≤ u k + (δ : EReal) := by
    dsimp [u]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have h := div_le_div_of_nonneg_right (hb (k+1)) (show 0 ≤ (k : ℝ) + 1 by positivity)
    push_cast at h
    rwa [add_div, mul_comm ((k : ℝ) + 1), mul_div_cancel_right₀ _ (by positivity : (k : ℝ) + 1 ≠ 0)] at h
  refine (limsup_le_limsup (Eventually.of_forall he)).trans ?_
  have hh : limsup (fun _ : ℕ => (δ : EReal)) atTop = (δ : EReal) := limsup_const _
  have h := EReal.limsup_add_le (u := u) (v := fun _ => (δ : EReal)) (f := atTop)
    (Or.inr (by rw [hh]; simp)) (Or.inr (by rw [hh]; simp))
  rw [hh] at h
  exact h

lemma omp_sup_le {T : α → α} {n : ℕ} {f : Fin n → α → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (P : α → Fin m) (δ : ℝ), IsObservation P ∧ δ < ε ∧
       noisyRate μ T f ≤ ordinaryRate μ T P + (δ : EReal)) :
    noisyRate μ T f ≤ ordinaryKS μ T := by
  by_contra! hh
  obtain ⟨a, ha, ha'⟩ := EReal.lt_iff_exists_real_btwn.mp hh
  obtain ⟨b, hb, hb'⟩ := EReal.lt_iff_exists_real_btwn.mp ha'
  have hab : a < b := EReal.coe_lt_coe_iff.mp hb
  obtain ⟨m, P, δ, hP, hd, hle⟩ := h (b - a) (sub_pos.mpr hab)
  have ho : ordinaryRate μ T P ≤ ordinaryKS μ T := by
    unfold ordinaryKS
    exact le_iSup_of_le m (le_iSup_of_le P (le_iSup (fun _ : IsObservation P => ordinaryRate μ T P) hP))
  have hac : ordinaryRate μ T P ≤ (a : EReal) := ho.trans ha.le
  have hh' : noisyRate μ T f ≤ ((a + δ : ℝ) : EReal) := by
    rw [EReal.coe_add]
    exact hle.trans (add_le_add_left hac _)
  exact (not_lt_of_ge hh') ((EReal.coe_lt_coe_iff.mpr (by linarith : a + δ < b)).trans hb')

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_375916.main := by
  intro α m μ p T hT
  apply le_antisymm
  · unfold noisyKS
    refine iSup_le fun n => iSup_le fun f => iSup_le fun hf => ?_
    letI : Nonempty α := nonempty_of_isProbabilityMeasure μ
    apply omp_sup_le
    intro ε he
    obtain ⟨m, P, q, C, hP, hq, hsq, hC, hε, hdom⟩ := omp_quant hf he
    exact ⟨m, P, Real.log C, hP, hε, omp_rates (omp_block_bound hT.measurable hf hP q hq hsq hC hdom)⟩
  · unfold ordinaryKS
    refine iSup_le fun n => iSup_le fun P => iSup_le fun hP => ?_
    have he : noisyRate μ T (omp_crisp P) = ordinaryRate μ T P := by
      unfold noisyRate ordinaryRate
      simp only [omp_block_crisp, omp_crisp_ent _ (omp_word hT.measurable hP _)]
    rw [← he]
    unfold noisyKS
    exact le_iSup_of_le n (le_iSup_of_le (omp_crisp P)
      (le_iSup (fun _ : IsPartitionOfUnity (omp_crisp P) => noisyRate μ T (omp_crisp P)) (omp_crisp_part P hP)))