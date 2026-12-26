import OMAStatements.S_mo_485413_large_power
import Mathlib

namespace OMA_H_O
open OMA.S_mo_485413_large_power MeasureTheory Filter Topology Matrix ProbabilityTheory
open scoped ENNReal

section dyn
noncomputable local instance {n : Type*} [Fintype n] [DecidableEq n] : NormedRing (Matrix n n ℂ) :=
  Matrix.linftyOpNormedRing
noncomputable local instance {n : Type*} [Fintype n] [DecidableEq n] : NormedAlgebra ℂ (Matrix n n ℂ) :=
  Matrix.linftyOpNormedAlgebra

lemma entry_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (i j : n) : ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖M i j‖₊ ≤ ∑ k, ‖M i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖M i k‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
  have h2 : ∑ k, ‖M i k‖₊ ≤ Finset.univ.sup fun i => ∑ k, ‖M i k‖₊ :=
    Finset.le_sup (f := fun i => ∑ k, ‖M i k‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

lemma pow_bound {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (M : Matrix n n ℂ) (l : ℝ)
    (hl : 0 < l) (h : ∀ ν ∈ spectrum ℂ M, ‖ν‖ < l) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < l ∧ ∀ᶠ s : ℕ in atTop, ∀ i j, ‖(M ^ s) i j‖ ≤ ρ ^ s := by
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℂ _
  have hr : spectralRadius ℂ M < (l.toNNReal : ℝ≥0∞) := by
    apply spectrum.spectralRadius_lt_of_forall_lt_of_nonempty
    · exact spectrum.nonempty M
    · intro k hk
      have := h k hk
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hl.le]
      exact this
  obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  have hr0 : (0 : ℝ) < l / 2 := by positivity
  refine ⟨max r (l/2), lt_max_of_lt_right hr0, max_lt ?_ (by linarith), ?_⟩
  · have := ENNReal.coe_lt_coe.1 h2
    rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hl.le] at this
  · have hg := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius M
    filter_upwards [hg.eventually_lt_const h1, eventually_gt_atTop 0] with s hs hs0 i j
    have h3 : (‖M ^ s‖₊ : ℝ≥0∞) ≤ (r : ℝ≥0∞) ^ s := by
      have h4 := ENNReal.rpow_le_rpow hs.le (Nat.cast_nonneg s : (0:ℝ) ≤ s)
      rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by positivity), ENNReal.rpow_one,
        ENNReal.rpow_natCast] at h4
      exact h4
    have h5 : ‖M ^ s‖ ≤ (r : ℝ) ^ s := by exact_mod_cast h3
    calc _ ≤ ‖M ^ s‖ := entry_le _ i j
      _ ≤ (r : ℝ) ^ s := h5
      _ ≤ _ := pow_le_pow_left₀ r.2 (le_max_left _ _) s
end dyn

lemma dyn {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix n n ℝ) (l : ℝ)
    (hl : 0 < l) (hl1 : l < 1) (u w : n → ℝ) (hu : A *ᵥ u = l • u) (hw : w ᵥ* A = l • w)
    (hu0 : u ≠ 0)
    (hb : ∀ (ν : ℂ) (x : n → ℂ), x ≠ 0 → (A.map Complex.ofReal) *ᵥ x = ν • x →
      (fun i => (w i : ℂ)) ⬝ᵥ x = 0 → ‖ν‖ < l) :
    ∀ᶠ s : ℕ in atTop, ∑ i, ∑ j, (A ^ s) i j ^ 2 ≤ trace (A ^ s) := by
  have hwu : w ⬝ᵥ u ≠ 0 := by
    intro h0
    have := hb l (fun i => (u i : ℂ)) (by
      intro h; apply hu0; ext i; simpa using congrFun h i) (by
      ext i
      have := congrArg (Complex.ofReal) (congrFun hu i)
      simpa [mulVec, dotProduct] using this) (by
      have := congrArg (Complex.ofReal) h0
      simpa [dotProduct] using this)
    simp [abs_of_pos hl] at this
  set c := (w ⬝ᵥ u)⁻¹ with hc
  set R : Matrix n n ℝ := c • vecMulVec u w with hR
  have hAR : A * R = l • R := by
    rw [hR, Matrix.mul_smul, Matrix.mul_vecMulVec, hu, Matrix.smul_vecMulVec, smul_comm]
  have hRA : R * A = l • R := by
    rw [hR, Matrix.smul_mul, Matrix.vecMulVec_mul, hw, Matrix.vecMulVec_smul, smul_comm]
  have hRR : R * R = R := by
    rw [hR, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
      smul_smul c (w ⬝ᵥ u), hc, inv_mul_cancel₀ hwu, one_smul]
  set N := A - l • R with hN
  have hNR : N * R = 0 := by rw [hN, sub_mul, hAR, Matrix.smul_mul, hRR, sub_self]
  have hRN : R * N = 0 := by rw [hN, mul_sub, hRA, Matrix.mul_smul, hRR, sub_self]
  have hpow : ∀ s : ℕ, A ^ (s+1) = l ^ (s+1) • R + N ^ (s+1) := by
    intro s
    induction s with
    | zero => simp [hN]
    | succ s ih =>
      rw [pow_succ, ih, show A = l • R + N by rw [hN]; abel, add_mul, mul_add, mul_add,
        Matrix.smul_mul, Matrix.mul_smul, hRR, Matrix.smul_mul, hRN, Matrix.mul_smul,
        pow_succ N s, mul_assoc (N^s) N R, hNR]
      simp [smul_smul, pow_succ, mul_assoc]
  have hspec : ∀ ν ∈ spectrum ℂ (N.map Complex.ofReal), ‖ν‖ < l := by
    intro ν hν
    by_cases h0 : ν = 0
    · simpa [h0] using hl
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hν
    obtain ⟨x, hx⟩ := hν.exists_hasEigenvector
    have hx1 : (N.map Complex.ofReal) *ᵥ x = ν • x := by
      simpa [Matrix.toLin'_apply] using hx.apply_eq_smul
    have hx0 := hx.2
    have e1 : (fun i => (w i : ℂ)) ᵥ* (N.map Complex.ofReal) = 0 := by
      have : w ᵥ* N = 0 := by
        rw [hN, Matrix.vecMul_sub, hw, hR, Matrix.vecMul_smul, Matrix.vecMul_smul,
          Matrix.vecMul_vecMulVec, smul_smul c, hc, inv_mul_cancel₀ hwu, one_smul, sub_self]
      ext i
      have := congrArg Complex.ofReal (congrFun this i)
      simpa [vecMul, dotProduct] using this
    have e2 : (fun i => (w i : ℂ)) ⬝ᵥ x = 0 := by
      have h3 : (fun i => (w i : ℂ)) ⬝ᵥ ((N.map Complex.ofReal) *ᵥ x) = 0 := by
        rw [Matrix.dotProduct_mulVec, e1, zero_dotProduct]
      rw [hx1, dotProduct_smul, smul_eq_mul] at h3
      exact (mul_eq_zero.1 h3).resolve_left h0
    apply hb ν x hx0 _ e2
    have : A.map Complex.ofReal = N.map Complex.ofReal + ((l * c : ℝ) : ℂ) •
        vecMulVec (fun i => (u i : ℂ)) (fun i => (w i : ℂ)) := by
      ext i j; simp [hN, hR, vecMulVec_apply]; ring
    rw [this, Matrix.add_mulVec, hx1, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, e2]
    simp
  obtain ⟨ρ, h0, h1, h2⟩ := pow_bound (N.map Complex.ofReal) l hl hspec
  have hNs : ∀ᶠ s : ℕ in atTop, ∀ i j, |(N ^ s) i j| ≤ ρ ^ s := by
    filter_upwards [h2] with s hs i j
    have := hs i j
    rwa [show (N.map Complex.ofReal) ^ s = (N ^ s).map Complex.ofReal from
      (Matrix.map_pow N Complex.ofRealHom s).symm, Matrix.map_apply, Complex.norm_real] at this
  have htr : trace R = 1 := by
    rw [hR, trace_smul, trace_vecMulVec, dotProduct_comm, smul_eq_mul, hc, inv_mul_cancel₀ hwu]
  set C := ∑ i, ∑ j, (|R i j| + 1) ^ 2 with hC
  have hlim : Tendsto (fun s : ℕ => (Fintype.card n : ℝ) * (ρ / l) ^ s + C * l ^ s) atTop (𝓝 0) := by
    have a1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := ρ / l) (by positivity)
      ((div_lt_one hl).2 h1)).const_mul (Fintype.card n : ℝ)
    have a2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hl.le hl1).const_mul C
    simpa using a1.add a2
  filter_upwards [hNs, hlim.eventually_lt_const zero_lt_one, eventually_gt_atTop 0] with s hs hs1 hs0
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have hls : 0 < l ^ (m+1) := by positivity
  have hρ : ρ ^ (m+1) ≤ l ^ (m+1) := pow_le_pow_left₀ h0.le h1.le _
  have t1 : l ^ (m+1) - Fintype.card n * ρ ^ (m+1) ≤ trace (A ^ (m+1)) := by
    rw [hpow, trace_add, trace_smul, htr, smul_eq_mul, mul_one]
    have : -(Fintype.card n * ρ ^ (m+1)) ≤ trace (N ^ (m+1)) := by
      calc _ = ∑ i : n, -(ρ ^ (m+1)) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => (abs_le.1 (hs i i)).1
    linarith
  have t2 : ∑ i, ∑ j, (A ^ (m+1)) i j ^ 2 ≤ C * (l ^ (m+1)) ^ 2 := by
    rw [hC, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_pow, hpow]
    apply sq_le_sq'  <;> simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    · have := (abs_le.1 (hs i j)).1
      have := neg_abs_le (R i j)
      nlinarith
    · have := (abs_le.1 (hs i j)).2
      have := le_abs_self (R i j)
      nlinarith
  have t3 := mul_lt_mul_of_pos_right hs1 hls
  have t4 : (ρ / l) ^ (m+1) * l ^ (m+1) = ρ ^ (m+1) := by
    rw [← mul_pow, div_mul_cancel₀ _ hl.ne']
  nlinarith

lemma prodform {d : ℕ} : ∀ (n : ℕ) (v : Fin n → Fin d → ℝ), ∃ Y : Fin n → Fin d → ℝ,
    (∀ i k, Y i k + ∑ j, (if j < i then v i ⬝ᵥ v j else 0) * Y j k = v i k) ∧
    ∀ i k, (List.ofFn fun a => (1 - vecMulVec (v a) (v a) : Matrix (Fin d) (Fin d) ℝ)).reverse.prod i k
      = (1 : Matrix (Fin d) (Fin d) ℝ) i k - ∑ a, v a i * Y a k := by
  intro n
  induction n with
  | zero => intro v; exact ⟨fun i => i.elim0, fun i => i.elim0, by simp⟩
  | succ n ih =>
    intro v
    obtain ⟨Y, h1, h2⟩ := ih (fun i => v i.castSucc)
    refine ⟨Fin.snoc (α := fun _ => Fin d → ℝ) Y (fun k => v (Fin.last n) k - ∑ j, (v (Fin.last n) ⬝ᵥ v j.castSucc) * Y j k), ?_, ?_⟩
    · intro i k
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [Fin.sum_univ_castSucc, Fin.castSucc_lt_last]
      · have := h1 i k
        simpa [Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff, Fin.le_last, not_lt.2 (Fin.le_last _)] using this
    · intro i k
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.prod_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_singleton]
      rw [sub_mul, one_mul, Matrix.sub_apply, h2, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have : (vecMulVec (v (Fin.last n)) (v (Fin.last n)) *
          (List.ofFn fun a : Fin n => (1 - vecMulVec (v a.castSucc) (v a.castSucc) : Matrix (Fin d) (Fin d) ℝ)).reverse.prod) i k
          = v (Fin.last n) i * (v (Fin.last n) k - ∑ j, (v (Fin.last n) ⬝ᵥ v j.castSucc) * Y j k) := by
        rw [Matrix.mul_apply]
        simp only [h2, vecMulVec_apply, mul_sub, Finset.sum_sub_distrib, dotProduct, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · simp [Matrix.one_apply]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [this]; ring

lemma cs {n : Type*} [Fintype n] (p q : n → ℝ) : (p ⬝ᵥ q) ^ 2 ≤ (p ⬝ᵥ p) * (q ⬝ᵥ q) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p q
  simpa [dotProduct, sq] using this

lemma dp_nonneg {n : Type*} [Fintype n] (p : n → ℝ) : 0 ≤ p ⬝ᵥ p :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma dp_pos {n : Type*} [Fintype n] {p : n → ℝ} (h : p ≠ 0) : 0 < p ⬝ᵥ p :=
  lt_of_le_of_ne (dp_nonneg p) fun h' => h (dotProduct_self_eq_zero.1 h'.symm)

lemma split {n : Type*} [Fintype n] (H : Matrix n n ℝ) (hH : Hᵀ = H) (h : ℝ) (f : n → ℝ) (hf : f ⬝ᵥ f = 1)
    (hHf : H *ᵥ f = h • f) (x : n → ℝ) : ∃ (a : ℝ) (y : n → ℝ), x = a • f + y ∧ f ⬝ᵥ y = 0 ∧
      x ⬝ᵥ x = a ^ 2 + y ⬝ᵥ y ∧ x ⬝ᵥ H *ᵥ x = h * a ^ 2 + y ⬝ᵥ H *ᵥ y ∧
      (a • f - y) ⬝ᵥ (a • f - y) = a ^ 2 + y ⬝ᵥ y ∧
      (a • f - y) ⬝ᵥ H *ᵥ x = h * a ^ 2 - y ⬝ᵥ H *ᵥ y ∧ (a • f - y) ⬝ᵥ x = a ^ 2 - y ⬝ᵥ y := by
  refine ⟨f ⬝ᵥ x, x - (f ⬝ᵥ x) • f, by abel, by simp [dotProduct_sub, hf], ?_⟩
  set a := f ⬝ᵥ x
  set y := x - a • f with hy
  have hx : x = a • f + y := by rw [hy]; abel
  have h1 : f ⬝ᵥ y = 0 := by rw [hy]; simp [dotProduct_sub, hf, a]
  have h2 : y ⬝ᵥ f = 0 := by rw [dotProduct_comm, h1]
  have h3 : f ⬝ᵥ H *ᵥ y = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH, hHf]; simp [h1]
  rw [hx]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [mulVec_add, mulVec_smul, hHf, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, hf, h1, h2, h3] <;> ring

lemma ivt_det {n : Type*} [Fintype n] [DecidableEq n] (F : ℝ → Matrix n n ℝ) (hF : Continuous F) (a b : ℝ) (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, (F t).det ≠ 0) (ha : 0 < (F a).det) : 0 < (F b).det := by
  by_contra hb
  have hc : ContinuousOn (fun t => (F t).det) (Set.Icc a b) := (hF.matrix_det).continuousOn
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' hab hc ⟨not_lt.1 hb, ha.le⟩
  exact h t ht h0

lemma alt_dp {n : Type*} [Fintype n] (J : Matrix n n ℝ) (hJ : Jᵀ = -J) (p q : n → ℝ) :
    p ⬝ᵥ J *ᵥ q = -(q ⬝ᵥ J *ᵥ p) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hJ, neg_mulVec, neg_dotProduct, dotProduct_comm]

set_option maxHeartbeats 2000000 in
lemma core {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (A H J : Matrix n n ℝ) (hH : Hᵀ = H) (hJ : Jᵀ = -J)
    (hA : A * (1 + H + J) = H + J - 1) (hA' : (1 + H + J) * A = H + J - 1) (h θ η κ ρ : ℝ) (hh : 0 < h) (hθ : 0 < θ) (hθ1 : θ < 1/8)
    (hη0 : 0 ≤ η) (hη : η < θ) (hκ : 0 ≤ κ) (hηκ : η * κ ≤ θ / 2) (hρ : 0 < ρ) (hρh : 2 < ρ * h * θ) (h2 : 4 < h)
    (f : n → ℝ) (hf : f ⬝ᵥ f = 1) (hHf : H *ᵥ f = h • f)
    (hgap : ∀ y, f ⬝ᵥ y = 0 → y ⬝ᵥ H *ᵥ y ≤ (1 - 4 * θ) * h * (y ⬝ᵥ y))
    (hlow : ∀ y, ρ * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y)
    (hJ1 : ∀ p q, |2 * (p ⬝ᵥ J *ᵥ q)| ≤ κ * (p ⬝ᵥ H *ᵥ p + q ⬝ᵥ H *ᵥ q))
    (hJ2 : ∀ p q, |2 * (p ⬝ᵥ J *ᵥ q)| ≤ η * h * (p ⬝ᵥ p + q ⬝ᵥ q))
    (hd1 : (((1 - θ) * h) • (1 : Matrix n n ℝ) - H).det < 0) (hd2 : 0 < ((2 * h) • (1 : Matrix n n ℝ) - H).det) :
    ∀ᶠ s : ℕ in atTop, ∑ i, ∑ j, (A ^ s) i j ^ 2 ≤ trace (A ^ s) := by
  have hJ0 : ∀ p, p ⬝ᵥ J *ᵥ p = 0 := fun p => by have := alt_dp J hJ p p; linarith
  have hup : ∀ x, x ⬝ᵥ H *ᵥ x ≤ h * (x ⬝ᵥ x) := by
    intro x
    obtain ⟨a, y, -, h1, h2, h3, -⟩ := split H hH h f hf hHf x
    have := hgap y h1
    rw [h2, h3]; nlinarith [dp_nonneg y, mul_nonneg (mul_nonneg hθ.le hh.le) (dp_nonneg y)]
  -- existence of the real eigenvalue
  have n1 : ∀ s ∈ Set.Icc (0:ℝ) 1, (((1 - θ) * h) • (1 : Matrix n n ℝ) - H - s • J).det ≠ 0 := by
    intro s hs h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨a, y, -, h1, h2, h3, h4, h5, h6⟩ := split H hH h f hf hHf x
    have e := congrArg (fun z => (a • f - y) ⬝ᵥ z) hx
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_zero, h5, h6] at e
    have b := abs_le.1 (hJ2 (a • f - y) x)
    rw [h4, h2] at b
    have g := hgap y h1
    have hp := dp_pos hx0
    rw [h2] at hp
    have : s * ((a • f - y) ⬝ᵥ J *ᵥ x) ≥ -(η * h * (a ^ 2 + y ⬝ᵥ y)) := by
      have hb : 0 ≤ η * h * (a ^ 2 + y ⬝ᵥ y) := by positivity
      nlinarith [hs.1, hs.2]
    have k1 : η * h * (a ^ 2 + y ⬝ᵥ y) < θ * h * (a ^ 2 + y ⬝ᵥ y) := by gcongr
    nlinarith [mul_nonneg (mul_nonneg hθ.le hh.le) (dp_nonneg y)]
  have n2 : ∀ s ∈ Set.Icc (0:ℝ) 1, ((2 * h) • (1 : Matrix n n ℝ) - H - s • J).det ≠ 0 := by
    intro s hs h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have e := congrArg (fun z => x ⬝ᵥ z) hx
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_zero, hJ0] at e
    have := hup x
    nlinarith [mul_pos hh (dp_pos hx0)]
  have m2 : 0 < ((2 * h) • (1 : Matrix n n ℝ) - H - (1:ℝ) • J).det :=
    ivt_det (fun s => (2 * h) • (1 : Matrix n n ℝ) - H - s • J) (by fun_prop) 0 1 zero_le_one n2 (by simpa using hd2)
  have m1 : ¬ 0 < (((1 - θ) * h) • (1 : Matrix n n ℝ) - H - (1:ℝ) • J).det := by
    intro hpos
    have := ivt_det (fun s => ((1 - θ) * h) • (1 : Matrix n n ℝ) - H - (1 - s) • J) (by fun_prop) 0 1 zero_le_one
      (fun t ht => n1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by simpa using hpos)
    simp at this
    linarith
  obtain ⟨μ, hμ, hμ0⟩ : ∃ μ ∈ Set.Icc ((1 - θ) * h) (2 * h), (μ • (1 : Matrix n n ℝ) - H - (1:ℝ) • J).det = 0 := by
    have hc : ContinuousOn (fun t : ℝ => (t • (1 : Matrix n n ℝ) - H - (1:ℝ) • J).det) (Set.Icc ((1 - θ) * h) (2 * h)) :=
      (Continuous.matrix_det (by fun_prop)).continuousOn
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc (by nlinarith) hc ⟨not_lt.1 m1, m2.le⟩
    exact ⟨t, ht, h0⟩
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hμ0
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hμ0
  have hμh : h / 2 ≤ μ := by nlinarith [hμ.1]
  have hμ2 : 2 < μ := by linarith
  have hu' : (H + J) *ᵥ u = μ • u := by
    simp only [sub_mulVec, smul_mulVec, one_mulVec, one_smul] at hu
    rw [add_mulVec]; ext i; have := congrFun hu i; simp at this ⊢; linarith
  have hw' : w ᵥ* (H + J) = μ • w := by
    simp only [vecMul_sub, vecMul_smul, vecMul_one, one_smul] at hw
    rw [vecMul_add]; ext i; have := congrFun hw i; simp at this ⊢; linarith
  have hlpos : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ H *ᵥ x := fun x => le_trans (mul_nonneg hρ.le (dp_nonneg x)) (hlow x)
  have hCinj : ∀ x : n → ℝ, x ᵥ* (1 + H + J) = 0 → x = 0 := by
    intro x hx
    by_contra hx0
    have e := congrArg (fun z => z ⬝ᵥ x) hx
    simp only [← dotProduct_mulVec, add_mulVec, one_mulVec, dotProduct_add, hJ0, zero_dotProduct] at e
    linarith [dp_pos hx0, hlpos x]
  have hCdet : IsUnit (1 + H + J).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    exact hx0 (hCinj x hx)
  set l := (μ - 1) / (μ + 1) with hl
  have hμ1 : μ + 1 ≠ 0 := by linarith
  have hAu : A *ᵥ u = l • u := by
    have e : A *ᵥ ((1 + H + J) *ᵥ u) = (H + J - 1) *ᵥ u := by rw [mulVec_mulVec, hA]
    rw [add_assoc, add_mulVec, sub_mulVec, hu', one_mulVec, show u + μ • u = (μ + 1) • u by rw [add_smul, one_smul, add_comm],
      mulVec_smul, show μ • u - u = (μ - 1) • u by rw [sub_smul, one_smul]] at e
    rw [hl, div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ hμ1, one_smul]
  have hAw : w ᵥ* A = l • w := by
    have e : (w ᵥ* (1 + H + J)) ᵥ* A = w ᵥ* (H + J - 1) := by rw [vecMul_vecMul, hA']
    rw [add_assoc, vecMul_add, vecMul_sub, hw', vecMul_one, show w + μ • w = (μ + 1) • w by rw [add_smul, one_smul, add_comm],
      smul_vecMul, show μ • w - w = (μ - 1) • w by rw [sub_smul, one_smul]] at e
    rw [hl, div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ hμ1, one_smul]
  apply dyn A l (by rw [hl]; apply div_pos <;> linarith) (by rw [hl, div_lt_one (by linarith)]; linarith) u w hAu hAw hu0
  intro ν x hx0 hx hwx
  -- pass to an eigenvector of H + J
  set c : ℝ →+* ℂ := Complex.ofRealHom
  set C := (1 + H + J).map c with hC
  have hCu : IsUnit C.det := by
    rw [hC, show (1 + H + J).map c = c.mapMatrix (1 + H + J) from rfl, ← RingHom.map_det]
    exact hCdet.map c
  obtain ⟨y, hy⟩ : ∃ y, C *ᵥ y = x := ⟨C⁻¹ *ᵥ x, by rw [mulVec_mulVec, mul_nonsing_inv _ hCu, one_mulVec]⟩
  have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (by simpa using hy.symm)
  have hAC : (A.map c) * C = C - 2 • (1 : Matrix n n ℂ) := by
    rw [hC, ← Matrix.map_mul, hA]
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, map_sub, map_add, Matrix.one_apply]
    split_ifs <;> simp <;> ring
  have e1 : (1 - ν) • (C *ᵥ y) = (2:ℂ) • y := by
    have : (A.map c) *ᵥ (C *ᵥ y) = ν • (C *ᵥ y) := by rw [hy]; exact hx
    rw [mulVec_mulVec, hAC, sub_mulVec, smul_mulVec, one_mulVec] at this
    rw [sub_smul, one_smul, ← this, ← Nat.cast_smul_eq_nsmul ℂ]; simp
  have hν : 1 - ν ≠ 0 := by
    intro h0; rw [h0, zero_smul] at e1
    exact hy0 ((smul_eq_zero.1 e1.symm).resolve_left two_ne_zero)
  set m := 2 / (1 - ν) - 1 with hm
  have e2 : C *ᵥ y = (m + 1) • y := by
    rw [hm, sub_add_cancel, div_eq_inv_mul, mul_smul, ← e1, smul_smul, inv_mul_cancel₀ hν, one_smul]
  have hm1 : m + 1 ≠ 0 := by rw [hm, sub_add_cancel]; exact div_ne_zero two_ne_zero hν
  have hwy : (fun i => (w i : ℂ)) ⬝ᵥ y = 0 := by
    rw [← hy, e2, dotProduct_smul, smul_eq_mul] at hwx
    exact (mul_eq_zero.1 hwx).resolve_left hm1
  have hνm : ν = (m - 1) / (m + 1) := by
    rw [eq_div_iff hm1, hm]; field_simp; ring
  set p : n → ℝ := fun i => (y i).re with hp
  set q : n → ℝ := fun i => (y i).im with hq
  have hre : (H + J) *ᵥ p = m.re • p - m.im • q := by
    ext i
    have := congrArg Complex.re (congrFun e2 i)
    simp [hC, mulVec, dotProduct, c, add_mul, Finset.sum_add_distrib, Matrix.one_apply, apply_ite] at this
    simp [mulVec, dotProduct, hp, hq, add_mul, Finset.sum_add_distrib]
    linarith
  have him : (H + J) *ᵥ q = m.re • q + m.im • p := by
    ext i
    have := congrArg Complex.im (congrFun e2 i)
    simp [hC, mulVec, dotProduct, c, add_mul, Finset.sum_add_distrib, Matrix.one_apply, apply_ite] at this
    simp [mulVec, dotProduct, hp, hq, add_mul, Finset.sum_add_distrib]
    linarith
  have hwp : w ⬝ᵥ p = 0 := by
    have := congrArg Complex.re hwy
    simpa [dotProduct, hp] using this
  have hwq : w ⬝ᵥ q = 0 := by
    have := congrArg Complex.im hwy
    simpa [dotProduct, hq] using this
  have hN : 0 < p ⬝ᵥ p + q ⬝ᵥ q := by
    by_contra hcon
    have h1 := dp_nonneg p
    have h2 := dp_nonneg q
    have h3 : p = 0 := dotProduct_self_eq_zero.1 (by linarith)
    have h4 : q = 0 := dotProduct_self_eq_zero.1 (by linarith)
    exact hy0 (by ext i; exact Complex.ext (congrFun h3 i) (congrFun h4 i))
  have a1 := congrArg (fun z => p ⬝ᵥ z) hre
  have a2 := congrArg (fun z => q ⬝ᵥ z) hre
  have a3 := congrArg (fun z => p ⬝ᵥ z) him
  have a4 := congrArg (fun z => q ⬝ᵥ z) him
  have hsym : q ⬝ᵥ H *ᵥ p = p ⬝ᵥ H *ᵥ q := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH, dotProduct_comm]
  simp only [add_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, hJ0, dotProduct_comm q p] at a1 a2 a3 a4
  rw [alt_dp J hJ q p, hsym] at a2
  set N := p ⬝ᵥ p + q ⬝ᵥ q with hNdef
  have r1 : p ⬝ᵥ H *ᵥ p + q ⬝ᵥ H *ᵥ q = m.re * N := by rw [hNdef]; linarith
  have r2 : 2 * (p ⬝ᵥ J *ᵥ q) = m.im * N := by rw [hNdef]; linarith
  have b1 : |m.im| ≤ κ * m.re := by
    have := hJ1 p q
    rw [r1, r2, abs_mul, abs_of_pos hN] at this
    exact le_of_mul_le_mul_right (by linarith) hN
  have b2 : |m.im| ≤ η * h := by
    have := hJ2 p q
    rw [r2, abs_mul, abs_of_pos hN] at this
    exact le_of_mul_le_mul_right this hN
  have b3 : ρ ≤ m.re := by
    have := hlow p
    have := hlow q
    exact le_of_mul_le_mul_right (by rw [← r1, hNdef]; linarith) hN
  -- orthogonality to w pushes the quadratic form down
  have hperp : ∀ z : n → ℝ, w ⬝ᵥ z = 0 → z ⬝ᵥ H *ᵥ z ≤ (1 - 3 * θ) * h * (z ⬝ᵥ z) := by
    intro z hz
    obtain ⟨a, y1, hw1, h1, h2, h3, -⟩ := split H hH h f hf hHf w
    obtain ⟨b, z1, hz1, k1, k2, k3, -⟩ := split H hH h f hf hHf z
    have g1 := hgap y1 h1
    have g2 := hgap z1 k1
    have hwH : w ⬝ᵥ H *ᵥ w = μ * (w ⬝ᵥ w) := by
      have := congrArg (fun z => z ⬝ᵥ w) hw'
      simp only [← dotProduct_mulVec, add_mulVec, dotProduct_add, hJ0, smul_dotProduct, smul_eq_mul] at this
      linarith
    have hy1 := dp_nonneg y1
    have hz1' := dp_nonneg z1
    rw [h3, h2] at hwH
    have t1 : 3 * (y1 ⬝ᵥ y1) ≤ a ^ 2 := by
      have := mul_le_mul_of_nonneg_right hμ.1 (by positivity : 0 ≤ a ^ 2 + y1 ⬝ᵥ y1)
      have h4 : θ * h * (3 * (y1 ⬝ᵥ y1)) ≤ θ * h * a ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left h4 (by positivity)
    have ha : 0 < a ^ 2 := by
      have := dp_pos hw0
      rw [h2] at this
      by_contra hcon
      nlinarith
    have t2 : a * b + y1 ⬝ᵥ z1 = 0 := by
      rw [hw1, hz1] at hz
      simpa [add_dotProduct, dotProduct_add, hf, k1, dotProduct_comm y1 f, h1, mul_comm a b] using hz
    have t3 := cs y1 z1
    have t4 : a ^ 2 * (3 * b ^ 2) ≤ a ^ 2 * (z1 ⬝ᵥ z1) := by
      have : (y1 ⬝ᵥ z1) ^ 2 = a ^ 2 * b ^ 2 := by
        rw [show y1 ⬝ᵥ z1 = -(a * b) by linarith]; ring
      nlinarith
    have t5 := le_of_mul_le_mul_left t4 ha
    rw [k2, k3]
    nlinarith [mul_le_mul_of_nonneg_left t5 (mul_nonneg hθ.le hh.le)]
  have b4 : m.re ≤ (1 - 3 * θ) * h := by
    have := hperp p hwp
    have := hperp q hwq
    exact le_of_mul_le_mul_right (by rw [← r1, hNdef]; linarith) hN
  have b5 : m.re ≤ (1 - 2 * θ) * μ := by nlinarith [mul_le_mul_of_nonneg_left hμ.1 (by linarith : 0 ≤ 1 - 2 * θ), mul_pos (mul_pos hθ hθ) hh]
  have hα : 0 < m.re := lt_of_lt_of_le hρ b3
  have b6 : m.im ^ 2 ≤ θ / 2 * h * m.re := by
    have : |m.im| * |m.im| ≤ (η * h) * (κ * m.re) := mul_le_mul b2 b1 (abs_nonneg _) (by positivity)
    rw [abs_mul_abs_self] at this
    have := mul_le_mul_of_nonneg_right hηκ (by positivity : 0 ≤ h * m.re)
    nlinarith
  have key : 1 + m.re ^ 2 + m.im ^ 2 < m.re * μ := by
    have c1 : m.re ^ 2 ≤ (1 - 2 * θ) * μ * m.re := by nlinarith
    have c2 : θ * h * m.re ≤ 2 * θ * μ * m.re := by
      have := mul_le_mul_of_nonneg_left hμh (by positivity : 0 ≤ 2 * θ * m.re)
      nlinarith
    have c3 : 2 < m.re * h * θ := lt_of_lt_of_le hρh (by gcongr)
    nlinarith
  rw [hνm, norm_div, div_lt_iff₀ (norm_pos_iff.2 hm1)]
  apply lt_of_pow_lt_pow_left₀ 2 (by have := norm_nonneg (m+1); have : 0 ≤ l := by rw [hl]; apply div_nonneg <;> linarith
                                     positivity)
  rw [mul_pow, hl, div_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  simp
  nlinarith [mul_lt_mul_of_pos_left key (by linarith : 0 < μ), hα]



section perm
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]

def sg (σ : Equiv.Perm n) (a b : n) : ℝ := if σ b < σ a then 1 else if σ a < σ b then -1 else 0

lemma sg_symm (σ : Equiv.Perm n) (a b : n) : sg σ b a = - sg σ a b := by
  unfold sg
  rcases lt_trichotomy (σ a) (σ b) with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

lemma sg_sq (σ : Equiv.Perm n) (a b : n) (h : a ≠ b) : sg σ a b * sg σ a b = 1 := by
  unfold sg
  rcases lt_trichotomy (σ a) (σ b) with h' | h' | h'
  · simp [h', h'.not_gt]
  · exact absurd (σ.injective h') h
  · simp [h']

lemma sg_tri (σ : Equiv.Perm n) (a b c : n) (h : a ≠ b) (h1 : a ≠ c) (h2 : b ≠ c) :
    sg σ a b * sg σ a c + sg σ b a * sg σ b c + sg σ c a * sg σ c b = 1 := by
  have i1 := fun h' => h (σ.injective h')
  have i2 := fun h' => h1 (σ.injective h')
  have i3 := fun h' => h2 (σ.injective h')
  unfold sg
  rcases lt_or_gt_of_ne i1 with k1 | k1 <;> rcases lt_or_gt_of_ne i2 with k2 | k2 <;>
    rcases lt_or_gt_of_ne i3 with k3 | k3 <;> first
      | (simp [k1, k2, k3, k1.not_gt, k2.not_gt, k3.not_gt]; done)
      | (exfalso; order)

lemma sg_mul (σ τ : Equiv.Perm n) (a b : n) : sg (σ * τ) a b = sg σ (τ a) (τ b) := rfl

lemma sum_right (F : Equiv.Perm n → ℝ) (τ : Equiv.Perm n) : ∑ σ, F (σ * τ) = ∑ σ, F σ :=
  Equiv.sum_comp (Equiv.mulRight τ) F

noncomputable def av (F : Equiv.Perm n → ℝ) : ℝ := (∑ σ, F σ) / Fintype.card (Equiv.Perm n)

lemma av_right (F : Equiv.Perm n → ℝ) (τ : Equiv.Perm n) : av (fun σ => F (σ * τ)) = av F := by
  unfold av; rw [sum_right]

lemma av_one : av (fun _ : Equiv.Perm n => (1:ℝ)) = 1 := by simp [av]
lemma av_add (F G : Equiv.Perm n → ℝ) : av (fun σ => F σ + G σ) = av F + av G := by
  simp [av, Finset.sum_add_distrib, add_div]
lemma av_neg (F : Equiv.Perm n → ℝ) : av (fun σ => - F σ) = - av F := by
  simp [av, neg_div]

/-- shared first index -/
lemma av_share (a b c : n) (h : a ≠ b) (h1 : a ≠ c) (h2 : b ≠ c) :
    av (fun σ => sg σ a b * sg σ a c) = 1/3 := by
  have e1 : av (fun σ => sg σ b a * sg σ b c) = av (fun σ => sg σ a b * sg σ a c) := by
    rw [← av_right _ (Equiv.swap a b)]
    simp [sg_mul, Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm]
  have e2 : av (fun σ => sg σ c a * sg σ c b) = av (fun σ => sg σ a b * sg σ a c) := by
    rw [← av_right _ (Equiv.swap a c)]
    simp [sg_mul, Equiv.swap_apply_of_ne_of_ne h.symm h2, mul_comm]
  have : av (fun σ => sg σ a b * sg σ a c + sg σ b a * sg σ b c + sg σ c a * sg σ c b) =
      av (fun σ => sg σ a b * sg σ a c) + av (fun σ => sg σ b a * sg σ b c) + av (fun σ => sg σ c a * sg σ c b) := by
    rw [← av_add, ← av_add]
  simp only [sg_tri _ a b c h h1 h2] at this
  rw [av_one, e1, e2] at this
  linarith

lemma av_disj (a b c d : n) (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    av (fun σ => sg σ a b * sg σ c d) = 0 := by
  have := av_right (fun σ => sg σ a b * sg σ c d) (Equiv.swap a b)
  simp only [sg_mul, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm] at this
  simp only [sg_symm _ a b, neg_mul, av_neg] at this
  linarith

def δ (a b : n) : ℝ := if a = b then 1 else 0

lemma av_cov (a b c d : n) : av (fun σ => sg σ a b * sg σ c d) =
    (1/3) * (δ a c - δ a d - δ b c + δ b d) + (1/3) * (δ a c * δ b d - δ a d * δ b c) := by
  have s0 : ∀ (σ : Equiv.Perm n) x, sg σ x x = 0 := by intro σ x; simp [sg]
  have z : av (fun _ : Equiv.Perm n => (0:ℝ)) = 0 := by simp [av]
  by_cases hab : a = b
  · subst hab; simp only [s0, zero_mul, z]; ring
  by_cases hcd : c = d
  · subst hcd; simp only [s0, mul_zero, z]; ring
  by_cases h1 : a = c
  · subst h1
    by_cases h2 : b = d
    · subst h2; simp [sg_sq _ a b hab, av_one, δ, hab, Ne.symm hab]; norm_num
    · rw [av_share a b d hab hcd h2]; simp [δ, hab, hcd, h2, Ne.symm hab]
  by_cases h2 : a = d
  · subst h2
    by_cases h3 : b = c
    · subst h3
      simp only [sg_symm _ a b, mul_neg, sg_sq _ a b hab, av_neg, av_one]; simp [δ, hab, Ne.symm hab]; norm_num
    · simp only [sg_symm _ a c, mul_neg, av_neg]
      rw [av_share a b c hab h1 h3]; simp [δ, hab, h1, h3, Ne.symm hab]
  by_cases h3 : b = c
  · subst h3
    simp only [sg_symm _ b a, neg_mul, av_neg]
    rw [av_share b a d (Ne.symm hab) hcd h2]; simp [δ, hab, h2, hcd]
  by_cases h4 : b = d
  · subst h4
    simp only [sg_symm _ b a, sg_symm _ b c, neg_mul, mul_neg, neg_neg]
    rw [av_share b a c (Ne.symm hab) h3 h1]; simp [δ, hab, h1, h3]
  · rw [av_disj a b c d h1 h2 h3 h4]; simp [δ, h1, h2, h3, h4]

/-- average of the squared Frobenius norm of the antisymmetric part -/
lemma av_frob (M P : Matrix n n ℝ) (hM : Mᵀ = M) (hP : Pᵀ = P) (hMP : M * P = 1) (hd : ∀ a, M a a = 1)
    (hP1 : ∀ a, 1 ≤ P a a) :
    av (fun σ => ∑ a, ∑ b, ∑ c, ∑ d, (sg σ a b * sg σ c d) * (M a b * M c d * P a c * P b d)) ≤
      ∑ a, ∑ b, M a b ^ 2 * P a a * P b b := by
  have hMs : ∀ a b, M a b = M b a := fun a b => congrFun (congrFun hM b) a
  have hPs : ∀ a b, P a b = P b a := fun a b => congrFun (congrFun hP b) a
  have q1 : ∀ a c, ∑ b, M a b * P b c = δ a c := by
    intro a c; have := congrFun (congrFun hMP a) c
    rw [Matrix.mul_apply] at this; simp [this, δ, Matrix.one_apply]
  have e : av (fun σ => ∑ a, ∑ b, ∑ c, ∑ d, (sg σ a b * sg σ c d) * (M a b * M c d * P a c * P b d)) =
      ∑ a, ∑ b, ∑ c, ∑ d, av (fun σ => sg σ a b * sg σ c d) * (M a b * M c d * P a c * P b d) := by
    unfold av
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_mul]; ring
  rw [e]
  simp only [av_cov]
  have t1 : ∑ a, ∑ b, ∑ c, ∑ d, δ a c * (M a b * M c d * P a c * P b d) = ∑ a, P a a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ∀ b, ∑ c, ∑ d, δ a c * (M a b * M c d * P a c * P b d) = P a a * (M a b * δ a b) := by
      intro b
      rw [Finset.sum_eq_single a (fun c _ hc => by simp [δ, Ne.symm hc]) (by simp)]
      rw [← q1 a b, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hPs b d]; simp [δ]; ring
    simp only [this]
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [δ, Ne.symm hc]) (by simp)]
    simp [δ, hd]
  have t2 : ∑ a, ∑ b, ∑ c, ∑ d, δ b d * (M a b * M c d * P a c * P b d) = ∑ a, P a a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have : ∀ a, ∑ c, ∑ d, δ b d * (M a b * M c d * P a c * P b d) = P b b * (M a b * δ a b) := by
      intro a
      rw [Finset.sum_comm, Finset.sum_eq_single b (fun c _ hc => by simp [δ, Ne.symm hc]) (by simp)]
      rw [show δ a b = δ b a by simp [δ, eq_comm], ← q1 b a, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hPs a d, hMs d b]; simp [δ]; ring
    simp only [this]
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [δ, hc]) (by simp)]
    simp [δ, hd]
  have t3 : ∑ a, ∑ b, ∑ c, ∑ d, δ a d * (M a b * M c d * P a c * P b d) = Fintype.card n := by
    have : ∀ a, ∑ b, ∑ c, ∑ d, δ a d * (M a b * M c d * P a c * P b d) = 1 := by
      intro a
      calc _ = ∑ b, ∑ c, (M a b * P b a) * (M a c * P c a) := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single a (fun c _ hc => by simp [δ, Ne.symm hc]) (by simp), hMs c a, hPs a c]
            simp [δ]; ring
        _ = 1 := by rw [← Finset.sum_mul_sum, q1]; simp [δ]
    simp [this]
  have t4 : ∑ a, ∑ b, ∑ c, ∑ d, δ b c * (M a b * M c d * P a c * P b d) = Fintype.card n := by
    rw [Finset.sum_comm]
    have : ∀ b, ∑ a, ∑ c, ∑ d, δ b c * (M a b * M c d * P a c * P b d) = 1 := by
      intro b
      calc _ = ∑ a, ∑ d, (M b a * P a b) * (M b d * P d b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single b (fun c _ hc => by simp [δ, Ne.symm hc]) (by simp)]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [hMs a b, hPs b d]; simp [δ]; ring
        _ = 1 := by rw [← Finset.sum_mul_sum, q1]; simp [δ]
    simp [this]
  have t5 : ∑ a, ∑ b, ∑ c, ∑ d, (δ a c * δ b d) * (M a b * M c d * P a c * P b d) = ∑ a, ∑ b, M a b ^ 2 * P a a * P b b := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [δ, Ne.symm hc]) (by simp),
      Finset.sum_eq_single b (fun c _ hc => by simp [δ, Ne.symm hc]) (by simp)]
    simp only [δ, if_true]; ring
  have t6 : 0 ≤ ∑ a, ∑ b, ∑ c, ∑ d, (δ a d * δ b c) * (M a b * M c d * P a c * P b d) := by
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [δ, Ne.symm hc]) (by simp),
      Finset.sum_eq_single a (fun c _ hc => by simp [δ, Ne.symm hc]) (by simp), hMs b a, hPs b a]
    simp only [δ, if_true, one_mul]
    nlinarith [sq_nonneg (M a b * P a b)]
  have t7 : ∑ a, P a a ≤ ∑ a, ∑ b, M a b ^ 2 * P a a * P b b := by
    refine Finset.sum_le_sum fun a _ => ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun b => M a b ^ 2 * P a a * P b b)
      (fun b _ => mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hP1 a])) (by linarith [hP1 b])) (Finset.mem_univ a))
    simp only [hd]; nlinarith [hP1 a]
  have : ∑ a, ∑ b, ∑ c, ∑ d, ((1/3) * (δ a c - δ a d - δ b c + δ b d) + (1/3) * (δ a c * δ b d - δ a d * δ b c)) * (M a b * M c d * P a c * P b d)
    = (1/3) * (∑ a, ∑ b, ∑ c, ∑ d, δ a c * (M a b * M c d * P a c * P b d)) - (1/3) * (∑ a, ∑ b, ∑ c, ∑ d, δ a d * (M a b * M c d * P a c * P b d))
      - (1/3) * (∑ a, ∑ b, ∑ c, ∑ d, δ b c * (M a b * M c d * P a c * P b d)) + (1/3) * (∑ a, ∑ b, ∑ c, ∑ d, δ b d * (M a b * M c d * P a c * P b d))
      + (1/3) * (∑ a, ∑ b, ∑ c, ∑ d, (δ a c * δ b d) * (M a b * M c d * P a c * P b d)) - (1/3) * (∑ a, ∑ b, ∑ c, ∑ d, (δ a d * δ b c) * (M a b * M c d * P a c * P b d)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [this, t1, t2, t3, t4, t5]
  have : (0:ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  linarith
end perm


noncomputable abbrev EE (d : ℕ) := EuclideanSpace ℝ (Fin d)

lemma gauss_density (d : ℕ) : ∃ c : ℝ≥0∞, stdGaussian (EE d) =
    c • (volume : Measure (EE d)).withDensity (fun x => ENNReal.ofReal (Real.exp (-‖x‖^2/2))) := by
  have hint : Integrable (fun x : EE d => Real.exp (-‖x‖^2/2)) := by
    have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EE d) (b := 1/2) (by norm_num) 0 0
    have := this.norm
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Complex.norm_exp]
    congr 1
    rw [← Complex.ofReal_pow]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
    ring
  set ν := (volume : Measure (EE d)).withDensity (fun x => ENNReal.ofReal (Real.exp (-‖x‖^2/2))) with hν
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hint.2
  set k : ℝ := (2 * Real.pi) ^ ((d:ℝ)/2) with hk
  have hk0 : 0 < k := by positivity
  refine ⟨ENNReal.ofReal k⁻¹, ?_⟩
  have : IsFiniteMeasure (ENNReal.ofReal k⁻¹ • ν) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian, charFun_apply, integral_smul_measure, hν,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := EE d) (b := 1/2) (by norm_num) Complex.I t
  have e : ∀ x : EE d, (ENNReal.ofReal (Real.exp (-‖x‖^2/2))).toReal • Complex.exp (((inner ℝ x t : ℝ):ℂ) * Complex.I)
      = Complex.exp (-(1/2) * ‖x‖^2 + Complex.I * ((inner ℝ t x : ℝ):ℂ)) := by
    intro x
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm]
    congr 1; push_cast; ring
  simp_rw [e]
  rw [h]
  have h2 : ((Real.pi:ℂ) / (1/2)) ^ ((Module.finrank ℝ (EE d) : ℂ)/2) = (k:ℂ) := by
    rw [hk, Complex.ofReal_cpow (by positivity)]
    simp; ring_nf
  rw [h2, ENNReal.toReal_ofReal (by positivity), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hk0.ne',
    Complex.ofReal_one, one_mul]
  congr 1
  simp; ring

noncomputable def e0 (d : ℕ) [NeZero d] : UnitSphere d := ⟨EuclideanSpace.single 0 1, by simp⟩
open Classical in
noncomputable def nrm {d : ℕ} [NeZero d] (x : EE d) : UnitSphere d :=
  if h : x = 0 then e0 d else ⟨‖x‖⁻¹ • x, by simp [norm_smul, h]⟩

lemma nrm_coe {d : ℕ} [NeZero d] {x : EE d} (h : x ≠ 0) : (nrm x : EE d) = ‖x‖⁻¹ • x := by simp [nrm, h]

lemma nrm_meas {d : ℕ} [NeZero d] : Measurable (nrm (d := d)) := by
  classical
  have : (fun x : EE d => (nrm x : EE d)) = fun x => if x = 0 then (e0 d : EE d) else ‖x‖⁻¹ • x := by
    ext1 x; by_cases h : x = 0 <;> simp [nrm, h]
  have h2 : Measurable (fun x : EE d => (nrm x : EE d)) := by
    rw [this]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  exact Measurable.subtype_mk h2 (h := fun x => (nrm x).2)

lemma link {d : ℕ} [NeZero d] : (stdGaussian (EE d)).map nrm = uniformSphere d := by
  obtain ⟨c, hc⟩ := gauss_density d
  have key : ∃ k : ℝ≥0∞, (stdGaussian (EE d)).map nrm = k • (volume : Measure (EE d)).toSphere := by
    set I := ∫⁻ r, ENNReal.ofReal (Real.exp (-(r : ℝ)^2/2)) ∂(Measure.volumeIoiPow (Module.finrank ℝ (EE d) - 1)) with hI
    refine ⟨c * I, ?_⟩
    ext B hB
    rw [Measure.map_apply nrm_meas hB, hc, Measure.smul_apply, withDensity_apply _ (nrm_meas hB), smul_eq_mul, Measure.smul_apply, smul_eq_mul, mul_assoc]
    congr 1
    have h1 : ∫⁻ x in nrm ⁻¹' B, ENNReal.ofReal (Real.exp (-‖x‖^2/2)) ∂(volume : Measure (EE d)) =
        ∫⁻ x : ({0}ᶜ : Set (EE d)), (nrm ⁻¹' B).indicator (fun x => ENNReal.ofReal (Real.exp (-‖x‖^2/2))) x ∂((volume : Measure (EE d)).comap (↑)) := by
      rw [← lintegral_indicator (nrm_meas hB), lintegral_subtype_comap (measurableSet_singleton _).compl,
        Measure.restrict_eq_self_of_ae_mem]
      have : Nontrivial (EE d) := ⟨⟨(e0 d : EE d), 0, by
        intro h; have := (e0 d).2; rw [h] at this; simp at this⟩⟩
      exact compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure (EE d))) 0)
    have h2 := (volume : Measure (EE d)).measurePreserving_homeomorphUnitSphereProd.lintegral_comp
      (f := fun p => B.indicator 1 p.1 * ENNReal.ofReal (Real.exp (-(p.2 : ℝ)^2/2)))
      (((measurable_one.indicator hB).comp measurable_fst).mul (by fun_prop))
    rw [h1, mul_comm I]
    rw [lintegral_prod_mul (f := B.indicator 1) (g := fun r : Set.Ioi (0:ℝ) => ENNReal.ofReal (Real.exp (-(r : ℝ)^2/2))) (measurable_one.indicator hB).aemeasurable (by fun_prop), lintegral_indicator_one hB] at h2
    rw [hI, ← h2]
    refine lintegral_congr fun x => ?_
    have hx : (homeomorphUnitSphereProd (EE d) x).1 = nrm (x : EE d) := by
      apply Subtype.ext; rw [nrm_coe x.2]; simp
    rw [hx]
    by_cases h : nrm (x : EE d) ∈ B <;> simp [Set.indicator, h]
  obtain ⟨k, hk⟩ := key
  have h1 : (stdGaussian (EE d)).map nrm Set.univ = 1 := by
    rw [Measure.map_apply nrm_meas MeasurableSet.univ]; simp
  rw [hk, Measure.smul_apply, smul_eq_mul] at h1
  rw [hk, uniformSphere, ENNReal.eq_inv_of_mul_eq_one_left h1]

instance {d : ℕ} [NeZero d] : IsProbabilityMeasure (uniformSphere d) := by
  rw [← link]; exact Measure.isProbabilityMeasure_map nrm_meas.aemeasurable

lemma law_link {d : ℕ} [NeZero d] : (Measure.pi fun _ : Fin d => stdGaussian (EE d)).map (fun g i => nrm (g i)) = law d := by
  rw [law, ← link, Measure.pi_map_pi (fun _ => nrm_meas.aemeasurable)]

lemma one_dim {d : ℕ} (e : EE d) (he : ‖e‖ = 1) :
    (stdGaussian (EE d)).map (fun x => inner ℝ e x) = gaussianReal 0 1 := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EE d)) (innerSL ℝ e)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian] at h
  simpa [he] using h

lemma small_ball {d : ℕ} (e : EE d) (he : ‖e‖ = 1) (r : ℝ) (hr : 0 ≤ r) :
    stdGaussian (EE d) {x | |inner ℝ e x| ≤ r} ≤ ENNReal.ofReal (2 * r) := by
  have : {x : EE d | |inner ℝ e x| ≤ r} = (fun x => inner ℝ e x) ⁻¹' (Set.Icc (-r) r) := by
    ext x; simp [abs_le]
  rw [this, ← Measure.map_apply (by fun_prop) measurableSet_Icc, one_dim e he,
    gaussianReal_apply _ (by simp)]
  calc _ ≤ ∫⁻ x in Set.Icc (-r) r, 1 := by
        refine lintegral_mono fun x => ?_
        rw [gaussianPDF, ENNReal.ofReal_le_one, gaussianPDFReal]
        have h1 : (√(2 * Real.pi * (1:NNReal)))⁻¹ ≤ 1 := by
          apply inv_le_one_of_one_le₀
          rw [Real.one_le_sqrt]; simp; nlinarith [Real.pi_gt_three]
        have h2 : Real.exp (-(x - 0)^2/(2 * (1:NNReal))) ≤ 1 := by
          rw [Real.exp_le_one_iff]; simp; nlinarith [sq_nonneg x]
        exact mul_le_one₀ h1 (Real.exp_pos _).le h2
    _ = _ := by
        rw [setLIntegral_one, Real.volume_Icc]; congr 1; ring

lemma mom8 {d : ℕ} (e : EE d) (he : ‖e‖ = 1) : ∃ c : ℝ, ∫ x, (inner ℝ e x : ℝ)^8 ∂stdGaussian (EE d) = c ∧ c = ∫ x, x^8 ∂gaussianReal 0 1 := by
  refine ⟨_, rfl, ?_⟩
  rw [← one_dim e he, integral_map (by fun_prop) (by fun_prop)]

lemma rot {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) :
    (Measure.pi fun _ : Fin d => stdGaussian (EE d)).map (fun g a => ∑ b, U a b • g b) =
      Measure.pi fun _ : Fin d => stdGaussian (EE d) := by
  set T : (Fin d → EE d) →L[ℝ] (Fin d → EE d) :=
    ContinuousLinearMap.pi fun a => ∑ b, U a b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => EE d) b with hT
  have hTe : (fun (g : Fin d → EE d) a => ∑ b, U a b • g b) = T := by
    ext g a; simp [hT]
  rw [hTe]
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin d => stdGaussian (EE d)).map T) :=
    Measure.isProbabilityMeasure_map T.continuous.aemeasurable
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map, charFunDual_pi, charFunDual_pi]
  simp_rw [charFunDual_stdGaussian]
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  simp_rw [neg_div]
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_div]
  congr 2
  norm_cast
  have hs : ∀ b, (L.comp T).comp (ContinuousLinearMap.single ℝ (fun _ : Fin d => EE d) b) =
      ∑ a, U a b • L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin d => EE d) a) := by
    intro b
    ext x
    have : T (Pi.single b x) = ∑ a, U a b • Pi.single a x := by
      ext a i
      simp [hT, Pi.single_apply, Finset.sum_apply, apply_ite]
    simp [this]
  simp_rw [hs]
  set z := fun a => (InnerProductSpace.toDual ℝ (EE d)).symm (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin d => EE d) a)) with hz
  have hz1 : ∀ a, ‖L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin d => EE d) a)‖ = ‖z a‖ := by
    intro a; simp [hz]
  have hz2 : ∀ b, ‖∑ a, U a b • L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin d => EE d) a)‖ = ‖∑ a, U a b • z a‖ := by
    intro b
    rw [← (InnerProductSpace.toDual ℝ (EE d)).symm.norm_map]; simp [hz]
  simp_rw [hz1, hz2, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have : ∀ c, ∑ b, U a b * (U c b * inner ℝ (z a) (z c)) = (1 : Matrix (Fin d) (Fin d) ℝ) a c * inner ℝ (z a) (z c) := by
    intro c
    rw [← hU', Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by simp [mul_assoc]
  simp_rw [this]
  simp [Matrix.one_apply]

lemma fib {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] (σ : Measure X) [IsProbabilityMeasure σ]
    (S : Set (ι → X)) (hS : MeasurableSet S) (i : ι) (ε : ℝ≥0∞)
    (h : ∀ g : ι → X, σ {x | Function.update g i x ∈ S} ≤ ε) : Measure.pi (fun _ => σ) S ≤ ε := by
  by_cases hne : Nonempty (ι → X)
  swap
  · rw [not_nonempty_iff] at hne
    rw [Set.eq_empty_of_isEmpty S]; simp
  obtain ⟨g0⟩ := hne
  have hf : Measurable (S.indicator (1 : (ι → X) → ℝ≥0∞)) := measurable_one.indicator hS
  rw [← lintegral_indicator_one hS, lintegral_eq_lmarginal_univ g0, lmarginal_erase' _ hf (Finset.mem_univ i)]
  refine le_trans (lmarginal_mono (g := fun _ => ε) (fun g => ?_) g0) ?_
  · refine le_trans (le_of_eq ?_) (h g)
    have : MeasurableSet {x | Function.update g i x ∈ S} := measurable_update g hS
    rw [← lintegral_indicator_one this]
    rfl
  · simp [lmarginal]

/-- transfer of scale invariant events from the sphere to the Gaussian vector -/
lemma sph_le {d : ℕ} [NeZero d] (S : Set (UnitSphere d)) (hS : MeasurableSet S) (T : Set (EE d))
    (h : ∀ x : EE d, x ≠ 0 → nrm x ∈ S → x ∈ T) : uniformSphere d S ≤ stdGaussian (EE d) T := by
  rw [← link, Measure.map_apply nrm_meas hS]
  have h0 : stdGaussian (EE d) {0} = 0 := by
    obtain ⟨c, hc⟩ := gauss_density d
    have : Nontrivial (EE d) := ⟨⟨(e0 d : EE d), 0, by
        intro h; have := (e0 d).2; rw [h] at this; simp at this⟩⟩
    rw [hc, Measure.smul_apply, withDensity_apply _ (measurableSet_singleton 0)]
    simp
  calc _ ≤ stdGaussian (EE d) (T ∪ {0}) := measure_mono fun x hx => by
        by_cases h1 : x = 0
        · right; exact h1
        · left; exact h x h1 hx
    _ ≤ _ := (measure_union_le _ _).trans (by rw [h0, add_zero])

lemma large {d : ℕ} (e : EE d) (he : ‖e‖ = 1) (K : ℝ) (hK : 0 < K) :
    stdGaussian (EE d) {x | K ≤ |inner ℝ e x|} ≤ ENNReal.ofReal (1 / K ^ 2) := by
  have h := meas_ge_le_variance_div_sq (μ := stdGaussian (EE d)) (X := innerSL ℝ e) (IsGaussian.memLp_dual _ _ 2 (by simp)) hK
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian] at h
  simpa [he] using h

lemma weighted {d : ℕ} {ι : Type*} [Fintype ι] (g : ι → EE d) (η : ℝ) (hη : 0 ≤ η) (hg : 0 < ∑ b, ‖g b‖ ^ 2) :
    stdGaussian (EE d) {x | ∑ b, (inner ℝ (g b) x : ℝ) ^ 2 ≤ η ^ 2 * ∑ b, ‖g b‖ ^ 2} ≤ ENNReal.ofReal (8 * η) := by
  classical
  set W := ∑ b, ‖g b‖ ^ 2 with hW
  set B : ι → Set (EE d) := fun b => {x | |inner ℝ (g b) x| ≤ 2 * η * ‖g b‖} with hB
  have hBm : ∀ b, MeasurableSet (B b) := fun b => measurableSet_le (by fun_prop) measurable_const
  set F : EE d → ℝ≥0∞ := fun x => ∑ b, ENNReal.ofReal (‖g b‖ ^ 2) * (B b).indicator 1 x with hF
  have hFm : Measurable F := by
    refine Finset.measurable_sum _ fun b _ => ?_
    exact measurable_const.mul (measurable_one.indicator (hBm b))
  have h1 : {x | ∑ b, (inner ℝ (g b) x : ℝ) ^ 2 ≤ η ^ 2 * W} ⊆ {x | ENNReal.ofReal (W / 2) ≤ F x} := by
    intro x hx
    have hx : ∑ b, (inner ℝ (g b) x : ℝ) ^ 2 ≤ η ^ 2 * W := hx
    have e : F x = ENNReal.ofReal (∑ b, ‖g b‖ ^ 2 * (if x ∈ B b then 1 else 0)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => by positivity)]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : x ∈ B b <;> simp [h]
    show _ ≤ F x
    rw [e]
    apply ENNReal.ofReal_le_ofReal
    by_contra hcon
    push Not at hcon
    have k : ∀ b, 4 * η ^ 2 * (‖g b‖ ^ 2 * (1 - (if x ∈ B b then 1 else 0))) ≤ (inner ℝ (g b) x : ℝ) ^ 2 := by
      intro b
      by_cases h : x ∈ B b
      · simp [h]; positivity
      · have h' : 2 * η * ‖g b‖ < |inner ℝ (g b) x| := not_le.1 h
        have := pow_le_pow_left₀ (by positivity) h'.le 2
        rw [sq_abs] at this
        simp [h]; nlinarith
    have k2 := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => k b
    simp only [← Finset.mul_sum, mul_sub, mul_one, Finset.sum_sub_distrib] at k2
    rcases hη.eq_or_lt with h0 | h0
    · subst h0
      have hz : ∀ b, (inner ℝ (g b) x : ℝ) ^ 2 = 0 := by
        intro b
        have h3 : ∑ b, (inner ℝ (g b) x : ℝ) ^ 2 = 0 := le_antisymm (by simpa using hx) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h3 b (Finset.mem_univ b)
      have : ∀ b, x ∈ B b := by intro b; simp [hB, pow_eq_zero_iff] at hz ⊢; exact hz b
      simp [this] at hcon
      linarith
    · nlinarith [mul_pos (mul_pos h0 h0) hg]
  have h2 : ∫⁻ x, F x ∂stdGaussian (EE d) ≤ ENNReal.ofReal (4 * η * W) := by
    simp only [hF]
    rw [lintegral_finsetSum (f := fun b x => ENNReal.ofReal (‖g b‖ ^ 2) * (B b).indicator (1 : EE d → ℝ≥0∞) x) _ (fun b _ => measurable_const.mul (measurable_one.indicator (hBm b))), hW, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun b _ => by positivity)]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [lintegral_const_mul _ (measurable_one.indicator (hBm b)), lintegral_indicator_one (hBm b)]
    by_cases hb : g b = 0
    · simp [hb]
    have hb' : 0 < ‖g b‖ := norm_pos_iff.2 hb
    have := small_ball (‖g b‖⁻¹ • g b) (by simp [norm_smul, hb]) (2 * η) (by positivity)
    have hset : B b = {x | |inner ℝ (‖g b‖⁻¹ • g b) x| ≤ 2 * η} := by
      ext x
      simp only [hB, Set.mem_setOf_eq, real_inner_smul_left, abs_mul, abs_inv, abs_norm]
      rw [inv_mul_le_iff₀ hb']; ring_nf
    rw [hset]
    refine (mul_le_mul_right this _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal; nlinarith
  refine (measure_mono h1).trans ?_
  refine (meas_ge_le_lintegral_div hFm.aemeasurable (by simpa using hg) ENNReal.ofReal_ne_top).trans ?_
  refine (ENNReal.div_le_div_right h2 _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq; field_simp; ring

/-- rows of the matrix of unit vectors -/
noncomputable def VV {d : ℕ} (v : Fin d → UnitSphere d) : Matrix (Fin d) (Fin d) ℝ := fun a k => (v a : EE d) k

/-- the event that the trace of the inverse Gram matrix is not comparable to its norm -/
def badTr {d : ℕ} (i : Fin d) (C : ℝ) : Set (Fin d → UnitSphere d) :=
  {v | (VV v).det ≠ 0 ∧ C * ∑ b, ((VV v * (VV v)ᵀ)⁻¹ i b) ^ 2 < trace ((VV v * (VV v)ᵀ)⁻¹) * (VV v * (VV v)ᵀ)⁻¹ i i}

lemma VV_cont {d : ℕ} : Continuous (VV (d := d)) := by
  refine continuous_pi fun a => continuous_pi fun k => ?_
  show Continuous fun v : Fin d → UnitSphere d => (v a : EE d) k
  fun_prop

lemma P_meas {d : ℕ} (a b : Fin d) : Measurable fun v : Fin d → UnitSphere d => (VV v * (VV v)ᵀ)⁻¹ a b := by
  have hc : Continuous fun v : Fin d → UnitSphere d => VV v * (VV v)ᵀ := VV_cont.matrix_mul VV_cont.matrix_transpose
  have : (fun v : Fin d → UnitSphere d => (VV v * (VV v)ᵀ)⁻¹ a b) =
      fun v => ((VV v * (VV v)ᵀ).det)⁻¹ * (VV v * (VV v)ᵀ).adjugate a b := by
    ext v; rw [Matrix.inv_def, Ring.inverse_eq_inv]; rfl
  rw [this]
  exact hc.matrix_det.measurable.inv.mul (hc.matrix_adjugate.matrix_elem a b).measurable

lemma badTr_meas {d : ℕ} (i : Fin d) (C : ℝ) : MeasurableSet (badTr i C) := by
  apply MeasurableSet.inter
  · exact (VV_cont.matrix_det.measurable (measurableSet_singleton 0)).compl
  · have m1 : Measurable fun v : Fin d → UnitSphere d => C * ∑ b, ((VV v * (VV v)ᵀ)⁻¹ i b) ^ 2 :=
      measurable_const.mul (Finset.measurable_sum _ fun b _ => (P_meas i b).pow_const 2)
    have m2 : Measurable fun v : Fin d → UnitSphere d => trace ((VV v * (VV v)ᵀ)⁻¹) * (VV v * (VV v)ᵀ)⁻¹ i i :=
      (Finset.measurable_sum _ fun b _ => P_meas b b).mul (P_meas i i)
    exact measurableSet_lt m1 m2

lemma gram_inv {d : ℕ} (v : Fin d → UnitSphere d) (D : Fin d → EE d) (h : ∀ a b, inner ℝ (v a : EE d) (D b) = if a = b then (1:ℝ) else 0)
    (a b : Fin d) : (VV v * (VV v)ᵀ)⁻¹ a b = inner ℝ (D a) (D b) := by
  set E : Matrix (Fin d) (Fin d) ℝ := fun k b => D b k with hE
  have h1 : VV v * E = 1 := by
    ext a b
    have := h a b
    rw [PiLp.inner_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply, ← this]
    exact Finset.sum_congr rfl fun k _ => by simp [VV, hE, mul_comm]
  have h2 : (VV v * (VV v)ᵀ)⁻¹ = Eᵀ * E := by
    apply Matrix.inv_eq_right_inv
    have h3 : (VV v)ᵀ * Eᵀ = 1 := by rw [← transpose_mul, mul_eq_one_comm.1 h1, transpose_one]
    rw [mul_assoc, ← mul_assoc (VV v)ᵀ, h3, one_mul, h1]
  rw [h2, PiLp.inner_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  show D a k * D b k = _
  simp [mul_comm]

lemma badTr_fib {d : ℕ} [NeZero d] (i : Fin d) (C K η : ℝ) (hC : 1 < C) (hK : 0 < K) (hη : 0 ≤ η) (hCK : K ^ 2 ≤ η ^ 2 * (C - 1))
    (g : Fin d → UnitSphere d) :
    uniformSphere d {x | Function.update g i x ∈ badTr i C} ≤ ENNReal.ofReal (1 / K ^ 2) + ENNReal.ofReal (8 * η) := by
  by_cases hex : ∃ x0, (VV (Function.update g i x0)).det ≠ 0
  swap
  · push Not at hex
    have : {x | Function.update g i x ∈ badTr i C} = ∅ := by
      ext x; simp [badTr, hex x]
    rw [this]; simp
  obtain ⟨x0, hx0⟩ := hex
  set W := VV (Function.update g i x0) with hWdef
  set c : Fin d → EE d := fun b => WithLp.toLp 2 (fun k => W⁻¹ k b) with hc
  have hdual : ∀ a b, inner ℝ (Function.update g i x0 a : EE d) (c b) = if a = b then (1:ℝ) else 0 := by
    intro a b
    have := congrFun (congrFun (Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.2 hx0)) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [hc, hWdef, VV, mul_comm]
  have hci : c i ≠ 0 := by
    intro h0; have := hdual i i; rw [h0] at this; simp at this
  set n : EE d := ‖c i‖⁻¹ • c i with hn
  have hn1 : ‖n‖ = 1 := by simp [hn, norm_smul, hci]
  have hnn : inner ℝ n n = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hn1]; norm_num
  set γ : Fin d → EE d := fun b => if b = i then 0 else c b - (inner ℝ n (c b) : ℝ) • n with hγ
  have hnγ : ∀ b, inner ℝ n (γ b) = (0:ℝ) := by
    intro b; by_cases h : b = i
    · simp [hγ, h]
    · simp only [hγ, h, if_false, inner_sub_right, real_inner_smul_right, hnn]; ring
  have hgn : ∀ a, a ≠ i → inner ℝ (g a : EE d) n = (0:ℝ) := by
    intro a ha
    have := hdual a i
    rw [Function.update_of_ne ha] at this
    simp [hn, real_inner_smul_right, this, ha]
  have hgγ : ∀ a, a ≠ i → ∀ b, b ≠ i → inner ℝ (g a : EE d) (γ b) = if a = b then (1:ℝ) else 0 := by
    intro a ha b hb
    have := hdual a b
    rw [Function.update_of_ne ha] at this
    simp only [hγ, hb, if_false, inner_sub_right, real_inner_smul_right, hgn a ha, this]; simp
  have main : ∀ x : UnitSphere d, Function.update g i x ∈ badTr i C →
      (C - 1) * ∑ b, (inner ℝ (γ b) (x : EE d) : ℝ) ^ 2 < (∑ b, ‖γ b‖ ^ 2) * (inner ℝ n (x : EE d) : ℝ) ^ 2 := by
    intro x hx
    obtain ⟨hdet, hlt⟩ := hx
    set t : ℝ := inner ℝ n (x : EE d) with ht
    have ht0 : t ≠ 0 := by
      intro h0
      apply hdet
      apply Matrix.exists_mulVec_eq_zero_iff.1
      refine ⟨n, fun h => ?_, ?_⟩
      · have : n = 0 := by ext k; exact congrFun h k
        rw [this] at hn1; simp at hn1
      · ext a
        have e : (VV (Function.update g i x) *ᵥ n) a = inner ℝ (Function.update g i x a : EE d) n := by
          rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun k _ => by simp [VV, mul_comm]
        rw [e]
        by_cases h : a = i
        · subst h; rw [Function.update_self, real_inner_comm]; exact h0
        · rw [Function.update_of_ne h]; exact hgn a h
    set D : Fin d → EE d := fun b => γ b + ((if b = i then 1 else -(inner ℝ (γ b) (x : EE d) : ℝ)) / t) • n with hD
    have hP := gram_inv (Function.update g i x) D (by
      intro a b
      by_cases ha : a = i
      · subst ha
        rw [Function.update_self]
        simp only [hD, inner_add_right, real_inner_smul_right]
        rw [real_inner_comm n (x : EE d), ← ht, div_mul_cancel₀ _ ht0, real_inner_comm (γ b)]
        by_cases hb : b = a
        · simp [hb, hγ]
        · simp [hb, Ne.symm hb]
      · rw [Function.update_of_ne ha]
        simp only [hD, inner_add_right, real_inner_smul_right, hgn a ha, mul_zero, add_zero]
        by_cases hb : b = i
        · subst hb; simp [hγ, ha]
        · exact hgγ a ha b hb)
    have hDD : ∀ a b, inner ℝ (D a) (D b) = (inner ℝ (γ a) (γ b) : ℝ) +
        (if a = i then 1 else -(inner ℝ (γ a) (x : EE d) : ℝ)) / t * ((if b = i then 1 else -(inner ℝ (γ b) (x : EE d) : ℝ)) / t) := by
      intro a b
      simp only [hD, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hnγ, hnn, real_inner_comm n (γ a)]
      ring
    have hγi : γ i = 0 := by simp [hγ]
    have hsq : ∀ b, (if b = i then (1:ℝ) else -(inner ℝ (γ b) (x : EE d) : ℝ)) ^ 2 = (if b = i then 1 else 0) + (inner ℝ (γ b) (x : EE d) : ℝ) ^ 2 := by
      intro b; by_cases h : b = i <;> simp [h, hγi]
    have s1 : ∑ b, ((VV (Function.update g i x) * (VV (Function.update g i x))ᵀ)⁻¹ i b) ^ 2 =
        (1 + ∑ b, (inner ℝ (γ b) (x : EE d) : ℝ) ^ 2) / t ^ 4 := by
      have : ∀ b, ((VV (Function.update g i x) * (VV (Function.update g i x))ᵀ)⁻¹ i b) ^ 2 =
          ((if b = i then 1 else 0) + (inner ℝ (γ b) (x : EE d) : ℝ) ^ 2) / t ^ 4 := by
        intro b; rw [hP, hDD, ← hsq, hγi]; simp only [inner_zero_left, if_true, zero_add]; ring
      simp only [this, ← Finset.sum_div, Finset.sum_add_distrib]; simp
    have s2 : trace ((VV (Function.update g i x) * (VV (Function.update g i x))ᵀ)⁻¹) =
        ∑ b, ‖γ b‖ ^ 2 + (1 + ∑ b, (inner ℝ (γ b) (x : EE d) : ℝ) ^ 2) / t ^ 2 := by
      have : ∀ b, (VV (Function.update g i x) * (VV (Function.update g i x))ᵀ)⁻¹ b b =
          ‖γ b‖ ^ 2 + ((if b = i then 1 else 0) + (inner ℝ (γ b) (x : EE d) : ℝ) ^ 2) / t ^ 2 := by
        intro b; rw [hP, hDD, ← hsq, real_inner_self_eq_norm_sq]; ring
      simp only [trace, Matrix.diag_apply, this, ← Finset.sum_div, Finset.sum_add_distrib]; simp
    have s3 : (VV (Function.update g i x) * (VV (Function.update g i x))ᵀ)⁻¹ i i = 1 / t ^ 2 := by
      rw [hP, hDD, hγi]; simp; ring
    rw [s1, s2, s3] at hlt
    have hZ : 0 ≤ ∑ b, (inner ℝ (γ b) (x : EE d) : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ht4 : 0 < t ^ 4 := by positivity
    have := mul_lt_mul_of_pos_right hlt ht4
    have e1 : C * ((1 + ∑ b, (inner ℝ (γ b) (x : EE d) : ℝ) ^ 2) / t ^ 4) * t ^ 4 = C * (1 + ∑ b, (inner ℝ (γ b) (x : EE d) : ℝ) ^ 2) := by field_simp
    have e2 : (∑ b, ‖γ b‖ ^ 2 + (1 + ∑ b, (inner ℝ (γ b) (x : EE d) : ℝ) ^ 2) / t ^ 2) * (1 / t ^ 2) * t ^ 4 =
        (∑ b, ‖γ b‖ ^ 2) * t ^ 2 + (1 + ∑ b, (inner ℝ (γ b) (x : EE d) : ℝ) ^ 2) := by field_simp
    rw [e1, e2] at this
    nlinarith
  by_cases hW0 : 0 < ∑ b, ‖γ b‖ ^ 2
  swap
  · have hz : ∑ b, ‖γ b‖ ^ 2 = 0 := le_antisymm (not_lt.1 hW0) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have : {x | Function.update g i x ∈ badTr i C} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      have := main x hx
      rw [hz, zero_mul] at this
      have hZ : 0 ≤ ∑ b, (inner ℝ (γ b) (x : EE d) : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    rw [this]; simp
  refine (sph_le _ (measurable_update g (badTr_meas i C)) ({x | K ≤ |inner ℝ n x|} ∪ {x | ∑ b, (inner ℝ (γ b) x : ℝ) ^ 2 ≤ η ^ 2 * ∑ b, ‖γ b‖ ^ 2}) ?_).trans
    ((measure_union_le _ _).trans (add_le_add (large n hn1 K hK) (weighted γ η hη hW0)))
  intro y hy hyS
  have := main (nrm y) hyS
  rw [nrm_coe hy] at this
  simp only [real_inner_smul_right, mul_pow, ← Finset.mul_sum] at this
  have hy' : 0 < (‖y‖⁻¹) ^ 2 := by have := norm_pos_iff.2 hy; positivity
  have h2 : (C - 1) * ∑ b, (inner ℝ (γ b) y : ℝ) ^ 2 < (∑ b, ‖γ b‖ ^ 2) * (inner ℝ n y : ℝ) ^ 2 := by
    refine lt_of_mul_lt_mul_left ?_ hy'.le
    linarith
  by_cases hk : K ≤ |inner ℝ n y|
  · left; exact hk
  · right
    show ∑ b, (inner ℝ (γ b) y : ℝ) ^ 2 ≤ η ^ 2 * ∑ b, ‖γ b‖ ^ 2
    have h3 : (inner ℝ n y : ℝ) ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (not_le.1 hk).le 2
    have h4 := mul_le_mul_of_nonneg_left (h3.trans hCK) hW0.le
    have : (C - 1) * ∑ b, (inner ℝ (γ b) y : ℝ) ^ 2 ≤ (C - 1) * (η ^ 2 * ∑ b, ‖γ b‖ ^ 2) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)

lemma badTr_prob {d : ℕ} [NeZero d] (i : Fin d) (C K η : ℝ) (hC : 1 < C) (hK : 0 < K) (hη : 0 ≤ η) (hCK : K ^ 2 ≤ η ^ 2 * (C - 1)) :
    law d (badTr i C) ≤ ENNReal.ofReal (1 / K ^ 2) + ENNReal.ofReal (8 * η) :=
  fib _ _ (badTr_meas i C) i _ (badTr_fib i C K η hC hK hη hCK)

/-- the quadratic form of the rows other than `i` -/
noncomputable def SS {d : ℕ} (i : Fin d) (v : Fin d → UnitSphere d) (w : EE d) : ℝ :=
  ∑ b, if b = i then 0 else (inner ℝ (v b : EE d) w : ℝ) ^ 2

lemma SS_cont {d : ℕ} (i : Fin d) : Continuous fun p : (Fin d → UnitSphere d) × EE d => SS i p.1 p.2 := by
  unfold SS
  refine continuous_finsetSum _ fun b _ => ?_
  by_cases h : b = i
  · simp [h, continuous_const]
  · simp only [h, if_false]; fun_prop

lemma SS_cont' {d : ℕ} (i : Fin d) {X : Type*} [TopologicalSpace X] {F : X → (Fin d → UnitSphere d)} {G : X → EE d}
    (hF : Continuous F) (hG : Continuous G) : Continuous fun x => SS i (F x) (G x) := by
  unfold SS
  refine continuous_finsetSum _ fun b _ => ?_
  by_cases h : b = i
  · simp only [h, if_true]; exact continuous_const
  · simp only [h, if_false]
    exact ((continuous_subtype_val.comp ((continuous_apply b).comp hF)).inner hG).pow 2

def gapCond {d : ℕ} (i : Fin d) (ε : ℝ) : Set ((Fin d → UnitSphere d) × (UnitSphere d × UnitSphere d)) :=
  {p | (∀ b, b ≠ i → inner ℝ (p.1 b : EE d) (p.2.1 : EE d) = (0:ℝ)) ∧ inner ℝ (p.2.1 : EE d) (p.2.2 : EE d) = (0:ℝ) ∧
    (∀ w : EE d, SS i p.1 (p.2.2 : EE d) * ‖w - (inner ℝ (p.2.1 : EE d) w : ℝ) • (p.2.1 : EE d)‖ ^ 2 ≤
      SS i p.1 (w - (inner ℝ (p.2.1 : EE d) w : ℝ) • (p.2.1 : EE d))) ∧
    ε ^ 2 * (inner ℝ (p.2.1 : EE d) (p.1 i : EE d) : ℝ) ^ 2 ≤ (inner ℝ (p.2.2 : EE d) (p.1 i : EE d) : ℝ) ^ 2}

set_option maxHeartbeats 1000000 in
lemma gapCond_closed {d : ℕ} (i : Fin d) (ε : ℝ) : IsClosed (gapCond i ε) := by
  unfold gapCond
  simp only [Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const
  · refine isClosed_iInter fun w => ?_
    have h1 : Continuous fun p : (Fin d → UnitSphere d) × (UnitSphere d × UnitSphere d) => (p.2.2 : EE d) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    have h3 : Continuous fun p : (Fin d → UnitSphere d) × (UnitSphere d × UnitSphere d) => (p.2.1 : EE d) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have h4 : Continuous fun p : (Fin d → UnitSphere d) × (UnitSphere d × UnitSphere d) =>
        w - (inner ℝ (p.2.1 : EE d) w : ℝ) • (p.2.1 : EE d) := by
      have h7 : Continuous fun p : (Fin d → UnitSphere d) × (UnitSphere d × UnitSphere d) => (inner ℝ (p.2.1 : EE d) w : ℝ) :=
        Continuous.inner (𝕜 := ℝ) h3 continuous_const
      exact continuous_const.sub (Continuous.smul h7 h3)
    have h2 : Continuous fun p : (Fin d → UnitSphere d) × (UnitSphere d × UnitSphere d) => SS i p.1 (p.2.2 : EE d) :=
      SS_cont' i continuous_fst h1
    have h5 : Continuous fun p : (Fin d → UnitSphere d) × (UnitSphere d × UnitSphere d) =>
        SS i p.1 (w - (inner ℝ (p.2.1 : EE d) w : ℝ) • (p.2.1 : EE d)) := SS_cont' i continuous_fst h4
    have h6 := h2.mul (h4.norm.pow 2)
    exact isClosed_le h6 h5
  · have h1 : Continuous fun p : (Fin d → UnitSphere d) × (UnitSphere d × UnitSphere d) => (p.1 i : EE d) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
    have h2 : Continuous fun p : (Fin d → UnitSphere d) × (UnitSphere d × UnitSphere d) => (p.2.1 : EE d) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have h3 : Continuous fun p : (Fin d → UnitSphere d) × (UnitSphere d × UnitSphere d) => (p.2.2 : EE d) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    exact isClosed_le (continuous_const.mul ((h2.inner h1).pow 2)) ((h3.inner h1).pow 2)

def gapSet {d : ℕ} (i : Fin d) (ε : ℝ) : Set (Fin d → UnitSphere d) := Prod.fst '' gapCond i ε

lemma gapSet_closed {d : ℕ} (i : Fin d) (ε : ℝ) : IsClosed (gapSet i ε) :=
  isClosedMap_fst_of_compactSpace _ (gapCond_closed i ε)

set_option maxHeartbeats 1000000 in
lemma gap_fib {d : ℕ} [NeZero d] (hd : 2 ≤ d) (i : Fin d) (ε K : ℝ) (hε : 0 ≤ ε) (hK : 0 < K) (g : Fin d → UnitSphere d) :
    uniformSphere d {x | Function.update g i x ∈ (gapSet i ε)ᶜ} ≤ ENNReal.ofReal (1 / K ^ 2) + ENNReal.ofReal (2 * (ε * K)) := by
  have hfr : Module.finrank ℝ (EE d) = d := by simp
  obtain ⟨n, hn, hng⟩ : ∃ n : EE d, ‖n‖ = 1 ∧ ∀ b, b ≠ i → inner ℝ (g b : EE d) n = (0:ℝ) := by
    set L : EE d →ₗ[ℝ] ({b // b ≠ i} → ℝ) := LinearMap.pi fun b => (innerSL ℝ (g b.1 : EE d)).toLinearMap with hL
    have : LinearMap.ker L ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [hfr, Module.finrank_fintype_fun_eq_card]
      simp [Fintype.card_subtype_compl]
      omega
    obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    refine ⟨‖m‖⁻¹ • m, by simp [norm_smul, hm0], fun b hb => ?_⟩
    have := congrFun (LinearMap.mem_ker.1 hm) ⟨b, hb⟩
    rw [real_inner_smul_right]
    have h2 : inner ℝ (g b : EE d) m = (0:ℝ) := this
    rw [h2, mul_zero]
  set Kc : Set (EE d) := Metric.sphere 0 1 ∩ {w | inner ℝ n w = (0:ℝ)} with hKc
  have hcomp : IsCompact Kc := (isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hne : Kc.Nonempty := by
    have : LinearMap.ker (innerSL ℝ n).toLinearMap ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [hfr]; simp; omega
    obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    refine ⟨‖m‖⁻¹ • m, by simp [norm_smul, hm0], ?_⟩
    have h2 : inner ℝ n m = (0:ℝ) := LinearMap.mem_ker.1 hm
    show inner ℝ n (‖m‖⁻¹ • m) = (0:ℝ)
    rw [real_inner_smul_right, h2, mul_zero]
  obtain ⟨e, he, hmin⟩ := hcomp.exists_isMinOn hne ((SS_cont i).comp (by fun_prop : Continuous fun w : EE d => (g, w))).continuousOn
  have he1 : ‖e‖ = 1 := by simpa using he.1
  have hne' : inner ℝ n e = (0:ℝ) := he.2
  have hSS : ∀ x w, SS i (Function.update g i x) w = SS i g w := by
    intro x w; unfold SS
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : b = i <;> simp [h]
  have hnn : inner ℝ n n = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hs : ∀ (c : ℝ) w, SS i g (c • w) = c ^ 2 * SS i g w := by
    intro c w; unfold SS; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : b = i
    · simp [h]
    · simp [h, real_inner_smul_right, mul_pow]
  have hq : ∀ w, inner ℝ n w = (0:ℝ) → SS i g e * ‖w‖ ^ 2 ≤ SS i g w := by
    intro w hw
    by_cases h : w = 0
    · subst h; simp [SS]
    have := hmin (show ‖w‖⁻¹ • w ∈ Kc from ⟨by simp [norm_smul, h], by
      show inner ℝ n (‖w‖⁻¹ • w) = (0:ℝ)
      rw [real_inner_smul_right, hw, mul_zero]⟩)
    simp only [Set.mem_setOf_eq, Function.comp_apply, hs] at this
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 h
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at this
    exact this
  refine (sph_le _ (measurable_update g (gapSet_closed i ε).measurableSet.compl) ({x | K ≤ |inner ℝ n x|} ∪ {x | |inner ℝ e x| ≤ ε * K}) ?_).trans
    ((measure_union_le _ _).trans (add_le_add (large n hn K hK) (small_ball e he1 _ (by positivity))))
  intro y hy hyS
  by_contra hcon
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hcon
  apply hyS
  show Function.update g i (nrm y) ∈ gapSet i ε
  have hval : (Function.update g i (nrm y) i : EE d) = ‖y‖⁻¹ • y := by rw [Function.update_self, nrm_coe hy]
  have hoth : ∀ b, b ≠ i → (Function.update g i (nrm y) b : EE d) = g b := fun b hb => by rw [Function.update_of_ne hb]
  have hS2 := hSS (nrm y)
  revert hval hoth hS2
  generalize Function.update g i (nrm y) = u
  intro hval hoth hS2
  refine ⟨(u, (⟨n, by simp [hn]⟩, ⟨e, by simp [he1]⟩)), ⟨?_, hne', ?_, ?_⟩, rfl⟩
  · intro b hb
    show inner ℝ (u b : EE d) n = (0:ℝ)
    rw [hoth b hb]; exact hng b hb
  · intro w
    show SS i u e * ‖w - (inner ℝ n w : ℝ) • n‖ ^ 2 ≤ SS i u (w - (inner ℝ n w : ℝ) • n)
    rw [hS2, hS2]
    apply hq
    rw [inner_sub_right, real_inner_smul_right, hnn]; ring
  · show ε ^ 2 * (inner ℝ n (u i : EE d) : ℝ) ^ 2 ≤ (inner ℝ e (u i : EE d) : ℝ) ^ 2
    rw [hval, real_inner_smul_right, real_inner_smul_right, mul_pow, mul_pow]
    have h1 : ε * |inner ℝ n y| ≤ |inner ℝ e y| := (mul_le_mul_of_nonneg_left hcon.1.le hε).trans hcon.2.le
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, sq_abs, sq_abs] at h2
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖y‖⁻¹)
    nlinarith

lemma gap_prob {d : ℕ} [NeZero d] (hd : 2 ≤ d) (i : Fin d) (ε K : ℝ) (hε : 0 ≤ ε) (hK : 0 < K) :
    law d (gapSet i ε)ᶜ ≤ ENNReal.ofReal (1 / K ^ 2) + ENNReal.ofReal (2 * (ε * K)) :=
  fib _ _ (gapSet_closed i ε).measurableSet.compl i _ (gap_fib hd i ε K hε hK)

/-- Gram matrix of the first `k` vectors -/
noncomputable def GG {d : ℕ} (k : ℕ) (hk : k ≤ d) (v : Fin d → UnitSphere d) : Matrix (Fin k) (Fin k) ℝ :=
  fun a b => inner ℝ (v (Fin.castLE hk a) : EE d) (v (Fin.castLE hk b) : EE d)

lemma GG_quad {d : ℕ} (k : ℕ) (hk : k ≤ d) (v : Fin d → UnitSphere d) (c : Fin k → ℝ) (h : GG k hk v *ᵥ c = 0) :
    ∑ a, c a • (v (Fin.castLE hk a) : EE d) = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ), sum_inner]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h1 : ∑ b, inner ℝ (v (Fin.castLE hk a) : EE d) (v (Fin.castLE hk b) : EE d) * c b = (0:ℝ) := congrFun h a
  rw [real_inner_smul_left, inner_sum]
  simp only [real_inner_smul_right]
  rw [show ∑ b, c b * inner ℝ (v (Fin.castLE hk a) : EE d) (v (Fin.castLE hk b) : EE d) = (0:ℝ) by
    rw [← h1]; exact Finset.sum_congr rfl fun b _ => mul_comm _ _, mul_zero]

lemma GG_cont {d : ℕ} (k : ℕ) (hk : k ≤ d) : Continuous fun v : Fin d → UnitSphere d => (GG k hk v).det := by
  apply Continuous.matrix_det
  refine continuous_pi fun a => continuous_pi fun b => ?_
  unfold GG; fun_prop

lemma GG_null {d : ℕ} [NeZero d] : ∀ (k : ℕ) (hk : k ≤ d), law d {v | (GG k hk v).det = 0} = 0 := by
  intro k
  induction k with
  | zero => intro hk; simp
  | succ k ih =>
    intro hk
    have hk' : k ≤ d := by omega
    set i : Fin d := ⟨k, by omega⟩ with hi
    have hm : MeasurableSet {v : Fin d → UnitSphere d | (GG k hk' v).det ≠ 0 ∧ (GG (k+1) hk v).det = 0} :=
      ((GG_cont k hk').measurable (measurableSet_singleton 0)).compl.inter ((GG_cont (k+1) hk).measurable (measurableSet_singleton 0))
    have key : law d {v | (GG k hk' v).det ≠ 0 ∧ (GG (k+1) hk v).det = 0} ≤ 0 := by
      refine fib _ _ hm i 0 fun g => ?_
      obtain ⟨n, hn, hng⟩ : ∃ n : EE d, ‖n‖ = 1 ∧ ∀ a : Fin k, inner ℝ (g (Fin.castLE hk' a) : EE d) n = (0:ℝ) := by
        set L : EE d →ₗ[ℝ] (Fin k → ℝ) := LinearMap.pi fun b => (innerSL ℝ (g (Fin.castLE hk' b) : EE d)).toLinearMap with hL
        have : LinearMap.ker L ≠ ⊥ := by
          apply LinearMap.ker_ne_bot_of_finrank_lt
          simp; omega
        obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
        refine ⟨‖m‖⁻¹ • m, by simp [norm_smul, hm0], fun b => ?_⟩
        have h2 : inner ℝ (g (Fin.castLE hk' b) : EE d) m = (0:ℝ) := congrFun (LinearMap.mem_ker.1 hm) b
        rw [real_inner_smul_right, h2, mul_zero]
      refine (sph_le _ (measurable_update g hm) {x | |inner ℝ n x| ≤ 0} ?_).trans ((small_ball n hn 0 le_rfl).trans (by simp))
      intro y hy hyS
      have hyS : (GG k hk' (Function.update g i (nrm y))).det ≠ 0 ∧ (GG (k+1) hk (Function.update g i (nrm y))).det = 0 := hyS
      have hval : (Function.update g i (nrm y) (Fin.castLE hk (Fin.last k)) : EE d) = ‖y‖⁻¹ • y := by
        rw [show Fin.castLE hk (Fin.last k) = i from rfl, Function.update_self, nrm_coe hy]
      have hoth : ∀ a : Fin k, (Function.update g i (nrm y) (Fin.castLE hk a.castSucc) : EE d) = g (Fin.castLE hk' a) := fun a => by
        rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [hi] at this; omega)]; rfl
      revert hyS hval hoth
      generalize Function.update g i (nrm y) = u
      intro hyS hval hoth
      obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hyS.2
      have h1 := GG_quad (k+1) hk u c hc
      rw [Fin.sum_univ_castSucc, hval] at h1
      have h2 := congrArg (fun z => inner ℝ n z) h1
      simp only [inner_add_right, inner_sum, real_inner_smul_right, hoth, real_inner_comm n, inner_zero_right] at h2
      have h3 : ∑ a : Fin k, c a.castSucc * inner ℝ n (g (Fin.castLE hk' a) : EE d) = (0:ℝ) :=
        Finset.sum_eq_zero fun a _ => by rw [real_inner_comm, hng a, mul_zero]
      have hcl : c (Fin.last k) ≠ 0 := by
        intro h0
        apply hyS.1
        apply Matrix.exists_mulVec_eq_zero_iff.1
        refine ⟨fun a => c a.castSucc, fun h => hc0 ?_, ?_⟩
        · ext a; refine Fin.lastCases h0 (fun a => congrFun h a) a
        · ext a
          have := congrFun hc a.castSucc
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, h0, mul_zero, add_zero] at this
          exact this
      rw [h3, zero_add] at h2
      have h4 : inner ℝ n y = (0:ℝ) := by
        rcases mul_eq_zero.1 h2 with h | h
        · exact absurd h hcl
        · rcases mul_eq_zero.1 h with h | h
          · exact absurd h (inv_ne_zero (norm_ne_zero_iff.2 hy))
          · exact h
      show |inner ℝ n y| ≤ (0:ℝ)
      rw [h4, abs_zero]
    refine measure_mono_null (t := {v | (GG k hk' v).det = 0} ∪ {v | (GG k hk' v).det ≠ 0 ∧ (GG (k+1) hk v).det = 0}) ?_ ?_
    · intro v hv
      by_cases h : (GG k hk' v).det = 0
      · left; exact h
      · right; exact ⟨h, hv⟩
    · exact measure_union_null (ih hk') (le_antisymm key (zero_le))


/- Plan (draft steps 1-5) is carried out by the SKELETON below; see NOTES.md. -/

/-! ## SKELETON (new lemmas, sorried; see NOTES.md for the plan and the work groups) -/

/-- Gram matrix `M = V Vᵀ` of the vectors. -/
noncomputable def MM {d : ℕ} (v : Fin d → UnitSphere d) : Matrix (Fin d) (Fin d) ℝ := VV v * (VV v)ᵀ
/-- `P = M⁻¹` (Mathlib junk value `0` when singular); `badTr` is stated with exactly this matrix. -/
noncomputable def PP {d : ℕ} (v : Fin d → UnitSphere d) : Matrix (Fin d) (Fin d) ℝ := (MM v)⁻¹
/-- strictly lower triangular part `T` of `M`, so `M = 1 + T + Tᵀ`. -/
noncomputable def TT {d : ℕ} (v : Fin d → UnitSphere d) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b => if b < a then MM v a b else 0
/-- `H = V⁻¹ V⁻ᵀ = (Vᵀ V)⁻¹`. -/
noncomputable def Hm {d : ℕ} (v : Fin d → UnitSphere d) : Matrix (Fin d) (Fin d) ℝ := (VV v)⁻¹ * ((VV v)⁻¹)ᵀ
/-- `J = V⁻¹ (T - Tᵀ) V⁻ᵀ`. -/
noncomputable def Jm {d : ℕ} (v : Fin d → UnitSphere d) : Matrix (Fin d) (Fin d) ℝ :=
  (VV v)⁻¹ * (TT v - (TT v)ᵀ) * ((VV v)⁻¹)ᵀ
/-- `‖T Tᵀ‖_F²`. -/
noncomputable def frobT {d : ℕ} (v : Fin d → UnitSphere d) : ℝ := ∑ a, ∑ c, ((TT v * (TT v)ᵀ) a c) ^ 2
/-- `‖J‖_F²`. -/
noncomputable def frobJ {d : ℕ} (v : Fin d → UnitSphere d) : ℝ := ∑ a, ∑ b, Jm v a b ^ 2
/-- the permutation-invariant bound of `av_frob`. -/
noncomputable def den {d : ℕ} (v : Fin d → UnitSphere d) : ℝ := ∑ a, ∑ b, MM v a b ^ 2 * PP v a a * PP v b b
/-- `Σ_a P_aa⁴`. -/
noncomputable def delocQ {d : ℕ} (v : Fin d → UnitSphere d) : ℝ := ∑ a, PP v a a ^ 4
/-- the failure event of `failProb d s`. -/
def failSet (d s : ℕ) : Set (Fin d → UnitSphere d) :=
  {v | Matrix.trace (matA v ^ s) < ∑ i, ∑ j, (matA v ^ s) i j ^ 2}

/-- Gaussian rows: matrix, inverse Gram matrix, joint law. -/
noncomputable def GM {d : ℕ} (g : Fin d → EE d) : Matrix (Fin d) (Fin d) ℝ := fun a k => g a k
noncomputable def PG {d : ℕ} (g : Fin d → EE d) : Matrix (Fin d) (Fin d) ℝ := (GM g * (GM g)ᵀ)⁻¹
noncomputable def gaussPi (d : ℕ) : Measure (Fin d → EE d) := Measure.pi fun _ => stdGaussian (EE d)

instance {d : ℕ} [NeZero d] : IsProbabilityMeasure (law d) := by
  unfold law; infer_instance

/-! ### Group A: algebra -/

namespace A

lemma MM_apply {d : ℕ} (v : Fin d → UnitSphere d) (a b : Fin d) :
    MM v a b = ∑ k, (v a : EE d) k * (v b : EE d) k := by
  simp [MM, VV, Matrix.mul_apply]

lemma MM_diag {d : ℕ} (v : Fin d → UnitSphere d) (a : Fin d) : MM v a a = 1 := by
  rw [MM_apply]
  have h1 : ‖(v a : EE d)‖ = 1 := by simp
  have h2 : inner ℝ (v a : EE d) (v a : EE d) = (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq, h1]; norm_num
  calc _ = inner ℝ (v a : EE d) (v a : EE d) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [sq]
    _ = 1 := h2

lemma MM_symm {d : ℕ} (v : Fin d → UnitSphere d) : (MM v)ᵀ = MM v := by
  simp [MM, Matrix.transpose_mul]

end A

lemma MM_basic {d : ℕ} (v : Fin d → UnitSphere d) :
    (MM v)ᵀ = MM v ∧ (∀ a, MM v a a = 1) ∧ MM v = 1 + TT v + (TT v)ᵀ := by
  refine ⟨A.MM_symm v, A.MM_diag v, ?_⟩
  ext a b
  have hs : MM v b a = MM v a b := by
    rw [← Matrix.transpose_apply (MM v) a b, A.MM_symm]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply, TT]
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.ne, not_lt.2 h.le, hs]
  · subst h; simp [A.MM_diag]
  · simp [h, h.ne', not_lt.2 h.le]

lemma HJ_symm {d : ℕ} (v : Fin d → UnitSphere d) : (Hm v)ᵀ = Hm v ∧ (Jm v)ᵀ = -Jm v := by
  constructor
  · simp [Hm, Matrix.transpose_mul]
  · simp only [Jm, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sub, Matrix.mul_assoc]
    rw [← neg_sub (TT v), Matrix.neg_mul, Matrix.mul_neg]

lemma cayley {d : ℕ} (v : Fin d → UnitSphere d) (hdet : (VV v).det ≠ 0) :
    matA v * (1 + Hm v + Jm v) = Hm v + Jm v - 1 ∧ (1 + Hm v + Jm v) * matA v = Hm v + Jm v - 1 := by
  obtain ⟨Y, hY1, hY2⟩ := prodform (d := d) d (fun a k => (v a : EE d) k)
  set V := VV v with hVdef
  set T := TT v with hTdef
  set Ym : Matrix (Fin d) (Fin d) ℝ := Matrix.of Y with hYm
  have hLY : (1 + T) * Ym = V := by
    ext i k
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply, show V i k = (v i : EE d) k from rfl, ← hY1 i k]
    congr 1
    try refine Finset.sum_congr rfl fun j _ => ?_
    try simp only [hTdef, TT, hYm, Matrix.of_apply, A.MM_apply, dotProduct]
  have hA : matA v = 1 - Vᵀ * Ym := by
    ext i k
    rw [Matrix.sub_apply, Matrix.mul_apply]
    simp only [hVdef, VV, Matrix.transpose_apply, hYm, Matrix.of_apply]
    rw [← hY2 i k]
    rfl
  have hu : IsUnit V.det := isUnit_iff_ne_zero.2 hdet
  set W := V⁻¹ with hW
  have hVW : V * W = 1 := Matrix.mul_nonsing_inv V hu
  have hWV : W * V = 1 := Matrix.nonsing_inv_mul V hu
  have hWtVt : Wᵀ * Vᵀ = 1 := by rw [← Matrix.transpose_mul, hVW, Matrix.transpose_one]
  have hVtWt : Vᵀ * Wᵀ = 1 := by rw [← Matrix.transpose_mul, hWV, Matrix.transpose_one]
  have hYWL : (Ym * W) * (1 + T) = 1 := by
    apply mul_eq_one_comm.1
    rw [← Matrix.mul_assoc, hLY, hVW]
  have hM : V * Vᵀ = 1 + T + Tᵀ := (MM_basic v).2.2
  have hH : Hm v = W * Wᵀ := rfl
  have hJ : Jm v = W * T * Wᵀ - W * Tᵀ * Wᵀ := by
    show W * (T - Tᵀ) * Wᵀ = _
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have h1 : W * (1 + T) * Wᵀ + W * Tᵀ * Wᵀ = 1 := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← hM, ← Matrix.mul_assoc, hWV, Matrix.one_mul, hVtWt]
  have hX : W * (1 + T) * Wᵀ = W * Wᵀ + W * T * Wᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  have hAX : (1 - Vᵀ * Ym) * (W * (1 + T) * Wᵀ) = W * (1 + T) * Wᵀ - 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    congr 1
    calc Vᵀ * Ym * (W * (1 + T) * Wᵀ) = Vᵀ * ((Ym * W) * (1 + T)) * Wᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hYWL, Matrix.mul_one, hVtWt]
  have hXA : (W * (1 + T) * Wᵀ) * (1 - Vᵀ * Ym) = W * (1 + T) * Wᵀ - 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    congr 1
    calc W * (1 + T) * Wᵀ * (Vᵀ * Ym) = W * (((1 + T) * ((Wᵀ * Vᵀ) * Ym))) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWtVt, Matrix.one_mul, hLY, hWV]
  rw [hA, hH, hJ]
  clear_value W V T Ym
  generalize W * (1 + T) * Wᵀ = X at h1 hX hAX hXA
  generalize W * Wᵀ = I1 at hX ⊢
  generalize W * T * Wᵀ = B at hX ⊢
  generalize W * Tᵀ * Wᵀ = Z at h1 ⊢
  generalize 1 - Vᵀ * Ym = A at hAX hXA ⊢
  have hs : 1 + I1 + (B - Z) = X + X := by
    rw [← h1, hX]; abel
  have hd : I1 + (B - Z) - 1 = (X - 1) + (X - 1) := by
    rw [← h1, hX]; abel
  rw [hs, hd, Matrix.mul_add, Matrix.add_mul, hAX, hXA]
  exact ⟨rfl, rfl⟩

/-! ### Group B: spectral gap -/

namespace B

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma eigdec (A : Matrix n n ℝ) (hA : Aᵀ = A) : ∃ (U : Matrix n n ℝ) (μ : n → ℝ),
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A * U = U * diagonal μ := by
  have hH : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA
  refine ⟨(hH.eigenvectorUnitary : Matrix n n ℝ), hH.eigenvalues, ?_, ?_, ?_⟩
  · have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  · have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  · ext i j
    have := congrFun (hH.mulVec_eigenvectorBasis j) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [mul_apply, diagonal, of_apply, IsHermitian.eigenvectorUnitary_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [this, mul_comm]

/-- orthonormal eigenvector columns -/
lemma eigcols (A : Matrix n n ℝ) (hA : Aᵀ = A) : ∃ (u : n → n → ℝ) (μ : n → ℝ),
    (∀ k l, u k ⬝ᵥ u l = if k = l then 1 else 0) ∧ (∀ k, A *ᵥ u k = μ k • u k) ∧
    (∀ x, x = ∑ k, (u k ⬝ᵥ x) • u k) ∧ (∀ c : ℝ, (c • (1 : Matrix n n ℝ) - A).det = ∏ k, (c - μ k)) := by
  obtain ⟨U, μ, h1, h2, h3⟩ := eigdec A hA
  refine ⟨fun k i => U i k, μ, ?_, ?_, ?_, ?_⟩
  · intro k l
    have := congrFun (congrFun h1 k) l
    simpa [mul_apply, one_apply, dotProduct] using this
  · intro k
    ext i
    have := congrFun (congrFun h3 i) k
    simpa [mul_apply, mulVec, dotProduct, diagonal, mul_comm] using this
  · intro x
    ext i
    have := congrFun (congrFun h2 i) i
    have hx : x = U *ᵥ (Uᵀ *ᵥ x) := by rw [mulVec_mulVec, h2, one_mulVec]
    conv_lhs => rw [hx]
    simp only [mulVec, dotProduct, transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  · intro c
    have hD : Uᵀ * (c • (1 : Matrix n n ℝ) - A) * U = diagonal (fun k => c - μ k) := by
      rw [mul_sub, sub_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, h1, mul_assoc, h3, ← mul_assoc, h1, one_mul]
      ext i j
      simp [diagonal, one_apply]
      split_ifs <;> simp
    have hdet := congrArg det hD
    rw [det_mul, det_mul, det_diagonal] at hdet
    have hu : Uᵀ.det * U.det = 1 := by rw [← det_mul, h1, det_one]
    rw [← hdet]
    calc (c • (1 : Matrix n n ℝ) - A).det = (Uᵀ.det * U.det) * (c • (1 : Matrix n n ℝ) - A).det := by rw [hu, one_mul]
      _ = _ := by ring

lemma quad_eig (B : Matrix n n ℝ) (u : n → n → ℝ) (μ : n → ℝ) (hB : ∀ k, B *ᵥ u k = μ k • u k)
    (hrec : ∀ x, x = ∑ k, (u k ⬝ᵥ x) • u k) (x : n → ℝ) :
    x ⬝ᵥ B *ᵥ x = ∑ k, μ k * (u k ⬝ᵥ x) ^ 2 := by
  nth_rewrite 2 [hrec x]
  simp only [mulVec_sum, mulVec_smul, hB, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dotProduct_comm x (u k)]; ring

lemma norm_eig (u : n → n → ℝ) (hrec : ∀ x, x = ∑ k, (u k ⬝ᵥ x) • u k) (x : n → ℝ) :
    x ⬝ᵥ x = ∑ k, (u k ⬝ᵥ x) ^ 2 := by
  have := quad_eig 1 u (fun _ => 1) (fun k => by simp) hrec x
  simpa using this


lemma inner_dp {d : ℕ} (x y : EE d) : inner ℝ x y = (⇑x : Fin d → ℝ) ⬝ᵥ ⇑y := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

lemma VV_mulVec {d : ℕ} (v : Fin d → UnitSphere d) (w : Fin d → ℝ) (b : Fin d) :
    (VV v *ᵥ w) b = inner ℝ (v b : EE d) (WithLp.toLp 2 w) := by
  rw [inner_dp]; rfl

lemma quadV {d : ℕ} (v : Fin d → UnitSphere d) (w : Fin d → ℝ) :
    w ⬝ᵥ (((VV v)ᵀ * VV v) *ᵥ w) = ∑ b, (inner ℝ (v b : EE d) (WithLp.toLp 2 w) : ℝ) ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]
  exact Finset.sum_congr rfl fun b _ => by rw [VV_mulVec, sq]

lemma SS_split {d : ℕ} (i : Fin d) (v : Fin d → UnitSphere d) (W : EE d) :
    ∑ b, (inner ℝ (v b : EE d) W : ℝ) ^ 2 = SS i v W + (inner ℝ (v i : EE d) W : ℝ) ^ 2 := by
  unfold SS
  calc ∑ b, (inner ℝ (v b : EE d) W : ℝ) ^ 2
      = ∑ b, ((if b = i then 0 else (inner ℝ (v b : EE d) W : ℝ) ^ 2) +
          (if i = b then (inner ℝ (v b : EE d) W : ℝ) ^ 2 else 0)) :=
        Finset.sum_congr rfl fun b _ => by
          by_cases h : b = i
          · subst h; simp
          · simp [h, Ne.symm h]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq]; simp

end B

lemma gap_quad {d : ℕ} (v : Fin d → UnitSphere d) (i : Fin d) (ε : ℝ) (hdet : (VV v).det ≠ 0)
    (hv : v ∈ gapSet i ε) :
    ∃ (nv z : Fin d → ℝ) (s : ℝ), nv ⬝ᵥ nv = 1 ∧
      (∀ w, nv ⬝ᵥ w = 0 → s * (w ⬝ᵥ w) ≤ w ⬝ᵥ (((VV v)ᵀ * VV v) *ᵥ w)) ∧ z ≠ 0 ∧
      (1 + ε ^ 2) * (z ⬝ᵥ (((VV v)ᵀ * VV v) *ᵥ z)) ≤ s * (z ⬝ᵥ z) := by
  obtain ⟨⟨v', n, m⟩, ⟨hnb, hnm, hmin, hε⟩, rfl⟩ := hv
  simp only at hnb hnm hmin hε ⊢
  have hnn : inner ℝ (n : EE d) (n : EE d) = (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq]; simp
  have hmm : inner ℝ (m : EE d) (m : EE d) = (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq]; simp
  have hmn : inner ℝ (m : EE d) (n : EE d) = (0:ℝ) := by rw [real_inner_comm]; exact hnm
  set a : ℝ := inner ℝ (m : EE d) (v' i : EE d)
  set b : ℝ := inner ℝ (n : EE d) (v' i : EE d)
  set Z : EE d := a • (n : EE d) - b • (m : EE d) with hZ
  have hS0 : 0 ≤ SS i v' (m : EE d) := Finset.sum_nonneg fun b _ => by split_ifs <;> positivity
  refine ⟨⇑(n : EE d), ⇑Z, SS i v' (m : EE d), ?_, ?_, ?_, ?_⟩
  · rw [← B.inner_dp]; exact hnn
  · intro w hw
    have hW : inner ℝ (n : EE d) (WithLp.toLp 2 w) = (0:ℝ) := by rw [B.inner_dp]; exact hw
    have h1 := hmin (WithLp.toLp 2 w)
    rw [hW, zero_smul, sub_zero] at h1
    have h2 : w ⬝ᵥ w = ‖(WithLp.toLp 2 w : EE d)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, B.inner_dp]
    rw [h2, B.quadV, B.SS_split i]
    nlinarith [sq_nonneg (inner ℝ (v' i : EE d) (WithLp.toLp 2 w) : ℝ)]
  · intro hz
    have hZ0 : Z = 0 := by
      have : WithLp.toLp 2 (⇑Z) = WithLp.toLp 2 (0 : Fin d → ℝ) := by rw [hz]
      simpa using this
    have hb : b = 0 := by
      have := congrArg (fun x => inner ℝ (m : EE d) x) hZ0
      simp only [hZ, inner_sub_right, real_inner_smul_right, hmn, hmm, inner_zero_right] at this
      linarith
    apply hdet
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨⇑(n : EE d), ?_, ?_⟩
    · intro h0
      have : inner ℝ (n : EE d) (n : EE d) = (0:ℝ) := by rw [B.inner_dp, h0, zero_dotProduct]
      rw [hnn] at this; exact one_ne_zero this
    · funext c
      rw [B.VV_mulVec, WithLp.toLp_ofLp]
      by_cases hc : c = i
      · subst hc; rw [real_inner_comm]; exact hb
      · exact hnb c hc
  · have hvi : inner ℝ (v' i : EE d) Z = (0:ℝ) := by
      simp only [hZ, inner_sub_right, real_inner_smul_right, a, b, real_inner_comm (v' i : EE d)]; ring
    have hSZ : SS i v' Z = b ^ 2 * SS i v' (m : EE d) := by
      unfold SS
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c = i
      · simp [hc]
      · simp only [hc, if_false, hZ, inner_sub_right, real_inner_smul_right, hnb c hc]; ring
    have hzz : (⇑Z : Fin d → ℝ) ⬝ᵥ ⇑Z = a ^ 2 + b ^ 2 := by
      rw [← B.inner_dp]
      simp only [hZ, inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left, hnn, hmm, hmn, hnm]
      ring
    rw [B.quadV, WithLp.toLp_ofLp, B.SS_split i, hvi, hSZ, hzz]
    have := hS0
    nlinarith [mul_le_mul_of_nonneg_left hε hS0]

lemma spec_abstract {n : Type*} [Fintype n] [DecidableEq n] (Q H : Matrix n n ℝ) (hQ : Qᵀ = Q)
    (hQH : Q * H = 1) (hpos : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ Q *ᵥ x) (ε s : ℝ) (nv z : n → ℝ)
    (hn : nv ⬝ᵥ nv = 1) (hs : ∀ w, nv ⬝ᵥ w = 0 → s * (w ⬝ᵥ w) ≤ w ⬝ᵥ Q *ᵥ w) (hz : z ≠ 0)
    (hzQ : (1 + ε ^ 2) * (z ⬝ᵥ Q *ᵥ z) ≤ s * (z ⬝ᵥ z)) :
    ∃ (f : n → ℝ) (h : ℝ), f ⬝ᵥ f = 1 ∧ H *ᵥ f = h • f ∧ 0 < h ∧
      (∀ x, x ⬝ᵥ H *ᵥ x ≤ h * (x ⬝ᵥ x)) ∧
      ∀ y, f ⬝ᵥ y = 0 → (1 + ε ^ 2) * (y ⬝ᵥ H *ᵥ y) ≤ h * (y ⬝ᵥ y) := by
  obtain ⟨u, μ, hort, heig, hrec, -⟩ := B.eigcols Q hQ
  have hne : Nonempty n := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    exact hz (funext fun i => (IsEmpty.false i).elim)
  have hnorm := B.norm_eig u hrec
  have hquad := B.quad_eig Q u μ heig hrec
  have huu : ∀ k, u k ⬝ᵥ u k = 1 := fun k => by simp [hort]
  have hμpos : ∀ k, 0 < μ k := by
    intro k
    have hk : u k ≠ 0 := by
      intro h0; have := huu k; rw [h0, zero_dotProduct] at this; exact zero_ne_one this
    have := hpos (u k) hk
    rwa [heig, dotProduct_smul, huu, smul_eq_mul, mul_one] at this
  have hHQ : H * Q = 1 := mul_eq_one_comm.1 hQH
  have hHeig : ∀ k, H *ᵥ u k = (μ k)⁻¹ • u k := by
    intro k
    have h1 : u k = H *ᵥ (Q *ᵥ u k) := by rw [mulVec_mulVec, hHQ, one_mulVec]
    rw [heig, mulVec_smul] at h1
    conv_rhs => rw [h1]
    rw [smul_smul, inv_mul_cancel₀ (hμpos k).ne', one_smul]
  have hquadH := B.quad_eig H u (fun k => (μ k)⁻¹) hHeig hrec
  obtain ⟨k1, -, hk1⟩ := Finset.exists_min_image Finset.univ μ Finset.univ_nonempty
  have hk1' : ∀ k, μ k1 ≤ μ k := fun k => hk1 k (Finset.mem_univ k)
  -- (1+ε²) μ k1 ≤ s
  have hzz : 0 < z ⬝ᵥ z := by
    rw [hnorm]
    by_contra hc
    push Not at hc
    have h0 : ∀ k, u k ⬝ᵥ z = 0 := fun k => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (u k ⬝ᵥ z))).1
        (le_antisymm hc (Finset.sum_nonneg fun k _ => sq_nonneg _)) k (Finset.mem_univ k)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    apply hz
    rw [hrec z]; simp [h0]
  have hs1 : (1 + ε ^ 2) * μ k1 ≤ s := by
    have h1 : μ k1 * (z ⬝ᵥ z) ≤ z ⬝ᵥ Q *ᵥ z := by
      rw [hquad, hnorm, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hk1' k) (sq_nonneg _)
    have h2 : (1 + ε ^ 2) * μ k1 * (z ⬝ᵥ z) ≤ s * (z ⬝ᵥ z) := by
      calc (1 + ε ^ 2) * μ k1 * (z ⬝ᵥ z) = (1 + ε ^ 2) * (μ k1 * (z ⬝ᵥ z)) := by ring
        _ ≤ (1 + ε ^ 2) * (z ⬝ᵥ Q *ᵥ z) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ _ := hzQ
    exact le_of_mul_le_mul_right h2 hzz
  -- s ≤ μ k for k ≠ k1
  have hs2 : ∀ k, k ≠ k1 → s ≤ μ k := by
    intro k hk
    set a := nv ⬝ᵥ u k
    set b := nv ⬝ᵥ u k1
    have o1 : u k1 ⬝ᵥ u k = 0 := by simp [hort, Ne.symm hk]
    have o2 : u k ⬝ᵥ u k1 = 0 := by simp [hort, hk]
    by_cases hab : a ^ 2 + b ^ 2 = 0
    · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have := hs (u k) ha
      rw [heig, dotProduct_smul, huu, smul_eq_mul] at this; linarith
    · set w := a • u k1 - b • u k
      have hw : nv ⬝ᵥ w = 0 := by
        simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
      have := hs w hw
      have e1 : w ⬝ᵥ w = a ^ 2 + b ^ 2 := by
        simp only [w, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, huu, o1, o2]; ring
      have e2 : w ⬝ᵥ Q *ᵥ w = a ^ 2 * μ k1 + b ^ 2 * μ k := by
        simp only [w, mulVec_sub, mulVec_smul, heig, smul_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
          smul_dotProduct, smul_eq_mul, huu, o1, o2]; ring
      rw [e1, e2] at this
      have hpos' : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
      have : s * (a ^ 2 + b ^ 2) ≤ μ k * (a ^ 2 + b ^ 2) := by nlinarith [hk1' k, sq_nonneg a]
      exact le_of_mul_le_mul_right this hpos'
  refine ⟨u k1, (μ k1)⁻¹, huu k1, hHeig k1, inv_pos.2 (hμpos k1), ?_, ?_⟩
  · intro x
    rw [hquadH, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact inv_anti₀ (hμpos k1) (hk1' k)
  · intro y hy
    rw [hquadH, hnorm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k = k1
    · subst hk; rw [hy]; simp
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 := hs2 k hk
      have h2 := hμpos k
      have h3 := hμpos k1
      rw [← div_eq_mul_inv, div_le_iff₀ h2, inv_mul_eq_div, le_div_iff₀ h3]
      linarith

lemma dets {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) (hH : Hᵀ = H) (f : n → ℝ)
    (hf : f ⬝ᵥ f = 1) (h θ : ℝ) (hHf : H *ᵥ f = h • f) (hh : 0 < h) (hθ : 0 < θ) (hθ1 : θ < 1 / 4)
    (hup : ∀ x, x ⬝ᵥ H *ᵥ x ≤ h * (x ⬝ᵥ x))
    (hgap : ∀ y, f ⬝ᵥ y = 0 → y ⬝ᵥ H *ᵥ y ≤ (1 - 4 * θ) * h * (y ⬝ᵥ y)) :
    (((1 - θ) * h) • (1 : Matrix n n ℝ) - H).det < 0 ∧ 0 < ((2 * h) • (1 : Matrix n n ℝ) - H).det := by
  obtain ⟨u, μ, hort, heig, hrec, hdet⟩ := B.eigcols H hH
  have huu : ∀ k, u k ⬝ᵥ u k = 1 := fun k => by simp [hort]
  have hμ : ∀ k, u k ⬝ᵥ H *ᵥ u k = μ k := fun k => by
    rw [heig, dotProduct_smul, huu, smul_eq_mul, mul_one]
  have hle : ∀ k, μ k ≤ h := fun k => by
    have := hup (u k); rwa [hμ, huu, mul_one] at this
  -- each eigenvalue is h or orthogonal to f
  have halt : ∀ k, f ⬝ᵥ u k ≠ 0 → μ k = h := by
    intro k hk
    have e1 : u k ⬝ᵥ H *ᵥ f = h * (f ⬝ᵥ u k) := by
      rw [hHf, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    have e2 : u k ⬝ᵥ H *ᵥ f = μ k * (f ⬝ᵥ u k) := by
      have hv : u k ᵥ* H = H *ᵥ u k := by rw [← vecMul_transpose, hH]
      rw [dotProduct_mulVec, hv, heig, smul_dotProduct, smul_eq_mul, dotProduct_comm]
    have := e1.symm.trans e2
    exact (mul_right_cancel₀ hk this).symm
  have hsmall : ∀ k, f ⬝ᵥ u k = 0 → μ k ≤ (1 - 4 * θ) * h := by
    intro k hk
    have := hgap (u k) hk
    rwa [hμ, huu, mul_one] at this
  obtain ⟨k0, hk0⟩ : ∃ k0, f ⬝ᵥ u k0 ≠ 0 := by
    by_contra hc
    push Not at hc
    have : f = 0 := by
      rw [hrec f]; simp [dotProduct_comm _ f, hc]
    rw [this, zero_dotProduct] at hf
    exact zero_ne_one hf
  have huniq : ∀ k, k ≠ k0 → f ⬝ᵥ u k = 0 := by
    intro k hk
    by_contra hfk
    set a := f ⬝ᵥ u k
    set b := f ⬝ᵥ u k0
    have o1 : u k0 ⬝ᵥ u k = 0 := by simp [hort, Ne.symm hk]
    have o2 : u k ⬝ᵥ u k0 = 0 := by simp [hort, hk]
    set w := a • u k0 - b • u k
    have hw : f ⬝ᵥ w = 0 := by
      simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    have := hgap w hw
    have e1 : w ⬝ᵥ w = a ^ 2 + b ^ 2 := by
      simp only [w, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, huu, o1, o2]; ring
    have e2 : w ⬝ᵥ H *ᵥ w = a ^ 2 * μ k0 + b ^ 2 * μ k := by
      simp only [w, mulVec_sub, mulVec_smul, heig, smul_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, huu, o1, o2]; ring
    rw [e1, e2, halt k0 hk0, halt k hfk] at this
    have : 0 < a ^ 2 := by positivity
    nlinarith [mul_pos (mul_pos hθ hh) this, sq_nonneg b]
  constructor
  · rw [hdet, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0), halt k0 hk0]
    have hp : 0 < ∏ k ∈ Finset.univ.erase k0, ((1 - θ) * h - μ k) := by
      refine Finset.prod_pos fun k hk => ?_
      have := hsmall k (huniq k (Finset.ne_of_mem_erase hk))
      nlinarith
    have : (1 - θ) * h - h < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos this hp
  · rw [hdet]
    refine Finset.prod_pos fun k _ => ?_
    linarith [hle k]

/-! ### Group C: deterministic norm bounds -/

namespace NormsC

lemma sumsq_trace {n : Type*} [Fintype n] (N : Matrix n n ℝ) :
    ∑ a, ∑ c, (N a c) ^ 2 = trace (N * Nᵀ) := by
  simp [trace, mul_apply, sq]

lemma frob_comm {n : Type*} [Fintype n] (B : Matrix n n ℝ) :
    ∑ a, ∑ c, ((Bᵀ * B) a c) ^ 2 = ∑ a, ∑ c, ((B * Bᵀ) a c) ^ 2 := by
  rw [sumsq_trace, sumsq_trace]
  simp only [transpose_mul, transpose_transpose]
  rw [Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma quad_gram {n : Type*} [Fintype n] (B : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (Bᵀ * B) *ᵥ x = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma bil_conj {n : Type*} [Fintype n] (B N : Matrix n n ℝ) (x y : n → ℝ) :
    x ⬝ᵥ (Bᵀ * N * B) *ᵥ y = (B *ᵥ x) ⬝ᵥ N *ᵥ (B *ᵥ y) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma mulVec_sq_le {n : Type*} [Fintype n] (N : Matrix n n ℝ) (x : n → ℝ) :
    (N *ᵥ x) ⬝ᵥ (N *ᵥ x) ≤ (∑ a, ∑ c, (N a c) ^ 2) * (x ⬝ᵥ x) := by
  show ∑ a, (N *ᵥ x) a * (N *ᵥ x) a ≤ _
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have := cs (fun c => N a c) x
  simpa [mulVec, dotProduct, sq] using this

lemma sumsq_nonneg {n : Type*} [Fintype n] (N : Matrix n n ℝ) : 0 ≤ ∑ a, ∑ c, (N a c) ^ 2 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma quad_le_frob {n : Type*} [Fintype n] (N : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ N *ᵥ x ≤ √(∑ a, ∑ c, (N a c) ^ 2) * (x ⬝ᵥ x) := by
  have hF := sumsq_nonneg N
  have h1 := cs x (N *ᵥ x)
  have h2 := mulVec_sq_le N x
  have hx := dp_nonneg x
  have h3 : (x ⬝ᵥ N *ᵥ x) ^ 2 ≤ (√(∑ a, ∑ c, (N a c) ^ 2) * (x ⬝ᵥ x)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hF]
    calc _ ≤ (x ⬝ᵥ x) * ((N *ᵥ x) ⬝ᵥ (N *ᵥ x)) := h1
      _ ≤ (x ⬝ᵥ x) * ((∑ a, ∑ c, (N a c) ^ 2) * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left h2 hx
      _ = _ := by ring
  exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq h3 (by positivity))

lemma frob_quad' {n : Type*} [Fintype n] (B : Matrix n n ℝ) (x : n → ℝ) :
    (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ √(∑ a, ∑ c, ((B * Bᵀ) a c) ^ 2) * (x ⬝ᵥ x) ∧
    (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) ≤ √(∑ a, ∑ c, ((B * Bᵀ) a c) ^ 2) * (x ⬝ᵥ x) := by
  constructor
  · rw [← quad_gram, ← frob_comm]; exact quad_le_frob _ _
  · rw [← quad_gram, transpose_transpose]; exact quad_le_frob _ _

lemma bil_frob {n : Type*} [Fintype n] (N : Matrix n n ℝ) (p q : n → ℝ) :
    |p ⬝ᵥ N *ᵥ q| ≤ √(∑ a, ∑ c, (N a c) ^ 2) * (√(p ⬝ᵥ p) * √(q ⬝ᵥ q)) := by
  have hF := sumsq_nonneg N
  have h1 := cs p (N *ᵥ q)
  have h2 := mulVec_sq_le N q
  have hp := dp_nonneg p
  have hq := dp_nonneg q
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hF, Real.sq_sqrt hp, Real.sq_sqrt hq]
  calc _ ≤ (p ⬝ᵥ p) * ((N *ᵥ q) ⬝ᵥ (N *ᵥ q)) := h1
    _ ≤ (p ⬝ᵥ p) * ((∑ a, ∑ c, (N a c) ^ 2) * (q ⬝ᵥ q)) := mul_le_mul_of_nonneg_left h2 hp
    _ = _ := by ring

lemma bil_bound {n : Type*} [Fintype n] (T : Matrix n n ℝ) (a b : n → ℝ) :
    |a ⬝ᵥ T *ᵥ b| ≤ √√(∑ x, ∑ y, ((T * Tᵀ) x y) ^ 2) * (√(a ⬝ᵥ a) * √(b ⬝ᵥ b)) := by
  have hF := sumsq_nonneg (T * Tᵀ)
  have h1 := cs a (T *ᵥ b)
  have h2 := (frob_quad' T b).1
  have ha := dp_nonneg a
  have hb := dp_nonneg b
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ha, Real.sq_sqrt hb]
  calc _ ≤ (a ⬝ᵥ a) * ((T *ᵥ b) ⬝ᵥ (T *ᵥ b)) := h1
    _ ≤ (a ⬝ᵥ a) * (√(∑ x, ∑ y, ((T * Tᵀ) x y) ^ 2) * (b ⬝ᵥ b)) := mul_le_mul_of_nonneg_left h2 ha
    _ = _ := by ring

lemma two_sqrt_mul_le (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) : 2 * (√A * √B) ≤ A + B := by
  nlinarith [sq_nonneg (√A - √B), Real.sq_sqrt hA, Real.sq_sqrt hB]

lemma transpose_dp {n : Type*} [Fintype n] (T : Matrix n n ℝ) (a b : n → ℝ) :
    a ⬝ᵥ Tᵀ *ᵥ b = b ⬝ᵥ T *ᵥ a := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

lemma H_quad {d : ℕ} (v : Fin d → UnitSphere d) (p : Fin d → ℝ) :
    p ⬝ᵥ Hm v *ᵥ p = (((VV v)⁻¹)ᵀ *ᵥ p) ⬝ᵥ (((VV v)⁻¹)ᵀ *ᵥ p) := by
  rw [← quad_gram, transpose_transpose]; rfl

lemma J_bil {d : ℕ} (v : Fin d → UnitSphere d) (p q : Fin d → ℝ) :
    p ⬝ᵥ Jm v *ᵥ q = (((VV v)⁻¹)ᵀ *ᵥ p) ⬝ᵥ (TT v - (TT v)ᵀ) *ᵥ (((VV v)⁻¹)ᵀ *ᵥ q) := by
  rw [← bil_conj, transpose_transpose]; rfl

lemma M_sq {d : ℕ} (v : Fin d → UnitSphere d) (a b : Fin d) :
    MM v a b ^ 2 = (if a = b then (1:ℝ) else 0) + TT v a b ^ 2 + TT v b a ^ 2 := by
  have hM := (MM_basic v).2.2
  have e : MM v a b = (1 : Matrix (Fin d) (Fin d) ℝ) a b + TT v a b + TT v b a := by
    rw [hM]; simp [Matrix.add_apply]
  rw [e]
  rcases lt_trichotomy a b with h | h | h
  · simp [TT, h, h.ne, not_lt.2 h.le]
  · subst h; simp [TT]
  · simp [TT, h, h.ne', not_lt.2 h.le]

lemma diag_le {n : Type*} [Fintype n] (N : Matrix n n ℝ) :
    ∑ a, (N a a) ^ 2 ≤ ∑ a, ∑ c, (N a c) ^ 2 :=
  Finset.sum_le_sum fun a _ => Finset.single_le_sum (f := fun c => (N a c) ^ 2)
    (fun c _ => sq_nonneg _) (Finset.mem_univ a)

lemma R_sq {d : ℕ} (v : Fin d → UnitSphere d) :
    ∑ a, (∑ b, MM v a b ^ 2) ^ 2 ≤ 3 * d + 6 * frobT v := by
  have hR : ∀ a, ∑ b, MM v a b ^ 2 = 1 + (TT v * (TT v)ᵀ) a a + ((TT v)ᵀ * TT v) a a := by
    intro a
    rw [Finset.sum_congr rfl fun b _ => M_sq v a b]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      mul_apply, transpose_apply, sq]
  have h1 := diag_le (TT v * (TT v)ᵀ)
  have h2 := diag_le ((TT v)ᵀ * TT v)
  rw [frob_comm] at h2
  have h3 : ∀ a, (∑ b, MM v a b ^ 2) ^ 2 ≤
      3 * (1 + ((TT v * (TT v)ᵀ) a a) ^ 2 + (((TT v)ᵀ * TT v) a a) ^ 2) := by
    intro a; rw [hR]
    nlinarith [sq_nonneg (1 - (TT v * (TT v)ᵀ) a a), sq_nonneg (1 - ((TT v)ᵀ * TT v) a a),
      sq_nonneg ((TT v * (TT v)ᵀ) a a - ((TT v)ᵀ * TT v) a a)]
  calc _ ≤ ∑ a, 3 * (1 + ((TT v * (TT v)ᵀ) a a) ^ 2 + (((TT v)ᵀ * TT v) a a) ^ 2) :=
        Finset.sum_le_sum fun a _ => h3 a
    _ = 3 * d + 3 * ∑ a, ((TT v * (TT v)ᵀ) a a) ^ 2 + 3 * ∑ a, (((TT v)ᵀ * TT v) a a) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp; ring
    _ ≤ 3 * d + 6 * frobT v := by unfold frobT; linarith

end NormsC

lemma frob_quad {n : Type*} [Fintype n] (B : Matrix n n ℝ) (x : n → ℝ) :
    (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ √(∑ a, ∑ c, ((B * Bᵀ) a c) ^ 2) * (x ⬝ᵥ x) ∧
    (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) ≤ √(∑ a, ∑ c, ((B * Bᵀ) a c) ^ 2) * (x ⬝ᵥ x) := by
  exact NormsC.frob_quad' B x

lemma hlow_lem {d : ℕ} (v : Fin d → UnitSphere d) (hdet : (VV v).det ≠ 0) :
    ∀ y, (1 / (1 + 2 * √√(frobT v))) * (y ⬝ᵥ y) ≤ y ⬝ᵥ Hm v *ᵥ y := by
  intro y
  have hu : IsUnit (VV v).det := isUnit_iff_ne_zero.2 hdet
  set W := ((VV v)⁻¹)ᵀ with hW
  set a := W *ᵥ y with ha
  have hVW : (VV v)ᵀ * W = 1 := by
    rw [hW, ← transpose_mul, Matrix.nonsing_inv_mul _ hu, transpose_one]
  have hy : y = (VV v)ᵀ *ᵥ a := by rw [ha, mulVec_mulVec, hVW, one_mulVec]
  have hyy : y ⬝ᵥ y = a ⬝ᵥ a + 2 * (a ⬝ᵥ TT v *ᵥ a) := by
    rw [hy, ← NormsC.quad_gram, transpose_transpose]
    have : VV v * (VV v)ᵀ = MM v := rfl
    rw [this, (MM_basic v).2.2, add_mulVec, add_mulVec, one_mulVec, dotProduct_add, dotProduct_add,
      NormsC.transpose_dp (TT v) a a]
    ring
  have hb := NormsC.bil_bound (TT v) a a
  rw [← Real.sqrt_mul (dp_nonneg a), Real.sqrt_mul_self (dp_nonneg a)] at hb
  have hs : 0 ≤ √√(frobT v) := Real.sqrt_nonneg _
  have hH : y ⬝ᵥ Hm v *ᵥ y = a ⬝ᵥ a := NormsC.H_quad v y
  rw [hH, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have : |a ⬝ᵥ TT v *ᵥ a| ≤ √√(frobT v) * (a ⬝ᵥ a) := hb
  have := (abs_le.1 this).2
  have hpos := dp_nonneg a
  nlinarith

lemma hJ1_lem {d : ℕ} (v : Fin d → UnitSphere d) (hdet : (VV v).det ≠ 0) :
    ∀ p q, |2 * (p ⬝ᵥ Jm v *ᵥ q)| ≤ 2 * √√(frobT v) * (p ⬝ᵥ Hm v *ᵥ p + q ⬝ᵥ Hm v *ᵥ q) := by
  intro p q
  set W := ((VV v)⁻¹)ᵀ with hW
  rw [NormsC.J_bil, NormsC.H_quad, NormsC.H_quad, sub_mulVec, dotProduct_sub, NormsC.transpose_dp]
  set a := W *ᵥ p
  set b := W *ᵥ q
  have e1 := NormsC.bil_bound (TT v) a b
  have e2 := NormsC.bil_bound (TT v) b a
  have hs : 0 ≤ √√(frobT v) := Real.sqrt_nonneg _
  have amgm := NormsC.two_sqrt_mul_le _ _ (dp_nonneg a) (dp_nonneg b)
  have h3 := mul_le_mul_of_nonneg_left amgm hs
  have e1' : |a ⬝ᵥ TT v *ᵥ b| ≤ √√(frobT v) * (√(a ⬝ᵥ a) * √(b ⬝ᵥ b)) := e1
  have e2' : |b ⬝ᵥ TT v *ᵥ a| ≤ √√(frobT v) * (√(a ⬝ᵥ a) * √(b ⬝ᵥ b)) := by
    rw [mul_comm (√(a ⬝ᵥ a))]; exact e2
  rw [abs_le] at e1' e2' ⊢
  constructor <;> linarith [e1'.1, e1'.2, e2'.1, e2'.2]

lemma hJ2_lem {d : ℕ} (v : Fin d → UnitSphere d) :
    ∀ p q, |2 * (p ⬝ᵥ Jm v *ᵥ q)| ≤ √(frobJ v) * (p ⬝ᵥ p + q ⬝ᵥ q) := by
  intro p q
  have e := NormsC.bil_frob (Jm v) p q
  have amgm := NormsC.two_sqrt_mul_le _ _ (dp_nonneg p) (dp_nonneg q)
  have hs : 0 ≤ √(frobJ v) := Real.sqrt_nonneg _
  have h3 := mul_le_mul_of_nonneg_left amgm hs
  have e' : |p ⬝ᵥ Jm v *ᵥ q| ≤ √(frobJ v) * (√(p ⬝ᵥ p) * √(q ⬝ᵥ q)) := e
  rw [abs_mul, abs_two]
  linarith

lemma trace_lem {d : ℕ} (v : Fin d → UnitSphere d) (i : Fin d) (C h : ℝ) (hdet : (VV v).det ≠ 0)
    (hbad : v ∉ badTr i C) (hup : ∀ x, x ⬝ᵥ Hm v *ᵥ x ≤ h * (x ⬝ᵥ x)) :
    trace (PP v) ≤ C * h ∧ (d : ℝ) ≤ trace (PP v) := by
  have hu : IsUnit (VV v).det := isUnit_iff_ne_zero.2 hdet
  set W := (VV v)⁻¹ with hW
  have hP : PP v = Wᵀ * W := by
    rw [PP, MM, Matrix.mul_inv_rev, transpose_nonsing_inv]
  have hVW : VV v * W = 1 := Matrix.mul_nonsing_inv _ hu
  have hdiag : ∀ a, PP v a a = (W *ᵥ Pi.single a 1) ⬝ᵥ (W *ᵥ Pi.single a 1) := by
    intro a; rw [← NormsC.quad_gram, ← hP]; simp
  have hge : ∀ a, 1 ≤ PP v a a := by
    intro a
    rw [hdiag]
    set y := W *ᵥ Pi.single a (1:ℝ)
    have hVy : VV v *ᵥ y = Pi.single a 1 := by rw [mulVec_mulVec, hVW, one_mulVec]
    have h1 : (fun k => VV v a k) ⬝ᵥ y = 1 := by
      have := congrFun hVy a
      simpa [mulVec] using this
    have h2 : (fun k => VV v a k) ⬝ᵥ (fun k => VV v a k) = 1 := by
      have := (MM_basic v).2.1 a
      rw [← this]; simp [MM, mul_apply, dotProduct]
    have := cs (fun k => VV v a k) y
    rw [h1, h2] at this
    linarith
  have htr : (d : ℝ) ≤ trace (PP v) := by
    calc (d : ℝ) = ∑ _a : Fin d, (1 : ℝ) := by simp
      _ ≤ ∑ a, PP v a a := Finset.sum_le_sum fun a _ => hge a
      _ = trace (PP v) := rfl
  refine ⟨?_, htr⟩
  have hPs : ∀ a b, PP v a b = PP v b a := by
    intro a b; rw [hP]; simp [mul_apply, mul_comm]
  have hsum : ∑ b, (PP v i b) ^ 2 ≤ h * PP v i i := by
    have e1 : ∑ b, (PP v i b) ^ 2 = (PP v * PP v) i i := by
      rw [mul_apply]; exact Finset.sum_congr rfl fun b _ => by rw [sq, hPs b i]
    have e2 : PP v * PP v = Wᵀ * Hm v * W := by
      rw [hP, Hm, ← hW]; simp only [Matrix.mul_assoc]
    have e3 : (PP v * PP v) i i =
        (W *ᵥ Pi.single i 1) ⬝ᵥ Hm v *ᵥ (W *ᵥ Pi.single i 1) := by
      rw [← NormsC.bil_conj, ← e2]; simp
    rw [e1, e3, hdiag]
    exact hup _
  have hb : trace (PP v) * PP v i i ≤ C * ∑ b, (PP v i b) ^ 2 := by
    by_contra hlt
    exact hbad ⟨hdet, lt_of_not_ge hlt⟩
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Fin.pos i
  have hpi := hge i
  have hS : 0 ≤ ∑ b, (PP v i b) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases le_or_gt 0 C with hC | hC
  · have := mul_le_mul_of_nonneg_left hsum hC
    have h4 : trace (PP v) * PP v i i ≤ (C * h) * PP v i i := by linarith
    exact le_of_mul_le_mul_right h4 (by linarith)
  · exfalso
    have : C * ∑ b, (PP v i b) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC.le hS
    nlinarith

lemma den_lem {d : ℕ} (v : Fin d → UnitSphere d) :
    den v ≤ √(delocQ v) * √(3 * d + 6 * frobT v) := by
  have hMs : ∀ a b, MM v a b = MM v b a := by
    intro a b; conv_rhs => rw [← (MM_basic v).1]
    rfl
  set X := ∑ a, ∑ b, MM v a b ^ 2 * PP v a a ^ 2
  have hY : ∑ a, ∑ b, MM v a b ^ 2 * PP v b b ^ 2 = X := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hMs]
  have h1 : 2 * den v ≤ 2 * X := by
    calc 2 * den v = ∑ a, ∑ b, 2 * (MM v a b ^ 2 * PP v a a * PP v b b) := by
          rw [den, Finset.mul_sum]; simp only [Finset.mul_sum]
      _ ≤ ∑ a, ∑ b, (MM v a b ^ 2 * PP v a a ^ 2 + MM v a b ^ 2 * PP v b b ^ 2) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
            nlinarith [mul_nonneg (sq_nonneg (MM v a b)) (sq_nonneg (PP v a a - PP v b b))]
      _ = 2 * X := by
          simp only [Finset.sum_add_distrib]; rw [hY]; ring
  have h2 : X = ∑ a, PP v a a ^ 2 * ∑ b, MM v a b ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  have h3 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => PP v a a ^ 2)
    (fun a => ∑ b, MM v a b ^ 2)
  have h4 : ∑ a, (PP v a a ^ 2) ^ 2 = delocQ v := by
    unfold delocQ; exact Finset.sum_congr rfl fun a _ => by ring
  rw [h4] at h3
  have h5 := Real.sqrt_le_sqrt (NormsC.R_sq v)
  have h6 := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg (delocQ v))
  rw [← h2] at h3
  linarith

/-! ### Group D: applying `core` on the good event -/

namespace D_GLUE

lemma key_frobJ (d K C L K' h a2 dq tp ft p q r : ℝ) (hd : 0 < d) (hK : 0 < K) (hC : 0 < C)
    (hL : 0 < L) (hK' : 0 < K') (hh : 0 < h)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hp2 : p ^ 2 = dq) (hq2 : q ^ 2 = 3 * d + 6 * ft)
    (hr2 : r ^ 2 = L * (3 + 6 * K')) (hJ : a2 ≤ K * (p * q)) (hdel : d ^ 3 * dq ≤ L * tp ^ 4)
    (hT : ft ≤ K' * d) (htr : tp ≤ C * h) (htr2 : d ≤ tp) :
    d * a2 ≤ K * C ^ 2 * r * h ^ 2 := by
  have htp : 0 < tp := lt_of_lt_of_le hd htr2
  have h4 : tp ^ 4 ≤ (C * h) ^ 4 := pow_le_pow_left₀ htp.le htr 4
  have hq3 : q ^ 2 ≤ (3 + 6 * K') * d := by rw [hq2]; nlinarith
  have hsq : (d * (p * q)) ^ 2 ≤ (C ^ 2 * r * h ^ 2) ^ 2 := by
    have e1 : (d * (p * q)) ^ 2 = d ^ 2 * p ^ 2 * q ^ 2 := by ring
    have e2 : (C ^ 2 * r * h ^ 2) ^ 2 = r ^ 2 * (C * h) ^ 4 := by ring
    rw [e1, e2, hr2, hp2]
    have hdq0 : 0 ≤ dq := by rw [← hp2]; positivity
    calc d ^ 2 * dq * q ^ 2 ≤ d ^ 2 * dq * ((3 + 6 * K') * d) := by
          apply mul_le_mul_of_nonneg_left hq3; positivity
      _ = (3 + 6 * K') * (d ^ 3 * dq) := by ring
      _ ≤ (3 + 6 * K') * (L * tp ^ 4) := by
          apply mul_le_mul_of_nonneg_left hdel; positivity
      _ ≤ (3 + 6 * K') * (L * (C * h) ^ 4) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left h4 hL.le
      _ = L * (3 + 6 * K') * (C * h) ^ 4 := by ring
  have hle : d * (p * q) ≤ C ^ 2 * r * h ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hsq
  calc d * a2 ≤ d * (K * (p * q)) := mul_le_mul_of_nonneg_left hJ hd.le
    _ = K * (d * (p * q)) := by ring
    _ ≤ K * (C ^ 2 * r * h ^ 2) := mul_le_mul_of_nonneg_left hle hK.le
    _ = K * C ^ 2 * r * h ^ 2 := by ring

end D_GLUE

set_option maxHeartbeats 400000 in
lemma good_eventually (d : ℕ) (hd : 0 < d) (v : Fin d → UnitSphere d) (ε C K L K' : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hC : 0 < C) (hK : 0 < K) (hL : 0 < L) (hK' : 0 < K')
    (c1 : 4 * C < d)
    (c2 : K * C ^ 2 * √(L * (3 + 6 * K')) < (ε ^ 2 / (4 * (1 + ε ^ 2))) ^ 2 * d)
    (c3 : 16 * (K * C ^ 2 * √(L * (3 + 6 * K'))) * √K' ≤ (ε ^ 2 / (4 * (1 + ε ^ 2))) ^ 2 * √(d : ℝ))
    (c4 : 2 * C * (1 + 2 * √√(K' * d)) < ε ^ 2 / (4 * (1 + ε ^ 2)) * d)
    (hdet : (VV v).det ≠ 0) (hgap : v ∈ gapSet ⟨0, hd⟩ ε) (hbad : v ∉ badTr ⟨0, hd⟩ C)
    (hJ : frobJ v ≤ K * den v) (hdel : (d : ℝ) ^ 3 * delocQ v ≤ L * trace (PP v) ^ 4)
    (hT : frobT v ≤ K' * d) :
    ∀ᶠ s in atTop, v ∉ failSet d s := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set θ : ℝ := ε ^ 2 / (4 * (1 + ε ^ 2)) with hθdef
  set Γ : ℝ := K * C ^ 2 * √(L * (3 + 6 * K')) with hΓ
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 / 8 := by
    rw [hθdef, div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨hHs, hJs⟩ := HJ_symm v
  set Q : Matrix (Fin d) (Fin d) ℝ := (VV v)ᵀ * VV v with hQ
  have hQs : Qᵀ = Q := by simp [hQ, Matrix.transpose_mul]
  have hunit : IsUnit (VV v).det := isUnit_iff_ne_zero.2 hdet
  have hQH : Q * Hm v = 1 := by
    rw [hQ, Hm, Matrix.mul_assoc, ← Matrix.mul_assoc (VV v), Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mul, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hunit, Matrix.transpose_one]
  have hpos : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ Q *ᵥ x := by
    intro x hx
    have e : x ⬝ᵥ Q *ᵥ x = (VV v *ᵥ x) ⬝ᵥ (VV v *ᵥ x) := by
      rw [hQ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [e]
    refine lt_of_le_of_ne (dotProduct_self_star_nonneg _) fun h' => hx ?_
    have h0 : VV v *ᵥ x = 0 := dotProduct_self_eq_zero.1 h'.symm
    have := congrArg (fun y => (VV v)⁻¹ *ᵥ y) h0
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using this
  obtain ⟨nv, z, s, hn, hs, hz, hzQ⟩ := gap_quad v ⟨0, hd⟩ ε hdet hgap
  obtain ⟨f, h, hf, hHf, hh, hup, hgap'⟩ := spec_abstract Q (Hm v) hQs hQH hpos ε s nv z hn hs hz hzQ
  have hgap2 : ∀ y, f ⬝ᵥ y = 0 → y ⬝ᵥ Hm v *ᵥ y ≤ (1 - 4 * θ) * h * (y ⬝ᵥ y) := by
    intro y hy
    have h1 := hgap' y hy
    have e : (1 - 4 * θ) * h * (y ⬝ᵥ y) = h * (y ⬝ᵥ y) / (1 + ε ^ 2) := by
      rw [hθdef]; field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨hd1, hd2⟩ := dets (Hm v) hHs f hf h θ hHf hh hθ0 (by linarith) hup hgap2
  obtain ⟨htr, htr2⟩ := trace_lem v ⟨0, hd⟩ C h hdet hbad hup
  have hden := den_lem v
  have hfJ0 : 0 ≤ frobJ v := by unfold frobJ; positivity
  have hfT0 : 0 ≤ frobT v := by unfold frobT; positivity
  have hdq0 : 0 ≤ delocQ v := by unfold delocQ; positivity
  set a := √(frobJ v) with ha
  set b := √√(frobT v) with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = frobJ v := Real.sq_sqrt hfJ0
  have hb2 : b ^ 2 = √(frobT v) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hkey : (d : ℝ) * a ^ 2 ≤ Γ * h ^ 2 := by
    rw [ha2, hΓ]
    refine D_GLUE.key_frobJ d K C L K' h (frobJ v) (delocQ v) (trace (PP v)) (frobT v)
      (√(delocQ v)) (√(3 * d + 6 * frobT v)) (√(L * (3 + 6 * K'))) hdpos hK hC hL hK' hh
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sq_sqrt hdq0)
      (Real.sq_sqrt (by positivity)) (Real.sq_sqrt (by positivity)) ?_ hdel hT htr htr2
    calc frobJ v ≤ K * den v := hJ
      _ ≤ K * (√(delocQ v) * √(3 * d + 6 * frobT v)) := mul_le_mul_of_nonneg_left hden hK.le
  -- a < θ h
  have hath : a < θ * h := by
    have h1 : (d : ℝ) * a ^ 2 < d * (θ * h) ^ 2 := by
      calc (d : ℝ) * a ^ 2 ≤ Γ * h ^ 2 := hkey
        _ < θ ^ 2 * d * h ^ 2 := mul_lt_mul_of_pos_right c2 (by positivity)
        _ = d * (θ * h) ^ 2 := by ring
    have h2 : a ^ 2 < (θ * h) ^ 2 := lt_of_mul_lt_mul_left h1 hdpos.le
    exact (pow_lt_pow_iff_left₀ ha0 (by positivity) (by norm_num)).1 h2
  -- b^2 ≤ √K' √d
  have hbK : b ^ 2 ≤ √K' * √(d : ℝ) := by
    rw [hb2, ← Real.sqrt_mul hK'.le]; exact Real.sqrt_le_sqrt hT
  have hsd : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt hdpos.le
  have hab : 4 * (a * b) ≤ θ * h := by
    have h1 : (d : ℝ) * (4 * (a * b)) ^ 2 ≤ d * (θ * h) ^ 2 := by
      have hΓ0 : 0 ≤ Γ := by rw [hΓ]; positivity
      calc (d : ℝ) * (4 * (a * b)) ^ 2 = 16 * (d * a ^ 2) * b ^ 2 := by ring
        _ ≤ 16 * (Γ * h ^ 2) * (√K' * √(d : ℝ)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hkey (by norm_num)) hbK (by positivity)
            (by positivity)
        _ = (16 * Γ * √K') * √(d : ℝ) * h ^ 2 := by ring
        _ ≤ (θ ^ 2 * √(d : ℝ)) * √(d : ℝ) * h ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right c3 (Real.sqrt_nonneg _)
        _ = d * (θ * h) ^ 2 := by
          rw [show θ ^ 2 * √(d : ℝ) * √(d : ℝ) * h ^ 2 = θ ^ 2 * (√(d : ℝ) * √(d : ℝ)) * h ^ 2 by ring,
            hsd]; ring
    have h2 : (4 * (a * b)) ^ 2 ≤ (θ * h) ^ 2 := le_of_mul_le_mul_left h1 hdpos
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h2
  -- h large
  have hCh : (d : ℝ) ≤ C * h := htr2.trans htr
  have hh4 : 4 < h := by nlinarith
  have hbB : b ≤ √√(K' * d) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hT)
  have hρ : 2 * (1 + 2 * b) < θ * h := by
    have h1 : C * (2 * (1 + 2 * b)) < C * (θ * h) := by
      calc C * (2 * (1 + 2 * b)) ≤ 2 * C * (1 + 2 * √√(K' * d)) := by
            have := mul_le_mul_of_nonneg_left hbB hC.le; linarith
        _ < θ * d := c4
        _ ≤ θ * (C * h) := mul_le_mul_of_nonneg_left hCh hθ0.le
        _ = C * (θ * h) := by ring
    exact lt_of_mul_lt_mul_left h1 hC.le
  have hη0 : 0 ≤ a / h := div_nonneg ha0 hh.le
  have hη : a / h < θ := (div_lt_iff₀ hh).2 hath
  have hκ : (0:ℝ) ≤ 2 * b := by linarith
  have hηκ : a / h * (2 * b) ≤ θ / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hh]; linarith
  have hρ0 : (0:ℝ) < 1 / (1 + 2 * b) := one_div_pos.2 (by linarith)
  have hρh : 2 < 1 / (1 + 2 * b) * h * θ := by
    rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]; linarith
  have hlow : ∀ y, 1 / (1 + 2 * b) * (y ⬝ᵥ y) ≤ y ⬝ᵥ Hm v *ᵥ y := hlow_lem v hdet
  have hJ1 : ∀ p q, |2 * (p ⬝ᵥ Jm v *ᵥ q)| ≤ 2 * b * (p ⬝ᵥ Hm v *ᵥ p + q ⬝ᵥ Hm v *ᵥ q) :=
    hJ1_lem v hdet
  have hJ2 : ∀ p q, |2 * (p ⬝ᵥ Jm v *ᵥ q)| ≤ a / h * h * (p ⬝ᵥ p + q ⬝ᵥ q) := by
    intro p q
    rw [div_mul_cancel₀ _ hh.ne']
    exact hJ2_lem v p q
  have hcy := cayley v hdet
  have hcore := core (matA v) (Hm v) (Jm v) hHs hJs hcy.1 hcy.2 h θ (a / h)
    (2 * b) (1 / (1 + 2 * b)) hh hθ0 hθ1 hη0 hη hκ hηκ hρ0 hρh hh4 f hf hHf hgap2 hlow hJ1 hJ2 hd1 hd2
  filter_upwards [hcore] with s hs
  simp only [failSet, Set.mem_setOf_eq, not_lt]
  exact hs

lemma thresholds (ε C K L K' : ℝ) (hε : 0 < ε) (hC : 0 < C) (hK : 0 < K) (hL : 0 < L) (hK' : 0 < K') :
    ∀ᶠ d : ℕ in atTop, 4 * C < d ∧
      K * C ^ 2 * √(L * (3 + 6 * K')) < (ε ^ 2 / (4 * (1 + ε ^ 2))) ^ 2 * d ∧
      16 * (K * C ^ 2 * √(L * (3 + 6 * K'))) * √K' ≤ (ε ^ 2 / (4 * (1 + ε ^ 2))) ^ 2 * √(d : ℝ) ∧
      2 * C * (1 + 2 * √√(K' * d)) < ε ^ 2 / (4 * (1 + ε ^ 2)) * d := by
  set θ : ℝ := ε ^ 2 / (4 * (1 + ε ^ 2)) with hθdef
  set Γ : ℝ := K * C ^ 2 * √(L * (3 + 6 * K')) with hΓ
  have hθ0 : 0 < θ := by positivity
  have hΓ0 : 0 ≤ Γ := by rw [hΓ]; positivity
  set X : ℝ := max (max (4 * C) (Γ / θ ^ 2)) (max ((16 * Γ * √K' / θ ^ 2) ^ 2)
    (2 * (4 * C + 2 * C ^ 2 * K' / θ) / θ)) with hX
  obtain ⟨N, hN⟩ := exists_nat_gt X
  filter_upwards [eventually_gt_atTop N] with d hd
  have hdX : X < (d : ℝ) := hN.trans (by exact_mod_cast hd)
  have hx1 : 4 * C < d := lt_of_le_of_lt (le_max_left _ _ |>.trans (le_max_left _ _)) hdX
  have hx2 : Γ / θ ^ 2 < d := lt_of_le_of_lt (le_max_right _ _ |>.trans (le_max_left _ _)) hdX
  have hx3 : (16 * Γ * √K' / θ ^ 2) ^ 2 < d :=
    lt_of_le_of_lt (le_max_left _ _ |>.trans (le_max_right _ _)) hdX
  have hx4 : 2 * (4 * C + 2 * C ^ 2 * K' / θ) / θ < d :=
    lt_of_le_of_lt (le_max_right _ _ |>.trans (le_max_right _ _)) hdX
  have hdpos : (0:ℝ) < d := by linarith
  refine ⟨hx1, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)] at hx2; linarith
  · have h1 : 16 * Γ * √K' / θ ^ 2 ≤ √(d : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 16 * Γ * √K' / θ ^ 2)]
      exact Real.sqrt_le_sqrt hx3.le
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  · -- AM-GM style bounds on the fourth root
    set A : ℝ := √(K' * d) with hA
    set B : ℝ := √A with hB
    have hA0 : 0 ≤ A := Real.sqrt_nonneg _
    have hB0 : 0 ≤ B := Real.sqrt_nonneg _
    have hA2 : A ^ 2 = K' * d := Real.sq_sqrt (by positivity)
    have hB2 : B ^ 2 = A := Real.sq_sqrt hA0
    have hBA : 2 * B ≤ 1 + A := by nlinarith [sq_nonneg (B - 1)]
    set δ : ℝ := θ / (2 * C) with hδ
    have hδ0 : 0 < δ := by positivity
    have hAδ : 2 * δ * A ≤ K' + δ ^ 2 * d := by
      have h1 : d * (2 * δ * A) ≤ d * (K' + δ ^ 2 * d) := by
        nlinarith [sq_nonneg (A - δ * d)]
      exact le_of_mul_le_mul_left h1 hdpos
    have hcd : 2 * (4 * C + 2 * C ^ 2 * K' / θ) < θ * d := by
      rw [div_lt_iff₀ hθ0] at hx4; linarith
    have e1 : 2 * C * δ = θ := by rw [hδ]; field_simp
    have e2 : C * K' / δ = 2 * C ^ 2 * K' / θ := by rw [hδ]; field_simp
    have hCA : 2 * C * A ≤ C * K' / δ + θ * d / 2 := by
      have : A ≤ (K' + δ ^ 2 * d) / (2 * δ) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc 2 * C * A ≤ 2 * C * ((K' + δ ^ 2 * d) / (2 * δ)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = C * K' / δ + (2 * C * δ) * d / 2 := by field_simp
        _ = C * K' / δ + θ * d / 2 := by rw [e1]
    rw [e2] at hCA
    nlinarith

/-! ### Group E: measure-theoretic glue -/

namespace GrpE

lemma GG_eq {d : ℕ} (v : Fin d → UnitSphere d) : GG d le_rfl v = VV v * (VV v)ᵀ := by
  ext a b
  simp [GG, VV, Matrix.mul_apply, PiLp.inner_apply, mul_comm]

lemma matA_cont (d : ℕ) : Continuous (matA (d := d)) := by
  have e : ∀ v : Fin d → UnitSphere d, matA v =
      (((List.finRange d).reverse).map fun i => proj (v i)).prod := by
    intro v
    rw [matA, List.ofFn_eq_map, List.map_reverse]
  rw [show matA (d := d) = fun v => (((List.finRange d).reverse).map fun i => proj (v i)).prod from funext e]
  refine continuous_list_prod _ fun i _ => ?_
  unfold proj
  refine continuous_const.sub ?_
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun v : Fin d → UnitSphere d => (v i : EE d) a * (v i : EE d) b
  fun_prop

end GrpE


lemma det_null {d : ℕ} [NeZero d] : law d {v | (VV v).det = 0} = 0 := by
  have h := GG_null (d := d) d le_rfl
  convert h using 3 with v
  simp [GrpE.GG_eq, Matrix.det_mul, Matrix.det_transpose]

lemma failSet_meas (d s : ℕ) : MeasurableSet (failSet d s) := by
  have hc : Continuous fun v : Fin d → UnitSphere d => matA v ^ s := (GrpE.matA_cont d).pow s
  refine (isOpen_lt ?_ ?_).measurableSet
  · exact (continuous_id.matrix_trace).comp hc
  · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply j).comp ((continuous_apply i).comp hc)).pow 2

lemma rev_fatou {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (E : ℕ → Set X)
    (hE : ∀ s, MeasurableSet (E s)) (G : Set X) (hG : ∀ x ∈ G, ∀ᶠ s in atTop, x ∉ E s) :
    limsup (fun s => μ (E s)) atTop ≤ μ Gᶜ := by
  set F : ℕ → Set X := fun s => ⋃ t, ⋃ (_ : s ≤ t), E t with hF
  have hanti : Antitone F := by
    intro s s' hss x hx
    simp only [hF, Set.mem_iUnion] at hx ⊢
    obtain ⟨t, ht, hx⟩ := hx
    exact ⟨t, hss.trans ht, hx⟩
  have hmeas : ∀ s, NullMeasurableSet (F s) μ := fun s =>
    (MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => hE t).nullMeasurableSet
  have hlim := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top μ _⟩
  calc limsup (fun s => μ (E s)) atTop ≤ limsup (fun s => μ (F s)) atTop :=
        limsup_le_limsup (Eventually.of_forall fun s =>
          measure_mono (Set.subset_iUnion₂ (s := fun t (_ : s ≤ t) => E t) s le_rfl))
    _ = μ (⋂ s, F s) := hlim.limsup_eq
    _ ≤ μ Gᶜ := by
        refine measure_mono fun x hx hxG => ?_
        obtain ⟨N, hN⟩ := eventually_atTop.1 (hG x hxG)
        have := Set.mem_iInter.1 hx N
        simp only [hF, Set.mem_iUnion] at this
        obtain ⟨t, ht, hxt⟩ := this
        exact hN t ht hxt

/-! ### Group F: exchangeability, `‖J‖_F² ≤ K · den` with probability `≥ 1 - 1/K` -/

namespace F

/-- the quadruple sum of `av_frob` for one permutation. -/
noncomputable def Fs {d : ℕ} (M P : Matrix (Fin d) (Fin d) ℝ) (σ : Equiv.Perm (Fin d)) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ e, (sg σ a b * sg σ c e) * (M a b * M c e * P a c * P b e)

lemma PP_eq {d : ℕ} (v : Fin d → UnitSphere d) : PP v = ((VV v)⁻¹)ᵀ * (VV v)⁻¹ := by
  rw [PP, MM, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]

lemma PP_symm {d : ℕ} (v : Fin d → UnitSphere d) : (PP v)ᵀ = PP v := by
  rw [PP_eq, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma S_entry {d : ℕ} (v : Fin d → UnitSphere d) (a b : Fin d) :
    (TT v - (TT v)ᵀ) a b = sg 1 a b * MM v a b := by
  have hs : MM v b a = MM v a b := by
    have := congrFun (congrFun (MM_basic v).1 a) b; simpa using this
  simp only [Matrix.sub_apply, Matrix.transpose_apply, TT, sg, Equiv.Perm.one_apply]
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.not_gt, hs]
  · subst h; simp
  · simp [h, h.not_gt]

lemma frobJ_eq {d : ℕ} (v : Fin d → UnitSphere d) : frobJ v = Fs (MM v) (PP v) 1 := by
  set W := (VV v)⁻¹ with hW
  set S := TT v - (TT v)ᵀ with hS
  have hJ : Jm v = W * S * Wᵀ := rfl
  have hP : PP v = Wᵀ * W := PP_eq v
  have h1 : frobJ v = trace (Jm v * (Jm v)ᵀ) := by
    simp only [frobJ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have h2 : trace (Jm v * (Jm v)ᵀ) = trace (S * PP v * Sᵀ * PP v) := by
    rw [hJ, hP]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, Fs]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc _ = ∑ c, ∑ b, ∑ e, S a b * PP v b e * S c e * PP v c a :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ e, S a b * PP v b e * S c e * PP v c a := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
      have hp : PP v c a = PP v a c := by
        have := congrFun (congrFun (PP_symm v) a) c; simpa using this
      rw [hS, S_entry, S_entry, hp]; ring


lemma MM_comp {d : ℕ} (v : Fin d → UnitSphere d) (τ : Equiv.Perm (Fin d)) :
    MM (v ∘ τ) = (MM v).submatrix τ τ := by
  ext a b; rfl

lemma PP_comp {d : ℕ} (v : Fin d → UnitSphere d) (τ : Equiv.Perm (Fin d)) :
    PP (v ∘ τ) = (PP v).submatrix τ τ := by
  rw [PP, MM_comp, Matrix.inv_submatrix_equiv]; rfl

lemma Fs_comp {d : ℕ} (M P : Matrix (Fin d) (Fin d) ℝ) (τ : Equiv.Perm (Fin d)) :
    Fs (M.submatrix τ τ) (P.submatrix τ τ) 1 = Fs M P τ⁻¹ := by
  rw [Fs, Fs]
  symm
  rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hs : ∀ x y, sg τ⁻¹ (τ x) (τ y) = sg 1 x y := by
    intro x y; unfold sg; simp only [Equiv.Perm.one_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rcases lt_trichotomy x y with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp
    · simp [h, h.not_gt]
  rw [hs, hs]; rfl

lemma den_comp {d : ℕ} (v : Fin d → UnitSphere d) (τ : Equiv.Perm (Fin d)) : den (v ∘ τ) = den v := by
  rw [den, den, MM_comp, PP_comp]
  conv_rhs => rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [← Equiv.sum_comp τ]
  rfl

lemma PP_zero {d : ℕ} (v : Fin d → UnitSphere d) (h : (VV v).det = 0) : PP v = 0 := by
  rw [PP, MM]
  apply Matrix.nonsing_inv_apply_not_isUnit
  rw [Matrix.det_mul, Matrix.det_transpose, h]; simp

lemma PP_diag {d : ℕ} (v : Fin d → UnitSphere d) (h : (VV v).det ≠ 0) (a : Fin d) : 1 ≤ PP v a a := by
  set W := VV v with hWdef
  set c : Fin d → EE d := fun b => WithLp.toLp 2 (fun k => W⁻¹ k b) with hc
  have hdual : ∀ a b, inner ℝ (v a : EE d) (c b) = if a = b then (1:ℝ) else 0 := by
    intro a b
    have := congrFun (congrFun (Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.2 h)) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [hc, hWdef, VV, mul_comm]
  have hP := gram_inv v c hdual a a
  have h1 := hdual a a
  simp only [if_true] at h1
  have hcs := abs_real_inner_le_norm (v a : EE d) (c a)
  have hn : ‖(v a : EE d)‖ = 1 := by simp
  rw [h1, hn, one_mul, abs_one] at hcs
  show 1 ≤ (VV v * (VV v)ᵀ)⁻¹ a a
  rw [hP, real_inner_self_eq_norm_sq]
  nlinarith

lemma frobJ_zero {d : ℕ} (v : Fin d → UnitSphere d) (h : (VV v).det = 0) (τ : Equiv.Perm (Fin d)) :
    frobJ (v ∘ τ) = 0 := by
  rw [frobJ_eq, PP_comp, PP_zero v h, Fs]
  simp

lemma den_zero {d : ℕ} (v : Fin d → UnitSphere d) (h : (VV v).det = 0) : den v = 0 := by
  rw [den, PP_zero v h]; simp

lemma frobJ_nonneg {d : ℕ} (v : Fin d → UnitSphere d) : 0 ≤ frobJ v :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _

/-- the sum over all relabellings is at most `N! · den`. -/
lemma sum_perm_le {d : ℕ} (v : Fin d → UnitSphere d) (h : (VV v).det ≠ 0) :
    ∑ τ : Equiv.Perm (Fin d), frobJ (v ∘ τ) ≤ Fintype.card (Equiv.Perm (Fin d)) * den v := by
  have e : ∑ τ : Equiv.Perm (Fin d), frobJ (v ∘ τ) = ∑ σ : Equiv.Perm (Fin d), Fs (MM v) (PP v) σ := by
    simp only [frobJ_eq, MM_comp, PP_comp, Fs_comp]
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin d))) (fun σ => Fs (MM v) (PP v) σ)
  have hMP : MM v * PP v = 1 := by
    rw [PP]; apply Matrix.mul_nonsing_inv
    rw [← Matrix.isUnit_iff_isUnit_det, MM]
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h) |>.mul
      ((Matrix.isUnit_iff_isUnit_det _).2 (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 h))
  have hav := av_frob (MM v) (PP v) (MM_basic v).1 (PP_symm v) hMP (MM_basic v).2.1 (PP_diag v h)
  have hN : (0:ℝ) < Fintype.card (Equiv.Perm (Fin d)) := by exact_mod_cast Fintype.card_pos
  rw [e]
  unfold av at hav
  rw [div_le_iff₀ hN] at hav
  have : ∑ σ : Equiv.Perm (Fin d), Fs (MM v) (PP v) σ =
      ∑ σ : Equiv.Perm (Fin d), ∑ a, ∑ b, ∑ c, ∑ e, (sg σ a b * sg σ c e) * (MM v a b * MM v c e * PP v a c * PP v b e) := rfl
  rw [this]; unfold den; linarith

lemma den_pos {d : ℕ} [NeZero d] (v : Fin d → UnitSphere d) (h : (VV v).det ≠ 0) : 0 < den v := by
  have : 0 < PP v 0 0 * PP v 0 0 := by have := PP_diag v h 0; nlinarith
  refine lt_of_lt_of_le this ?_
  unfold den
  refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, MM v a b ^ 2 * PP v a a * PP v b b)
    (fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (sq_nonneg _)
      (by linarith [PP_diag v h a])) (by linarith [PP_diag v h b])) (Finset.mem_univ 0))
  refine le_trans ?_ (Finset.single_le_sum (f := fun b => MM v 0 b ^ 2 * PP v 0 0 * PP v b b)
    (fun b _ => mul_nonneg (mul_nonneg (sq_nonneg _)
      (by linarith [PP_diag v h 0])) (by linarith [PP_diag v h b])) (Finset.mem_univ 0))
  simp [(MM_basic v).2.1]

lemma MM_meas {d : ℕ} (a b : Fin d) : Measurable fun v : Fin d → UnitSphere d => MM v a b :=
  ((VV_cont.matrix_mul VV_cont.matrix_transpose).matrix_elem a b).measurable

lemma frobJ_meas {d : ℕ} : Measurable fun v : Fin d → UnitSphere d => frobJ v := by
  simp only [frobJ_eq, Fs]
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
    Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun e _ => ?_
  exact measurable_const.mul ((((MM_meas a b).mul (MM_meas c e)).mul (P_meas a c)).mul (P_meas b e))

lemma den_meas {d : ℕ} : Measurable fun v : Fin d → UnitSphere d => den v := by
  unfold den
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  exact (((MM_meas a b).pow_const 2).mul (P_meas a a)).mul (P_meas b b)


end F

lemma law_perm {d : ℕ} [NeZero d] (σ : Equiv.Perm (Fin d)) : (law d).map (fun v => v ∘ σ) = law d := by
  have h := Measure.pi_map_piCongrLeft (β := fun _ : Fin d => UnitSphere d) σ.symm (fun _ => uniformSphere d)
  have e : (fun v : Fin d → UnitSphere d => v ∘ σ) = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin d => UnitSphere d) σ.symm) := by
    funext v a
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    simp
  rw [e]; exact h

lemma frob_ratio_prob {d : ℕ} [NeZero d] (K : ℝ) (hK : 0 < K) :
    law d {v | K * den v < frobJ v} ≤ ENNReal.ofReal (1 / K) := by
  set X : (Fin d → UnitSphere d) → ℝ≥0∞ := fun v => ENNReal.ofReal (frobJ v / den v) with hX
  have hXm : Measurable X := (F.frobJ_meas.div F.den_meas).ennreal_ofReal
  have hcm : ∀ τ : Equiv.Perm (Fin d), Measurable fun v : Fin d → UnitSphere d => v ∘ τ :=
    fun τ => measurable_pi_lambda _ fun a => measurable_pi_apply (τ a)
  set N := Fintype.card (Equiv.Perm (Fin d)) with hN
  have hpt : ∀ v, ∑ τ : Equiv.Perm (Fin d), X (v ∘ τ) ≤ N := by
    intro v
    by_cases h : (VV v).det = 0
    · simp [hX, F.frobJ_zero v h]
    · have hd := F.den_pos v h
      simp only [hX, F.den_comp]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ => div_nonneg (F.frobJ_nonneg _) hd.le),
        ← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      rw [← Finset.sum_div, div_le_iff₀ hd]
      exact F.sum_perm_le v h
  have hint : ∫⁻ v, X v ∂law d ≤ 1 := by
    have h1 : ∀ τ : Equiv.Perm (Fin d), ∫⁻ v, X v ∂law d = ∫⁻ v, X (v ∘ τ) ∂law d := by
      intro τ
      conv_lhs => rw [← law_perm τ]
      exact lintegral_map hXm (hcm τ)
    have h2 : (N : ℝ≥0∞) * ∫⁻ v, X v ∂law d ≤ N * 1 := by
      calc (N : ℝ≥0∞) * ∫⁻ v, X v ∂law d = ∑ τ : Equiv.Perm (Fin d), ∫⁻ v, X (v ∘ τ) ∂law d := by
            rw [← Finset.sum_congr rfl (fun τ _ => h1 τ)]; simp [hN]
        _ = ∫⁻ v, ∑ τ : Equiv.Perm (Fin d), X (v ∘ τ) ∂law d :=
            (lintegral_finset_sum _ fun τ _ => hXm.comp (hcm τ)).symm
        _ ≤ ∫⁻ _, (N : ℝ≥0∞) ∂law d := lintegral_mono hpt
        _ = N * 1 := by simp
    have hN0 : (N : ℝ≥0∞) ≠ 0 := by
      have : 0 < N := Fintype.card_pos
      exact_mod_cast this.ne'
    exact (ENNReal.mul_le_mul_iff_right hN0 (ENNReal.natCast_ne_top N)).1 h2
  calc law d {v | K * den v < frobJ v} ≤ law d {v | ENNReal.ofReal K ≤ X v} := by
        apply measure_mono
        intro v hv
        simp only [Set.mem_ofPred_eq] at hv ⊢
        by_cases h : (VV v).det = 0
        · have := F.frobJ_zero v h 1
          simp only [Equiv.Perm.coe_one, Function.comp_id] at this
          rw [F.den_zero v h, this] at hv; simp at hv
        · have hd := F.den_pos v h
          apply ENNReal.ofReal_le_ofReal
          rw [le_div_iff₀ hd]; linarith
    _ ≤ (∫⁻ v, X v ∂law d) / ENNReal.ofReal K :=
        meas_ge_le_lintegral_div hXm.aemeasurable (by simpa using hK) ENNReal.ofReal_ne_top
    _ ≤ 1 / ENNReal.ofReal K := by gcongr
    _ = ENNReal.ofReal (1 / K) := by rw [ENNReal.ofReal_div_of_pos hK, ENNReal.ofReal_one]

/-! ### Group G: second moments, `E ‖T Tᵀ‖_F² ≤ 4 d` -/

namespace G1

lemma gauss_zero {d : ℕ} [NeZero d] : stdGaussian (EE d) {0} = 0 := by
  obtain ⟨c, hc⟩ := gauss_density d
  have : Nontrivial (EE d) := ⟨⟨(e0 d : EE d), 0, by
      intro h; have := (e0 d).2; rw [h] at this; simp at this⟩⟩
  rw [hc, Measure.smul_apply, withDensity_apply _ (measurableSet_singleton 0)]
  simp

/-- a linear isometry acting on the sphere -/
noncomputable def sph {d : ℕ} (L : EE d ≃ₗᵢ[ℝ] EE d) (x : UnitSphere d) : UnitSphere d :=
  ⟨L x, by have := x.2; simp at this ⊢⟩

lemma sph_cont {d : ℕ} (L : EE d ≃ₗᵢ[ℝ] EE d) : Continuous (sph L) :=
  (L.continuous.comp continuous_subtype_val).subtype_mk _

lemma unif_inv {d : ℕ} [NeZero d] (L : EE d ≃ₗᵢ[ℝ] EE d) :
    (uniformSphere d).map (sph L) = uniformSphere d := by
  rw [← link, Measure.map_map (sph_cont L).measurable nrm_meas]
  have h0 : ∀ᵐ y ∂stdGaussian (EE d), y ≠ 0 := by
    rw [ae_iff]; simpa using gauss_zero
  have h1 : sph L ∘ nrm =ᵐ[stdGaussian (EE d)] nrm ∘ L := by
    filter_upwards [h0] with y hy
    apply Subtype.ext
    have hy' : L y ≠ 0 := by simpa using hy
    simp [sph, nrm_coe hy, nrm_coe hy']
  rw [Measure.map_congr h1, ← Measure.map_map nrm_meas L.continuous.measurable, stdGaussian_map]

lemma int_inv {d : ℕ} [NeZero d] (L : EE d ≃ₗᵢ[ℝ] EE d) (g : UnitSphere d → ℝ) (hg : Continuous g) :
    ∫ x, g (sph L x) ∂uniformSphere d = ∫ x, g x ∂uniformSphere d := by
  conv_rhs => rw [← unif_inv L]
  rw [integral_map (sph_cont L).measurable.aemeasurable hg.aestronglyMeasurable]

lemma integ_cont {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (g : X → ℝ) (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

noncomputable def B {d : ℕ} (u w : EE d) : ℝ :=
  ∫ x, inner ℝ u (x : EE d) * inner ℝ w (x : EE d) ∂uniformSphere d

lemma B_cont {d : ℕ} (u w : EE d) : Continuous (fun x : UnitSphere d => inner ℝ u (x : EE d) * inner ℝ w (x : EE d)) := by
  fun_prop

lemma B_iso {d : ℕ} [NeZero d] (L : EE d ≃ₗᵢ[ℝ] EE d) (u : EE d) : B (L u) (L u) = B u u := by
  rw [B, ← int_inv L _ (B_cont _ _)]
  simp [sph, B]

lemma B_unit {d : ℕ} [NeZero d] (u w : EE d) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) : B u u = B w w := by
  have h : ‖u‖ = ‖w‖ := by rw [hu, hw]
  rw [← B_iso (Submodule.reflection (Submodule.span ℝ {u - w})ᗮ) u, Submodule.reflection_sub h]

lemma B_smul {d : ℕ} (t : ℝ) (u : EE d) : B (t • u) (t • u) = t ^ 2 * B u u := by
  rw [B, B, ← integral_const_mul]
  congr 1; ext x
  simp [real_inner_smul_left]; ring

lemma B_sum {d : ℕ} [NeZero d] : ∑ k : Fin d, B (EuclideanSpace.single k (1:ℝ)) (EuclideanSpace.single k 1) = 1 := by
  unfold B
  rw [← integral_finset_sum _ (fun k _ => integ_cont _ _ (B_cont _ _))]
  have : ∀ x : UnitSphere d, ∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1:ℝ)) (x : EE d) *
      inner ℝ (EuclideanSpace.single k (1:ℝ)) (x : EE d) = 1 := by
    intro x
    have h1 := EuclideanSpace.real_norm_sq_eq (x : EE d)
    have h2 : ‖(x : EE d)‖ = 1 := by simpa using x.2
    rw [h2] at h1
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
    simp only [sq] at h1
    linarith
  simp_rw [this]
  simp

lemma B_diag {d : ℕ} [NeZero d] (u : EE d) : B u u = ‖u‖ ^ 2 / d := by
  have hc : ∀ w : EE d, ‖w‖ = 1 → B w w = 1 / d := by
    intro w hw
    have h := B_sum (d := d)
    have : ∀ k : Fin d, B (EuclideanSpace.single k (1:ℝ)) (EuclideanSpace.single k 1) = B w w :=
      fun k => B_unit _ _ (by simp) hw
    simp_rw [this] at h
    simp at h
    have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
    field_simp
    linarith
  by_cases h0 : u = 0
  · subst h0; simp [B]
  · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have : u = ‖u‖ • (‖u‖⁻¹ • u) := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    rw [this, B_smul, hc _ (by rw [norm_smul]; simp [hn]), norm_smul, norm_smul]
    simp [hn]; ring

end G1

lemma sphere_cov {d : ℕ} [NeZero d] (u w : EE d) :
    ∫ x, inner ℝ u (x : EE d) * inner ℝ w (x : EE d) ∂uniformSphere d = inner ℝ u w / d := by
  have h : ∀ x : UnitSphere d, inner ℝ u (x : EE d) * inner ℝ w (x : EE d) =
      (1/4 : ℝ) * (inner ℝ (u + w) (x : EE d) * inner ℝ (u + w) (x : EE d) -
        inner ℝ (u - w) (x : EE d) * inner ℝ (u - w) (x : EE d)) := by
    intro x; simp only [inner_add_left, inner_sub_left]; ring
  simp_rw [h]
  rw [integral_const_mul, integral_sub (G1.integ_cont _ _ (G1.B_cont _ _)) (G1.integ_cont _ _ (G1.B_cont _ _))]
  have e1 := G1.B_diag (u + w)
  have e2 := G1.B_diag (u - w)
  unfold G1.B at e1 e2
  rw [e1, e2, norm_add_sq_real, norm_sub_sq_real]
  ring

lemma integral_update {d : ℕ} [NeZero d] (f : (Fin d → UnitSphere d) → ℝ) (hf : Continuous f) (a : Fin d) :
    ∫ v, f v ∂law d = ∫ v, (∫ x, f (Function.update v a x) ∂uniformSphere d) ∂law d := by
  classical
  set σ := uniformSphere d
  set Φ : (Fin d → UnitSphere d) × UnitSphere d → (Fin d → UnitSphere d) := fun p => Function.update p.1 a p.2 with hΦ
  have hΦm : Measurable Φ := measurable_update'
  have hΦc : Continuous Φ := by
    rw [hΦ]; exact continuous_fst.update a continuous_snd
  have hmap : ((law d).prod σ).map Φ = law d := by
    rw [law]
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hΦm (MeasurableSet.univ_pi hs)]
    have : Φ ⁻¹' (Set.univ.pi s) = (Set.univ.pi (Function.update s a Set.univ)) ×ˢ s a := by
      ext ⟨v, x⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, hΦ]
      constructor
      · intro h
        refine ⟨fun i => ?_, by simpa using h a⟩
        by_cases hi : i = a
        · subst hi; simp
        · have := h i; rw [Function.update_of_ne hi] at this ⊢; exact this
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i = a
        · subst hi; simpa using h2
        · have := h1 i; rw [Function.update_of_ne hi] at this ⊢; exact this
    rw [this, Measure.prod_prod, Measure.pi_pi, Fintype.prod_eq_prod_compl_mul a,
      Fintype.prod_eq_prod_compl_mul a (fun i => σ (s i))]
    simp only [Function.update_self, measure_univ, mul_one]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (by simpa using hi)]
  conv_lhs => rw [← hmap]
  rw [integral_map hΦm.aemeasurable hf.aestronglyMeasurable,
    integral_prod (fun p => f (Φ p)) (G1.integ_cont _ _ (hf.comp hΦc))]

namespace G2

noncomputable def mm {d : ℕ} (v : Fin d → UnitSphere d) (a b : Fin d) : ℝ := inner ℝ (v a : EE d) (v b : EE d)

lemma mm_cont {d : ℕ} (a b : Fin d) : Continuous fun v : Fin d → UnitSphere d => mm v a b := by
  unfold mm; fun_prop

lemma mm_self {d : ℕ} (v : Fin d → UnitSphere d) (a : Fin d) : mm v a a = 1 := by
  unfold mm; rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num

lemma mm_comm {d : ℕ} (v : Fin d → UnitSphere d) (a b : Fin d) : mm v a b = mm v b a := by
  unfold mm; exact real_inner_comm _ _

lemma mm_sq_le {d : ℕ} (v : Fin d → UnitSphere d) (a b : Fin d) : mm v a b * mm v a b ≤ 1 := by
  have h := abs_real_inner_le_norm (v a : EE d) (v b : EE d)
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at h
  have h2 : |mm v a b| ≤ 1 := by unfold mm; linarith
  have := abs_le.1 h2
  nlinarith

lemma MM_eq {d : ℕ} (v : Fin d → UnitSphere d) (a b : Fin d) : MM v a b = mm v a b := by
  simp only [MM, Matrix.mul_apply, Matrix.transpose_apply, VV, mm, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma integ {d : ℕ} [NeZero d] (f : (Fin d → UnitSphere d) → ℝ) (hf : Continuous f) : Integrable f (law d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma key {d : ℕ} [NeZero d] (b x y : Fin d) (hx : x ≠ b) (hy : y ≠ b) (g : (Fin d → UnitSphere d) → ℝ)
    (hg : Continuous g) (hgb : ∀ v z, g (Function.update v b z) = g v) :
    ∫ v, mm v x b * mm v y b * g v ∂law d = (1 / d) * ∫ v, mm v x y * g v ∂law d := by
  calc ∫ v, mm v x b * mm v y b * g v ∂law d
      = ∫ v, (∫ z, mm (Function.update v b z) x b * mm (Function.update v b z) y b * g (Function.update v b z)
          ∂uniformSphere d) ∂law d :=
        integral_update (fun v => mm v x b * mm v y b * g v) (((mm_cont x b).mul (mm_cont y b)).mul hg) b
    _ = ∫ v, (1 / d) * (mm v x y * g v) ∂law d := by
        congr 1; ext v
        have e : ∀ z, mm (Function.update v b z) x b * mm (Function.update v b z) y b * g (Function.update v b z)
            = g v * (inner ℝ (v x : EE d) (z : EE d) * inner ℝ (v y : EE d) (z : EE d)) := by
          intro z
          rw [hgb]
          simp only [mm, Function.update_of_ne hx, Function.update_of_ne hy, Function.update_self]
          ring
        simp_rw [e]
        rw [integral_const_mul, sphere_cov]
        unfold mm; ring
    _ = _ := integral_const_mul _ _

lemma int_one {d : ℕ} [NeZero d] (a : Fin d) : ∫ v, mm v a a * 1 ∂law d = 1 := by
  simp [mm_self]

lemma key2 {d : ℕ} [NeZero d] (b x : Fin d) (hx : x ≠ b) : ∫ v, mm v x b * mm v x b * 1 ∂law d = 1 / d := by
  rw [key b x x hx hx (fun _ => 1) continuous_const (fun _ _ => rfl), int_one, mul_one]


noncomputable def tt {d : ℕ} (v : Fin d → UnitSphere d) (a c b b' : Fin d) : ℝ :=
  if b < a ∧ b < c ∧ b' < a ∧ b' < c then mm v a b * mm v c b * (mm v a b' * mm v c b') else 0

noncomputable def BB {d : ℕ} (a c b b' : Fin d) : ℝ :=
  (if a = c then (if b = b' then 1 / (d : ℝ) else 0) else 0) + (if a = c then 1 / (d : ℝ) ^ 2 else 0) +
    (if b = b' then 1 / (d : ℝ) ^ 2 else 0) + 1 / (d : ℝ) ^ 3

lemma tt_cont {d : ℕ} (a c b b' : Fin d) : Continuous fun v => tt v a c b b' := by
  by_cases h : b < a ∧ b < c ∧ b' < a ∧ b' < c
  · simp only [tt, if_pos h]
    exact ((mm_cont a b).mul (mm_cont c b)).mul ((mm_cont a b').mul (mm_cont c b'))
  · simp only [tt, if_neg h]; exact continuous_const

lemma BB_nonneg {d : ℕ} (a c b b' : Fin d) : 0 ≤ BB a c b b' := by
  unfold BB; split_ifs <;> positivity

lemma frobT_expand {d : ℕ} (v : Fin d → UnitSphere d) :
    frobT v = ∑ p : Fin d × Fin d × Fin d × Fin d, tt v p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp only [Fintype.sum_prod_type, frobT]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [sq, Matrix.mul_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  simp only [Matrix.transpose_apply, TT, tt, MM_eq]
  split_ifs <;> simp_all

lemma BB_sum {d : ℕ} [NeZero d] : ∑ p : Fin d × Fin d × Fin d × Fin d, BB p.1 p.2.1 p.2.2.1 p.2.2.2 = 4 * d := by
  have hd : (d : ℝ) ≠ 0 := by have := NeZero.ne d; exact_mod_cast this
  simp only [Fintype.sum_prod_type, BB, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp [Finset.sum_ite_eq, Finset.sum_ite_irrel]
  field_simp
  ring


lemma tt_bound {d : ℕ} [NeZero d] (a c b b' : Fin d) : ∫ v, tt v a c b b' ∂law d ≤ BB a c b b' := by
  have hd : (0 : ℝ) < d := by have := NeZero.pos d; exact_mod_cast this
  by_cases h : b < a ∧ b < c ∧ b' < a ∧ b' < c
  swap
  · simp only [tt, if_neg h, integral_zero]; exact BB_nonneg _ _ _ _
  simp only [tt, if_pos h]
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ba : a ≠ b := (ne_of_lt h1).symm
  have bc : c ≠ b := (ne_of_lt h2).symm
  have b'a : a ≠ b' := (ne_of_lt h3).symm
  have b'c : c ≠ b' := (ne_of_lt h4).symm
  have hB : ∀ x : ℝ, 0 ≤ x → 1 / (d : ℝ) ^ 3 ≤ x + 1 / (d : ℝ) ^ 3 := fun x hx => by linarith
  by_cases hac : a = c <;> by_cases hbb : b = b'
  · -- a = c, b = b'
    subst hac hbb
    have hle : ∫ v, mm v a b * mm v a b * (mm v a b * mm v a b) ∂law d ≤ ∫ v, mm v a b * mm v a b * 1 ∂law d := by
      refine integral_mono (integ _ (tt_cont a a b b |>.congr (fun v => by simp [tt, h1]))) (integ _ (((mm_cont a b).mul (mm_cont a b)).mul continuous_const)) fun v => ?_
      have := mm_sq_le v a b
      have := mul_self_nonneg (mm v a b)
      simp only
      nlinarith
    rw [key2 b a ba] at hle
    refine hle.trans ?_
    simp only [BB, ↓reduceIte]
    have : 0 ≤ 1 / (d : ℝ) ^ 2 := by positivity
    have : 0 ≤ 1 / (d : ℝ) ^ 3 := by positivity
    linarith
  · -- a = c, b ≠ b'
    subst hac
    rw [key b a a ba ba (fun v => mm v a b' * mm v a b') ((mm_cont a b').mul (mm_cont a b'))
      (fun v z => by simp only [mm, Function.update_of_ne ba, Function.update_of_ne (Ne.symm hbb)])]
    have e : ∫ v, mm v a a * (mm v a b' * mm v a b') ∂law d = ∫ v, mm v a b' * mm v a b' * 1 ∂law d := by
      congr 1; ext v; rw [mm_self]; ring
    rw [e, key2 b' a b'a]
    simp only [BB, if_true, if_neg hbb]
    have : 1 / (d : ℝ) * (1 / d) = 1 / d ^ 2 := by field_simp
    rw [this]
    have : 0 ≤ 1 / (d : ℝ) ^ 3 := by positivity
    linarith
  · -- a ≠ c, b = b'
    subst hbb
    have e : ∫ v, mm v a b * mm v c b * (mm v a b * mm v c b) ∂law d
        = ∫ v, mm v b a * mm v b a * (mm v c b * mm v c b) ∂law d := by
      congr 1; ext v; rw [mm_comm v a b]; ring
    rw [e, key a b b ba.symm ba.symm (fun v => mm v c b * mm v c b) ((mm_cont c b).mul (mm_cont c b))
      (fun v z => by simp only [mm, Function.update_of_ne (Ne.symm hac), Function.update_of_ne ba.symm])]
    have e2 : ∫ v, mm v b b * (mm v c b * mm v c b) ∂law d = ∫ v, mm v c b * mm v c b * 1 ∂law d := by
      congr 1; ext v; rw [mm_self]; ring
    rw [e2, key2 b c bc]
    simp only [BB, if_true, if_neg hac]
    have : 1 / (d : ℝ) * (1 / d) = 1 / d ^ 2 := by field_simp
    rw [this]
    have : 0 ≤ 1 / (d : ℝ) ^ 3 := by positivity
    linarith
  · -- all distinct
    rw [key b a c ba bc (fun v => mm v a b' * mm v c b') ((mm_cont a b').mul (mm_cont c b'))
      (fun v z => by simp only [mm, Function.update_of_ne ba, Function.update_of_ne bc, Function.update_of_ne (Ne.symm hbb)])]
    have e : ∫ v, mm v a c * (mm v a b' * mm v c b') ∂law d = ∫ v, mm v a b' * mm v c b' * mm v a c ∂law d := by
      congr 1; ext v; ring
    rw [e, key b' a c b'a b'c (fun v => mm v a c) (mm_cont a c)
      (fun v z => by simp only [mm, Function.update_of_ne b'a, Function.update_of_ne b'c])]
    have e2 : ∫ v, mm v a c * mm v a c ∂law d = ∫ v, mm v a c * mm v a c * 1 ∂law d := by
      congr 1; ext v; ring
    rw [e2, key2 c a hac]
    simp only [BB, if_neg hac, if_neg hbb]
    have : 1 / (d : ℝ) * (1 / d * (1 / d)) = 1 / d ^ 3 := by field_simp
    rw [this]
    linarith

lemma frobT_cont {d : ℕ} : Continuous (frobT (d := d)) := by
  have : frobT (d := d) = fun v => ∑ p : Fin d × Fin d × Fin d × Fin d, tt v p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    funext frobT_expand
  rw [this]
  exact continuous_finsetSum _ fun p _ => tt_cont _ _ _ _

lemma frobT_nonneg {d : ℕ} (v : Fin d → UnitSphere d) : 0 ≤ frobT v := by
  unfold frobT; positivity

end G2

lemma frobT_int {d : ℕ} [NeZero d] : ∫ v, frobT v ∂law d ≤ 4 * d := by
  simp_rw [G2.frobT_expand]
  rw [integral_finsetSum _ (fun p _ => G2.integ _ (G2.tt_cont _ _ _ _)), ← G2.BB_sum]
  exact Finset.sum_le_sum fun p _ => G2.tt_bound _ _ _ _

lemma frobT_prob {d : ℕ} [NeZero d] (K : ℝ) (hK : 0 < K) :
    law d {v | K * d < frobT v} ≤ ENNReal.ofReal (4 / K) := by
  have hd : (0 : ℝ) < d := by have := NeZero.pos d; exact_mod_cast this
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := law d) (ae_of_all _ G2.frobT_nonneg)
    (G2.integ _ G2.frobT_cont) (K * d)
  have h2 := frobT_int (d := d)
  calc law d {v | K * d < frobT v} ≤ law d {v | K * d ≤ frobT v} := measure_mono fun v (hv : K * d < frobT v) => show K * d ≤ frobT v from le_of_lt hv
    _ = ENNReal.ofReal ((law d).real {v | K * d ≤ frobT v}) := (ofReal_measureReal (by finiteness)).symm
    _ ≤ ENNReal.ofReal (4 / K) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ hK]
        have : K * d * (law d).real {v | K * d ≤ frobT v} ≤ 4 * d := h1.trans h2
        nlinarith

/-! ### Group H: delocalisation of the diagonal of `P` -/

namespace H1

lemma householder {d : ℕ} (a : Fin d) (w : Fin d → ℝ) (hw : w ⬝ᵥ w = 1) :
    ∃ U : Matrix (Fin d) (Fin d) ℝ, Uᵀ = U ∧ U * U = 1 ∧ U *ᵥ w = Pi.single a 1 := by
  set q : Fin d → ℝ := Pi.single a 1 - w with hq
  set c : ℝ := q ⬝ᵥ q with hc
  set s : ℝ := 2 / c with hs
  have hsc : s * s * c = 2 * s := by
    by_cases h : c = 0
    · simp [hs, h]
    · rw [hs]; field_simp
  have hqw : q ⬝ᵥ w = - c / 2 := by
    have e1 : c = Pi.single a 1 ⬝ᵥ Pi.single a 1 - 2 * (Pi.single a 1 ⬝ᵥ w) + w ⬝ᵥ w := by
      rw [hc, hq]; simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm w (Pi.single a 1)]; ring
    have e2 : q ⬝ᵥ w = Pi.single a 1 ⬝ᵥ w - w ⬝ᵥ w := by rw [hq, sub_dotProduct]
    rw [e2]; rw [hw] at e1 ⊢
    simp only [single_dotProduct, one_mul, dotProduct_single, mul_one, Pi.single_eq_same] at e1 ⊢
    linarith
  refine ⟨1 - s • vecMulVec q q, ?_, ?_, ?_⟩
  · rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  · rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul, show s * s * q ⬝ᵥ q = 2 * s from hsc, two_mul, add_smul]
    abel
  · by_cases h0 : c = 0
    · have hq0 : q = 0 := dotProduct_self_eq_zero.1 h0
      have : w = Pi.single a 1 := by
        have := congrArg (fun x => Pi.single a 1 - x) hq0
        simpa [hq] using this
      rw [hq0, this]
      ext i
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    · rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hqw, op_smul_eq_smul, smul_smul]
      have : s * (-c / 2) = -1 := by rw [hs]; field_simp
      rw [this, neg_one_smul, sub_neg_eq_add, hq]
      abel

lemma GM_rot {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → EE d) :
    GM (fun a => ∑ b, U a b • g b) = U * GM g := by
  ext a k; simp [GM, Matrix.mul_apply]

lemma PG_rot {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (g : Fin d → EE d) : PG (fun a => ∑ b, U a b • g b) = U * PG g * Uᵀ := by
  unfold PG
  rw [GM_rot, transpose_mul, show U * GM g * ((GM g)ᵀ * Uᵀ) = U * (GM g * (GM g)ᵀ) * Uᵀ by
    simp only [Matrix.mul_assoc], Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv hU,
    inv_eq_left_inv hU']
  simp only [Matrix.mul_assoc]

lemma quad_conj {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ (A * B * Aᵀ) *ᵥ x = (Aᵀ *ᵥ x) ⬝ᵥ B *ᵥ (Aᵀ *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

end H1

lemma gauss_quad_rot (d : ℕ) (a : Fin d) (u : Fin d → ℝ) :
    ∫ g, ((u ⬝ᵥ PG g *ᵥ u) / trace (PG g)) ^ 4 ∂gaussPi d =
      (u ⬝ᵥ u) ^ 4 * ∫ g, (PG g a a / trace (PG g)) ^ 4 ∂gaussPi d := by
  by_cases hu : u = 0
  · subst hu; simp
  have hnn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  have hpos : 0 < u ⬝ᵥ u := lt_of_le_of_ne hnn (fun h => hu (dotProduct_self_eq_zero.1 h.symm))
  set r : ℝ := Real.sqrt (u ⬝ᵥ u) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hpos
  have hrr : r * r = u ⬝ᵥ u := Real.mul_self_sqrt hnn
  have hw : (r⁻¹ • u) ⬝ᵥ (r⁻¹ • u) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hrr]
    field_simp
  obtain ⟨U, hUt, hUU, hUw⟩ := H1.householder a (r⁻¹ • u) hw
  have hU1 : Uᵀ * U = 1 := by rw [hUt, hUU]
  have hU2 : U * Uᵀ = 1 := by rw [hUt, hUU]
  have hUu : Uᵀ *ᵥ u = r • Pi.single a 1 := by
    rw [hUt, ← hUw, mulVec_smul, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  set T : (Fin d → EE d) → (Fin d → EE d) := fun g a => ∑ b, U a b • g b with hT
  have hinv : Function.Involutive T := by
    intro g
    funext a
    simp only [hT, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, hUU, Matrix.one_apply, ite_smul, one_smul, zero_smul]
    simp
  have hTm : Measurable T := by
    have : Continuous T := by rw [hT]; fun_prop
    exact this.measurable
  let E : (Fin d → EE d) ≃ᵐ (Fin d → EE d) :=
    { toEquiv := Function.Involutive.toPerm T hinv, measurable_toFun := hTm, measurable_invFun := hTm }
  have hE : (⇑E : (Fin d → EE d) → (Fin d → EE d)) = T := rfl
  calc ∫ g, ((u ⬝ᵥ PG g *ᵥ u) / trace (PG g)) ^ 4 ∂gaussPi d
      = ∫ g, ((u ⬝ᵥ PG g *ᵥ u) / trace (PG g)) ^ 4 ∂(gaussPi d).map E := by
        rw [hE, gaussPi, hT, rot U hU1 hU2]
    _ = ∫ g, ((u ⬝ᵥ PG (E g) *ᵥ u) / trace (PG (E g))) ^ 4 ∂gaussPi d := integral_map_equiv E _
    _ = ∫ g, (u ⬝ᵥ u) ^ 4 * (PG g a a / trace (PG g)) ^ 4 ∂gaussPi d := by
        congr 1
        funext g
        rw [hE, hT, H1.PG_rot U hU1 hU2, H1.quad_conj, hUu, trace_mul_comm, ← Matrix.mul_assoc, hU1,
          Matrix.one_mul, mulVec_smul, ← hrr]
        simp only [dotProduct_smul, smul_dotProduct, mulVec_single_one, single_one_dotProduct, smul_eq_mul,
          col_apply, transpose_apply]
        ring
    _ = (u ⬝ᵥ u) ^ 4 * ∫ g, (PG g a a / trace (PG g)) ^ 4 ∂gaussPi d := integral_const_mul _ _

namespace H2

noncomputable def c8 : ℝ := ∫ x, x ^ 8 ∂gaussianReal 0 1

lemma c8_nonneg : 0 ≤ c8 := integral_nonneg fun x => by positivity

lemma inner8_int {d : ℕ} (r : EE d) :
    Integrable (fun u : EE d => (inner ℝ r u) ^ 8) (stdGaussian (EE d)) := by
  have h := (IsGaussian.memLp_dual (stdGaussian (EE d)) (innerSL ℝ r) 8 (by simp)).integrable_norm_pow'
  refine h.congr (ae_of_all _ fun u => ?_)
  simp [Real.norm_eq_abs, Even.pow_abs (by decide : Even 8)]

lemma inner8 {d : ℕ} (r : EE d) :
    ∫ u, (inner ℝ r u) ^ 8 ∂stdGaussian (EE d) = ‖r‖ ^ 8 * c8 := by
  by_cases hr : r = 0
  · subst hr; simp
  have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.2 hr
  set e : EE d := ‖r‖⁻¹ • r with he
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hre : ∀ u, inner ℝ r u = ‖r‖ * inner ℝ e u := by
    intro u; rw [he, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  simp_rw [hre, mul_pow]
  rw [integral_const_mul]
  obtain ⟨c, h1, h2⟩ := mom8 e he1
  rw [h1, h2, c8]

lemma jensen4 {ι : Type*} [Fintype ι] (w x : ι → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ j, w j * x j) ^ 4 ≤ (∑ j, w j) ^ 3 * ∑ j, w j * x j ^ 4 := by
  set T := ∑ j, w j with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => hw j
  rcases hT0.eq_or_lt with h | h
  · have hz : ∀ j, w j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw j)).1 h.symm j (Finset.mem_univ _)
    simp [hz]
  · have key := Real.pow_arith_mean_le_arith_mean_pow_of_even Finset.univ (fun j => w j / T) x
      (fun j _ => div_nonneg (hw j) h.le) (by rw [← Finset.sum_div, ← hT, div_self h.ne'])
      (n := 4) (by decide)
    simp_rw [div_mul_eq_mul_div] at key
    rw [← Finset.sum_div, ← Finset.sum_div, div_pow, div_le_div_iff₀ (by positivity) h] at key
    nlinarith [key]

lemma quad_spec {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.IsHermitian) (u : EE d) :
    (fun k => (u : EE d) k) ⬝ᵥ P *ᵥ (fun k => (u : EE d) k) =
      ∑ j, hP.eigenvalues j * (inner ℝ (hP.eigenvectorBasis j) u) ^ 2 := by
  set b := hP.eigenvectorBasis
  have hu : (fun k => (u : EE d) k) = ∑ j, inner ℝ (b j) u • ⇑(b j) := by
    conv_lhs => rw [← b.sum_repr' u]
    ext k; simp [Finset.sum_apply]
  have hd : ∀ j, (fun k => (u : EE d) k) ⬝ᵥ ⇑(b j) = inner ℝ (b j) u := by
    intro j; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
  conv_lhs => rw [hu]
  rw [mulVec_sum, ← hu, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_smul, hP.mulVec_eigenvectorBasis, dotProduct_smul, dotProduct_smul, hd]
  simp [smul_eq_mul]; ring

lemma quad_bounds {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.PosSemidef) (u : EE d) :
    0 ≤ (fun k => (u : EE d) k) ⬝ᵥ P *ᵥ (fun k => (u : EE d) k) ∧
    (fun k => (u : EE d) k) ⬝ᵥ P *ᵥ (fun k => (u : EE d) k) ≤ trace P * ‖u‖ ^ 2 := by
  rw [quad_spec P hP.1 u]
  have htr : trace P = ∑ j, hP.1.eigenvalues j := by simpa using hP.1.trace_eq_sum_eigenvalues
  have hev := hP.eigenvalues_nonneg
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hev j) (sq_nonneg _)
  · rw [htr, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hev j)
    have := abs_real_inner_le_norm (hP.1.eigenvectorBasis j) u
    rw [hP.1.eigenvectorBasis.orthonormal.1 j, one_mul] at this
    exact sq_le_sq.2 (this.trans (le_abs_self _))

lemma dot_self {d : ℕ} (u : EE d) : (fun k => (u : EE d) k) ⬝ᵥ (fun k => (u : EE d) k) = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

instance gaussPi_prob (d : ℕ) : IsProbabilityMeasure (gaussPi d) := by
  unfold gaussPi; infer_instance

lemma GM_cont {d : ℕ} : Continuous (GM (d := d)) := by
  refine continuous_pi fun a => continuous_pi fun k => ?_
  show Continuous fun g : Fin d → EE d => (g a : EE d) k
  fun_prop

lemma PG_meas {d : ℕ} (a b : Fin d) : Measurable fun g : Fin d → EE d => PG g a b := by
  have hc : Continuous fun g : Fin d → EE d => GM g * (GM g)ᵀ := GM_cont.matrix_mul GM_cont.matrix_transpose
  have : (fun g : Fin d → EE d => PG g a b) =
      fun g => ((GM g * (GM g)ᵀ).det)⁻¹ * (GM g * (GM g)ᵀ).adjugate a b := by
    ext g; rw [PG, Matrix.inv_def, Ring.inverse_eq_inv]; rfl
  rw [this]
  exact hc.matrix_det.measurable.inv.mul (hc.matrix_adjugate.matrix_elem a b).measurable

lemma PG_psd {d : ℕ} (g : Fin d → EE d) : (PG g).PosSemidef := by
  unfold PG
  apply Matrix.PosSemidef.inv
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose (GM g)

noncomputable def FF {d : ℕ} (u : EE d) (g : Fin d → EE d) : ℝ :=
  (((fun k => (u : EE d) k) ⬝ᵥ PG g *ᵥ (fun k => (u : EE d) k)) / trace (PG g)) ^ 4

lemma FF_le {d : ℕ} (u : EE d) (g : Fin d → EE d) : 0 ≤ FF u g ∧ FF u g ≤ ‖u‖ ^ 8 := by
  obtain ⟨h0, h1⟩ := quad_bounds (PG g) (PG_psd g) u
  have ht := (PG_psd g).trace_nonneg
  refine ⟨by unfold FF; positivity, ?_⟩
  unfold FF
  have : ((fun k => (u : EE d) k) ⬝ᵥ PG g *ᵥ (fun k => (u : EE d) k)) / trace (PG g) ≤ ‖u‖ ^ 2 := by
    rcases ht.eq_or_lt with h | h
    · rw [← h, div_zero]; positivity
    · rw [div_le_iff₀ h]; linarith
  calc _ ≤ (‖u‖ ^ 2) ^ 4 := pow_le_pow_left₀ (div_nonneg h0 ht) this 4
    _ = ‖u‖ ^ 8 := by ring

lemma FF_meas {d : ℕ} : Measurable (Function.uncurry (FF (d := d))) := by
  have hP : ∀ a b, Measurable fun p : EE d × (Fin d → EE d) => PG p.2 a b :=
    fun a b => (PG_meas a b).comp measurable_snd
  have hu : ∀ k, Measurable fun p : EE d × (Fin d → EE d) => (p.1 : EE d) k := fun k => by
    have : Continuous fun p : EE d × (Fin d → EE d) => (p.1 : EE d) k := by fun_prop
    exact this.measurable
  have e : Function.uncurry (FF (d := d)) = fun p => ((∑ k, (p.1 : EE d) k * ∑ l, PG p.2 k l * (p.1 : EE d) l) /
      ∑ k, PG p.2 k k) ^ 4 := by
    ext p; simp [Function.uncurry, FF, dotProduct, mulVec, trace]
  rw [e]
  refine Measurable.pow_const (Measurable.div ?_ ?_) 4
  · exact Finset.measurable_sum _ fun k _ => (hu k).mul (Finset.measurable_sum _ fun l _ => (hP k l).mul (hu l))
  · exact Finset.measurable_sum _ fun k _ => hP k k

lemma FF_int (d : ℕ) : Integrable (Function.uncurry (FF (d := d))) ((stdGaussian (EE d)).prod (gaussPi d)) := by
  have h8 : Integrable (fun u : EE d => ‖u‖ ^ 8) (stdGaussian (EE d)) :=
    (IsGaussian.memLp_id (stdGaussian (EE d)) 8 (by simp)).integrable_norm_pow'
  have hb := h8.comp_fst (gaussPi d)
  refine hb.mono' FF_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  show |FF p.1 p.2| ≤ _
  rw [abs_of_nonneg (FF_le p.1 p.2).1]
  exact (FF_le p.1 p.2).2

end H2

lemma gauss_quad_moment : ∃ c : ℝ, ∀ (d : ℕ) (P : Matrix (Fin d) (Fin d) ℝ), P.PosSemidef →
    ∫ u, ((fun k => (u : EE d) k) ⬝ᵥ P *ᵥ (fun k => (u : EE d) k)) ^ 4 ∂stdGaussian (EE d) ≤
      c * trace P ^ 4 := by
  refine ⟨H2.c8, fun d P hP => ?_⟩
  have hH := hP.1
  have htr : trace P = ∑ j, hH.eigenvalues j := by simpa using hH.trace_eq_sum_eigenvalues
  have hev : ∀ j, 0 ≤ hH.eigenvalues j := fun j => hP.eigenvalues_nonneg j
  have hpt : ∀ u : EE d, ((fun k => (u : EE d) k) ⬝ᵥ P *ᵥ (fun k => (u : EE d) k)) ^ 4 ≤
      (∑ j, hH.eigenvalues j) ^ 3 * ∑ j, hH.eigenvalues j * (inner ℝ (hH.eigenvectorBasis j) u) ^ 8 := by
    intro u
    rw [H2.quad_spec P hH u]
    have := H2.jensen4 hH.eigenvalues (fun j => (inner ℝ (hH.eigenvectorBasis j) u) ^ 2) hev
    simpa [← pow_mul] using this
  have hint : Integrable (fun u : EE d => (∑ j, hH.eigenvalues j) ^ 3 *
      ∑ j, hH.eigenvalues j * (inner ℝ (hH.eigenvectorBasis j) u) ^ 8) (stdGaussian (EE d)) :=
    (integrable_finset_sum _ fun j _ => (H2.inner8_int _).const_mul _).const_mul _
  calc _ ≤ ∫ u, (∑ j, hH.eigenvalues j) ^ 3 *
        ∑ j, hH.eigenvalues j * (inner ℝ (hH.eigenvectorBasis j) u) ^ 8 ∂stdGaussian (EE d) :=
        integral_mono_of_nonneg (ae_of_all _ fun u => by positivity) hint (ae_of_all _ hpt)
    _ = (∑ j, hH.eigenvalues j) ^ 3 * ∑ j, hH.eigenvalues j * H2.c8 := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => (H2.inner8_int _).const_mul _]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, H2.inner8, hH.eigenvectorBasis.orthonormal.1 j]
        ring
    _ = H2.c8 * trace P ^ 4 := by rw [htr, ← Finset.sum_mul]; ring

lemma gauss_norm8 (d : ℕ) : (d : ℝ) ^ 4 ≤ ∫ u, ‖u‖ ^ 8 ∂stdGaussian (EE d) := by
  have h8 : Integrable (fun u : EE d => ‖u‖ ^ 8) (stdGaussian (EE d)) :=
    (IsGaussian.memLp_id (stdGaussian (EE d)) 8 (by simp)).integrable_norm_pow'
  have h2 : Integrable (fun u : EE d => ‖u‖ ^ 2) (stdGaussian (EE d)) :=
    (IsGaussian.memLp_id (stdGaussian (EE d)) 2 (by simp)).integrable_norm_pow'
  have hsq : ∀ e : EE d, ∫ u, (inner ℝ e u) ^ 2 ∂stdGaussian (EE d) = ‖e‖ ^ 2 := by
    intro e
    have := covarianceBilin_apply (IsGaussian.memLp_two_id (μ := stdGaussian (EE d))) e e
    rw [covarianceBilin_stdGaussian] at this
    simp at this
    rw [← real_inner_self_eq_norm_sq]
    have h' : inner ℝ e e = ∫ u, inner ℝ e u * inner ℝ e u ∂stdGaussian (EE d) := this
    rw [h']; congr 1; ext u; ring
  have hn : ∫ u, ‖u‖ ^ 2 ∂stdGaussian (EE d) = d := by
    have e1 : (fun u : EE d => ‖u‖ ^ 2) = fun u => ∑ k, (inner ℝ (EuclideanSpace.single k (1:ℝ)) u) ^ 2 := by
      ext u; rw [EuclideanSpace.norm_sq_eq]; simp [EuclideanSpace.inner_single_left]
    rw [e1, integral_finsetSum]
    · simp [hsq]
    · intro k _
      exact (IsGaussian.memLp_dual (stdGaussian (EE d)) (innerSL ℝ (EuclideanSpace.single k (1:ℝ))) 2
        (by simp)).integrable_sq
  have hlow : ∀ u : EE d, (d:ℝ) ^ 4 + 4 * (d:ℝ) ^ 3 * (‖u‖ ^ 2 - d) ≤ ‖u‖ ^ 8 := by
    intro u
    have : ‖u‖ ^ 8 = (‖u‖ ^ 2) ^ 4 := by ring
    rw [this]
    nlinarith [sq_nonneg (‖u‖ ^ 2 - d), sq_nonneg (‖u‖ ^ 2 + d), sq_nonneg (d:ℝ),
      mul_nonneg (sq_nonneg (‖u‖ ^ 2 - d)) (add_nonneg (sq_nonneg (‖u‖ ^ 2 + d)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg (d:ℝ))))]
  have hi : Integrable (fun u : EE d => (d:ℝ) ^ 4 + 4 * (d:ℝ) ^ 3 * (‖u‖ ^ 2 - d)) (stdGaussian (EE d)) :=
    (integrable_const _).add ((h2.sub (integrable_const _)).const_mul _)
  calc (d:ℝ) ^ 4 = ∫ u, (d:ℝ) ^ 4 + 4 * (d:ℝ) ^ 3 * (‖u‖ ^ 2 - d) ∂stdGaussian (EE d) := by
        have hi2 : Integrable (fun u : EE d => 4 * (d:ℝ) ^ 3 * (‖u‖ ^ 2 - d)) (stdGaussian (EE d)) :=
          (h2.sub (integrable_const _)).const_mul _
        rw [integral_add (integrable_const _) hi2,
          integral_const_mul, integral_sub h2 (integrable_const _), hn]
        simp
    _ ≤ _ := integral_mono hi h8 hlow

lemma gauss_deloc : ∃ c : ℝ, ∀ d : ℕ, 0 < d →
    ∫ g, ∑ a, (PG g a a / trace (PG g)) ^ 4 ∂gaussPi d ≤ c / d ^ 3 := by
  obtain ⟨c, hc⟩ := gauss_quad_moment
  refine ⟨max c 0, fun d hd => ?_⟩
  set a0 : Fin d := ⟨0, hd⟩
  set I0 := ∫ g, (PG g a0 a0 / trace (PG g)) ^ 4 ∂gaussPi d with hI0
  have hfa : ∀ a, ∫ g, (PG g a a / trace (PG g)) ^ 4 ∂gaussPi d = I0 := by
    intro a
    have := gauss_quad_rot d a0 (Pi.single a 1)
    simpa using this
  have hint_a : ∀ a, Integrable (fun g => (PG g a a / trace (PG g)) ^ 4) (gaussPi d) := by
    intro a
    refine Integrable.of_bound (((H2.PG_meas a a).div (Finset.measurable_sum _ fun k _ => H2.PG_meas k k)).pow_const 4).aestronglyMeasurable 1 (ae_of_all _ fun g => ?_)
    have h0 : 0 ≤ PG g a a := (H2.PG_psd g).diag_nonneg
    have h1 : PG g a a ≤ trace (PG g) :=
      Finset.single_le_sum (f := fun k => PG g k k) (fun k _ => (H2.PG_psd g).diag_nonneg) (Finset.mem_univ a)
    have h2 : PG g a a / trace (PG g) ≤ 1 := div_le_one_of_le₀ h1 (h0.trans h1)
    have h3 : 0 ≤ PG g a a / trace (PG g) := div_nonneg h0 (h0.trans h1)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_one₀ h3 h2
  rw [integral_finsetSum _ fun a _ => hint_a a]
  simp_rw [hfa]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hI0n : 0 ≤ I0 := integral_nonneg fun g => by positivity
  have hinner : ∀ g : Fin d → EE d, ∫ u, H2.FF u g ∂stdGaussian (EE d) ≤ max c 0 := by
    intro g
    set t := trace (PG g) with ht
    have ht0 : 0 ≤ t := (H2.PG_psd g).trace_nonneg
    have hQ : (t⁻¹ • PG g).PosSemidef := (H2.PG_psd g).smul (inv_nonneg.2 ht0)
    have e : ∀ u : EE d, H2.FF u g = ((fun k => (u : EE d) k) ⬝ᵥ (t⁻¹ • PG g) *ᵥ (fun k => (u : EE d) k)) ^ 4 := by
      intro u
      simp only [H2.FF, smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_inv_mul, ← ht]
    simp_rw [e]
    refine (hc d _ hQ).trans ?_
    rw [trace_smul, smul_eq_mul, ← ht]
    rcases ht0.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [inv_mul_cancel₀ h.ne']; simp
  have hswap := integral_integral_swap (H2.FF_int d)
  have hL : ∫ u, ∫ g, H2.FF u g ∂gaussPi d ∂stdGaussian (EE d) = I0 * ∫ u, ‖u‖ ^ 8 ∂stdGaussian (EE d) := by
    rw [← integral_const_mul]
    congr 1; ext u
    show ∫ g, (((fun k => (u : EE d) k) ⬝ᵥ PG g *ᵥ (fun k => (u : EE d) k)) / trace (PG g)) ^ 4 ∂gaussPi d = _
    rw [gauss_quad_rot d a0, H2.dot_self]; ring
  have hR : ∫ g, ∫ u, H2.FF u g ∂stdGaussian (EE d) ∂gaussPi d ≤ max c 0 := by
    calc _ ≤ ∫ g, max c 0 ∂gaussPi d :=
          integral_mono_of_nonneg (ae_of_all _ fun g => integral_nonneg fun u => (H2.FF_le u g).1)
            (integrable_const _) (ae_of_all _ hinner)
      _ = max c 0 := by simp
  have key : (d:ℝ) ^ 4 * I0 ≤ max c 0 := by
    calc (d:ℝ) ^ 4 * I0 ≤ I0 * ∫ u, ‖u‖ ^ 8 ∂stdGaussian (EE d) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (gauss_norm8 d) hI0n
      _ = _ := by rw [← hL, hswap]
      _ ≤ _ := hR
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ (by positivity)]
  nlinarith [key]

namespace H3

lemma step {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : α → ℝ) (g : β → ℝ)
    (hf : ∀ k, k ≤ 4 → Integrable (fun a => f a ^ k) μ) (hg : ∀ k, k ≤ 4 → Integrable (fun b => g b ^ k) ν)
    (hf0 : ∫ a, f a ∂μ = 0) (hg0 : ∫ b, g b ∂ν = 0) :
    (∀ k, k ≤ 4 → Integrable (fun p : α × β => (f p.1 + g p.2) ^ k) (μ.prod ν)) ∧
    ∫ p, (f p.1 + g p.2) ∂(μ.prod ν) = 0 ∧
    ∫ p, (f p.1 + g p.2) ^ 2 ∂(μ.prod ν) = ∫ a, f a ^ 2 ∂μ + ∫ b, g b ^ 2 ∂ν ∧
    ∫ p, (f p.1 + g p.2) ^ 4 ∂(μ.prod ν) =
      ∫ a, f a ^ 4 ∂μ + 6 * (∫ a, f a ^ 2 ∂μ) * (∫ b, g b ^ 2 ∂ν) + ∫ b, g b ^ 4 ∂ν := by
  have hm : ∀ i j, i ≤ 4 → j ≤ 4 → Integrable (fun p : α × β => f p.1 ^ i * g p.2 ^ j) (μ.prod ν) :=
    fun i j hi hj => (hf i hi).mul_prod (hg j hj)
  have e : ∀ k, (fun p : α × β => (f p.1 + g p.2) ^ k) =
      fun p => ∑ m ∈ Finset.range (k + 1), f p.1 ^ m * g p.2 ^ (k - m) * (k.choose m : ℝ) := by
    intro k; ext p; rw [add_pow]
  have hint : ∀ k, k ≤ 4 → Integrable (fun p : α × β => (f p.1 + g p.2) ^ k) (μ.prod ν) := by
    intro k hk
    rw [e k]
    refine integrable_finset_sum _ fun m hm' => ?_
    have : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm')
    exact (hm m (k - m) (by omega) (by omega)).mul_const _
  have hval : ∀ k, k ≤ 4 → ∫ p, (f p.1 + g p.2) ^ k ∂(μ.prod ν) =
      ∑ m ∈ Finset.range (k + 1), (∫ a, f a ^ m ∂μ) * (∫ b, g b ^ (k - m) ∂ν) * (k.choose m : ℝ) := by
    intro k hk
    rw [e k, integral_finset_sum]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_mul_const, integral_prod_mul (fun a => f a ^ m) (fun b => g b ^ (k - m))]
    · intro m hm'
      have : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm')
      exact (hm m (k - m) (by omega) (by omega)).mul_const _
  refine ⟨hint, ?_, ?_, ?_⟩
  · have := hval 1 (by norm_num)
    simp only [pow_one] at this
    rw [this]; simp [Finset.sum_range_succ, hf0, hg0]
  · rw [hval 2 (by norm_num)]; simp [Finset.sum_range_succ, hf0, hg0]; ring
  · rw [hval 4 (by norm_num)]; simp [Finset.sum_range_succ, hf0, hg0, Nat.choose]; ring

noncomputable def Zs (n : ℕ) (x : Fin n → ℝ) : ℝ := ∑ i, (x i ^ 2 - 1)

lemma Zs_mom (m2 m4 : ℝ) (h1 : ∀ k, k ≤ 4 → Integrable (fun t : ℝ => (t ^ 2 - 1) ^ k) (gaussianReal 0 1))
    (h0 : ∫ t, (t ^ 2 - 1) ∂gaussianReal 0 1 = 0) (hm2 : ∫ t, (t ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = m2)
    (hm4 : ∫ t, (t ^ 2 - 1) ^ 4 ∂gaussianReal 0 1 = m4) (hm4' : 0 ≤ m4) :
    ∀ n : ℕ, (∀ k, k ≤ 4 → Integrable (fun x => Zs n x ^ k) (Measure.pi fun _ : Fin n => gaussianReal 0 1)) ∧
      ∫ x, Zs n x ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) = 0 ∧
      ∫ x, Zs n x ^ 2 ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) = n * m2 ∧
      ∫ x, Zs n x ^ 4 ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤ n * m4 + 3 * n ^ 2 * m2 ^ 2 := by
  intro n
  induction n with
  | zero =>
    have hz : ∀ x : Fin 0 → ℝ, Zs 0 x = 0 := fun x => by simp [Zs]
    simp only [hz]
    refine ⟨fun k _ => integrable_const _, ?_, ?_, ?_⟩ <;> simp
  | succ n ih =>
    obtain ⟨hi, h0', h2', h4'⟩ := ih
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n) with he
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) (Fin.last n)
    have hZ : ∀ x, Zs (n + 1) x = (fun p : ℝ × (Fin n → ℝ) => (p.1 ^ 2 - 1) + Zs n p.2) (e x) := by
      intro x
      simp only [Zs, Fin.sum_univ_castSucc, he, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
        Fin.removeNth, Fin.succAbove_last]
      rw [add_comm]
    obtain ⟨A, B, C, D⟩ := step (gaussianReal 0 1) (Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun t => t ^ 2 - 1) (Zs n) h1 hi h0 h0'
    have hk : ∀ k, (fun x => Zs (n + 1) x ^ k) =
        (fun p : ℝ × (Fin n → ℝ) => ((p.1 ^ 2 - 1) + Zs n p.2) ^ k) ∘ e := by
      intro k; ext x; simp only [Function.comp, hZ]
    have hI : ∀ k, ∫ x, Zs (n + 1) x ^ k ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) =
        ∫ p, ((p.1 ^ 2 - 1) + Zs n p.2) ^ k ∂((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
      intro k
      rw [← hmp.integral_comp' (f := e)]
      congr 1; ext x; rw [hZ]
    refine ⟨fun k hk' => ?_, ?_, ?_, ?_⟩
    · rw [hk k]; exact (hmp.integrable_comp_emb e.measurableEmbedding).2 (A k hk')
    · have := hI 1; simp only [pow_one] at this
      rw [this]; exact B
    · rw [hI 2, C, hm2, h2']; push_cast; ring
    · rw [hI 4, D, hm4, hm2, h2']
      push_cast
      nlinarith [sq_nonneg m2, h4', hm4']

lemma gpow (m : ℕ) : Integrable (fun t : ℝ => t ^ m) (gaussianReal 0 1) := by
  have h : MemLp id (m : ℝ≥0∞) (gaussianReal 0 1) := by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) (m : NNReal)
    simpa using this
  refine (h.integrable_norm_pow').mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  simp [norm_pow]

lemma gY (k : ℕ) (hk : k ≤ 4) : Integrable (fun t : ℝ => (t ^ 2 - 1) ^ k) (gaussianReal 0 1) := by
  interval_cases k
  · simp
  · refine ((gpow 2).sub (integrable_const (1:ℝ))).congr (ae_of_all _ fun t => ?_)
    simp
  · refine (((gpow 4).sub ((gpow 2).const_mul 2)).add (integrable_const (1:ℝ))).congr (ae_of_all _ fun t => ?_)
    simp; ring
  · refine ((((gpow 6).sub ((gpow 4).const_mul 3)).add ((gpow 2).const_mul 3)).sub (integrable_const (1:ℝ))).congr
      (ae_of_all _ fun t => ?_)
    simp; ring
  · refine (((((gpow 8).sub ((gpow 6).const_mul 4)).add ((gpow 4).const_mul 6)).sub ((gpow 2).const_mul 4)).add
      (integrable_const (1:ℝ))).congr (ae_of_all _ fun t => ?_)
    simp; ring

lemma gsq : ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := id) measurable_id.aemeasurable
    (by simp [integral_id_gaussianReal])
  rw [variance_id_gaussianReal] at h
  simpa using h.symm

lemma gY0 : ∫ t, (t ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
  rw [integral_sub (gpow 2) (integrable_const 1), gsq]; simp

lemma chi_tail_aux : ∃ c : ℝ, ∀ d : ℕ, 0 < d →
    stdGaussian (EE d) {x | ‖x‖ ^ 2 < d / 2 ∨ 2 * d < ‖x‖ ^ 2} ≤ ENNReal.ofReal (c / d ^ 2) := by
  set m2 := ∫ t, (t ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 with hm2
  set m4 := ∫ t, (t ^ 2 - 1) ^ 4 ∂gaussianReal 0 1 with hm4
  have hm4' : 0 ≤ m4 := integral_nonneg fun t => by positivity
  have hmom := Zs_mom m2 m4 gY gY0 rfl rfl hm4'
  refine ⟨16 * (m4 + 3 * m2 ^ 2), fun d hd => ?_⟩
  obtain ⟨hint, -, -, h4⟩ := hmom d
  have hS : MeasurableSet {x : EE d | ‖x‖ ^ 2 < d / 2 ∨ 2 * d < ‖x‖ ^ 2} := by
    have h1 : Measurable fun x : EE d => ‖x‖ ^ 2 := by fun_prop
    exact (measurableSet_lt h1 measurable_const).union (measurableSet_lt measurable_const h1)
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) hS]
  set π := Measure.pi fun _ : Fin d => gaussianReal 0 1 with hπ
  have hsub : (WithLp.toLp 2 : (Fin d → ℝ) → EE d) ⁻¹' {x : EE d | ‖x‖ ^ 2 < d / 2 ∨ 2 * d < ‖x‖ ^ 2} ⊆
      {x | ((d:ℝ) / 2) ^ 4 ≤ Zs d x ^ 4} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hx ⊢
    have hn : ‖(WithLp.toLp 2 x : EE d)‖ ^ 2 = Zs d x + d := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [Zs, Finset.sum_sub_distrib]
    rw [hn] at hx
    have ha : (d:ℝ) / 2 ≤ |Zs d x| := by
      rcases hx with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    calc ((d:ℝ) / 2) ^ 4 ≤ |Zs d x| ^ 4 := pow_le_pow_left₀ (by positivity) ha 4
      _ = Zs d x ^ 4 := (Even.pow_abs ⟨2, rfl⟩ _)
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := π) (ae_of_all _ fun x => by positivity) (hint 4 le_rfl)
    (((d:ℝ) / 2) ^ 4)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  calc π _ ≤ π {x | ((d:ℝ) / 2) ^ 4 ≤ Zs d x ^ 4} := measure_mono hsub
    _ = ENNReal.ofReal (π.real {x | ((d:ℝ) / 2) ^ 4 ≤ Zs d x ^ 4}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hr := hM.trans h4
      set r := π.real {x | ((d:ℝ) / 2) ^ 4 ≤ Zs d x ^ 4}
      rw [le_div_iff₀ (by positivity)]
      have h1 : (d:ℝ) * m4 ≤ d ^ 2 * m4 :=
        mul_le_mul_of_nonneg_right (by nlinarith : (d:ℝ) ≤ d ^ 2) hm4'
      have e : (d:ℝ) ^ 2 * (r * d ^ 2) = 16 * (((d:ℝ) / 2) ^ 4 * r) := by ring
      have : (d:ℝ) ^ 2 * (r * d ^ 2) ≤ d ^ 2 * (16 * (m4 + 3 * m2 ^ 2)) := by
        rw [e]; nlinarith
      exact le_of_mul_le_mul_left this (by positivity)

lemma PG_diag_nonneg {d : ℕ} (g : Fin d → EE d) (a : Fin d) : 0 ≤ PG g a a := by
  have h := (Matrix.posSemidef_self_mul_conjTranspose (GM g)).inv
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h.diag_nonneg

lemma PG_le_trace {d : ℕ} (g : Fin d → EE d) (a : Fin d) : PG g a a ≤ trace (PG g) :=
  Finset.single_le_sum (f := fun b => PG g b b) (fun b _ => PG_diag_nonneg g b) (Finset.mem_univ a)

lemma GMc3 {d : ℕ} : Continuous (GM (d := d)) := by
  refine continuous_pi fun a => continuous_pi fun k => ?_
  show Continuous fun g : Fin d → EE d => (g a) k
  fun_prop

lemma PGm3 {d : ℕ} (a b : Fin d) : Measurable fun g : Fin d → EE d => PG g a b := by
  have hc : Continuous fun g : Fin d → EE d => GM g * (GM g)ᵀ := GMc3.matrix_mul GMc3.matrix_transpose
  have : (fun g : Fin d → EE d => PG g a b) =
      fun g => ((GM g * (GM g)ᵀ).det)⁻¹ * (GM g * (GM g)ᵀ).adjugate a b := by
    ext g; rw [PG, Matrix.inv_def, Ring.inverse_eq_inv]; rfl
  rw [this]
  exact hc.matrix_det.measurable.inv.mul (hc.matrix_adjugate.matrix_elem a b).measurable

lemma X_meas {d : ℕ} : Measurable fun g : Fin d → EE d => ∑ a, (PG g a a / trace (PG g)) ^ 4 := by
  have ht : Measurable fun g : Fin d → EE d => trace (PG g) := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.measurable_sum _ fun b _ => PGm3 b b
  exact Finset.measurable_sum _ fun a _ => ((PGm3 a a).div ht).pow_const 4

lemma X_bound {d : ℕ} (g : Fin d → EE d) :
    0 ≤ ∑ a, (PG g a a / trace (PG g)) ^ 4 ∧ ∑ a, (PG g a a / trace (PG g)) ^ 4 ≤ d := by
  refine ⟨Finset.sum_nonneg fun a _ => by positivity, ?_⟩
  have : ∀ a, (PG g a a / trace (PG g)) ^ 4 ≤ 1 := by
    intro a
    have h0 := PG_diag_nonneg g a
    have h1 := PG_le_trace g a
    rcases (h0.trans h1).eq_or_lt with ht | ht
    · rw [← ht]; simp
    · exact pow_le_one₀ (div_nonneg h0 ht.le) ((div_le_one ht).2 h1)
  calc _ ≤ ∑ _a : Fin d, (1:ℝ) := Finset.sum_le_sum fun a _ => this a
    _ = d := by simp

lemma PP_nrm {d : ℕ} [NeZero d] (g : Fin d → EE d) (hg : ∀ a, g a ≠ 0) (a : Fin d) :
    PP (fun a => nrm (g a)) a a = ‖g a‖ ^ 2 * PG g a a := by
  set r : Fin d → ℝ := fun a => ‖g a‖ with hr
  have hrpos : ∀ a, r a ≠ 0 := fun a => norm_ne_zero_iff.2 (hg a)
  set D := Matrix.diagonal fun a => (r a)⁻¹ with hD
  have hV : VV (fun a => nrm (g a)) = D * GM g := by
    ext a k
    simp [VV, nrm_coe (hg a), GM, hD, Matrix.diagonal_mul, hr]
  have hDi : D⁻¹ = Matrix.diagonal r := by
    apply Matrix.inv_eq_left_inv
    rw [hD, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with b
    exact mul_inv_cancel₀ (hrpos b)
  have hDt : Dᵀ = D := Matrix.diagonal_transpose _
  have hM : MM (fun a => nrm (g a)) = D * (GM g * (GM g)ᵀ) * D := by
    rw [MM, hV, Matrix.transpose_mul, hDt]; simp only [Matrix.mul_assoc]
  have hP : PP (fun a => nrm (g a)) = Matrix.diagonal r * PG g * Matrix.diagonal r := by
    rw [PP, hM, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hDi, PG, Matrix.mul_assoc]
  rw [hP, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [hr]; ring

end H3

lemma chi_tail : ∃ c : ℝ, ∀ d : ℕ, 0 < d →
    stdGaussian (EE d) {x | ‖x‖ ^ 2 < d / 2 ∨ 2 * d < ‖x‖ ^ 2} ≤ ENNReal.ofReal (c / d ^ 2) := by
  exact H3.chi_tail_aux

lemma deloc_scale {d : ℕ} [NeZero d] (g : Fin d → EE d)
    (hg : ∀ a, (d : ℝ) / 2 ≤ ‖g a‖ ^ 2 ∧ ‖g a‖ ^ 2 ≤ 2 * d) :
    delocQ (fun a => nrm (g a)) ≤
      256 * trace (PP (fun a => nrm (g a))) ^ 4 * ∑ a, (PG g a a / trace (PG g)) ^ 4 := by
  have hd0 : (0:ℝ) < d := by have := NeZero.pos d; exact_mod_cast this
  have hne : ∀ a, g a ≠ 0 := by
    intro a h
    have := (hg a).1
    rw [h, norm_zero] at this
    linarith
  have hP := H3.PP_nrm g hne
  have hpg := H3.PG_diag_nonneg g
  set t := trace (PG g) with ht
  set S := ∑ a, PG g a a ^ 4 with hS
  have hdel : delocQ (fun a => nrm (g a)) ≤ (2 * d) ^ 4 * S := by
    rw [delocQ, hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hP, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hg a).2 4) (by positivity)
  have htr : (d : ℝ) / 2 * t ≤ trace (PP (fun a => nrm (g a))) := by
    rw [ht]
    simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, hP]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hg a).1 (hpg a)
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun a _ => hpg a
  rcases ht0.eq_or_lt with h0 | h0
  · -- all diagonal entries vanish
    have hz : ∀ a, PG g a a = 0 := fun a => le_antisymm (h0 ▸ H3.PG_le_trace g a) (hpg a)
    have : delocQ (fun a => nrm (g a)) = 0 := by simp [delocQ, hP, hz]
    rw [this]
    have := (H3.X_bound g).1
    positivity
  · have hX : ∑ a, (PG g a a / t) ^ 4 = S / t ^ 4 := by
      rw [hS, Finset.sum_div]; simp only [div_pow]
    rw [hX]
    have h4 : ((d : ℝ) / 2 * t) ^ 4 ≤ trace (PP (fun a => nrm (g a))) ^ 4 :=
      pow_le_pow_left₀ (by positivity) htr 4
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => by positivity
    calc delocQ (fun a => nrm (g a)) ≤ (2 * d) ^ 4 * S := hdel
      _ = 256 * ((d : ℝ) / 2 * t) ^ 4 * (S / t ^ 4) := by field_simp; ring
      _ ≤ _ := by gcongr

lemma deloc_prob : ∃ c : ℝ, 0 < c ∧ ∃ β : ℕ → ℝ, Tendsto β atTop (𝓝 0) ∧
    ∀ d : ℕ, 0 < d → ∀ L : ℝ, 0 < L →
      law d {v | L * c * trace (PP v) ^ 4 < (d : ℝ) ^ 3 * delocQ v} ≤
        ENNReal.ofReal (1 / L) + ENNReal.ofReal (β d) := by
  obtain ⟨c0, hc0⟩ := gauss_deloc
  obtain ⟨c1, hc1⟩ := chi_tail
  refine ⟨256 * max c0 1, by positivity, fun d => c1 / d, tendsto_const_div_atTop_nhds_zero_nat c1,
    fun d hd L hL => ?_⟩
  have : NeZero d := ⟨hd.ne'⟩
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  set m := max c0 1 with hm
  have hm0 : 0 < m := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hPm : ∀ a b, Measurable fun v : Fin d → UnitSphere d => PP v a b := fun a b => P_meas a b
  have htrm : Measurable fun v : Fin d → UnitSphere d => trace (PP v) := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.measurable_sum _ fun a _ => hPm a a
  have hdm : Measurable fun v : Fin d → UnitSphere d => delocQ v := by
    simp only [delocQ]
    exact Finset.measurable_sum _ fun a _ => (hPm a a).pow_const 4
  set S := {v : Fin d → UnitSphere d | L * (256 * m) * trace (PP v) ^ 4 < (d : ℝ) ^ 3 * delocQ v} with hS
  have hSm : MeasurableSet S :=
    measurableSet_lt (measurable_const.mul (htrm.pow_const 4)) (measurable_const.mul hdm)
  have hnm : Measurable fun (g : Fin d → EE d) (i : Fin d) => nrm (g i) :=
    measurable_pi_lambda _ fun i => nrm_meas.comp (measurable_pi_apply i)
  rw [← law_link, Measure.map_apply hnm hSm]
  set X : (Fin d → EE d) → ℝ := fun g => ∑ a, (PG g a a / trace (PG g)) ^ 4 with hX
  set B : Set (EE d) := {x | ‖x‖ ^ 2 < d / 2 ∨ 2 * d < ‖x‖ ^ 2} with hB
  have hBm : MeasurableSet B := by
    have h1 : Measurable fun x : EE d => ‖x‖ ^ 2 := by fun_prop
    exact (measurableSet_lt h1 measurable_const).union (measurableSet_lt measurable_const h1)
  set μ := Measure.pi fun _ : Fin d => stdGaussian (EE d) with hμ
  have hsub : (fun (g : Fin d → EE d) (i : Fin d) => nrm (g i)) ⁻¹' S ⊆
      {g | L * m / d ^ 3 ≤ X g} ∪ ⋃ a, (fun g : Fin d → EE d => g a) ⁻¹' B := by
    intro g hg
    by_cases hb : ∃ a, g a ∈ B
    · obtain ⟨a, ha⟩ := hb
      exact Or.inr (Set.mem_iUnion.2 ⟨a, ha⟩)
    left
    push Not at hb
    have hg' : ∀ a, (d : ℝ) / 2 ≤ ‖g a‖ ^ 2 ∧ ‖g a‖ ^ 2 ≤ 2 * d := by
      intro a
      have := hb a
      simp only [hB, Set.mem_setOf_eq, not_or, not_lt] at this
      exact this
    have hsc := deloc_scale g hg'
    have hgS : L * (256 * m) * trace (PP (fun i => nrm (g i))) ^ 4 <
        (d : ℝ) ^ 3 * delocQ (fun i => nrm (g i)) := hg
    set T := trace (PP (fun i => nrm (g i))) ^ 4 with hT
    have hT0 : 0 ≤ T := by positivity
    show L * m / d ^ 3 ≤ X g
    rw [div_le_iff₀ (by positivity)]
    by_contra hcon
    push Not at hcon
    have h1 : (d : ℝ) ^ 3 * delocQ (fun i => nrm (g i)) ≤ (d : ℝ) ^ 3 * (256 * T * X g) :=
      mul_le_mul_of_nonneg_left hsc (by positivity)
    have h2 : T * (X g * d ^ 3) ≤ T * (L * m) := mul_le_mul_of_nonneg_left hcon.le hT0
    nlinarith
  have hXi : Integrable X μ := by
    refine Integrable.of_bound H3.X_meas.aestronglyMeasurable d (ae_of_all _ fun g => ?_)
    obtain ⟨h0, h1⟩ := H3.X_bound g
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hMk := mul_meas_ge_le_integral_of_nonneg (μ := μ) (ae_of_all _ fun g => (H3.X_bound g).1) hXi (L * m / d ^ 3)
  have hint : ∫ g, X g ∂μ ≤ c0 / d ^ 3 := hc0 d hd
  have hA : μ {g | L * m / d ^ 3 ≤ X g} ≤ ENNReal.ofReal (1 / L) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    have h := hMk.trans hint
    have hc0m : c0 ≤ m := le_max_left _ _
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)] at h
    rw [le_div_iff₀ hL]
    have : μ.real {g | L * m / d ^ 3 ≤ X g} * L * m ≤ 1 * m := by nlinarith
    nlinarith
  have hBd : μ (⋃ a, (fun g : Fin d → EE d => g a) ⁻¹' B) ≤ ENNReal.ofReal (c1 / d) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    have he : ∀ a, μ ((fun g : Fin d → EE d => g a) ⁻¹' B) = stdGaussian (EE d) B :=
      fun a => (measurePreserving_eval _ a).measure_preimage hBm.nullMeasurableSet
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine le_trans (b := (d : ℝ≥0∞) * ENNReal.ofReal (c1 / d ^ 2)) (by gcongr; exact hc1 d hd) (le_of_eq ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hd0.le]
    congr 1; field_simp
  calc μ _ ≤ μ ({g | L * m / d ^ 3 ≤ X g} ∪ ⋃ a, (fun g : Fin d → EE d => g a) ⁻¹' B) := measure_mono hsub
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add hA hBd)

/-! ### Final assembly (complete) -/

lemma main_aux : Tendsto (fun d : ℕ => limsup (fun s : ℕ => failProb d s) atTop) atTop (𝓝 0) := by
  obtain ⟨c, hc, β, hβ, hdelp⟩ := deloc_prob
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr1
  set t : ℝ := min r 1 / 16 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 16 := by
    have := min_le_right r 1; rw [ht]; linarith
  have htr : 8 * t ≤ r := by
    have := min_le_left r 1; rw [ht]; linarith
  have htt : t ^ 2 ≤ t := by nlinarith
  set ε : ℝ := t ^ 2 / 2 with hε
  set C : ℝ := 1 + (1 / t) ^ 2 / (t / 8) ^ 2 with hC
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by rw [hε]; nlinarith
  have hC0 : 0 < C := by positivity
  have hC1 : 1 < C := by
    have : 0 < (1 / t) ^ 2 / (t / 8) ^ 2 := by positivity
    linarith
  have hCK : (1 / t) ^ 2 ≤ (t / 8) ^ 2 * (C - 1) := by
    rw [hC]; apply le_of_eq; field_simp; ring
  have hLc : 0 < 1 / t * c := by positivity
  have hev := thresholds ε C (1 / t) (1 / t * c) (4 / t) hε0 hC0 (by positivity) hLc (by positivity)
  have hβev : ∀ᶠ d in atTop, β d < t := hβ.eventually (gt_mem_nhds ht0)
  filter_upwards [hev, hβev, eventually_ge_atTop 2] with d hd hbd hd2
  obtain ⟨c1, c2, c3, c4⟩ := hd
  haveI : NeZero d := ⟨by omega⟩
  have hd0 : 0 < d := by omega
  set G : Set (Fin d → UnitSphere d) := {v | (VV v).det ≠ 0 ∧ v ∈ gapSet ⟨0, hd0⟩ ε ∧
    v ∉ badTr ⟨0, hd0⟩ C ∧ frobJ v ≤ 1 / t * den v ∧
    (d : ℝ) ^ 3 * delocQ v ≤ 1 / t * c * trace (PP v) ^ 4 ∧ frobT v ≤ 4 / t * d} with hG
  have h1 : limsup (fun s => failProb d s) atTop ≤ law d Gᶜ :=
    rev_fatou (law d) (fun s => failSet d s) (fun s => failSet_meas d s) G fun v hv =>
      good_eventually d hd0 v ε C (1 / t) (1 / t * c) (4 / t) hε0 hε1 hC0 (by positivity) hLc
        (by positivity) c1 c2 c3 c4 hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2
  have hsub : Gᶜ ⊆ {v | (VV v).det = 0} ∪ (gapSet ⟨0, hd0⟩ ε)ᶜ ∪ badTr ⟨0, hd0⟩ C ∪
      {v | 1 / t * den v < frobJ v} ∪ {v | 1 / t * c * trace (PP v) ^ 4 < (d : ℝ) ^ 3 * delocQ v} ∪
      {v | 4 / t * d < frobT v} := by
    intro v hv
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_compl_iff]
    by_contra hcon
    simp only [not_or, not_not, not_lt] at hcon
    refine hv ?_
    simp only [hG, Set.mem_setOf_eq]
    exact ⟨hcon.1.1.1.1.1, hcon.1.1.1.1.2, hcon.1.1.1.2, hcon.1.1.2, hcon.1.2, hcon.2⟩
  have hgp := gap_prob (by omega : 2 ≤ d) ⟨0, hd0⟩ ε (1 / t) hε0.le (by positivity)
  have hbp := badTr_prob ⟨0, hd0⟩ C (1 / t) (t / 8) hC1 (by positivity) (by positivity) hCK
  have hfp := frob_ratio_prob (d := d) (1 / t) (by positivity)
  have hdp := hdelp d hd0 (1 / t) (by positivity)
  have htp := frobT_prob (d := d) (4 / t) (by positivity)
  set u : ℝ≥0∞ := ENNReal.ofReal t with hu
  have e1 : 1 / (1 / t) ^ 2 = t ^ 2 := by field_simp
  have e2 : 2 * (ε * (1 / t)) = t := by rw [hε]; field_simp
  have e3 : 1 / (1 / t) = t := by field_simp
  have e4 : 4 / (4 / t) = t := by field_simp
  have e5 : 8 * (t / 8) = t := by ring
  have hg' : law d (gapSet ⟨0, hd0⟩ ε)ᶜ ≤ u + u :=
    hgp.trans (add_le_add (ENNReal.ofReal_le_ofReal (e1.trans_le htt)) (ENNReal.ofReal_le_ofReal e2.le))
  have hb' : law d (badTr ⟨0, hd0⟩ C) ≤ u + u :=
    hbp.trans (add_le_add (ENNReal.ofReal_le_ofReal (e1.trans_le htt)) (ENNReal.ofReal_le_ofReal e5.le))
  have hf' : law d {v | 1 / t * den v < frobJ v} ≤ u := hfp.trans (ENNReal.ofReal_le_ofReal e3.le)
  have hd' : law d {v | 1 / t * c * trace (PP v) ^ 4 < (d : ℝ) ^ 3 * delocQ v} ≤ u + u :=
    hdp.trans (add_le_add (ENNReal.ofReal_le_ofReal e3.le) (ENNReal.ofReal_le_ofReal hbd.le))
  have ht' : law d {v | 4 / t * d < frobT v} ≤ u := htp.trans (ENNReal.ofReal_le_ofReal e4.le)
  have h2 : law d Gᶜ ≤ ENNReal.ofReal r := by
    refine (measure_mono hsub).trans ?_
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add (measure_union_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl) le_rfl)
      le_rfl).trans ?_
    rw [det_null, zero_add]
    calc _ ≤ (u + u) + (u + u) + u + (u + u) + u :=
          add_le_add (add_le_add (add_le_add (add_le_add hg' hb') hf') hd') ht'
      _ = ENNReal.ofReal (8 * t) := by
          rw [ENNReal.ofReal_mul (by norm_num), hu, ENNReal.ofReal_ofNat]; ring
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal htr
  exact h1.trans (h2.trans hr2.le)

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_485413_large_power.main := OMA_H_O.main_aux
