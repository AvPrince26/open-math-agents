import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of mo-373510.R1.H2.R1.H2.R1.H1.R1.H2 (Density of rank-1 isotropic periods)

Given a symmetric nondegenerate integral bilinear form `B` on `ℝ^n` with a 3-dimensional
positive definite real subspace and a nonzero integral isotropic vector `e`, and any
nonempty open subset `U` of the period cone `Per`:
1. Pick `η₀ = x₀ + i y₀ ∈ U ∩ Per`. A 3×2 cross-product gives a positive vector in
   `W₀^⊥ = {x₀, y₀}^⊥`, and projecting `e` onto `W₀^⊥` gives a nonpositive vector, yielding
   a nonzero real isotropic vector `u₀ ∈ W₀^⊥`.
2. Stereographic projection from `e` shows rational isotropic vectors are dense in the real
   isotropic cone, yielding a primitive integral isotropic vector `α` whose ray approximates `u₀`.
3. Projecting `x₀, y₀` into `α^⊥` and Gram-Schmidt normalizing yields `η₁ = x₁ + i y₁ ∈ U ∩ Per ∩ α^⊥`.
4. The explicit quadratic parameterization `η(w) = (1 - B(w,w)/(4R)) x₁ + i (1 + B(w,w)/(4R)) y₁ + w`
   maps a neighborhood of `0` in `K = {α, x₁, y₁}^⊥` into `U ∩ Per ∩ α^⊥`. For every
   `β ∈ ℤ^n \ ℤ·α`, `{w ∈ K | B(β, η(w)) ≠ 0}` is open and dense in `K`, so by `BaireSpace K`
   their countable intersection meets the neighborhood of `0`.
-/

namespace OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H2

section Bilinear

variable {n : ℕ} (Q : Fin n → Fin n → ℤ)

private def B {R : Type} [CommRing R] (u v : Fin n → R) : R :=
  ∑ i, ∑ j, u i * (Q i j : R) * v j

private lemma B_symm {R : Type} [CommRing R] (hQ : ∀ i j, Q i j = Q j i) (u v : Fin n → R) :
    B Q u v = B Q v u := by
  unfold B
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hQ i j]
  ring

private lemma B_add_left {R : Type} [CommRing R] (u₁ u₂ v : Fin n → R) :
    B Q (u₁ + u₂) v = B Q u₁ v + B Q u₂ v := by
  unfold B
  simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma B_add_right {R : Type} [CommRing R] (u v₁ v₂ : Fin n → R) :
    B Q u (v₁ + v₂) = B Q u v₁ + B Q u v₂ := by
  unfold B
  simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma B_smul_left {R : Type} [CommRing R] (c : R) (u v : Fin n → R) :
    B Q (c • u) v = c * B Q u v := by
  unfold B
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma B_smul_right {R : Type} [CommRing R] (c : R) (u v : Fin n → R) :
    B Q u (c • v) = c * B Q u v := by
  unfold B
  simp_rw [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma B_sub_left {R : Type} [CommRing R] (u₁ u₂ v : Fin n → R) :
    B Q (u₁ - u₂) v = B Q u₁ v - B Q u₂ v := by
  unfold B
  simp_rw [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma B_sub_right {R : Type} [CommRing R] (u v₁ v₂ : Fin n → R) :
    B Q u (v₁ - v₂) = B Q u v₁ - B Q u v₂ := by
  unfold B
  simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma B_zero_left {R : Type} [CommRing R] (v : Fin n → R) : B Q 0 v = 0 := by
  unfold B; simp

private lemma B_zero_right {R : Type} [CommRing R] (u : Fin n → R) : B Q u 0 = 0 := by
  unfold B; simp

private lemma B_sum_left {R : Type} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → Fin n → R) (v : Fin n → R) :
    B Q (∑ k ∈ s, f k) v = ∑ k ∈ s, B Q (f k) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [B_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, B_add_left, ih]

private lemma B_cast_int_real (u v : Fin n → ℤ) :
    B Q (fun i => (u i : ℝ)) (fun i => (v i : ℝ)) = ((B (R := ℤ) Q u v : ℤ) : ℝ) := by
  unfold B; push_cast; rfl

private lemma B_cast_rat_real (u v : Fin n → ℚ) :
    B Q (fun i => (u i : ℝ)) (fun i => (v i : ℝ)) = ((B (R := ℚ) Q u v : ℚ) : ℝ) := by
  unfold B; push_cast; rfl

private lemma B_cast_int_rat (u v : Fin n → ℤ) :
    B Q (fun i => (u i : ℚ)) (fun i => (v i : ℚ)) = ((B (R := ℤ) Q u v : ℤ) : ℚ) := by
  unfold B; push_cast; rfl

private lemma B_cast_real_complex (u v : Fin n → ℝ) :
    B Q (fun i => (u i : ℂ)) (fun i => (v i : ℂ)) = ((B (R := ℝ) Q u v : ℝ) : ℂ) := by
  unfold B; push_cast; rfl

private lemma B_complex_split (hQ : ∀ i j, Q i j = Q j i) (x y : Fin n → ℝ) :
    let η : Fin n → ℂ := fun i => (x i : ℂ) + Complex.I * (y i : ℂ)
    B Q η η = ((B Q x x - B Q y y : ℝ) : ℂ) + Complex.I * ((2 * B Q x y : ℝ) : ℂ) ∧
    (B Q η (star η)).re = B Q x x + B Q y y := by
  intro η
  have hη : η = (fun i => (x i : ℂ)) + Complex.I • (fun i => (y i : ℂ)) := by
    ext i; simp [η]
  have hsη : star η = (fun i => (x i : ℂ)) - Complex.I • (fun i => (y i : ℂ)) := by
    ext i; simp [η, sub_eq_add_neg]
  have h1 : B Q η η = ((B Q x x - B Q y y : ℝ) : ℂ) + Complex.I * ((2 * B Q x y : ℝ) : ℂ) := by
    rw [hη, B_add_left, B_add_right, B_add_right, B_smul_left, B_smul_right, B_smul_right,
      B_smul_left, B_cast_real_complex, B_cast_real_complex, B_cast_real_complex,
      B_cast_real_complex, B_symm Q hQ y x]
    push_cast
    linear_combination ((B (R := ℝ) Q y y : ℝ) : ℂ) * Complex.I_sq
  have h2 : B Q η (star η) = ((B Q x x + B Q y y : ℝ) : ℂ) := by
    rw [hsη, hη, B_add_left, B_sub_right, B_sub_right, B_smul_left, B_smul_right, B_smul_right,
      B_smul_left, B_cast_real_complex, B_cast_real_complex, B_cast_real_complex,
      B_cast_real_complex, B_symm Q hQ y x]
    push_cast
    linear_combination -((B (R := ℝ) Q y y : ℝ) : ℂ) * Complex.I_sq
  refine ⟨h1, ?_⟩
  rw [h2, Complex.ofReal_re]

private lemma B_int_complex_split (β : Fin n → ℤ) (x y : Fin n → ℝ) :
    B Q (fun i => (β i : ℂ)) (fun i => (x i : ℂ) + Complex.I * (y i : ℂ)) =
      ((B Q (fun i => (β i : ℝ)) x : ℝ) : ℂ) +
      Complex.I * ((B Q (fun i => (β i : ℝ)) y : ℝ) : ℂ) := by
  have h : (fun i => (x i : ℂ) + Complex.I * (y i : ℂ)) =
      (fun i => (x i : ℂ)) + Complex.I • (fun i => (y i : ℂ)) := by
    ext i; simp
  have hβ : (fun i => (β i : ℂ)) = (fun i => ((β i : ℝ) : ℂ)) := by ext i; simp
  rw [h, hβ, B_add_right, B_smul_right, B_cast_real_complex, B_cast_real_complex]

private lemma continuous_B_real :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => B Q p.1 p.2) := by
  unfold B
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (((continuous_apply i).comp continuous_fst).mul continuous_const).mul
    ((continuous_apply j).comp continuous_snd)

private lemma continuous_B_complex :
    Continuous (fun p : (Fin n → ℂ) × (Fin n → ℂ) => B Q p.1 p.2) := by
  unfold B
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (((continuous_apply i).comp continuous_fst).mul continuous_const).mul
    ((continuous_apply j).comp continuous_snd)

/-! ### Step 1: Real isotropic vector orthogonal to a positive 2-plane -/

private lemma exists_nonzero_orth_2 (a b : Fin 3 → ℝ) :
    ∃ c : Fin 3 → ℝ, c ≠ 0 ∧ (∑ k : Fin 3, c k * a k = 0) ∧ (∑ k : Fin 3, c k * b k = 0) := by
  let c : Fin 3 → ℝ := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
  by_cases hc : c ≠ 0
  · refine ⟨c, hc, ?_, ?_⟩
    · simp only [Fin.sum_univ_three, c, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    · simp only [Fin.sum_univ_three, c, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  · push Not at hc
    have hc0 : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [c] using congrFun hc 0
    have hc1 : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [c] using congrFun hc 1
    have hc2 : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [c] using congrFun hc 2
    by_cases ha0 : a 0 ≠ 0
    · refine ⟨![-a 1, a 0, 0], ?_, ?_, ?_⟩
      · intro h; exact ha0 (by simpa using congrFun h 1)
      · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
      · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linarith
    · by_cases ha1 : a 1 ≠ 0
      · refine ⟨![a 1, -a 0, 0], ?_, ?_, ?_⟩
        · intro h; exact ha1 (by simpa using congrFun h 0)
        · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
        · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linarith
      · by_cases ha2 : a 2 ≠ 0
        · refine ⟨![a 2, 0, -a 0], ?_, ?_, ?_⟩
          · intro h; exact ha2 (by simpa using congrFun h 0)
          · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
          · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linarith
        · push Not at ha0 ha1 ha2
          by_cases hb0 : b 0 ≠ 0
          · refine ⟨![-b 1, b 0, 0], ?_, ?_, ?_⟩
            · intro h; exact hb0 (by simpa using congrFun h 1)
            · simp [Fin.sum_univ_three, ha0, ha1, ha2]
            · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
          · refine ⟨![1, 0, 0], ?_, ?_, ?_⟩
            · intro h; exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h (0 : Fin 3))
            · simp [Fin.sum_univ_three, ha0, ha1, ha2]
            · push Not at hb0; simp [Fin.sum_univ_three, hb0]

private lemma exists_real_isotropic_orth (hQ : ∀ i j, Q i j = Q j i)
    (hpos : ∃ p : Fin 3 → Fin n → ℝ, ∀ c : Fin 3 → ℝ, c ≠ 0 →
      0 < B Q (∑ k, c k • p k) (∑ k, c k • p k))
    (eR : Fin n → ℝ) (he0 : eR ≠ 0) (heB : B Q eR eR = 0)
    (x₀ y₀ : Fin n → ℝ) (hR : 0 < B Q x₀ x₀) (hxy_eq : B Q y₀ y₀ = B Q x₀ x₀)
    (hxy : B Q x₀ y₀ = 0) :
    ∃ u₀ : Fin n → ℝ, u₀ ≠ 0 ∧ B Q u₀ u₀ = 0 ∧ B Q u₀ x₀ = 0 ∧ B Q u₀ y₀ = 0 := by
  obtain ⟨p, hp⟩ := hpos
  obtain ⟨c, hc_ne, hcx, hcy⟩ := exists_nonzero_orth_2 (fun k => B Q (p k) x₀) (fun k => B Q (p k) y₀)
  let vp : Fin n → ℝ := ∑ k : Fin 3, c k • p k
  have hvp_pos : 0 < B Q vp vp := hp c hc_ne
  have hvp_x : B Q vp x₀ = 0 := by
    dsimp only [vp]; rw [B_sum_left]
    simpa [B_smul_left] using hcx
  have hvp_y : B Q vp y₀ = 0 := by
    dsimp only [vp]; rw [B_sum_left]
    simpa [B_smul_left] using hcy
  set R := B Q x₀ x₀
  have hR_ne : R ≠ 0 := hR.ne'
  let vn : Fin n → ℝ := eR - (B Q eR x₀ / R) • x₀ - (B Q eR y₀ / R) • y₀
  have hvn_x : B Q vn x₀ = 0 := by
    dsimp only [vn]
    rw [B_sub_left, B_sub_left, B_smul_left, B_smul_left, B_symm Q hQ y₀ x₀, hxy]
    field_simp
    ring
  have hvn_y : B Q vn y₀ = 0 := by
    dsimp only [vn]
    rw [B_sub_left, B_sub_left, B_smul_left, B_smul_left, hxy, hxy_eq]
    field_simp
    ring
  have hvn_sq : B Q vn vn = -((B Q eR x₀ ^ 2 + B Q eR y₀ ^ 2) / R) := by
    have h1 : B Q vn vn = B Q vn eR - (B Q eR x₀ / R) * B Q vn x₀ - (B Q eR y₀ / R) * B Q vn y₀ := by
      conv_lhs => rhs; dsimp only [vn]
      rw [B_sub_right, B_sub_right, B_smul_right, B_smul_right]
    rw [h1, hvn_x, hvn_y, mul_zero, mul_zero, sub_zero, sub_zero]
    dsimp only [vn]
    rw [B_sub_left, B_sub_left, B_smul_left, B_smul_left, heB, B_symm Q hQ x₀ eR, B_symm Q hQ y₀ eR]
    field_simp
    ring
  by_cases h0 : B Q eR x₀ = 0 ∧ B Q eR y₀ = 0
  · exact ⟨eR, he0, heB, h0.1, h0.2⟩
  · have hvn_neg : B Q vn vn < 0 := by
      rw [hvn_sq]
      have hnum : 0 < B Q eR x₀ ^ 2 + B Q eR y₀ ^ 2 := by
        by_contra hle
        push Not at hle
        have hx0 : B Q eR x₀ = 0 := by nlinarith [sq_nonneg (B Q eR x₀), sq_nonneg (B Q eR y₀)]
        have hy0 : B Q eR y₀ = 0 := by nlinarith [sq_nonneg (B Q eR x₀), sq_nonneg (B Q eR y₀)]
        exact h0 ⟨hx0, hy0⟩
      exact neg_lt_zero.mpr (div_pos hnum hR)
    set A := B Q vp vp
    set C := B Q vp vn
    set D := B Q vn vn
    have hdisc : 0 ≤ C ^ 2 - A * D := by nlinarith
    set t := (-C + Real.sqrt (C ^ 2 - A * D)) / A
    let u₀ := t • vp + vn
    have hu_sq : B Q u₀ u₀ = 0 := by
      dsimp only [u₀]
      rw [B_add_left, B_add_right, B_add_right, B_smul_left, B_smul_right, B_smul_right,
        B_smul_left, B_symm Q hQ vn vp]
      have hsq : Real.sqrt (C ^ 2 - A * D) ^ 2 = C ^ 2 - A * D := Real.sq_sqrt hdisc
      have hA_ne : A ≠ 0 := hvp_pos.ne'
      have hpoly : A * t ^ 2 + 2 * C * t + D = 0 := by
        dsimp only [t]
        field_simp
        nlinarith
      linarith
    have hu_ne : u₀ ≠ 0 := by
      intro hzero
      have hvn_eq : vn = (-t) • vp := by
        ext i
        have hi := congrFun hzero i
        simp only [u₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        simp only [Pi.smul_apply, smul_eq_mul]
        linarith
      have hD_nn : 0 ≤ D := by
        change 0 ≤ B Q vn vn
        rw [hvn_eq, B_smul_left, B_smul_right]
        nlinarith [sq_nonneg t]
      linarith
    refine ⟨u₀, hu_ne, hu_sq, ?_, ?_⟩
    · dsimp only [u₀]; rw [B_add_left, B_smul_left, hvp_x, hvn_x]; ring
    · dsimp only [u₀]; rw [B_add_left, B_smul_left, hvp_y, hvn_y]; ring

/-! ### Step 2: Rational and primitive integral isotropic approximation -/

private lemma exists_rat_close (u : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Fin n → ℚ, ∀ i, |(q i : ℝ) - u i| < ε := by
  have h : ∀ i : Fin n, ∃ r : ℚ, |(r : ℝ) - u i| < ε := by
    intro i
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show u i - ε < u i + ε by linarith)
    exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using h
  exact ⟨q, hq⟩

private lemma exists_rat_isotropic_close_of_ne_zero (hQ : ∀ i j, Q i j = Q j i)
    (e : Fin n → ℤ) (heB : B Q e e = 0)
    (u : Fin n → ℝ) (hu_ne : u ≠ 0) (huB : B Q u u = 0)
    (heu : B Q (fun i => (e i : ℝ)) u ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Fin n → ℚ, q ≠ 0 ∧ B Q q q = 0 ∧ ∀ i, |(q i : ℝ) - u i| < δ := by
  let eR : Fin n → ℝ := fun i => (e i : ℝ)
  let eQ : Fin n → ℚ := fun i => (e i : ℚ)
  have heR_sq : B Q eR eR = 0 := by rw [B_cast_int_real, heB]; simp
  have heQ_sq : B Q eQ eQ = 0 := by rw [B_cast_int_rat, heB]; simp
  let F : (Fin n → ℝ) → (Fin n → ℝ) := fun w =>
    w - (B Q w w / (2 * B Q eR w)) • eR
  have hFu : F u = u := by
    dsimp only [F]; rw [huB, zero_div, zero_smul, sub_zero]
  have hF_cont : ContinuousAt F u := by
    have hBww : Continuous (fun w : Fin n → ℝ => B Q w w) :=
      (continuous_B_real Q).comp (continuous_id.prodMk continuous_id)
    have hBew : Continuous (fun w : Fin n → ℝ => 2 * B Q eR w) :=
      continuous_const.mul ((continuous_B_real Q).comp (continuous_const.prodMk continuous_id))
    have hdiv : ContinuousAt (fun w : Fin n → ℝ => B Q w w / (2 * B Q eR w)) u :=
      hBww.continuousAt.div hBew.continuousAt (mul_ne_zero two_ne_zero heu)
    exact continuous_id.continuousAt.sub (hdiv.smul continuous_const.continuousAt)
  have hBe_cont : ContinuousAt (fun w : Fin n → ℝ => B Q eR w) u :=
    ((continuous_B_real Q).comp (continuous_const.prodMk continuous_id)).continuousAt
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, u i₀ ≠ 0 := Function.ne_iff.mp hu_ne
  set δ' := min δ (|u i₀| / 2)
  have hδ' : 0 < δ' := lt_min hδ (half_pos (abs_pos.mpr hi₀))
  have hopen1 : {w : Fin n → ℝ | ∀ i, |F w i - u i| < δ'} ∈ nhds u := by
    have hset : {w : Fin n → ℝ | ∀ i, |F w i - u i| < δ'} =
        F ⁻¹' {v : Fin n → ℝ | ∀ i, |v i - u i| < δ'} := rfl
    rw [hset]
    apply hF_cont.preimage_mem_nhds
    rw [hFu]
    refine IsOpen.mem_nhds ?_ (by intro i; simpa using hδ')
    have : {v : Fin n → ℝ | ∀ i, |v i - u i| < δ'} =
        ⋂ i : Fin n, {v : Fin n → ℝ | |v i - u i| < δ'} := by ext v; simp
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    exact isOpen_lt (((continuous_apply i).sub continuous_const).abs) continuous_const
  have hopen2 : {w : Fin n → ℝ | B Q eR w ≠ 0} ∈ nhds u :=
    (isOpen_ne.preimage ((continuous_B_real Q).comp
      (continuous_const.prodMk continuous_id))).mem_nhds heu
  have hmem := Filter.inter_mem hopen1 hopen2
  rw [Metric.mem_nhds_iff] at hmem
  obtain ⟨ε, hε, hball⟩ := hmem
  obtain ⟨w, hw⟩ := exists_rat_close u hε
  have hw_ball : (fun i => (w i : ℝ)) ∈ Metric.ball u ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    simpa [Real.dist_eq] using hw i
  obtain ⟨hF_close, hBew_ne⟩ := hball hw_ball
  have hBewQ_ne : B Q eQ w ≠ 0 := by
    intro h0
    apply hBew_ne
    have : B Q eR (fun i => (w i : ℝ)) = ((B (R := ℚ) Q eQ w : ℚ) : ℝ) := by
      convert B_cast_rat_real Q eQ w using 2
      ext i; simp [eR, eQ]
    rw [this, h0, Rat.cast_zero]
  let q : Fin n → ℚ := w - (B Q w w / (2 * B Q eQ w)) • eQ
  have hqR : (fun i => (q i : ℝ)) = F (fun i => (w i : ℝ)) := by
    ext i
    simp only [q, F, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_div, Rat.cast_ofNat]
    have h1 : ((B (R := ℚ) Q w w : ℚ) : ℝ) = B Q (fun i => (w i : ℝ)) (fun i => (w i : ℝ)) :=
      (B_cast_rat_real Q w w).symm
    have h2 : ((B (R := ℚ) Q eQ w : ℚ) : ℝ) = B Q eR (fun i => (w i : ℝ)) := by
      simpa [eQ, eR] using (B_cast_rat_real Q eQ w).symm
    rw [h1, h2]
    simp [eQ, eR]
  have hq_sq : B Q q q = 0 := by
    dsimp only [q]
    rw [B_sub_left, B_sub_right, B_sub_right, B_smul_left, B_smul_right, B_smul_right,
      B_smul_left, heQ_sq, B_symm Q hQ w eQ]
    field_simp [hBewQ_ne]
    ring
  have hq_close : ∀ i, |(q i : ℝ) - u i| < δ' := by
    intro i; rw [congrFun hqR i]; exact hF_close i
  have hq_ne : q ≠ 0 := by
    intro h0
    have h := hq_close i₀
    rw [h0] at h
    simp only [Pi.zero_apply, Rat.cast_zero, zero_sub, abs_neg] at h
    have : δ' ≤ |u i₀| / 2 := min_le_right _ _
    linarith [abs_pos.mpr hi₀]
  exact ⟨q, hq_ne, hq_sq, fun i => lt_of_lt_of_le (hq_close i) (min_le_left _ _)⟩

private lemma exists_rat_isotropic_close (hQ : ∀ i j, Q i j = Q j i)
    (hnondeg : ∀ v : Fin n → ℝ, (∀ w, B Q v w = 0) → v = 0)
    (e : Fin n → ℤ) (he0 : e ≠ 0) (heB : B Q e e = 0)
    (u₀ : Fin n → ℝ) (hu₀_ne : u₀ ≠ 0) (hu₀_sq : B Q u₀ u₀ = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Fin n → ℚ, q ≠ 0 ∧ B Q q q = 0 ∧ ∀ i, |(q i : ℝ) - u₀ i| < δ := by
  let eR : Fin n → ℝ := fun i => (e i : ℝ)
  have heR_ne : eR ≠ 0 := by
    intro h; apply he0; ext i
    exact Int.cast_eq_zero.mp (congrFun h i)
  have heR_sq : B Q eR eR = 0 := by rw [B_cast_int_real, heB]; simp
  by_cases hdep : ∃ c : ℝ, u₀ = c • eR
  · obtain ⟨c, rfl⟩ := hdep
    have hc_ne : c ≠ 0 := by
      intro hc; rw [hc, zero_smul] at hu₀_ne; exact hu₀_ne rfl
    set M : ℝ := (∑ i : Fin n, |eR i|) + 1
    have hM : 0 < M := by positivity
    set ε := min (δ / M) (|c| / 2)
    have hε : 0 < ε := lt_min (div_pos hδ hM) (half_pos (abs_pos.mpr hc_ne))
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show c - ε < c + ε by linarith)
    have hr_abs : |(r : ℝ) - c| < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hr_ne : r ≠ 0 := by
      intro h0; rw [h0, Rat.cast_zero, zero_sub, abs_neg] at hr_abs
      have : ε ≤ |c| / 2 := min_le_right _ _
      linarith [abs_pos.mpr hc_ne]
    let q : Fin n → ℚ := r • (fun i => (e i : ℚ))
    refine ⟨q, ?_, ?_, ?_⟩
    · intro h0
      apply he0; ext i
      have hi := congrFun h0 i
      simp only [q, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
      rcases hi with h | h
      · exact absurd h hr_ne
      · exact_mod_cast h
    · dsimp only [q]; rw [B_smul_left, B_smul_right, B_cast_int_rat, heB]; simp
    · intro i
      have hle : |eR i| < M := by
        have h1 : |eR i| ≤ ∑ j : Fin n, |eR j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (eR j)) (Finset.mem_univ i)
        linarith
      have heq : (q i : ℝ) - (c • eR) i = ((r : ℝ) - c) * eR i := by
        simp [q, eR]; ring
      rw [heq, abs_mul]
      calc |(r : ℝ) - c| * |eR i|
          ≤ ε * |eR i| := mul_le_mul_of_nonneg_right hr_abs.le (abs_nonneg _)
        _ ≤ (δ / M) * |eR i| := mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
        _ < (δ / M) * M := mul_lt_mul_of_pos_left hle (div_pos hδ hM)
        _ = δ := div_mul_cancel₀ δ hM.ne'
  · by_cases heu : B Q eR u₀ ≠ 0
    · exact exists_rat_isotropic_close_of_ne_zero Q hQ e heB u₀ hu₀_ne hu₀_sq heu hδ
    · push Not at heu
      -- Find z with B eR z ≠ 0 and B u₀ z = 0
      have hz_ex : ∃ z : Fin n → ℝ, B Q eR z ≠ 0 ∧ B Q u₀ z = 0 := by
        have h1 : ∃ z₁, B Q eR z₁ ≠ 0 := by
          by_contra hall; push Not at hall; exact heR_ne (hnondeg eR hall)
        obtain ⟨z₁, hz₁⟩ := h1
        by_cases hu1 : B Q u₀ z₁ = 0
        · exact ⟨z₁, hz₁, hu1⟩
        · let w0 : Fin n → ℝ := B Q u₀ z₁ • eR - B Q eR z₁ • u₀
          have hw0_ne : w0 ≠ 0 := by
            intro h0
            apply hdep
            refine ⟨B Q u₀ z₁ / B Q eR z₁, ?_⟩
            ext i
            have hi := congrFun h0 i
            simp only [w0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
            simp only [Pi.smul_apply, smul_eq_mul]
            field_simp [hz₁]
            linarith
          have h2 : ∃ z₂, B Q w0 z₂ ≠ 0 := by
            by_contra hall; push Not at hall; exact hw0_ne (hnondeg w0 hall)
          obtain ⟨z₂, hz₂⟩ := h2
          let z : Fin n → ℝ := B Q u₀ z₂ • z₁ - B Q u₀ z₁ • z₂
          refine ⟨z, ?_, ?_⟩
          · intro h0
            apply hz₂
            dsimp only [w0]
            rw [B_sub_left, B_smul_left, B_smul_left]
            dsimp only [z] at h0
            rw [B_sub_right, B_smul_right, B_smul_right] at h0
            linarith
          · dsimp only [z]
            rw [B_sub_right, B_smul_right, B_smul_right]
            ring
      obtain ⟨z, hBez, hBuz⟩ := hz_ex
      let dvec : Fin n → ℝ := z - (B Q z z / (2 * B Q eR z)) • eR
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, u₀ i₀ ≠ 0 := Function.ne_iff.mp hu₀_ne
      set M : ℝ := (∑ i : Fin n, |dvec i|) + 1
      have hM : 0 < M := by positivity
      set ε := min (δ / (2 * M)) (|u₀ i₀| / (2 * M))
      have hε : 0 < ε := lt_min (div_pos hδ (by positivity)) (div_pos (abs_pos.mpr hi₀) (by positivity))
      let u₁ : Fin n → ℝ := u₀ + ε • dvec
      have hu₁_sq : B Q u₁ u₁ = 0 := by
        dsimp only [u₁, dvec]
        have h1 : B Q u₀ (z - (B Q z z / (2 * B Q eR z)) • eR) = 0 := by
          rw [B_sub_right, B_smul_right, hBuz, B_symm Q hQ u₀ eR, heu]; ring
        have h2 : B Q (z - (B Q z z / (2 * B Q eR z)) • eR) (z - (B Q z z / (2 * B Q eR z)) • eR) = 0 := by
          rw [B_sub_left, B_sub_right, B_sub_right, B_smul_left, B_smul_right, B_smul_right,
            B_smul_left, heR_sq, B_symm Q hQ z eR]
          field_simp [hBez]
          ring
        rw [B_add_left, B_add_right, B_add_right, B_smul_left, B_smul_right, B_smul_right,
          B_smul_left, hu₀_sq, B_symm Q hQ _ u₀, h1, h2]
        ring
      have hBeu₁ : B Q eR u₁ ≠ 0 := by
        dsimp only [u₁, dvec]
        rw [B_add_right, B_smul_right, B_sub_right, B_smul_right, heu, heR_sq]
        simp [mul_ne_zero hε.ne' hBez]
      have hu₁_close : ∀ i, |u₁ i - u₀ i| < min (δ / 2) (|u₀ i₀| / 2) := by
        intro i
        have hle : |dvec i| < M := by
          have := Finset.single_le_sum (fun j _ => abs_nonneg (dvec j)) (Finset.mem_univ i)
          linarith
        have heq : u₁ i - u₀ i = ε * dvec i := by simp [u₁]
        rw [heq, abs_mul, abs_of_pos hε]
        refine lt_min ?_ ?_
        · calc ε * |dvec i| ≤ (δ / (2 * M)) * |dvec i| :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
            _ < (δ / (2 * M)) * M := mul_lt_mul_of_pos_left hle (div_pos hδ (by positivity))
            _ = δ / 2 := by field_simp
        · calc ε * |dvec i| ≤ (|u₀ i₀| / (2 * M)) * |dvec i| :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
            _ < (|u₀ i₀| / (2 * M)) * M :=
                mul_lt_mul_of_pos_left hle (div_pos (abs_pos.mpr hi₀) (by positivity))
            _ = |u₀ i₀| / 2 := by field_simp
      have hu₁_ne : u₁ ≠ 0 := by
        intro h0
        have h := lt_of_lt_of_le (hu₁_close i₀) (min_le_right _ _)
        rw [h0] at h
        simp only [Pi.zero_apply, zero_sub, abs_neg] at h
        linarith [abs_pos.mpr hi₀]
      obtain ⟨q, hq_ne, hq_sq, hq_close⟩ :=
        exists_rat_isotropic_close_of_ne_zero Q hQ e heB u₁ hu₁_ne hu₁_sq hBeu₁ (half_pos hδ)
      refine ⟨q, hq_ne, hq_sq, fun i => ?_⟩
      have h1 := hq_close i
      have h2 := lt_of_lt_of_le (hu₁_close i) (min_le_left _ _)
      have htri : |(q i : ℝ) - u₀ i| ≤ |(q i : ℝ) - u₁ i| + |u₁ i - u₀ i| := by
        have : (q i : ℝ) - u₀ i = ((q i : ℝ) - u₁ i) + (u₁ i - u₀ i) := by ring
        rw [this]; exact abs_add_le _ _
      linarith

private lemma primitive_of_rat (q : Fin n → ℚ) (hq : q ≠ 0) :
    ∃ (α : Fin n → ℤ) (c : ℝ), 0 < c ∧ α ≠ 0 ∧ (∀ i, (q i : ℝ) = c * (α i : ℝ)) ∧
      (∀ d : ℕ, (∀ i, (d : ℤ) ∣ α i) → d = 1) := by
  let D : ℕ := ∏ i : Fin n, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (q i).den_pos
  let α₀ : Fin n → ℤ := fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ)
  have hα₀_eq : ∀ i, (α₀ i : ℚ) = (D : ℚ) * q i := by
    intro i
    have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hmul : (D / (q i).den) * (q i).den = D := Nat.div_mul_cancel hdvd
    have hden_ne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_pos.ne'
    have h1 : (((D / (q i).den : ℕ) : ℤ) : ℚ) * ((q i).den : ℚ) = (D : ℚ) := by exact_mod_cast hmul
    have h2 : (D : ℚ) * q i = (D : ℚ) * ((q i).num : ℚ) / ((q i).den : ℚ) := by
      rw [mul_div_assoc, Rat.num_div_den]
    rw [h2]
    dsimp only [α₀]
    rw [Int.cast_mul, eq_div_iff hden_ne, mul_assoc, h1, mul_comm]
  have hα₀_ne : α₀ ≠ 0 := by
    intro h0
    apply hq; ext i
    have h := hα₀_eq i
    rw [h0] at h
    simp only [Pi.zero_apply, Int.cast_zero] at h
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    exact (mul_eq_zero.mp h.symm).resolve_left hD_ne
  let g : ℕ := Finset.univ.gcd (fun i => (α₀ i).natAbs)
  have hg_pos : 0 < g := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα₀_ne
    have hne : (α₀ i₀).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hi₀
    exact Nat.pos_of_ne_zero fun hg0 =>
      hne (Nat.eq_zero_of_zero_dvd (hg0 ▸ Finset.gcd_dvd (Finset.mem_univ i₀)))
  have hg_dvd : ∀ i, (g : ℤ) ∣ α₀ i := fun i =>
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  let α : Fin n → ℤ := fun i => α₀ i / (g : ℤ)
  have hα_mul : ∀ i, (g : ℤ) * α i = α₀ i := fun i => Int.mul_ediv_cancel' (hg_dvd i)
  have hα_ne : α ≠ 0 := by
    intro h0; apply hα₀_ne; ext i
    have := hα_mul i; rw [h0] at this; simpa using this.symm
  refine ⟨α, (g : ℝ) / (D : ℝ), div_pos (Nat.cast_pos.mpr hg_pos) (Nat.cast_pos.mpr hD_pos),
    hα_ne, ?_, ?_⟩
  · intro i
    have h1 : ((α₀ i : ℚ) : ℝ) = ((D : ℚ) * q i : ℚ) := by rw [hα₀_eq i]
    push_cast at h1
    have h2 : (α₀ i : ℝ) = (g : ℝ) * (α i : ℝ) := by exact_mod_cast (hα_mul i).symm
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    field_simp [hD_ne]
    linarith
  · intro d hd
    have hgd : ∀ i, g * d ∣ (α₀ i).natAbs := by
      intro i
      obtain ⟨k, hk⟩ := hd i
      have h1 : α₀ i = ((g * d : ℕ) : ℤ) * k := by
        rw [← hα_mul i, hk]; push_cast; ring
      exact ⟨k.natAbs, by rw [h1, Int.natAbs_mul, Int.natAbs_natCast]⟩
    have hdvd_g : g * d ∣ g := Finset.dvd_gcd fun i _ => hgd i
    obtain ⟨m, hm⟩ := hdvd_g
    have hm_pos : 0 < m := by
      by_contra h0; have : m = 0 := by omega
      rw [this, mul_zero] at hm; omega
    have : d * m = 1 := by
      have : g * (d * m) = g * 1 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hg_pos this
    exact Nat.eq_one_of_mul_eq_one_right this

private lemma int_smul_of_real_smul {α β : Fin n → ℤ} (hα : α ≠ 0)
    (hprim : ∀ d : ℕ, (∀ i, (d : ℤ) ∣ α i) → d = 1)
    {r : ℝ} (hr : ∀ i, (β i : ℝ) = r * (α i : ℝ)) : ∃ k : ℤ, β = k • α := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα
  let q : ℚ := (β i₀ : ℚ) / (α i₀ : ℚ)
  have hq_eq : (q : ℝ) = r := by
    have h0 := hr i₀
    have hne : (α i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi₀
    dsimp only [q]
    push_cast
    exact (div_eq_iff hne).mpr h0
  have hmul : ∀ i, (q.den : ℤ) * β i = q.num * α i := by
    intro i
    have h1 : (β i : ℝ) = (q : ℝ) * (α i : ℝ) := by rw [hq_eq]; exact hr i
    have h2 : (β i : ℚ) = q * (α i : ℚ) := by exact_mod_cast h1
    rw [← Rat.num_div_den q] at h2
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    have h3 : (q.den : ℚ) * (β i : ℚ) = (q.num : ℚ) * (α i : ℚ) := by
      field_simp [hden_ne] at h2 ⊢; linarith
    exact_mod_cast h3
  have hdvd : ∀ i, (q.den : ℤ) ∣ α i := by
    intro i
    have h1 : (q.den : ℤ) ∣ q.num * α i := ⟨β i, (hmul i).symm⟩
    have hcop : IsCoprime (q.den : ℤ) q.num :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced.symm)
    exact hcop.dvd_of_dvd_mul_left h1
  have hden1 : q.den = 1 := hprim q.den hdvd
  refine ⟨q.num, ?_⟩
  ext i
  have h := hmul i
  rw [hden1] at h
  simpa using h

/-! ### Step 3: Projecting a period point into `α^⊥` -/

private noncomputable def projX (x₀ z₀ u : Fin n → ℝ) : Fin n → ℝ :=
  x₀ - (B Q u x₀ / B Q u z₀) • z₀

private noncomputable def projY2 (x₀ y₀ z₀ u : Fin n → ℝ) : Fin n → ℝ :=
  projX Q y₀ z₀ u - (B Q (projX Q x₀ z₀ u) (projX Q y₀ z₀ u) / B Q (projX Q x₀ z₀ u) (projX Q x₀ z₀ u)) •
    projX Q x₀ z₀ u

private noncomputable def projY1 (x₀ y₀ z₀ u : Fin n → ℝ) : Fin n → ℝ :=
  Real.sqrt (B Q (projX Q x₀ z₀ u) (projX Q x₀ z₀ u) / B Q (projY2 Q x₀ y₀ z₀ u) (projY2 Q x₀ y₀ z₀ u)) •
    projY2 Q x₀ y₀ z₀ u

private lemma continuousAt_projX (x₀ z₀ u₀ : Fin n → ℝ) (hz₀ : B Q u₀ z₀ ≠ 0) :
    ContinuousAt (projX Q x₀ z₀) u₀ := by
  rw [continuousAt_pi]
  intro i
  have h1 : ContinuousAt (fun u => B Q u x₀) u₀ :=
    ((continuous_B_real Q).comp (continuous_id.prodMk continuous_const)).continuousAt
  have h2 : ContinuousAt (fun u => B Q u z₀) u₀ :=
    ((continuous_B_real Q).comp (continuous_id.prodMk continuous_const)).continuousAt
  exact continuousAt_const.sub ((h1.div h2 hz₀).mul continuousAt_const)

private lemma continuousAt_B_pair {f g : (Fin n → ℝ) → (Fin n → ℝ)} {u₀ : Fin n → ℝ}
    (hf : ContinuousAt f u₀) (hg : ContinuousAt g u₀) :
    ContinuousAt (fun u => B Q (f u) (g u)) u₀ := by
  unfold B
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((((continuous_apply i).continuousAt.comp hf).mul continuousAt_const).mul
      ((continuous_apply j).continuousAt.comp hg))

private lemma continuousAt_projY2 (x₀ y₀ z₀ u₀ : Fin n → ℝ)
    (hR : 0 < B Q x₀ x₀) (hu₀x : B Q u₀ x₀ = 0) (hz₀ : B Q u₀ z₀ ≠ 0) :
    ContinuousAt (projY2 Q x₀ y₀ z₀) u₀ := by
  have hx0 : projX Q x₀ z₀ u₀ = x₀ := by unfold projX; rw [hu₀x, zero_div, zero_smul, sub_zero]
  have hxF := continuousAt_projX Q x₀ z₀ u₀ hz₀
  have hyF := continuousAt_projX Q y₀ z₀ u₀ hz₀
  have hBxx := continuousAt_B_pair Q hxF hxF
  have hBxy := continuousAt_B_pair Q hxF hyF
  have hdiv : ContinuousAt (fun u => B Q (projX Q x₀ z₀ u) (projX Q y₀ z₀ u) /
      B Q (projX Q x₀ z₀ u) (projX Q x₀ z₀ u)) u₀ :=
    hBxy.div hBxx (by rw [hx0]; exact hR.ne')
  rw [continuousAt_pi]
  intro i
  exact ((continuous_apply i).continuousAt.comp hyF).sub
    (hdiv.mul ((continuous_apply i).continuousAt.comp hxF))

private lemma continuousAt_projY1 (x₀ y₀ z₀ u₀ : Fin n → ℝ)
    (hR : 0 < B Q x₀ x₀) (hxy_eq : B Q y₀ y₀ = B Q x₀ x₀) (hxy : B Q x₀ y₀ = 0)
    (hu₀x : B Q u₀ x₀ = 0) (hu₀y : B Q u₀ y₀ = 0) (hz₀ : B Q u₀ z₀ ≠ 0) :
    ContinuousAt (projY1 Q x₀ y₀ z₀) u₀ := by
  have hx0 : projX Q x₀ z₀ u₀ = x₀ := by unfold projX; rw [hu₀x, zero_div, zero_smul, sub_zero]
  have hy0 : projX Q y₀ z₀ u₀ = y₀ := by unfold projX; rw [hu₀y, zero_div, zero_smul, sub_zero]
  have hy20 : projY2 Q x₀ y₀ z₀ u₀ = y₀ := by
    unfold projY2; rw [hx0, hy0, hxy, zero_div, zero_smul, sub_zero]
  have hxF := continuousAt_projX Q x₀ z₀ u₀ hz₀
  have hy2F := continuousAt_projY2 Q x₀ y₀ z₀ u₀ hR hu₀x hz₀
  have hBxx := continuousAt_B_pair Q hxF hxF
  have hBy2 := continuousAt_B_pair Q hy2F hy2F
  have hsc : ContinuousAt (fun u => Real.sqrt (B Q (projX Q x₀ z₀ u) (projX Q x₀ z₀ u) /
      B Q (projY2 Q x₀ y₀ z₀ u) (projY2 Q x₀ y₀ z₀ u))) u₀ :=
    Real.continuous_sqrt.continuousAt.comp (hBxx.div hBy2 (by rw [hy20, hxy_eq]; exact hR.ne'))
  rw [continuousAt_pi]
  intro i
  exact hsc.mul ((continuous_apply i).continuousAt.comp hy2F)

private lemma proj_nhds_ball (x₀ y₀ u₀ z₀ : Fin n → ℝ)
    (hR : 0 < B Q x₀ x₀) (hxy_eq : B Q y₀ y₀ = B Q x₀ x₀) (hxy : B Q x₀ y₀ = 0)
    (hu₀x : B Q u₀ x₀ = 0) (hu₀y : B Q u₀ y₀ = 0) (hz₀ : B Q u₀ z₀ ≠ 0)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U)
    (hη₀U : (fun i => (x₀ i : ℂ) + Complex.I * (y₀ i : ℂ)) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Fin n → ℝ, (∀ i, |u i - u₀ i| < δ) →
      (fun i => (projX Q x₀ z₀ u i : ℂ) + Complex.I * (projY1 Q x₀ y₀ z₀ u i : ℂ)) ∈ U ∧
      B Q u z₀ ≠ 0 ∧ 0 < B Q (projX Q x₀ z₀ u) (projX Q x₀ z₀ u) ∧
      0 < B Q (projY2 Q x₀ y₀ z₀ u) (projY2 Q x₀ y₀ z₀ u) := by
  have hx0 : projX Q x₀ z₀ u₀ = x₀ := by unfold projX; rw [hu₀x, zero_div, zero_smul, sub_zero]
  have hy0 : projX Q y₀ z₀ u₀ = y₀ := by unfold projX; rw [hu₀y, zero_div, zero_smul, sub_zero]
  have hy20 : projY2 Q x₀ y₀ z₀ u₀ = y₀ := by
    unfold projY2; rw [hx0, hy0, hxy, zero_div, zero_smul, sub_zero]
  have hy10 : projY1 Q x₀ y₀ z₀ u₀ = y₀ := by
    unfold projY1; rw [hx0, hy20, hxy_eq, div_self hR.ne', Real.sqrt_one, one_smul]
  have hxF_cont := continuousAt_projX Q x₀ z₀ u₀ hz₀
  have hy2F_cont := continuousAt_projY2 Q x₀ y₀ z₀ u₀ hR hu₀x hz₀
  have hy1F_cont := continuousAt_projY1 Q x₀ y₀ z₀ u₀ hR hxy_eq hxy hu₀x hu₀y hz₀
  have hBxx_cont := continuousAt_B_pair Q hxF_cont hxF_cont
  have hBy2_cont := continuousAt_B_pair Q hy2F_cont hy2F_cont
  have hηF_cont : ContinuousAt
      (fun u i => (projX Q x₀ z₀ u i : ℂ) + Complex.I * (projY1 Q x₀ y₀ z₀ u i : ℂ)) u₀ := by
    rw [continuousAt_pi]
    intro i
    exact (Complex.continuous_ofReal.continuousAt.comp ((continuous_apply i).continuousAt.comp hxF_cont)).add
      (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp ((continuous_apply i).continuousAt.comp hy1F_cont)))
  have hBuz_cont : Continuous (fun u => B Q u z₀) :=
    (continuous_B_real Q).comp (continuous_id.prodMk continuous_const)
  have hmem1 : {u | (fun i => (projX Q x₀ z₀ u i : ℂ) + Complex.I * (projY1 Q x₀ y₀ z₀ u i : ℂ)) ∈ U} ∈ nhds u₀ :=
    hηF_cont.preimage_mem_nhds (hU.mem_nhds (by simpa [hx0, hy10] using hη₀U))
  have hmem2 : {u | B Q u z₀ ≠ 0} ∈ nhds u₀ := (isOpen_ne.preimage hBuz_cont).mem_nhds hz₀
  have hmem3 : {u | 0 < B Q (projX Q x₀ z₀ u) (projX Q x₀ z₀ u)} ∈ nhds u₀ :=
    hBxx_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by simpa [hx0] using hR))
  have hmem4 : {u | 0 < B Q (projY2 Q x₀ y₀ z₀ u) (projY2 Q x₀ y₀ z₀ u)} ∈ nhds u₀ :=
    hBy2_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by simpa [hy20, hxy_eq] using hR))
  have hmem := Filter.inter_mem (Filter.inter_mem hmem1 hmem2) (Filter.inter_mem hmem3 hmem4)
  rw [Metric.mem_nhds_iff] at hmem
  obtain ⟨δ, hδ, hball⟩ := hmem
  refine ⟨δ, hδ, fun u hu => ?_⟩
  have hu_ball : u ∈ Metric.ball u₀ δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i; simpa [Real.dist_eq] using hu i
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hball hu_ball
  exact ⟨h1, h2, h3, h4⟩

private lemma exists_period_orth_int_isotropic (hQ : ∀ i j, Q i j = Q j i)
    (hnondeg : ∀ v : Fin n → ℝ, (∀ w, B Q v w = 0) → v = 0)
    (hpos : ∃ p : Fin 3 → Fin n → ℝ, ∀ c : Fin 3 → ℝ, c ≠ 0 →
      0 < B Q (∑ k, c k • p k) (∑ k, c k • p k))
    (e : Fin n → ℤ) (he0 : e ≠ 0) (heB : B Q e e = 0)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (η₀ : Fin n → ℂ) (hη₀U : η₀ ∈ U)
    (hη₀_sq : B Q η₀ η₀ = 0) (hη₀_pos : 0 < (B Q η₀ (star η₀)).re) :
    ∃ (x₁ y₁ : Fin n → ℝ) (α : Fin n → ℤ),
      α ≠ 0 ∧ B Q α α = 0 ∧ (∀ d : ℕ, (∀ i, (d : ℤ) ∣ α i) → d = 1) ∧
      0 < B Q x₁ x₁ ∧ B Q y₁ y₁ = B Q x₁ x₁ ∧ B Q x₁ y₁ = 0 ∧
      B Q (fun i => (α i : ℝ)) x₁ = 0 ∧ B Q (fun i => (α i : ℝ)) y₁ = 0 ∧
      (fun i => (x₁ i : ℂ) + Complex.I * (y₁ i : ℂ)) ∈ U := by
  let x₀ : Fin n → ℝ := fun i => (η₀ i).re
  let y₀ : Fin n → ℝ := fun i => (η₀ i).im
  have hη₀_eq : η₀ = fun i => (x₀ i : ℂ) + Complex.I * (y₀ i : ℂ) := by
    ext i; dsimp only [x₀, y₀]; rw [mul_comm]; exact (Complex.re_add_im (η₀ i)).symm
  have hsplit := B_complex_split Q hQ x₀ y₀
  rw [← hη₀_eq] at hsplit
  have hre0 : B Q x₀ x₀ - B Q y₀ y₀ = 0 := by
    have := congrArg Complex.re hsplit.1
    rw [hη₀_sq] at this; simpa using this.symm
  have him0 : 2 * B Q x₀ y₀ = 0 := by
    have := congrArg Complex.im hsplit.1
    rw [hη₀_sq] at this; simpa using this.symm
  have hxy_eq : B Q y₀ y₀ = B Q x₀ x₀ := by linarith
  have hxy : B Q x₀ y₀ = 0 := by linarith
  have hR : 0 < B Q x₀ x₀ := by linarith [hsplit.2]
  let eR : Fin n → ℝ := fun i => (e i : ℝ)
  have heR_ne : eR ≠ 0 := fun h => he0 (by ext i; exact Int.cast_eq_zero.mp (congrFun h i))
  have heR_sq : B Q eR eR = 0 := by rw [B_cast_int_real, heB]; simp
  obtain ⟨u₀, hu₀_ne, hu₀_sq, hu₀x, hu₀y⟩ :=
    exists_real_isotropic_orth Q hQ hpos eR heR_ne heR_sq x₀ y₀ hR hxy_eq hxy
  have hz_ex : ∃ z₀ : Fin n → ℝ, B Q u₀ z₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hu₀_ne (hnondeg u₀ hall)
  obtain ⟨z₀, hz₀⟩ := hz_ex
  obtain ⟨δ, hδ, hproj⟩ := proj_nhds_ball Q x₀ y₀ u₀ z₀ hR hxy_eq hxy hu₀x hu₀y hz₀ U hU
    (hη₀_eq ▸ hη₀U)
  obtain ⟨q, hq_ne, hq_sq, hq_close⟩ :=
    exists_rat_isotropic_close Q hQ hnondeg e he0 heB u₀ hu₀_ne hu₀_sq hδ
  let qR : Fin n → ℝ := fun i => (q i : ℝ)
  obtain ⟨hqU, hqBz, hqBx, hqBy2⟩ := hproj qR hq_close
  let x₁ : Fin n → ℝ := projX Q x₀ z₀ qR
  let yF : Fin n → ℝ := projX Q y₀ z₀ qR
  let y2 : Fin n → ℝ := projY2 Q x₀ y₀ z₀ qR
  let y₁ : Fin n → ℝ := projY1 Q x₀ y₀ z₀ qR
  obtain ⟨α, c, hc_pos, hα_ne, hq_eq, hprim⟩ := primitive_of_rat q hq_ne
  have hqR_eq : qR = c • (fun i => (α i : ℝ)) := by ext i; simpa [qR] using hq_eq i
  have hα_sq : B Q α α = 0 := by
    have h1 : B Q qR qR = 0 := by rw [B_cast_rat_real, hq_sq]; simp
    rw [hqR_eq, B_smul_left, B_smul_right, B_cast_int_real] at h1
    have h2 : ((B (R := ℤ) Q α α : ℤ) : ℝ) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hc_pos.ne'
      · exact (mul_eq_zero.mp h).resolve_left hc_pos.ne'
    exact_mod_cast h2
  have hq_orth_x : B Q qR x₁ = 0 := by
    dsimp only [x₁]; unfold projX; rw [B_sub_right, B_smul_right]; field_simp [hqBz]; ring
  have hq_orth_yF : B Q qR yF = 0 := by
    dsimp only [yF]; unfold projX; rw [B_sub_right, B_smul_right]; field_simp [hqBz]; ring
  have hq_orth_y2 : B Q qR y2 = 0 := by
    dsimp only [y2]; unfold projY2
    rw [B_sub_right, B_smul_right, hq_orth_yF, hq_orth_x]; ring
  have hq_orth_y1 : B Q qR y₁ = 0 := by
    dsimp only [y₁]; unfold projY1; rw [B_smul_right, hq_orth_y2, mul_zero]
  have hx_orth_y2 : B Q x₁ y2 = 0 := by
    dsimp only [y2]; unfold projY2
    rw [B_sub_right, B_smul_right]
    change B Q x₁ yF - B Q x₁ yF / B Q x₁ x₁ * B Q x₁ x₁ = 0
    have hx1_ne : B Q x₁ x₁ ≠ 0 := hqBx.ne'
    rw [div_mul_cancel₀ _ hx1_ne, sub_self]
  have hx_orth_y1 : B Q x₁ y₁ = 0 := by
    dsimp only [y₁]; unfold projY1; rw [B_smul_right, hx_orth_y2, mul_zero]
  have hy1_sq : B Q y₁ y₁ = B Q x₁ x₁ := by
    dsimp only [y₁]; unfold projY1
    rw [B_smul_left, B_smul_right, ← mul_assoc, ← sq, Real.sq_sqrt (div_nonneg hqBx.le hqBy2.le)]
    rw [div_mul_cancel₀ _ hqBy2.ne']
  have hα_orth_x : B Q (fun i => (α i : ℝ)) x₁ = 0 := by
    rw [hqR_eq, B_smul_left] at hq_orth_x
    exact (mul_eq_zero.mp hq_orth_x).resolve_left hc_pos.ne'
  have hα_orth_y : B Q (fun i => (α i : ℝ)) y₁ = 0 := by
    rw [hqR_eq, B_smul_left] at hq_orth_y1
    exact (mul_eq_zero.mp hq_orth_y1).resolve_left hc_pos.ne'
  exact ⟨x₁, y₁, α, hα_ne, hα_sq, hprim, hqBx, hy1_sq, hx_orth_y1, hα_orth_x, hα_orth_y, hqU⟩

/-! ### Step 4: Baire category on `K = {α, x₁, y₁}^⊥` -/

private lemma orth_K_mem_span (hQ : ∀ i j, Q i j = Q j i)
    (hnondeg : ∀ v : Fin n → ℝ, (∀ w, B Q v w = 0) → v = 0)
    (αR x₁ y₁ : Fin n → ℝ) (hα_ne : αR ≠ 0)
    (hR : 0 < B Q x₁ x₁) (hxy_eq : B Q y₁ y₁ = B Q x₁ x₁) (hxy : B Q x₁ y₁ = 0)
    (hαx : B Q αR x₁ = 0) (hαy : B Q αR y₁ = 0)
    (v : Fin n → ℝ)
    (hK : ∀ w : Fin n → ℝ, B Q αR w = 0 → B Q x₁ w = 0 → B Q y₁ w = 0 → B Q v w = 0) :
    ∃ a b c : ℝ, v = a • x₁ + b • y₁ + c • αR := by
  set R := B Q x₁ x₁
  have hR_ne : R ≠ 0 := hR.ne'
  let v' : Fin n → ℝ := v - (B Q v x₁ / R) • x₁ - (B Q v y₁ / R) • y₁
  have hv'_x : B Q v' x₁ = 0 := by
    dsimp only [v']; rw [B_sub_left, B_sub_left, B_smul_left, B_smul_left, B_symm Q hQ y₁ x₁, hxy]
    field_simp; ring
  have hv'_y : B Q v' y₁ = 0 := by
    dsimp only [v']; rw [B_sub_left, B_sub_left, B_smul_left, B_smul_left, hxy, hxy_eq]
    field_simp; ring
  have hv'_orth_α : ∀ u : Fin n → ℝ, B Q αR u = 0 → B Q v' u = 0 := by
    intro u hu
    let uK : Fin n → ℝ := u - (B Q u x₁ / R) • x₁ - (B Q u y₁ / R) • y₁
    have huK_α : B Q αR uK = 0 := by
      dsimp only [uK]; rw [B_sub_right, B_sub_right, B_smul_right, B_smul_right, hu, hαx, hαy]; ring
    have huK_x : B Q x₁ uK = 0 := by
      dsimp only [uK]; rw [B_sub_right, B_sub_right, B_smul_right, B_smul_right, hxy,
        B_symm Q hQ x₁ u]
      field_simp; ring
    have huK_y : B Q y₁ uK = 0 := by
      dsimp only [uK]; rw [B_sub_right, B_sub_right, B_smul_right, B_smul_right, B_symm Q hQ y₁ x₁,
        hxy, hxy_eq, B_symm Q hQ y₁ u]
      field_simp; ring
    have hv_uK : B Q v uK = 0 := hK uK huK_α huK_x huK_y
    have hv'_uK : B Q v' uK = 0 := by
      dsimp only [v']; rw [B_sub_left, B_sub_left, B_smul_left, B_smul_left, hv_uK, huK_x, huK_y]; ring
    have hu_eq : u = uK + (B Q u x₁ / R) • x₁ + (B Q u y₁ / R) • y₁ := by
      dsimp only [uK]; abel
    rw [hu_eq, B_add_right, B_add_right, B_smul_right, B_smul_right, hv'_uK, hv'_x, hv'_y]
    ring
  have hz_ex : ∃ z : Fin n → ℝ, B Q αR z ≠ 0 := by
    by_contra hall; push Not at hall; exact hα_ne (hnondeg αR hall)
  obtain ⟨z, hz⟩ := hz_ex
  let c : ℝ := B Q v' z / B Q αR z
  have hv'_eq : v' = c • αR := by
    have hzero : v' - c • αR = 0 := by
      apply hnondeg
      intro u
      let u0 : Fin n → ℝ := u - (B Q αR u / B Q αR z) • z
      have hu0_α : B Q αR u0 = 0 := by
        dsimp only [u0]; rw [B_sub_right, B_smul_right]; field_simp [hz]; ring
      have hu_eq : u = u0 + (B Q αR u / B Q αR z) • z := by dsimp only [u0]; abel
      rw [hu_eq, B_sub_left, B_smul_left, B_add_right, B_add_right, B_smul_right, B_smul_right,
        hv'_orth_α u0 hu0_α, hu0_α]
      dsimp only [c]
      field_simp [hz]
      ring
    exact sub_eq_zero.mp hzero
  refine ⟨B Q v x₁ / R, B Q v y₁ / R, c, ?_⟩
  have hdecomp : v = v' + (B Q v x₁ / R) • x₁ + (B Q v y₁ / R) • y₁ := by dsimp only [v']; abel
  conv_lhs => rw [hdecomp, hv'_eq]
  abel

private lemma quad_poly_zero_coeffs {c₀ c₁ c₂ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t : ℝ, |t| < ε → c₀ + c₁ * (t : ℂ) + c₂ * ((t : ℂ) ^ 2) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have h0 : c₀ = 0 := by
    have := h 0 (by simpa using hε)
    simpa using this
  have hpos : c₁ * ((ε / 2 : ℝ) : ℂ) + c₂ * (((ε / 2 : ℝ) : ℂ) ^ 2) = 0 := by
    have := h (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
    rw [h0, zero_add] at this
    exact this
  have hneg : c₁ * ((-(ε / 2) : ℝ) : ℂ) + c₂ * (((-(ε / 2) : ℝ) : ℂ) ^ 2) = 0 := by
    have := h (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)
    rw [h0, zero_add] at this
    exact this
  have he_ne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hε).ne'
  push_cast at hpos hneg
  have hsum : 2 * c₂ * (((ε / 2 : ℝ) : ℂ) ^ 2) = 0 := by
    push_cast; linear_combination hpos + hneg
  have hdiff : 2 * c₁ * ((ε / 2 : ℝ) : ℂ) = 0 := by
    push_cast; linear_combination hpos - hneg
  have hc₂ : c₂ = 0 := by
    have h2 : (2 : ℂ) * ((ε / 2 : ℝ) : ℂ) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 he_ne)
    have : c₂ * ((2 : ℂ) * ((ε / 2 : ℝ) : ℂ) ^ 2) = 0 := by linear_combination hsum
    exact (mul_eq_zero.mp this).resolve_right h2
  have hc₁ : c₁ = 0 := by
    have h2 : (2 : ℂ) * ((ε / 2 : ℝ) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero he_ne
    have : c₁ * ((2 : ℂ) * ((ε / 2 : ℝ) : ℂ)) = 0 := by linear_combination hdiff
    exact (mul_eq_zero.mp this).resolve_right h2
  exact ⟨h0, hc₁, hc₂⟩

private def KSub (αR x₁ y₁ : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {w | B Q αR w = 0 ∧ B Q x₁ w = 0 ∧ B Q y₁ w = 0}
  zero_mem' := ⟨B_zero_right Q αR, B_zero_right Q x₁, B_zero_right Q y₁⟩
  add_mem' := fun {u v} hu hv =>
    ⟨by rw [B_add_right, hu.1, hv.1, add_zero],
     by rw [B_add_right, hu.2.1, hv.2.1, add_zero],
     by rw [B_add_right, hu.2.2, hv.2.2, add_zero]⟩
  smul_mem' := fun c {u} hu =>
    ⟨by rw [B_smul_right, hu.1, mul_zero],
     by rw [B_smul_right, hu.2.1, mul_zero],
     by rw [B_smul_right, hu.2.2, mul_zero]⟩

private noncomputable def etaMap (αR x₁ y₁ : Fin n → ℝ) (R : ℝ) (w : KSub Q αR x₁ y₁) : Fin n → ℂ :=
  fun i =>
    (((1 - B Q w.1 w.1 / (4 * R)) * x₁ i + w.1 i : ℝ) : ℂ) +
      Complex.I * (((1 + B Q w.1 w.1 / (4 * R)) * y₁ i : ℝ) : ℂ)

private lemma continuous_etaMap (αR x₁ y₁ : Fin n → ℝ) (R : ℝ) :
    Continuous (etaMap Q αR x₁ y₁ R) := by
  rw [continuous_pi_iff]
  intro i
  have hBww : Continuous (fun w : KSub Q αR x₁ y₁ => B Q w.1 w.1) :=
    (continuous_B_real Q).comp (continuous_subtype_val.prodMk continuous_subtype_val)
  have hre : Continuous (fun w : KSub Q αR x₁ y₁ => (1 - B Q w.1 w.1 / (4 * R)) * x₁ i + w.1 i) :=
    ((continuous_const.sub (hBww.div_const (4 * R))).mul continuous_const).add
      ((continuous_apply i).comp continuous_subtype_val)
  have him : Continuous (fun w : KSub Q αR x₁ y₁ => (1 + B Q w.1 w.1 / (4 * R)) * y₁ i) :=
    (continuous_const.add (hBww.div_const (4 * R))).mul continuous_const
  exact (Complex.continuous_ofReal.comp hre).add
    (continuous_const.mul (Complex.continuous_ofReal.comp him))

private lemma etaMap_sq (hQ : ∀ i j, Q i j = Q j i)
    (αR x₁ y₁ : Fin n → ℝ) (hR_ne : B Q x₁ x₁ ≠ 0)
    (hxy_eq : B Q y₁ y₁ = B Q x₁ x₁) (hxy : B Q x₁ y₁ = 0)
    (w : KSub Q αR x₁ y₁) :
    B Q (etaMap Q αR x₁ y₁ (B Q x₁ x₁) w) (etaMap Q αR x₁ y₁ (B Q x₁ x₁) w) = 0 := by
  set R := B Q x₁ x₁
  set s := B Q w.1 w.1 / (4 * R)
  let xw : Fin n → ℝ := (1 - s) • x₁ + w.1
  let yw : Fin n → ℝ := (1 + s) • y₁
  have hηw : etaMap Q αR x₁ y₁ R w = fun i => (xw i : ℂ) + Complex.I * (yw i : ℂ) := by
    ext i; simp [etaMap, xw, yw, s]
  rw [hηw, (B_complex_split Q hQ xw yw).1]
  have hBxw : B Q xw xw = (1 - s) ^ 2 * R + B Q w.1 w.1 := by
    dsimp only [xw]
    rw [B_add_left, B_add_right, B_add_right, B_smul_left, B_smul_right, B_smul_right,
      B_smul_left, w.2.2.1, B_symm Q hQ w.1 x₁, w.2.2.1]
    ring
  have hByw : B Q yw yw = (1 + s) ^ 2 * R := by
    dsimp only [yw]; rw [B_smul_left, B_smul_right, hxy_eq]; ring
  have hBxyw : B Q xw yw = 0 := by
    dsimp only [xw, yw]
    rw [B_add_left, B_smul_left, B_smul_right, B_smul_right, hxy, B_symm Q hQ w.1 y₁, w.2.2.2]
    ring
  have hdiff : B Q xw xw - B Q yw yw = 0 := by
    rw [hBxw, hByw]; dsimp only [s]; field_simp [hR_ne]; ring
  rw [hdiff, hBxyw]; simp

private lemma etaMap_orth_α (α : Fin n → ℤ) (x₁ y₁ : Fin n → ℝ) (R : ℝ)
    (hαx : B Q (fun i => (α i : ℝ)) x₁ = 0) (hαy : B Q (fun i => (α i : ℝ)) y₁ = 0)
    (w : KSub Q (fun i => (α i : ℝ)) x₁ y₁) :
    B Q (fun i => (α i : ℂ)) (etaMap Q (fun i => (α i : ℝ)) x₁ y₁ R w) = 0 := by
  let αR : Fin n → ℝ := fun i => (α i : ℝ)
  set s := B Q w.1 w.1 / (4 * R)
  let xw : Fin n → ℝ := (1 - s) • x₁ + w.1
  let yw : Fin n → ℝ := (1 + s) • y₁
  have hηw : etaMap Q αR x₁ y₁ R w = fun i => (xw i : ℂ) + Complex.I * (yw i : ℂ) := by
    ext i; simp [etaMap, xw, yw, s]
  rw [hηw, B_int_complex_split]
  have h1 : B Q αR xw = 0 := by
    dsimp only [xw]; rw [B_add_right, B_smul_right, hαx, w.2.1]; ring
  have h2 : B Q αR yw = 0 := by
    dsimp only [yw]; rw [B_smul_right, hαy, mul_zero]
  change ((B Q αR xw : ℝ) : ℂ) + Complex.I * ((B Q αR yw : ℝ) : ℂ) = 0
  rw [h1, h2]; simp

private lemma good_dense (hQ : ∀ i j, Q i j = Q j i)
    (hnondeg : ∀ v : Fin n → ℝ, (∀ w, B Q v w = 0) → v = 0)
    (α : Fin n → ℤ) (hα_ne : α ≠ 0) (hprim : ∀ d : ℕ, (∀ i, (d : ℤ) ∣ α i) → d = 1)
    (x₁ y₁ : Fin n → ℝ) (hR : 0 < B Q x₁ x₁)
    (hxy_eq : B Q y₁ y₁ = B Q x₁ x₁) (hxy : B Q x₁ y₁ = 0)
    (hαx : B Q (fun i => (α i : ℝ)) x₁ = 0) (hαy : B Q (fun i => (α i : ℝ)) y₁ = 0)
    (β : Fin n → ℤ) (hmult : ¬ ∃ k : ℤ, β = k • α) :
    Dense {w : KSub Q (fun i => (α i : ℝ)) x₁ y₁ |
      B Q (fun i => (β i : ℂ)) (etaMap Q (fun i => (α i : ℝ)) x₁ y₁ (B Q x₁ x₁) w) ≠ 0} := by
  let αR : Fin n → ℝ := fun i => (α i : ℝ)
  have hαR_ne : αR ≠ 0 := fun h => hα_ne (by ext i; exact Int.cast_eq_zero.mp (congrFun h i))
  set R := B Q x₁ x₁
  have hR_ne : R ≠ 0 := hR.ne'
  rw [Metric.dense_iff]
  intro w₀ r hr
  by_contra hnone
  have hall : ∀ w ∈ Metric.ball w₀ r, B Q (fun i => (β i : ℂ)) (etaMap Q αR x₁ y₁ R w) = 0 := by
    intro w hw
    by_contra hne
    exact hnone ⟨w, hw, hne⟩
  let βR : Fin n → ℝ := fun i => (β i : ℝ)
  let zβ : ℂ := -((B Q βR x₁ : ℝ) : ℂ) + Complex.I * ((B Q βR y₁ : ℝ) : ℂ)
  have hquad : ∀ d : KSub Q αR x₁ y₁,
      B Q (fun i => (β i : ℂ)) (etaMap Q αR x₁ y₁ R w₀) = 0 ∧
      ((B Q βR d.1 : ℝ) : ℂ) + ((B Q w₀.1 d.1 / (2 * R) : ℝ) : ℂ) * zβ = 0 ∧
      ((B Q d.1 d.1 / (4 * R) : ℝ) : ℂ) * zβ = 0 := by
    intro d
    have hcont_line : Continuous (fun t : ℝ => w₀ + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem_ball : {t : ℝ | w₀ + t • d ∈ Metric.ball w₀ r} ∈ nhds (0 : ℝ) :=
      hcont_line.continuousAt.preimage_mem_nhds
        ((Metric.isOpen_ball (x := w₀) (ε := r)).mem_nhds
          (by simpa using Metric.mem_ball_self (x := w₀) hr))
    rw [Metric.mem_nhds_iff] at hmem_ball
    obtain ⟨ε, hε, hε_ball⟩ := hmem_ball
    have hline : ∀ t : ℝ, |t| < ε →
        B Q (fun i => (β i : ℂ)) (etaMap Q αR x₁ y₁ R w₀) +
        (((B Q βR d.1 : ℝ) : ℂ) + ((B Q w₀.1 d.1 / (2 * R) : ℝ) : ℂ) * zβ) * (t : ℂ) +
        (((B Q d.1 d.1 / (4 * R) : ℝ) : ℂ) * zβ) * ((t : ℂ) ^ 2) = 0 := by
      intro t ht
      have ht_in : w₀ + t • d ∈ Metric.ball w₀ r :=
        hε_ball (by simpa [Real.dist_eq] using ht)
      have hzero := hall (w₀ + t • d) ht_in
      have hval : ∀ u : KSub Q αR x₁ y₁, B Q (fun i => (β i : ℂ)) (etaMap Q αR x₁ y₁ R u) =
          ((B Q βR x₁ : ℝ) : ℂ) + Complex.I * ((B Q βR y₁ : ℝ) : ℂ) +
          ((B Q βR u.1 : ℝ) : ℂ) + ((B Q u.1 u.1 / (4 * R) : ℝ) : ℂ) * zβ := by
        intro u
        set s := B Q u.1 u.1 / (4 * R)
        let xu : Fin n → ℝ := (1 - s) • x₁ + u.1
        let yu : Fin n → ℝ := (1 + s) • y₁
        have hηu : etaMap Q αR x₁ y₁ R u = fun i => (xu i : ℂ) + Complex.I * (yu i : ℂ) := by
          ext i; simp [etaMap, xu, yu, s]
        rw [hηu, B_int_complex_split]
        have h1 : B Q βR xu = (1 - s) * B Q βR x₁ + B Q βR u.1 := by
          dsimp only [xu]; rw [B_add_right, B_smul_right]
        have h2 : B Q βR yu = (1 + s) * B Q βR y₁ := by
          dsimp only [yu]; rw [B_smul_right]
        change ((B Q βR xu : ℝ) : ℂ) + Complex.I * ((B Q βR yu : ℝ) : ℂ) = _
        rw [h1, h2]
        dsimp only [zβ, s]
        push_cast
        ring
      rw [hval (w₀ + t • d)] at hzero
      rw [hval w₀]
      have hBβ : B Q βR (w₀ + t • d).1 = B Q βR w₀.1 + t * B Q βR d.1 := by
        change B Q βR (w₀.1 + t • d.1) = _
        rw [B_add_right, B_smul_right]
      have hBsq : B Q (w₀ + t • d).1 (w₀ + t • d).1 =
          B Q w₀.1 w₀.1 + 2 * t * B Q w₀.1 d.1 + t ^ 2 * B Q d.1 d.1 := by
        change B Q (w₀.1 + t • d.1) (w₀.1 + t • d.1) = _
        rw [B_add_left, B_add_right, B_add_right, B_smul_left, B_smul_right, B_smul_right,
          B_smul_left, B_symm Q hQ d.1 w₀.1]
        ring
      rw [hBβ, hBsq] at hzero
      have hdiv : ((B Q w₀.1 w₀.1 + 2 * t * B Q w₀.1 d.1 + t ^ 2 * B Q d.1 d.1) / (4 * R) : ℝ) =
          B Q w₀.1 w₀.1 / (4 * R) + (B Q w₀.1 d.1 / (2 * R)) * t +
          (B Q d.1 d.1 / (4 * R)) * t ^ 2 := by
        field_simp [hR_ne]; ring
      rw [hdiv] at hzero
      push_cast at hzero ⊢
      linear_combination hzero
    exact quad_poly_zero_coeffs hε hline
  have hβK : ∀ w : Fin n → ℝ, B Q αR w = 0 → B Q x₁ w = 0 → B Q y₁ w = 0 → B Q βR w = 0 := by
    intro w h1 h2 h3
    let d : KSub Q αR x₁ y₁ := ⟨w, h1, h2, h3⟩
    by_cases hz : zβ = 0
    · have h := (hquad d).2.1
      rw [hz, mul_zero, add_zero] at h
      exact Complex.ofReal_eq_zero.mp h
    · have hBdd : ∀ u : KSub Q αR x₁ y₁, B Q u.1 u.1 = 0 := by
        intro u
        have h := (hquad u).2.2
        have h1 := (mul_eq_zero.mp h).resolve_right hz
        have h2 : B Q u.1 u.1 / (4 * R) = 0 := Complex.ofReal_eq_zero.mp h1
        exact (div_eq_zero_iff.mp h2).resolve_right (mul_ne_zero four_ne_zero hR_ne)
      have hBw0d : B Q w₀.1 d.1 = 0 := by
        have hsum := hBdd (w₀ + d)
        have h1 := hBdd w₀
        have h2 := hBdd d
        change B Q (w₀.1 + d.1) (w₀.1 + d.1) = 0 at hsum
        rw [B_add_left, B_add_right, B_add_right, B_symm Q hQ d.1 w₀.1, h1, h2] at hsum
        linarith
      have h := (hquad d).2.1
      rw [hBw0d, zero_div, Complex.ofReal_zero, zero_mul, add_zero] at h
      exact Complex.ofReal_eq_zero.mp h
  obtain ⟨a, b, c, hβ_span⟩ :=
    orth_K_mem_span Q hQ hnondeg αR x₁ y₁ hαR_ne hR hxy_eq hxy hαx hαy βR hβK
  have hβx : B Q βR x₁ = a * R := by
    rw [hβ_span, B_add_left, B_add_left, B_smul_left, B_smul_left, B_smul_left,
      B_symm Q hQ y₁ x₁, hxy, hαx]; ring
  have hβy : B Q βR y₁ = b * R := by
    rw [hβ_span, B_add_left, B_add_left, B_smul_left, B_smul_left, B_smul_left,
      hxy, hxy_eq, hαy]; ring
  have hβw0 : B Q βR w₀.1 = 0 := hβK w₀.1 w₀.2.1 w₀.2.2.1 w₀.2.2.2
  have h0 := (hquad 0).1
  set s0 := B Q w₀.1 w₀.1 / (4 * R)
  let xw0 : Fin n → ℝ := (1 - s0) • x₁ + w₀.1
  let yw0 : Fin n → ℝ := (1 + s0) • y₁
  have hηw0 : etaMap Q αR x₁ y₁ R w₀ = fun i => (xw0 i : ℂ) + Complex.I * (yw0 i : ℂ) := by
    ext i; simp [etaMap, xw0, yw0, s0]
  rw [hηw0, B_int_complex_split] at h0
  have hre0 : B Q βR xw0 = 0 := by
    have := congrArg Complex.re h0; simpa [βR] using this
  have him0 : B Q βR yw0 = 0 := by
    have := congrArg Complex.im h0; simpa [βR] using this
  have hre1 : (1 - s0) * (a * R) = 0 := by
    dsimp only [xw0] at hre0; rw [B_add_right, B_smul_right, hβx, hβw0, add_zero] at hre0
    exact hre0
  have him1 : (1 + s0) * (b * R) = 0 := by
    dsimp only [yw0] at him0; rw [B_smul_right, hβy] at him0; exact him0
  have hab : a = 0 ∧ b = 0 := by
    by_cases h1 : zβ = 0
    · have hzx : B Q βR x₁ = 0 := by
        have := congrArg Complex.re h1; simpa [zβ] using this
      have hzy : B Q βR y₁ = 0 := by
        have := congrArg Complex.im h1; simpa [zβ] using this
      rw [hβx] at hzx; rw [hβy] at hzy
      exact ⟨(mul_eq_zero.mp hzx).resolve_right hR_ne, (mul_eq_zero.mp hzy).resolve_right hR_ne⟩
    · have hBdd : B Q w₀.1 w₀.1 = 0 := by
        have h := (hquad w₀).2.2
        have h2 := (mul_eq_zero.mp h).resolve_right h1
        have h3 : B Q w₀.1 w₀.1 / (4 * R) = 0 := Complex.ofReal_eq_zero.mp h2
        exact (div_eq_zero_iff.mp h3).resolve_right (mul_ne_zero four_ne_zero hR_ne)
      have hs0 : s0 = 0 := by dsimp only [s0]; rw [hBdd, zero_div]
      rw [hs0, sub_zero, one_mul] at hre1
      rw [hs0, add_zero, one_mul] at him1
      exact ⟨(mul_eq_zero.mp hre1).resolve_right hR_ne, (mul_eq_zero.mp him1).resolve_right hR_ne⟩
  rw [hab.1, hab.2, zero_smul, zero_smul, zero_add, zero_add] at hβ_span
  exact hmult (int_smul_of_real_smul hα_ne hprim (fun i => by simpa [βR, αR] using congrFun hβ_span i))

theorem main_proof : OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro n Q
  dsimp only
  intro hQ hnondeg hpos ⟨e, he0, heB⟩ U hU ⟨η₀, hη₀U, hη₀_sq, hη₀_pos⟩
  obtain ⟨x₁, y₁, α, hα_ne, hα_sq, hprim, hR, hxy_eq, hxy, hαx, hαy, hη₁U⟩ :=
    exists_period_orth_int_isotropic Q hQ hnondeg hpos e he0 heB U hU η₀ hη₀U hη₀_sq hη₀_pos
  let αR : Fin n → ℝ := fun i => (α i : ℝ)
  set R := B Q x₁ x₁
  have hK_closed : IsClosed (KSub Q αR x₁ y₁ : Set (Fin n → ℝ)) :=
    Submodule.closed_of_finiteDimensional (KSub Q αR x₁ y₁)
  have : CompleteSpace (KSub Q αR x₁ y₁) := hK_closed.completeSpace_coe
  have hηMap_cont : Continuous (etaMap Q αR x₁ y₁ R) := continuous_etaMap Q αR x₁ y₁ R
  have hηMap_0 : etaMap Q αR x₁ y₁ R 0 = fun i => (x₁ i : ℂ) + Complex.I * (y₁ i : ℂ) := by
    ext i; simp [etaMap, B_zero_left]
  let V : Set (KSub Q αR x₁ y₁) :=
    {w | etaMap Q αR x₁ y₁ R w ∈ U ∧ 0 < (B Q (etaMap Q αR x₁ y₁ R w) (star (etaMap Q αR x₁ y₁ R w))).re}
  have hV_open : IsOpen V := by
    refine IsOpen.inter (hU.preimage hηMap_cont) ?_
    have hre_eq : ∀ w : KSub Q αR x₁ y₁,
        (B Q (etaMap Q αR x₁ y₁ R w) (star (etaMap Q αR x₁ y₁ R w))).re =
        (1 - B Q w.1 w.1 / (4 * R)) ^ 2 * R + B Q w.1 w.1 + (1 + B Q w.1 w.1 / (4 * R)) ^ 2 * R := by
      intro w
      set s := B Q w.1 w.1 / (4 * R)
      let xw : Fin n → ℝ := (1 - s) • x₁ + w.1
      let yw : Fin n → ℝ := (1 + s) • y₁
      have hηw : etaMap Q αR x₁ y₁ R w = fun i => (xw i : ℂ) + Complex.I * (yw i : ℂ) := by
        ext i; simp [etaMap, xw, yw, s]
      rw [hηw, (B_complex_split Q hQ xw yw).2]
      have hBxw : B Q xw xw = (1 - s) ^ 2 * R + B Q w.1 w.1 := by
        dsimp only [xw]
        rw [B_add_left, B_add_right, B_add_right, B_smul_left, B_smul_right, B_smul_right,
          B_smul_left, w.2.2.1, B_symm Q hQ w.1 x₁, w.2.2.1]
        ring
      have hByw : B Q yw yw = (1 + s) ^ 2 * R := by
        dsimp only [yw]; rw [B_smul_left, B_smul_right, hxy_eq]; ring
      rw [hBxw, hByw]
    have hBww : Continuous (fun w : KSub Q αR x₁ y₁ => B Q w.1 w.1) :=
      (continuous_B_real Q).comp (continuous_subtype_val.prodMk continuous_subtype_val)
    have hcont : Continuous (fun w : KSub Q αR x₁ y₁ =>
        (B Q (etaMap Q αR x₁ y₁ R w) (star (etaMap Q αR x₁ y₁ R w))).re) := by
      simp_rw [hre_eq]
      exact ((((continuous_const.sub (hBww.div_const (4 * R))).pow 2).mul continuous_const).add hBww).add
        (((continuous_const.add (hBww.div_const (4 * R))).pow 2).mul continuous_const)
    exact isOpen_Ioi.preimage hcont
  have hV_ne : V.Nonempty := by
    refine ⟨0, ?_, ?_⟩
    · rw [hηMap_0]; exact hη₁U
    · rw [hηMap_0, (B_complex_split Q hQ x₁ y₁).2, hxy_eq]; linarith
  let Good : (Fin n → ℤ) → Set (KSub Q αR x₁ y₁) := fun β =>
    if (∃ k : ℤ, β = k • α) then Set.univ
    else {w | B Q (fun i => (β i : ℂ)) (etaMap Q αR x₁ y₁ R w) ≠ 0}
  have hGood_open : ∀ β, IsOpen (Good β) := by
    intro β; dsimp only [Good]; split_ifs
    · exact isOpen_univ
    · exact isOpen_ne.preimage ((continuous_B_complex Q).comp (continuous_const.prodMk hηMap_cont))
  have hGood_dense : ∀ β, Dense (Good β) := by
    intro β; dsimp only [Good]; split_ifs with hmult
    · exact dense_univ
    · exact good_dense Q hQ hnondeg α hα_ne hprim x₁ y₁ hR hxy_eq hxy hαx hαy β hmult
  have hdense_iInter : Dense (⋂ β : Fin n → ℤ, Good β) :=
    dense_iInter_of_isOpen hGood_open hGood_dense
  obtain ⟨w_star, hw_V, hw_good⟩ := hdense_iInter.inter_open_nonempty V hV_open hV_ne
  refine ⟨etaMap Q αR x₁ y₁ R w_star, hw_V.1, ⟨etaMap_sq Q hQ αR x₁ y₁ hR.ne' hxy_eq hxy w_star, hw_V.2⟩,
    α, hα_ne, hα_sq, ?_⟩
  intro β
  constructor
  · intro hB0
    have hmem := Set.mem_iInter.mp hw_good β
    dsimp only [Good] at hmem
    by_cases hm : ∃ k : ℤ, β = k • α
    · exact hm
    · rw [if_neg hm] at hmem
      exact absurd hB0 hmem
  · rintro ⟨k, rfl⟩
    change B Q (fun i => (((k • α) i : ℤ) : ℂ)) (etaMap Q αR x₁ y₁ R w_star) = 0
    have hcast : (fun i => (((k • α) i : ℤ) : ℂ)) = (k : ℂ) • (fun i => (α i : ℂ)) := by
      ext i; simp
    rw [hcast, B_smul_left, etaMap_orth_α Q α x₁ y₁ R hαx hαy w_star, mul_zero]

end Bilinear

end OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H2.main_proof
