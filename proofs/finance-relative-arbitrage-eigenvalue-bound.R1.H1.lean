import OMAReductions.R_finance_relative_arbitrage_eigenvalue_bound_R1

/-!
# Proof of `finance-relative-arbitrage-eigenvalue-bound.R1.H1`

We prove that on any closed Euclidean ball `K = {y | dotProduct (y - c) (y - c) ≤ R ^ 2}` (`0 < R`),
every bounded upper semicontinuous viscosity solution `u` of `F_L(∇u, ∇²u) = 1` with zero boundary
condition equals the explicit quadratic profile
`q(x) = (R ^ 2 - dotProduct (x - c) (x - c)) / (n - k)`.

Proof structure:
1. **Operator evaluation at scalar Hessians**: for `d = n - k` (`2 ≤ d ≤ n - 2`) and `λ > 0`,
   every `L`-admissible covariance `a` has `a.trace ≥ d` (via spectral decomposition), while a
   rank-`d` orthogonal projection inside `pᗮ` attains `a.trace = d` even at cap `1 ≤ L`. Hence
   `pdeF n k L p' (-(2 * λ / d) • 1) = λ` uniformly in `p'`. Lipschitz continuity in `M'` yields
   `pdeFLower n k L p (-(2 * λ / d) • 1) = λ` and `pdeFUpper n k L p (-(2 * λ / d) • 1) = λ`.
2. **Smoothness and Hessian of `λ * q`**: `φ(y) = λ * q(y)` is `C²` with constant Hessian
   `hess φ x = -(2 * λ / d) • 1`.
3. **Semicontinuous extrema on the compact ball `K`**: compactness of `K` and upper/lower
   semicontinuity of `u = uUpper K u` and `uLower K u` (via negation duality) yield a maximizer
   of `u - λ * q` (for `λ > 1`) and a minimizer of `uLower K u - λ * q` (for `0 < λ < 1`).
4. **Viscosity comparison**: positive maxima / negative minima trigger the interior or frontier
   viscosity test (since `q = 0` on `frontier K`), contradicting `λ > 1` and `λ < 1` respectively.
   Letting `λ → 1±` gives `u x = q x` for every `x ∈ K`.
-/

namespace OMA.P_finance_relative_arbitrage_eigenvalue_bound_R1_H1

open OMA.S_finance_relative_arbitrage_eigenvalue_bound
open Set Filter
open scoped BigOperators Matrix Topology

noncomputable section

-- ============================================================================
-- Section 1: Admissible covariances and operator evaluation at scalar Hessians
-- ============================================================================

private def IsAdmissible (n k : ℕ) (L : ℝ) (p : Fin n → ℝ) (a : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  a.transpose = a ∧
  (∀ v : Fin n → ℝ, 0 ≤ dotProduct v (a.mulVec v)) ∧
  a.mulVec p = 0 ∧
  (∃ W : Submodule ℝ (Fin n → ℝ),
    Module.finrank ℝ W = n - k ∧
    ∀ v ∈ W, dotProduct v v ≤ dotProduct v (a.mulVec v)) ∧
  (∀ v : Fin n → ℝ, dotProduct v (a.mulVec v) ≤ L * dotProduct v v)

private lemma dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma dotProduct_single_mulVec {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    dotProduct (Pi.single i (1 : ℝ)) (a.mulVec (Pi.single j (1 : ℝ))) = a i j := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

private lemma quad_add {n : ℕ} {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.transpose = a)
    (u v : Fin n → ℝ) :
    dotProduct (u + v) (a.mulVec (u + v)) =
      dotProduct u (a.mulVec u) + 2 * dotProduct u (a.mulVec v) + dotProduct v (a.mulVec v) := by
  have hsym : dotProduct v (a.mulVec u) = dotProduct u (a.mulVec v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ha, dotProduct_comm]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym]
  ring

private lemma quad_sub {n : ℕ} {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.transpose = a)
    (u v : Fin n → ℝ) :
    dotProduct (u - v) (a.mulVec (u - v)) =
      dotProduct u (a.mulVec u) - 2 * dotProduct u (a.mulVec v) + dotProduct v (a.mulVec v) := by
  have hsym : dotProduct v (a.mulVec u) = dotProduct u (a.mulVec v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ha, dotProduct_comm]
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym]
  ring

private lemma symm_psd_entry_abs_le {n : ℕ} {a : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (ha : a.transpose = a)
    (hpos : ∀ v, 0 ≤ dotProduct v (a.mulVec v))
    (hle : ∀ v, dotProduct v (a.mulVec v) ≤ L * dotProduct v v)
    (i j : Fin n) : |a i j| ≤ L := by
  have hi0 : 0 ≤ a i i := by
    simpa [dotProduct_single_mulVec] using hpos (Pi.single i 1)
  have hj0 : 0 ≤ a j j := by
    simpa [dotProduct_single_mulVec] using hpos (Pi.single j 1)
  have hiL : a i i ≤ L := by
    have h := hle (Pi.single i 1)
    simpa [dotProduct_single_mulVec, dotProduct, Pi.single_apply] using h
  have hjL : a j j ≤ L := by
    have h := hle (Pi.single j 1)
    simpa [dotProduct_single_mulVec, dotProduct, Pi.single_apply] using h
  by_cases hij : i = j
  · subst hij; exact abs_le.mpr ⟨by linarith, hiL⟩
  · have hdot : dotProduct (Pi.single i (1 : ℝ) : Fin n → ℝ) (Pi.single j (1 : ℝ)) = 0 := by
      simp [dotProduct, Pi.single_apply, Ne.symm hij]
    have hdot_add : dotProduct ((Pi.single i (1 : ℝ) : Fin n → ℝ) + Pi.single j (1 : ℝ))
        ((Pi.single i (1 : ℝ) : Fin n → ℝ) + Pi.single j (1 : ℝ)) = 2 := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, hdot,
        show dotProduct (Pi.single j (1 : ℝ) : Fin n → ℝ) (Pi.single i (1 : ℝ)) = 0 by
          rw [dotProduct_comm, hdot]]
      simp [dotProduct, Pi.single_apply]; norm_num
    have hdot_sub : dotProduct ((Pi.single i (1 : ℝ) : Fin n → ℝ) - Pi.single j (1 : ℝ))
        ((Pi.single i (1 : ℝ) : Fin n → ℝ) - Pi.single j (1 : ℝ)) = 2 := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hdot,
        show dotProduct (Pi.single j (1 : ℝ) : Fin n → ℝ) (Pi.single i (1 : ℝ)) = 0 by
          rw [dotProduct_comm, hdot]]
      simp [dotProduct, Pi.single_apply]; norm_num
    have h1 := hpos ((Pi.single i (1 : ℝ) : Fin n → ℝ) + Pi.single j (1 : ℝ))
    have h2 := hpos ((Pi.single i (1 : ℝ) : Fin n → ℝ) - Pi.single j (1 : ℝ))
    have h3 := hle ((Pi.single i (1 : ℝ) : Fin n → ℝ) + Pi.single j (1 : ℝ))
    have h4 := hle ((Pi.single i (1 : ℝ) : Fin n → ℝ) - Pi.single j (1 : ℝ))
    rw [quad_add ha, dotProduct_single_mulVec, dotProduct_single_mulVec,
      dotProduct_single_mulVec] at h1 h3
    rw [quad_sub ha, dotProduct_single_mulVec, dotProduct_single_mulVec,
      dotProduct_single_mulVec] at h2 h4
    rw [hdot_add] at h3
    rw [hdot_sub] at h4
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_trace_mul_le {n : ℕ} {M a : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (ha : a.transpose = a)
    (hpos : ∀ v, 0 ≤ dotProduct v (a.mulVec v))
    (hle : ∀ v, dotProduct v (a.mulVec v) ≤ L * dotProduct v v) :
    |(M * a).trace| ≤ L * ∑ i : Fin n, ∑ j : Fin n, |M i j| := by
  have htr : (M * a).trace = ∑ i : Fin n, ∑ j : Fin n, M i j * a j i := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [htr, Finset.mul_sum]
  calc |∑ i : Fin n, ∑ j : Fin n, M i j * a j i|
      ≤ ∑ i : Fin n, |∑ j : Fin n, M i j * a j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j * a j i| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, L * ∑ j : Fin n, |M i j| := by
        apply Finset.sum_le_sum; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro j _
        rw [abs_mul]
        have hab := symm_psd_entry_abs_le ha hpos hle j i
        calc |M i j| * |a j i| ≤ |M i j| * L :=
              mul_le_mul_of_nonneg_left hab (abs_nonneg _)
          _ = L * |M i j| := mul_comm _ _

private lemma exists_subspace_finrank_eq {n d : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    (hd : d ≤ Module.finrank ℝ S) :
    ∃ W : Submodule ℝ (Fin n → ℝ), W ≤ S ∧ Module.finrank ℝ W = d := by
  let b := Module.finBasis ℝ S
  let f : Fin d ↪ Fin (Module.finrank ℝ S) := Fin.castLEEmb hd
  let W : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ (Set.range fun i : Fin d => (b (f i) : Fin n → ℝ))
  refine ⟨W, ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b (f i)).2
  · have hlin : LinearIndependent ℝ (fun i : Fin d => (b (f i) : Fin n → ℝ)) := by
      have h1 : LinearIndependent ℝ (fun i : Fin d => b (f i)) :=
        b.linearIndependent.comp f f.injective
      exact h1.map' S.subtype S.ker_subtype
    rw [finrank_span_eq_card hlin, Fintype.card_fin]

private lemma exists_proj_admissible {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {L : ℝ} (hL : 1 ≤ L)
    (p : Fin n → ℝ) :
    ∃ a : Matrix (Fin n) (Fin n) ℝ, IsAdmissible n k L p a ∧ a.trace = ((n - k : ℕ) : ℝ) := by
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => dotProduct p v
      map_add' := fun u v => dotProduct_add p u v
      map_smul' := fun c v => by simp [dotProduct_smul] }
  have hker : n - k ≤ Module.finrank ℝ (LinearMap.ker φ) := by
    have hrt := LinearMap.finrank_range_add_finrank_ker φ
    have hrg : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
      calc Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ ℝ := Submodule.finrank_le _
        _ = 1 := Module.finrank_self ℝ
    have hdom : Module.finrank ℝ (Fin n → ℝ) = n := by
      rw [Module.finrank_pi, Fintype.card_fin]
    omega
  obtain ⟨W, hWS, hWdim⟩ := exists_subspace_finrank_eq (LinearMap.ker φ) hker
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let W' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W.map e.toLinearMap
  have hdim : Module.finrank ℝ W' = n - k := by
    rw [LinearEquiv.finrank_map_eq e W, hWdim]
  let ob := stdOrthonormalBasis ℝ W'
  let d := Module.finrank ℝ W'
  let u : Fin d → (Fin n → ℝ) := fun j => (ob j).1.ofLp
  have hu_mem : ∀ j, u j ∈ W := by
    intro j
    rcases (ob j).2 with ⟨v, hv, hve⟩
    have : u j = v := by
      have h := congr_arg WithLp.ofLp hve
      simpa [u, e] using h.symm
    rw [this]; exact hv
  have hu_orth : ∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0 := by
    intro i j
    have h1 := orthonormal_iff_ite.mp ob.orthonormal i j
    have h2 : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (ob i).1 (ob j).1 =
        dotProduct (u i) (u j) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, dotProduct, u]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [← h2]
    simpa [Submodule.coe_inner] using h1
  let P : Matrix (Fin n) (Fin n) ℝ := ∑ j : Fin d, Matrix.vecMulVec (u j) (u j)
  have hP_t : P.transpose = P := by
    ext r s
    simp only [P, Matrix.transpose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    apply Finset.sum_congr rfl; intro j _; ring
  have hvec_mulVec : ∀ (j : Fin d) (v : Fin n → ℝ),
      (Matrix.vecMulVec (u j) (u j)).mulVec v = dotProduct (u j) v • u j := by
    intro j v; funext r
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro s _; ring
  have hP_mulVec : ∀ v : Fin n → ℝ, P.mulVec v = ∑ j : Fin d, dotProduct (u j) v • u j := by
    intro v
    simp only [P, Matrix.sum_mulVec, hvec_mulVec]
  have hP_quad : ∀ v : Fin n → ℝ, dotProduct v (P.mulVec v) = ∑ j : Fin d, (dotProduct (u j) v) ^ 2 := by
    intro v
    rw [hP_mulVec, dotProduct_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm v (u j), sq]
  have hP_pos : ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (P.mulVec v) := fun v => by
    rw [hP_quad]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP_le : ∀ v : Fin n → ℝ, dotProduct v (P.mulVec v) ≤ L * dotProduct v v := by
    intro v
    let w : Fin n → ℝ := v - ∑ j : Fin d, dotProduct (u j) v • u j
    have hww : 0 ≤ dotProduct w w := dotProduct_self_nonneg w
    have hsum_v : dotProduct (∑ j : Fin d, dotProduct (u j) v • u j) v =
        ∑ j : Fin d, (dotProduct (u j) v) ^ 2 := by
      simp [sum_dotProduct, smul_dotProduct, sq]
    have hsum_sum : dotProduct (∑ j : Fin d, dotProduct (u j) v • u j)
        (∑ j : Fin d, dotProduct (u j) v • u j) =
        ∑ j : Fin d, (dotProduct (u j) v) ^ 2 := by
      simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hu_orth]
      apply Finset.sum_congr rfl; intro i _
      simp [sq]
    have hexp : dotProduct w w = dotProduct v v - ∑ j : Fin d, (dotProduct (u j) v) ^ 2 := by
      dsimp only [w]
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hsum_v, hsum_sum,
        dotProduct_comm v (∑ j : Fin d, dotProduct (u j) v • u j), hsum_v]
      ring
    rw [hP_quad]
    have hvv : 0 ≤ dotProduct v v := dotProduct_self_nonneg v
    nlinarith
  have hP_p : P.mulVec p = 0 := by
    rw [hP_mulVec]
    apply Finset.sum_eq_zero; intro j _
    have hjp : dotProduct (u j) p = 0 := by
      rw [dotProduct_comm]
      exact hWS (hu_mem j)
    simp [hjp]
  let W_span : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range u)
  have hu_lin : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hcoeff j
    have hdot := congr_arg (fun v => dotProduct (u j) v) hcoeff
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at hdot
    have hsum : ∑ i : Fin d, coeff i * dotProduct (u j) (u i) = coeff j := by
      rw [Finset.sum_eq_single j]
      · rw [hu_orth j j]; simp
      · intro i _ hij; rw [hu_orth j i, if_neg (Ne.symm hij), mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    linarith
  have hW_span_dim : Module.finrank ℝ W_span = n - k := by
    rw [finrank_span_eq_card hu_lin, Fintype.card_fin]
    exact hdim
  have hP_fix : ∀ v ∈ W_span, P.mulVec v = v := by
    intro v hv
    let K : Submodule ℝ (Fin n → ℝ) :=
      { carrier := {x | P.mulVec x = x}
        add_mem' := fun {x y} hx hy => by
          change P.mulVec (x + y) = x + y
          rw [Matrix.mulVec_add, show P.mulVec x = x from hx, show P.mulVec y = y from hy]
        zero_mem' := by simp
        smul_mem' := fun r {x} hx => by
          change P.mulVec (r • x) = r • x
          rw [Matrix.mulVec_smul, show P.mulVec x = x from hx] }
    have hsub : W_span ≤ K := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show P.mulVec (u j) = u j
      rw [hP_mulVec, Finset.sum_eq_single j]
      · rw [hu_orth j j]; simp
      · intro i _ hij; rw [hu_orth i j, if_neg hij]; simp
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact hsub hv
  have hP_tr : P.trace = ((n - k : ℕ) : ℝ) := by
    have htr : P.trace = ∑ j : Fin d, (Matrix.vecMulVec (u j) (u j)).trace := by
      simp only [P, Matrix.trace_sum]
    rw [htr]
    have hterm : ∀ j : Fin d, (Matrix.vecMulVec (u j) (u j)).trace = 1 := fun j => by
      have h1 : (Matrix.vecMulVec (u j) (u j)).trace = dotProduct (u j) (u j) := by
        simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct]
      rw [h1, hu_orth j j]; simp
    simp [hterm, d, hdim]
  refine ⟨P, ⟨hP_t, hP_pos, hP_p, ⟨W_span, hW_span_dim, fun v hv => by rw [hP_fix v hv]⟩, hP_le⟩,
    hP_tr⟩

private lemma isHermitian_of_transpose_eq {n : ℕ} {a : Matrix (Fin n) (Fin n) ℝ}
    (ha : a.transpose = a) : a.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ha

private lemma quad_spectral {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (v : Fin n → ℝ) :
    dotProduct v ((U * Matrix.diagonal d * U.transpose).mulVec v) =
      ∑ i : Fin n, d i * (U.transpose.mulVec v i) ^ 2 := by
  have h1 : (U * Matrix.diagonal d * U.transpose).mulVec v =
      U.mulVec ((Matrix.diagonal d).mulVec (U.transpose.mulVec v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl; intro i _; ring

private lemma dotProduct_orthogonal_coords {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hUUT : U * U.transpose = 1) (v : Fin n → ℝ) :
    dotProduct v v = ∑ i : Fin n, (U.transpose.mulVec v i) ^ 2 := by
  have h := quad_spectral U (fun _ => 1) v
  have hdiag : (Matrix.diagonal (fun _ : Fin n => (1 : ℝ))) = 1 := Matrix.diagonal_one
  rw [hdiag, Matrix.mul_one, hUUT, Matrix.one_mulVec] at h
  simpa using h

private lemma trace_ge_of_admissible {n k : ℕ} {L : ℝ} {p : Fin n → ℝ}
    {a : Matrix (Fin n) (Fin n) ℝ} (ha : IsAdmissible n k L p a) :
    ((n - k : ℕ) : ℝ) ≤ a.trace := by
  rcases ha with ⟨haT, hapos, -, ⟨W, hWdim, hWge⟩, -⟩
  have hH : a.IsHermitian := isHermitian_of_transpose_eq haT
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary.val
  let ev : Fin n → ℝ := hH.eigenvalues
  have hU_mem := hH.eigenvectorUnitary.prop
  have hUTU : U.transpose * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hU_mem.1
  have hUUT : U * U.transpose = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hU_mem.2
  have hspec : a = U * Matrix.diagonal ev * U.transpose := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, U, ev] using hH.spectral_theorem
  have hev_nonneg : ∀ i : Fin n, 0 ≤ ev i := by
    intro i
    let u : Fin n → ℝ := fun r => U r i
    have hmul : a * U = U * Matrix.diagonal ev := by
      rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, hUTU, Matrix.mul_one]
    have hu_mulVec : a.mulVec u = ev i • u := by
      funext r
      have hri := congr_fun (congr_fun hmul r) i
      rw [Matrix.mul_diagonal] at hri
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, u] at hri ⊢
      rw [hri, mul_comm]
    have huu : dotProduct u u = 1 := by
      have h := congr_fun (congr_fun hUTU i) i
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, u] using h
    have h := hapos u
    rw [hu_mulVec, dotProduct_smul, smul_eq_mul, huu, mul_one] at h
    exact h
  let I : Finset (Fin n) := Finset.univ.filter fun i => 1 ≤ ev i
  have hI_card : n - k ≤ I.card := by
    let T : W →ₗ[ℝ] (I → ℝ) :=
      { toFun := fun w i => U.transpose.mulVec w.1 i.1
        map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun r x => by ext i; simp [Matrix.mulVec_smul] }
    have hT_inj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      by_contra hne
      have hw0 : w.1 ≠ 0 := fun h => hne (Subtype.ext h)
      have hww_pos : 0 < dotProduct w.1 w.1 := by
        have hex : ∃ r, w.1 r ≠ 0 := by
          by_contra h; push Not at h; exact hw0 (funext h)
        obtain ⟨r, hr⟩ := hex
        exact lt_of_lt_of_le (mul_self_pos.mpr hr)
          (Finset.single_le_sum (f := fun j => w.1 j * w.1 j)
            (fun _ _ => mul_self_nonneg _) (Finset.mem_univ r))
      have hge := hWge w.1 w.2
      rw [hspec, quad_spectral, dotProduct_orthogonal_coords hUUT] at hge
      have hzeroI : ∀ i ∈ I, U.transpose.mulVec w.1 i = 0 := fun i hi =>
        congr_fun hw ⟨i, hi⟩
      have hpos_ex : ∃ i : Fin n, 0 < (U.transpose.mulVec w.1 i) ^ 2 := by
        by_contra hall; push Not at hall
        have hsum0 : ∑ i : Fin n, (U.transpose.mulVec w.1 i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (sq_nonneg _)
        rw [dotProduct_orthogonal_coords hUUT] at hww_pos
        linarith
      obtain ⟨i₀, hi₀⟩ := hpos_ex
      have hi₀_notI : i₀ ∉ I := by
        intro hmem; rw [hzeroI i₀ hmem] at hi₀; norm_num at hi₀
      have hev_lt : ev i₀ < 1 := by
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi₀_notI
        exact hi₀_notI
      have hlt : ∑ i : Fin n, ev i * (U.transpose.mulVec w.1 i) ^ 2 <
          ∑ i : Fin n, (U.transpose.mulVec w.1 i) ^ 2 := by
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        · by_cases hi : i ∈ I
          · rw [hzeroI i hi]; simp
          · have hlti : ev i < 1 := by
              simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
              exact hi
            nlinarith [sq_nonneg (U.transpose.mulVec w.1 i)]
        · nlinarith
      linarith
    have hfr := LinearMap.finrank_le_finrank_of_injective hT_inj
    rw [hWdim, Module.finrank_pi, Fintype.card_coe] at hfr
    exact hfr
  have hatr : a.trace = ∑ i : Fin n, ev i := by
    rw [hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUTU, Matrix.one_mul,
      Matrix.trace_diagonal]
  rw [hatr]
  calc ((n - k : ℕ) : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hI_card
    _ = ∑ _i ∈ I, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ I, ev i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : Fin n, ev i :=
        Finset.sum_le_univ_sum_of_nonneg hev_nonneg

private def pdeFSet (n k : ℕ) (L : ℝ) (p : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {r : ℝ | ∃ a, IsAdmissible n k L p a ∧ r = -(1 / 2 : ℝ) * (M * a).trace}

private lemma pdeF_eq_sInf (n k : ℕ) (L : ℝ) (p : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    pdeF n k L p M = sInf (pdeFSet n k L p M) := by
  unfold pdeF pdeFSet
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, IsAdmissible, and_assoc]

private lemma pdeFSet_nonempty (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (L : ℝ) (hL : 1 ≤ L)
    (p : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : (pdeFSet n k L p M).Nonempty := by
  obtain ⟨a, ha, -⟩ := exists_proj_admissible hk1 hkn hL p
  exact ⟨-(1 / 2 : ℝ) * (M * a).trace, a, ha, rfl⟩

private lemma pdeFSet_bddBelow (n k : ℕ) (L : ℝ) (p : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    BddBelow (pdeFSet n k L p M) := by
  refine ⟨-(1 / 2 : ℝ) * (L * ∑ i : Fin n, ∑ j : Fin n, |M i j|), ?_⟩
  rintro r ⟨a, ⟨ha, hpos, -, -, hle⟩, rfl⟩
  have h := abs_trace_mul_le (M := M) ha hpos hle
  linarith [(abs_le.mp h).2]

private lemma pdeF_le_of_admissible {n k : ℕ} {L : ℝ} {p : Fin n → ℝ}
    {M a : Matrix (Fin n) (Fin n) ℝ} (ha : IsAdmissible n k L p a) :
    pdeF n k L p M ≤ -(1 / 2 : ℝ) * (M * a).trace := by
  rw [pdeF_eq_sInf]
  exact csInf_le (pdeFSet_bddBelow n k L p M) ⟨a, ha, rfl⟩

private lemma le_pdeF_of_forall_admissible {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {L : ℝ}
    (hL : 1 ≤ L) {p : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (h : ∀ a, IsAdmissible n k L p a → c ≤ -(1 / 2 : ℝ) * (M * a).trace) :
    c ≤ pdeF n k L p M := by
  rw [pdeF_eq_sInf]
  refine le_csInf (pdeFSet_nonempty n k hk1 hkn L hL p M) ?_
  rintro r ⟨a, ha, rfl⟩
  exact h a ha

private lemma abs_pdeF_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {L : ℝ} (hL : 1 ≤ L)
    (p : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    |pdeF n k L p M| ≤ (1 / 2 : ℝ) * L * ∑ i : Fin n, ∑ j : Fin n, |M i j| := by
  apply abs_le.mpr; constructor
  · apply le_pdeF_of_forall_admissible hk1 hkn hL
    rintro a ⟨ha, hpos, -, -, hle⟩
    have h := abs_trace_mul_le (M := M) ha hpos hle
    linarith [(abs_le.mp h).2]
  · obtain ⟨a, ha, -⟩ := exists_proj_admissible hk1 hkn hL p
    have h1 := pdeF_le_of_admissible (M := M) ha
    have h2 := abs_trace_mul_le (M := M) ha.1 ha.2.1 ha.2.2.2.2
    linarith [(abs_le.mp h2).1]

private lemma pdeF_sub_le_of_entry_dist {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {L : ℝ}
    (hL : 1 ≤ L) (p : Fin n → ℝ) {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hdist : ∀ i j, |M₁ i j - M₂ i j| ≤ δ) :
    pdeF n k L p M₁ - pdeF n k L p M₂ ≤ (1 / 2 : ℝ) * L * (n : ℝ) ^ 2 * δ := by
  have hgoal : pdeF n k L p M₁ - (1 / 2 : ℝ) * L * (n : ℝ) ^ 2 * δ ≤ pdeF n k L p M₂ := by
    apply le_pdeF_of_forall_admissible hk1 hkn hL
    intro a ha
    have h1 := pdeF_le_of_admissible (M := M₁) ha
    have htr := abs_trace_mul_le (M := M₁ - M₂) ha.1 ha.2.1 ha.2.2.2.2
    have hsum : ∑ i : Fin n, ∑ j : Fin n, |(M₁ - M₂) i j| ≤ (n : ℝ) ^ 2 * δ := by
      calc ∑ i : Fin n, ∑ j : Fin n, |M₁ i j - M₂ i j|
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, δ :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hdist i j
        _ = (n : ℝ) ^ 2 * δ := by simp [sq]; ring
    have htr2 : |(M₁ * a).trace - (M₂ * a).trace| ≤ L * ((n : ℝ) ^ 2 * δ) := by
      rw [← Matrix.trace_sub, ← Matrix.sub_mul]
      exact le_trans htr (mul_le_mul_of_nonneg_left hsum (by linarith))
    linarith [(abs_le.mp htr2).1]
  linarith

private lemma pdeF_scalar {n k : ℕ} (hk1 : 1 ≤ k) (hklt : k < n) {L lam : ℝ}
    (hL : 1 ≤ L) (hlam : 0 < lam) (p : Fin n → ℝ) :
    pdeF n k L p ((-(2 * lam / ((n - k : ℕ) : ℝ))) • (1 : Matrix (Fin n) (Fin n) ℝ)) = lam := by
  have hd_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - k by omega)
  have hkn : k ≤ n := by omega
  apply le_antisymm
  · obtain ⟨a, ha, htr⟩ := exists_proj_admissible hk1 hkn hL p
    have hle := pdeF_le_of_admissible
      (M := (-(2 * lam / ((n - k : ℕ) : ℝ))) • (1 : Matrix (Fin n) (Fin n) ℝ)) ha
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, htr] at hle
    have hval : -(1 / 2 : ℝ) * (-(2 * lam / ((n - k : ℕ) : ℝ)) * ((n - k : ℕ) : ℝ)) = lam := by
      field_simp [hd_pos.ne']
    linarith
  · apply le_pdeF_of_forall_admissible hk1 hkn hL
    intro a ha
    have htr := trace_ge_of_admissible ha
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have hmul : (lam / ((n - k : ℕ) : ℝ)) * ((n - k : ℕ) : ℝ) ≤
        (lam / ((n - k : ℕ) : ℝ)) * a.trace :=
      mul_le_mul_of_nonneg_left htr (by positivity)
    have hcancel : (lam / ((n - k : ℕ) : ℝ)) * ((n - k : ℕ) : ℝ) = lam := by
      field_simp [hd_pos.ne']
    have hrew : -(1 / 2 : ℝ) * (-(2 * lam / ((n - k : ℕ) : ℝ)) * a.trace) =
        (lam / ((n - k : ℕ) : ℝ)) * a.trace := by ring
    linarith

private def ballSet (n k : ℕ) (L : ℝ) (p : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (p' : Fin n → ℝ) (M' : Matrix (Fin n) (Fin n) ℝ),
    M'.transpose = M' ∧ (∀ i, |p' i - p i| < ε) ∧ (∀ i j, |M' i j - M i j| < ε) ∧
    r = pdeF n k L p' M'}

private lemma ballSet_nonempty {n k : ℕ} (L : ℝ) (p : Fin n → ℝ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.transpose = M) {ε : ℝ} (hε : 0 < ε) :
    (ballSet n k L p M ε).Nonempty :=
  ⟨pdeF n k L p M, p, M, hM, fun _ => by simpa using hε, fun _ _ => by simpa using hε, rfl⟩

private lemma ballSet_bdd {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {L : ℝ} (hL : 1 ≤ L)
    (p : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    BddBelow (ballSet n k L p M ε) ∧ BddAbove (ballSet n k L p M ε) := by
  let C := (1 / 2 : ℝ) * L * ∑ i : Fin n, ∑ j : Fin n, (|M i j| + ε)
  have hbound : ∀ r ∈ ballSet n k L p M ε, |r| ≤ C := by
    rintro r ⟨p', M', -, -, hM', rfl⟩
    have h1 := abs_pdeF_le hk1 hkn hL p' M'
    have h2 : ∑ i : Fin n, ∑ j : Fin n, |M' i j| ≤ ∑ i : Fin n, ∑ j : Fin n, (|M i j| + ε) := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      have htri : |M' i j| - |M i j| ≤ |M' i j - M i j| := abs_sub_abs_le_abs_sub _ _
      linarith [hM' i j]
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
  exact ⟨⟨-C, fun r hr => (abs_le.mp (hbound r hr)).1⟩,
    ⟨C, fun r hr => (abs_le.mp (hbound r hr)).2⟩⟩

private lemma pdeFLower_scalar {n k : ℕ} (hk1 : 1 ≤ k) (hklt : k < n) {L lam : ℝ}
    (hL : 1 ≤ L) (hlam : 0 < lam) (p : Fin n → ℝ) :
    pdeFLower n k L p ((-(2 * lam / ((n - k : ℕ) : ℝ))) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      lam := by
  let M₀ : Matrix (Fin n) (Fin n) ℝ := (-(2 * lam / ((n - k : ℕ) : ℝ))) • 1
  have hM₀ : M₀.transpose = M₀ := by simp [M₀, Matrix.transpose_smul]
  have hkn : k ≤ n := by omega
  apply le_antisymm
  · unfold pdeFLower
    apply csSup_le
    · exact ⟨_, 1, zero_lt_one, rfl⟩
    · rintro m ⟨ε, hε, rfl⟩
      have hle := csInf_le (ballSet_bdd hk1 hkn hL p M₀ ε).1
        ⟨p, M₀, hM₀, fun _ => by simpa using hε, fun _ _ => by simpa using hε, rfl⟩
      rw [pdeF_scalar hk1 hklt hL hlam p] at hle
      exact hle
  · apply le_of_forall_pos_le_add
    intro γ hγ
    let K : ℝ := (1 / 2 : ℝ) * L * (n : ℝ) ^ 2 + 1
    have hK : 0 < K := by dsimp [K]; positivity
    let ε : ℝ := γ / K
    have hε : 0 < ε := div_pos hγ hK
    have hbdd : BddAbove {m : ℝ | ∃ ε' : ℝ, 0 < ε' ∧ m = sInf (ballSet n k L p M₀ ε')} := by
      refine ⟨lam, ?_⟩
      rintro m ⟨ε', hε', rfl⟩
      have hle := csInf_le (ballSet_bdd hk1 hkn hL p M₀ ε').1
        ⟨p, M₀, hM₀, fun _ => by simpa using hε', fun _ _ => by simpa using hε', rfl⟩
      rw [pdeF_scalar hk1 hklt hL hlam p] at hle
      exact hle
    have hge : lam - γ ≤ sInf (ballSet n k L p M₀ ε) := by
      apply le_csInf (ballSet_nonempty L p hM₀ hε)
      rintro r ⟨p', M', -, -, hM', rfl⟩
      have hlip := pdeF_sub_le_of_entry_dist hk1 hkn hL p' (M₁ := M₀) (M₂ := M') (δ := ε)
        (fun i j => by rw [abs_sub_comm]; exact (hM' i j).le)
      rw [pdeF_scalar hk1 hklt hL hlam p'] at hlip
      have herr : (1 / 2 : ℝ) * L * (n : ℝ) ^ 2 * ε ≤ γ := by
        have h1 : (1 / 2 : ℝ) * L * (n : ℝ) ^ 2 * ε ≤ K * ε := by
          dsimp [K]; nlinarith
        have h2 : K * ε = γ := by dsimp [ε]; field_simp [hK.ne']
        linarith
      linarith
    have hsup : sInf (ballSet n k L p M₀ ε) ≤ pdeFLower n k L p M₀ := by
      exact le_csSup hbdd ⟨ε, hε, rfl⟩
    linarith

private lemma pdeFUpper_scalar {n k : ℕ} (hk1 : 1 ≤ k) (hklt : k < n) {L lam : ℝ}
    (hL : 1 ≤ L) (hlam : 0 < lam) (p : Fin n → ℝ) :
    pdeFUpper n k L p ((-(2 * lam / ((n - k : ℕ) : ℝ))) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      lam := by
  let M₀ : Matrix (Fin n) (Fin n) ℝ := (-(2 * lam / ((n - k : ℕ) : ℝ))) • 1
  have hM₀ : M₀.transpose = M₀ := by simp [M₀, Matrix.transpose_smul]
  have hkn : k ≤ n := by omega
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro γ hγ
    let K : ℝ := (1 / 2 : ℝ) * L * (n : ℝ) ^ 2 + 1
    have hK : 0 < K := by dsimp [K]; positivity
    let ε : ℝ := γ / K
    have hε : 0 < ε := div_pos hγ hK
    have hbdd : BddBelow {m : ℝ | ∃ ε' : ℝ, 0 < ε' ∧ m = sSup (ballSet n k L p M₀ ε')} := by
      refine ⟨lam, ?_⟩
      rintro m ⟨ε', hε', rfl⟩
      have hge := le_csSup (ballSet_bdd hk1 hkn hL p M₀ ε').2
        ⟨p, M₀, hM₀, fun _ => by simpa using hε', fun _ _ => by simpa using hε', rfl⟩
      rw [pdeF_scalar hk1 hklt hL hlam p] at hge
      exact hge
    have hle : sSup (ballSet n k L p M₀ ε) ≤ lam + γ := by
      apply csSup_le (ballSet_nonempty L p hM₀ hε)
      rintro r ⟨p', M', -, -, hM', rfl⟩
      have hlip := pdeF_sub_le_of_entry_dist hk1 hkn hL p' (M₁ := M') (M₂ := M₀) (δ := ε)
        (fun i j => (hM' i j).le)
      rw [pdeF_scalar hk1 hklt hL hlam p'] at hlip
      have herr : (1 / 2 : ℝ) * L * (n : ℝ) ^ 2 * ε ≤ γ := by
        have h1 : (1 / 2 : ℝ) * L * (n : ℝ) ^ 2 * ε ≤ K * ε := by
          dsimp [K]; nlinarith
        have h2 : K * ε = γ := by dsimp [ε]; field_simp [hK.ne']
        linarith
      linarith
    have hinf : pdeFUpper n k L p M₀ ≤ sSup (ballSet n k L p M₀ ε) :=
      csInf_le hbdd ⟨ε, hε, rfl⟩
    linarith
  · unfold pdeFUpper
    apply le_csInf
    · exact ⟨_, 1, zero_lt_one, rfl⟩
    · rintro m ⟨ε, hε, rfl⟩
      have hge := le_csSup (ballSet_bdd hk1 hkn hL p M₀ ε).2
        ⟨p, M₀, hM₀, fun _ => by simpa using hε, fun _ _ => by simpa using hε, rfl⟩
      rw [pdeF_scalar hk1 hklt hL hlam p] at hge
      exact hge

-- ============================================================================
-- Section 2: Smoothness, gradient, and Hessian of the quadratic ball profile
-- ============================================================================

private lemma fderiv_apply_eq_of_hasDerivAt {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x v : Fin n → ℝ} {d : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ => f (x + t • v)) d (0 : ℝ)) :
    fderiv ℝ f x v = d := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  exact (hfx.comp_hasDerivAt (0 : ℝ) hline).unique hd

private def quadProfile {n : ℕ} (d : ℕ) (c : Fin n → ℝ) (R lam : ℝ) (y : Fin n → ℝ) : ℝ :=
  lam * ((R ^ 2 - dotProduct (y - c) (y - c)) / (d : ℝ))

private lemma quadProfile_contDiff {n : ℕ} (d : ℕ) (c : Fin n → ℝ) (R lam : ℝ) :
    ContDiff ℝ 2 (quadProfile d c R lam) := by
  unfold quadProfile
  have hdot : ContDiff ℝ 2 (fun y : Fin n → ℝ => dotProduct (y - c) (y - c)) := by
    have heq : (fun y : Fin n → ℝ => dotProduct (y - c) (y - c)) =
        fun y => ∑ i : Fin n, (y i - c i) * (y i - c i) := by
      funext y; simp [dotProduct]
    rw [heq]
    exact ContDiff.sum fun i _ =>
      ((contDiff_apply ℝ ℝ i).sub contDiff_const).mul
        ((contDiff_apply ℝ ℝ i).sub contDiff_const)
  exact contDiff_const.mul ((contDiff_const.sub hdot).div_const _)

private lemma grad_quadProfile {n : ℕ} (d : ℕ) (c : Fin n → ℝ) (R lam : ℝ)
    (x : Fin n → ℝ) (j : Fin n) :
    grad (quadProfile d c R lam) x j = -(2 * lam / (d : ℝ)) * (x j - c j) := by
  unfold grad
  have hdiff : DifferentiableAt ℝ (quadProfile d c R lam) x :=
    (quadProfile_contDiff d c R lam).differentiable (by norm_num) x
  apply fderiv_apply_eq_of_hasDerivAt hdiff
  have hfun : (fun t : ℝ => quadProfile d c R lam (x + t • Pi.single j (1 : ℝ))) =
      fun t : ℝ => quadProfile d c R lam x -
        (lam / (d : ℝ)) * (2 * (x j - c j) * t + t ^ 2) := by
    funext t
    have hdot_shift : dotProduct (x + t • Pi.single j (1 : ℝ) - c)
        (x + t • Pi.single j (1 : ℝ) - c) =
        dotProduct (x - c) (x - c) + 2 * (x j - c j) * t + t ^ 2 := by
      simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ i : Fin n,
          (x i + t * (Pi.single j (1 : ℝ) : Fin n → ℝ) i - c i) *
          (x i + t * (Pi.single j (1 : ℝ) : Fin n → ℝ) i - c i) =
          (x i - c i) * (x i - c i) +
            if i = j then 2 * (x j - c j) * t + t ^ 2 else 0 := by
        intro i
        by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
      ring
    unfold quadProfile
    rw [hdot_shift]
    ring
  rw [hfun]
  have hd0 : HasDerivAt (fun t : ℝ => 2 * (x j - c j) * t) (2 * (x j - c j)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * (x j - c j))
  have hd1 : HasDerivAt (fun t : ℝ => 2 * (x j - c j) * t + t ^ 2) (2 * (x j - c j)) 0 :=
    (hd0.add (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv (by norm_num)
  have hd2 : HasDerivAt
      (fun t : ℝ => quadProfile d c R lam x - (lam / (d : ℝ)) * (2 * (x j - c j) * t + t ^ 2))
      (0 - (lam / (d : ℝ)) * (2 * (x j - c j))) 0 :=
    (hasDerivAt_const (0 : ℝ) (quadProfile d c R lam x)).sub (hd1.const_mul (lam / (d : ℝ)))
  have hval : 0 - (lam / (d : ℝ)) * (2 * (x j - c j)) = -(2 * lam / (d : ℝ)) * (x j - c j) := by
    ring
  rwa [hval] at hd2

private lemma hess_quadProfile {n : ℕ} (d : ℕ) (c : Fin n → ℝ) (R lam : ℝ) (x : Fin n → ℝ) :
    hess (quadProfile d c R lam) x =
      (-(2 * lam / (d : ℝ))) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  unfold hess
  have hgfun : (fun y => grad (quadProfile d c R lam) y j) =
      fun y => -(2 * lam / (d : ℝ)) * (y j - c j) := by
    funext y; exact grad_quadProfile d c R lam y j
  rw [hgfun]
  have hdiff : DifferentiableAt ℝ (fun y : Fin n → ℝ => -(2 * lam / (d : ℝ)) * (y j - c j)) x := by
    fun_prop
  have hd : HasDerivAt
      (fun t : ℝ => -(2 * lam / (d : ℝ)) *
        ((x + t • (Pi.single i (1 : ℝ) : Fin n → ℝ)) j - c j))
      (-(2 * lam / (d : ℝ)) * (if i = j then (1 : ℝ) else 0)) 0 := by
    have hline : (fun t : ℝ => -(2 * lam / (d : ℝ)) *
        ((x + t • (Pi.single i (1 : ℝ) : Fin n → ℝ)) j - c j)) =
        fun t : ℝ => -(2 * lam / (d : ℝ)) * (x j - c j) +
          (-(2 * lam / (d : ℝ)) * (if i = j then (1 : ℝ) else 0)) * t := by
      funext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij, Ne.symm hij]
    rw [hline]
    have hd1 : HasDerivAt
        (fun t : ℝ => (-(2 * lam / (d : ℝ)) * (if i = j then (1 : ℝ) else 0)) * t)
        (-(2 * lam / (d : ℝ)) * (if i = j then (1 : ℝ) else 0)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul
        (-(2 * lam / (d : ℝ)) * (if i = j then (1 : ℝ) else 0))
    exact ((hasDerivAt_const (0 : ℝ) (-(2 * lam / (d : ℝ)) * (x j - c j))).add hd1).congr_deriv
      (by simp)
  rw [fderiv_apply_eq_of_hasDerivAt hdiff hd]
  simp [Matrix.smul_apply, Matrix.one_apply]

-- ============================================================================
-- Section 3: Compactness of the ball and semicontinuous extrema
-- ============================================================================

private lemma isCompact_eucBall {n : ℕ} (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    IsCompact {y : Fin n → ℝ | dotProduct (y - c) (y - c) ≤ R ^ 2} := by
  have hcont : Continuous (fun y : Fin n → ℝ => dotProduct (y - c) (y - c)) := by
    have heq : (fun y : Fin n → ℝ => dotProduct (y - c) (y - c)) =
        fun y => ∑ i : Fin n, (y i - c i) * (y i - c i) := by
      funext y; simp [dotProduct]
    rw [heq]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).sub continuous_const).mul ((continuous_apply i).sub continuous_const)
  have hclosed : IsClosed {y : Fin n → ℝ | dotProduct (y - c) (y - c) ≤ R ^ 2} :=
    isClosed_le hcont continuous_const
  have hsub : {y : Fin n → ℝ | dotProduct (y - c) (y - c) ≤ R ^ 2} ⊆ Metric.closedBall c R := by
    intro y hy
    have hy' : dotProduct (y - c) (y - c) ≤ R ^ 2 := hy
    rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
    intro i
    rw [Real.dist_eq]
    have hsq : (y i - c i) ^ 2 ≤ R ^ 2 := by
      have h1 : (y i - c i) * (y i - c i) ≤ dotProduct (y - c) (y - c) :=
        Finset.single_le_sum (f := fun j => (y j - c j) * (y j - c j))
          (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
      nlinarith
    have habs : |y i - c i| ^ 2 ≤ R ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (y i - c i)]
  exact (isCompact_closedBall c R).of_isClosed_subset hclosed hsub

private lemma eucBall_interior_or_frontier {n : ℕ} (c : Fin n → ℝ) (R : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ {y : Fin n → ℝ | dotProduct (y - c) (y - c) ≤ R ^ 2}) :
    x ∈ interior {y : Fin n → ℝ | dotProduct (y - c) (y - c) ≤ R ^ 2} ∨
    (x ∈ frontier {y : Fin n → ℝ | dotProduct (y - c) (y - c) ≤ R ^ 2} ∧
      dotProduct (x - c) (x - c) = R ^ 2) := by
  let K : Set (Fin n → ℝ) := {y | dotProduct (y - c) (y - c) ≤ R ^ 2}
  have hcont : Continuous (fun y : Fin n → ℝ => dotProduct (y - c) (y - c)) := by
    have heq : (fun y : Fin n → ℝ => dotProduct (y - c) (y - c)) =
        fun y => ∑ i : Fin n, (y i - c i) * (y i - c i) := by
      funext y; simp [dotProduct]
    rw [heq]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).sub continuous_const).mul ((continuous_apply i).sub continuous_const)
  by_cases hint : x ∈ interior K
  · exact Or.inl hint
  · right
    refine ⟨⟨subset_closure hx, hint⟩, ?_⟩
    have hxle : dotProduct (x - c) (x - c) ≤ R ^ 2 := hx
    apply le_antisymm hxle
    by_contra hlt
    push Not at hlt
    exact hint (mem_interior.mpr ⟨{y | dotProduct (y - c) (y - c) < R ^ 2},
      fun y (hy : dotProduct (y - c) (y - c) < R ^ 2) => le_of_lt hy,
      isOpen_lt hcont continuous_const, hlt⟩)

private lemma uUpper_bddAbove_ball {n : ℕ} {K : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ} {B : ℝ}
    (hB : ∀ x ∈ K, |u x| ≤ B) (x : Fin n → ℝ) (ε : ℝ) :
    BddAbove {r : ℝ | ∃ y ∈ K, (∀ i : Fin n, |y i - x i| < ε) ∧ r = u y} := by
  refine ⟨B, ?_⟩
  rintro r ⟨y, hy, -, rfl⟩
  exact (abs_le.mp (hB y hy)).2

private lemma uLower_bddBelow_ball {n : ℕ} {K : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ} {B : ℝ}
    (hB : ∀ x ∈ K, |u x| ≤ B) (x : Fin n → ℝ) (ε : ℝ) :
    BddBelow {r : ℝ | ∃ y ∈ K, (∀ i : Fin n, |y i - x i| < ε) ∧ r = u y} := by
  refine ⟨-B, ?_⟩
  rintro r ⟨y, hy, -, rfl⟩
  exact (abs_le.mp (hB y hy)).1

private lemma uUpper_ge {n : ℕ} {K : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ} {B : ℝ}
    (hB : ∀ x ∈ K, |u x| ≤ B) {x : Fin n → ℝ} (hx : x ∈ K) :
    u x ≤ uUpper K u x := by
  unfold uUpper
  apply le_csInf
  · exact ⟨_, 1, zero_lt_one, rfl⟩
  · rintro m ⟨ε, hε, rfl⟩
    exact le_csSup (uUpper_bddAbove_ball hB x ε) ⟨x, hx, fun _ => by simpa using hε, rfl⟩

private lemma uLower_le {n : ℕ} {K : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ} {B : ℝ}
    (hB : ∀ x ∈ K, |u x| ≤ B) {x : Fin n → ℝ} (hx : x ∈ K) :
    uLower K u x ≤ u x := by
  unfold uLower
  apply csSup_le
  · exact ⟨_, 1, zero_lt_one, rfl⟩
  · rintro m ⟨ε, hε, rfl⟩
    exact csInf_le (uLower_bddBelow_ball hB x ε) ⟨x, hx, fun _ => by simpa using hε, rfl⟩

private lemma uUpper_le_bound {n : ℕ} {K : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ} {M : ℝ}
    (hM : ∀ x ∈ K, u x ≤ M) {x : Fin n → ℝ} (hx : x ∈ K) :
    uUpper K u x ≤ M := by
  unfold uUpper
  have hbdd : BddBelow {m : ℝ | ∃ ε : ℝ, 0 < ε ∧
      m = sSup {r : ℝ | ∃ y ∈ K, (∀ i : Fin n, |y i - x i| < ε) ∧ r = u y}} := by
    refine ⟨u x, ?_⟩
    rintro m ⟨ε, hε, rfl⟩
    exact le_csSup ⟨M, by rintro r ⟨y, hy, -, rfl⟩; exact hM y hy⟩
      ⟨x, hx, fun _ => by simpa using hε, rfl⟩
  refine le_trans (csInf_le hbdd ⟨1, zero_lt_one, rfl⟩) ?_
  apply csSup_le
  · exact ⟨u x, x, hx, fun _ => by simp, rfl⟩
  · rintro r ⟨y, hy, -, rfl⟩
    exact hM y hy

private lemma uUpper_abs_le {n : ℕ} {K : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ} {B : ℝ}
    (hB : ∀ x ∈ K, |u x| ≤ B) {x : Fin n → ℝ} (hx : x ∈ K) :
    |uUpper K u x| ≤ B := by
  apply abs_le.mpr; constructor
  · exact le_trans (abs_le.mp (hB x hx)).1 (uUpper_ge hB hx)
  · exact uUpper_le_bound (fun y hy => (abs_le.mp (hB y hy)).2) hx

private lemma exists_near_of_lt_uUpper {n : ℕ} {K : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ} {B : ℝ}
    (hB : ∀ x ∈ K, |u x| ≤ B) {x : Fin n → ℝ} (hx : x ∈ K) {r : ℝ} (hr : r < uUpper K u x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ K, (∀ i : Fin n, |y i - x i| < ε) ∧ r < u y := by
  have hbdd : BddBelow {m : ℝ | ∃ ε' : ℝ, 0 < ε' ∧
      m = sSup {s : ℝ | ∃ y ∈ K, (∀ i : Fin n, |y i - x i| < ε') ∧ s = u y}} := by
    refine ⟨u x, ?_⟩
    rintro m ⟨ε', hε', rfl⟩
    exact le_csSup (uUpper_bddAbove_ball hB x ε') ⟨x, hx, fun _ => by simpa using hε', rfl⟩
  have hlt_sup : r < sSup {s : ℝ | ∃ y ∈ K, (∀ i : Fin n, |y i - x i| < ε) ∧ s = u y} :=
    lt_of_lt_of_le hr (csInf_le hbdd ⟨ε, hε, rfl⟩)
  have hne : ({s : ℝ | ∃ y ∈ K, (∀ i : Fin n, |y i - x i| < ε) ∧ s = u y}).Nonempty :=
    ⟨u x, x, hx, fun _ => by simpa using hε, rfl⟩
  obtain ⟨s, ⟨y, hy, hdist, rfl⟩, hs⟩ := exists_lt_of_lt_csSup hne hlt_sup
  exact ⟨y, hy, hdist, hs⟩

private lemma uUpper_uUpper {n : ℕ} {K : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ} {B : ℝ}
    (hB : ∀ x ∈ K, |u x| ≤ B) {x : Fin n → ℝ} (hx : x ∈ K) :
    uUpper K (uUpper K u) x = uUpper K u x := by
  have hBu : ∀ y ∈ K, |uUpper K u y| ≤ B := fun y hy => uUpper_abs_le hB hy
  apply le_antisymm _ (uUpper_ge hBu hx)
  by_contra hlt
  push Not at hlt
  set r := (uUpper K u x + uUpper K (uUpper K u) x) / 2 with hr_eq
  have hr1 : uUpper K u x < r := by linarith
  have hr2 : r < uUpper K (uUpper K u) x := by linarith
  unfold uUpper at hr1
  have hne : ({m : ℝ | ∃ ε : ℝ, 0 < ε ∧
      m = sSup {s : ℝ | ∃ y ∈ K, (∀ i : Fin n, |y i - x i| < ε) ∧ s = u y}}).Nonempty :=
    ⟨_, 1, zero_lt_one, rfl⟩
  obtain ⟨m, ⟨ε, hε, rfl⟩, hm⟩ := exists_lt_of_csInf_lt hne hr1
  obtain ⟨y, hy, hdisty, hry⟩ := exists_near_of_lt_uUpper hBu hx hr2 (half_pos hε)
  obtain ⟨z, hz, hdistz, hrz⟩ := exists_near_of_lt_uUpper hB hy hry (half_pos hε)
  have hdzx : ∀ i, |z i - x i| < ε := by
    intro i
    calc |z i - x i| = |(z i - y i) + (y i - x i)| := by ring_nf
      _ ≤ |z i - y i| + |y i - x i| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hdistz i) (hdisty i)
      _ = ε := add_halves ε
  have hle_m := le_csSup (uUpper_bddAbove_ball hB x ε) ⟨z, hz, hdzx, rfl⟩
  linarith

private lemma exists_max_of_uUpper_eq {n : ℕ} {K : Set (Fin n → ℝ)} (hKc : IsCompact K)
    (hKne : K.Nonempty) {u φ : (Fin n → ℝ) → ℝ} {B : ℝ}
    (hB : ∀ x ∈ K, |u x| ≤ B) (husc : ∀ x ∈ K, uUpper K u x = u x) (hφ : Continuous φ) :
    ∃ x₀ ∈ K, ∀ y ∈ K, u y - φ y ≤ u x₀ - φ x₀ := by
  obtain ⟨xφ, _, hxφ⟩ := hKc.exists_isMinOn hKne hφ.continuousOn
  let S : Set ℝ := {r : ℝ | ∃ y ∈ K, r = u y - φ y}
  have hSne : S.Nonempty := by obtain ⟨y, hy⟩ := hKne; exact ⟨u y - φ y, y, hy, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨B - φ xφ, ?_⟩
    rintro r ⟨y, hy, rfl⟩
    have h1 := (abs_le.mp (hB y hy)).2
    have h2 : φ xφ ≤ φ y := hxφ hy
    linarith
  let M := sSup S
  have hex : ∀ m : ℕ, ∃ y ∈ K, M - 1 / ((m : ℝ) + 1) < u y - φ y := by
    intro m
    have hlt : M - 1 / ((m : ℝ) + 1) < M := by
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, ⟨y, hy, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hSne hlt
    exact ⟨y, hy, hr⟩
  choose y hyK hyM using hex
  obtain ⟨x₀, hx₀, σ, hσ_mono, hσ_lim⟩ := hKc.tendsto_subseq hyK
  refine ⟨x₀, hx₀, fun z hz => ?_⟩
  have hzM : u z - φ z ≤ M := le_csSup hSbdd ⟨z, hz, rfl⟩
  have hMx₀ : M ≤ u x₀ - φ x₀ := by
    rw [← husc x₀ hx₀]
    have hgoal : M + φ x₀ ≤ uUpper K u x₀ := by
      unfold uUpper
      apply le_csInf
      · exact ⟨_, 1, zero_lt_one, rfl⟩
      · rintro m ⟨ε, hε, rfl⟩
        by_contra hlt
        push Not at hlt
        set δ := (M + φ x₀ -
          sSup {r : ℝ | ∃ w ∈ K, (∀ i : Fin n, |w i - x₀ i| < ε) ∧ r = u w}) / 3 with hδ_eq
        have hδ : 0 < δ := by linarith
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hσ_lim ε hε
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hφ.continuousAt.tendsto.comp hσ_lim) δ hδ
        obtain ⟨N₃, hN₃⟩ := exists_nat_gt (1 / δ)
        let N := max N₁ (max N₂ N₃)
        have hdist : dist (y (σ N)) x₀ < ε := hN₁ N (le_max_left _ _)
        have hφdist : dist (φ (y (σ N))) (φ x₀) < δ :=
          hN₂ N (le_trans (le_max_left _ _) (le_max_right _ _))
        have hN3_le : (N₃ : ℝ) ≤ (σ N : ℝ) := by
          exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
            (hσ_mono.id_le N)
        have hinv : 1 / ((σ N : ℝ) + 1) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have hmul := (div_lt_iff₀ hδ).mp hN₃
          nlinarith
        have hy_ball : ∀ i : Fin n, |y (σ N) i - x₀ i| < ε := by
          intro i
          have := (dist_pi_lt_iff hε).mp hdist i
          simpa [Real.dist_eq] using this
        have hu_le : u (y (σ N)) ≤
            sSup {r : ℝ | ∃ w ∈ K, (∀ i : Fin n, |w i - x₀ i| < ε) ∧ r = u w} :=
          le_csSup (uUpper_bddAbove_ball hB x₀ ε) ⟨y (σ N), hyK (σ N), hy_ball, rfl⟩
        have hφ_abs : |φ (y (σ N)) - φ x₀| < δ := by simpa [Real.dist_eq] using hφdist
        have hM_lt := hyM (σ N)
        linarith [(abs_lt.mp hφ_abs).1]
    linarith
  linarith

private lemma uLower_eq_neg_uUpper_neg {n : ℕ} (K : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    uLower K u x = -uUpper K (fun y => -u y) x := by
  unfold uLower uUpper
  have hinner : ∀ ε : ℝ,
      sInf {r : ℝ | ∃ y ∈ K, (∀ i : Fin n, |y i - x i| < ε) ∧ r = u y} =
      -sSup {r : ℝ | ∃ y ∈ K, (∀ i : Fin n, |y i - x i| < ε) ∧ r = -u y} := by
    intro ε
    rw [Real.sInf_def]
    congr 2; ext r
    simp only [Set.mem_neg, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, hd, heq⟩
      exact ⟨y, hy, hd, by linarith⟩
    · rintro ⟨y, hy, hd, heq⟩
      exact ⟨y, hy, hd, by linarith⟩
  have houter : {m : ℝ | ∃ ε : ℝ, 0 < ε ∧
        m = sInf {r : ℝ | ∃ y ∈ K, (∀ i : Fin n, |y i - x i| < ε) ∧ r = u y}} =
      Neg.neg '' {m : ℝ | ∃ ε : ℝ, 0 < ε ∧
        m = sSup {r : ℝ | ∃ y ∈ K, (∀ i : Fin n, |y i - x i| < ε) ∧ r = -u y}} := by
    ext m
    constructor
    · rintro ⟨ε, hε, rfl⟩
      exact ⟨sSup {r : ℝ | ∃ y ∈ K, (∀ i : Fin n, |y i - x i| < ε) ∧ r = -u y},
        ⟨ε, hε, rfl⟩, (hinner ε).symm⟩
    · rintro ⟨s, ⟨ε, hε, rfl⟩, rfl⟩
      exact ⟨ε, hε, (hinner ε).symm⟩
  rw [houter, Real.sInf_def, neg_neg]
  congr 1; ext m
  simp only [Set.mem_image, Set.mem_neg, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩; simpa using hs
  · intro hm; exact ⟨-m, hm, neg_neg m⟩

private lemma exists_min_of_uLower {n : ℕ} {K : Set (Fin n → ℝ)} (hKc : IsCompact K)
    (hKne : K.Nonempty) {u φ : (Fin n → ℝ) → ℝ} {B : ℝ}
    (hB : ∀ x ∈ K, |u x| ≤ B) (hφ : Continuous φ) :
    ∃ x₀ ∈ K, ∀ y ∈ K, uLower K u x₀ - φ x₀ ≤ uLower K u y - φ y := by
  let v : (Fin n → ℝ) → ℝ := fun y => -u y
  have hBv : ∀ y ∈ K, |v y| ≤ B := fun y hy => by simpa [v] using hB y hy
  have hBu : ∀ y ∈ K, |uUpper K v y| ≤ B := fun y hy => uUpper_abs_le hBv hy
  have husc : ∀ y ∈ K, uUpper K (uUpper K v) y = uUpper K v y := fun y hy => uUpper_uUpper hBv hy
  obtain ⟨x₀, hx₀, hmax⟩ := exists_max_of_uUpper_eq hKc hKne hBu husc hφ.neg
  refine ⟨x₀, hx₀, fun y hy => ?_⟩
  have h := hmax y hy
  rw [uLower_eq_neg_uUpper_neg K u x₀, uLower_eq_neg_uUpper_neg K u y]
  change uUpper K v y - -φ y ≤ uUpper K v x₀ - -φ x₀ at h
  linarith

-- ============================================================================
-- Section 4: Viscosity comparison on Euclidean balls
-- ============================================================================

private lemma ball_visc_eq {n k : ℕ} (hk1 : 1 ≤ k) (hklt : k < n) {L : ℝ} (hL : 1 ≤ L)
    (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R) {u : (Fin n → ℝ) → ℝ}
    (hu : IsViscSol n k L {y | dotProduct (y - c) (y - c) ≤ R ^ 2} u)
    {x : Fin n → ℝ} (hx : dotProduct (x - c) (x - c) ≤ R ^ 2) :
    u x = (R ^ 2 - dotProduct (x - c) (x - c)) / ((n - k : ℕ) : ℝ) := by
  let K : Set (Fin n → ℝ) := {y | dotProduct (y - c) (y - c) ≤ R ^ 2}
  let q : (Fin n → ℝ) → ℝ := fun y => (R ^ 2 - dotProduct (y - c) (y - c)) / ((n - k : ℕ) : ℝ)
  have hd_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - k by omega)
  have hKc : IsCompact K := isCompact_eucBall c hR
  have hKne : K.Nonempty := ⟨c, by show dotProduct (c - c) (c - c) ≤ R ^ 2; simp; positivity⟩
  rcases hu with ⟨⟨B, hB⟩, husc, hsub, hsup⟩
  have hqx_nn : 0 ≤ q x := div_nonneg (by linarith) hd_pos.le
  have hupper_lam : ∀ lam : ℝ, 1 < lam → ∀ y ∈ K, u y ≤ lam * q y := by
    intro lam hlam
    let φ := quadProfile (n - k) c R lam
    have hφ_cd : ContDiff ℝ 2 φ := quadProfile_contDiff (n - k) c R lam
    obtain ⟨x₀, hx₀, hmax⟩ := exists_max_of_uUpper_eq hKc hKne hB husc hφ_cd.continuous
    have hmax_le : u x₀ - φ x₀ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have htrig : x₀ ∈ interior K ∨ (x₀ ∈ frontier K ∧ 0 < uUpper K u x₀) := by
        rcases eucBall_interior_or_frontier c R hx₀ with hint | ⟨hfr, hbd⟩
        · exact Or.inl hint
        · right
          refine ⟨hfr, ?_⟩
          have hφ0 : φ x₀ = 0 := by simp [φ, quadProfile, hbd]
          rw [husc x₀ hx₀]
          linarith
      have htest : ∀ y ∈ K, uUpper K u y - φ y ≤ uUpper K u x₀ - φ x₀ := by
        intro y hy; rw [husc y hy, husc x₀ hx₀]; exact hmax y hy
      have hvisc := hsub x₀ hx₀ htrig φ hφ_cd htest
      rw [hess_quadProfile, pdeFLower_scalar hk1 hklt hL (by linarith) (grad φ x₀)] at hvisc
      linarith
    intro y hy
    have h := hmax y hy
    change u y - lam * q y ≤ u x₀ - φ x₀ at h
    linarith
  have hlower_lam : ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ y ∈ K, lam * q y ≤ uLower K u y := by
    intro lam hlam0 hlam1
    let φ := quadProfile (n - k) c R lam
    have hφ_cd : ContDiff ℝ 2 φ := quadProfile_contDiff (n - k) c R lam
    obtain ⟨x₀, hx₀, hmin⟩ := exists_min_of_uLower hKc hKne hB hφ_cd.continuous
    have hmin_ge : 0 ≤ uLower K u x₀ - φ x₀ := by
      by_contra hneg
      push Not at hneg
      have htrig : x₀ ∈ interior K ∨ (x₀ ∈ frontier K ∧ uLower K u x₀ < 0) := by
        rcases eucBall_interior_or_frontier c R hx₀ with hint | ⟨hfr, hbd⟩
        · exact Or.inl hint
        · right
          refine ⟨hfr, ?_⟩
          have hφ0 : φ x₀ = 0 := by simp [φ, quadProfile, hbd]
          linarith
      have hvisc := hsup x₀ hx₀ htrig φ hφ_cd hmin
      rw [hess_quadProfile, pdeFUpper_scalar hk1 hklt hL hlam0 (grad φ x₀)] at hvisc
      linarith
    intro y hy
    have h := hmin y hy
    change uLower K u x₀ - φ x₀ ≤ uLower K u y - lam * q y at h
    linarith
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro δ hδ
    let lam : ℝ := 1 + δ / (q x + 1)
    have hlam : 1 < lam := by dsimp [lam]; linarith [div_pos hδ (by linarith : 0 < q x + 1)]
    have hle := hupper_lam lam hlam x hx
    have hq1 : q x / (q x + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hmul : (δ / (q x + 1)) * q x ≤ δ := by
      have : (δ / (q x + 1)) * q x = δ * (q x / (q x + 1)) := by ring
      rw [this]
      nlinarith
    have hexp : lam * q x = q x + (δ / (q x + 1)) * q x := by dsimp [lam]; ring
    linarith
  · apply le_of_forall_pos_le_add
    intro δ hδ
    let ε : ℝ := min (1 / 2 : ℝ) (δ / (q x + 1))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
    have hεhalf : ε ≤ 1 / 2 := min_le_left _ _
    have hεδ : ε ≤ δ / (q x + 1) := min_le_right _ _
    let lam : ℝ := 1 - ε
    have hlam0 : 0 < lam := by dsimp [lam]; linarith
    have hlam1 : lam < 1 := by dsimp [lam]; linarith
    have hle1 := hlower_lam lam hlam0 hlam1 x hx
    have hle2 := uLower_le hB hx
    have hq1 : q x / (q x + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hmul : ε * q x ≤ δ := by
      calc ε * q x ≤ (δ / (q x + 1)) * q x := mul_le_mul_of_nonneg_right hεδ hqx_nn
        _ = δ * (q x / (q x + 1)) := by ring
        _ ≤ δ := by nlinarith
    have hexp : lam * q x = q x - ε * q x := by dsimp [lam]; ring
    linarith

end

end OMA.P_finance_relative_arbitrage_eigenvalue_bound_R1_H1

theorem OMA.solution : OMA.R_finance_relative_arbitrage_eigenvalue_bound_R1.H1 := by
  intro n k hn hk hnk L hL c R hR u hu x hx
  exact OMA.P_finance_relative_arbitrage_eigenvalue_bound_R1_H1.ball_visc_eq
    (by omega) (by omega) hL c hR hu hx
