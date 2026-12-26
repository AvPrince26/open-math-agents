import OMAReductions.R_finance_relative_arbitrage_eigenvalue_bound_R1

/-!
# Proof of `finance-relative-arbitrage-eigenvalue-bound.R1.H4`

We prove the operator transfer properties for `pdeFLower` and `pdeFUpper`:
1. Monotonicity `pdeFLower n k L p M ≤ pdeFLower n k 1 p M` for `1 ≤ L`, directly from inclusion
   of the admissible covariance sets `IsAdmissible n k 1 p' ⊆ IsAdmissible n k L p'`.
2. Upper-envelope equality `pdeFUpper n k L p M = pdeFUpper n k 1 p M` whenever `M` is symmetric
   and nonpositive on `pᗮ`: for any symmetric perturbation `(p', M')` within `δ ∈ (0, 1]` of
   `(p, M)`, an explicit Cauchy-Schwarz bound controls the tangent quadratic form by
   `dotProduct v (M'.mulVec v) ≤ C * δ * dotProduct v v` for all `v ⊥ p'`. Spectral clipping of
   any `L`-admissible covariance `a = U * diag(ev) * Uᵀ` to `b = U * diag(min ev 1) * Uᵀ` yields
   a `1`-admissible covariance with `-(1/2) tr(M' b) ≤ -(1/2) tr(M' a) + (1/2) * n * L * C * δ`.
   Passing to `sInf` over admissible covariances, `sSup` over the `δ`-ball, and `sInf` over `δ > 0`
   gives `pdeFUpper n k 1 p M ≤ pdeFUpper n k L p M`.
-/

namespace OMA.P_finance_relative_arbitrage_eigenvalue_bound_R1_H4

open OMA.S_finance_relative_arbitrage_eigenvalue_bound
open scoped BigOperators Matrix

noncomputable section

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

private lemma exists_admissible (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (L : ℝ) (hL : 1 ≤ L)
    (p : Fin n → ℝ) : ∃ a, IsAdmissible n k L p a := by
  by_cases hp : p = 0
  · refine ⟨1, Matrix.transpose_one, ?_, ?_, ?_, ?_⟩
    · intro v; simpa using dotProduct_self_nonneg v
    · simp [hp]
    · obtain ⟨W, -, hW⟩ := exists_subspace_finrank_eq (d := n - k) (⊤ : Submodule ℝ (Fin n → ℝ)) (by
        rw [finrank_top, Module.finrank_pi, Fintype.card_fin]; omega)
      exact ⟨W, hW, fun v _ => by simp⟩
    · intro v
      simpa using mul_le_mul_of_nonneg_right hL (dotProduct_self_nonneg v)
  · have hpp : 0 < dotProduct p p := by
      have hne : ∃ i, p i ≠ 0 := by
        by_contra h; push Not at h; exact hp (funext h)
      obtain ⟨i, hi⟩ := hne
      have h1 : 0 < p i * p i := mul_self_pos.mpr hi
      have h2 : p i * p i ≤ ∑ j : Fin n, p j * p j :=
        Finset.single_le_sum (f := fun j => p j * p j) (fun _ _ => mul_self_nonneg _)
          (Finset.mem_univ i)
      exact lt_of_lt_of_le h1 h2
    let a : Matrix (Fin n) (Fin n) ℝ := 1 - (1 / dotProduct p p) • Matrix.vecMulVec p p
    have ha_t : a.transpose = a := by
      ext i j; simp [a, Matrix.one_apply, Matrix.vecMulVec_apply, mul_comm, eq_comm]
    have ha_quad : ∀ v, dotProduct v (a.mulVec v) =
        dotProduct v v - (dotProduct p v) ^ 2 / dotProduct p p := by
      intro v
      have h1 : (Matrix.vecMulVec p p).mulVec v = dotProduct p v • p := by
        funext i
        simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
          smul_eq_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; ring
      simp only [a, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, h1,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm v p]
      ring
    have ha_pos : ∀ v, 0 ≤ dotProduct v (a.mulVec v) := by
      intro v
      rw [ha_quad, sub_nonneg, div_le_iff₀ hpp]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p v
      have hcs' : (dotProduct p v) ^ 2 ≤ dotProduct p p * dotProduct v v := by
        simpa [dotProduct, sq] using hcs
      linarith
    have ha_le : ∀ v, dotProduct v (a.mulVec v) ≤ L * dotProduct v v := by
      intro v
      rw [ha_quad]
      have h1 : 0 ≤ (dotProduct p v) ^ 2 / dotProduct p p := div_nonneg (sq_nonneg _) hpp.le
      have h2 : 0 ≤ dotProduct v v := dotProduct_self_nonneg v
      nlinarith
    have ha_p : a.mulVec p = 0 := by
      funext i
      simp only [a, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have h1 : (Matrix.vecMulVec p p).mulVec p i = dotProduct p p * p i := by
        simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [h1]
      field_simp [hpp.ne']
      ring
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
    refine ⟨a, ha_t, ha_pos, ha_p, ⟨W, hWdim, ?_⟩, ha_le⟩
    intro v hv
    have hpv : dotProduct p v = 0 := hWS hv
    rw [ha_quad, hpv]
    simp

private def pdeFSet (n k : ℕ) (L : ℝ) (p : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {r : ℝ | ∃ a, IsAdmissible n k L p a ∧ r = -(1 / 2 : ℝ) * (M * a).trace}

private lemma pdeF_eq_sInf (n k : ℕ) (L : ℝ) (p : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    pdeF n k L p M = sInf (pdeFSet n k L p M) := by
  unfold pdeF pdeFSet
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, IsAdmissible, and_assoc]

private lemma pdeFSet_nonempty (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (L : ℝ) (hL : 1 ≤ L)
    (p : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : (pdeFSet n k L p M).Nonempty := by
  obtain ⟨a, ha⟩ := exists_admissible n k hk1 hkn L hL p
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
  · obtain ⟨a, ha⟩ := exists_admissible n k hk1 hkn L hL p
    have h1 := pdeF_le_of_admissible (M := M) ha
    have h2 := abs_trace_mul_le (M := M) ha.1 ha.2.1 ha.2.2.2.2
    linarith [(abs_le.mp h2).1]

private lemma pdeF_le_of_L_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {L : ℝ} (hL : 1 ≤ L)
    (p : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    pdeF n k L p M ≤ pdeF n k 1 p M := by
  apply le_pdeF_of_forall_admissible hk1 hkn le_rfl
  intro a ha
  refine pdeF_le_of_admissible ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, fun v => ?_⟩
  have hv := ha.2.2.2.2 v
  have hnn := dotProduct_self_nonneg v
  nlinarith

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

private lemma ballSet_mono {n k : ℕ} (L : ℝ) (p : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    {δ ε : ℝ} (hδε : δ ≤ ε) :
    ballSet n k L p M δ ⊆ ballSet n k L p M ε := by
  rintro r ⟨p', M', hM', hp', hMd', rfl⟩
  exact ⟨p', M', hM', fun i => lt_of_lt_of_le (hp' i) hδε,
    fun i j => lt_of_lt_of_le (hMd' i j) hδε, rfl⟩

private lemma pdeFLower_eq (n k : ℕ) (L : ℝ) (p : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    pdeFLower n k L p M = sSup {m : ℝ | ∃ ε : ℝ, 0 < ε ∧ m = sInf (ballSet n k L p M ε)} := rfl

private lemma pdeFUpper_eq (n k : ℕ) (L : ℝ) (p : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    pdeFUpper n k L p M = sInf {m : ℝ | ∃ ε : ℝ, 0 < ε ∧ m = sSup (ballSet n k L p M ε)} := rfl

private lemma pdeFLower_outer_bddAbove {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {L : ℝ} (hL : 1 ≤ L)
    (p : Fin n → ℝ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.transpose = M) :
    BddAbove {m : ℝ | ∃ ε : ℝ, 0 < ε ∧ m = sInf (ballSet n k L p M ε)} := by
  refine ⟨pdeF n k L p M, ?_⟩
  rintro m ⟨ε, hε, rfl⟩
  exact csInf_le (ballSet_bdd hk1 hkn hL p M ε).1
    ⟨p, M, hM, fun _ => by simpa using hε, fun _ _ => by simpa using hε, rfl⟩

private lemma pdeFUpper_outer_bddBelow {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {L : ℝ} (hL : 1 ≤ L)
    (p : Fin n → ℝ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.transpose = M) :
    BddBelow {m : ℝ | ∃ ε : ℝ, 0 < ε ∧ m = sSup (ballSet n k L p M ε)} := by
  refine ⟨pdeF n k L p M, ?_⟩
  rintro m ⟨ε, hε, rfl⟩
  exact le_csSup (ballSet_bdd hk1 hkn hL p M ε).2
    ⟨p, M, hM, fun _ => by simpa using hε, fun _ _ => by simpa using hε, rfl⟩

private lemma pdeFLower_le_one {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {L : ℝ} (hL : 1 ≤ L)
    (p : Fin n → ℝ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.transpose = M) :
    pdeFLower n k L p M ≤ pdeFLower n k 1 p M := by
  rw [pdeFLower_eq, pdeFLower_eq]
  apply csSup_le
  · exact ⟨_, 1, zero_lt_one, rfl⟩
  · rintro m ⟨ε, hε, rfl⟩
    refine le_trans ?_ (le_csSup (pdeFLower_outer_bddAbove hk1 hkn le_rfl p hM) ⟨ε, hε, rfl⟩)
    apply le_csInf (ballSet_nonempty 1 p hM hε)
    rintro r ⟨p', M', hM', hp', hMd', rfl⟩
    exact le_trans
      (csInf_le (ballSet_bdd hk1 hkn hL p M ε).1 ⟨p', M', hM', hp', hMd', rfl⟩)
      (pdeF_le_of_L_le hk1 hkn hL p' M')

private lemma pdeFUpper_le_one {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {L : ℝ} (hL : 1 ≤ L)
    (p : Fin n → ℝ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.transpose = M) :
    pdeFUpper n k L p M ≤ pdeFUpper n k 1 p M := by
  rw [pdeFUpper_eq, pdeFUpper_eq]
  apply le_csInf
  · exact ⟨_, 1, zero_lt_one, rfl⟩
  · rintro m ⟨ε, hε, rfl⟩
    refine le_trans (csInf_le (pdeFUpper_outer_bddBelow hk1 hkn hL p hM) ⟨ε, hε, rfl⟩) ?_
    apply csSup_le (ballSet_nonempty L p hM hε)
    rintro r ⟨p', M', hM', hp', hMd', rfl⟩
    exact le_trans (pdeF_le_of_L_le hk1 hkn hL p' M')
      (le_csSup (ballSet_bdd hk1 hkn le_rfl p M ε).2 ⟨p', M', hM', hp', hMd', rfl⟩)

-- ============================================================================
-- Section 2: Spectral clipping of L-admissible covariances
-- ============================================================================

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

private lemma trace_mul_spectral {n : ℕ} (M U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    (M * (U * Matrix.diagonal d * U.transpose)).trace =
      ∑ i : Fin n, dotProduct (fun r => U r i) (M.mulVec (fun r => U r i)) * d i := by
  rw [show M * (U * Matrix.diagonal d * U.transpose) =
      (M * U * Matrix.diagonal d) * U.transpose by simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm, show U.transpose * (M * U * Matrix.diagonal d) =
      (U.transpose * M * U) * Matrix.diagonal d by simp only [Matrix.mul_assoc]]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  apply Finset.sum_congr rfl; intro i _
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro j _
  ring

private lemma spectral_clip_admissible {n k : ℕ} {L η : ℝ} (hL : 1 ≤ L) (hη : 0 ≤ η)
    {p' : Fin n → ℝ} {M' a : Matrix (Fin n) (Fin n) ℝ}
    (htan : ∀ v : Fin n → ℝ, dotProduct v p' = 0 → dotProduct v (M'.mulVec v) ≤ η * dotProduct v v)
    (ha : IsAdmissible n k L p' a) :
    ∃ b : Matrix (Fin n) (Fin n) ℝ, IsAdmissible n k 1 p' b ∧
      (M' * a).trace - (M' * b).trace ≤ (n : ℝ) * L * η := by
  rcases ha with ⟨haT, hapos, hap', ⟨W, hWdim, hWge⟩, hale⟩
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
  let u : Fin n → (Fin n → ℝ) := fun i r => U r i
  have hu_orth : ∀ i j : Fin n, dotProduct (u i) (u j) = if i = j then 1 else 0 := by
    intro i j
    have h := congr_fun (congr_fun hUTU i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct, u] using h
  have hu_mulVec : ∀ i : Fin n, a.mulVec (u i) = ev i • u i := by
    intro i
    have hmul : a * U = U * Matrix.diagonal ev := by
      rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, hUTU, Matrix.mul_one]
    funext r
    have hri := congr_fun (congr_fun hmul r) i
    rw [Matrix.mul_diagonal] at hri
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, u] at hri ⊢
    rw [hri, mul_comm]
  have hev_nonneg : ∀ i : Fin n, 0 ≤ ev i := by
    intro i
    have h := hapos (u i)
    rw [hu_mulVec i, dotProduct_smul, smul_eq_mul, hu_orth i i] at h
    simpa using h
  have hev_le : ∀ i : Fin n, ev i ≤ L := by
    intro i
    have h := hale (u i)
    rw [hu_mulVec i, dotProduct_smul, smul_eq_mul, hu_orth i i] at h
    simpa using h
  have hu_perp : ∀ i : Fin n, ev i ≠ 0 → dotProduct (u i) p' = 0 := by
    intro i hev
    have h1 : dotProduct (a.mulVec (u i)) p' = dotProduct (u i) (a.mulVec p') := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, haT, dotProduct_comm,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, haT, dotProduct_comm]
    rw [hu_mulVec i, smul_dotProduct, smul_eq_mul, hap', dotProduct_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hev
  let μ : Fin n → ℝ := fun i => min (ev i) 1
  let b : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal μ * U.transpose
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i => le_min (hev_nonneg i) zero_le_one
  have hμ_le_one : ∀ i, μ i ≤ 1 := fun i => min_le_right _ _
  have hbT : b.transpose = b := by
    simp only [b, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hb_pos : ∀ v, 0 ≤ dotProduct v (b.mulVec v) := by
    intro v
    rw [quad_spectral]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ_nonneg i) (sq_nonneg _)
  have hb_le : ∀ v, dotProduct v (b.mulVec v) ≤ 1 * dotProduct v v := by
    intro v
    rw [quad_spectral, dotProduct_orthogonal_coords hUUT, one_mul]
    exact Finset.sum_le_sum fun i _ => by
      have hsq : 0 ≤ (U.transpose.mulVec v i) ^ 2 := sq_nonneg _
      nlinarith [hμ_le_one i]
  have hb_p' : b.mulVec p' = 0 := by
    have hcoord : (Matrix.diagonal μ).mulVec (U.transpose.mulVec p') = 0 := by
      funext i
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
      have hUi : U.transpose.mulVec p' i = dotProduct (u i) p' := by
        simp [Matrix.mulVec, Matrix.transpose_apply, dotProduct, u]
      rw [hUi]
      by_cases h0 : ev i = 0
      · simp [μ, h0]
      · rw [hu_perp i h0, mul_zero]
    have hb_eq : b = U * (Matrix.diagonal μ * U.transpose) := by
      simp only [b, Matrix.mul_assoc]
    rw [hb_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcoord, Matrix.mulVec_zero]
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
      have hlt : ∑ i : Fin n, ev i * (U.transpose.mulVec w.1 i) ^ 2 <
          ∑ i : Fin n, (U.transpose.mulVec w.1 i) ^ 2 := by
        have hpos_ex : ∃ i : Fin n, 0 < (U.transpose.mulVec w.1 i) ^ 2 := by
          by_contra hall
          push Not at hall
          have hsum0 : ∑ i : Fin n, (U.transpose.mulVec w.1 i) ^ 2 = 0 :=
            Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (sq_nonneg _)
          rw [dotProduct_orthogonal_coords hUUT] at hww_pos
          linarith
        obtain ⟨i₀, hi₀⟩ := hpos_ex
        have hi₀_notI : i₀ ∉ I := by
          intro hmem
          rw [hzeroI i₀ hmem] at hi₀
          norm_num at hi₀
        have hev_lt : ev i₀ < 1 := by
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi₀_notI
          exact hi₀_notI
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
  obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq hI_card
  let W' : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range fun j : J => u j.1)
  have huJ_lin : LinearIndependent ℝ (fun j : J => u j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hdot := congr_arg (fun v => dotProduct (u j.1) v) hc
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at hdot
    have hsum : ∑ i : J, c i * dotProduct (u j.1) (u i.1) = c j := by
      rw [Finset.sum_eq_single j]
      · rw [hu_orth j.1 j.1]; simp
      · intro i _ hij
        have hne : j.1 ≠ i.1 := fun h => hij (Subtype.ext h.symm)
        rw [hu_orth j.1 i.1, if_neg hne, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    linarith
  have hW'dim : Module.finrank ℝ W' = n - k := by
    rw [finrank_span_eq_card huJ_lin, Fintype.card_coe, hJcard]
  have hW'ge : ∀ v ∈ W', dotProduct v v ≤ dotProduct v (b.mulVec v) := by
    intro v hv
    have horth_out : ∀ i : Fin n, i ∉ J → U.transpose.mulVec v i = 0 := by
      intro i hi
      have hUi : U.transpose.mulVec v i = dotProduct (u i) v := by
        simp [Matrix.mulVec, Matrix.transpose_apply, dotProduct, u]
      rw [hUi]
      let K : Submodule ℝ (Fin n → ℝ) :=
        { carrier := {x | dotProduct (u i) x = 0}
          add_mem' := fun {x y} hx hy => by
            change dotProduct (u i) (x + y) = 0
            rw [dotProduct_add, show dotProduct (u i) x = 0 from hx,
              show dotProduct (u i) y = 0 from hy, add_zero]
          zero_mem' := by simp
          smul_mem' := fun r {x} hx => by
            change dotProduct (u i) (r • x) = 0
            rw [dotProduct_smul, show dotProduct (u i) x = 0 from hx, smul_zero] }
      have hsub : W' ≤ K := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        show dotProduct (u i) (u j.1) = 0
        have hne : i ≠ j.1 := fun h => hi (h ▸ j.2)
        rw [hu_orth i j.1, if_neg hne]
      exact hsub hv
    rw [quad_spectral, dotProduct_orthogonal_coords hUUT]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    by_cases hi : i ∈ J
    · have hiI : i ∈ I := hJI hi
      have hev1 : 1 ≤ ev i := (Finset.mem_filter.mp hiI).2
      simp [μ, min_eq_right hev1]
    · rw [horth_out i hi]; simp
  refine ⟨b, ⟨hbT, hb_pos, hb_p', ⟨W', hW'dim, hW'ge⟩, hb_le⟩, ?_⟩
  rw [hspec, trace_mul_spectral, trace_mul_spectral, ← Finset.sum_sub_distrib]
  calc ∑ i : Fin n, (dotProduct (u i) (M'.mulVec (u i)) * ev i -
          dotProduct (u i) (M'.mulVec (u i)) * μ i)
      ≤ ∑ _i : Fin n, L * η := by
        apply Finset.sum_le_sum; intro i _
        have hfac : dotProduct (u i) (M'.mulVec (u i)) * ev i -
            dotProduct (u i) (M'.mulVec (u i)) * μ i =
            dotProduct (u i) (M'.mulVec (u i)) * (ev i - μ i) := by ring
        rw [hfac]
        by_cases h1 : ev i ≤ 1
        · have hμeq : μ i = ev i := min_eq_left h1
          rw [hμeq, sub_self, mul_zero]
          exact mul_nonneg (by linarith) hη
        · push Not at h1
          have hμeq : μ i = 1 := min_eq_right h1.le
          have hne0 : ev i ≠ 0 := by linarith
          have hquad := htan (u i) (hu_perp i hne0)
          rw [hu_orth i i, if_pos rfl, mul_one] at hquad
          have hdiff_nn : 0 ≤ ev i - μ i := by rw [hμeq]; linarith
          have hdiff_le : ev i - μ i ≤ L := by rw [hμeq]; linarith [hev_le i]
          calc dotProduct (u i) (M'.mulVec (u i)) * (ev i - μ i)
              ≤ η * (ev i - μ i) := mul_le_mul_of_nonneg_right hquad hdiff_nn
            _ ≤ η * L := mul_le_mul_of_nonneg_left hdiff_le hη
            _ = L * η := mul_comm _ _
    _ = (n : ℝ) * L * η := by simp [mul_assoc]

-- ============================================================================
-- Section 3: Explicit quadratic-form perturbation bound on nearby tangent spaces
-- ============================================================================

private lemma abs_dotProduct_le_sqrt {n : ℕ} (u v : Fin n → ℝ) :
    |dotProduct u v| ≤ Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hcs' : (dotProduct u v) ^ 2 ≤ dotProduct u u * dotProduct v v := by
    simpa [dotProduct, sq] using hcs
  have hsq : |dotProduct u v| = Real.sqrt ((dotProduct u v) ^ 2) :=
    (Real.sqrt_sq_eq_abs _).symm
  rw [hsq, ← Real.sqrt_mul (dotProduct_self_nonneg u)]
  exact Real.sqrt_le_sqrt hcs'

private lemma quad_matrix_perturb_le {n : ℕ} {M M' : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hM' : ∀ i j, |M' i j - M i j| ≤ δ) (v : Fin n → ℝ) :
    dotProduct v ((M' - M).mulVec v) ≤ (n : ℝ) ^ 2 * δ * dotProduct v v := by
  have hexp : dotProduct v ((M' - M).mulVec v) =
      ∑ i : Fin n, ∑ j : Fin n, v i * ((M' i j - M i j) * v j) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hexp]
  have hvi : ∀ i : Fin n, v i ^ 2 ≤ dotProduct v v := fun i => by
    have h := Finset.single_le_sum (f := fun j => v j * v j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    simpa [dotProduct, sq] using h
  calc ∑ i : Fin n, ∑ j : Fin n, v i * ((M' i j - M i j) * v j)
      ≤ ∑ _i : Fin n, ∑ _j : Fin n, δ * dotProduct v v := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        have habs : v i * ((M' i j - M i j) * v j) ≤ |v i| * |v j| * |M' i j - M i j| := by
          have h1 := le_abs_self (v i * ((M' i j - M i j) * v j))
          rw [abs_mul, abs_mul] at h1
          linarith
        have hamgm : |v i| * |v j| ≤ dotProduct v v := by
          have hsq : 0 ≤ (|v i| - |v j|) ^ 2 := sq_nonneg _
          have h1 : |v i| ^ 2 = v i ^ 2 := sq_abs _
          have h2 : |v j| ^ 2 = v j ^ 2 := sq_abs _
          nlinarith [hvi i, hvi j]
        calc v i * ((M' i j - M i j) * v j)
            ≤ |v i| * |v j| * |M' i j - M i j| := habs
          _ ≤ dotProduct v v * δ :=
              mul_le_mul hamgm (hM' i j) (abs_nonneg _) (dotProduct_self_nonneg v)
          _ = δ * dotProduct v v := mul_comm _ _
    _ = (n : ℝ) ^ 2 * δ * dotProduct v v := by simp [sq]; ring

private lemma exists_tangent_perturb_const {n : ℕ} (p : Fin n → ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.transpose = M)
    (hneg : ∀ v : Fin n → ℝ, dotProduct v p = 0 → dotProduct v (M.mulVec v) ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ (p' : Fin n → ℝ) (M' : Matrix (Fin n) (Fin n) ℝ),
        (∀ i, |p' i - p i| < δ) → (∀ i j, |M' i j - M i j| < δ) →
        ∀ v : Fin n → ℝ, dotProduct v p' = 0 →
          dotProduct v (M'.mulVec v) ≤ C * δ * dotProduct v v := by
  by_cases hp : p = 0
  · refine ⟨(n : ℝ) ^ 2, by positivity, ?_⟩
    intro δ hδ _ p' M' _ hM' v _
    have h0 : dotProduct v (M.mulVec v) ≤ 0 := hneg v (by simp [hp])
    have hdiff := quad_matrix_perturb_le (fun i j => (hM' i j).le) v
    rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff
    linarith
  · have hP : 0 < dotProduct p p := by
      have hne : ∃ i, p i ≠ 0 := by
        by_contra h; push Not at h; exact hp (funext h)
      obtain ⟨i, hi⟩ := hne
      exact lt_of_lt_of_le (mul_self_pos.mpr hi)
        (Finset.single_le_sum (f := fun j => p j * p j)
          (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
    let P := dotProduct p p
    let A := Real.sqrt (dotProduct (M.mulVec p) (M.mulVec p))
    let B := |dotProduct p (M.mulVec p)|
    let C : ℝ := (n : ℝ) ^ 2 + 2 * Real.sqrt (n : ℝ) * A / P + (n : ℝ) * B / P ^ 2
    have hC_nn : 0 ≤ C := by dsimp [C, A, B, P]; positivity
    refine ⟨C, hC_nn, ?_⟩
    intro δ hδ hδ1 p' M' hp' hM' v hvp'
    have hdiff := quad_matrix_perturb_le (fun i j => (hM' i j).le) v
    rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff
    have hdp_sq : dotProduct (p - p') (p - p') ≤ (n : ℝ) * δ ^ 2 := by
      calc dotProduct (p - p') (p - p')
          = ∑ i : Fin n, (p i - p' i) ^ 2 := by
            simp only [dotProduct, Pi.sub_apply, sq]
        _ ≤ ∑ _i : Fin n, δ ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            have h1 : |p i - p' i| ≤ δ := by
              rw [abs_sub_comm]; exact (hp' i).le
            have h2 : (p i - p' i) ^ 2 = |p i - p' i| ^ 2 := (sq_abs _).symm
            rw [h2]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (n : ℝ) * δ ^ 2 := by simp
    have hvp_eq : dotProduct v p = dotProduct v (p - p') := by
      rw [dotProduct_sub, hvp', sub_zero]
    have hvp_sq : (dotProduct v p) ^ 2 ≤ (n : ℝ) * δ ^ 2 * dotProduct v v := by
      rw [hvp_eq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (p - p')
      have hcs' : (dotProduct v (p - p')) ^ 2 ≤
          dotProduct v v * dotProduct (p - p') (p - p') := by
        simpa [dotProduct, sq] using hcs
      calc (dotProduct v (p - p')) ^ 2
          ≤ dotProduct v v * dotProduct (p - p') (p - p') := hcs'
        _ ≤ dotProduct v v * ((n : ℝ) * δ ^ 2) :=
            mul_le_mul_of_nonneg_left hdp_sq (dotProduct_self_nonneg v)
        _ = (n : ℝ) * δ ^ 2 * dotProduct v v := mul_comm _ _
    have hvp_abs : |dotProduct v p| ≤ Real.sqrt (n : ℝ) * δ * Real.sqrt (dotProduct v v) := by
      have h1 : |dotProduct v p| = Real.sqrt ((dotProduct v p) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
      rw [h1]
      calc Real.sqrt ((dotProduct v p) ^ 2)
          ≤ Real.sqrt ((n : ℝ) * δ ^ 2 * dotProduct v v) := Real.sqrt_le_sqrt hvp_sq
        _ = Real.sqrt (n : ℝ) * Real.sqrt (δ ^ 2) * Real.sqrt (dotProduct v v) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg n)]
        _ = Real.sqrt (n : ℝ) * δ * Real.sqrt (dotProduct v v) := by
            rw [Real.sqrt_sq hδ.le]
    let α : ℝ := dotProduct v p / P
    let w : Fin n → ℝ := v - α • p
    have hwp : dotProduct w p = 0 := by
      simp only [w, α, P, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      field_simp [hP.ne']
      ring
    have hw_neg : dotProduct w (M.mulVec w) ≤ 0 := hneg w hwp
    have hww_le : dotProduct w w ≤ dotProduct v v := by
      have hexp : dotProduct w w = dotProduct v v - (dotProduct v p) ^ 2 / P := by
        simp only [w, α, P, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, dotProduct_comm p v]
        field_simp [hP.ne']
        ring
      rw [hexp]
      have : 0 ≤ (dotProduct v p) ^ 2 / P := div_nonneg (sq_nonneg _) hP.le
      linarith
    have hv_eq : v = w + α • p := by
      ext i; simp [w]
    have hquad_v : dotProduct v (M.mulVec v) =
        dotProduct w (M.mulVec w) + 2 * α * dotProduct w (M.mulVec p) +
        α ^ 2 * dotProduct p (M.mulVec p) := by
      conv_lhs => rw [hv_eq]
      rw [quad_add hM w (α • p)]
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    have hα_abs : |α| ≤ Real.sqrt (n : ℝ) * δ * Real.sqrt (dotProduct v v) / P := by
      dsimp [α]
      rw [abs_div, abs_of_pos hP]
      exact div_le_div_of_nonneg_right hvp_abs hP.le
    have hcross : 2 * α * dotProduct w (M.mulVec p) ≤
        (2 * Real.sqrt (n : ℝ) * A / P) * δ * dotProduct v v := by
      have h1 : |dotProduct w (M.mulVec p)| ≤ Real.sqrt (dotProduct v v) * A := by
        calc |dotProduct w (M.mulVec p)|
            ≤ Real.sqrt (dotProduct w w) * A := abs_dotProduct_le_sqrt w (M.mulVec p)
          _ ≤ Real.sqrt (dotProduct v v) * A :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hww_le) (Real.sqrt_nonneg _)
      have h2 : 2 * α * dotProduct w (M.mulVec p) ≤ 2 * |α| * |dotProduct w (M.mulVec p)| := by
        have h := le_abs_self (2 * α * dotProduct w (M.mulVec p))
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
        exact h
      have h3 : 2 * |α| * |dotProduct w (M.mulVec p)| ≤
          2 * (Real.sqrt (n : ℝ) * δ * Real.sqrt (dotProduct v v) / P) *
          (Real.sqrt (dotProduct v v) * A) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hα_abs (by norm_num)) h1 (abs_nonneg _)
        positivity
      have hsq : Real.sqrt (dotProduct v v) * Real.sqrt (dotProduct v v) = dotProduct v v :=
        Real.mul_self_sqrt (dotProduct_self_nonneg v)
      have h4 : 2 * (Real.sqrt (n : ℝ) * δ * Real.sqrt (dotProduct v v) / P) *
          (Real.sqrt (dotProduct v v) * A) =
          (2 * Real.sqrt (n : ℝ) * A / P) * δ * dotProduct v v := by
        calc 2 * (Real.sqrt (n : ℝ) * δ * Real.sqrt (dotProduct v v) / P) *
              (Real.sqrt (dotProduct v v) * A)
            = (2 * Real.sqrt (n : ℝ) * A / P) * δ *
                (Real.sqrt (dotProduct v v) * Real.sqrt (dotProduct v v)) := by ring
          _ = (2 * Real.sqrt (n : ℝ) * A / P) * δ * dotProduct v v := by rw [hsq]
      linarith
    have hdiag : α ^ 2 * dotProduct p (M.mulVec p) ≤
        ((n : ℝ) * B / P ^ 2) * δ * dotProduct v v := by
      have hδ2 : δ ^ 2 ≤ δ := by nlinarith
      have hα2 : α ^ 2 ≤ (n : ℝ) * δ * dotProduct v v / P ^ 2 := by
        dsimp [α]
        rw [div_pow]
        apply div_le_div_of_nonneg_right _ (sq_nonneg P)
        calc (dotProduct v p) ^ 2
            ≤ (n : ℝ) * δ ^ 2 * dotProduct v v := hvp_sq
          _ ≤ (n : ℝ) * δ * dotProduct v v := by
              have hnn : 0 ≤ (n : ℝ) * dotProduct v v :=
                mul_nonneg (Nat.cast_nonneg n) (dotProduct_self_nonneg v)
              nlinarith
      calc α ^ 2 * dotProduct p (M.mulVec p)
          ≤ α ^ 2 * B := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg α)
        _ ≤ ((n : ℝ) * δ * dotProduct v v / P ^ 2) * B :=
            mul_le_mul_of_nonneg_right hα2 (abs_nonneg _)
        _ = ((n : ℝ) * B / P ^ 2) * δ * dotProduct v v := by ring
    have hC_eq : C * δ * dotProduct v v =
        (n : ℝ) ^ 2 * δ * dotProduct v v +
        (2 * Real.sqrt (n : ℝ) * A / P) * δ * dotProduct v v +
        ((n : ℝ) * B / P ^ 2) * δ * dotProduct v v := by
      dsimp [C]; ring
    linarith

-- ============================================================================
-- Section 4: Passing the spectral-clipping bound to pdeFUpper
-- ============================================================================

private lemma pdeFUpper_one_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {L : ℝ} (hL : 1 ≤ L)
    (p : Fin n → ℝ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.transpose = M)
    (hneg : ∀ v : Fin n → ℝ, dotProduct v p = 0 → dotProduct v (M.mulVec v) ≤ 0) :
    pdeFUpper n k 1 p M ≤ pdeFUpper n k L p M := by
  obtain ⟨C, hC_nn, hC⟩ := exists_tangent_perturb_const p hM hneg
  apply le_of_forall_pos_le_add
  intro γ hγ
  have hneL : ({m : ℝ | ∃ ε : ℝ, 0 < ε ∧ m = sSup (ballSet n k L p M ε)}).Nonempty :=
    ⟨_, 1, zero_lt_one, rfl⟩
  have hlt : pdeFUpper n k L p M < pdeFUpper n k L p M + γ / 2 := by linarith
  rw [pdeFUpper_eq] at hlt
  obtain ⟨m₀, ⟨ε, hε, rfl⟩, hm₀⟩ := exists_lt_of_csInf_lt hneL hlt
  let K : ℝ := (1 / 2 : ℝ) * (n : ℝ) * L * C + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let δ : ℝ := min (min ε 1) (γ / (2 * K))
  have hδ_pos : 0 < δ := lt_min (lt_min hε zero_lt_one) (div_pos hγ (by linarith))
  have hδε : δ ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ1 : δ ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδγ : δ ≤ γ / (2 * K) := min_le_right _ _
  have herr_le : (1 / 2 : ℝ) * (n : ℝ) * L * (C * δ) ≤ γ / 2 := by
    have h1 : (1 / 2 : ℝ) * (n : ℝ) * L * (C * δ) ≤ K * δ := by
      dsimp [K]
      have : 0 ≤ δ := hδ_pos.le
      nlinarith
    have h2 : K * δ ≤ γ / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hδγ hK.le
      have hcancel : K * (γ / (2 * K)) = γ / 2 := by field_simp [hK.ne']
      linarith
    linarith
  have hball_step : sSup (ballSet n k 1 p M δ) ≤
      sSup (ballSet n k L p M δ) + (1 / 2 : ℝ) * (n : ℝ) * L * (C * δ) := by
    apply csSup_le (ballSet_nonempty 1 p hM hδ_pos)
    rintro r ⟨p', M', hM', hp', hMd', rfl⟩
    have hpoint : pdeF n k 1 p' M' ≤
        pdeF n k L p' M' + (1 / 2 : ℝ) * (n : ℝ) * L * (C * δ) := by
      have hgoal : pdeF n k 1 p' M' - (1 / 2 : ℝ) * (n : ℝ) * L * (C * δ) ≤ pdeF n k L p' M' := by
        apply le_pdeF_of_forall_admissible hk1 hkn hL
        intro a ha
        have htan := hC δ hδ_pos hδ1 p' M' hp' hMd'
        obtain ⟨b, hb, htr⟩ := spectral_clip_admissible hL (mul_nonneg hC_nn hδ_pos.le) htan ha
        have hble := pdeF_le_of_admissible (M := M') hb
        linarith
      linarith
    have hmemL : pdeF n k L p' M' ≤ sSup (ballSet n k L p M δ) :=
      le_csSup (ballSet_bdd hk1 hkn hL p M δ).2 ⟨p', M', hM', hp', hMd', rfl⟩
    linarith
  have hball_mono : sSup (ballSet n k L p M δ) ≤ sSup (ballSet n k L p M ε) :=
    csSup_le_csSup (ballSet_bdd hk1 hkn hL p M ε).2
      (ballSet_nonempty L p hM hδ_pos) (ballSet_mono L p M hδε)
  have hupper1 : pdeFUpper n k 1 p M ≤ sSup (ballSet n k 1 p M δ) := by
    rw [pdeFUpper_eq]
    exact csInf_le (pdeFUpper_outer_bddBelow hk1 hkn le_rfl p hM) ⟨δ, hδ_pos, rfl⟩
  rw [← pdeFUpper_eq] at hm₀
  linarith

end

end OMA.P_finance_relative_arbitrage_eigenvalue_bound_R1_H4

theorem OMA.solution : OMA.R_finance_relative_arbitrage_eigenvalue_bound_R1.H4 := by
  intro n k hn hk hnk L hL p M hM
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := by omega
  refine ⟨OMA.P_finance_relative_arbitrage_eigenvalue_bound_R1_H4.pdeFLower_le_one
    hk1 hkn hL p hM, fun hneg => le_antisymm
      (OMA.P_finance_relative_arbitrage_eigenvalue_bound_R1_H4.pdeFUpper_le_one
        hk1 hkn hL p hM)
      (OMA.P_finance_relative_arbitrage_eigenvalue_bound_R1_H4.pdeFUpper_one_le
        hk1 hkn hL p hM hneg)⟩
