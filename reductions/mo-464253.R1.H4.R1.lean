import OMAReductions.R_mo_464253_R1
import Mathlib

/-!
# Unconditional abelian skew-matrix rank bound and rank-≥-9 classical split for `mo-464253.R1.H4`

Proves the first conjunct of `OMA.R_mo_464253_R1.H4` unconditionally: every abelian Lie
subalgebra `L ≤ so(n, ℝ)` has real dimension at most `n / 2`.

The proof works over `ℂ` by sending each skew-symmetric real matrix `X ∈ L` to the Hermitian
matrix `H(X) = i · X` on `EuclideanSpace ℂ (Fin n)`. Because `[X, Y] = 0`, the Hermitian
operators `H(L)` commute, and complex conjugation `star` anticommutes with `H(X)` (`star (H(X) v) = - H(X) (star v)`).
By strong induction on the complex dimension of any `L`-invariant and conjugation-invariant
subspace `W ≤ EuclideanSpace ℂ (Fin n)`, every minimal nonzero `L`-invariant subspace yields
a joint eigenvector `v ∈ W` with real eigenfunctional `λ : L →ₗ[ℝ] ℝ`; if `λ = 0`, removing
`span {v, star v}` preserves the kernel `K(W)`, while if `λ ≠ 0`, `v ⊥ star v` spans a
2-dimensional invariant subspace whose orthogonal complement drops `dim_ℂ W` by `2` and
increases the kernel dimension by at most `1`.

For the second conjunct (`LieAlgebra.IsSimple ℝ L`), `finrank ℝ L ≤ 248` is discharged
immediately, and `248 < finrank ℝ L` is split cleanly at rank `≥ 9` (ruling out all
exceptional compact simple types `G₂, F₄, E₆, E₇, E₈`):
* `H1`: Every simple `L ≤ so(196883, ℝ)` with `248 < finrank ℝ L` contains an abelian
  Lie subalgebra of dimension `≥ 9`.
* `H2`: Every simple `L ≤ so(196883, ℝ)` containing an abelian Lie subalgebra of dimension
  `≥ 9` has classical dimension (`IsSquare (dim + 1)` for type A, or `2 * dim = k * (k + 1)`
  for types B, C, D).
-/

namespace OMA.R_mo_464253_R1_H4_R1

open Matrix

private abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)

private noncomputable def conjE {n : ℕ} (v : E n) : E n :=
  (EuclideanSpace.equiv (Fin n) ℂ).symm (fun i => starRingEnd ℂ (v i))

private lemma conjE_apply {n : ℕ} (v : E n) (i : Fin n) :
    conjE v i = starRingEnd ℂ (v i) := rfl

private lemma conjE_conjE {n : ℕ} (v : E n) : conjE (conjE v) = v := by
  ext i
  simp [conjE_apply]

private lemma conjE_zero {n : ℕ} : conjE (0 : E n) = 0 := by
  ext i
  simp [conjE_apply]

private lemma conjE_add {n : ℕ} (u v : E n) : conjE (u + v) = conjE u + conjE v := by
  ext i
  simp [conjE_apply]

private lemma conjE_smul {n : ℕ} (c : ℂ) (v : E n) :
    conjE (c • v) = starRingEnd ℂ c • conjE v := by
  ext i
  simp [conjE_apply]

private noncomputable def hermOp {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : E n →ₗ[ℂ] E n :=
  let M : Matrix (Fin n) (Fin n) ℂ := Complex.I • X.map Complex.ofReal
  (EuclideanSpace.equiv (Fin n) ℂ).symm.toLinearMap.comp
    (M.mulVecLin.comp (EuclideanSpace.equiv (Fin n) ℂ).toLinearMap)

private lemma hermOp_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (v : E n) (i : Fin n) :
    hermOp X v i = ∑ j : Fin n, (Complex.I * (X i j : ℂ)) * v j := by
  change (Complex.I • X.map Complex.ofReal).mulVec (EuclideanSpace.equiv (Fin n) ℂ v) i = _
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rfl

private lemma hermOp_isSymmetric {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hskew : Xᵀ = -X) : (hermOp X).IsSymmetric := by
  intro u v
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hermOp_apply,
    Pi.star_apply, Complex.star_def, map_sum, map_mul, Complex.conj_I, Complex.conj_ofReal]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have hji : X j i = -X i j := by
    have := congrFun (congrFun hskew i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  rw [hji]
  push_cast
  ring

private lemma hermOp_conj {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (v : E n) :
    hermOp X (conjE v) = -conjE (hermOp X v) := by
  ext i
  simp only [hermOp_apply, PiLp.neg_apply, conjE_apply,
    map_sum, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

private lemma hermOp_comm {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : X * Y = Y * X) : hermOp X ∘ₗ hermOp Y = hermOp Y ∘ₗ hermOp X := by
  ext v i
  simp only [LinearMap.comp_apply, hermOp_apply]
  have hmul : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      (∑ j : Fin n, (Complex.I * (A i j : ℂ)) *
        ∑ k : Fin n, (Complex.I * (B j k : ℂ)) * v k) =
      ∑ k : Fin n, (-(((A * B) i k : ℝ) : ℂ)) * v k := by
    intro A B
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc Complex.I * (A i j : ℂ) * (Complex.I * (B j k : ℂ) * v k)
        = (Complex.I * Complex.I) * ((A i j : ℂ) * (B j k : ℂ) * v k) := by ring
      _ = -1 * ((A i j : ℂ) * (B j k : ℂ) * v k) := by rw [hI2]
      _ = -((A i j : ℂ) * (B j k : ℂ)) * v k := by ring
  rw [hmul X Y, hmul Y X, hcomm]

private lemma hermOp_add {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    hermOp (X + Y) = hermOp X + hermOp Y := by
  ext v i
  simp only [LinearMap.add_apply, PiLp.add_apply, hermOp_apply, Matrix.add_apply,
    Complex.ofReal_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

private lemma hermOp_smul {n : ℕ} (r : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    hermOp (r • X) = (r : ℂ) • hermOp X := by
  ext v i
  simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, hermOp_apply,
    Matrix.smul_apply, Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

private lemma hermOp_eq_zero_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    hermOp X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext i j
    let e_j : E n := EuclideanSpace.single j 1
    have hv := congrArg (fun f : E n →ₗ[ℂ] E n => f e_j i) h
    simp only [LinearMap.zero_apply, PiLp.zero_apply, hermOp_apply, e_j] at hv
    have hsum : (∑ k : Fin n, (Complex.I * (X i k : ℂ)) * (EuclideanSpace.single j (1 : ℂ) k)) =
        Complex.I * (X i j : ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        have hkj0 : (EuclideanSpace.single j (1 : ℂ) k) = 0 := by
          simp [hkj]
        rw [hkj0, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum] at hv
    have hX : (X i j : ℂ) = 0 := (mul_eq_zero.mp hv).resolve_left Complex.I_ne_zero
    exact Complex.ofReal_eq_zero.mp hX
  · rintro rfl
    ext v i
    simp [hermOp_apply]

private lemma exists_joint_eigenvector {n : ℕ}
    (L : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hso : ∀ X : L, X.1ᵀ = -X.1)
    (hab : ∀ X Y : L, X.1 * Y.1 = Y.1 * X.1)
    (W : Submodule ℂ (E n)) (hWne : W ≠ ⊥)
    (hWinv : ∀ X : L, ∀ w ∈ W, hermOp X.1 w ∈ W) :
    ∃ (v : E n) (μ : L →ₗ[ℝ] ℝ), v ∈ W ∧ v ≠ 0 ∧
      ∀ X : L, hermOp X.1 v = (μ X : ℂ) • v := by
  classical
  -- Induct on finrank ℂ W using a minimal nonzero L-invariant subspace V ≤ W
  suffices h : ∀ d : ℕ, ∀ V : Submodule ℂ (E n),
      Module.finrank ℂ V = d → V ≠ ⊥ → (∀ X : L, ∀ w ∈ V, hermOp X.1 w ∈ V) →
      ∃ (v : E n) (μ : L →ₗ[ℝ] ℝ), v ∈ V ∧ v ≠ 0 ∧
        ∀ X : L, hermOp X.1 v = (μ X : ℂ) • v by
    exact h (Module.finrank ℂ W) W rfl hWne hWinv
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V hdim hVne hVinv
    by_cases hall : ∀ X : L, ∃ c : ℂ, ∀ w ∈ V, hermOp X.1 w = c • w
    · -- Every X ∈ L acts by a scalar on V; pick any nonzero v ∈ V
      obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
      have hreal : ∀ X : L, ∃ r : ℝ, hermOp X.1 v = (r : ℂ) • v := by
        intro X
        obtain ⟨c, hc⟩ := hall X
        have hsym := hermOp_isSymmetric (hso X)
        have h1 : inner ℂ (hermOp X.1 v) v = inner ℂ v (hermOp X.1 v) := hsym v v
        rw [hc v hvV, inner_smul_left, inner_smul_right] at h1
        have hvv_ne : inner ℂ v v ≠ 0 := inner_self_ne_zero.mpr hv0
        have hconj : starRingEnd ℂ c = c := mul_right_cancel₀ hvv_ne h1
        refine ⟨c.re, ?_⟩
        have hceq : (c.re : ℂ) = c := by
          apply Complex.ext
          · simp
          · have him := congrArg Complex.im hconj
            simp only [Complex.conj_im] at him
            simp only [Complex.ofReal_im]
            linarith
        rw [hceq]
        exact hc v hvV
      choose μ_fun hμ_fun using hreal
      have hμ_add : ∀ X Y : L, μ_fun (X + Y) = μ_fun X + μ_fun Y := by
        intro X Y
        have h1 := hμ_fun (X + Y)
        change hermOp (X.1 + Y.1) v = _ at h1
        rw [hermOp_add, LinearMap.add_apply, hμ_fun X, hμ_fun Y, ← add_smul] at h1
        have heq : ((μ_fun X : ℂ) + (μ_fun Y : ℂ)) = (μ_fun (X + Y) : ℂ) :=
          smul_left_injective ℂ hv0 h1
        exact_mod_cast heq.symm
      have hμ_smul : ∀ (r : ℝ) (X : L), μ_fun (r • X) = r * μ_fun X := by
        intro r X
        have h1 := hμ_fun (r • X)
        change hermOp (r • X.1) v = _ at h1
        rw [hermOp_smul, LinearMap.smul_apply, hμ_fun X, smul_smul] at h1
        have heq : ((r : ℂ) * (μ_fun X : ℂ)) = (μ_fun (r • X) : ℂ) :=
          smul_left_injective ℂ hv0 h1
        exact_mod_cast heq.symm
      let μ : L →ₗ[ℝ] ℝ :=
        { toFun := μ_fun
          map_add' := hμ_add
          map_smul' := fun r X => hμ_smul r X }
      exact ⟨v, μ, hvV, hv0, hμ_fun⟩
    · -- Some X₀ ∈ L does not act by a single scalar on V; pass to an eigenspace inside V!
      push Not at hall
      obtain ⟨X₀, hX₀⟩ := hall
      let T : V →ₗ[ℂ] V := (hermOp X₀.1).restrict (hVinv X₀)
      have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hVne
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
      let U : Submodule ℂ (E n) :=
        (Module.End.eigenspace T c).map V.subtype
      have hUle : U ≤ V := by
        rintro _ ⟨w, _, rfl⟩; exact w.2
      have hUne : U ≠ ⊥ := by
        have hne : Module.End.eigenspace T c ≠ ⊥ := hc
        obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        intro hbot
        have hmem : (w : E n) ∈ U := ⟨w, hw, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hw0 (Subtype.ext hmem)
      have hUlt : U < V := by
        refine lt_of_le_of_ne hUle (fun hEq => ?_)
        obtain ⟨w, hw, hne⟩ := hX₀ c
        apply hne
        have hwU : w ∈ U := hEq.symm ▸ hw
        rcases hwU with ⟨⟨u, hu⟩, hmem, rfl⟩
        have heig : T ⟨u, hu⟩ = c • ⟨u, hu⟩ :=
          Module.End.mem_eigenspace_iff.mp (SetLike.mem_coe.mp hmem)
        exact congrArg Subtype.val heig
      have hUinv : ∀ X : L, ∀ w ∈ U, hermOp X.1 w ∈ U := by
        rintro X _ ⟨⟨u, hu⟩, hmem, rfl⟩
        have hXu : hermOp X.1 u ∈ V := hVinv X u hu
        refine ⟨⟨hermOp X.1 u, hXu⟩, ?_, rfl⟩
        rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
        apply Subtype.ext
        have heig : hermOp X₀.1 u = c • u :=
          congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp (SetLike.mem_coe.mp hmem))
        change hermOp X₀.1 (hermOp X.1 u) = c • hermOp X.1 u
        have hcm := congrArg (fun f : E n →ₗ[ℂ] E n => f u) (hermOp_comm (hab X₀ X))
        simp only [LinearMap.comp_apply] at hcm
        rw [hcm, heig, map_smul]
      have hdimU : Module.finrank ℂ U < d := by
        rw [← hdim]
        exact Submodule.finrank_lt_finrank_of_lt hUlt
      obtain ⟨v, μ, hvU, hv0, hvEig⟩ := ih (Module.finrank ℂ U) hdimU U rfl hUne hUinv
      exact ⟨v, μ, hUle hvU, hv0, hvEig⟩

private lemma abelian_skew_finrank_le (n : ℕ)
    (L : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hso : ∀ X : L, X.1ᵀ = -X.1)
    (hab : ∀ X Y : L, X.1 * Y.1 = Y.1 * X.1) :
    Module.finrank ℝ L ≤ n / 2 := by
  classical
  -- Kernel of restriction of L to a subspace W
  let kerW (W : Submodule ℂ (E n)) : Submodule ℝ L :=
    { carrier := {X : L | ∀ w ∈ W, hermOp X.1 w = 0}
      zero_mem' := fun w _ => by
        change hermOp (0 : Matrix (Fin n) (Fin n) ℝ) w = 0
        rw [(hermOp_eq_zero_iff 0).mpr rfl]; rfl
      add_mem' := fun {X Y} hX hY w hw => by
        change hermOp (X.1 + Y.1) w = 0
        rw [hermOp_add, LinearMap.add_apply, hX w hw, hY w hw, add_zero]
      smul_mem' := fun r {X} hX w hw => by
        change hermOp (r • X.1) w = 0
        rw [hermOp_smul, LinearMap.smul_apply, hX w hw, smul_zero] }
  have hmain : ∀ d : ℕ, ∀ W : Submodule ℂ (E n),
      Module.finrank ℂ W = d →
      (∀ X : L, ∀ w ∈ W, hermOp X.1 w ∈ W) →
      (∀ w ∈ W, conjE w ∈ W) →
      Module.finrank ℝ (L ⧸ kerW W) ≤ d / 2 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro W hdim hWinv hWconj
      by_cases hWbot : W = ⊥
      · have hkerTop : kerW W = ⊤ := by
          ext X; simp [kerW, hWbot]
        have : Subsingleton (L ⧸ kerW W) := by
          rw [hkerTop]; infer_instance
        rw [Module.finrank_zero_of_subsingleton]
        exact Nat.zero_le _
      · obtain ⟨v, μ, hvW, hv0, hvEig⟩ := exists_joint_eigenvector L hso hab W hWbot hWinv
        have hsvW : conjE v ∈ W := hWconj v hvW
        have hsvEig : ∀ X : L, hermOp X.1 (conjE v) = -(μ X : ℂ) • conjE v := by
          intro X
          rw [hermOp_conj, hvEig X, conjE_smul, Complex.conj_ofReal, neg_smul]
        let U : Submodule ℂ (E n) := Submodule.span ℂ ({v, conjE v} : Set (E n))
        have hUle : U ≤ W := by
          rw [Submodule.span_le]
          intro w hw
          rcases hw with rfl | rfl
          · exact hvW
          · exact hsvW
        have hUinv : ∀ X : L, ∀ u ∈ U, hermOp X.1 u ∈ U := by
          intro X u hu
          refine Submodule.span_induction (p := fun u _ => hermOp X.1 u ∈ U) ?_ ?_ ?_ ?_ hu
          · intro w hw
            rcases hw with rfl | rfl
            · rw [hvEig X]; exact Submodule.smul_mem U _ (Submodule.subset_span (Set.mem_insert _ _))
            · rw [hsvEig X]; exact Submodule.smul_mem U _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          · simp
          · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem U hx hy
          · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem U c hx
        have hUconj : ∀ u ∈ U, conjE u ∈ U := by
          intro u hu
          refine Submodule.span_induction (p := fun u _ => conjE u ∈ U) ?_ ?_ ?_ ?_ hu
          · intro w hw
            rcases hw with rfl | rfl
            · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
            · rw [conjE_conjE]; exact Submodule.subset_span (Set.mem_insert _ _)
          · rw [conjE_zero]; exact U.zero_mem
          · intro x y _ _ hx hy; rw [conjE_add]; exact Submodule.add_mem U hx hy
          · intro c x _ hx; rw [conjE_smul]; exact Submodule.smul_mem U _ hx
        let W' : Submodule ℂ (E n) := W ⊓ Uᗮ
        have hW'inv : ∀ X : L, ∀ w ∈ W', hermOp X.1 w ∈ W' := by
          intro X w ⟨hwW, hwO⟩
          refine ⟨hWinv X w hwW, fun u hu => ?_⟩
          rw [← hermOp_isSymmetric (hso X) u w]
          exact hwO (hermOp X.1 u) (hUinv X u hu)
        have hW'conj : ∀ w ∈ W', conjE w ∈ W' := by
          intro w ⟨hwW, hwO⟩
          refine ⟨hWconj w hwW, fun u hu => ?_⟩
          have hinner : inner ℂ u (conjE w) = starRingEnd ℂ (inner ℂ (conjE u) w) := by
            simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
              Complex.star_def, conjE_apply, map_sum, map_mul, RingHomCompTriple.comp_apply,
              RingHom.id_apply]
          rw [hinner, hwO (conjE u) (hUconj u hu), map_zero]
        have hW_eq : U ⊔ W' = W := by
          apply le_antisymm (sup_le hUle inf_le_left)
          intro w hw
          have hdec : w = U.starProjection w + (w - U.starProjection w) := by abel
          rw [hdec]
          refine Submodule.add_mem_sup (Submodule.coe_mem _) ?_
          refine ⟨Submodule.sub_mem W hw (hUle (Submodule.coe_mem _)), ?_⟩
          exact Submodule.sub_starProjection_mem_orthogonal w
        have hdisj : Disjoint U W' := by
          rw [Submodule.disjoint_def]
          intro x hxU hxW'
          have h0 : inner ℂ x x = 0 := hxW'.2 x hxU
          exact inner_self_eq_zero.mp h0
        have hdim_add : Module.finrank ℂ U + Module.finrank ℂ W' = d := by
          have := Submodule.finrank_sup_add_finrank_inf_eq U W'
          rw [hW_eq, hdisj.eq_bot, finrank_bot, add_zero] at this
          omega
        have hUne : U ≠ ⊥ := by
          intro hbot
          have : v ∈ U := Submodule.subset_span (Set.mem_insert _ _)
          rw [hbot, Submodule.mem_bot] at this
          exact hv0 this
        have hUdim_pos : 1 ≤ Module.finrank ℂ U :=
          Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos_iff_exists_ne_zero.mpr
            ⟨⟨v, Submodule.subset_span (Set.mem_insert _ _)⟩,
              fun h => hv0 (congrArg Subtype.val h)⟩).ne'
        by_cases hμ0 : μ = 0
        · -- Case 1: μ = 0, so kerW W' = kerW W and dim W' < d
          have hker_eq : kerW W' = kerW W := by
            apply le_antisymm
            · intro X hX w hw
              rw [← hW_eq] at hw
              rcases Submodule.mem_sup.mp hw with ⟨u, hu, w', hw', rfl⟩
              rw [map_add, hX w' hw', add_zero]
              refine Submodule.span_induction (p := fun u _ => hermOp X.1 u = 0) ?_ ?_ ?_ ?_ hu
              · intro z hz
                rcases hz with rfl | rfl
                · rw [hvEig X, hμ0]; simp
                · rw [hsvEig X, hμ0]; simp
              · simp
              · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
              · intro c a _ ha; rw [map_smul, ha, smul_zero]
            · intro X hX w hw
              exact hX w hw.1
          rw [← hker_eq]
          have hlt : Module.finrank ℂ W' < d := by omega
          exact (ih (Module.finrank ℂ W') hlt W' rfl hW'inv hW'conj).trans (Nat.div_le_div_right (by omega))
        · -- Case 2: μ ≠ 0, so v ⊥ star v ⇒ dim U = 2, dim W' = d - 2, and kerW W = kerW W' ⊓ ker μ
          have hX0 : ∃ X₀ : L, μ X₀ ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hμ0 (LinearMap.ext hall)
          obtain ⟨X₀, hX₀⟩ := hX0
          have horth : inner ℂ v (conjE v) = 0 := by
            have hsym := hermOp_isSymmetric (hso X₀) v (conjE v)
            rw [hvEig X₀, hsvEig X₀, inner_smul_left, inner_smul_right,
              Complex.conj_ofReal] at hsym
            have h2 : (2 * (μ X₀ : ℂ)) * inner ℂ v (conjE v) = 0 := by linear_combination hsym
            have hne : (2 * (μ X₀ : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hX₀)
            exact (mul_eq_zero.mp h2).resolve_left hne
          have hlin : LinearIndependent ℂ ![v, conjE v] := by
            rw [Fintype.linearIndependent_iff]
            intro g hg i
            have hsum : g 0 • v + g 1 • conjE v = 0 := by
              simpa [Fin.sum_univ_two] using hg
            have hsv0 : conjE v ≠ 0 := by
              intro h; exact hv0 (by simpa [conjE_conjE, conjE_zero] using congrArg conjE h)
            fin_cases i
            · have hi := congrArg (fun w => inner ℂ v w) hsum
              simp only [inner_add_right, inner_smul_right, inner_zero_right, horth,
                mul_zero, add_zero] at hi
              exact (mul_eq_zero.mp hi).resolve_right (inner_self_ne_zero.mpr hv0)
            · have hi := congrArg (fun w => inner ℂ (conjE v) w) hsum
              have horth' : inner ℂ (conjE v) v = 0 := by
                rw [← inner_conj_symm, horth, map_zero]
              simp only [inner_add_right, inner_smul_right, inner_zero_right, horth',
                mul_zero, zero_add] at hi
              exact (mul_eq_zero.mp hi).resolve_right (inner_self_ne_zero.mpr hsv0)
          have hUdim2 : Module.finrank ℂ U = 2 := by
            have hrng : Set.range ![v, conjE v] = ({v, conjE v} : Set (E n)) := by
              ext w; simp [eq_comm]; tauto
            have hUspan : U = Submodule.span ℂ (Set.range ![v, conjE v]) := by rw [hrng]
            rw [hUspan, finrank_span_eq_card hlin, Fintype.card_fin]
          have hW'dim : Module.finrank ℂ W' = d - 2 := by omega
          -- Map L ⧸ kerW W injectively into (L ⧸ kerW W') × ℝ via (q', μ)
          let f : L →ₗ[ℝ] (L ⧸ kerW W') × ℝ :=
            LinearMap.prod (Submodule.mkQ (kerW W')) μ
          have hkerf : LinearMap.ker f = kerW W := by
            ext X
            have hmem : X ∈ LinearMap.ker f ↔ X ∈ kerW W' ∧ μ X = 0 := by
              rw [LinearMap.mem_ker]
              change ((Submodule.mkQ (kerW W')) X, μ X) = (0, 0) ↔ _
              rw [Prod.mk.injEq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            rw [hmem]
            constructor
            · rintro ⟨hXW', hμX⟩ w hw
              rw [← hW_eq] at hw
              rcases Submodule.mem_sup.mp hw with ⟨u, hu, w', hw', rfl⟩
              rw [map_add, hXW' w' hw', add_zero]
              refine Submodule.span_induction (p := fun u _ => hermOp X.1 u = 0) ?_ ?_ ?_ ?_ hu
              · intro z hz
                rcases hz with rfl | rfl
                · rw [hvEig X, hμX]; simp
                · rw [hsvEig X, hμX]; simp
              · simp
              · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
              · intro c a _ ha; rw [map_smul, ha, smul_zero]
            · intro hXW
              refine ⟨fun w hw => hXW w hw.1, ?_⟩
              have h0 := hXW v hvW
              rw [hvEig X] at h0
              have hc0 : (μ X : ℂ) = 0 := (smul_eq_zero.mp h0).resolve_right hv0
              exact Complex.ofReal_eq_zero.mp hc0
          have hfin_le : Module.finrank ℝ (L ⧸ kerW W) ≤
              Module.finrank ℝ ((L ⧸ kerW W') × ℝ) := by
            rw [← hkerf]
            exact (f.quotKerEquivRange.finrank_eq).le.trans
              (Submodule.finrank_le _)
          have hprod : Module.finrank ℝ ((L ⧸ kerW W') × ℝ) =
              Module.finrank ℝ (L ⧸ kerW W') + 1 := by
            rw [Module.finrank_prod, Module.finrank_self]
          have hIH := ih (Module.finrank ℂ W') (by omega) W' rfl hW'inv hW'conj
          omega
  have hkerTop : kerW ⊤ = ⊥ := by
    ext X
    simp only [kerW, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
    constructor
    · intro h
      have h0 : hermOp X.1 = 0 := LinearMap.ext h
      exact Subtype.ext ((hermOp_eq_zero_iff X.1).mp h0)
    · rintro rfl w
      change hermOp (0 : Matrix (Fin n) (Fin n) ℝ) w = 0
      rw [(hermOp_eq_zero_iff 0).mpr rfl]; rfl
  have hdimTop : Module.finrank ℂ (⊤ : Submodule ℂ (E n)) = n := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  have hres := hmain n ⊤ hdimTop (fun _ _ _ => trivial) (fun _ _ => trivial)
  rw [hkerTop] at hres
  have heq : Module.finrank ℝ (L ⧸ (⊥ : Submodule ℝ L)) = Module.finrank ℝ L :=
    (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq
  omega

/-- Every compact simple Lie subalgebra of `so(196883, ℝ)` of dimension strictly above `248`
contains an abelian Lie subalgebra of real dimension at least `9` (excluding all exceptional
compact simple types `G₂, F₄, E₆, E₇, E₈`). -/
def H1 : Prop :=
  let V := Matrix (Fin 196883) (Fin 196883) ℝ
  letI : LieRing V := LieRing.ofAssociativeRing
  ∀ L : LieSubalgebra ℝ V, L ≤ LieAlgebra.Orthogonal.so (Fin 196883) ℝ →
    LieAlgebra.IsSimple ℝ L → 248 < Module.finrank ℝ L →
    ∃ A : LieSubalgebra ℝ V, A ≤ L ∧ IsLieAbelian A ∧ 9 ≤ Module.finrank ℝ A

/-- Classical dimension classification for compact simple Lie algebras of rank at least `9`:
their real dimension satisfies `IsSquare (dim + 1)` (type A) or `2 * dim = k * (k + 1)`
(types B, C, D). -/
def H2 : Prop :=
  let V := Matrix (Fin 196883) (Fin 196883) ℝ
  letI : LieRing V := LieRing.ofAssociativeRing
  ∀ L : LieSubalgebra ℝ V, L ≤ LieAlgebra.Orthogonal.so (Fin 196883) ℝ →
    LieAlgebra.IsSimple ℝ L →
    (∃ A : LieSubalgebra ℝ V, A ≤ L ∧ IsLieAbelian A ∧ 9 ≤ Module.finrank ℝ A) →
    IsSquare (Module.finrank ℝ L + 1) ∨ ∃ k : ℕ, 2 * Module.finrank ℝ L = k * (k + 1)

theorem main : H1 → H2 → OMA.R_mo_464253_R1.H4 := by
  let _ : LieRing (Matrix (Fin 196883) (Fin 196883) ℝ) := LieRing.ofAssociativeRing
  intro h1 h2 L hL
  constructor
  · intro hab
    have hso : ∀ X : L.toSubmodule, X.1ᵀ = -X.1 := fun X => by
      have hmem := hL X.2
      exact (LieAlgebra.Orthogonal.mem_so (Fin 196883) ℝ X.1).mp hmem
    have hcomm : ∀ X Y : L.toSubmodule, X.1 * Y.1 = Y.1 * X.1 := fun X Y => by
      have h0 : ⁅(⟨X.1, X.2⟩ : L), (⟨Y.1, Y.2⟩ : L)⁆ = 0 := hab.trivial ⟨X.1, X.2⟩ ⟨Y.1, Y.2⟩
      have h1 : X.1 * Y.1 - Y.1 * X.1 = 0 := congrArg Subtype.val h0
      exact sub_eq_zero.mp h1
    exact abelian_skew_finrank_le 196883 L.toSubmodule hso hcomm
  · intro hsimp
    by_cases hle : Module.finrank ℝ L ≤ 248
    · exact Or.inl hle
    · have hgt : 248 < Module.finrank ℝ L := by omega
      exact Or.inr (h2 L hL hsimp (h1 L hL hsimp hgt))

end OMA.R_mo_464253_R1_H4_R1
