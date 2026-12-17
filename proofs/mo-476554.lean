import OMAStatements.S_mo_476554
import Mathlib.RingTheory.Etale.Field
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

-- Problem: rational homology of SO(2,1) over number fields
-- Upstream: formal-conjectures statements/mo-476554.lean:0 (declaration OMA.S_mo_476554.main)

namespace OMA
open scoped TensorProduct Matrix
open CategoryTheory S_mo_476554 IntermediateField.algebraAdjoinAdjoin

lemma extendDer {S T : Type} [CommRing S] [CommRing T] [Algebra ℚ S] [Algebra ℚ T]
    [Algebra S T] [IsScalarTower ℚ S T] [Algebra.FormallyEtale S T]
    (d : Derivation ℚ S T) : ∃ D : Derivation ℚ T T, ∀ s, D (algebraMap S T s) = d s := by
  let E := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ S T
  let f := d.liftKaehlerDifferential.liftBaseChange T
  refine ⟨(f.comp E.symm.toLinearMap).compDer (KaehlerDifferential.D ℚ T), ?_⟩
  intro s
  change f (E.symm (KaehlerDifferential.D ℚ T (algebraMap S T s))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp [f, LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D]

lemma manyDer (n : ℕ) : ∃ (t : Fin n → ℂˣ) (D : Fin n → Derivation ℚ ℂ ℂ),
    ∀ i j, D i (t j : ℂ) = if i = j then (t j : ℂ) else 0 := by
  classical
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' ℚ ℂ
  let S := Algebra.adjoin ℚ (Set.range x)
  let K := IntermediateField.adjoin ℚ (Set.range x)
  letI : Algebra S K := instAlgebraSubtypeMemSubalgebraAdjoinAdjoin ℚ (Set.range x)
  haveI : Algebra.IsAlgebraic K ℂ := hx.isAlgebraic_field
  haveI : Algebra.FormallyEtale K ℂ := Algebra.FormallyEtale.of_isSeparable K ℂ
  haveI : IsFractionRing S K := instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin ℚ (Set.range x)
  haveI : IsScalarTower S K ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FormallyEtale S K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors S)
  haveI : Algebra.FormallyEtale S ℂ := Algebra.FormallyEtale.comp S K ℂ
  haveI : Infinite ι := by
    have hc : Cardinal.aleph0 < Cardinal.mk ℂ := Cardinal.mk_complex ▸ Cardinal.aleph0_lt_continuum
    have h := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' x hx (by simp) hc
    exact Cardinal.infinite_iff.mpr (h ▸ hc.le)
  let e : Fin n ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  let E : MvPolynomial ι ℚ ≃ₐ[ℚ] S := hx.1.aevalEquiv
  let A : MvPolynomial ι ℚ →ₐ[ℚ] ℂ := S.val.comp E.toAlgHom
  letI : Algebra (MvPolynomial ι ℚ) ℂ := A.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ (MvPolynomial ι ℚ) ℂ := IsScalarTower.of_algebraMap_eq fun r => (A.commutes r).symm
  let d (i : Fin n) : Derivation ℚ (MvPolynomial ι ℚ) ℂ := MvPolynomial.mkDerivation ℚ (fun j => if e i = j then x j else 0)
  let ds (i : Fin n) : Derivation ℚ S ℂ :=
    { toLinearMap := (d i).toLinearMap.comp E.symm.toLinearMap
      map_one_eq_zero' := by change d i (E.symm 1) = 0; simp
      leibniz' := fun a b => by
        change d i (E.symm (a * b)) = _
        rw [map_mul, Derivation.leibniz]
        change (↑(E (E.symm a)) : ℂ) * d i (E.symm b) + (↑(E (E.symm b)) : ℂ) * d i (E.symm a) = _
        simp [Algebra.smul_def] }
  choose D hD using fun i => extendDer (ds i)
  let y (j : ι) : S := ⟨x j, Algebra.subset_adjoin (Set.mem_range_self j)⟩
  have hy (j : ι) : E (MvPolynomial.X j) = y j := by
    apply Subtype.ext
    change (↑(hx.1.aevalEquiv (MvPolynomial.X j)) : ℂ) = x j
    rw [AlgebraicIndependent.aevalEquiv_apply_coe, MvPolynomial.aeval_X]
  have hn (j : ι) : x j ≠ 0 := by
    intro hj
    exact hx.1.transcendental j (hj.symm ▸ isAlgebraic_zero)
  refine ⟨fun j => Units.mk0 (x (e j)) (hn _), D, ?_⟩
  intro i j
  change D i (algebraMap S ℂ (y (e j))) = if i = j then x (e j) else 0
  rw [hD, ← hy]
  change d i (E.symm (E (MvPolynomial.X (e j)))) = _
  rw [AlgEquiv.symm_apply_apply]
  dsimp only [d]
  rw [MvPolynomial.mkDerivation_X]
  simp only [e.injective.eq_iff]

abbrev SG := ↥(SO21 ℂ)
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
abbrev mat (g : SG) : Mat := ((g : Matˣ) : Mat)
lemma mat_inv_mul (g : SG) : mat g⁻¹ * mat g = 1 := Units.inv_mul (g : Matˣ)
lemma mat_mul_inv (g : SG) : mat g * mat g⁻¹ = 1 := Units.mul_inv (g : Matˣ)
noncomputable abbrev dm (D : Derivation ℚ ℂ ℂ) (m : Mat) : Mat := m.map D

lemma dm_mul (D : Derivation ℚ ℂ ℂ) (a b : Mat) : dm D (a*b) = dm D a * b + a * dm D b := by
  ext i j
  simp [Matrix.mul_apply, Derivation.leibniz, Finset.sum_add_distrib, smul_eq_mul, mul_comm, add_comm]

-- Trace of the cup product of the two matrix logarithmic derivatives.
noncomputable def cc (D E : Derivation ℚ ℂ ℂ) (x y : SG) : ℂ :=
  Matrix.trace (dm D (mat x) * dm E (mat y) * mat (x*y)⁻¹)

lemma cc_closed (D E : Derivation ℚ ℂ ℂ) (x y z : SG) :
    cc D E y z - cc D E (x*y) z + cc D E x (y*z) - cc D E x y = 0 := by
  have cyc (A : Mat) : Matrix.trace (mat x * A * mat x⁻¹) = Matrix.trace A := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, mat_inv_mul, one_mul]
  unfold cc
  simp only [mul_inv_rev]
  change Matrix.trace (dm D (mat y) * dm E (mat z) * (mat z⁻¹ * mat y⁻¹)) -
    Matrix.trace (dm D (mat x * mat y) * dm E (mat z) * (mat z⁻¹ * (mat y⁻¹ * mat x⁻¹))) +
    Matrix.trace (dm D (mat x) * dm E (mat y * mat z) * ((mat z⁻¹ * mat y⁻¹) * mat x⁻¹)) -
    Matrix.trace (dm D (mat x) * dm E (mat y) * (mat y⁻¹ * mat x⁻¹)) = 0
  simp only [dm_mul, add_mul, mul_add, Matrix.trace_add]
  have h₁ : mat x * dm D (mat y) * dm E (mat z) * (mat z⁻¹ * (mat y⁻¹ * mat x⁻¹)) =
      mat x * (dm D (mat y) * dm E (mat z) * (mat z⁻¹ * mat y⁻¹)) * mat x⁻¹ := by noncomm_ring
  have h₂ : dm D (mat x) * (dm E (mat y) * mat z) * (mat z⁻¹ * mat y⁻¹ * mat x⁻¹) =
      dm D (mat x) * dm E (mat y) * (mat y⁻¹ * mat x⁻¹) := by
    simp only [mul_assoc, ← mul_assoc (mat z) (mat z⁻¹), mat_mul_inv, one_mul]
  rw [h₁, cyc, h₂]
  simp only [mul_assoc]
  ring

noncomputable def tm (t : ℂˣ) : Mat :=
  let a := ((t : ℂ) + (↑t⁻¹ : ℂ))/2
  let b := ((t : ℂ) - (↑t⁻¹ : ℂ))/2
  !![a, 0, b; 0, 1, 0; b, 0, a]

lemma tm_mul (t u : ℂˣ) : tm (t*u) = tm t * tm u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tm, Matrix.mul_apply, Fin.sum_univ_three, mul_inv_rev] <;> ring

lemma tm_one : tm 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [tm, Matrix.one_apply]

noncomputable def tor (t : ℂˣ) : SG :=
  ⟨⟨tm t, tm t⁻¹, by rw [←tm_mul, mul_inv_cancel, tm_one], by rw [←tm_mul, inv_mul_cancel, tm_one]⟩, by
    change (tm t).transpose * formMatrix ℂ * tm t = formMatrix ℂ ∧ (tm t).det = 1
    have h : (t : ℂ) * (t : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero t)
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [tm, formMatrix, Matrix.mul_apply, Matrix.diagonal, Matrix.transpose_apply, Fin.sum_univ_three] <;>
        (first | linear_combination h | linear_combination -h | ring)
    · rw [Matrix.det_fin_three]
      simp [tm]
      linear_combination h⟩

lemma tor_mul (t u : ℂˣ) : tor (t*u) = tor t * tor u := by
  apply Subtype.ext
  apply Units.ext
  exact tm_mul t u

lemma tor_inv (t : ℂˣ) : tor t⁻¹ = (tor t)⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  rfl

noncomputable def ell : Mat := !![0,0,1;0,0,0;1,0,0]

lemma ell_comm (t : ℂˣ) : tm t * ell = ell * tm t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ell, tm, Matrix.mul_apply, Fin.sum_univ_three]

lemma ell_tr : Matrix.trace (ell * ell) = 2 := by
  have he (i : Fin 3) : (ell*ell) i i = if i=1 then 0 else 1 := by
    fin_cases i <;> simp [ell, Matrix.mul_apply, Fin.sum_univ_three]
  simp [Matrix.trace, Matrix.diag, he, Fin.sum_univ_three]
  norm_num

lemma dm_tm (D : Derivation ℚ ℂ ℂ) (t : ℂˣ) (b : Prop) [Decidable b]
    (h : D (t : ℂ) = if b then (t : ℂ) else 0) :
    dm D (tm t) = if b then ell * tm t else 0 := by
  have hv : D (↑t⁻¹ : ℂ) = if b then -(↑t⁻¹ : ℂ) else 0 := by
    have hh := D.leibniz (t : ℂ) (↑t⁻¹ : ℂ)
    rw [Units.mul_inv, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul, h] at hh
    apply mul_left_cancel₀ (Units.ne_zero t)
    by_cases hb : b
    · rw [if_pos hb, Units.inv_mul] at hh
      rw [if_pos hb, mul_neg, Units.mul_inv]
      linear_combination -hh
    · rw [if_neg hb] at hh ⊢
      simpa using hh.symm
  have htwo : D (2 : ℂ) = 0 := by rw [← one_add_one_eq_two, map_add]; simp
  have dh (x : ℂ) : D (x / 2) = D x / 2 := by
    rw [D.leibniz_div_const _ _ htwo, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have h' : D ((t : ℂ)⁻¹) = if b then -(t : ℂ)⁻¹ else 0 := by simpa using hv
  by_cases hb : b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hb, ell, tm, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_three, dh, map_sub, h, h', add_comm] <;> ring

lemma cc_tor {J : Type} [DecidableEq J] (t : J → ℂˣ) (D : J → Derivation ℚ ℂ ℂ)
    (h : ∀ i j, D i (t j : ℂ) = if i = j then (t j : ℂ) else 0) (i j k l : J) :
    cc (D i) (D j) (tor (t k)) (tor (t l)) = if i = k ∧ j = l then 2 else 0 := by
  change Matrix.trace (dm (D i) (tm (t k)) * dm (D j) (tm (t l)) * mat (tor (t k)*tor (t l))⁻¹) = _
  rw [dm_tm _ _ (i = k) (h i k), dm_tm _ _ (j = l) (h j l)]
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp only [hi, hj, eq_self, true_and, false_and, and_false, if_true, if_false, mul_zero, zero_mul, Matrix.trace_zero]
  rw [←tor_mul, ←tor_inv]
  change Matrix.trace (ell * tm (t k) * (ell * tm (t l)) * tm ((t k * t l)⁻¹)) = 2
  have he : ell * tm (t k) * (ell * tm (t l)) = (ell*ell) * (tm (t k) * tm (t l)) := by
    rw [show ell * tm (t k) * (ell * tm (t l)) = ell * (tm (t k) * ell) * tm (t l) by noncomm_ring, ell_comm]
    noncomm_ring
  rw [he, ←tm_mul, mul_assoc, ←tm_mul, mul_inv_cancel, tm_one, mul_one, ell_tr]

section Bar
variable {G : Type} [Group G]
noncomputable abbrev trRep (G : Type) [Group G] := Rep.trivial ℚ G ℚ
abbrev Chains (G : Type) [Group G] (n : ℕ) := (Fin n → G) →₀ ℚ
noncomputable abbrev boundary (G : Type) [Group G] (n : ℕ) : Chains G (n+1) →ₗ[ℚ] Chains G n :=
  ConcreteCategory.hom (groupHomology.inhomogeneousChains.d (trRep G) n)

lemma boundary_single {n : ℕ} (g : Fin (n+1) → G) (a : ℚ) :
    boundary G n (Finsupp.single g a) = Finsupp.single (fun i => g i.succ) a +
      ∑ j : Fin (n+1), (-1 : ℚ)^(j.val+1) • Finsupp.single (j.contractNth (· * ·) g) a := by
  simpa [trRep] using groupHomology.inhomogeneousChains.d_single (A := trRep G) n g a

noncomputable def eps {n : ℕ} (s : Equiv.Perm (Fin n)) : ℚ := ((Equiv.Perm.sign s : ℤ) : ℚ)
lemma eps_mul {n : ℕ} (s t : Equiv.Perm (Fin n)) : eps (s*t) = eps s * eps t := by simp [eps]

lemma contract_swap {n : ℕ} (a : Fin (n+1) → G) (ha : ∀ i j, Commute (a i) (a j))
    (s : Equiv.Perm (Fin (n+1))) (j : Fin n) :
    j.castSucc.contractNth (· * ·) (a ∘ ⇑(s * Equiv.swap j.castSucc j.succ)) =
      j.castSucc.contractNth (· * ·) (a ∘ s) := by
  funext i
  rcases lt_trichotomy i j with h|rfl|h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h, Fin.contractNth_apply_of_lt _ _ _ _ h]
    change a (s (Equiv.swap j.castSucc j.succ i.castSucc)) = a (s i.castSucc)
    rw [Equiv.swap_apply_of_ne_of_ne] <;> (intro he; have := congrArg Fin.val he; simp at this; omega)
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    change a (s (Equiv.swap i.castSucc i.succ i.castSucc)) * a (s (Equiv.swap i.castSucc i.succ i.succ)) = _
    simpa using (ha (s i.succ) (s i.castSucc)).eq
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h, Fin.contractNth_apply_of_gt _ _ _ _ h]
    change a (s (Equiv.swap j.castSucc j.succ i.succ)) = a (s i.succ)
    rw [Equiv.swap_apply_of_ne_of_ne] <;> (intro he; have := congrArg Fin.val he; simp at this; omega)

noncomputable def altChain {n : ℕ} (a : Fin n → G) : Chains G n :=
  ∑ s : Equiv.Perm (Fin n), eps s • Finsupp.single (a ∘ s) 1

lemma boundary_alt {n : ℕ} (a : Fin (n+1) → G) (ha : ∀ i j, Commute (a i) (a j)) :
    boundary G n (altChain a) = 0 := by
  classical
  simp only [altChain, map_sum, map_smul, boundary_single, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin (n+1))))) (t := (Finset.univ : Finset (Fin (n+1))))]
  rw [Fin.sum_univ_castSucc]
  have hmid (j : Fin n) :
      (∑ s : Equiv.Perm (Fin (n+1)), eps s • (-1 : ℚ)^(j.castSucc.val+1) •
        Finsupp.single (j.castSucc.contractNth (· * ·) (a ∘ s)) 1) = (0 : Chains G n) := by
    let f (s : Equiv.Perm (Fin (n+1))) : Chains G n := eps s • (-1 : ℚ)^(j.val+1) •
        Finsupp.single (j.castSucc.contractNth (· * ·) (a ∘ s)) 1
    let t := Equiv.swap j.castSucc j.succ
    have h := Equiv.sum_comp (Equiv.mulRight t) f
    have ht : eps t = -1 := by
      unfold eps t
      rw [Equiv.Perm.sign_swap (by intro e; have := congrArg Fin.val e; simp at this)]
      rfl
    have hs (s : Equiv.Perm (Fin (n+1))) : f (s*t) = - f s := by
      change eps (s*t) • (-1 : ℚ)^(j.val+1) • Finsupp.single (j.castSucc.contractNth (· * ·) (a ∘ ⇑(s*t))) 1 = _
      rw [eps_mul, ht, contract_swap a ha s j]
      simp [f]
    change (∑ s, f (s*t)) = ∑ s, f s at h
    simp only [hs, Finset.sum_neg_distrib] at h
    change (∑ s, f s) = 0
    have hz : (2 : ℚ) • (∑ s, f s) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h.symm
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  simp only [hmid, Finset.sum_const_zero, zero_add]
  let f (s : Equiv.Perm (Fin (n+1))) : Chains G n := eps s • Finsupp.single (fun i => a (s i.succ)) 1
  have h := Equiv.sum_comp (Equiv.mulRight (finRotate (n+1))) (fun s : Equiv.Perm (Fin (n+1)) =>
      eps s • (-1 : ℚ)^((Fin.last n).val+1) • Finsupp.single ((Fin.last n).contractNth (· * ·) (a ∘ s)) (1 : ℚ))
  have hrotate (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := by
    rw [finRotate_of_lt (by simp)]
    rfl
  have hlast (s : Equiv.Perm (Fin (n+1))) : (Fin.last n).contractNth (· * ·) (a ∘ s) = fun i => a (s i.castSucc) := by
    funext i
    exact Fin.contractNth_apply_of_lt _ _ _ _ i.isLt
  simp only [hlast, Fin.val_last] at h ⊢
  rw [← h]
  have hs (s : Equiv.Perm (Fin (n+1))) : eps (s * finRotate (n+1)) • (-1 : ℚ)^(n+1) •
      Finsupp.single (fun i : Fin n => a (⇑(s * finRotate (n+1)) i.castSucc)) (1 : ℚ) = - f s := by
    have hr : eps (finRotate (n+1)) = (-1 : ℚ)^n := by simp [eps]
    simp only [eps_mul, hr, Equiv.Perm.mul_apply, hrotate, f, smul_smul]
    rw [mul_assoc, ← pow_add, show n+(n+1) = 2*n+1 by omega, pow_succ, pow_mul]
    simp
  simp only [show ∀ s : Equiv.Perm (Fin (n+1)), Equiv.mulRight (finRotate (n+1)) s = s * finRotate (n+1) from fun _ => rfl,
    hs, Finset.sum_neg_distrib]
  exact add_neg_cancel _

lemma exact_chains {n : ℕ} (h : Subsingleton (groupHomology (trRep G) (n+1))) :
    Function.Exact (boundary G (n+1)) (boundary G n) := by
  let C := groupHomology.inhomogeneousChains (trRep G)
  have hz : Limits.IsZero (C.homology (n+1)) := ModuleCat.isZero_iff_subsingleton.mpr h
  have he := (C.exactAt_iff_isZero_homology _).mpr hz
  have he' := (C.exactAt_iff' (n+2) (n+1) n ((ComplexShape.down ℕ).prev_eq' rfl) ((ComplexShape.down ℕ).next_eq' rfl)).mp he
  have hf := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he'
  unfold boundary
  rw [← groupHomology.inhomogeneousChains.d_def (trRep G) (n+1), ← groupHomology.inhomogeneousChains.d_def (trRep G) n]
  exact hf

abbrev tail {A : Type} {n : ℕ} (g : Fin (n+1) → A) : Fin n → A := fun i => g i.succ
noncomputable def delta {n : ℕ} (f : (Fin n → G) → ℂ) (g : Fin (n+1) → G) : ℂ :=
  f (tail g) + ∑ j : Fin (n+1), (-1 : ℂ)^(j.val+1) * f (j.contractNth (· * ·) g)

noncomputable abbrev front {n : ℕ} (c : G → G → ℂ) (f : (Fin n → G) → ℂ)
    (g : Fin (n+2) → G) := c (g 0) (g (Fin.succ 0)) * f (tail (tail g))

lemma contract_tail {n : ℕ} (g : Fin (n+2) → G) (j : Fin (n+1)) :
    tail (j.succ.contractNth (· * ·) g) = j.contractNth (· * ·) (tail g) := by
  funext i
  simp only [tail, Fin.contractNth, Fin.val_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
  rfl

lemma contract_head {n : ℕ} (g : Fin (n+2) → G) (j : Fin (n+1)) :
    j.succ.contractNth (· * ·) g 0 = g 0 := by simp [Fin.contractNth]

lemma contract_zero_head {n : ℕ} (g : Fin (n+2) → G) :
    (0 : Fin (n+2)).contractNth (· * ·) g 0 = g 0 * g (Fin.succ 0) := by simp [Fin.contractNth]

lemma contract_zero_tail {n : ℕ} (g : Fin (n+2) → G) :
    tail ((0 : Fin (n+2)).contractNth (· * ·) g) = tail (tail g) := by
  funext i
  simp [Fin.contractNth]

lemma delta_front {n : ℕ} (c : G → G → ℂ) (f : (Fin n → G) → ℂ)
    (hc : ∀ x y z, c y z - c (x*y) z + c x (y*z) - c x y = 0)
    (hf : ∀ g, delta f g = 0) (g : Fin (n+3) → G) : delta (front c f) g = 0 := by
  unfold delta
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hs (j : Fin (n+1)) : (-1 : ℂ)^(j.succ.succ.val+1) = (-1 : ℂ)^(j.val+1) := by
    change (-1 : ℂ)^((j.val+1)+2) = _
    rw [pow_add]
    ring
  rw [show (∑ j : Fin (n+1), (-1 : ℂ)^(j.succ.succ.val+1) *
        front c f ((j.succ.succ).contractNth (· * ·) g)) =
      c (g 0) (g (Fin.succ 0)) *
        ∑ j : Fin (n+1), (-1 : ℂ)^(j.val+1) * f (j.contractNth (· * ·) (tail (tail g))) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hj := (congrFun (contract_tail g j.succ) 0).trans (contract_head (tail g) j)
    simp only [front, hs, contract_head, hj, contract_tail]
    ring]
  have h := hf (tail (tail g))
  unfold delta at h
  rw [show (∑ j : Fin (n+1), (-1 : ℂ)^(j.val+1) * f (j.contractNth (· * ·) (tail (tail g)))) =
    -f (tail (tail (tail g))) by linear_combination h]
  have h0 : ((0 : Fin (n+3)).contractNth (· * ·) g) (Fin.succ 0) = g (Fin.succ (Fin.succ 0)) :=
    congrFun (contract_zero_tail g) 0
  have h1 : ((0 : Fin (n+2)).succ.contractNth (· * ·) g) (Fin.succ 0) = g (Fin.succ 0) * g (Fin.succ (Fin.succ 0)) :=
    (congrFun (contract_tail g 0) 0).trans (contract_zero_head (tail g))
  simp only [front, h0, h1, contract_zero_head, contract_zero_tail, contract_head, contract_tail, Fin.val_zero, Fin.val_succ]
  linear_combination f (tail (tail (tail g))) * hc (g 0) (g (Fin.succ 0)) (g (Fin.succ (Fin.succ 0)))

noncomputable def evalBar {n : ℕ} (f : (Fin n → G) → ℂ) : Chains G n →ₗ[ℚ] ℂ := Finsupp.linearCombination ℚ f

lemma eval_boundary {n : ℕ} (f : (Fin n → G) → ℂ) (h : ∀ g, delta f g = 0) (w : Chains G (n+1)) :
    evalBar f (boundary G n w) = 0 := by
  have he : (evalBar f).comp (boundary G n) = 0 := by
    apply Finsupp.lhom_ext
    intro g a
    have h₁ : evalBar f (boundary G n (Finsupp.single g 1)) = 0 := by
      simp only [boundary_single, map_add, map_sum, map_smul, evalBar, Finsupp.linearCombination_single, one_smul]
      simpa [delta, Algebra.smul_def] using h g
    rw [← show a • Finsupp.single g (1 : ℚ) = Finsupp.single g a by simp [Finsupp.smul_single]]
    simp only [LinearMap.comp_apply, map_smul, h₁, smul_zero, LinearMap.zero_apply]
  exact LinearMap.congr_fun he w

lemma eval_alt {n : ℕ} (a : Fin n → G) (f : (Fin n → G) → ℂ) (v : ℂ)
    (h : ∀ s : Equiv.Perm (Fin n), f (a ∘ s) = if s = 1 then v else 0) : evalBar f (altChain a) = v := by
  classical
  simp only [altChain, map_sum, map_smul, evalBar, Finsupp.linearCombination_single, one_smul, h]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [eps]
  · intro s _ hs; simp [hs]
  · simp
end Bar

noncomputable def powerCC : (n : ℕ) → (Fin (2*n) → Derivation ℚ ℂ ℂ) → (Fin (2*n) → SG) → ℂ
  | 0, _, _ => 1
  | n+1, D, g => front (cc (D 0) (D (Fin.succ 0))) (powerCC n (tail (tail D))) g

lemma power_closed (n : ℕ) (D : Fin (2*n) → Derivation ℚ ℂ ℂ) : ∀ g, delta (powerCC n D) g = 0 := by
  induction n with
  | zero => intro g; simp [powerCC, delta]
  | succ n ih =>
    intro g
    exact delta_front _ _ (cc_closed _ _) (ih (tail (tail D))) g

lemma power_eval {J : Type} [DecidableEq J] (t : J → ℂˣ) (D : J → Derivation ℚ ℂ ℂ)
    (h : ∀ i j, D i (t j : ℂ) = if i = j then (t j : ℂ) else 0) (n : ℕ) (a b : Fin (2*n) → J) :
    powerCC n (D ∘ a) (tor ∘ t ∘ b) = if a = b then (2 : ℂ)^n else 0 := by
  classical
  induction n with
  | zero =>
    have hab : a = b := funext fun i => Fin.elim0 i
    simp [hab, powerCC]
  | succ n ih =>
    change cc (D (a 0)) (D (a (Fin.succ 0))) (tor (t (b 0))) (tor (t (b (Fin.succ 0)))) *
      powerCC n (D ∘ tail (tail a)) (tor ∘ t ∘ tail (tail b)) = _
    rw [cc_tor t D h, ih]
    have hab : a = b ↔ (a 0 = b 0 ∧ a (Fin.succ 0) = b (Fin.succ 0)) ∧ tail (tail a) = tail (tail b) := by
      constructor
      · rintro rfl; simp
      · intro ⟨⟨h₀, h₁⟩, ht⟩
        funext i
        refine Fin.cases h₀ (fun j => ?_) i
        refine Fin.cases h₁ (fun j => congrFun ht j) j
    split_ifs <;> (try simp [pow_succ, mul_comm]) <;> tauto

lemma unbounded_step (n : ℕ) : ¬ Subsingleton (groupHomology (trRep SG) (2*(n+1))) := by
  intro hz
  obtain ⟨t, D, hD⟩ := manyDer (2*(n+1))
  let a := tor ∘ t
  let f := powerCC (n+1) D
  have hc (i j) : Commute (a i) (a j) := by
    change tor (t i) * tor (t j) = tor (t j) * tor (t i)
    rw [←tor_mul, ←tor_mul, mul_comm]
  have hcycle : boundary SG (2*n+1) (altChain a) = 0 := boundary_alt a hc
  have he := exact_chains (n := 2*n+1) hz
  obtain ⟨w, hw⟩ := (he _).mp hcycle
  have h0 := eval_boundary f (power_closed _ D) w
  have hw' : boundary SG (2*(n+1)) w = altChain a := hw
  rw [hw'] at h0
  have hval (s : Equiv.Perm (Fin (2*(n+1)))) : f (a ∘ s) = if s = 1 then (2 : ℂ)^(n+1) else 0 := by
    have hs : (id : Fin (2*(n+1)) → Fin (2*(n+1))) = ⇑s ↔ s = 1 := by
      constructor
      · intro he; exact Equiv.ext (fun i => (congrFun he i).symm)
      · rintro rfl; rfl
    simpa only [f, a, Function.comp_assoc, Function.comp_id, hs] using power_eval t D hD (n+1) id s
  rw [eval_alt a f _ hval] at h0
  exact (pow_ne_zero _ (by norm_num)) h0

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476554.main) := by
  rintro ⟨_, N, h⟩
  exact OMA.unbounded_step N (h _ (by omega))