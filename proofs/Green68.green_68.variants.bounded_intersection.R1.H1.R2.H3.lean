import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2

/-
# Geometric irreducibility and a uniform exceptional set

For descent, suppose an irreducible equation of degree D factors over an
extension. Apply a linear functional to the coefficients of each factor,
preserving a nonzero coefficient. At a rational point, evaluation commutes
with this operation. Bézout with the original equation bounds the number
of rational zeros by D squared. This part works over arbitrary fields.

In characteristic greater than D, some partial derivative is nonzero.
The plane intersection bound limits the exceptions for this one
derivative, independently of the field and of the sample.
-/

namespace Green68Curve
open MvPolynomial Finset Module
open OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2
open scoped Classical

noncomputable section

abbrev R2 (K : Type*) [Field K] := MvPolynomial (Fin 2) K

variable {K : Type*} [Field K]

/- ## Descent from an extension -/

section
variable {L : Type*} [Field L] [Algebra K L]

/-- A coefficient projection preserves all base-field zeros and does not raise degree. -/
theorem project_coefficients (G : R2 L) (hn : G ≠ 0) :
    ∃ P : R2 K, P ≠ 0 ∧ P.totalDegree ≤ G.totalDegree ∧
      ∀ x : Fin 2 → K, eval (algebraMap K L ∘ x) G = 0 → eval x P = 0 := by
  obtain ⟨u, hu⟩ := MvPolynomial.exists_coeff_ne_zero hn
  obtain ⟨f, hf, _⟩ := Submodule.exists_le_ker_of_notMem
    (show G.coeff u ∉ (⊥ : Submodule K L) by simpa using hu)
  let P : R2 K := ∑ m ∈ G.support, monomial m (f (G.coeff m))
  refine ⟨P, ?_, ?_, ?_⟩
  · have hc : coeff u P = f (G.coeff u) := by
      unfold P
      rw [coeff_sum, sum_eq_single_of_mem u (mem_support_iff.mpr hu)]
      · simp
      · intro m _ hm
        simp [hm]
    intro h
    rw [h, coeff_zero] at hc
    exact hf hc.symm
  · exact totalDegree_finsetSum_le fun m hm ↦
      (totalDegree_monomial_le m _).trans (le_totalDegree hm)
  · intro x hz
    have h : eval x P = f (eval (algebraMap K L ∘ x) G) := by
      unfold P
      rw [map_sum, eval_eq (algebraMap K L ∘ x) G, map_sum]
      apply sum_congr rfl
      intro m _
      rw [eval_monomial]
      change f (G.coeff m) * (∏ i ∈ m.support, x i ^ m i) =
        f (G.coeff m * ∏ i ∈ m.support, algebraMap K L (x i) ^ m i)
      have e : (∏ i ∈ m.support, algebraMap K L (x i) ^ m i) =
          algebraMap K L (∏ i ∈ m.support, x i ^ m i) := by simp only [map_prod, map_pow]
      rw [e, mul_comm (G.coeff m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rw [h, hz, map_zero]

private lemma positive_degree {P : R2 L} (hn : P ≠ 0) (hu : ¬ IsUnit P) :
    0 < P.totalDegree := by
  by_contra! h
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have hc : P.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact hn he
  apply hu
  exact MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr
    ⟨isUnit_iff_ne_zero.mpr hc, Nat.eq_zero_of_le_zero h⟩

/-- Rational zeros on a lower-degree extension equation. -/
theorem extension_zeros (F : R2 K) (hir : Irreducible F) (A : Finset (Fin 2 → K))
    (hz : ∀ x ∈ A, eval x F = 0) (G : R2 L) (hn : G ≠ 0)
    (hd : G.totalDegree < F.totalDegree) :
    (A.filter (fun x ↦ eval (algebraMap K L ∘ x) G = 0)).card ≤ F.totalDegree * G.totalDegree := by
  obtain ⟨P, hp, hdeg, proj⟩ := project_coefficients (K := K) G hn
  have ndvd : ¬ F ∣ P := fun h ↦
    hd.not_ge ((totalDegree_le_of_dvd_of_isDomain h hp).trans hdeg)
  exact (plane_bezout F P (UniqueFactorizationMonoid.irreducible_iff_prime.mp hir) ndvd _
    (fun x hx ↦ hz x (mem_filter.mp hx).1) (fun x hx ↦ proj x (mem_filter.mp hx).2)).trans
      (Nat.mul_le_mul_left _ hdeg)

/-- More than the square of the degree in rational points forces absolute irreducibility. -/
theorem absolute (F : R2 K) (hir : Irreducible F) (A : Finset (Fin 2 → K))
    (hz : ∀ x ∈ A, eval x F = 0) (large : F.totalDegree * F.totalDegree < A.card) :
    Irreducible (MvPolynomial.map (algebraMap K L) F) := by
  let u := algebraMap K L
  have he : (MvPolynomial.map u F).totalDegree = F.totalDegree := by
    unfold totalDegree
    rw [support_map_of_injective F u.injective]
  have hn : MvPolynomial.map u F ≠ 0 := fun h ↦
    hir.ne_zero (MvPolynomial.map_injective u u.injective (h.trans (map_zero _).symm))
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    exact (positive_degree hir.ne_zero hir.not_isUnit).ne' (he.symm.trans h0)
  · intro G H e
    by_contra! bad
    have hprod : G * H ≠ 0 := e ▸ hn
    have ng := left_ne_zero_of_mul hprod
    have nh := right_ne_zero_of_mul hprod
    have deg := (congrArg totalDegree e).trans (totalDegree_mul_of_isDomain ng nh)
    rw [deg] at he
    have dg : G.totalDegree < F.totalDegree := by
      have := positive_degree nh bad.2
      omega
    have dh : H.totalDegree < F.totalDegree := by
      have := positive_degree ng bad.1
      omega
    let Z (P : R2 L) := A.filter (fun x ↦ eval (u ∘ x) P = 0)
    have cover : A ⊆ Z G ∪ Z H := by
      intro x hx
      have eq := (MvPolynomial.map_eval u x F).symm
      rw [hz x hx, map_zero, e, eval_mul] at eq
      rcases mul_eq_zero.mp eq with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hx, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, h⟩)
    apply large.not_ge
    calc
      A.card ≤ (Z G ∪ Z H).card := card_le_card cover
      _ ≤ (Z G).card + (Z H).card := card_union_le _ _
      _ ≤ F.totalDegree * G.totalDegree + F.totalDegree * H.totalDegree :=
        Nat.add_le_add (extension_zeros F hir A hz G ng dg) (extension_zeros F hir A hz H nh dh)
      _ = F.totalDegree * F.totalDegree := by rw [← mul_add, he]

end

/- ## Simple points in one projection -/

lemma partial_degree (F : R2 K) (i : Fin 2) (hd : 0 < F.totalDegree) :
    (pderiv i F).totalDegree < F.totalDegree := by
  have hle : (pderiv i F).totalDegree ≤ F.totalDegree - 1 := by
    apply Finset.sup_le
    intro m hm
    have hc := MvPolynomial.mem_support_iff.mp hm
    rw [coeff_pderiv] at hc
    have hmem : m + Finsupp.single i 1 ∈ F.support :=
      MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc)
    have h := le_totalDegree hmem
    rw [sum2] at h ⊢
    fin_cases i <;> simp at h <;> omega
  omega

lemma some_partial {p : ℕ} [Fact p.Prime] (F : R2 (ZMod p))
    (hd : 0 < F.totalDegree) (hp : F.totalDegree < p) : ∃ i : Fin 2, pderiv i F ≠ 0 := by
  have hv : F.vars.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    exact hd.ne' (totalDegree_eq_zero_iff_eq_C.mpr (vars_eq_empty_iff_eq_C.mp h))
  obtain ⟨i, hi⟩ := hv
  obtain ⟨m, hm, hm'⟩ := (mem_vars_iff_mem_support i).mp hi
  have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm')
  have hlt := ((monomial_le_degreeOf i hm).trans (degreeOf_le_totalDegree F i)).trans_lt hp
  have hc : (m i : ZMod p) ≠ 0 := fun h ↦
    hlt.not_ge (Nat.le_of_dvd hpos ((ZMod.natCast_eq_zero_iff _ _).mp h))
  let n := m - Finsupp.single i 1
  have he : n + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)
  have hei : n i + 1 = m i := by
    simpa using congrArg (fun s : Fin 2 →₀ ℕ ↦ s i) he
  have hec : (n i : ZMod p) + 1 = m i := by rw [← hei, Nat.cast_add, Nat.cast_one]
  refine ⟨i, ?_⟩
  have hne : coeff n (pderiv i F) ≠ 0 := by
    rw [coeff_pderiv, he, hec]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hc
  intro h
  rw [h, coeff_zero] at hne
  exact hne rfl

/-- At most D(D-1) exceptions for one fixed partial derivative. -/
theorem regular_points (F : R2 K) (hir : Irreducible F) (hd : 0 < F.totalDegree)
    (A : Finset (Fin 2 → K)) (hz : ∀ x ∈ A, eval x F = 0)
    (i : Fin 2) (hn : pderiv i F ≠ 0) :
    ∃ T ⊆ A, A.card ≤ T.card + F.totalDegree * (F.totalDegree - 1) ∧
      ∀ x ∈ T, eval x (pderiv i F) ≠ 0 := by
  let bad (x : Fin 2 → K) := eval x (pderiv i F) = 0
  let T := A.filter fun x ↦ ¬ bad x
  have losses : (A.filter bad).card ≤ F.totalDegree * (F.totalDegree - 1) := by
    have hdeg := partial_degree F i hd
    have ndvd : ¬ F ∣ pderiv i F := fun h ↦
      hdeg.not_ge (totalDegree_le_of_dvd_of_isDomain h hn)
    exact (plane_bezout F (pderiv i F)
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hir) ndvd (A.filter bad)
      (fun x hx ↦ hz x (mem_filter.mp hx).1) (fun _ hx ↦ (mem_filter.mp hx).2)).trans
        (Nat.mul_le_mul_left _ (by omega))
  refine ⟨T, filter_subset _ _, ?_, fun _ hx ↦ (mem_filter.mp hx).2⟩
  have partition : (A.filter bad).card + T.card = A.card :=
    card_filter_add_card_filter_not (s := A) bad
  omega

theorem normalisation : OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2.H3 := by
  intro D p _ hd hp F hir deg A hz large
  subst D
  refine ⟨fun L _ _ ↦ absolute F hir A hz large, ?_⟩
  obtain ⟨i, hn⟩ := some_partial F (by omega) hp
  exact ⟨i, regular_points F hir (by omega) A hz i hn⟩

end
end Green68Curve

theorem OMA.solution : OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2.H3 :=
  Green68Curve.normalisation
