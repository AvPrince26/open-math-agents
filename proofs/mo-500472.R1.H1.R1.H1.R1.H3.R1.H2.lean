import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1

-- Step mo-500472.R1.H1.R1.H1.R1.H3.R1.H2: hypothesis H2 of reduction mo-500472.R1.H1.R1.H1.R1.H3.R1
-- Credit: @benfavre

open Polynomial IntermediateField

namespace OMA_mo_500472_H2_Helper

private lemma adjoin_rootSet_isSplittingField_algClosure (F : Type) [Field F] (p : F[X]) :
    p.IsSplittingField F (IntermediateField.adjoin F (p.rootSet (AlgebraicClosure F))) := by
  have hsplits : (p.map (algebraMap F (AlgebraicClosure F))).Splits :=
    IsAlgClosed.splits _
  exact IntermediateField.adjoin_rootSet_isSplittingField hsplits

private noncomputable def algEquiv_mulEquiv_gal (F : Type) [Field F] (p : F[X])
    (E : IntermediateField F (AlgebraicClosure F)) [p.IsSplittingField F E] :
    (E ≃ₐ[F] E) ≃* p.Gal := by
  let e : E ≃ₐ[F] p.SplittingField := Polynomial.IsSplittingField.algEquiv E p
  exact
    { toFun := fun σ => (e.symm.trans σ).trans e
      invFun := fun τ => (e.trans τ).trans e.symm
      left_inv := fun σ => AlgEquiv.ext fun x => by
        change e.symm (e (σ (e.symm (e x)))) = σ x
        simp
      right_inv := fun τ => AlgEquiv.ext fun x => by
        change e (e.symm (τ (e (e.symm x)))) = τ x
        simp
      map_mul' := fun σ τ => AlgEquiv.ext fun x => by
        change e (σ (τ (e.symm x))) = e (σ (e.symm (e (τ (e.symm x)))))
        simp }

private lemma map_mem_adjoin_rootSet (F : Type) [Field F] (p : F[X]) (hp : p ≠ 0)
    (E : IntermediateField F (AlgebraicClosure F))
    (hsub : IntermediateField.adjoin F (p.rootSet (AlgebraicClosure F)) ≤ E)
    (σ : E ≃ₐ[F] E) :
    ∀ x : IntermediateField.adjoin F (p.rootSet (AlgebraicClosure F)),
      (σ ⟨x.1, hsub x.2⟩ : AlgebraicClosure F) ∈
        IntermediateField.adjoin F (p.rootSet (AlgebraicClosure F)) := by
  set Ep := IntermediateField.adjoin F (p.rootSet (AlgebraicClosure F))
  let S : IntermediateField F (AlgebraicClosure F) :=
    { carrier := {y : AlgebraicClosure F | ∃ hy : y ∈ E, (σ ⟨y, hy⟩ : AlgebraicClosure F) ∈ Ep}
      mul_mem' := by
        rintro x y ⟨hxE, hx⟩ ⟨hyE, hy⟩
        refine ⟨E.mul_mem hxE hyE, ?_⟩
        have h : (⟨x * y, E.mul_mem hxE hyE⟩ : E) = ⟨x, hxE⟩ * ⟨y, hyE⟩ := rfl
        rw [h, map_mul]
        exact Ep.mul_mem hx hy
      one_mem' := by
        refine ⟨E.one_mem, ?_⟩
        have h : (⟨1, E.one_mem⟩ : E) = 1 := rfl
        rw [h, map_one]
        exact Ep.one_mem
      add_mem' := by
        rintro x y ⟨hxE, hx⟩ ⟨hyE, hy⟩
        refine ⟨E.add_mem hxE hyE, ?_⟩
        have h : (⟨x + y, E.add_mem hxE hyE⟩ : E) = ⟨x, hxE⟩ + ⟨y, hyE⟩ := rfl
        rw [h, map_add]
        exact Ep.add_mem hx hy
      zero_mem' := by
        refine ⟨E.zero_mem, ?_⟩
        have h : (⟨0, E.zero_mem⟩ : E) = 0 := rfl
        rw [h, map_zero]
        exact Ep.zero_mem
      inv_mem' := by
        rintro x ⟨hxE, hx⟩
        refine ⟨E.inv_mem hxE, ?_⟩
        have h : (⟨x⁻¹, E.inv_mem hxE⟩ : E) = ⟨x, hxE⟩⁻¹ := rfl
        rw [h, map_inv₀]
        exact Ep.inv_mem hx
      algebraMap_mem' := fun c => by
        refine ⟨E.algebraMap_mem c, ?_⟩
        have h : (⟨algebraMap F (AlgebraicClosure F) c, E.algebraMap_mem c⟩ : E) =
            algebraMap F E c := rfl
        rw [h, AlgEquiv.commutes]
        exact Ep.algebraMap_mem c }
  have hroot_sub : p.rootSet (AlgebraicClosure F) ⊆ (S : Set (AlgebraicClosure F)) := by
    intro y hy
    have hyE : y ∈ E := hsub (IntermediateField.subset_adjoin F _ hy)
    refine ⟨hyE, ?_⟩
    apply IntermediateField.subset_adjoin F (p.rootSet (AlgebraicClosure F))
    rw [Polynomial.mem_rootSet]
    refine ⟨hp, ?_⟩
    have hye : Polynomial.aeval (⟨y, hyE⟩ : E) p = 0 := by
      apply E.val.injective
      change E.val (Polynomial.aeval (⟨y, hyE⟩ : E) p) = E.val 0
      rw [map_zero, ← Polynomial.aeval_algHom_apply E.val]
      exact (Polynomial.mem_rootSet.mp hy).2
    change Polynomial.aeval (E.val (σ ⟨y, hyE⟩)) p = 0
    rw [Polynomial.aeval_algHom_apply E.val, Polynomial.aeval_algHom_apply σ, hye,
      map_zero, map_zero]
  have hEp_le : Ep ≤ S := IntermediateField.adjoin_le_iff.mpr hroot_sub
  intro x
  obtain ⟨_, hmem⟩ := hEp_le x.2
  exact hmem

private noncomputable def restrictToRootAdjoin (F : Type) [Field F] (p : F[X]) (hp : p ≠ 0)
    (E : IntermediateField F (AlgebraicClosure F))
    (hsub : IntermediateField.adjoin F (p.rootSet (AlgebraicClosure F)) ≤ E) :
    (E ≃ₐ[F] E) →*
      (IntermediateField.adjoin F (p.rootSet (AlgebraicClosure F)) ≃ₐ[F]
        IntermediateField.adjoin F (p.rootSet (AlgebraicClosure F))) := by
  set Ep := IntermediateField.adjoin F (p.rootSet (AlgebraicClosure F))
  let toEq (σ : E ≃ₐ[F] E) : Ep ≃ₐ[F] Ep :=
    { toFun := fun x => ⟨(σ ⟨x.1, hsub x.2⟩ : AlgebraicClosure F),
        map_mem_adjoin_rootSet F p hp E hsub σ x⟩
      invFun := fun x => ⟨(σ.symm ⟨x.1, hsub x.2⟩ : AlgebraicClosure F),
        map_mem_adjoin_rootSet F p hp E hsub σ.symm x⟩
      left_inv := fun x => by
        apply Subtype.ext
        change (σ.symm (σ ⟨x.1, hsub x.2⟩) : AlgebraicClosure F) = x.1
        simp
      right_inv := fun x => by
        apply Subtype.ext
        change (σ (σ.symm ⟨x.1, hsub x.2⟩) : AlgebraicClosure F) = x.1
        simp
      map_mul' := fun x y => by
        apply Subtype.ext
        change (σ (⟨x.1, hsub x.2⟩ * ⟨y.1, hsub y.2⟩) : AlgebraicClosure F) =
          (σ ⟨x.1, hsub x.2⟩ : AlgebraicClosure F) * (σ ⟨y.1, hsub y.2⟩ : AlgebraicClosure F)
        rw [map_mul]; rfl
      map_add' := fun x y => by
        apply Subtype.ext
        change (σ (⟨x.1, hsub x.2⟩ + ⟨y.1, hsub y.2⟩) : AlgebraicClosure F) =
          (σ ⟨x.1, hsub x.2⟩ : AlgebraicClosure F) + (σ ⟨y.1, hsub y.2⟩ : AlgebraicClosure F)
        rw [map_add]; rfl
      commutes' := fun c => by
        apply Subtype.ext
        change (σ (algebraMap F E c) : AlgebraicClosure F) = algebraMap F (AlgebraicClosure F) c
        rw [AlgEquiv.commutes]; rfl }
  exact
    { toFun := toEq
      map_one' := AlgEquiv.ext fun _ => rfl
      map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }

private lemma separable_lcm_poly (F : Type) [Field F] {q r : F[X]}
    (hq : q.Separable) (hr : r.Separable) :
    ∃ s : F[X], s.Separable ∧
      s.rootSet (AlgebraicClosure F) =
        q.rootSet (AlgebraicClosure F) ∪ r.rootSet (AlgebraicClosure F) := by
  classical
  have hq0 : q ≠ 0 := hq.ne_zero
  have hr0 : r ≠ 0 := hr.ne_zero
  let g : F[X] := EuclideanDomain.gcd q r
  have hg_dvd_q : g ∣ q := EuclideanDomain.gcd_dvd_left q r
  have hg_dvd_r : g ∣ r := EuclideanDomain.gcd_dvd_right q r
  obtain ⟨r', hr_eq⟩ := hg_dvd_r
  have hr'_dvd_r : r' ∣ r := ⟨g, by rw [mul_comm, ← hr_eq]⟩
  have hr'_sep : r'.Separable := hr.of_dvd hr'_dvd_r
  have hr'0 : r' ≠ 0 := hr'_sep.ne_zero
  have hcop : IsCoprime q r' := by
    let d : F[X] := EuclideanDomain.gcd q r'
    have hd_q : d ∣ q := EuclideanDomain.gcd_dvd_left q r'
    have hd_r' : d ∣ r' := EuclideanDomain.gcd_dvd_right q r'
    have hd_r : d ∣ r := hd_r'.trans hr'_dvd_r
    have hd_g : d ∣ g := EuclideanDomain.dvd_gcd hd_q hd_r
    have hd2_r : d * d ∣ r := by
      rw [hr_eq]
      exact mul_dvd_mul hd_g hd_r'
    have hd_unit : IsUnit d := hr.squarefree d hd2_r
    obtain ⟨u, hu⟩ := hd_unit
    refine ⟨EuclideanDomain.gcdA q r' * (u⁻¹ : F[X]ˣ),
      EuclideanDomain.gcdB q r' * (u⁻¹ : F[X]ˣ), ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab q r'
    change d = q * EuclideanDomain.gcdA q r' + r' * EuclideanDomain.gcdB q r' at hbez
    rw [← hu] at hbez
    calc EuclideanDomain.gcdA q r' * (u⁻¹ : F[X]ˣ) * q +
          EuclideanDomain.gcdB q r' * (u⁻¹ : F[X]ˣ) * r'
        = (q * EuclideanDomain.gcdA q r' + r' * EuclideanDomain.gcdB q r') * (u⁻¹ : F[X]ˣ) := by
            ring
      _ = (u : F[X]) * (u⁻¹ : F[X]ˣ) := by rw [← hbez]
      _ = 1 := Units.mul_inv u
  refine ⟨q * r', hq.mul hr'_sep hcop, ?_⟩
  ext y
  simp only [Set.mem_union, Polynomial.mem_rootSet, map_mul, mul_eq_zero]
  constructor
  · rintro ⟨_, hyq | hyr'⟩
    · exact Or.inl ⟨hq0, hyq⟩
    · refine Or.inr ⟨hr0, ?_⟩
      rw [hr_eq, map_mul, hyr', mul_zero]
  · rintro (⟨_, hyq⟩ | ⟨_, hyr⟩)
    · exact ⟨mul_ne_zero hq0 hr'0, Or.inl hyq⟩
    · refine ⟨mul_ne_zero hq0 hr'0, ?_⟩
      rw [hr_eq, map_mul, mul_eq_zero] at hyr
      rcases hyr with hyg | hyr'
      · left
        rcases hg_dvd_q with ⟨k, hk⟩
        rw [hk, map_mul, hyg, zero_mul]
      · exact Or.inr hyr'

end OMA_mo_500472_H2_Helper

open OMA_mo_500472_H2_Helper in
theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro F _ a z q r hq_sep hq_solv ha hr_sep hr_solv hz
  have hq0 : q ≠ 0 := hq_sep.ne_zero
  have hr0 : r ≠ 0 := hr_sep.ne_zero
  let Eq : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.adjoin F (q.rootSet (AlgebraicClosure F))
  let Er : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.adjoin F (r.rootSet (AlgebraicClosure F))
  let E : IntermediateField F (AlgebraicClosure F) := Eq ⊔ Er
  have hEq_le : Eq ≤ E := le_sup_left
  have hEr_le : Er ≤ E := le_sup_right
  have hEq_split : q.IsSplittingField F Eq := adjoin_rootSet_isSplittingField_algClosure F q
  have hEr_split : r.IsSplittingField F Er := adjoin_rootSet_isSplittingField_algClosure F r
  obtain ⟨s, hs_sep, hs_roots⟩ := separable_lcm_poly F hq_sep hr_sep
  have hE_eq : E = IntermediateField.adjoin F (s.rootSet (AlgebraicClosure F)) := by
    rw [hs_roots]
    apply le_antisymm
    · refine sup_le ?_ ?_
      · exact IntermediateField.adjoin_le_iff.mpr
          (Set.subset_union_left.trans (IntermediateField.subset_adjoin F _))
      · exact IntermediateField.adjoin_le_iff.mpr
          (Set.subset_union_right.trans (IntermediateField.subset_adjoin F _))
    · rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rcases hy with hyq | hyr
      · exact hEq_le (IntermediateField.subset_adjoin F _ hyq)
      · exact hEr_le (IntermediateField.subset_adjoin F _ hyr)
  have hE_split : s.IsSplittingField F E := by
    rw [hE_eq]
    exact adjoin_rootSet_isSplittingField_algClosure F s
  have hE_fd : FiniteDimensional F E :=
    Polynomial.IsSplittingField.finiteDimensional E s
  have hE_gal : IsGalois F E :=
    IsGalois.of_separable_splitting_field hs_sep
  have haE : a ∈ E :=
    hEq_le (IntermediateField.subset_adjoin F _ (Polynomial.mem_rootSet.mpr ⟨hq0, ha⟩))
  have hzE : z ∈ E :=
    hEr_le (IntermediateField.subset_adjoin F _ (Polynomial.mem_rootSet.mpr ⟨hr0, hz⟩))
  have hEq_solv : Group.IsSolvable (Eq ≃ₐ[F] Eq) := by
    let e := algEquiv_mulEquiv_gal F q Eq
    exact Group.isSolvable_of_ker_le_range (f := (1 : Unit →* (Eq ≃ₐ[F] Eq))) (g := e.toMonoidHom)
      (by intro x hx; rw [MonoidHom.mem_ker] at hx; exact (e.map_eq_one_iff.mp hx) ▸ OneMemClass.one_mem _)
  have hEr_solv : Group.IsSolvable (Er ≃ₐ[F] Er) := by
    let e := algEquiv_mulEquiv_gal F r Er
    exact Group.isSolvable_of_ker_le_range (f := (1 : Unit →* (Er ≃ₐ[F] Er))) (g := e.toMonoidHom)
      (by intro x hx; rw [MonoidHom.mem_ker] at hx; exact (e.map_eq_one_iff.mp hx) ▸ OneMemClass.one_mem _)
  let φ : (E ≃ₐ[F] E) →* (Eq ≃ₐ[F] Eq) × (Er ≃ₐ[F] Er) :=
    MonoidHom.prod
      (restrictToRootAdjoin F q hq0 E hEq_le)
      (restrictToRootAdjoin F r hr0 E hEr_le)
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro σ hσ
    rw [MonoidHom.mem_ker] at hσ
    have h1 : restrictToRootAdjoin F q hq0 E hEq_le σ = 1 := congrArg Prod.fst hσ
    have h2 : restrictToRootAdjoin F r hr0 E hEr_le σ = 1 := congrArg Prod.snd hσ
    let Fix : IntermediateField F (AlgebraicClosure F) :=
      { carrier := {y : AlgebraicClosure F | ∃ hy : y ∈ E, (σ ⟨y, hy⟩ : AlgebraicClosure F) = y}
        mul_mem' := by
          rintro x y ⟨hxE, hx⟩ ⟨hyE, hy⟩
          refine ⟨E.mul_mem hxE hyE, ?_⟩
          have h : (⟨x * y, E.mul_mem hxE hyE⟩ : E) = ⟨x, hxE⟩ * ⟨y, hyE⟩ := rfl
          rw [h, map_mul]
          change (σ ⟨x, hxE⟩ : AlgebraicClosure F) * (σ ⟨y, hyE⟩ : AlgebraicClosure F) = x * y
          rw [hx, hy]
        one_mem' := ⟨E.one_mem, by
          have h : (⟨1, E.one_mem⟩ : E) = 1 := rfl
          rw [h, map_one]; rfl⟩
        add_mem' := by
          rintro x y ⟨hxE, hx⟩ ⟨hyE, hy⟩
          refine ⟨E.add_mem hxE hyE, ?_⟩
          have h : (⟨x + y, E.add_mem hxE hyE⟩ : E) = ⟨x, hxE⟩ + ⟨y, hyE⟩ := rfl
          rw [h, map_add]
          change (σ ⟨x, hxE⟩ : AlgebraicClosure F) + (σ ⟨y, hyE⟩ : AlgebraicClosure F) = x + y
          rw [hx, hy]
        zero_mem' := ⟨E.zero_mem, by
          have h : (⟨0, E.zero_mem⟩ : E) = 0 := rfl
          rw [h, map_zero]; rfl⟩
        inv_mem' := by
          rintro x ⟨hxE, hx⟩
          refine ⟨E.inv_mem hxE, ?_⟩
          have h : (⟨x⁻¹, E.inv_mem hxE⟩ : E) = ⟨x, hxE⟩⁻¹ := rfl
          rw [h, map_inv₀]
          change (σ ⟨x, hxE⟩ : AlgebraicClosure F)⁻¹ = x⁻¹
          rw [hx]
        algebraMap_mem' := fun c => ⟨E.algebraMap_mem c, by
          have h : (⟨algebraMap F (AlgebraicClosure F) c, E.algebraMap_mem c⟩ : E) =
              algebraMap F E c := rfl
          rw [h, AlgEquiv.commutes]; rfl⟩ }
    have hEq_fix : Eq ≤ Fix := by
      intro x hx
      refine ⟨hEq_le hx, ?_⟩
      exact congrArg (fun τ : Eq ≃ₐ[F] Eq => (τ ⟨x, hx⟩ : AlgebraicClosure F)) h1
    have hEr_fix : Er ≤ Fix := by
      intro x hx
      refine ⟨hEr_le hx, ?_⟩
      exact congrArg (fun τ : Er ≃ₐ[F] Er => (τ ⟨x, hx⟩ : AlgebraicClosure F)) h2
    have hE_fix : E ≤ Fix := sup_le hEq_fix hEr_fix
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    obtain ⟨_, hfx⟩ := hE_fix x.2
    exact hfx
  have hE_solv : Group.IsSolvable (E ≃ₐ[F] E) :=
    Group.isSolvable_of_ker_le_range (f := (1 : Unit →* (E ≃ₐ[F] E))) (g := φ) (by
      intro x hx
      rw [MonoidHom.mem_ker] at hx
      have hx1 : x = 1 := hφ_inj (by rw [hx, map_one])
      rw [hx1]
      exact OneMemClass.one_mem _)
  exact ⟨E, hE_fd, hE_gal, hE_solv, haE, hzE⟩
