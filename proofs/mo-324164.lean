import OMAStatements.S_mo_324164
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.FieldTheory.AlgebraicClosure

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct
universe u

section Algebra
open LinearMap

lemma OMA.tensorComm {R M N L P : Type u} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L] [AddCommGroup P]
    [Module R M] [Module R N] [Module R L] [Module R P]
    (f : M →ₗ[R] N) (g : L →ₗ[R] P) (x : L ⊗[R] M) :
    rTensor N g (lTensor L f x) = lTensor P f (rTensor M g x) :=
  DFunLike.congr_fun ((rTensor_comp_lTensor L g f).trans (lTensor_comp_rTensor L g f).symm) x

lemma OMA.tensorInjExtension {R M N L P Q : Type u} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L] [AddCommGroup P] [AddCommGroup Q]
    [Module R M] [Module R N] [Module R L] [Module R P] [Module R Q]
    [Module.Flat R M] [Module.Flat R N] (d : M →ₗ[R] N)
    (i : L →ₗ[R] P) (q : P →ₗ[R] Q) (hi : Function.Injective i)
    (he : Function.Exact i q)
    (hL : Function.Injective (lTensor L d)) (hQ : Function.Injective (lTensor Q d)) :
    Function.Injective (lTensor P d) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hx' : (rTensor M q) x = 0 := by
    apply hQ
    rw [← OMA.tensorComm, hx, map_zero, map_zero]
  obtain ⟨y, rfl⟩ := (Module.Flat.rTensor_exact M he x).mp hx'
  have hy : lTensor L d y = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap i hi
    rw [OMA.tensorComm, hx, map_zero]
  rw [show y = 0 from hL (hy.trans (map_zero _).symm), map_zero]

lemma OMA.detectInj {R M N : Type u} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Module.Flat R M] [Module.Flat R N] (d : M →ₗ[R] N)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K], Function.Injective (lTensor K d)) :
    Function.Injective d := by
  have hp (p : Ideal R) (hprime : p.IsPrime) : Function.Injective (lTensor (R ⧸ p) d) := by
    let : p.IsPrime := hprime
    let K := AlgebraicClosure (FractionRing (R ⧸ p))
    let : Algebra (R ⧸ p) K := ((algebraMap (FractionRing (R ⧸ p)) K).comp (algebraMap _ _)).toAlgebra
    let : Algebra R K := ((algebraMap (R ⧸ p) K).comp (Ideal.Quotient.mk p)).toAlgebra
    let g : (R ⧸ p) →ₗ[R] K :=
      { toAddHom := (algebraMap (R ⧸ p) K).toAddMonoidHom
        map_smul' := fun r x => by
          change algebraMap (R ⧸ p) K (Ideal.Quotient.mk p r * x) = _
          rw [map_mul]
          rfl }
    have hg : Function.Injective g :=
      (RingHom.injective (algebraMap (FractionRing (R ⧸ p)) K)).comp (IsFractionRing.injective _ _)
    intro x y he
    apply Module.Flat.rTensor_preserves_injective_linearMap g hg
    apply h K
    rw [← OMA.tensorComm, ← OMA.tensorComm, he]
  have hquot (I : Submodule R R) : Function.Injective (lTensor (R ⧸ I) d) := by
    induction I using IsNoetherian.induction with
    | hgt I ih =>
      cases subsingleton_or_nontrivial (R ⧸ I) with
      | inl hI => exact fun _ _ _ => Subsingleton.elim _ _
      | inr hI =>
        obtain ⟨p, hp'⟩ := associatedPrimes.nonempty R (R ⧸ I)
        obtain ⟨hprime, e, he⟩ := (isAssociatedPrime_iff_exists_injective_linearMap p (R ⧸ I)).mp hp'
        let J := Submodule.comap I.mkQ e.range
        have hIJ : I ≤ J := I.le_comap_mkQ _
        have hm : Submodule.map I.mkQ J = e.range := Submodule.map_comap_eq_of_surjective I.mkQ_surjective _
        have hlt : I < J := by
          refine lt_of_le_of_ne hIJ ?_
          intro hh
          have hz : e.range = ⊥ := by rw [← hm, ← hh, Submodule.mkQ_map_self]
          have : p.IsPrime := hprime
          have ez := LinearMap.range_eq_bot.mp hz
          exact (one_ne_zero : (1 : R ⧸ p) ≠ 0) (he (by simp [ez]))
        let q := Submodule.factor hIJ
        have hex : Function.Exact e q := by
          rw [LinearMap.exact_iff, ← hm]
          ext z
          obtain ⟨r, rfl⟩ := I.mkQ_surjective z
          rw [LinearMap.mem_ker, Submodule.factor_mk]
          change Submodule.Quotient.mk (p := J) r = 0 ↔ _
          rw [Submodule.Quotient.mk_eq_zero, hm]
          rfl
        exact OMA.tensorInjExtension d e q he hex (hp p hprime) (ih J hlt)
  intro x y he
  have hi : Function.Injective (lTensor R d) := by
    have hi := hquot (⊥ : Submodule R R)
    let g := (Submodule.quotEquivOfEqBot (⊥ : Submodule R R) rfl).symm.toLinearMap
    intro a b hab
    apply Module.Flat.rTensor_preserves_injective_linearMap g (LinearEquiv.injective _)
    apply hi
    rw [← OMA.tensorComm, ← OMA.tensorComm, hab]
  have hh : (1 : R) ⊗ₜ[R] x = (1 : R) ⊗ₜ[R] y := hi (by simp [he])
  simpa using congrArg (TensorProduct.lid R M) hh

lemma OMA.pureAlg {R B P : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup P] [Module R P] [Module.FaithfullyFlat R B] :
    Function.Injective (rTensor P (Algebra.linearMap R B)) := by
  have he : rTensor P (Algebra.linearMap R B) =
      (TensorProduct.mk R B P 1).comp (TensorProduct.lid R P).toLinearMap := by
    apply TensorProduct.ext'
    intro r x
    change algebraMap R B r ⊗ₜ[R] x = (1 : B) ⊗ₜ[R] (r • x)
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  rw [he]
  exact (Module.FaithfullyFlat.tensorProduct_mk_injective P).comp (TensorProduct.lid R P).injective

lemma OMA.detectExact {R B C : Type u} [CommRing R] [IsNoetherianRing R]
    [CommRing B] [Algebra R B] [Module.FaithfullyFlat R B]
    [AddCommGroup C] [Module R C] [Module.Flat R C] (d : B →ₗ[R] C)
    (hd : d.comp (Algebra.linearMap R B) = 0)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Function.Exact (lTensor K (Algebra.linearMap R B)) (lTensor K d)) :
    Function.Exact (Algebra.linearMap R B) d := by
  let i := Algebra.linearMap R B
  let D := B ⧸ i.range
  let q := i.range.mkQ
  have hex : Function.Exact i q := by rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  have hsurj : Function.Surjective q := Submodule.mkQ_surjective _
  have hr : i.range ≤ d.ker := by
    rintro _ ⟨a, rfl⟩
    exact DFunLike.congr_fun hd a
  let e := i.range.liftQ d hr
  have : Module.Flat R D := by
    apply Module.Flat.iff_lTensor_injective'.mpr
    intro I
    exact lTensor_injective_of_exact_of_exact_of_rTensor_injective hex hsurj
      (LinearMap.exact_subtype_mkQ I) (Submodule.mkQ_surjective I) OMA.pureAlg
      (Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.subtype_injective I))
  have heq : e.comp q = d := rfl
  have hinj : Function.Injective e := by
    apply OMA.detectInj e
    intro K _ _ _
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective K hsurj x
    have hy : lTensor K d y = 0 := by
      rw [← heq, lTensor_comp]
      exact hx
    obtain ⟨z, rfl⟩ := (h K y).mp hy
    rw [← LinearMap.comp_apply, ← lTensor_comp, hex.linearMap_comp_eq_zero, lTensor_zero, LinearMap.zero_apply]
  intro x
  rw [← hex x, ← heq]
  change e (q x) = 0 ↔ _
  rw [← map_zero e, hinj.eq_iff]
end Algebra

noncomputable def OMA.coord {X : Scheme.{u}} {A : CommRingCat.{u}} (f : X ⟶ Spec A) :=
  (Scheme.ΓSpecIso A).inv ≫ f.appTop

lemma OMA.coord_spec {A B : CommRingCat.{u}} (m : A ⟶ B) :
    OMA.coord (Spec.map m) = m ≫ (Scheme.ΓSpecIso B).inv :=
  (Scheme.ΓSpecIso_inv_naturality m).symm

lemma OMA.coord_comp {U X : Scheme.{u}} {A : CommRingCat.{u}} (g : U ⟶ X) (f : X ⟶ Spec A) :
    OMA.coord (g ≫ f) = OMA.coord f ≫ g.appTop := by simp [OMA.coord]

lemma OMA.coord_injective {X : Scheme.{u}} {A : CommRingCat.{u}} :
    Function.Injective (OMA.coord (X := X) (A := A)) := by
  intro g h e
  exact ext_to_Spec e

lemma OMA.coordSpecApp {B C : CommRingCat.{u}} (p : B ⟶ C) (x : B) :
    (Spec.map p).appTop.hom ((Scheme.ΓSpecIso B).inv.hom x) =
      (Scheme.ΓSpecIso C).inv.hom (p.hom x) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (OMA.coord_spec p)) x

noncomputable def OMA.secRing {R : CommRingCat.{u}} (s : R) : CommRingCat.of (Polynomial (ULift.{u} ℤ)) ⟶ R :=
  CommRingCat.ofHom (Polynomial.eval₂RingHom ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom) s)

noncomputable def OMA.secHom {X : Scheme.{u}} (s : ↑(X.presheaf.obj (op ⊤))) :=
  (ΓSpec.adjunction.homEquiv X (op (CommRingCat.of (Polynomial (ULift.{u} ℤ))))) (OMA.secRing s).op

lemma OMA.coord_secHom {X : Scheme.{u}} (s : ↑(X.presheaf.obj (op ⊤))) :
    OMA.coord (OMA.secHom s) = OMA.secRing s := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _

lemma OMA.secRing_comp {R S : CommRingCat.{u}} (s : R) (g : R ⟶ S) :
    OMA.secRing s ≫ g = OMA.secRing (g.hom s) := by
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro n
    simp [OMA.secRing]
  · simp [OMA.secRing]

lemma OMA.appTop_injective {U X : Scheme.{u}} (g : U ⟶ X) [Epi g] :
    Function.Injective g.appTop.hom := by
  intro x y h
  have hh : g ≫ OMA.secHom x = g ≫ OMA.secHom y := by
    apply OMA.coord_injective
    simp only [OMA.coord_comp, OMA.coord_secHom, OMA.secRing_comp, h]
  have e := (cancel_epi g).mp hh
  have hφ := congrArg (fun k => (OMA.coord k).hom Polynomial.X) e
  simpa [OMA.coord_secHom, OMA.secRing] using hφ

lemma OMA.descSection {P U X : Scheme.{u}} (g : U ⟶ X) [EffectiveEpi g]
    (l r : P ⟶ U) (pb : IsPullback l r g g) (s : ↑(U.presheaf.obj (op ⊤)))
    (hs : l.appTop.hom s = r.appTop.hom s) : ∃ t, g.appTop.hom t = s := by
  let h := OMA.secHom s
  have hr : l ≫ h = r ≫ h := by
    apply OMA.coord_injective
    simp only [h, OMA.coord_comp, OMA.coord_secHom, OMA.secRing_comp, hs]
  have he {Z : Scheme} (a b : Z ⟶ U) (hab : a ≫ g = b ≫ g) : a ≫ h = b ≫ h := by
    simpa using congrArg (fun k => pb.lift a b hab ≫ k) hr
  let j := EffectiveEpi.desc g h he
  have hj : g ≫ j = h := EffectiveEpi.fac g h he
  have hh := congrArg (fun k => (OMA.coord k).hom Polynomial.X) hj
  refine ⟨(OMA.coord j).hom Polynomial.X, ?_⟩
  simpa [h, OMA.coord_comp, OMA.coord_secHom, OMA.secRing] using hh

lemma OMA.coverSpec {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] :
    ∃ (B : CommRingCat.{u}) (g : Spec B ⟶ X), Flat g ∧ Surjective g ∧ QuasiCompact g := by
  let U := X.affineCover.finiteSubcover
  let V := ∐ U.X
  let g : V ⟶ X := Sigma.desc U.f
  have : IsAffine V := inferInstance
  have : Flat g := inferInstanceAs (Flat (Sigma.desc U.f))
  have : Surjective g := by
    constructor
    intro x
    obtain ⟨y, hy⟩ := U.covers x
    refine ⟨Sigma.ι U.X (U.idx x) y, ?_⟩
    change (Sigma.ι U.X (U.idx x) ≫ g) y = x
    rw [Sigma.ι_desc]
    exact hy
  have : QuasiCompact g := quasiCompact_of_compactSpace g
  exact ⟨_, V.isoSpec.inv ≫ g, inferInstance, inferInstance, inferInstance⟩

lemma OMA.acField {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    [ConnectedSpace X] [AlgebraicGeometry.IsReduced X] (f : X ⟶ Spec (.of k))
    [IsProper f] : IsIso (OMA.coord f) := by
  classical
  let R := X.presheaf.obj (op ⊤)
  let m : k →+* R := (OMA.coord f).hom
  let : Algebra k R := m.toAlgebra
  have hi : m.IsIntegral := by
    let e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
    have he : (e : k →+* ↑((Spec (.of k)).presheaf.obj (op ⊤))).IsIntegral := by
      intro y
      obtain ⟨x, rfl⟩ := e.surjective y
      exact RingHom.isIntegralElem_map _
    exact RingHom.IsIntegral.trans _ _ he (isIntegral_appTop_of_universallyClosed f)
  suffices hb : Function.Bijective m by
    exact inferInstanceAs (IsIso (RingEquiv.ofBijective m hb).toCommRingCatIso.hom)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
  have : Nontrivial R := Scheme.component_nontrivial X ⊤
  refine ⟨m.injective, ?_⟩
  intro s
  let T := Algebra.adjoin k ({s} : Set R)
  have : Module.Finite k T := Algebra.finite_adjoin_simple_of_isIntegral (hi s)
  have : IsArtinianRing T := isArtinian_of_tower k inferInstance
  let g := X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom T.val.toRingHom)
  let p : PrimeSpectrum T := g x
  have hg (y : X) : g y = p :=
    (isPreconnected_range g.continuous).subsingleton (Set.mem_range_self y) (Set.mem_range_self x)
  let q : k →+* (T ⧸ p.asIdeal) := (Ideal.Quotient.mk p.asIdeal).comp (algebraMap k T)
  have hq : q.IsIntegral := by
    change (algebraMap k (T ⧸ p.asIdeal)).IsIntegral
    exact Algebra.isIntegral_def.mp (Algebra.IsIntegral.of_finite k _)
  let t : T := ⟨s, Algebra.subset_adjoin (Set.mem_singleton s)⟩
  obtain ⟨a, ha⟩ := (IsAlgClosed.ringHom_bijective_of_isIntegral q hq).2 (Ideal.Quotient.mk p.asIdeal t)
  refine ⟨a, ?_⟩
  have hmem : t - algebraMap k T a ∈ p.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, ← ha]
    exact sub_self _
  have hzero : X.basicOpen (s - m a) = ⊥ := by
    rw [← X.toSpecΓ_preimage_basicOpen]
    apply le_antisymm _ bot_le
    intro y hy
    exfalso
    apply hy
    change (t - algebraMap k T a) ∈ (g y : PrimeSpectrum T).asIdeal
    rw [hg y]
    exact hmem
  exact (sub_eq_zero.mp (eq_zero_of_basicOpen_eq_bot _ hzero)).symm

lemma OMA.fieldFiber {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)
    [IsProper f] [GeometricallyConnected f] [GeometricallyReduced f]
    {K : Type u} [Field K] [IsAlgClosed K] (a : Spec (.of K) ⟶ Spec A) :
    IsIso (OMA.coord (pullback.snd f a)) := by
  have : ConnectedSpace ↥(pullback f a : Scheme) := pullback_of_geometrically (GeometricallyConnected.geometrically_connectedSpace (f := f)) K a
  have : AlgebraicGeometry.IsReduced (pullback f a) := pullback_of_geometrically (GeometricallyReduced.geometrically_isReduced (f := f)) K a
  exact OMA.acField (pullback.snd f a)

noncomputable def OMA.algSpec {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (p : B →ₐ[A] C) := Spec.map (CommRingCat.ofHom p.toRingHom)

noncomputable def OMA.mapBase (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

noncomputable def OMA.bcLeft (A K B : Type u) [CommRing A] [CommRing B] [CommRing K]
    [Algebra A K] [Algebra A B] : Spec (.of (K ⊗[A] B)) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : K →+* K ⊗[A] B))

noncomputable def OMA.bcRight (A K B : Type u) [CommRing A] [CommRing B] [CommRing K]
    [Algebra A K] [Algebra A B] : Spec (.of (K ⊗[A] B)) ⟶ Spec (.of B) :=
  OMA.algSpec Algebra.TensorProduct.includeRight

noncomputable def OMA.bcMap {A B C : Type u} (K : Type u) [CommRing A] [CommRing B] [CommRing C] [CommRing K]
    [Algebra A K] [Algebra A B] [Algebra A C] (p : B →ₐ[A] C) :
    Spec (.of (K ⊗[A] C)) ⟶ Spec (.of (K ⊗[A] B)) :=
  OMA.algSpec (Algebra.TensorProduct.map (AlgHom.id A K) p)

lemma OMA.bcPullback (A K B : Type u) [CommRing A] [CommRing B] [CommRing K]
    [Algebra A K] [Algebra A B] : IsPullback (OMA.bcLeft A K B) (OMA.bcRight A K B)
      (OMA.mapBase A K) (OMA.mapBase A B) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A K B)

lemma OMA.bcMap_left {A B C : Type u} (K : Type u) [CommRing A] [CommRing B] [CommRing C] [CommRing K]
    [Algebra A K] [Algebra A B] [Algebra A C] (p : B →ₐ[A] C) :
    OMA.bcMap K p ≫ OMA.bcLeft A K B = OMA.bcLeft A K C := by
  simp only [OMA.bcMap, OMA.bcLeft, OMA.algSpec, ← Spec.map_comp]
  congr 1
  ext x
  change (Algebra.TensorProduct.map (AlgHom.id A K) p) (x ⊗ₜ[A] 1) = x ⊗ₜ[A] 1
  simp

lemma OMA.bcMap_right {A B C : Type u} (K : Type u) [CommRing A] [CommRing B] [CommRing C] [CommRing K]
    [Algebra A K] [Algebra A B] [Algebra A C] (p : B →ₐ[A] C) :
    OMA.bcMap K p ≫ OMA.bcRight A K B = OMA.bcRight A K C ≫ OMA.algSpec p := by
  simp only [OMA.bcMap, OMA.bcRight, OMA.algSpec, ← Spec.map_comp]
  congr 1

lemma OMA.base_comm {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (p : B →ₐ[A] C) :
    OMA.algSpec p ≫ OMA.mapBase A B = OMA.mapBase A C := by
  simp only [OMA.algSpec, OMA.mapBase, ← Spec.map_comp]
  congr 1
  ext a
  exact p.commutes a

lemma OMA.bcPair {A B C : Type u} {X : Scheme.{u}} (K : Type u) [CommRing A] [CommRing B] [CommRing C] [CommRing K]
    [Algebra A K] [Algebra A B] [Algebra A C] (f : X ⟶ Spec (.of A)) (g : Spec (.of B) ⟶ X)
    (hgf : g ≫ f = OMA.mapBase A B) (p q : B →ₐ[A] C)
    (hb : IsPullback (OMA.algSpec p) (OMA.algSpec q) g g) :
    ∃ k : Spec (.of (K ⊗[A] B)) ⟶ pullback f (OMA.mapBase A K),
      k ≫ pullback.snd f (OMA.mapBase A K) = OMA.bcLeft A K B ∧
      IsPullback k (OMA.bcRight A K B) (pullback.fst f (OMA.mapBase A K)) g ∧
      IsPullback (OMA.bcMap K p) (OMA.bcMap K q) k k := by
  let hf := IsPullback.of_hasPullback f (OMA.mapBase A K)
  have hB := OMA.bcPullback A K B
  let k := hf.lift (OMA.bcRight A K B ≫ g) (OMA.bcLeft A K B) (by
    rw [Category.assoc, hgf, hB.w])
  have hk₁ : k ≫ pullback.fst f (OMA.mapBase A K) = OMA.bcRight A K B ≫ g := hf.lift_fst _ _ _
  have hk₂ : k ≫ pullback.snd f (OMA.mapBase A K) = OMA.bcLeft A K B := hf.lift_snd _ _ _
  have hk : IsPullback k (OMA.bcRight A K B) (pullback.fst f (OMA.mapBase A K)) g := by
    apply (hf.flip.paste_horiz_iff hk₁).mp
    rwa [hk₂, hgf]
  refine ⟨k, hk₂, hk, ?_⟩
  have hp : IsPullback (OMA.bcMap K p) (OMA.bcRight A K C) (OMA.bcRight A K B) (OMA.algSpec p) := by
    apply (hB.paste_horiz_iff (OMA.bcMap_right K p)).mp
    rw [OMA.bcMap_left, OMA.base_comm]
    exact OMA.bcPullback A K C
  have hh : OMA.bcMap K p ≫ k = OMA.bcMap K q ≫ k := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hk₁]
      rw [← Category.assoc (OMA.bcMap K p), ← Category.assoc (OMA.bcMap K q),
        OMA.bcMap_right, OMA.bcMap_right, Category.assoc, Category.assoc, hb.w]
    · simp only [Category.assoc, hk₂, OMA.bcMap_left]
  apply (hk.paste_vert_iff hh).mp
  rw [OMA.bcMap_right, hk₁]
  exact hp.paste_vert hb

lemma OMA.exactFiber {A B C K : Type u} [CommRing A] [CommRing B] [CommRing C] [Field K]
    [Algebra A B] [Algebra A C] [Algebra A K] (p q : B →ₐ[A] C) {Y : Scheme.{u}}
    (k : Spec (.of (K ⊗[A] B)) ⟶ Y) [EffectiveEpi k] (f : Y ⟶ Spec (.of K))
    [IsIso (OMA.coord f)] (hk : k ≫ f = OMA.bcLeft A K B)
    (pb : IsPullback (OMA.bcMap K p) (OMA.bcMap K q) k k) :
    Function.Exact (LinearMap.lTensor K (Algebra.linearMap A B))
      (LinearMap.lTensor K (p.toLinearMap - q.toLinearMap)) := by
  have hm (p : B →ₐ[A] C) (s : K ⊗[A] B) :
      Algebra.TensorProduct.map (AlgHom.id A K) p s = LinearMap.lTensor K p.toLinearMap s := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rfl
    | add x y hx hy => simp [hx, hy]
  have hl (z : K ⊗[A] A) : LinearMap.lTensor K (Algebra.linearMap A B) z =
      (Algebra.TensorProduct.includeLeftRingHom : K →+* K ⊗[A] B) (TensorProduct.rid A K z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      change x ⊗ₜ[A] algebraMap A B y = (y • x) ⊗ₜ[A] 1
      rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    | add x y hx hy => simp [hx, hy, TensorProduct.add_tmul]
  intro s
  rw [LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero, ← hm, ← hm]
  constructor
  · intro hs
    let e := Scheme.ΓSpecIso (CommRingCat.of (K ⊗[A] B))
    obtain ⟨t, ht⟩ := OMA.descSection k _ _ pb (e.inv.hom s) (by
      unfold OMA.bcMap OMA.algSpec
      rw [OMA.coordSpecApp, OMA.coordSpecApp]
      exact congrArg _ hs)
    obtain ⟨a, ha⟩ := (asIso (OMA.coord f)).commRingCatIsoToRingEquiv.surjective t
    refine ⟨(TensorProduct.rid A K).symm a, ?_⟩
    rw [hl, LinearEquiv.apply_symm_apply]
    apply e.symm.commRingCatIsoToRingEquiv.injective
    have h := congrArg (fun d => (OMA.coord d).hom a) hk
    unfold OMA.bcLeft at h
    rw [OMA.coord_comp, OMA.coord_spec] at h
    change k.appTop.hom ((OMA.coord f).hom a) = _ at h
    change (OMA.coord f).hom a = t at ha
    rw [ha, ht] at h
    exact h.symm
  · rintro ⟨z, rfl⟩
    rw [hl]
    simp [Algebra.TensorProduct.includeLeftRingHom]

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_324164.main := by
  intro A hA X f hp hf hc hr
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨B, g, hgf₁, hgf₂, hgf₃⟩ := OMA.coverSpec (X := X)
  have : Epi g := inferInstance
  have : Surjective f := inferInstance
  have : Epi f := inferInstance
  let W := pullback g g
  have : IsAffine W := isAffine_of_isAffineHom (pullback.mapDesc g g f)
  let C := W.presheaf.obj (op ⊤)
  let i : Spec C ⟶ W := W.isoSpec.inv
  let l := i ≫ pullback.fst g g
  let r := i ≫ pullback.snd g g
  let b := Spec.preimage (g ≫ f)
  let p₀ := Spec.preimage l
  let q₀ := Spec.preimage r
  let : Algebra A B := b.hom.toAlgebra
  let : Algebra A C := ((b ≫ p₀).hom).toAlgebra
  have hbc : b ≫ p₀ = b ≫ q₀ := by
    apply Spec.map_injective
    simp only [Spec.map_comp, b, p₀, q₀, Spec.map_preimage, l, r, Category.assoc]
    rw [pullback.condition_assoc]
  let p : B →ₐ[A] C := ⟨p₀.hom, fun _ => rfl⟩
  let q : B →ₐ[A] C := ⟨q₀.hom, fun a => (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hbc) a).symm⟩
  have hl : OMA.algSpec p = l := Spec.map_preimage l
  have hr' : OMA.algSpec q = r := Spec.map_preimage r
  have hb : IsPullback (OMA.algSpec p) (OMA.algSpec q) g g := by
    rw [hl, hr']
    apply IsPullback.of_iso_pullback ⟨?_⟩ W.isoSpec.symm rfl rfl
    simp only [Category.assoc, pullback.condition]
  have hbase : g ≫ f = OMA.mapBase A B := (Spec.map_preimage (g ≫ f)).symm
  have : Module.FaithfullyFlat A B := by
    change b.hom.FaithfullyFlat
    apply (flat_and_surjective_SpecMap_iff b).mp
    rw [Spec.map_preimage]
    exact ⟨inferInstance, inferInstance⟩
  have : Module.Flat A C := by
    change (b ≫ p₀).hom.Flat
    apply Flat.SpecMap_iff.mp
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    change Flat ((i ≫ pullback.fst g g) ≫ g ≫ f)
    infer_instance
  let d := p.toLinearMap - q.toLinearMap
  have hcomp : d.comp (Algebra.linearMap A B) = 0 := by
    apply LinearMap.ext
    intro a
    change p (algebraMap A B a) - q (algebraMap A B a) = 0
    rw [p.commutes, q.commutes, sub_self]
  have hex : Function.Exact (Algebra.linearMap A B) d := by
    apply OMA.detectExact d hcomp
    intro K _ _ _
    obtain ⟨k, hk, hkpb, hpair⟩ := OMA.bcPair K f g hbase p q hb
    have : Flat k := MorphismProperty.of_isPullback (P := @Flat) hkpb.flip hgf₁
    have : Surjective k := MorphismProperty.of_isPullback (P := @Surjective) hkpb.flip hgf₂
    have : QuasiCompact k := MorphismProperty.of_isPullback (P := @QuasiCompact) hkpb.flip hgf₃
    have : IsIso (OMA.coord (pullback.snd f (OMA.mapBase A K))) := OMA.fieldFiber f _
    exact OMA.exactFiber p q k _ hk hpair
  suffices h : Function.Bijective (OMA.coord f).hom by
    exact inferInstanceAs (IsIso (RingEquiv.ofBijective (OMA.coord f).hom h).toCommRingCatIso.hom)
  refine ⟨(OMA.appTop_injective f).comp (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv.injective, ?_⟩
  intro s
  let v := g.appTop ≫ (Scheme.ΓSpecIso B).hom
  have hv : OMA.coord f ≫ v = b := by
    change OMA.coord f ≫ (g.appTop ≫ (Scheme.ΓSpecIso B).hom) = b
    rw [← Category.assoc, ← OMA.coord_comp]
    have hb' : Spec.map b = g ≫ f := Spec.map_preimage _
    rw [← hb', OMA.coord_spec, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hker : d (v.hom s) = 0 := by
    change p (v.hom s) - q (v.hom s) = 0
    rw [sub_eq_zero]
    apply (Scheme.ΓSpecIso C).symm.commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso C).inv.hom (p₀.hom (v.hom s)) = (Scheme.ΓSpecIso C).inv.hom (q₀.hom (v.hom s))
    rw [← OMA.coordSpecApp p₀, ← OMA.coordSpecApp q₀]
    have hh : (Scheme.ΓSpecIso B).inv.hom (v.hom s) = g.appTop.hom s := by
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (by simp [v] : v ≫ (Scheme.ΓSpecIso B).inv = g.appTop)) s
    rw [hh]
    have hw := congrArg Scheme.Hom.appTop hb.w
    simp only [Scheme.Hom.comp_appTop] at hw
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hw) s
  obtain ⟨a, ha⟩ := (hex _).mp hker
  refine ⟨a, ?_⟩
  apply OMA.appTop_injective g
  apply (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv.injective
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hv) a).trans ha
