import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Step mo-373281.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @benfavre

noncomputable section

namespace BocksteinProof

open CategoryTheory Limits AlgebraicTopology

private abbrev ModZ := ModuleCat.{0} ℤ
private abbrev Mod2 := ModuleCat.{0} (ZMod 2)
private abbrev res : Mod2 ⥤ ModZ := ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod 2))
private abbrev ZObj : ModZ := ModuleCat.of ℤ ℤ
private abbrev Z2Obj : Mod2 := ModuleCat.of (ZMod 2) (ZMod 2)
private abbrev RZ2 : ModZ := res.obj Z2Obj

private def mulTwo : ZObj ⟶ ZObj := (2 : ℕ) • 𝟙 ZObj

private def modTwoLin : ZObj →ₗ[ℤ] RZ2 where
  toFun := fun n => (n : ZMod 2)
  map_add' := fun a b => by
    change ((a + b : ℤ) : ZMod 2) = (a : ZMod 2) + (b : ZMod 2)
    push_cast
    rfl
  map_smul' := fun r x => by
    change ((r * x : ℤ) : ZMod 2) = (r : ZMod 2) * (x : ZMod 2)
    push_cast
    rfl

private def modTwo : ZObj ⟶ RZ2 :=
  (ModuleCat.homEquiv (M := ZObj) (N := RZ2)).symm modTwoLin

private lemma mulTwo_comp_modTwo : mulTwo ≫ modTwo = 0 := by
  ext
  change (((2 : ℕ) • (1 : ℤ) : ℤ) : ZMod 2) = 0
  decide

private abbrev coeffSC : ShortComplex ModZ :=
  ShortComplex.mk mulTwo modTwo mulTwo_comp_modTwo

private lemma coeffSC_shortExact : coeffSC.ShortExact := by
  have hex : Function.Exact coeffSC.f coeffSC.g := by
    intro y
    let y' : ℤ := y
    change ((y' : ℤ) : ZMod 2) = 0 ↔ ∃ x : ℤ, (2 : ℕ) • x = y'
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [two_nsmul]; omega⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [two_nsmul] at hk; omega⟩
  have hinj : Function.Injective coeffSC.f := by
    intro a b h
    let a' : ℤ := a
    let b' : ℤ := b
    change (2 : ℕ) • a' = (2 : ℕ) • b' at h
    change a' = b'
    rw [two_nsmul, two_nsmul] at h
    omega
  have hsurj : Function.Surjective coeffSC.g := by
    intro y
    let y' : ZMod 2 := y
    refine ⟨(y'.val : ℤ), ?_⟩
    change ((y'.val : ℤ) : ZMod 2) = y'
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact ShortComplex.ShortExact.mk'
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact coeffSC).mpr hex)
    ((ModuleCat.mono_iff_injective coeffSC.f).mpr hinj)
    ((ModuleCat.epi_iff_surjective coeffSC.g).mpr hsurj)

private instance : PreservesColimitsOfSize.{0, 0} res :=
  (ModuleCat.restrictCoextendScalarsAdj (Int.castRingHom (ZMod 2))).leftAdjoint_preservesColimits

private lemma sigmaConst_shortExact (T : Type 0) :
    ((sigmaConst.{0} (C := ModZ)).flip.obj T |>.mapShortComplex.obj coeffSC).ShortExact := by
  let F : ModZ ⥤ ModZ := Functor.const (Discrete T) ⋙ colim
  have : PreservesFiniteLimits F := inferInstance
  have : PreservesFiniteColimits F := inferInstance
  have : Mono coeffSC.f := coeffSC_shortExact.mono_f
  have : Epi coeffSC.g := coeffSC_shortExact.epi_g
  have : Mono (F.map coeffSC.f) := Functor.map_mono F coeffSC.f
  have : Epi (F.map coeffSC.g) := Functor.map_epi F coeffSC.g
  have hF_ex : (F.mapShortComplex.obj coeffSC).ShortExact :=
    coeffSC_shortExact.map F
  let e : F ≅ (sigmaConst.{0} (C := ModZ)).flip.obj T :=
    NatIso.ofComponents
      (fun M => HasColimit.isoOfNatIso (Discrete.natIso fun _ => Iso.refl M))
      (fun {M N} f => by
        apply colimit.hom_ext
        intro ⟨t⟩
        dsimp [F]
        simp)
  let eSC : F.mapShortComplex.obj coeffSC ≅
      ((sigmaConst.{0} (C := ModZ)).flip.obj T).mapShortComplex.obj coeffSC :=
    ShortComplex.isoMk (e.app _) (e.app _) (e.app _) (e.hom.naturality _).symm (e.hom.naturality _).symm
  exact ShortComplex.shortExact_of_iso eSC hF_ex

private abbrev scX (X : TopCat.{0}) : ShortComplex (ChainComplex ModZ ℕ) :=
  ((singularChainComplexFunctor ModZ).flip.obj X).mapShortComplex.obj coeffSC

private lemma scX_shortExact (X : TopCat.{0}) : (scX X).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  exact sigmaConst_shortExact ((TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n)))

private def scMap {X Y : TopCat.{0}} (f : X ⟶ Y) : scX X ⟶ scX Y where
  τ₁ := ((singularChainComplexFunctor ModZ).obj ZObj).map f
  τ₂ := ((singularChainComplexFunctor ModZ).obj ZObj).map f
  τ₃ := ((singularChainComplexFunctor ModZ).obj RZ2).map f
  comm₁₂ := ((singularChainComplexFunctor ModZ).map mulTwo).naturality f
  comm₂₃ := ((singularChainComplexFunctor ModZ).map modTwo).naturality f

private lemma sigmaComparison_naturality {T T' : Type 0} (f : T ⟶ T') :
    sigmaComparison res (fun _ : T => Z2Obj) ≫ res.map ((sigmaConst.{0}.obj Z2Obj).map f) =
      (sigmaConst.{0}.obj RZ2).map f ≫ sigmaComparison res (fun _ : T' => Z2Obj) := by
  apply Sigma.hom_ext
  intro t
  dsimp [sigmaConst]
  rw [ι_comp_sigmaComparison_assoc, ← Functor.map_comp]
  simp [Sigma.map', ι_comp_sigmaComparison]

private def sigmaResIso : sigmaConst.{0}.obj Z2Obj ⋙ res ≅ sigmaConst.{0}.obj RZ2 :=
  NatIso.ofComponents
    (fun T => PreservesCoproduct.iso res (fun _ : T => Z2Obj))
    (fun {T T'} f => by
      have h := sigmaComparison_naturality f
      rw [← PreservesCoproduct.inv_hom, ← PreservesCoproduct.inv_hom] at h
      calc res.map ((sigmaConst.{0}.obj Z2Obj).map f) ≫ (PreservesCoproduct.iso res (fun _ : T' => Z2Obj)).hom
          = (PreservesCoproduct.iso res (fun _ : T => Z2Obj)).hom ≫
              ((PreservesCoproduct.iso res (fun _ : T => Z2Obj)).inv ≫
                res.map ((sigmaConst.{0}.obj Z2Obj).map f)) ≫
              (PreservesCoproduct.iso res (fun _ : T' => Z2Obj)).hom := by
              simp only [Category.assoc, Iso.hom_inv_id_assoc]
        _ = (PreservesCoproduct.iso res (fun _ : T => Z2Obj)).hom ≫
              ((sigmaConst.{0}.obj RZ2).map f ≫
                (PreservesCoproduct.iso res (fun _ : T' => Z2Obj)).inv) ≫
              (PreservesCoproduct.iso res (fun _ : T' => Z2Obj)).hom := by
              rw [h]
        _ = (PreservesCoproduct.iso res (fun _ : T => Z2Obj)).hom ≫ (sigmaConst.{0}.obj RZ2).map f := by
              simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

private lemma objD_sigmaResIso (X : TopCat.{0}) (j : ℕ) :
    sigmaResIso.hom.app ((TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk (j + 1)))) ≫
      AlgebraicTopology.AlternatingFaceMapComplex.objD
        (TopCat.toSSet.obj X ⋙ sigmaConst.{0}.obj RZ2) j =
    res.map (AlgebraicTopology.AlternatingFaceMapComplex.objD
        (TopCat.toSSet.obj X ⋙ sigmaConst.{0}.obj Z2Obj) j) ≫
      sigmaResIso.hom.app ((TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk j))) := by
  dsimp only [AlgebraicTopology.AlternatingFaceMapComplex.objD]
  rw [Functor.map_sum, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Functor.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  exact congrArg (((-1 : ℤ) ^ (k : ℕ)) • ·)
    (sigmaResIso.hom.naturality ((TopCat.toSSet.obj X).δ k)).symm

private def chainResIso (X : TopCat.{0}) :
    (res.mapHomologicalComplex _).obj (((singularChainComplexFunctor Mod2).obj Z2Obj).obj X) ≅
      ((singularChainComplexFunctor ModZ).obj RZ2).obj X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => sigmaResIso.app ((TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))))
    (by
      rintro i j (rfl : j + 1 = i)
      rw [Functor.mapHomologicalComplex_obj_d]
      change _ ≫ ((AlgebraicTopology.alternatingFaceMapComplex ModZ).obj _).d (j + 1) j =
        res.map (((AlgebraicTopology.alternatingFaceMapComplex Mod2).obj _).d (j + 1) j) ≫ _
      rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d,
          AlgebraicTopology.alternatingFaceMapComplex_obj_d]
      exact objD_sigmaResIso X j)

private lemma chainResIso_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (res.mapHomologicalComplex _).map (((singularChainComplexFunctor Mod2).obj Z2Obj).map f) ≫
      (chainResIso Y).hom =
    (chainResIso X).hom ≫ ((singularChainComplexFunctor ModZ).obj RZ2).map f := by
  apply HomologicalComplex.hom_ext
  intro n
  exact sigmaResIso.hom.naturality ((TopCat.toSSet.map f).app (.op (SimplexCategory.mk n)))

private def homologyResIso (X : TopCat.{0}) :
    res.obj (((singularHomologyFunctor Mod2 3).obj Z2Obj).obj X) ≅
      ((singularHomologyFunctor ModZ 3).obj RZ2).obj X :=
  let K := ((singularChainComplexFunctor Mod2).obj Z2Obj).obj X
  ((K.sc 3).mapHomologyIso res).symm ≪≫
    HomologicalComplex.homologyMapIso (chainResIso X) 3

private lemma homologyResIso_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    res.map (((singularHomologyFunctor Mod2 3).obj Z2Obj).map f) ≫ (homologyResIso Y).hom =
      (homologyResIso X).hom ≫ ((singularHomologyFunctor ModZ 3).obj RZ2).map f := by
  let KX := ((singularChainComplexFunctor Mod2).obj Z2Obj).obj X
  let KY := ((singularChainComplexFunctor Mod2).obj Z2Obj).obj Y
  let g : KX ⟶ KY := ((singularChainComplexFunctor Mod2).obj Z2Obj).map f
  let mX : res.obj (KX.homology 3) ⟶ ((res.mapHomologicalComplex _).obj KX).homology 3 :=
    ((KX.sc 3).mapHomologyIso res).inv
  let mY : res.obj (KY.homology 3) ⟶ ((res.mapHomologicalComplex _).obj KY).homology 3 :=
    ((KY.sc 3).mapHomologyIso res).inv
  have h1 : res.map (HomologicalComplex.homologyMap g 3) ≫ mY =
      mX ≫ HomologicalComplex.homologyMap ((res.mapHomologicalComplex _).map g) 3 :=
    ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor Mod2 _ 3).map g) res
  have h2 := HomologicalComplex.homologyMap_comp
    ((res.mapHomologicalComplex _).map g) (chainResIso Y).hom 3
  have h3 := HomologicalComplex.homologyMap_comp
    (chainResIso X).hom (((singularChainComplexFunctor ModZ).obj RZ2).map f) 3
  have h4 := congrArg (fun m => HomologicalComplex.homologyMap m 3) (chainResIso_naturality f)
  change res.map (HomologicalComplex.homologyMap g 3) ≫
      (mY ≫ HomologicalComplex.homologyMap (chainResIso Y).hom 3) =
    (mX ≫ HomologicalComplex.homologyMap (chainResIso X).hom 3) ≫
      HomologicalComplex.homologyMap (((singularChainComplexFunctor ModZ).obj RZ2).map f) 3
  rw [← Category.assoc, h1, Category.assoc, Category.assoc]
  congr 1
  rw [← h2, h4, h3]

private def reduceHom (X : TopCat.{0}) :
    ((singularHomologyFunctor ModZ 3).obj ZObj).obj X ⟶
      res.obj (((singularHomologyFunctor Mod2 3).obj Z2Obj).obj X) :=
  HomologicalComplex.homologyMap (scX X).g 3 ≫ (homologyResIso X).inv

private lemma rel32 : (ComplexShape.down ℕ).Rel 3 2 := rfl

private def boundaryHom (X : TopCat.{0}) :
    res.obj (((singularHomologyFunctor Mod2 3).obj Z2Obj).obj X) ⟶
      ((singularHomologyFunctor ModZ 2).obj ZObj).obj X :=
  (homologyResIso X).hom ≫ (scX_shortExact X).δ 3 2 rel32

private lemma reduceHom_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    ((singularHomologyFunctor ModZ 3).obj ZObj).map f ≫ reduceHom Y =
      reduceHom X ≫ res.map (((singularHomologyFunctor Mod2 3).obj Z2Obj).map f) := by
  let eX : res.obj (((singularHomologyFunctor Mod2 3).obj Z2Obj).obj X) ≅ (scX X).X₃.homology 3 :=
    homologyResIso X
  let eY : res.obj (((singularHomologyFunctor Mod2 3).obj Z2Obj).obj Y) ≅ (scX Y).X₃.homology 3 :=
    homologyResIso Y
  have hnat : res.map (((singularHomologyFunctor Mod2 3).obj Z2Obj).map f) ≫ eY.hom =
      eX.hom ≫ HomologicalComplex.homologyMap (scMap f).τ₃ 3 :=
    homologyResIso_naturality f
  have hinv : HomologicalComplex.homologyMap (scMap f).τ₃ 3 ≫ eY.inv =
      eX.inv ≫ res.map (((singularHomologyFunctor Mod2 3).obj Z2Obj).map f) := by
    calc HomologicalComplex.homologyMap (scMap f).τ₃ 3 ≫ eY.inv
        = (eX.inv ≫ eX.hom) ≫ (HomologicalComplex.homologyMap (scMap f).τ₃ 3 ≫ eY.inv) := by
            rw [eX.inv_hom_id, Category.id_comp]
      _ = eX.inv ≫ (eX.hom ≫ HomologicalComplex.homologyMap (scMap f).τ₃ 3) ≫ eY.inv := by
            simp only [Category.assoc]
      _ = eX.inv ≫ (res.map (((singularHomologyFunctor Mod2 3).obj Z2Obj).map f) ≫ eY.hom) ≫ eY.inv := by
            rw [← hnat]
      _ = eX.inv ≫ res.map (((singularHomologyFunctor Mod2 3).obj Z2Obj).map f) := by
            simp only [Category.assoc, eY.hom_inv_id, Category.comp_id]
  have hcomm : HomologicalComplex.homologyMap ((scMap f).τ₂) 3 ≫
      HomologicalComplex.homologyMap (scX Y).g 3 =
      HomologicalComplex.homologyMap (scX X).g 3 ≫
      HomologicalComplex.homologyMap ((scMap f).τ₃) 3 := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      (scMap f).comm₂₃]
  show HomologicalComplex.homologyMap (scMap f).τ₂ 3 ≫
      (HomologicalComplex.homologyMap (scX Y).g 3 ≫ eY.inv) =
    (HomologicalComplex.homologyMap (scX X).g 3 ≫ eX.inv) ≫
      res.map (((singularHomologyFunctor Mod2 3).obj Z2Obj).map f)
  rw [← Category.assoc, hcomm, Category.assoc, hinv, Category.assoc]

private lemma boundaryHom_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    res.map (((singularHomologyFunctor Mod2 3).obj Z2Obj).map f) ≫ boundaryHom Y =
      boundaryHom X ≫ ((singularHomologyFunctor ModZ 2).obj ZObj).map f := by
  let eX : res.obj (((singularHomologyFunctor Mod2 3).obj Z2Obj).obj X) ≅ (scX X).X₃.homology 3 :=
    homologyResIso X
  let eY : res.obj (((singularHomologyFunctor Mod2 3).obj Z2Obj).obj Y) ≅ (scX Y).X₃.homology 3 :=
    homologyResIso Y
  have hnat : res.map (((singularHomologyFunctor Mod2 3).obj Z2Obj).map f) ≫ eY.hom =
      eX.hom ≫ HomologicalComplex.homologyMap (scMap f).τ₃ 3 :=
    homologyResIso_naturality f
  show res.map (((singularHomologyFunctor Mod2 3).obj Z2Obj).map f) ≫
      (eY.hom ≫ (scX_shortExact Y).δ 3 2 rel32) =
    (eX.hom ≫ (scX_shortExact X).δ 3 2 rel32) ≫ HomologicalComplex.homologyMap (scMap f).τ₁ 2
  rw [← Category.assoc, hnat, Category.assoc]
  have hδ := HomologicalComplex.HomologySequence.δ_naturality (scMap f)
    (scX_shortExact X) (scX_shortExact Y) 3 2 rel32
  exact congrArg (eX.hom ≫ ·) hδ.symm

private lemma scX_f_homology2 (X : TopCat.{0}) :
    HomologicalComplex.homologyMap (scX X).f 2 =
      (2 : ℕ) • 𝟙 (((singularHomologyFunctor ModZ 2).obj ZObj).obj X) := by
  have hf : (scX X).f = 𝟙 (((singularChainComplexFunctor ModZ).obj ZObj).obj X) +
      𝟙 (((singularChainComplexFunctor ModZ).obj ZObj).obj X) := by
    have h2 : mulTwo = 𝟙 ZObj + 𝟙 ZObj := two_nsmul (𝟙 ZObj)
    change (((singularChainComplexFunctor ModZ).map mulTwo).app X) = _
    rw [h2, Functor.map_add, CategoryTheory.Functor.map_id]
    rfl
  rw [hf, two_nsmul]
  exact (Functor.map_add (HomologicalComplex.homologyFunctor ModZ _ 2)
      (f := 𝟙 (((singularChainComplexFunctor ModZ).obj ZObj).obj X))
      (g := 𝟙 (((singularChainComplexFunctor ModZ).obj ZObj).obj X))).trans (by
    rw [CategoryTheory.Functor.map_id]
    rfl)

private lemma exact_at_mod_two_proof (X : TopCat.{0}) :
    Function.Exact (reduceHom X).hom.toAddMonoidHom (boundaryHom X).hom.toAddMonoidHom := by
  have hex := (scX_shortExact X).homology_exact₃ 3 2 rel32
  let e3 : res.obj (((singularHomologyFunctor Mod2 3).obj Z2Obj).obj X) ≅ (scX X).X₃.homology 3 :=
    homologyResIso X
  have hzero : reduceHom X ≫ boundaryHom X = 0 := by
    show (HomologicalComplex.homologyMap (scX X).g 3 ≫ e3.inv) ≫
        (e3.hom ≫ (scX_shortExact X).δ 3 2 rel32) = 0
    rw [Category.assoc, Iso.inv_hom_id_assoc, ShortComplex.ShortExact.comp_δ]
  let S : ShortComplex ModZ := ShortComplex.mk (reduceHom X) (boundaryHom X) hzero
  have e : ShortComplex.mk (HomologicalComplex.homologyMap (scX X).g 3)
      ((scX_shortExact X).δ 3 2 rel32) (ShortComplex.ShortExact.comp_δ _ _ _ _) ≅ S :=
    ShortComplex.isoMk (Iso.refl _) e3.symm (Iso.refl _)
      (by
        show 𝟙 _ ≫ (HomologicalComplex.homologyMap (scX X).g 3 ≫ e3.inv) =
          HomologicalComplex.homologyMap (scX X).g 3 ≫ e3.inv
        rw [Category.id_comp])
      (by
        show e3.inv ≫ (e3.hom ≫ (scX_shortExact X).δ 3 2 rel32) =
          (scX_shortExact X).δ 3 2 rel32 ≫ 𝟙 _
        rw [Iso.inv_hom_id_assoc, Category.comp_id])
  have hS : S.Exact := ShortComplex.exact_of_iso e hex
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS

private lemma exact_at_integral_proof (X : TopCat.{0}) :
    Function.Exact (boundaryHom X).hom.toAddMonoidHom
      (fun c : ((singularHomologyFunctor ModZ 2).obj ZObj).obj X => (2 : ℕ) • c) := by
  have hex := (scX_shortExact X).homology_exact₁ 3 2 rel32
  let e3 : res.obj (((singularHomologyFunctor Mod2 3).obj Z2Obj).obj X) ≅ (scX X).X₃.homology 3 :=
    homologyResIso X
  have hzero : boundaryHom X ≫ HomologicalComplex.homologyMap (scX X).f 2 = 0 := by
    show (e3.hom ≫ (scX_shortExact X).δ 3 2 rel32) ≫
        HomologicalComplex.homologyMap (scX X).f 2 = 0
    rw [Category.assoc, ShortComplex.ShortExact.δ_comp, comp_zero]
  let S : ShortComplex ModZ := ShortComplex.mk (boundaryHom X) (HomologicalComplex.homologyMap (scX X).f 2) hzero
  have e : ShortComplex.mk ((scX_shortExact X).δ 3 2 rel32)
      (HomologicalComplex.homologyMap (scX X).f 2) (ShortComplex.ShortExact.δ_comp _ _ _ _) ≅ S :=
    ShortComplex.isoMk e3.symm (Iso.refl _) (Iso.refl _)
      (by
        show e3.inv ≫ (e3.hom ≫ (scX_shortExact X).δ 3 2 rel32) =
          (scX_shortExact X).δ 3 2 rel32 ≫ 𝟙 _
        rw [Iso.inv_hom_id_assoc, Category.comp_id])
      (by
        show 𝟙 _ ≫ HomologicalComplex.homologyMap (scX X).f 2 =
          HomologicalComplex.homologyMap (scX X).f 2 ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id])
  have hS : S.Exact := ShortComplex.exact_of_iso e hex
  have hfun := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS
  intro c
  have h2 : (HomologicalComplex.homologyMap (scX X).f 2) c = (2 : ℕ) • c := by
    rw [scX_f_homology2 X]
    rfl
  dsimp only
  rw [← h2]
  exact hfun c

end BocksteinProof

open private Coefficients Coefficients.mk from
  OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  refine ⟨Coefficients.mk (fun X => (BocksteinProof.reduceHom X).hom.toAddMonoidHom)
    (fun X => (BocksteinProof.boundaryHom X).hom.toAddMonoidHom) ?_ ?_ ?_ ?_⟩
  · intro X Y f b
    exact congrArg (fun m => m b) (BocksteinProof.reduceHom_naturality f)
  · intro X Y f b
    exact congrArg (fun m => m b) (BocksteinProof.boundaryHom_naturality f)
  · intro X
    exact BocksteinProof.exact_at_mod_two_proof X
  · intro X
    exact BocksteinProof.exact_at_integral_proof X
