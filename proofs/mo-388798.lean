import OMAStatements.S_mo_388798
import Mathlib

namespace OMA.Work
open OMA.S_mo_388798
open scoped BigOperators
variable {k : Type} [CommRing k] {A : KAlg k} {G : FinGraph}

def vpath (i : Fin G.V) : QuiverPath G → k
  | .nil j => if j = i then 1 else 0
  | .cons _ _ => 0

def val (i : Fin G.V) : PrePathExpr k G → k
  | .zero => 0
  | .one => 1
  | .basis p => vpath i p
  | .add x y => val i x + val i y
  | .neg x => -val i x
  | .mul x y => val i x * val i y
  | .smul c x => c * val i x

lemma valSum (i : Fin G.V) (n : Nat) (f : Fin n → PrePathExpr k G) : val i (finSumExpr n f) = ∑ j, val i (f j) := by
  induction n with
  | zero => simp [finSumExpr, val]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [finSumExpr, val, ih]
    rfl

lemma valRel (i : Fin G.V) {x y : PrePathExpr k G} (h : PreprojRel k G x y) : val i x = val i y := by
  induction h <;> simp_all [val, add_assoc, add_comm, mul_assoc, mul_add, add_mul, mul_left_comm]
  case invalid_path p h => cases p <;> simp_all [vpath, pathValid]
  case mul_path_match p q hp hq h =>
    cases p <;> cases q <;> simp_all [vpath, pathConcat, pathSrc, pathTgt]
  case mul_path_mismatch p q h =>
    cases p <;> cases q <;> simp_all [vpath, pathSrc, pathTgt]
    grind
  case one_eq_sum => simp [valSum, val, vpath, eq_comm]
  case preproj_rel v =>
    rw [preprojRelExpr, valSum]
    apply Finset.sum_eq_zero
    intro e he
    split <;> split <;> simp [val, vpath]

def vertexAug (i : Fin G.V) : Augmentation k (preprojAlg k G) where
  eps := Quot.lift (val i) (fun _ _ => valRel i)
  map_zero := rfl
  map_one := rfl
  map_add := by intro x y; induction x using Quot.ind; induction y using Quot.ind; rfl
  map_mul := by intro x y; induction x using Quot.ind; induction y using Quot.ind; rfl
  map_smul := by intro c x; induction x using Quot.ind; rfl

abbrev grp (M : RightMod k A) : AddCommGroup M.carrier := by
  letI : Zero M.carrier := ⟨M.zero⟩
  letI : Add M.carrier := ⟨M.add⟩
  letI : Neg M.carrier := ⟨M.neg⟩
  exact
    { add := M.add
      zero := M.zero
      neg := M.neg
      add_assoc := M.add_assoc
      zero_add := M.zero_add
      add_zero := M.add_zero
      add_comm := M.add_comm
      neg_add_cancel := fun x => (M.add_comm _ _).trans (M.add_neg_cancel x)
      nsmul := nsmulRec
      zsmul := zsmulRec }

@[local simp] lemma mapZ {M N : RightMod k A} (f : RightModHom M N) : f.toFun M.zero = N.zero := by
  letI := grp N
  have h := f.map_add M.zero M.zero
  rw [M.zero_add] at h
  exact add_left_cancel (show f.toFun M.zero + 0 = f.toFun M.zero + f.toFun M.zero from (add_zero _).trans h) |>.symm

@[local simp] lemma mapN {M N : RightMod k A} (f : RightModHom M N) (x : M.carrier) : f.toFun (M.neg x) = N.neg (f.toFun x) := by
  letI := grp N
  apply add_left_cancel (a := f.toFun x)
  change N.add (f.toFun x) (f.toFun (M.neg x)) = N.add (f.toFun x) (N.neg (f.toFun x))
  rw [← f.map_add, M.add_neg_cancel, mapZ, N.add_neg_cancel]

lemma hom_ext {M N : RightMod k A} {f g : RightModHom M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

def regInv (M : RightMod k A) (b : M.carrier) : RightModHom (regRightMod A) M where
  toFun r := M.act b r
  map_add := M.add_act b
  map_smul := fun c x => M.act_smul_right c b x
  map_act := M.act_mul b

def alphaTo (M : RightMod k A) : RightModHom (homFromReg A M) M where
  toFun h := h.toFun A.one
  map_add := by intros; rfl
  map_smul := by intros; rfl
  map_act := by
    intro x r
    change x.toFun (A.mul r A.one) = _
    rw [A.mul_one]
    have h := x.map_act A.one r
    change x.toFun (A.mul A.one r) = _ at h
    rwa [A.one_mul] at h

def alphaInv (M : RightMod k A) : RightModHom M (homFromReg A M) where
  toFun := regInv M
  map_add := by intro x y; apply hom_ext; intro r; exact M.act_add x y r
  map_smul := by intro c x; apply hom_ext; intro r; exact M.act_smul_left c x r
  map_act := by intro x r; apply hom_ext; intro s; exact (M.act_mul x r s).symm

def alpha (F : CochainComplex k A) : CochainIso (homRegComplex A F) F where
  toMap := ⟨fun n => alphaTo (F.obj n), by intros; rfl⟩
  invMap := ⟨fun n => alphaInv (F.obj n), by intro n x; apply hom_ext; intro r; exact ((F.d n).map_act x r).symm⟩
  left_inv := by
    intro n f; apply hom_ext; intro r
    exact (f.map_act A.one r).symm.trans (congrArg f.toFun (A.one_mul r))
  right_inv := by intro n x; exact (F.obj n).act_one x

variable (aug : Augmentation k A)

def psiInv (M : RightMod k A) : RightModHom (homFromSimple aug M) (tensorSimpleMod aug M) where
  toFun x := Quot.mk _ (PreTensor.pure x 1)
  map_add := by intro x y; exact Quot.sound (TensorRel.pure_add_left x y 1)
  map_smul := by
    intro c x
    change Quot.mk (TensorRel aug M) (.pure ((homFromSimple aug M).smul c x) 1) = Quot.mk _ (.pure x (c * 1))
    exact Quot.sound (TensorRel.pure_smul c x 1)
  map_act := by
    intro x r
    change Quot.mk (TensorRel aug M) (.pure ((homFromSimple aug M).act x r) 1) = Quot.mk _ (preTensorAct aug r (.pure x 1))
    have h : (homFromSimple aug M).act x r = (homFromSimple aug M).smul (aug.eps r) x := by
      apply hom_ext
      intro d
      exact x.map_smul (aug.eps r) d
    rw [h]
    simpa only [preTensorAct, one_mul, mul_one] using Quot.sound (TensorRel.pure_smul (aug.eps r) x 1)

def smCollapse (M : RightMod k A) : PreTensor k (homFromSimple aug M).carrier → (homFromSimple aug M).carrier
  | .zero => (homFromSimple aug M).zero
  | .pure h c => (homFromSimple aug M).smul c h
  | .add x y => (homFromSimple aug M).add (smCollapse M x) (smCollapse M y)
  | .neg x => (homFromSimple aug M).neg (smCollapse M x)

lemma collapseRel (M : RightMod k A) (x y : PreTensor k (homFromSimple aug M).carrier) (h : TensorRel aug M x y) : smCollapse aug M x = smCollapse aug M y := by
  induction h <;> simp_all [smCollapse, RightMod.add_assoc, RightMod.zero_add, RightMod.add_zero, RightMod.add_neg_cancel, RightMod.smul_add, RightMod.add_smul, ← RightMod.mul_smul, mul_comm]
  apply RightMod.add_comm

def collapse (M : RightMod k A) : (tensorSimpleMod aug M).carrier → (homFromSimple aug M).carrier := Quot.lift (smCollapse aug M) (collapseRel aug M)

lemma collInv (M : RightMod k A) (x : (homFromSimple aug M).carrier) : collapse aug M ((psiInv aug M).toFun x) = x := (homFromSimple aug M).one_smul x

lemma invColl (M : RightMod k A) (q : (tensorSimpleMod aug M).carrier) : (psiInv aug M).toFun (collapse aug M q) = q := by
  refine Quot.ind (β := fun q => (psiInv aug M).toFun (collapse aug M q) = q) ?_ q
  intro p
  induction p with
  | zero => exact mapZ (psiInv aug M)
  | pure x c =>
    change Quot.mk (TensorRel aug M) (.pure ((homFromSimple aug M).smul c x) 1) = Quot.mk _ (.pure x c)
    exact (Quot.sound (TensorRel.pure_smul c x 1)).trans (by rw [mul_one])
  | add x y hx hy =>
    change (psiInv aug M).toFun ((homFromSimple aug M).add (collapse aug M (Quot.mk _ x)) (collapse aug M (Quot.mk _ y))) = _
    rw [(psiInv aug M).map_add, hx, hy]
    rfl
  | neg x hx =>
    change (psiInv aug M).toFun ((homFromSimple aug M).neg (collapse aug M (Quot.mk _ x))) = _
    rw [mapN, hx]
    rfl

def psiTo (M : RightMod k A) : RightModHom (tensorSimpleMod aug M) (homFromSimple aug M) where
  toFun := collapse aug M
  map_add := by intro x y; apply Function.LeftInverse.injective (collInv aug M); rw [invColl, (psiInv aug M).map_add, invColl, invColl]
  map_smul := by intro c x; apply Function.LeftInverse.injective (collInv aug M); rw [invColl, (psiInv aug M).map_smul, invColl]
  map_act := by intro x r; apply Function.LeftInverse.injective (collInv aug M); rw [invColl, (psiInv aug M).map_act, invColl]

def psi (F : CochainComplex k A) : CochainIso (tensorSimpleComplex aug F) (homSimpleComplex aug F) := by
  have comm (n : Int) (x : (homSimpleComplex aug F |>.obj n).carrier) :
      (psiInv aug (F.obj (n+1))).toFun (((homSimpleComplex aug F).d n).toFun x) =
      ((tensorSimpleComplex aug F).d n).toFun ((psiInv aug (F.obj n)).toFun x) := by rfl
  refine ⟨⟨fun n => psiTo aug (F.obj n), ?_⟩, ⟨fun n => psiInv aug (F.obj n), comm⟩, fun n => invColl aug (F.obj n), fun n => collInv aug (F.obj n)⟩
  intro n q
  apply Function.LeftInverse.injective (collInv aug (F.obj (n+1)))
  exact (invColl aug _ _).trans ((congrArg ((tensorSimpleComplex aug F).d n).toFun (invColl aug _ q).symm).trans (comm n _).symm)

lemma compat (F : CochainComplex k A) (n : Int) (q : (tensorSimpleMod aug (F.obj n)).carrier) :
    ((alpha F).toMap.f n).toFun (((epsPullComplexMap aug F).f n).toFun (((psi aug F).toMap.f n).toFun q)) = ((evalComplexMap aug F).f n).toFun q := by
  obtain ⟨x, rfl⟩ := Function.RightInverse.surjective (invColl aug (F.obj n)) q
  exact (congrArg (fun h : (homFromSimple aug (F.obj n)).carrier => h.toFun (aug.eps A.one)) (collInv aug _ x)).trans
    (congrArg (fun c : k => x.toFun c) aug.map_one)

variable {C D C' D' E : CochainComplex k A}

def coneHom (f : CochainMap C D) (f' : CochainMap C' D') (u : CochainMap C C') (v : CochainMap D D')
    (sq : ∀ n x, (v.f n).toFun ((f.f n).toFun x) = (f'.f n).toFun ((u.f n).toFun x)) : CochainMap (mappingCone f) (mappingCone f') where
  f := fun n =>
    { toFun := fun p => ((u.f (n+1)).toFun p.1, (v.f n).toFun p.2)
      map_add := by intros; exact Prod.ext ((u.f _).map_add _ _) ((v.f _).map_add _ _)
      map_smul := by intros; exact Prod.ext ((u.f _).map_smul _ _) ((v.f _).map_smul _ _)
      map_act := by intros; exact Prod.ext ((u.f _).map_act _ _) ((v.f _).map_act _ _) }
  comm := by
    intro n p
    apply Prod.ext
    · change (u.f (n+1+1)).toFun ((C.obj (n+1+1)).neg ((C.d (n+1)).toFun p.1)) =
        (C'.obj (n+1+1)).neg ((C'.d (n+1)).toFun ((u.f (n+1)).toFun p.1))
      rw [mapN, u.comm]
    · change (v.f (n+1)).toFun ((D.obj (n+1)).add ((f.f (n+1)).toFun p.1) ((D.d n).toFun p.2)) =
        (D'.obj (n+1)).add ((f'.f (n+1)).toFun ((u.f (n+1)).toFun p.1)) ((D'.d n).toFun ((v.f n).toFun p.2))
      rw [(v.f _).map_add, sq, v.comm]

def coneIso (f : CochainMap C D) (f' : CochainMap C' D') (u : CochainIso C C') (v : CochainIso D D')
    (sq : ∀ n x, (v.toMap.f n).toFun ((f.f n).toFun x) = (f'.f n).toFun ((u.toMap.f n).toFun x)) : CochainIso (mappingCone f) (mappingCone f') where
  toMap := coneHom f f' u.toMap v.toMap sq
  invMap := coneHom f' f u.invMap v.invMap (by
    intro n x
    apply Function.LeftInverse.injective (v.left_inv n)
    rw [v.right_inv, sq, u.right_inv])
  left_inv := by intro n x; exact Prod.ext (u.left_inv _ _) (v.left_inv _ _)
  right_inv := by intro n x; exact Prod.ext (u.right_inv _ _) (v.right_inv _ _)

def gamma (F : CochainComplex k A) : CochainIso (sphericalTwist aug F) (mappingCone (epsPullComplexMap aug F)) :=
  coneIso (evalComplexMap aug F) (epsPullComplexMap aug F) (psi aug F)
    ⟨(alpha F).invMap, (alpha F).toMap, (alpha F).right_inv, (alpha F).left_inv⟩ (by
    intro n x
    exact (congrArg ((alpha F).invMap.f n).toFun (compat aug F n x).symm).trans ((alpha F).left_inv n _))

def coneOut (f : CochainMap C D) (g : CochainMap D E) (hg : ∀ n a, (g.f n).toFun ((f.f n).toFun a) = (E.obj n).zero) : CochainMap (mappingCone f) E where
  f := fun n =>
    { toFun := fun p => (g.f n).toFun p.2
      map_add := by intros; exact (g.f _).map_add _ _
      map_smul := by intros; exact (g.f _).map_smul _ _
      map_act := by intros; exact (g.f _).map_act _ _ }
  comm := by
    intro n p
    change (g.f (n+1)).toFun ((D.obj (n+1)).add ((f.f (n+1)).toFun p.1) ((D.d n).toFun p.2)) =
      (E.d n).toFun ((g.f n).toFun p.2)
    rw [(g.f _).map_add, hg, RightMod.zero_add, g.comm]

lemma imCast (a b : Int) (h : a = b) (u : (C.obj (b+1)).carrier) :
    (∃ z : (C.obj a).carrier, u = cast (congrArg (fun e => (C.obj (e+1)).carrier) h) ((C.d a).toFun z)) ↔
    (∃ z : (C.obj b).carrier, u = (C.d b).toFun z) := by subst a; rfl

lemma relAdd (m : Int) (x y : Cocycle C (m+1)) : CohomRel C (m+1) x y ↔ ∃ w : (C.obj m).carrier,
    x.val = (C.obj (m+1)).add y.val ((C.d m).toFun w) := by
  refine (imCast (m+1-1) m (by omega) _).trans ?_
  letI := grp (C.obj (m+1))
  change (∃ w : (C.obj m).carrier, x.val - y.val = (C.d m).toFun w) ↔ (∃ w : (C.obj m).carrier, x.val = y.val + (C.d m).toFun w)
  simp only [sub_eq_iff_eq_add']

lemma cohEquiv (m : Int) : Equivalence (CohomRel C (m+1)) := by
  constructor
  · intro x; apply (relAdd m x x).2
    exact ⟨(C.obj m).zero, by rw [mapZ, RightMod.add_zero]⟩
  · intro x y h
    obtain ⟨w, hw⟩ := (relAdd m x y).1 h
    refine (relAdd m y x).2 ⟨(C.obj m).neg w, ?_⟩
    rw [mapN, hw]
    letI := grp (C.obj (m+1))
    change y.val = (y.val + (C.d m).toFun w) + -(C.d m).toFun w
    abel
  · intro x y z h1 h2
    obtain ⟨a, ha⟩ := (relAdd m x y).1 h1
    obtain ⟨b, hb⟩ := (relAdd m y z).1 h2
    refine (relAdd m x z).2 ⟨(C.obj m).add a b, ?_⟩
    rw [(C.d m).map_add, ha, hb]
    letI := grp (C.obj (m+1))
    change (z.val + (C.d m).toFun b) + (C.d m).toFun a = z.val + ((C.d m).toFun a + (C.d m).toFun b)
    abel

abbrev mkC (m : Int) (x : Cocycle C m) : Cohomology C m := Quot.mk _ x
lemma cohEq (m : Int) (x y : Cocycle C (m+1)) : mkC (m+1) x = mkC (m+1) y ↔ ∃ w : (C.obj m).carrier,
    x.val = (C.obj (m+1)).add y.val ((C.d m).toFun w) := by
  let s : Setoid (Cocycle C (m+1)) := ⟨_, cohEquiv m⟩
  exact ⟨fun h => (relAdd m x y).1 (@Quotient.exact _ s _ _ h), fun h => Quot.sound ((relAdd m x y).2 h)⟩

def zc (n : Int) : Cocycle C n := ⟨(C.obj n).zero, mapZ (C.d n)⟩
def mc (f : CochainMap C D) (n : Int) (x : Cocycle C n) : Cocycle D n :=
  ⟨(f.f n).toFun x.val, by rw [← f.comm, x.property, mapZ]⟩

lemma cohomExact (f : CochainMap C D) (n : Int) :
    (∀ x : Cohomology D n, cohomologyMap (coneIn2 f) n x = cohomZero (mappingCone f) n ↔
      ∃ y : Cohomology C n, cohomologyMap f n y = x) ∧
    (∀ z : Cohomology (mappingCone f) n, cohomologyMap (conePr1 f) n z = cohomZero (shiftComplex C) n ↔
      ∃ x : Cohomology D n, cohomologyMap (coneIn2 f) n x = z) := by
  obtain ⟨m, rfl⟩ : ∃ m : Int, m+1=n := ⟨n-1, by omega⟩
  constructor
  · intro x
    obtain ⟨x, rfl⟩ := Quot.exists_rep x
    constructor
    · intro h
      obtain ⟨w, hw⟩ := (cohEq m (mc (coneIn2 f) _ x) (zc _)).1 h
      change (C.obj (m+1)).carrier × (D.obj m).carrier at w
      change ((C.obj (m+1+1)).zero, x.val) =
        ((C.obj (m+1+1)).add (C.obj (m+1+1)).zero ((C.obj (m+1+1)).neg ((C.d (m+1)).toFun w.1)),
         (D.obj (m+1)).add (D.obj (m+1)).zero ((D.obj (m+1)).add ((f.f (m+1)).toFun w.1) ((D.d m).toFun w.2))) at hw
      simp only [RightMod.zero_add, Prod.mk.injEq] at hw
      have hc : (C.d (m+1)).toFun w.1 = (C.obj (m+1+1)).zero := by
        letI := grp (C.obj (m+1+1))
        exact neg_eq_zero.mp hw.1.symm
      refine ⟨mkC _ ⟨w.1, hc⟩, (cohEq m (mc f _ ⟨w.1, hc⟩) x).2 ⟨(D.obj m).neg w.2, ?_⟩⟩
      change (f.f (m+1)).toFun w.1 = (D.obj (m+1)).add x.val ((D.d m).toFun ((D.obj m).neg w.2))
      rw [mapN, hw.2]
      letI := grp (D.obj (m+1))
      change (f.f (m+1)).toFun w.1 = ((f.f (m+1)).toFun w.1 + (D.d m).toFun w.2) + -(D.d m).toFun w.2
      abel
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := Quot.exists_rep y
      obtain ⟨w, hw⟩ := (cohEq m (mc f _ y) x).1 hy
      refine (cohEq m (mc (coneIn2 f) _ x) (zc _)).2 ⟨(y.val, (D.obj m).neg w), ?_⟩
      change ((C.obj (m+1+1)).zero, x.val) =
        ((C.obj (m+1+1)).add (C.obj (m+1+1)).zero ((C.obj (m+1+1)).neg ((C.d (m+1)).toFun y.val)),
         (D.obj (m+1)).add (D.obj (m+1)).zero ((D.obj (m+1)).add ((f.f (m+1)).toFun y.val) ((D.d m).toFun ((D.obj m).neg w))))
      change (f.f (m+1)).toFun y.val = _ at hw
      simp only [RightMod.zero_add, Prod.mk.injEq, y.property, mapN, hw]
      constructor
      · letI := grp (C.obj (m+1+1))
        exact neg_zero.symm
      · letI := grp (D.obj (m+1))
        change x.val = (x.val + (D.d m).toFun w) + -(D.d m).toFun w
        abel
  · intro z
    obtain ⟨z, rfl⟩ := Quot.exists_rep z
    constructor
    · intro h
      obtain ⟨w, hw⟩ := (cohEq m (mc (conePr1 f) _ z) (zc _)).1 h
      change (C.obj (m+1)).carrier at w
      change z.val.1 = (C.obj (m+1+1)).add (C.obj (m+1+1)).zero ((C.obj (m+1+1)).neg ((C.d (m+1)).toFun w)) at hw
      rw [RightMod.zero_add] at hw
      let x := (D.obj (m+1)).add z.val.2 ((D.obj (m+1)).neg ((f.f (m+1)).toFun w))
      have hz := congrArg Prod.snd z.property
      change (D.obj (m+1+1)).add ((f.f (m+1+1)).toFun z.val.1) ((D.d (m+1)).toFun z.val.2) = (D.obj (m+1+1)).zero at hz
      rw [hw, mapN, f.comm] at hz
      have hx : (D.d (m+1)).toFun x = (D.obj (m+1+1)).zero := by
        dsimp [x]
        rw [(D.d (m+1)).map_add, mapN, RightMod.add_comm]
        exact hz
      refine ⟨mkC _ ⟨x,hx⟩, (cohEq m (mc (coneIn2 f) _ ⟨x,hx⟩) z).2 ⟨((C.obj (m+1)).neg w, (D.obj m).zero), ?_⟩⟩
      change ((C.obj (m+1+1)).zero, x) =
        ((C.obj (m+1+1)).add z.val.1 ((C.obj (m+1+1)).neg ((C.d (m+1)).toFun ((C.obj (m+1)).neg w))),
         (D.obj (m+1)).add z.val.2 ((D.obj (m+1)).add ((f.f (m+1)).toFun ((C.obj (m+1)).neg w)) ((D.d m).toFun (D.obj m).zero)))
      simp only [hw, Prod.mk.injEq, mapN, mapZ, RightMod.add_zero]
      exact ⟨(RightMod.add_neg_cancel _ _).symm, rfl⟩
    · rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := Quot.exists_rep x
      obtain ⟨w, hw⟩ := (cohEq m z (mc (coneIn2 f) _ x)).1 hx.symm
      exact (cohEq m (mc (conePr1 f) _ z) (zc _)).2 ⟨w.1, congrArg Prod.fst hw⟩

lemma compCyc (f : CochainMap C D) (n : Int) (x : Cocycle (mappingCone f) n) :
    (f.f (n+1)).toFun x.val.1 = (D.obj (n+1)).neg ((D.d n).toFun x.val.2) := by
  have h := congrArg Prod.snd x.property
  letI := grp (D.obj (n+1))
  exact eq_neg_of_add_eq_zero_left h

lemma coneQI (f : CochainMap C D) (g : CochainMap D E) (hg : ∀ n a, (g.f n).toFun ((f.f n).toFun a) = (E.obj n).zero)
    (fi : ∀ n, Function.Injective (f.f n).toFun) (gs : ∀ n, Function.Surjective (g.f n).toFun)
    (ex : ∀ n b, (g.f n).toFun b = (E.obj n).zero → ∃ a, (f.f n).toFun a = b) : IsQuasiIso (coneOut f g hg) := by
  intro n
  obtain ⟨m, rfl⟩ : ∃ m : Int, m+1=n := ⟨n-1, by omega⟩
  let n := m+1
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := Quot.exists_rep x
    obtain ⟨y, rfl⟩ := Quot.exists_rep y
    obtain ⟨w, hw⟩ := (cohEq m (mc (coneOut f g hg) _ x) (mc (coneOut f g hg) _ y)).1 h
    obtain ⟨v, hv⟩ := gs m w
    change (g.f n).toFun x.val.2 = (E.obj n).add ((g.f n).toFun y.val.2) ((E.d m).toFun w) at hw
    let b := (D.obj n).add y.val.2 ((D.d m).toFun v)
    let db := (D.obj n).add x.val.2 ((D.obj n).neg b)
    have hb : (g.f n).toFun db = (E.obj n).zero := by
      change (g.f (m+1)).toFun ((D.obj (m+1)).add x.val.2 ((D.obj (m+1)).neg ((D.obj (m+1)).add y.val.2 ((D.d m).toFun v)))) = _
      rw [(g.f _).map_add, mapN, (g.f _).map_add, g.comm, hv, ← hw]
      exact RightMod.add_neg_cancel _ _
    obtain ⟨a, ha⟩ := ex n db hb
    have h₂ : x.val.2 = (D.obj n).add b ((f.f n).toFun a) := by
      rw [ha]
      letI := grp (D.obj n)
      change x.val.2 = b + (x.val.2 + -b)
      abel
    have h₁ : x.val.1 = (C.obj (n+1)).add y.val.1 ((C.obj (n+1)).neg ((C.d n).toFun a)) := by
      apply fi (n+1)
      rw [(f.f _).map_add, mapN, f.comm, ha, compCyc, compCyc]
      dsimp only [db, b]
      rw [(D.d n).map_add, mapN, (D.d n).map_add]
      have hsq : (D.d n).toFun ((D.d m).toFun v) = (D.obj (n+1)).zero := D.d_sq m v
      rw [hsq, RightMod.add_zero]
      letI := grp (D.obj (n+1))
      change -(D.d n).toFun x.val.2 = -(D.d n).toFun y.val.2 + -((D.d n).toFun x.val.2 + -(D.d n).toFun y.val.2)
      abel
    refine (cohEq m x y).2 ⟨(a,v), Prod.ext h₁ ?_⟩
    change x.val.2 = (D.obj n).add y.val.2 ((D.obj n).add ((f.f n).toFun a) ((D.d m).toFun v))
    rw [h₂]
    letI := grp (D.obj n)
    change (y.val.2 + (D.d m).toFun v) + (f.f n).toFun a = y.val.2 + ((f.f n).toFun a + (D.d m).toFun v)
    abel
  · intro z
    obtain ⟨z, rfl⟩ := Quot.exists_rep z
    obtain ⟨b, hb⟩ := gs n z.val
    have hd : (g.f (n+1)).toFun ((D.d n).toFun b) = (E.obj (n+1)).zero := by
      rw [g.comm, hb]
      exact z.property
    obtain ⟨a, ha⟩ := ex (n+1) _ hd
    have hda : (C.d (n+1)).toFun a = (C.obj (n+1+1)).zero := by
      apply fi (n+1+1)
      rw [f.comm, ha, D.d_sq, mapZ]
    have hp : ((mappingCone f).d n).toFun ((C.obj (n+1)).neg a,b) = ((mappingCone f).obj (n+1)).zero := by
      change ((C.obj (n+1+1)).neg ((C.d (n+1)).toFun ((C.obj (n+1)).neg a)),
        (D.obj (n+1)).add ((f.f (n+1)).toFun ((C.obj (n+1)).neg a)) ((D.d n).toFun b)) = ((C.obj (n+1+1)).zero, (D.obj (n+1)).zero)
      rw [mapN, hda, mapN, ha]
      apply Prod.ext
      · letI := grp (C.obj (n+1+1))
        change -(-(0 : (C.obj (n+1+1)).carrier)) = 0
        simp
      · exact (RightMod.add_comm _ _ _).trans (RightMod.add_neg_cancel _ _)
    refine ⟨mkC _ ⟨_,hp⟩, ?_⟩
    exact congrArg (mkC _) (Subtype.ext hb)

def restrictHom (M : RightMod k A) : RightModHom M (homFromIdeal aug M) where
  toFun x := (iotaPullHom aug M).toFun ((alphaInv M).toFun x)
  map_add := by intro x y; rw [(alphaInv M).map_add, (iotaPullHom aug M).map_add]
  map_smul := by intro c x; rw [(alphaInv M).map_smul, (iotaPullHom aug M).map_smul]
  map_act := by intro x r; rw [(alphaInv M).map_act, (iotaPullHom aug M).map_act]

def restrictC (F : CochainComplex k A) : CochainMap F (homIdealComplex aug F) where
  f n := restrictHom aug (F.obj n)
  comm := by
    intro n x; apply hom_ext; intro r
    exact ((F.d n).map_act x r.val).symm

lemma regInj (M : RightMod k A) (h : IsInjectiveMod M) : Function.Surjective (restrictHom aug M).toFun := by
  let j : RightModHom (idealRightMod aug) (regRightMod A) :=
    { toFun := Subtype.val
      map_add := by intros; rfl
      map_smul := by intros; rfl
      map_act := by intros; rfl }
  have hj : Function.Injective j.toFun := fun _ _ e => Subtype.ext e
  intro p
  obtain ⟨x,hx⟩ := h _ _ j hj p
  refine ⟨x.toFun A.one, hom_ext (fun r => ?_)⟩
  change M.act (x.toFun A.one) r.val = p.toFun r
  have hh := x.map_act A.one r.val
  change x.toFun (A.mul A.one r.val) = _ at hh
  rw [A.one_mul] at hh
  exact hh.symm.trans (hx r)

lemma simpleAtOne {M : RightMod k A} (x : (homFromSimple aug M).carrier) (c : k) : x.toFun c = M.smul c (x.toFun (1 : k)) := by
  have h := x.map_smul c (1 : k)
  change x.toFun (c * 1 : k) = _ at h
  rwa [mul_one] at h

lemma simpleKer {M : RightMod k A} (x : (homFromSimple aug M).carrier) :
    (restrictHom aug M).toFun (x.toFun (1 : k)) = (homFromIdeal aug M).zero := by
  apply hom_ext
  intro r
  change M.act (x.toFun (1 : k)) r.val = M.zero
  have h := x.map_act (1 : k) r.val
  change x.toFun ((1 : k) * aug.eps r.val) = _ at h
  have hr : aug.eps r.val = 0 := r.property
  have hz : (1 : k) * aug.eps r.val = 0 := by rw [hr, mul_zero]
  exact h.symm.trans ((congrArg (fun c : k => x.toFun c) hz).trans (mapZ x))

lemma epsNeg (r : A.carrier) : aug.eps (A.neg r) = -aug.eps r := by
  have h := aug.map_add r (A.neg r)
  rw [A.add_neg_cancel, aug.map_zero] at h
  apply add_left_cancel (a := aug.eps r)
  rw [← h, add_neg_cancel]

lemma simpleLift {M : RightMod k A} (b : M.carrier) (h : (restrictHom aug M).toFun b = (homFromIdeal aug M).zero) :
    ∃ x : (homFromSimple aug M).carrier, x.toFun (1 : k) = b := by
  have actFormula (r : A.carrier) : M.act b r = M.smul (aug.eps r) b := by
    let t := A.smul (aug.eps r) A.one
    let r' : (idealRightMod aug).carrier := ⟨A.add r (A.neg t), by
      rw [aug.map_add, epsNeg]
      dsimp [t]
      rw [aug.map_smul, aug.map_one, mul_one, add_neg_cancel]⟩
    have hz := congrArg (fun x : (homFromIdeal aug M).carrier => x.toFun r') h
    change M.act b r'.val = M.zero at hz
    have hr : A.add r'.val t = r := by
      change A.add (A.add r (A.neg t)) t = r
      rw [A.add_assoc, A.add_comm (A.neg t), A.add_neg_cancel, A.add_zero]
    calc
      M.act b r = M.act b (A.add r'.val t) := congrArg _ hr.symm
      _ = M.smul (aug.eps r) b := by rw [M.add_act, hz, M.zero_add]; dsimp [t]; rw [M.act_smul_right, M.act_one]
  refine ⟨{ toFun := fun c => M.smul c b, map_add := ?_, map_smul := ?_, map_act := ?_ }, M.one_smul b⟩
  · intro c d; exact M.add_smul c d b
  · intro c d; exact M.mul_smul c d b
  · intro c r
    change k at c
    change M.smul (c * aug.eps r) b = M.act (M.smul c b) r
    rw [M.act_smul_left, actFormula, M.mul_smul]

lemma evalInj (M : RightMod k A) : Function.Injective (evalHom aug M).toFun := by
  intro p q h
  obtain ⟨x, rfl⟩ := Function.RightInverse.surjective (invColl aug M) p
  obtain ⟨y, rfl⟩ := Function.RightInverse.surjective (invColl aug M) q
  apply congrArg (psiInv aug M).toFun
  apply hom_ext
  intro c
  exact (simpleAtOne aug x c).trans ((congrArg (M.smul c) h).trans (simpleAtOne aug y c).symm)

lemma evalKer (M : RightMod k A) (q : (tensorSimpleMod aug M).carrier) :
    (restrictHom aug M).toFun ((evalHom aug M).toFun q) = (homFromIdeal aug M).zero := by
  obtain ⟨x, rfl⟩ := Function.RightInverse.surjective (invColl aug M) q
  exact simpleKer aug x

def theta (F : CochainComplex k A) : CochainMap (sphericalTwist aug F) (homIdealComplex aug F) :=
  coneOut (evalComplexMap aug F) (restrictC aug F) (fun n => evalKer aug (F.obj n))

lemma thetaQI (F : CochainComplex k A) (hinj : ∀ n : Int, IsInjectiveMod (F.obj n)) : IsQuasiIso (theta aug F) := by
  apply coneQI _ _ _ (fun n => evalInj aug (F.obj n)) (fun n => regInj aug _ (hinj n))
  intro n b h
  obtain ⟨x, hx⟩ := simpleLift aug b h
  exact ⟨(psiInv aug (F.obj n)).toFun x, hx⟩

lemma thetaNat {F H : CochainComplex k A} (g : CochainMap F H) (n : Int) (p : ((sphericalTwist aug F).obj n).carrier) :
    ((theta aug H).f n).toFun (((sphericalTwistMap aug g).f n).toFun p) =
    ((homIdealComplexMap aug g).f n).toFun (((theta aug F).f n).toFun p) := by
  apply hom_ext
  intro r
  exact ((g.f n).map_act p.2 r.val).symm

end OMA.Work

open OMA.S_mo_388798 OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_388798.main := by
  intro k hk
  constructor
  · intro A aug
    refine ⟨psi aug, alpha, gamma aug, theta aug, compat aug, ?_, ?_, ?_, ?_⟩
    · intro F n b
      exact Prod.ext (mapZ (psiTo aug (F.obj (n+1)))) rfl
    · intro F h
      exact ⟨thetaQI aug F h, fun _ _ => rfl⟩
    · intro F H
      exact thetaNat aug
    · intro F
      exact cohomExact (evalComplexMap aug F)
  · intro G i
    refine ⟨vertexAug i, ?_, ?_, ?_⟩
    · change (if i = i then (1 : k) else 0) = 1
      simp
    · intro j hj
      change (if j = i then (1 : k) else 0) = 0
      simp [hj]
    · intros; rfl
