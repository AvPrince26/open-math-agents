import OMAStatements.S_mo_397869
import Mathlib

-- Generalization of the second Brauer-Thrall conjecture for arbitrary Artin algebras
open OMA.S_mo_397869
namespace BT
abbrev F := ZMod 2
abbrev B := TrivSqZeroExt F (F × F)
abbrev A := B × ℚ

instance : Finite B := by change Finite (F × (F × F)); infer_instance
instance : IsArtinianRing A := by infer_instance
instance : Infinite A := by infer_instance
abbrev V (n : ℕ) := Fin (n+1) → F
abbrev W (n : ℕ) := V n × V n

def sh {n : ℕ} (v : V n) : V n := fun i =>
  if h : i.val + 1 < n+1 then v ⟨i.val+1,h⟩ else 0

lemma sh_add {n : ℕ} (v w : V n) : sh (v+w) = sh v + sh w := by
  ext i
  by_cases hi : i.val + 1 < n+1 <;> simp [sh, hi]

lemma sh_smul {n : ℕ} (a : F) (v : V n) : sh (a • v) = a • sh v := by
  ext i
  by_cases hi : i.val + 1 < n+1 <;> simp [sh, hi]

@[simp] lemma sh_zero {n : ℕ} : sh (0 : V n) = 0 := by
  ext i
  simp [sh]

def act {n : ℕ} (b : B) (v : W n) : W n :=
  (b.fst • v.1 + (b.snd.1 • v.2 + b.snd.2 • sh v.2), b.fst • v.2)

set_option maxHeartbeats 2000000 in
instance (n : ℕ) : Module B (W n) where
  smul := act
  one_smul v := show act 1 v = v by simp [act]
  mul_smul a b v := show act (a*b) v = act a (act b v) by
    apply Prod.ext
    · simp [act, smul_add, add_smul, mul_smul, sh_smul, add_assoc, add_left_comm, add_comm]
      rw [smul_comm b.fst a.snd.1, smul_comm b.fst a.snd.2]
    · simp [act, mul_smul]
  smul_zero a := show act a (0 : W n) = 0 by simp [act]
  smul_add a v w := show act a (v+w) = act a v + act a w by
    apply Prod.ext <;> simp [act, sh_add, smul_add, add_assoc, add_left_comm]
  add_smul a b v := show act (a+b) v = act a v + act b v by
    apply Prod.ext <;> simp [act, add_smul, add_assoc, add_left_comm]
  zero_smul v := show act 0 v = 0 by simp [act]

instance (n : ℕ) : Module A (W n) := Module.compHom _ (RingHom.fst B ℚ)

def x : A := (TrivSqZeroExt.inr (1,0),0)
def y : A := (TrivSqZeroExt.inr (0,1),0)

@[simp] lemma x_act {n : ℕ} (v : W n) : x • v = (v.2,0) := by
  change act x.1 v = _
  simp [act,x]

@[simp] lemma y_act {n : ℕ} (v : W n) : y • v = (sh v.2,0) := by
  change act y.1 v = _
  simp [act,y]

def head (n : ℕ) : V n := fun i => if i = 0 then 1 else 0

lemma head_ne (n : ℕ) : head n ≠ 0 := by
  intro h
  have hh := congrFun h 0
  simp [head] at hh

lemma lower_stable {n : ℕ} {P Q : Submodule A (W n)} (hc : IsCompl P Q)
    {u : V n} (hu : (u,0) ∈ P) : (sh u,0) ∈ P := by
  have hh := (P.projection Q hc).map_smul x ((0,u) : W n)
  rw [x_act, Submodule.projection_apply_of_mem_left hc hu, x_act] at hh
  have he : (P.projection Q hc (0,u)).2 = u := (congrArg Prod.fst hh).symm
  have hm := P.smul_mem y (P.projection_apply_mem hc (0,u))
  rwa [y_act, he] at hm

lemma head_mem {n : ℕ} {P Q : Submodule A (W n)} (hc : IsCompl P Q) (hp : P ≠ ⊥) :
    (head n,0) ∈ P := by
  have step (k : ℕ) (v : V n) (hv : (v,0) ∈ P) (hn : v ≠ 0)
      (hb : ∀ i : Fin (n+1), k ≤ i.val → v i = 0) : (head n,0) ∈ P := by
    induction k generalizing v with
    | zero => exact (hn (funext fun i => hb i (Nat.zero_le _))).elim
    | succ k ih =>
      by_cases hs : sh v = 0
      · have hz (i : Fin (n+1)) (hi : i ≠ 0) : v i = 0 := by
          have hpos : i.val ≠ 0 := fun he => hi (Fin.ext he)
          let j : Fin (n+1) := ⟨i.val-1, by omega⟩
          have hj : j.val + 1 < n+1 := by dsimp [j]; omega
          have hj' : (⟨j.val+1,hj⟩ : Fin (n+1)) = i := by apply Fin.ext; dsimp [j]; omega
          simpa only [sh, dif_pos hj, hj', Pi.zero_apply] using congrFun hs j
        have h0 : v 0 ≠ 0 := by
          intro he
          apply hn
          funext i
          by_cases hi : i = 0
          · simpa [hi] using he
          · exact hz i hi
        have hm := P.smul_mem ((TrivSqZeroExt.inl (v 0)⁻¹,0) : A) hv
        have he : ((TrivSqZeroExt.inl (v 0)⁻¹,0) : A) • ((v,0) : W n) = (head n,0) := by
          change act (TrivSqZeroExt.inl (v 0)⁻¹) (v,0) = _
          simp only [act, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, Prod.fst_zero, Prod.snd_zero,
            smul_zero, add_zero, sh_zero]
          congr 1
          funext i
          change (v 0)⁻¹ * v i = head n i
          by_cases hi : i = 0
          · subst i; simp [head, h0]
          · simp [head, hi, hz i hi]
        rwa [he] at hm
      · apply ih (sh v) (lower_stable hc hv) hs
        intro i hi
        by_cases h : i.val+1 < n+1
        · simpa [sh, h] using hb ⟨i.val+1,h⟩ (show k+1 ≤ i.val+1 by omega)
        · simp [sh, h]
  obtain ⟨u, hu, hn⟩ := (Submodule.ne_bot_iff P).mp hp
  by_cases hs : u.2 = 0
  · apply step (n+1) u.1
    · simpa only [← hs, Prod.eta] using hu
    · intro he
      exact hn (Prod.ext he hs)
    · intro i hi; exact (Nat.not_le_of_lt i.isLt hi).elim
  · refine step (n+1) u.2 ?_ hs ?_
    · simpa only [x_act] using P.smul_mem x hu
    · intro i hi; exact (Nat.not_le_of_lt i.isLt hi).elim

lemma indec (n : ℕ) : IsIndecomposable A (W n) := by
  refine ⟨⟨⟨(head n,0), 0, fun hh => head_ne n (congrArg Prod.fst hh)⟩⟩, ?_⟩
  intro P Q hc
  by_contra! hh
  have hm : (head n,0) ∈ P ⊓ Q := ⟨head_mem hc hh.1, head_mem hc.symm hh.2⟩
  rw [hc.disjoint.eq_bot, Submodule.mem_bot] at hm
  exact head_ne n (congrArg Prod.fst hm)

lemma many : HasInfinitelyManyIndecomposables A := by
  refine ⟨W, inferInstance, inferInstance, fun _ => inferInstance, indec, ?_⟩
  intro i j hij
  refine ⟨fun e => hij ?_⟩
  have h := Fintype.card_congr e.toEquiv
  simp [W,V,F] at h
  have he := (pow_right_injective₀ (by decide : 0 < (2 : ℕ)) (by decide : (2 : ℕ) ≠ 1))
    (by simpa [← pow_add] using h : 2 ^ (i+1+(i+1)) = 2 ^ (j+1+(j+1)))
  omega

instance : Module A B := Module.compHom _ (RingHom.fst B ℚ)
def eB : A := (1,0)
def eQ : A := (0,1)

section
variable {M : Type} [AddCommGroup M] [Module A M]

lemma split (hi : IsIndecomposable A M) : (∀ m : M, eB • m = m) ∨ (∀ m : M, eQ • m = m) := by
  let f : M →ₗ[A] M := eB • LinearMap.id
  have hf (m : M) : f m = eB • m := rfl
  have hp : IsIdempotentElem f := by
    change f * f = f
    ext m
    change f (f m) = f m
    simp only [hf, ← mul_smul]
    congr 1
    simp [eB]
  rcases hi.2 f.range f.ker (LinearMap.IsIdempotentElem.isCompl hp) with hr | hk
  · right
    intro m
    have hz : f m = 0 := by
      have hm := LinearMap.mem_range_self f m
      rwa [hr, Submodule.mem_bot] at hm
    have hh : eB + eQ = 1 := by simp [eB,eQ]
    simpa [add_smul, ← hf, hz] using congrArg (fun a : A => a • m) hh
  · left
    intro m
    have hm : f m - m ∈ f.ker := by
      rw [LinearMap.mem_ker, map_sub]
      have he := LinearMap.congr_fun hp m
      change f (f m) = f m at he
      rw [he, sub_self]
    rwa [hk, Submodule.mem_bot, sub_eq_zero] at hm

abbrev qModule (h : ∀ m : M, eQ • m = m) : Module ℚ M where
  smul q m := ((0,q) : A) • m
  one_smul := h
  mul_smul a b m := by
    change ((0,a*b) : A) • m = ((0,a) : A) • (((0,b) : A) • m)
    rw [← mul_smul]; simp
  smul_zero a := smul_zero ((0,a) : A)
  smul_add a := smul_add ((0,a) : A)
  add_smul a b m := by
    change ((0,a+b) : A) • m = ((0,a) : A) • m + ((0,b) : A) • m
    rw [← add_smul]; simp
  zero_smul m := zero_smul A m

lemma qlen (hi : IsIndecomposable A M) (h : ∀ m : M, eQ • m = m) : Module.length A M = 1 := by
  letI := qModule h
  have hs (a : A) (m : M) : a.2 • m = a • m := by
    change ((0,a.2) : A) • m = _
    have he : ((0,a.2) : A) = a * eQ := by ext <;> simp [eQ]
    rw [he,mul_smul,h]
  let E : Submodule A M ≃o Submodule ℚ M := {
    toFun P := { P.toAddSubgroup with smul_mem' := fun q m hm => P.smul_mem ((0,q) : A) hm }
    invFun P := { P.toAddSubgroup with smul_mem' := fun a m hm => hs a m ▸ P.smul_mem a.2 hm }
    left_inv P := by ext; rfl
    right_inv P := by ext; rfl
    map_rel_iff' := Iff.rfl }
  apply Module.length_eq_one_iff.mpr
  apply (isSimpleModule_iff A M).mpr
  letI := hi.1
  refine { toNontrivial := inferInstance, eq_bot_or_eq_top := ?_ }
  intro P
  obtain ⟨Q,hQ⟩ := exists_isCompl (E P)
  have hc : IsCompl P (E.symm Q) := by
    apply E.isCompl_iff.mpr
    simpa using hQ
  rcases hi.2 P _ hc with hp | hq
  · exact Or.inl hp
  · right
    simpa [hq] using hc.sup_eq_top

end

def orbit {M : Type} [AddCommGroup M] [Module A M] (m : M) : B →ₗ[A] M where
  toFun b := ((b,0) : A) • m
  map_add' b c := by rw [← add_smul]; congr 1; simp
  map_smul' a b := by
    change ((a.1*b,0) : A) • m = a • (((b,0) : A) • m)
    rw [← mul_smul]
    congr 1
    exact Prod.ext rfl (by simp)

def uncons (n : ℕ) : (Fin (n+1) → B) →ₗ[A] ((Fin n → B) × B) where
  toFun u := (fun i => u i.succ, u 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma uncons_surj (n : ℕ) : Function.Surjective (uncons n) := by
  rintro ⟨v, b⟩
  let w : Fin (n+1) → B := Fin.cases b v
  refine ⟨w, ?_⟩
  change (fun i : Fin n => w i.succ, w 0) = (v,b)
  simp [w]

lemma cover (n : ℕ) (M : Type) [AddCommGroup M] [Module A M]
    (hs : ∀ m : M, eB • m = m) (hl : Module.length A M ≤ n) :
    ∃ f : (Fin n → B) →ₗ[A] M, Function.Surjective f := by
  induction n generalizing M with
  | zero =>
    haveI : Subsingleton M := Module.length_eq_zero_iff.mp (by simpa using hl)
    exact ⟨0, fun m => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    by_cases he : Subsingleton M
    · exact ⟨0, fun m => ⟨0, he.elim _ _⟩⟩
    haveI : Nontrivial M := not_subsingleton_iff_nontrivial.mp he
    have hf := isFiniteLength_iff_isNoetherian_isArtinian.mp
      (Module.length_ne_top_iff.mp (ne_of_lt (lt_of_le_of_lt hl (ENat.natCast_lt_top _))))
    letI := hf.1
    letI := hf.2
    obtain ⟨P,hP,-⟩ := (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule A M)).resolve_left bot_ne_top
    obtain ⟨m,hm⟩ : ∃ m : M, m ∉ P := by
      by_contra! hh
      exact hP.1 (Submodule.eq_top_iff'.mpr hh)
    have hle : Module.length A P ≤ ↑n := by
      apply ENat.lt_natCast_add_one_iff.mp
      simpa [Nat.cast_succ] using lt_of_lt_of_le (Submodule.length_lt hP.1) hl
    obtain ⟨f,hf⟩ := ih P (fun p => Subtype.ext (hs p)) hle
    let g := orbit m
    have htop : P ⊔ g.range = ⊤ := hP.2 _ (lt_of_le_of_ne le_sup_left (by
      intro heq
      exact hm (heq ▸ Submodule.mem_sup_right (show m ∈ g.range from ⟨1,hs m⟩))))
    refine ⟨((P.subtype.comp f).coprod g).comp (uncons n), ?_⟩
    intro w
    have hw : w ∈ P ⊔ g.range := by rw [htop]; trivial
    obtain ⟨u,hu,v,⟨b,hb⟩,hw⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a,ha⟩ := hf ⟨u,hu⟩
    obtain ⟨z,hz⟩ := uncons_surj n (a,b)
    refine ⟨z, ?_⟩
    rw [LinearMap.comp_apply, hz]
    change (f a : M) + g b = w
    rw [ha,hb]
    exact hw

lemma not_many (n : ℕ) (hn : n ≠ 1) : ¬ HasInfinitelyManyIndecomposablesOfLength A n := by
  rintro ⟨M, addM, modM, hl, hi, hiso⟩
  letI (i : ℕ) := addM i
  letI (i : ℕ) := modM i
  have hb (i : ℕ) : ∀ m : M i, eB • m = m := (split (hi i)).resolve_right (fun h => hn (by
    simpa using (hl i).symm.trans (qlen (hi i) h)))
  choose f hf using fun i => cover n (M i) (hb i) (hl i).le
  have hInj : Function.Injective (fun i => (f i).ker) := by
    intro i j h
    by_contra hne
    exact (hiso i j hne).false (((f i).quotKerEquivOfSurjective (hf i)).symm.trans
      ((Submodule.quotEquivOfEq _ _ h).trans ((f j).quotKerEquivOfSurjective (hf j))))
  exact Finite.false (Finite.of_injective _ hInj)

end BT

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397869.main) := by
  intro h
  have hi := h BT.A BT.A BT.many
  apply hi
  apply (Set.finite_singleton (1 : ℕ)).subset
  intro n hn
  by_contra hc
  exact BT.not_many n (fun he => hc (Set.mem_singleton_iff.mpr he)) hn
