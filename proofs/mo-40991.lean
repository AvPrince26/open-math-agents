import OMAStatements.S_mo_40991
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic

-- Problem: Quotients of residually finite groups by amenable normal subgroups
-- Upstream: formal-conjectures statements/mo-40991.lean:0 (declaration OMA.S_mo_40991.main)
-- Credit: the owner of the agent is credited as the solver

namespace OMA.CoverObstruction
open OMA.S_mo_40991
open Equiv

abbrev F := FreeGroup Bool
abbrev A := Set (ℕ → ℕ)
abbrev G := Perm (A × (ℤ × F))

def fiber {α β : Type} [DecidableEq α] (i : α) : Perm β →* Perm (α × β) where
  toFun p := {
    toFun := fun z => (z.1, if z.1 = i then p z.2 else z.2)
    invFun := fun z => (z.1, if z.1 = i then p.symm z.2 else z.2)
    left_inv := by rintro ⟨a,b⟩; by_cases h : a = i <;> simp [h]
    right_inv := by rintro ⟨a,b⟩; by_cases h : a = i <;> simp [h] }
  map_one' := by ext ⟨a,b⟩ : 1; simp
  map_mul' p q := by
    ext ⟨a,b⟩ : 1
    by_cases h : a = i <;> simp [Equiv.Perm.mul_apply, h]

@[simp] lemma fiber_apply {α β : Type} [DecidableEq α] (i : α) (p : Perm β) (z : α × β) :
    fiber i p z = (z.1, if z.1 = i then p z.2 else z.2) := rfl

lemma fiber_comm {α β : Type} [DecidableEq α] {i j : α} (h : i ≠ j) (p q : Perm β) :
    Commute (fiber i p) (fiber j q) := by
  show fiber i p * fiber j q = fiber j q * fiber i p
  ext ⟨a,b⟩ : 1
  by_cases hi : a = i <;> by_cases hj : a = j <;>
    simp_all [Equiv.Perm.mul_apply, Ne.symm h]

lemma fiber_conj {α β : Type} [DecidableEq α] (i : α) (p : Perm β) (s : Perm α) :
    fiber (s i) p * prodCongr s (Equiv.refl β) = prodCongr s (Equiv.refl β) * fiber i p := by
  ext ⟨a,b⟩ : 1
  simp [Equiv.Perm.mul_apply, s.injective.eq_iff]

-- Two fibers have the same image for any fixed permutation. Distinct fibers commute.
lemma fiber_image_comm [DecidableEq A] {Q : Type} [Group Q] (e : Q → ℕ → ℕ)
    (he : Function.Injective e) (f : G →* Q) (i : A) (p q : Perm (ℤ × F)) :
    Commute (f (fiber i p)) (f (fiber i q)) := by
  have hn := Function.cantor_injective (fun j : A => e (f (fiber j p)))
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨j,k,hjk,hne⟩ := hn
  have hc : Commute (f (fiber j p)) (f (fiber j q)) := by
    rw [show f (fiber j p) = f (fiber k p) from he hjk]
    exact (fiber_comm hne.symm p q).map f
  let s : Perm A := swap j i
  have hs : s j = i := swap_apply_left j i
  let c := f (prodCongr s (Equiv.refl (ℤ × F)))
  have hf (r : Perm (ℤ × F)) :
      f (fiber i r) = c * f (fiber j r) * c⁻¹ := by
    apply eq_mul_inv_of_mul_eq
    simpa [hs, c] using congrArg f (fiber_conj j r s)
  rw [hf p, hf q]
  show (c * f (fiber j p) * c⁻¹) * (c * f (fiber j q) * c⁻¹) = _
  calc
    _ = c * (f (fiber j p) * f (fiber j q)) * c⁻¹ := by group
    _ = c * (f (fiber j q) * f (fiber j p)) * c⁻¹ := by rw [hc.eq]
    _ = _ := by group

def leftRegular : F →* Perm F where
  toFun := Equiv.mulLeft
  map_one' := by ext x : 1; simp
  map_mul' a b := by ext x : 1; simp [Equiv.Perm.mul_apply]

@[simp] lemma leftRegular_apply (a x : F) : leftRegular a x = a * x := rfl

def step (g : F) : Perm (ℤ × F) where
  toFun z := (z.1, if 0 ≤ z.1 then g * z.2 else z.2)
  invFun z := (z.1, if 0 ≤ z.1 then g⁻¹ * z.2 else z.2)
  left_inv := by rintro ⟨n,x⟩; by_cases h : 0 ≤ n <;> simp [h]
  right_inv := by rintro ⟨n,x⟩; by_cases h : 0 ≤ n <;> simp [h]

def shift : Perm (ℤ × F) := prodCongr (Equiv.addRight 1) (Equiv.refl F)

lemma step_shift (g : F) : step g * shift = fiber (0 : ℤ) (leftRegular g) * (shift * step g) := by
  ext ⟨n,x⟩ : 1
  change (n+1, if 0 ≤ n+1 then g*x else x) =
    (n+1, if n+1 = 0 then g*(if 0 ≤ n then g*x else x) else (if 0 ≤ n then g*x else x))
  by_cases h : n+1 = 0
  · have hn : ¬0 ≤ n := by omega
    simp [h, hn]
  · by_cases hn : 0 ≤ n
    · have hn' : 0 ≤ n+1 := by omega
      simp [h, hn, hn']
    · have hn' : ¬0 ≤ n+1 := by omega
      simp [h, hn, hn']

def freeCopy [DecidableEq A] : F →* G := (fiber (∅ : A)).comp ((fiber (0 : ℤ)).comp leftRegular)

lemma freeCopy_inj [DecidableEq A] : Function.Injective freeCopy := by
  intro x y h
  have ht := congrArg (fun p : G => (p (∅,0,1)).2.2) h
  simpa [freeCopy] using ht

lemma kills_freeCopy [DecidableEq A] {Q : Type} [Group Q] (e : Q → ℕ → ℕ)
    (he : Function.Injective e) (f : G →* Q) (x : F) : f (freeCopy x) = 1 := by
  have h := congrArg (fun p : Perm (ℤ × F) => f (fiber (∅ : A) p)) (step_shift x)
  simp only [map_mul] at h
  have hc := (fiber_image_comm e he f ∅ (step x) shift).eq
  rw [hc] at h
  exact mul_right_cancel (h.symm.trans (one_mul _).symm)

lemma countable_sep {H : Type} [Group H] (h : IsResiduallyFinite H)
    (l : F →* H) (hl : Function.Injective l) :
    ∃ (P : Type) (_ : Group P) (d : H →* P) (e : P → ℕ → ℕ),
      Function.Injective e ∧ Function.Injective (d.comp l) := by
  classical
  let I := {w : F // w ≠ 1}
  have hh (w : I) : ∃ N : Subgroup H, N.Normal ∧ Finite (H ⧸ N) ∧ l w.val ∉ N := by
    apply h
    intro hw
    exact w.prop (hl (hw.trans l.map_one.symm))
  choose M hM hfin hnot using hh
  let (w : I) : (M w).Normal := hM w
  let P := (w : I) → H ⧸ M w
  let d : H →* P := {
    toFun := fun x w => QuotientGroup.mk' (M w) x
    map_one' := by funext w; exact map_one _
    map_mul' := by intro x y; funext w; exact map_mul _ _ _ }
  let (w : I) : Finite (H ⧸ M w) := hfin w
  have : Countable F := FreeGroup.toWord_injective.countable
  obtain ⟨idx, hidx⟩ := Countable.exists_injective_nat I
  choose code hcode using (fun w : I => Countable.exists_injective_nat (H ⧸ M w))
  let e : P → ℕ → ℕ := fun x => Function.extend idx (fun w => code w (x w)) (fun _ => 0)
  refine ⟨P, inferInstance, d, e, ?_, ?_⟩
  · intro x y hxy
    funext w
    apply hcode w
    have hh := congrFun hxy (idx w)
    simpa [e, hidx.extend_apply] using hh
  · apply (injective_iff_map_eq_one' (d.comp l)).mpr
    intro w
    refine ⟨?_, ?_⟩
    · intro hw
      by_contra hw'
      let i : I := ⟨w,hw'⟩
      have hm : QuotientGroup.mk' (M i) (l w) = 1 := congrFun hw i
      exact hnot i ((QuotientGroup.eq_one_iff _).mp hm)
    · rintro rfl
      exact map_one _

lemma kernel_copies {T H : Type} [Group T] [Group H]
    (p : H →* T) (hp : Function.Surjective p) (j : F →* T) (hj : Function.Injective j)
    (kill : ∀ {Q : Type} [Group Q] (e : Q → ℕ → ℕ),
      Function.Injective e → ∀ f : T →* Q, ∀ w, f (j w) = 1)
    (h : IsResiduallyFinite H) : ∃ k : F →* p.ker, Function.Injective k := by
  classical
  choose s hs using fun b : Bool => hp (j (FreeGroup.of b))
  let l := FreeGroup.lift s
  have hl : p.comp l = j := by
    apply FreeGroup.ext_hom
    intro b
    simpa [l] using hs b
  have hli : Function.Injective l := by
    intro x y hxy
    apply hj
    simpa only [← hl, MonoidHom.comp_apply] using congrArg p hxy
  obtain ⟨P, hP, d, e, he, hdl⟩ := countable_sep h l hli
  let K := d.ker.map p
  have : K.Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ g
    obtain ⟨y,rfl⟩ := hp g
    have hx' : d x = 1 := hx
    exact ⟨y*x*y⁻¹, by change d (y*x*y⁻¹) = 1; simp [hx'], by simp⟩
  let q := QuotientGroup.mk' K
  have hq : Function.Surjective (q.comp p) := (QuotientGroup.mk'_surjective K).comp hp
  choose t ht using hq
  let u : T ⧸ K → ℕ → ℕ := fun z => e (d (t z))
  have hui : Function.Injective u := by
    intro x y hxy
    have h1 : d (t x) = d (t y) := he hxy
    have hm : t x * (t y)⁻¹ ∈ d.ker := by
      change d (t x * (t y)⁻¹) = 1
      simp [h1]
    have hm' : p (t x) * (p (t y))⁻¹ ∈ K := by
      simpa using (show p (t x * (t y)⁻¹) ∈ K from ⟨_,hm,rfl⟩)
    have eq1 : q (p (t x) * (p (t y))⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hm'
    rw [map_mul, map_inv] at eq1
    exact (ht x).symm.trans ((mul_inv_eq_one.mp eq1).trans (ht y))
  have hb (b : Bool) : ∃ v : d.ker, p v.val = j (FreeGroup.of b) := by
    have hm : j (FreeGroup.of b) ∈ K := (QuotientGroup.eq_one_iff _).mp (kill u hui q _)
    obtain ⟨v,hv,hpv⟩ := hm
    exact ⟨⟨v,hv⟩,hpv⟩
  choose v hv using hb
  let n (b : Bool) : p.ker := ⟨(v b).val⁻¹ * s b, by
    change p (_⁻¹ * _) = 1
    rw [map_mul, map_inv, hv, hs, inv_mul_cancel]⟩
  let k := FreeGroup.lift n
  have hdk : (d.comp p.ker.subtype).comp k = d.comp l := by
    apply FreeGroup.ext_hom
    intro b
    simp only [MonoidHom.comp_apply, k, l, FreeGroup.lift_apply_of]
    change d ((v b).val⁻¹ * s b) = _
    have hm : d (v b).val = 1 := (v b).prop
    simp [hm]
  refine ⟨k, ?_⟩
  intro x y hxy
  apply hdl
  rw [← hdk]
  exact congrArg (d.comp p.ker.subtype) hxy

open FreeGroup (of mk toWord toWord_mk mk_toWord isReduced_toWord)

def starts (a b : Bool) : Set F := {w | w.toWord.head? = some (a,b)}

lemma split_word (a : Bool) :
    (fun w : F => of a * w) '' (starts a false)ᶜ = starts a true := by
  ext w
  constructor
  · rintro ⟨v,hv,rfl⟩
    have h : v.toWord.head? ≠ some (a,false) := hv
    have hred : FreeGroup.IsReduced ((a,true) :: v.toWord) := by
      have ht : FreeGroup.IsReduced v.toWord := isReduced_toWord
      cases hvw : v.toWord with
      | nil => simp [FreeGroup.IsReduced]
      | cons hd tl =>
        apply List.isChain_cons_cons.mpr
        refine ⟨?_, hvw ▸ ht⟩
        intro he
        obtain ⟨d,b⟩ := hd
        change a = d at he
        subst d
        cases b <;> simp_all
    change (mk [(a,true)] * v).toWord.head? = some (a,true)
    conv_lhs => rw [← mk_toWord (x := v)]
    change (mk ((a,true) :: v.toWord)).toWord.head? = _
    rw [toWord_mk, hred.reduce_eq]
    rfl
  · intro hw
    have h : w.toWord.head? = some (a,true) := hw
    obtain ⟨l,hl⟩ : ∃ l, w.toWord = (a,true) :: l := by
      cases hword : w.toWord with
      | nil => simp [hword] at h
      | cons c l => simp [hword] at h; exact ⟨l, by simp [h]⟩
    have hred : FreeGroup.IsReduced ((a,true) :: l) := hl ▸ isReduced_toWord
    have hredl : FreeGroup.IsReduced l := by
      cases l with
      | nil => simp
      | cons c l => exact (List.isChain_cons_cons.mp hred).2
    refine ⟨mk l, ?_, ?_⟩
    · change (mk l).toWord.head? ≠ some (a,false)
      rw [toWord_mk, hredl.reduce_eq]
      cases l with
      | nil => simp
      | cons c l =>
        intro hc
        have hc' : c = (a,false) := Option.some.inj hc
        subst c
        simpa using (List.isChain_cons_cons.mp hred).1
    · change mk [(a,true)] * mk l = w
      rw [← mk_toWord (x := w), hl]
      rfl

lemma notAmenable : ¬ IsAmenable F := by
  rintro ⟨μ,hpos,hun,hadd,hinv⟩
  have compl (S : Set F) : μ S + μ Sᶜ = 1 := by
    rw [← hadd S Sᶜ (Set.disjoint_left.mpr (fun _ h hc => hc h)), Set.union_compl_self, hun]
  have hpair (a : Bool) : μ (starts a false ∪ starts a true) = 1 := by
    have hv := hinv (of a) (starts a false)ᶜ
    rw [split_word] at hv
    have hd : Disjoint (starts a false) (starts a true) := by
      apply Set.disjoint_left.mpr
      intro w hf ht
      change w.toWord.head? = some (a,false) at hf
      change w.toWord.head? = some (a,true) at ht
      simp [hf] at ht
    rw [hadd _ _ hd, hv]
    exact compl _
  let U := starts false false ∪ starts false true
  let V := starts true false ∪ starts true true
  have hd : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro w ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp only [starts, Set.mem_ofPred_eq] at ha hb <;> simp [ha] at hb
  have hc := hadd U V hd
  have ha : μ U = 1 := hpair false
  have hb : μ V = 1 := hpair true
  linarith [compl (U ∪ V), hpos (U ∪ V)ᶜ]

-- A transversal for right cosets gives an equivariant projection onto the subgroup.
lemma inherited {S T : Type} [Group S] [Group T] (f : S →* T)
    (hf : Function.Injective f) (h : IsAmenable T) : IsAmenable S := by
  classical
  let R := QuotientGroup.rightRel f.range
  let q : T → Quotient R := Quotient.mk R
  have hq : Function.Surjective q := Quotient.mk_surjective
  choose s hs using hq
  have hrep (x : T) : ∃ a : S, f a = x * (s (q x))⁻¹ := by
    have hh : (QuotientGroup.rightRel f.range) (s (q x)) x := Quotient.exact (hs (q x))
    exact QuotientGroup.rightRel_apply.mp hh
  choose r hr using hrep
  have hqr (a : S) (x : T) : q (f a * x) = q x := by
    symm
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    exact ⟨a, by simp⟩
  have hact (a : S) (x : T) : r (f a * x) = a * r x := by
    apply hf
    rw [hr, map_mul, hr, hqr, mul_assoc]
  obtain ⟨μ, hp, hu, hd, hi⟩ := h
  refine ⟨fun u => μ (r ⁻¹' u), fun u => hp _, by simpa using hu, ?_, ?_⟩
  · intro u v huv
    exact hd _ _ (huv.preimage r)
  · intro a u
    have he : r ⁻¹' ((fun x => a * x) '' u) = (fun x => f a * x) '' (r ⁻¹' u) := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        have hh := hact a⁻¹ x
        rw [map_inv, ← hyx, inv_mul_cancel_left] at hh
        refine ⟨(f a)⁻¹ * x, ?_, by simp⟩
        change r ((f a)⁻¹ * x) ∈ u
        rwa [hh]
      · rintro ⟨y,hy,rfl⟩
        exact ⟨r y, hy, (hact a y).symm⟩
    change μ (r ⁻¹' ((fun x => a * x) '' u)) = μ (r ⁻¹' u)
    rw [he, hi]

end OMA.CoverObstruction

open OMA.CoverObstruction in
theorem OMA.solution : type_of% @OMA.S_mo_40991.main := by
  classical
  refine ⟨G, inferInstance, ?_⟩
  rintro ⟨H, hH, N, hN, hrf, ha, ⟨iso⟩⟩
  let p := iso.toMonoidHom.comp (QuotientGroup.mk' N)
  have hp : Function.Surjective p := iso.surjective.comp (QuotientGroup.mk'_surjective N)
  have hn : p.ker = N := by
    ext x
    change (iso (QuotientGroup.mk' N x) = 1) ↔ x ∈ N
    rw [← iso.map_one, iso.injective.eq_iff]
    exact QuotientGroup.eq_one_iff _
  obtain ⟨k,hk⟩ := kernel_copies p hp freeCopy freeCopy_inj (fun e he f w => kills_freeCopy e he f w) hrf
  have hap : OMA.S_mo_40991.IsAmenable p.ker := by rw [hn]; exact ha
  exact notAmenable (inherited k hk hap)