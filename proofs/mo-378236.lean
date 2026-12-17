import OMAStatements.S_mo_378236
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes

open Equiv Equiv.Perm
open scoped BigOperators
namespace Count378

section
variable {A B X : Type}
def Long (p : Perm A) : Prop := ∀ x y, p.SameCycle x y

def Stable (p : Perm A) (S : A → Prop) : Prop := ∀ x, S (p x) ↔ S x

lemma same_iff_stable (p : Perm A) (x y : A) :
    p.SameCycle x y ↔ ∀ S, Stable p S → S x → S y := by
  constructor
  · rintro ⟨i, hi⟩ S h hx
    have hn (q : Perm A) (hq : Stable q S) (k : ℕ) (z : A) : S ((q ^ k) z) ↔ S z := by
      induction k with
      | zero => simp
      | succ k ih => simpa [pow_succ', mul_apply] using (hq ((q ^ k) z)).trans ih
    have hi' : Stable p⁻¹ S := fun z => by simpa using (h (p⁻¹ z)).symm
    rw [← hi]
    cases i with
    | ofNat k => exact (hn p h k x).2 hx
    | negSucc k =>
      rw [zpow_negSucc, ← inv_pow]
      exact (hn p⁻¹ hi' (k+1) x).2 hx
  · intro h
    exact h (p.SameCycle x) (fun z => ⟨fun hz => (sameCycle_apply_left.mp hz.symm).symm,
      fun hz => hz.apply_right⟩) (SameCycle.refl p x)

lemma same_congr (e : A ≃ B) (p : Perm A) (x y : A) :
    (e.permCongr p).SameCycle (e x) (e y) ↔ p.SameCycle x y := by
  have hh (i : ℤ) : (e.permCongr p) ^ i = e.permCongr (p ^ i) := by
    have he : ∀ i : ℕ, (e.permCongr p) ^ i = e.permCongr (p ^ i) := by
      intro i
      induction i with
      | zero => simp [show (1 : Perm A) = Equiv.refl A from rfl, show (1 : Perm B) = Equiv.refl B from rfl]
      | succ i ih => simp only [pow_succ, permCongr_mul, ih]
    have hi (q : Perm A) : (e.permCongr q)⁻¹ = e.permCongr (q⁻¹) := by
      apply Equiv.ext; intro x; rfl
    cases i with
    | ofNat i => exact he i
    | negSucc i => simp only [zpow_negSucc, he,hi]
  simp [SameCycle, hh, permCongr_apply]

lemma long_congr (e : A ≃ B) (p : Perm A) : Long (e.permCongr p) ↔ Long p := by
  constructor
  · intro h x y; exact (same_congr e p x y).1 (h _ _)
  · intro h x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    exact (same_congr e p x y).2 (h _ _)

lemma sameLong (p : Perm A) (h : Long p) (x : A) (hx : p x = x) : Subsingleton A := by
  refine ⟨fun a b => ?_⟩
  have hh (z : A) : x = z := by
    obtain ⟨k, hk⟩ := h x z
    simpa [zpow_apply_eq_self_of_apply_eq_self hx] using hk
  exact (hh a).symm.trans (hh b)

lemma permCongr_comp (e : A ≃ B) (f : B ≃ X) (p : Perm A) :
    (e.trans f).permCongr p = f.permCongr (e.permCongr p) := by
  apply Equiv.ext; intro x; simp [permCongr_apply]

lemma permCongr_inv (e : A ≃ B) (p : Perm A) : e.symm.permCongr (e.permCongr p) = p := by
  apply Equiv.ext; intro x; simp [permCongr_apply]

lemma long_swap (p q : Perm A) : Long (p*q) ↔ Long (q*p) := by
  have h : p.permCongr (q*p) = p*q := by apply Equiv.ext; intro x; simp [mul_apply]
  rw [← h, long_congr]

abbrev Matches (p : Perm A) (q : Perm B) := {e : A ≃ B // Long (e.permCongr p * q)}

def matchSwap (p : Perm A) (q : Perm B) : Matches p q ≃ Matches q p where
  toFun e := ⟨e.val.symm, by
    have h := (long_congr e.val.symm _).2 e.property
    rw [permCongr_mul, permCongr_inv] at h
    exact (long_swap _ _).1 h⟩
  invFun e := ⟨e.val.symm, by
    have h := (long_congr e.val.symm _).2 e.property
    rw [permCongr_mul, permCongr_inv] at h
    exact (long_swap _ _).1 h⟩
  left_inv _ := rfl
  right_inv _ := rfl

def opt (p : Perm A) : Perm (Option A) := p.optionCongr
@[simp] lemma opt_some (p : Perm A) (x : A) : opt p (some x) = some (p x) := rfl
@[simp] lemma opt_none (p : Perm A) : opt p none = none := rfl
@[simp] lemma opt_mul (p q : Perm A) : opt (p*q) = opt p * opt q := by
  apply Equiv.ext
  rintro (x | x) <;> rfl

variable [DecidableEq A]
def ins (p : Perm A) (a : A) : Perm (Option A) := Equiv.swap none (some a) * opt p
@[simp] lemma ins_none (p : Perm A) (a : A) : ins p a none = some a := by simp [ins, mul_apply]
lemma ins_some (p : Perm A) (a x : A) : ins p a (some x) = if p x = a then none else some (p x) := by
  by_cases h : p x = a <;> simp [ins, mul_apply, h, swap_apply_of_ne_of_ne]
lemma ins_moved (p : Perm A) (a x : A) : ins p a (some x) = some x ↔ p x = x ∧ x ≠ a := by
  by_cases h : p x = a <;> simp [ins_some, h] <;> aesop

lemma stable_ins (p : Perm A) (a : A) (S : Option A → Prop) :
    Stable (ins p a) S ↔ (S none ↔ S (some a)) ∧ Stable p (S ∘ some) := by
  constructor
  · intro h
    have he : S none ↔ S (some a) := by simpa using (h none).symm
    refine ⟨he, fun x => ?_⟩
    have hx := h (some x)
    by_cases hxa : p x = a <;> simpa [ins_some, hxa, he] using hx
  · rintro ⟨he,h⟩ (_ | x)
    · simpa using he.symm
    · by_cases hxa : p x = a <;> simpa [ins_some, hxa, he] using h x

lemma same_ins_some (p : Perm A) (a x y : A) : (ins p a).SameCycle (some x) (some y) ↔ p.SameCycle x y := by
  simp only [same_iff_stable, stable_ins]
  constructor
  · intro h S hs hx
    exact h (fun o => o.elim (S a) S) ⟨Iff.rfl, hs⟩ hx
  · intro h S hs hx; exact h _ hs.2 hx

lemma long_ins (p : Perm A) (a : A) : Long (ins p a) ↔ Long p := by
  constructor
  · intro h x y; exact (same_ins_some p a x y).1 (h _ _)
  · intro h x y
    have hc : (ins p a).SameCycle none (some a) := by
      simpa using (SameCycle.refl (ins p a) none).apply_right
    cases x <;> cases y
    · exact SameCycle.refl _ _
    · exact hc.trans ((same_ins_some p a _ _).2 (h _ _))
    · exact ((same_ins_some p a _ _).2 (h _ _)).trans hc.symm
    · exact (same_ins_some p a _ _).2 (h _ _)

lemma opt_exists (p : Perm (Option A)) (h : p none = none) : p = opt (removeNone p) := by
  have he := (decomposeOption.symm_apply_apply p).symm
  rw [decomposeOption_apply, h, decomposeOption_symm_apply] at he
  simpa only [opt, swap_self, show Equiv.refl (Option A) = (1 : Perm (Option A)) from rfl, one_mul] using he

lemma ins_exists (p : Perm (Option A)) (a : A) (h : p none = some a) : p = ins (removeNone p) a := by
  simpa [decomposeOption_apply, decomposeOption_symm_apply, ins, opt, h] using
    (decomposeOption.symm_apply_apply p).symm

lemma option_equiv (e : Option A ≃ Option B) (h : e none = none) : ∃ f : A ≃ B, e = f.optionCongr := by
  refine ⟨Equiv.removeNone e, ?_⟩
  apply Equiv.ext
  rintro (_ | x)
  · exact h
  · have he : ∃ y, e (some x) = some y := by
      cases hx : e (some x) with
      | none => exact False.elim (Option.some_ne_none _ (e.injective (hx.trans h.symm)))
      | some y => exact ⟨y,rfl⟩
    exact (Equiv.removeNoneAux_some e he).symm

variable [DecidableEq B]
lemma lift_mul_ins (p : Perm A) (q : Perm B) (e : A ≃ B) (b : B) :
    (e.optionCongr.permCongr (opt p) * ins q b) = ins (e.permCongr p * q) ((e.permCongr p) b) := by
  have hs (y : B) : e.optionCongr.symm (some y) = some (e.symm y) := rfl
  apply Equiv.ext
  rintro (_ | x)
  · simp [mul_apply, permCongr_apply, hs, opt]
  · by_cases h : q x = b <;> simp [mul_apply, permCongr_apply, ins_some, h, hs, opt]

abbrev Less (x : A) := {a : A // a ≠ x}
def del (p : Perm A) (x : A) : Perm (Less x) := removeNone ((optionSubtypeNe x).symm.permCongr p)

variable [Fintype A] [Fintype B]
abbrev parts (p : Perm A) := p.partition.parts

lemma card_less (x : A) : Fintype.card (Less x) + 1 = Fintype.card A := by
  simpa using Fintype.card_congr (optionSubtypeNe x)

lemma leaf_card (p : Perm A) (q : Perm B) (x : A) (hx : p x = x) (hn : 1 < Fintype.card B) :
    Nat.card (Matches p q) = ∑ y ∈ q.support, Nat.card (Matches (del p x) (del q y)) := by
  classical
  have admissible (t : Matches p q) : t.val x ∈ q.support := by
    by_contra! h
    have hq : q (t.val x) = t.val x := not_not.mp (fun hq => h (mem_support.mpr hq))
    have hp : (t.val.permCongr p * q) (t.val x) = t.val x := by
      simp [mul_apply, permCongr_apply, hx, hq]
    have := Fintype.card_le_one_iff_subsingleton.mpr (sameLong _ t.property _ hp)
    omega
  let f : Matches p q → ↥q.support := fun t => ⟨t.val x,admissible t⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, ← Finset.sum_attach q.support, Finset.attach_eq_univ]
  apply Finset.sum_congr rfl
  intro y hy
  have hnq : (optionSubtypeNe y.val).symm.permCongr q none ≠ none := by
    rw [permCongr_apply, Equiv.symm_symm, optionSubtypeNe_none]
    intro he
    have ht : (optionSubtypeNe y.val).symm y.val = none :=
      ((optionSubtypeNe y.val).symm_apply_apply none) ▸
        congrArg (optionSubtypeNe y.val).symm (optionSubtypeNe_none y.val).symm
    exact (mem_support.mp y.property) ((optionSubtypeNe y.val).symm.injective (he.trans ht.symm))
  obtain ⟨a, ha⟩ : ∃ a, (optionSubtypeNe y.val).symm.permCongr q none = some a := by
    cases h : (optionSubtypeNe y.val).symm.permCongr q none with
    | none => exact (hnq h).elim
    | some a => exact ⟨a,rfl⟩
  have rp : (optionSubtypeNe x).symm.permCongr p = opt (del p x) := opt_exists _ (by simp [permCongr_apply, hx])
  have rq : (optionSubtypeNe y.val).symm.permCongr q = ins (del q y.val) a := ins_exists _ _ ha
  let tmap (e : Less x ≃ Less y.val) : A ≃ B := ((optionSubtypeNe x).symm.trans e.optionCongr).trans (optionSubtypeNe y.val)
  have long_tmap (e : Less x ≃ Less y.val) :
      Long ((tmap e).permCongr p * q) ↔ Long (e.permCongr (del p x) * del q y.val) := by
    rw [← long_congr (optionSubtypeNe y.val).symm, permCongr_mul, ← permCongr_comp, rq]
    have h : (tmap e).trans (optionSubtypeNe y.val).symm = (optionSubtypeNe x).symm.trans e.optionCongr := by
      apply Equiv.ext; intro z; simp only [tmap, trans_apply, symm_apply_apply]
    rw [h, permCongr_comp, rp, lift_mul_ins, long_ins]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun e => ⟨⟨tmap e.val,(long_tmap e.val).2 e.property⟩, Subtype.ext (by simp [f,tmap])⟩) ⟨?_,?_⟩
  · intro u v h
    apply Subtype.ext
    apply Equiv.ext
    intro z
    have hh := congrArg (fun t : {t // f t = y} => t.val.val ((optionSubtypeNe x) (some z))) h
    change (tmap u.val) ((optionSubtypeNe x) (some z)) = (tmap v.val) ((optionSubtypeNe x) (some z)) at hh
    simp only [tmap, trans_apply, symm_apply_apply] at hh
    exact Option.some.inj ((optionSubtypeNe y.val).injective hh)
  · rintro ⟨⟨t,ht⟩, ht'⟩
    let t' := ((optionSubtypeNe x).trans t).trans (optionSubtypeNe y.val).symm
    have hyx : t x = y.val := congrArg Subtype.val ht'
    obtain ⟨e, he⟩ := option_equiv t' (by simp [t', hyx])
    have h : tmap e = t := by
      unfold tmap; rw [← he]; apply Equiv.ext; intro z; simp only [t', trans_apply, apply_symm_apply]
    refine ⟨⟨e, (long_tmap _).1 ?_⟩, Subtype.ext (Subtype.ext h)⟩
    rwa [h]

lemma type_congr (e : A ≃ B) (p : Perm A) : (e.permCongr p).cycleType = p.cycleType := by
  let f : A ≃ {x : B // True} := e.trans (Equiv.subtypeUnivEquiv (fun _ : B => trivial)).symm
  have hh : p.extendDomain f = e.permCongr p := by
    apply Equiv.ext; intro x; simp [Equiv.Perm.extendDomain, f, Equiv.permCongr_apply]
  rw [← hh, cycleType_extendDomain]

lemma parts_congr (e : A ≃ B) (p : Perm A) : parts (e.permCongr p) = parts p := by
  change (e.permCongr p).partition.parts = p.partition.parts
  simp only [parts_partition, ← sum_cycleType, type_congr, Fintype.card_congr e]

lemma cycle_congr (e : A ≃ B) (p : Perm A) (x : A) :
    (e.permCongr p).cycleOf (e x) = e.permCongr (p.cycleOf x) := by
  classical
  apply Equiv.ext
  intro y
  obtain ⟨y,rfl⟩ := e.surjective y
  by_cases h : p.SameCycle x y <;> simp [cycleOf_apply, same_congr, h, permCongr_apply]

lemma opt_type (p : Perm A) : (opt p).cycleType = p.cycleType := by
  let f : A ≃ {x : Option A // x.isSome} :=
    { toFun := fun x => ⟨some x, rfl⟩
      invFun := fun x => x.val.get x.property
      left_inv := fun _ => rfl
      right_inv := fun ⟨x,h⟩ => by cases x <;> simp_all }
  have hh : p.extendDomain f = opt p := by
    apply Equiv.ext
    rintro (x | x) <;> simp [Equiv.Perm.extendDomain, f]
  rw [← hh, cycleType_extendDomain]

lemma ins_support (c : Perm A) (a : A) (ha : c a ≠ a) :
    (ins c a).support = insert none (c.support.map ⟨some, Option.some_injective _⟩) := by
  ext (x | x)
  · simp [mem_support]
  · simp only [mem_support, Finset.mem_insert, reduceCtorEq, Finset.mem_map,
      Function.Embedding.coeFn_mk, Option.some.injEq, false_or, exists_eq_right]
    change ¬ (ins c a) (some x) = some x ↔ ¬ c x = x
    rw [ins_moved]
    by_cases h : x = a <;> simp_all

lemma ins_cycle (p : Perm A) (a : A) (hc : p.IsCycle) (ha : p a ≠ a) : (ins p a).IsCycle := by
  refine ⟨none, by simp, ?_⟩
  rintro (_ | x) hx
  · exact SameCycle.refl _ _
  · have h : p x ≠ x := by
      intro he
      apply hx; rw [ins_moved]; exact ⟨he, fun h => ha (h ▸ he)⟩
    exact ((SameCycle.refl (ins p a) none).apply_right.trans (by simpa using (same_ins_some p a a x).2 (hc.sameCycle ha h)))

lemma ins_disjoint (c t : Perm A) (a : A) (hd : c.Disjoint t) (ht : t a = a) :
    (ins c a).Disjoint (opt t) := by
  intro x
  cases x with
  | none => exact Or.inr rfl
  | some x =>
    rcases hd x with h | h
    · by_cases he : x = a
      · exact Or.inr (by simp [he, ht])
      · exact Or.inl ((ins_moved c a x).2 ⟨h, he⟩)
    · exact Or.inr (by simp [h])

lemma ins_mul (c t : Perm A) (a : A) : ins (c*t) a = ins c a * opt t := by simp [ins, mul_assoc]

lemma cycleOf_ins (q : Perm A) (a : A) :
    (ins q a).cycleOf none = ins (q.cycleOf a) a := by
  classical
  apply Equiv.ext
  rintro (_ | x)
  · simp
  · have hh : (ins q a).SameCycle none (some x) ↔ q.SameCycle a x := by
      have h := (sameCycle_apply_left (f := ins q a) (x := none) (y := some x)).symm
      rw [ins_none] at h
      exact h.trans (same_ins_some q a a x)
    by_cases h : q.SameCycle a x
    · simp [cycleOf_apply, hh, h, ins_some]
    · have hn : x ≠ a := fun he => h (he ▸ SameCycle.refl q a)
      simp [cycleOf_apply, hh, h, ins_some, hn]

lemma parts_ins (p : Perm A) (a : A) :
    ∃ (k : ℕ) (l : Multiset ℕ), 0 < k ∧
      ((ins p a).cycleOf none).support.card = k+1 ∧
      parts p = k ::ₘ l ∧ parts (ins p a) = (k+1) ::ₘ l := by
  classical
  have he {U : Type} [Fintype U] [DecidableEq U] (q : Perm U) : parts q = q.cycleType + Multiset.replicate (Fintype.card U - q.cycleType.sum) 1 := by
    change q.partition.parts = _; rw [parts_partition, sum_cycleType]
  by_cases h : p a = a
  · have hcy : p.cycleOf a = 1 := (cycleOf_eq_one_iff p).2 h
    have hine : ins (1 : Perm A) a = Equiv.swap none (some a) := by simp [ins, opt]
    have hd := ins_disjoint 1 p a (fun _ => Or.inl rfl) h
    have hs : (Equiv.swap (none : Option A) (some a)).IsSwap := ⟨none, some a, by simp, rfl⟩
    have h1 : (ins p a).cycleType = 2 ::ₘ p.cycleType := by
      simpa [hine, opt_type, isSwap_iff_cycleType.mp hs] using
        (show (ins (1 * p) a).cycleType = (ins 1 a).cycleType + (opt p).cycleType by
          rw [ins_mul]; exact Equiv.Perm.Disjoint.cycleType_mul hd)
    have hlt : p.cycleType.sum < Fintype.card A := by
      rw [sum_cycleType, ← Finset.card_univ (α := A)]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun he => by simpa [mem_support, h] using (show a ∈ p.support by rw [he]; simp)⟩)
    refine ⟨1, p.cycleType + Multiset.replicate (Fintype.card A - (p.cycleType.sum+1)) 1, by decide, ?_, ?_, ?_⟩
    · rw [cycleOf_ins, hcy, hine, card_support_swap (by simp : (none : Option A) ≠ some a)]
    · rw [he, show Fintype.card A - p.cycleType.sum = (Fintype.card A - (p.cycleType.sum+1)) + 1 by omega,
        Multiset.replicate_succ, Multiset.add_cons]
    · rw [he, Fintype.card_option, h1, Multiset.sum_cons, Multiset.cons_add]
      congr 3 <;> omega
  · let c := p.cycleOf a
    let t := p * c⁻¹
    have hh : c a = p a := by simp [c]
    have ha : c a ≠ a := hh ▸ h
    have hc := isCycle_cycleOf p h
    have hct : c.Disjoint t := (disjoint_mul_inv_of_mem_cycleFactorsFinset ((cycleOf_mem_cycleFactorsFinset_iff).2 (mem_support.mpr h))).symm
    have hta : t a = a := (hct a).resolve_left ha
    have hp : p = c * t := by
      rw [show c * t = t * c from (Equiv.Perm.Disjoint.commute hct).eq]; simp [t, mul_assoc]
    have hp' : p.cycleType = c.support.card ::ₘ t.cycleType := by
      rw [hp, Equiv.Perm.Disjoint.cycleType_mul hct, hc.cycleType]; rfl
    have hcount : (ins c a).support.card = c.support.card + 1 := by
      rw [ins_support _ _ ha, Finset.card_insert_of_notMem (by simp), Finset.card_map]
    have hq : (ins p a).cycleType = (c.support.card + 1) ::ₘ t.cycleType := by
      rw [hp, ins_mul, Equiv.Perm.Disjoint.cycleType_mul (ins_disjoint _ _ _ hct hta), (ins_cycle _ _ hc ha).cycleType, hcount, opt_type]
      rfl
    refine ⟨c.support.card, t.cycleType + Multiset.replicate (Fintype.card A - (c.support.card + t.cycleType.sum)) 1,
      by have h := hc.two_le_card_support; change 0 < (p.cycleOf a).support.card; omega, ?_, ?_, ?_⟩
    · rw [cycleOf_ins, hcount]
    · rw [he, hp', Multiset.sum_cons, Multiset.cons_add]
    · rw [he, Fintype.card_option, hq, Multiset.sum_cons, Multiset.cons_add]
      congr 3 <;> omega

lemma del_fixed_parts (p : Perm A) (x : A) (h : p x = x) : parts p = 1 ::ₘ parts (del p x) := by
  have he := parts_congr (optionSubtypeNe x).symm p
  have hh : (optionSubtypeNe x).symm.permCongr p = opt (del p x) := opt_exists _ (by simp [permCongr_apply, h])
  rw [hh] at he
  rw [← he]
  change (opt (del p x)).partition.parts = 1 ::ₘ (del p x).partition.parts
  simp only [parts_partition, ← sum_cycleType, opt_type, Fintype.card_option]
  have hle := (del p x).sum_cycleType_le
  rw [show Fintype.card (Less x) + 1 - (del p x).cycleType.sum = (Fintype.card (Less x) - (del p x).cycleType.sum) + 1 by omega,
    Multiset.replicate_succ, Multiset.add_cons]

lemma del_moved_parts (p : Perm A) (x : A) (h : p x ≠ x) :
    ∃ (k : ℕ) (l : Multiset ℕ), 0 < k ∧ (p.cycleOf x).support.card = k+1 ∧
       parts (del p x) = k ::ₘ l ∧ parts p = (k+1) ::ₘ l := by
  let e := (optionSubtypeNe x).symm
  have he : e x = none := by simp [e]
  have hh : (e.permCongr p) none ≠ none := by
    rw [← he, permCongr_apply, e.symm_apply_apply]; exact fun h' => h (e.injective h')
  obtain ⟨a,ha⟩ : ∃ a, (e.permCongr p) none = some a := by
    cases h : (e.permCongr p) none with
    | none => exact (hh h).elim
    | some a => exact ⟨a,rfl⟩
  have hp : e.permCongr p = ins (del p x) a := ins_exists _ _ ha
  obtain ⟨k,l,hk,hcard,hd,hp'⟩ := parts_ins (del p x) a
  have hsize : ((e.permCongr p).cycleOf none).support.card = (p.cycleOf x).support.card := by
    rw [← he, cycle_congr]
    simp only [← sum_cycleType, type_congr]
  exact ⟨k,l,hk, by rwa [← hsize, hp], hd, by rwa [← parts_congr e p, hp]⟩

lemma sum_defects (q : Perm A) : ∑ c ∈ q.cycleFactorsFinset, (c.support.card - 1) = Fintype.card A - (parts q).card := by
  have hh : ∑ c ∈ q.cycleFactorsFinset, c.support.card = q.support.card := by
    rw [← sum_cycleType, cycleType_def]; rfl
  have hc : q.cycleType.card = q.cycleFactorsFinset.card := by simp [cycleType_def]
  have ha : (parts q).card = q.cycleFactorsFinset.card + (Fintype.card A - q.support.card) := by
    change q.partition.parts.card = _; simp [parts_partition, hc]
  have hsum : (∑ c ∈ q.cycleFactorsFinset, (c.support.card - 1)) + ∑ c ∈ q.cycleFactorsFinset, 1 = ∑ c ∈ q.cycleFactorsFinset, c.support.card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro c hc
    have := ((mem_cycleFactorsFinset_iff.mp hc).1).two_le_card_support
    omega
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hle := q.support.card_le_univ
  omega

lemma sum_weights (q : Perm A) (f : A → ℕ) (hf : ∀ y ∈ q.support,
    (q.cycleOf y).support.card * f y = ((q.cycleOf y).support.card - 1) * (parts q).prod) :
    ∑ y ∈ q.support, f y = (Fintype.card A - (parts q).card) * (parts q).prod := by
  classical
  rw [← sum_defects, Finset.sum_mul, ← Finset.sum_fiberwise_of_maps_to
    (s := q.support) (t := q.cycleFactorsFinset) (g := q.cycleOf) (fun y hy => cycleOf_mem_cycleFactorsFinset_iff.mpr hy) f]
  refine Finset.sum_congr rfl ?_
  intro c hc
  have he : q.support.filter (fun y => q.cycleOf y = c) = c.support := by
    ext y
    simp only [Finset.mem_filter]
    have h := eq_cycleOf_of_mem_cycleFactorsFinset_iff q c hc y
    exact ⟨fun h' => h.mp h'.2.symm, fun h' => ⟨mem_cycleFactorsFinset_support_le hc h', (h.mpr h').symm⟩⟩
  rw [he]
  have hn : 0 < c.support.card := by
    have := (mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hn
  have eqc (y : A) (hy : y ∈ c.support) : q.cycleOf y = c := ((eq_cycleOf_of_mem_cycleFactorsFinset_iff q c hc y).2 hy).symm
  have hf' (y : A) (hy : y ∈ c.support) : c.support.card * f y = (c.support.card - 1) * (parts q).prod := by
    simpa only [eqc y hy] using hf y (mem_cycleFactorsFinset_support_le hc hy)
  rw [show (∑ y ∈ c.support, f y) = ∑ _y ∈ c.support, f z from Finset.sum_congr rfl (fun y hy => Nat.eq_of_mul_eq_mul_left hn ((hf' y hy).trans (hf' z hz).symm))]
  simpa using hf' z hz

lemma parts_card_pos (p : Perm A) (hn : 0 < Fintype.card A) : 0 < (parts p).card := by
  by_contra! h
  have h' : (parts p).sum = Fintype.card A := p.partition.parts_sum
  rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)] at h'
  simp at h'; omega

lemma no_fixed_le (p : Perm A) (h : ∀ x, p x ≠ x) : 2 * (parts p).card ≤ Fintype.card A := by
  have hs : p.support = Finset.univ := by ext x; simp [mem_support, h]
  have hc : parts p = p.cycleType := by change p.partition.parts = _; simp [parts_partition, hs]
  have haux (s : Multiset ℕ) (hh : ∀ x ∈ s, 1 < x) : 2 * s.card ≤ s.sum := by
    induction s using Multiset.induction with
    | empty => simp
    | cons x s ih =>
      simp only [Multiset.mem_cons, forall_eq_or_imp] at hh
      have := ih hh.2
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  rw [hc, ← Finset.card_univ (α := A), ← hs, ← sum_cycleType]
  exact haux _ (fun _ hx => one_lt_of_mem_cycleType hx)

lemma base_match (p : Perm A) (q : Perm B) (ha : Fintype.card A = 1) (hb : Fintype.card B = 1) :
    Nat.card (Matches p q) = ((parts p).card-1).factorial * ((parts q).card-1).factorial * (parts p).prod * (parts q).prod := by
  classical
  haveI : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  haveI : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have ep : p = 1 := by apply Equiv.ext; intro z; apply Subsingleton.elim
  have eq : q = 1 := by apply Equiv.ext; intro z; apply Subsingleton.elim
  have h₁ : Nat.card (Matches p q) = 1 := by
    refine Nat.card_eq_one_iff_unique.mpr ⟨?_,?_⟩
    · refine ⟨fun a b => Subtype.ext ?_⟩
      apply Equiv.ext; intro x; apply Subsingleton.elim
    · obtain ⟨e⟩ := Fintype.card_eq.mp (ha.trans hb.symm)
      exact ⟨⟨e, fun x y => (Subsingleton.elim x y) ▸ SameCycle.refl _ x⟩⟩
  rw [h₁, ep, eq]
  simp [parts, parts_partition, ha, hb]
end

set_option maxHeartbeats 800000 in
lemma match_count (n : ℕ) : ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (p : Perm A) (q : Perm B), 0 < n → Fintype.card A = n → Fintype.card B = n →
    (parts p).card + (parts q).card = n + 1 →
    Nat.card (Matches p q) = ((parts p).card-1).factorial * ((parts q).card-1).factorial * (parts p).prod * (parts q).prod := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have aux (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
        (p : Perm A) (q : Perm B) (x : A) (hx : p x = x)
        (hn : 1 < n) (ha : Fintype.card A = n) (hb : Fintype.card B = n)
        (hdeg : (parts p).card + (parts q).card = n+1) :
        Nat.card (Matches p q) = ((parts p).card-1).factorial * ((parts q).card-1).factorial * (parts p).prod * (parts q).prod := by
      classical
      rw [leaf_card p q x hx (by omega)]
      have hpa := del_fixed_parts p x hx
      have hpc : (parts p).card = (parts (del p x)).card + 1 := by rw [hpa]; simp
      have hpos : 0 < (parts (del p x)).card := parts_card_pos _ (by have := card_less x; omega)
      have hp : (parts p).prod = (parts (del p x)).prod := by rw [hpa]; simp
      have hh (y : B) (hy : y ∈ q.support) : Nat.card (Matches (del p x) (del q y)) =
          ((parts (del p x)).card-1).factorial * ((parts q).card-1).factorial * (parts p).prod * (parts (del q y)).prod := by
        obtain ⟨k,l,hk,hql,hd,hq⟩ := del_moved_parts q y (mem_support.mp hy)
        have he : (parts (del q y)).card = (parts q).card := by rw [hd,hq]; simp
        rw [ih (n-1) (by omega) _ _ (del p x) (del q y) (by omega), he, hp]
        · have := card_less x; omega
        · have := card_less y; omega
        · omega
      have hw := sum_weights q (fun y => (parts (del q y)).prod) (fun y hy => by
        obtain ⟨k,l,hk,hql,hd,hq⟩ := del_moved_parts q y (mem_support.mp hy)
        rw [hql, hd, hq, Multiset.prod_cons, Multiset.prod_cons, Nat.add_sub_cancel]
        ac_rfl)
      rw [Finset.sum_congr rfl hh, ← Finset.mul_sum, hw, hb]
      have hf : ((parts p).card-1).factorial = ((parts (del p x)).card-1).factorial * (n-(parts q).card) := by
        rw [show (parts p).card - 1 = ((parts (del p x)).card-1)+1 by omega,
          Nat.factorial_succ, show (parts (del p x)).card - 1 + 1 = n - (parts q).card by omega, Nat.mul_comm]
      rw [hf]
      ac_rfl
    intro A B _ _ _ _ p q hn ha hb hdeg
    by_cases h : n = 1
    · exact base_match p q (ha.trans h) (hb.trans h)
    · have h' : 1 < n := by omega
      by_cases hp : ∃ x, p x = x
      · obtain ⟨x,hx⟩ := hp
        exact aux A B p q x hx h' ha hb hdeg
      · by_cases hq : ∃ y, q y = y
        · obtain ⟨y,hy⟩ := hq
          rw [Nat.card_congr (matchSwap p q), aux B A q p y hy h' hb ha (by omega)]
          ac_rfl
        · have h₁ := no_fixed_le p (fun x hx => hp ⟨x,hx⟩)
          have h₂ := no_fixed_le q (fun y hy => hq ⟨y,hy⟩)
          omega

section
variable {G : Type} [Group G]
def cj (x p : G) := x*p*x⁻¹
abbrev C (p : G) := ↥(Subgroup.centralizer ({p} : Set G))
abbrev fiber (p q : G) := {x : G // cj x p = q}
lemma cj_mul (x p q : G) : cj x (p*q) = cj x p * cj x q := by simp [cj, mul_assoc]
lemma cj_comp (x y p : G) : cj (x*y) p = cj x (cj y p) := by simp [cj, mul_assoc]
@[simp] lemma cj_inv (x p : G) : cj x⁻¹ (cj x p) = p := by simp [cj, ← mul_assoc]
lemma conj_iff (p q : G) : IsConj p q ↔ ∃ x, cj x p = q := by rw [isConj_iff]; rfl

lemma card_fiber (p q : G) (h : IsConj p q) : Nat.card (fiber p q) = Nat.card (C p) := by
  obtain ⟨x,hx⟩ := (conj_iff p q).mp h
  have hc (y : G) : y ∈ Subgroup.centralizer ({p} : Set G) ↔ cj y p = p := by
    rw [Subgroup.mem_centralizer_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
    constructor
    · intro hy; rw [cj, ← hy, mul_assoc, mul_inv_cancel, mul_one]
    · intro hy; simpa [cj, mul_assoc] using (congrArg (· * y) hy).symm
  exact Nat.card_congr
    { toFun := fun z => ⟨x⁻¹*z.val, (hc _).2 (by rw [cj_comp, z.property, ← hx, cj_inv])⟩
      invFun := fun z => ⟨x*z.val, by rw [cj_comp, (hc _).1 z.property, hx]⟩
      left_inv := fun z => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (by simp) }
lemma card_fiber' (p q : G) (h : IsConj p q) : Nat.card (fiber p q) = Nat.card (C q) := by
  have hh {p q : G} (x : G) (hx : cj x p = q) : cj x⁻¹ q = p := by rw [← hx, cj_inv]
  refine (Nat.card_congr (β := fiber q p) ?_).trans (card_fiber _ _ h.symm)
  exact { toFun := fun x => ⟨x.val⁻¹, hh _ x.property⟩
          invFun := fun x => ⟨x.val⁻¹, hh _ x.property⟩
          left_inv := fun x => Subtype.ext (by simp)
          right_inv := fun x => Subtype.ext (by simp) }
abbrev MatchG (p q r : G) := {x : G // IsConj (cj x p*q) r}
abbrev JointG (p q r : G) := {x : G // IsConj p x ∧ IsConj q (x⁻¹*r)}
abbrev Two (p q r : G) := {z : G × G // cj z.1 p * cj z.2 q = r}

def twoMatch (p q r : G) : Two p q r ≃ Σ z : MatchG p q r, fiber (cj z.val p*q) r where
  toFun z := ⟨⟨z.val.2⁻¹*z.val.1, (conj_iff _ _).2 ⟨z.val.2, by
    rw [cj_mul, ← cj_comp]; simpa using z.property⟩⟩, ⟨z.val.2, by rw [cj_mul, ← cj_comp]; simpa using z.property⟩⟩
  invFun z := ⟨(z.2.val*z.1.val, z.2.val), by simpa only [cj_comp, ← cj_mul] using z.2.property⟩
  left_inv := fun z => Subtype.ext (by simp)
  right_inv := by
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    apply Sigma.ext
    · exact Subtype.ext (by simp)
    · dsimp
      exact (Subtype.heq_iff_coe_eq (fun _ => by simp)).2 rfl

def twoJoint (p q r : G) : Two p q r ≃ Σ z : JointG p q r, fiber p z.val × fiber q (z.val⁻¹*r) where
  toFun z := by
    rcases z with ⟨⟨x,y⟩,h⟩
    change cj x p * cj y q = r at h
    have hz : cj y q = (cj x p)⁻¹*r := by rw [← h]; simp
    exact ⟨⟨cj x p, (conj_iff _ _).2 ⟨x,rfl⟩, (conj_iff _ _).2 ⟨y,hz⟩⟩, ⟨x,rfl⟩, ⟨y,hz⟩⟩
  invFun z := ⟨(z.2.1.val, z.2.2.val), by rw [z.2.1.property, z.2.2.property]; simp⟩
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨x,hx⟩, ⟨y,hy⟩, ⟨z,hz⟩⟩
    change cj y p = x at hy
    subst x
    rfl

lemma two_count [Finite G] (p q r : G) : Nat.card (MatchG p q r) * Nat.card (C r) = Nat.card (JointG p q r) * (Nat.card (C p) * Nat.card (C q)) := by
  classical
  letI := Fintype.ofFinite (MatchG p q r)
  letI := Fintype.ofFinite (JointG p q r)
  have h₁ := Nat.card_congr (twoMatch p q r)
  have h₂ := Nat.card_congr (twoJoint p q r)
  rw [Nat.card_sigma] at h₁ h₂
  simp only [show ∀ z : MatchG p q r, Nat.card (fiber (cj z.val p*q) r) = Nat.card (C r) from fun z => card_fiber' _ _ z.property,
    Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at h₁
  simp only [Nat.card_prod, show ∀ z : JointG p q r, Nat.card (fiber p z.val) = Nat.card (C p) from fun z => card_fiber _ _ z.property.1,
    show ∀ z : JointG p q r, Nat.card (fiber q (z.val⁻¹*r)) = Nat.card (C q) from fun z => card_fiber _ _ z.property.2,
    Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at h₂
  exact h₁.symm.trans h₂
end

lemma long_type {A : Type} [Fintype A] [DecidableEq A] (p : Perm A) (hn : 1 < Fintype.card A) : Long p ↔ p.cycleType = {Fintype.card A} := by
  constructor
  · intro h
    have hm (x : A) : p x ≠ x := fun hx => by
      have := Fintype.card_le_one_iff_subsingleton.mpr (sameLong p h x hx)
      omega
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
    have hc : p.IsCycle := ⟨x, hm x, fun {y} _ => h x y⟩
    have hs : p.support = Finset.univ := by ext y; simp [mem_support, hm]
    rw [hc.cycleType, hs, Finset.card_univ]
  · intro h
    have hc : p.IsCycle := card_cycleType_eq_one.mp (by simp [h])
    have hs : p.support = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_univ, ← sum_cycleType, h]; simp
    intro x y
    exact hc.sameCycle (mem_support.mp (by simp [hs])) (mem_support.mp (by simp [hs]))

lemma long_conj_rot (n : ℕ) (hn : 0 < n) (p : Perm (Fin n)) : Long p ↔ IsConj p (finRotate n) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      change Long (A := Fin 1) p ↔ IsConj p (finRotate 1)
      have hu (x y : Fin 1) : x = y := Fin.ext (by have := x.isLt; have := y.isLt; omega)
      have hp : p = finRotate 1 := Equiv.ext (fun x => hu _ _)
      rw [hp]
      exact ⟨fun _ => IsConj.refl _, fun _ x y => (hu x y) ▸ SameCycle.refl _ x⟩
    | succ n =>
      rw [long_type p (by simp), isConj_iff_cycleType_eq, cycleType_finRotate, Fintype.card_fin]

lemma card_c_rot (n : ℕ) (hn : 0 < n) : Nat.card (C (finRotate n)) = n := by
  rw [nat_card_centralizer, Fintype.card_fin]
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => simp [show finRotate 1 = 1 from Subsingleton.elim _ _]
    | succ n => simp [cycleType_finRotate]

open OMA.S_mo_378236

def prof {n : ℕ} (a : Fin n → ℕ) : Multiset ℕ := ∑ i, Multiset.replicate (a i) (i.val + 1)

lemma prof_count {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : (prof a).count (i.val + 1) = a i := by
  classical
  have haux (s : Finset (Fin n)) : (∑ j ∈ s, Multiset.replicate (a j) (j.val + 1)).count (i.val + 1) = ∑ j ∈ s, (Multiset.replicate (a j) (j.val + 1)).count (i.val + 1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => simp [Finset.sum_insert hx, Multiset.count_add, ih]
  unfold prof
  rw [haux, Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    have h : (i : ℕ) ≠ j := fun h => hji (Fin.ext h.symm)
    simp [Multiset.count_replicate, Ne.symm h]
  · simp

lemma prof_mem {n : ℕ} (a : Fin n → ℕ) {k : ℕ} (hk : k ∈ prof a) : 0 < k ∧ k ≤ n := by
  classical
  unfold prof at hk
  simp only [Multiset.mem_sum, Finset.mem_univ, true_and] at hk
  obtain ⟨i, hi⟩ := hk
  have := Multiset.eq_of_mem_replicate hi
  have := i.isLt
  omega

lemma prof_card {n : ℕ} (a : Fin n → ℕ) : (prof a).card = cycleTotal a := by
  simp [prof, cycleTotal, Multiset.card_sum]

lemma prof_sum {n : ℕ} (a : Fin n → ℕ) : (prof a).sum = ∑ i, (i.val + 1) * a i := by
  simp [prof, Multiset.sum_sum, Multiset.sum_replicate, Nat.mul_comm]

lemma part_count {n : ℕ} (p : Perm (Fin n)) (k : ℕ) : p.partition.parts.count k = cyclesOfLength p k := by
  classical
  simp only [parts_partition, Multiset.count_add, Multiset.count_replicate, cyclesOfLength, Fintype.card_fin]
  by_cases h : k = 1
  · have hn : 1 ∉ p.cycleType := fun hm => by have := one_lt_of_mem_cycleType hm; omega
    simp [h, Multiset.count_eq_zero.mpr hn]
  · simp [h, Ne.symm h]

lemma part_iff {n : ℕ} (p : Perm (Fin n)) (a : Fin n → ℕ) :
    p.partition.parts = prof a ↔ ∀ i : Fin n, cyclesOfLength p (i.val + 1) = a i := by
  classical
  constructor
  · intro h i; rw [← part_count, h, prof_count]
  · intro h
    apply Multiset.ext.mpr
    intro k
    by_cases hk : 0 < k ∧ k ≤ n
    · let i : Fin n := ⟨k-1, by omega⟩
      have hi : i.val + 1 = k := by dsimp [i]; omega
      rw [← hi, part_count, h, prof_count]
    · have h₁ : k ∉ p.partition.parts := by
        intro hm
        apply hk
        exact ⟨p.partition.parts_pos hm, (Multiset.le_sum_of_mem hm).trans_eq (by simpa using p.partition.parts_sum)⟩
      have h₂ : k ∉ prof a := fun hm => hk (prof_mem a hm)
      simp [Multiset.count_eq_zero.mpr h₁, Multiset.count_eq_zero.mpr h₂]

lemma zero_count {n : ℕ} (a b : Fin n → ℕ)
    (h : ¬ (profileOfSize a ∧ profileOfSize b ∧ cycleTotal a + cycleTotal b = n + 1)) : jointCount a b = 0 := by
  classical
  unfold jointCount
  have h₀ : IsEmpty { g : Perm (Fin n) //
     (∀ i : Fin n, cyclesOfLength g (i.val+1) = a i) ∧
     (∀ i : Fin n, cyclesOfLength ((finRotate n)⁻¹*g) (i.val+1) = b i) ∧
     cycleTotal a + cycleTotal b = n+1 } := by
    constructor
    intro ⟨p, hp, hq, he⟩
    apply h
    refine ⟨?_, ?_, he⟩
    · unfold profileOfSize
      rw [← prof_sum, ← (part_iff p a).2 hp]
      simpa using p.partition.parts_sum
    · unfold profileOfSize
      rw [← prof_sum, ← (part_iff _ b).2 hq]
      simpa using ((finRotate n)⁻¹ * p).partition.parts_sum
  exact Nat.card_eq_zero.mpr (Or.inl h₀)

lemma find_profile {n : ℕ} (a : Fin n → ℕ) (ha : profileOfSize a) : ∃ p : Perm (Fin n), p.partition.parts = prof a := by
  classical
  let m := (prof a).filter (fun k => 2 ≤ k)
  let t := (prof a).filter (fun k => ¬ 2 ≤ k)
  have hsum : m.sum + t.sum = n := (Multiset.sum_filter_add_sum_filter_not (s := prof a) (fun k => 2 ≤ k)).trans ((prof_sum a).trans ha)
  obtain ⟨p,hp⟩ := (exists_with_cycleType_iff (Fin n)).2 (by
    simp only [Fintype.card_fin]; exact ⟨by omega, fun k hk => (Multiset.mem_filter.mp hk).2⟩ : m.sum ≤ _ ∧ ∀ k ∈ m, 2 ≤ k)
  refine ⟨p, ?_⟩
  rw [parts_partition, ← sum_cycleType, hp, Fintype.card_fin]
  have hh : t = Multiset.replicate (n-m.sum) 1 := by
    have ht : ∀ k ∈ t, k = 1 := fun k hk => by
      obtain ⟨ha, hb⟩ := Multiset.mem_filter.mp hk
      have := (prof_mem a ha).1; omega
    have hrep : t = Multiset.replicate t.card 1 := Multiset.eq_replicate_card.mpr ht
    have hs : t.sum = t.card := by conv_lhs => rw [hrep]; simp
    rw [show n-m.sum = t.card by omega]
    exact hrep
  rw [← hh]
  exact Multiset.filter_add_not (fun k => 2 ≤ k) _

lemma central_profile {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ) (p : Perm (Fin n))
    (hp : ∀ i : Fin n, cyclesOfLength p (i.val + 1) = a i) :
    Nat.card (C p) = p.cycleType.prod * ∏ i : Fin n, (a i).factorial := by
  classical
  rw [nat_card_centralizer, Fintype.card_fin, sum_cycleType]
  let s : Finset ℕ := Finset.Icc 1 n
  have he : (∏ j ∈ s, (cyclesOfLength p j).factorial) = ∏ i : Fin n, (a i).factorial := by
    symm
    apply Finset.prod_bij (fun i _ => i.val+1)
    · intro i _; simp [s]
    · intro i _ j _ h; exact Fin.ext (by omega)
    · intro j hj
      have h := Finset.mem_Icc.mp hj
      exact ⟨⟨j-1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
    · intro i _; rw [hp]
  rw [← he]
  have hsub : insert 1 p.cycleType.toFinset ⊆ s := by
    intro j hj
    rw [Finset.mem_insert, Multiset.mem_toFinset] at hj
    rcases hj with rfl | hj
    · exact Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    · have h₂ := one_lt_of_mem_cycleType hj
      have h₃ := le_card_support_of_mem_cycleType hj
      have h₄ := p.support.card_le_univ
      simp only [Fintype.card_fin] at h₄
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfactor : (∏ j ∈ insert 1 p.cycleType.toFinset, (cyclesOfLength p j).factorial) =
      (n-p.support.card).factorial * ∏ j ∈ p.cycleType.toFinset, (Multiset.count j p.cycleType).factorial := by
    rw [Finset.prod_insert (by simp; intro h; have := one_lt_of_mem_cycleType h; omega)]
    simp only [cyclesOfLength]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    have := one_lt_of_mem_cycleType (Multiset.mem_toFinset.mp hk)
    simp [show k ≠ 1 by omega]
  rw [← Finset.prod_subset hsub (f := fun j => (cyclesOfLength p j).factorial) (by
    intro j hj hj'
    simp only [Finset.mem_insert, Multiset.mem_toFinset, not_or] at hj'
    simp [cyclesOfLength, hj'.1, Multiset.count_eq_zero.mpr hj'.2]), hfactor]
  ac_rfl

lemma joint_eq {n : ℕ} (a b : Fin n → ℕ) (p q : Perm (Fin n))
    (hp : p.partition.parts = prof a) (hq : q.partition.parts = prof b)
    (he : cycleTotal a + cycleTotal b = n+1) : Nat.card (JointG p q (finRotate n)) = jointCount a b := by
  unfold jointCount
  apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
  intro x
  have h : (x⁻¹ * finRotate n).partition.parts = ((finRotate n)⁻¹*x).partition.parts := by
    rw [parts_partition, parts_partition, ← sum_cycleType, ← sum_cycleType, ← cycleType_inv (x⁻¹ * finRotate n), mul_inv_rev, inv_inv]
  have ep (u v : (Fintype.card (Fin n)).Partition) : u = v ↔ u.parts = v.parts :=
    ⟨fun h => congrArg Nat.Partition.parts h, fun h => by cases u; cases v; congr⟩
  simp only [partition_eq_of_isConj, ep, hp, hq, h, eq_comm (a := prof a), eq_comm (a := prof b), part_iff, he, and_true]

lemma main_calc (n : ℕ) (hn : 0 < n) (a b : Fin n → ℕ)
    (ha : profileOfSize a) (hb : profileOfSize b) (he : cycleTotal a + cycleTotal b = n + 1) :
    jointCount a b * (∏ i : Fin n, (a i).factorial * (b i).factorial) = n * (cycleTotal a - 1).factorial * (cycleTotal b - 1).factorial := by
  obtain ⟨p,hp⟩ := find_profile a ha
  obtain ⟨q,hq⟩ := find_profile b hb
  have hh : (parts p).card + (parts q).card = n+1 := by
    change p.partition.parts.card + q.partition.parts.card = _
    rw [hp, hq, prof_card, prof_card, he]
  have hm := match_count n _ _ p q hn (Fintype.card_fin n) (Fintype.card_fin n) hh
  have hm' : Nat.card (MatchG p q (finRotate n)) = Nat.card (Matches p q) := by
    apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro x
    exact (long_conj_rot n hn _).symm
  have hcp : (parts p).card = cycleTotal a := (congrArg Multiset.card hp).trans (prof_card a)
  have hcq : (parts q).card = cycleTotal b := (congrArg Multiset.card hq).trans (prof_card b)
  have hprod (r : Perm (Fin n)) : (parts r).prod = r.cycleType.prod := by
    change r.partition.parts.prod = _
    simp [parts_partition, Multiset.prod_replicate]
  have h := two_count p q (finRotate n)
  rw [hm', hm, hcp, hcq, hprod, hprod, joint_eq a b p q hp hq he,
    central_profile hn a p ((part_iff p a).1 hp), central_profile hn b q ((part_iff q b).1 hq), card_c_rot n hn] at h
  have pos (r : Perm (Fin n)) : 0 < r.cycleType.prod :=
    Multiset.prod_pos (fun k hk => by have := one_lt_of_mem_cycleType hk; omega)
  rw [Finset.prod_mul_distrib]
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pos p) (pos q))
  calc
    _ = jointCount a b * ((p.cycleType.prod * ∏ i : Fin n, (a i).factorial) * (q.cycleType.prod * ∏ i : Fin n, (b i).factorial)) := by ac_rfl
    _ = _ := h.symm
    _ = _ := by ac_rfl
end Count378

theorem OMA.solution : type_of% @OMA.S_mo_378236.main := by
  intro n hn a b
  exact ⟨Count378.main_calc n hn a b, Count378.zero_count a b⟩