import OMAStatements.S_mo_356409
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic

open FirstOrder OMA.S_mo_356409
open FirstOrder.Language
open scoped OnePoint

universe u v w
namespace OMA.Cex356409

theorem realize_term_comp {L : Language} [L.IsRelational] {X α : Type*} [L.Structure X]
    (f : X → X) (a : α → X) (t : L.Term α) : t.realize (f ∘ a) = f (t.realize a) := by
  cases t with
  | var => rfl
  | func g ts => exact isEmptyElim g

theorem guard_spec {L : Language} {X α : Type*} [L.Structure X] {n : ℕ}
    (g : L.Formula (Fin 1)) (a : α → X) (b : Fin n → X) (x : X) :
    (BoundedFormula.relabel (fun _ => (Sum.inr (Fin.last n) : α ⊕ Fin (n + 1))) g).Realize a (Fin.snoc b x) ↔
      g.Realize (fun _ => x) := by
  rw [BoundedFormula.realize_relabel, Formula.boundedFormula_realize_eq_realize]
  apply Iff.of_eq
  apply congrArg (Formula.Realize g)
  funext i
  change Fin.snoc (α := fun _ => X) b x (Fin.last n) = x
  exact Fin.snoc_last (α := fun _ => X) x b

theorem general_map {L : Language} [L.IsRelational] {X α : Type*} [L.Structure X]
    (f : X → X) (hf : Function.Surjective f)
    (hr : ∀ {k : ℕ} (r : L.Relations k) (a : Fin k → X), Structure.RelMap r a → Structure.RelMap r (f ∘ a))
    (hg : ∀ (guard : L.Formula (Fin 1)) (x : X), guard.Realize (fun _ => f x) → guard.Realize (fun _ => x))
    {n : ℕ} {p : L.BoundedFormula α n} (hp : GeneralizedPositive p)
    {a : α → X} {b : Fin n → X} (h : p.Realize a b) : p.Realize (f ∘ a) (f ∘ b) := by
  induction hp with
  | falsum => exact h
  | verum => simp
  | equal t s =>
    change t.realize (Sum.elim a b) = s.realize (Sum.elim a b) at h
    change t.realize (Sum.elim (f ∘ a) (f ∘ b)) = s.realize (Sum.elim (f ∘ a) (f ∘ b))
    rw [← Sum.comp_elim, realize_term_comp, realize_term_comp, h]
  | rel r t =>
    simp only [BoundedFormula.realize_rel] at h ⊢
    rw [← Sum.comp_elim]
    simp only [realize_term_comp]
    exact hr r _ h
  | conj hp hq ihp ihq =>
    rw [BoundedFormula.realize_inf] at h ⊢
    exact ⟨ihp h.1, ihq h.2⟩
  | disj hp hq ihp ihq =>
    rw [BoundedFormula.realize_sup] at h ⊢
    exact h.elim (fun h => Or.inl (ihp h)) (fun h => Or.inr (ihq h))
  | ex hp ih =>
    rw [BoundedFormula.realize_ex] at h ⊢
    obtain ⟨x, hx⟩ := h
    exact ⟨f x, by simpa only [Fin.comp_snoc] using ih hx⟩
  | guardedAll guard hp ih =>
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, guard_spec] at h ⊢
    intro y hy
    obtain ⟨x, rfl⟩ := hf y
    rw [← Fin.comp_snoc]
    exact ih (h x (hg guard x hy))

def Lang : Language.{u,v} where
  Functions _ := PEmpty
  Relations n := ULift (Bool × PLift (n = 2))

instance : Lang.IsRelational := fun _ => ⟨PEmpty.elim⟩

def sym (b : Bool) : Lang.Relations 2 := ⟨b, ⟨rfl⟩⟩

def atom {n : ℕ} (b : Bool) (i j : Fin 2 ⊕ Fin n) : Lang.BoundedFormula (Fin 2) n :=
  (sym b).boundedFormula ![.var i, .var j]

def phi : Lang.Formula (Fin 2) :=
  .all (.all ((atom false (.inr 0) (.inr 1)).imp (atom true (.inl 0) (.inr 0) ⊔ atom true (.inl 1) (.inr 1))))

def interp {X : Type*} [Lang.Structure X] (b : Bool) (x y : X) : Prop :=
  Structure.RelMap (sym b) ![x, y]

theorem atom_spec {X : Type*} [Lang.Structure X] {n : ℕ} (a : Fin 2 → X) (t : Fin n → X)
    (b : Bool) (i j : Fin 2 ⊕ Fin n) :
    (atom b i j).Realize a t ↔ interp b (Sum.elim a t i) (Sum.elim a t j) := by
  simp only [atom, interp, BoundedFormula.realize_rel]
  apply Iff.of_eq
  apply congrArg (Structure.RelMap (sym b))
  funext k
  fin_cases k <;> rfl

theorem phi_spec {X : Type*} [Lang.Structure X] (a : Fin 2 → X) :
    phi.Realize a ↔ ∀ p q : X, interp false p q → interp true (a 0) p ∨ interp true (a 1) q := by
  simp only [phi, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, atom_spec, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem phi_closed (X : Type*) [TopologicalSpace X] [Lang.Structure X]
    (H : HasClosedRelations Lang X) : IsClosed {a : Fin 2 → X | phi.Realize a} := by
  have hs : IsClosed {t : Fin 2 → X | Structure.RelMap (sym true) t} := H 2 (sym true)
  simp only [phi_spec, Set.ofPred_forall]
  refine isClosed_iInter fun p => isClosed_iInter fun q => isClosed_iInter fun _ => ?_
  rw [show {a : Fin 2 → X | interp true (a 0) p ∨ interp true (a 1) q} =
    ((fun a : Fin 2 → X => ![a 0, p]) ⁻¹' {t : Fin 2 → X | Structure.RelMap (sym true) t}) ∪
    ((fun a : Fin 2 → X => ![a 1, q]) ⁻¹' {t : Fin 2 → X | Structure.RelMap (sym true) t}) from rfl]
  exact (hs.preimage (by fun_prop)).union (hs.preimage (by fun_prop))

abbrev D := ULift.{w} ℚ
instance : TopologicalSpace D := ⊥
instance : DiscreteTopology D := ⟨rfl⟩
abbrev M := OnePoint D

def rel (b : Bool) : M.{w} → M.{w} → Prop
  | .some x, .some y => if b then x ≠ y else x.down - y.down ≤ 1
  | _, _ => True

@[simp] theorem rel_left (b : Bool) (x : M) : rel b ∞ x := by cases x using OnePoint.rec <;> trivial
@[simp] theorem rel_right (b : Bool) (x : M) : rel b x ∞ := by cases x using OnePoint.rec <;> trivial

instance : Lang.Structure M where
  funMap f := PEmpty.elim f
  RelMap := by
    rintro n ⟨b, ⟨h⟩⟩ a
    subst n
    exact rel b (a 0) (a 1)

theorem closedM : HasClosedRelations Lang M := by
  rintro n ⟨b, ⟨h⟩⟩
  subst n
  change IsClosed {a : Fin 2 → M | rel b (a 0) (a 1)}
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  change ¬ rel b (a 0) (a 1) at ha
  cases hx : a 0 using OnePoint.rec with
  | infty => exact (ha (hx ▸ rel_left _ _)).elim
  | coe x =>
    cases hy : a 1 using OnePoint.rec with
    | infty => exact (ha (hy ▸ rel_right _ _)).elim
    | coe y =>
      have hopen (z : D) : IsOpen ({OnePoint.some z} : Set M) := by
        simpa using OnePoint.isOpenMap_coe ({z} : Set D) (isOpen_discrete _)
      let U : Set (Fin 2 → M) := (fun t => t 0) ⁻¹' {OnePoint.some x} ∩ (fun t => t 1) ⁻¹' {OnePoint.some y}
      have hU : IsOpen U := ((hopen x).preimage (continuous_apply 0)).inter ((hopen y).preimage (continuous_apply 1))
      apply Filter.mem_of_superset (hU.mem_nhds (show a ∈ U from ⟨hx, hy⟩))
      intro t ht
      change ¬ rel b (t 0) (t 1)
      rcases ht with ⟨h0, h1⟩
      change t 0 = _ at h0
      change t 1 = _ at h1
      rwa [h0, h1, ← hx, ← hy]

def compression : M.{w} → M.{w} := OnePoint.map (fun x => ⟨x.down / 2⟩)

@[simp] theorem compression_infty : compression (∞ : M.{w}) = ∞ := rfl
@[simp] theorem compression_coe (x : D) : compression (OnePoint.some x) = OnePoint.some ⟨x.down / 2⟩ := rfl

theorem compression_surj : Function.Surjective (compression : M.{w} → M.{w}) := by
  intro x
  cases x using OnePoint.rec with
  | infty => exact ⟨∞, rfl⟩
  | coe x => exact ⟨OnePoint.some ⟨x.down * 2⟩, by simp⟩

theorem compression_rel (b : Bool) (x y : M) : rel b x y → rel b (compression x) (compression y) := by
  cases x using OnePoint.rec <;> cases y using OnePoint.rec <;> simp only [compression_infty, compression_coe, rel_left, rel_right, imp_true_iff]
  rename_i x y
  cases b
  · change x.down - y.down ≤ 1 → x.down / 2 - y.down / 2 ≤ 1
    intro h
    linarith
  · change x ≠ y → ULift.up (x.down / 2) ≠ ULift.up (y.down / 2)
    intro h e
    have he : x.down / 2 = y.down / 2 := congrArg ULift.down e
    exact h (ULift.ext _ _ (by linarith))

def translate (t : ℚ) : M.{w} ≃ M.{w} where
  toFun := OnePoint.map (fun x => ⟨x.down + t⟩)
  invFun := OnePoint.map (fun x => ⟨x.down - t⟩)
  left_inv x := by
    cases x using OnePoint.rec with
    | infty => rfl
    | coe x => change OnePoint.some (ULift.up (x.down + t - t)) = OnePoint.some x; simp
  right_inv x := by
    cases x using OnePoint.rec with
    | infty => rfl
    | coe x => change OnePoint.some (ULift.up (x.down - t + t)) = OnePoint.some x; simp

@[simp] theorem translate_infty (t : ℚ) : translate t (∞ : M.{w}) = ∞ := rfl
@[simp] theorem translate_coe (t : ℚ) (x : D) : translate t (OnePoint.some x) = OnePoint.some ⟨x.down + t⟩ := rfl

theorem translate_rel (t : ℚ) (b : Bool) (x y : M) : rel b (translate t x) (translate t y) ↔ rel b x y := by
  cases x using OnePoint.rec <;> cases y using OnePoint.rec <;> simp only [translate_infty, translate_coe, rel_left, rel_right, iff_self]
  rename_i x y
  cases b
  · change (x.down + t) - (y.down + t) ≤ 1 ↔ x.down - y.down ≤ 1
    rw [add_sub_add_right_eq_sub]
  · change ULift.up (x.down + t) ≠ ULift.up (y.down + t) ↔ x ≠ y
    simp [← ULift.down_inj]

abbrev transAuto (t : ℚ) : (M.{w} ≃[Lang.{u,v}] M.{w}) where
  toEquiv := translate t
  map_fun' f := PEmpty.elim f
  map_rel' := by
    rintro n ⟨b, ⟨h⟩⟩ a
    subst n
    exact translate_rel t b (a 0) (a 1)

theorem compression_guard (p : Lang.{u,v}.Formula (Fin 1)) (x : M.{w}) :
    p.Realize (fun _ => compression x) → p.Realize (fun _ => x) := by
  intro hp
  cases x using OnePoint.rec with
  | infty => simpa using hp
  | coe x =>
    have h : (transAuto.{u,v,w} (x.down / 2 - x.down) : M → M) (OnePoint.some x) = compression (OnePoint.some x) := by
      change OnePoint.some (ULift.up (x.down + (x.down / 2 - x.down))) = OnePoint.some (ULift.up (x.down / 2))
      congr 2
      ring
    apply (StrongHomClass.realize_formula (transAuto.{u,v,w} (x.down / 2 - x.down)) p (v := fun _ => OnePoint.some x)).mp
    exact (show (transAuto.{u,v,w} (x.down / 2 - x.down) : M → M) ∘ (fun _ : Fin 1 => OnePoint.some x) =
      (fun _ => compression (OnePoint.some x)) from funext fun _ => h) ▸ hp

theorem compression_gp {p : Lang.{u,v}.Formula (Fin 2)} (h : GeneralizedPositive p)
    (a : Fin 2 → M.{w}) (ha : p.Realize a) : p.Realize (compression ∘ a) := by
  have hr : ∀ {k : ℕ} (r : Lang.{u,v}.Relations k) (t : Fin k → M.{w}),
      Structure.RelMap r t → Structure.RelMap r (compression ∘ t) := by
    rintro k ⟨b, ⟨h⟩⟩ t
    subst k
    exact compression_rel b (t 0) (t 1)
  have h₀ := (Formula.boundedFormula_realize_eq_realize p a Fin.elim0).mpr ha
  have hg := general_map compression compression_surj hr compression_guard h h₀
  exact (Formula.boundedFormula_realize_eq_realize p (compression ∘ a) _).mp hg

theorem phi_m (x y : D.{w}) :
    (phi.{u,v}).Realize (![OnePoint.some x, OnePoint.some y] : Fin 2 → M.{w}) ↔ ¬ (x.down - y.down ≤ 1) := by
  rw [phi_spec]
  change (∀ p q : M.{w}, rel false p q → rel true (OnePoint.some x) p ∨ rel true (OnePoint.some y) q) ↔ _
  constructor
  · intro h hxy
    have hr := h (OnePoint.some x) (OnePoint.some y) hxy
    change x ≠ x ∨ y ≠ y at hr
    simp at hr
  · intro h p q
    cases p using OnePoint.rec <;> cases q using OnePoint.rec <;> try simp only [rel_left, rel_right, true_or, or_true, imp_true_iff]
    rename_i a b
    change a.down - b.down ≤ 1 → x ≠ a ∨ y ≠ b
    intro hab
    by_contra! hn
    obtain ⟨rfl, rfl⟩ := hn
    exact h hab
end OMA.Cex356409

open OMA.Cex356409

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356409.main) := by
  intro h
  obtain ⟨k, σ, ψ, hp, he⟩ := h Lang 2 phi (fun X _ => phi_closed X)
  have hh := he M closedM
  let a : Fin 2 → M := ![OnePoint.some ⟨2⟩, OnePoint.some ⟨0⟩]
  have h₁ : phi.Realize a := (phi_m _ _).mpr (by norm_num)
  obtain ⟨i, hi, hψ⟩ := (hh a).mp h₁
  have h₂ := (hh (compression ∘ a)).mpr ⟨i, hi, compression_gp (hp i) a hψ⟩
  have eq : compression ∘ a = ![OnePoint.some ⟨(2 : ℚ) / 2⟩, OnePoint.some ⟨(0 : ℚ) / 2⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [eq] at h₂
  exact (phi_m _ _).mp h₂ (by norm_num)
