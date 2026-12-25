import Mathlib

/-!
# Can we have the well founded world of NF obeying ZF?

Source: https://mathoverflow.net/questions/353428
Credit: @SirMacke

The source describes a first-order theory `T` in the language `{=, ∈}` (the revised version of Quine's
system ML, plus the axioms Size and Infinity) and asks:

1. if NF and ZF are consistent, is `T` consistent?
2. the same with Extensionality weakened to the weak extensionality of NFU, relative to NFU and ZFU.

## Conventions

* A structure for the language is a nonempty type `M` with a binary relation `E`; `E a b` reads `a ∈ b`.
* Formulas are an explicit inductive type `Fml` with variables named by natural numbers, so that
  "stratified" is the usual syntactic condition. Axiom schemes range over all `φ : Fml`. Since the
  schemes contain all alphabetic variants of a formula, giving one type to each variable name is
  Quine's definition.
* A theory is consistent iff it has a model (Gödel's completeness theorem), and, the language being
  countable, iff it has a model whose carrier is in `Type` (Löwenheim-Skolem). `Consistent` is this.
* Weak extensionality is Jensen's: objects with the same elements are equal *if they have an element*.
  Hence all four NF-like theories are in the language `{=, ∈}`, as in the source. With urelements there
  may be many objects without elements; one of them, `e`, is chosen to play the role of the empty set
  where one is needed (`ω`, and the axioms of ZFU). Under full extensionality `e` is unique.
-/

namespace OMA.S_mo_353428

/-- First-order formulas in the language `{=, ∈}`; variables are natural numbers. -/
inductive Fml : Type
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | neg (φ : Fml)
  | and (φ ψ : Fml)
  | all (i : ℕ) (φ : Fml)

/-- The free variables of a formula. -/
def Fml.free : Fml → Set ℕ
  | .eq i j => {i, j}
  | .mem i j => {i, j}
  | .neg φ => φ.free
  | .and φ ψ => φ.free ∪ ψ.free
  | .all i φ => φ.free \ {i}

/-- `φ` is correctly typed by `τ`: equal types across `=`, types increasing by one across `∈`. -/
def Fml.TypedBy (τ : ℕ → ℕ) : Fml → Prop
  | .eq i j => τ i = τ j
  | .mem i j => τ j = τ i + 1
  | .neg φ => φ.TypedBy τ
  | .and φ ψ => φ.TypedBy τ ∧ ψ.TypedBy τ
  | .all _ φ => φ.TypedBy τ

/-- Quine's stratified formulas. -/
def Fml.Stratified (φ : Fml) : Prop := ∃ τ : ℕ → ℕ, φ.TypedBy τ

section Structures

variable {M : Type} (E : M → M → Prop)

/-- Satisfaction of a formula under the assignment `v`, with all quantifiers bounded by `D`. -/
def Sat (D : M → Prop) : Fml → (ℕ → M) → Prop
  | .eq i j, v => v i = v j
  | .mem i j, v => E (v i) (v j)
  | .neg φ, v => ¬ Sat D φ v
  | .and φ ψ, v => Sat D φ v ∧ Sat D ψ v
  | .all i φ, v => ∀ a : M, D a → Sat D φ (Function.update v i a)

/-- Ordinary satisfaction: the quantifiers range over the whole structure. -/
def Holds (φ : Fml) (v : ℕ → M) : Prop := Sat E (fun _ => True) φ v

/-- Extensionality. -/
def Ext : Prop := ∀ x y : M, (∀ z, E z x ↔ E z y) → x = y

/-- The weak extensionality of NFU: only for objects that have an element. -/
def WeakExt : Prop := ∀ x y : M, (∃ z, E z x) → (∀ z, E z x ↔ E z y) → x = y

/-- `x` has no elements. -/
def Memberless (x : M) : Prop := ∀ z, ¬ E z x

/-- `p = {a, b}`. -/
def IsPair (p a b : M) : Prop := ∀ z, E z p ↔ z = a ∨ z = b

/-- `p` is the Kuratowski ordered pair `{{a}, {a, b}}`. -/
def IsOPair (p a b : M) : Prop := ∃ s t, IsPair E s a a ∧ IsPair E t a b ∧ IsPair E p s t

/-- `s = m ∪ {m}`. -/
def IsSucc (s m : M) : Prop := ∀ z, E z s ↔ E z m ∨ z = m

/-! ### NF and NFU -/

/-- Stratified comprehension: `{y | φ}` exists for every stratified `φ` (`y` is variable `0`). -/
def StratComp : Prop :=
  ∀ φ : Fml, φ.Stratified → ∀ v : ℕ → M,
    ∃ x, ∀ y, E y x ↔ Holds E φ (Function.update v 0 y)

/-- `(M, E)` is a model of NF. -/
def ModelNF : Prop := Ext E ∧ StratComp E

/-- `(M, E)` is a model of NFU. -/
def ModelNFU : Prop := WeakExt E ∧ StratComp E

/-! ### ZF and ZFU -/

/-- With `e` in the role of the empty set, `x` is a set: `x` is `e` or has an element.
All other objects are urelements. -/
def SetOver (e x : M) : Prop := x = e ∨ ∃ z, E z x

/-- The axioms of ZF other than extensionality, formulated so as to allow urelements; `e` is the
empty set. If `Ext E` holds then every object satisfies `SetOver E e` and these are the usual axioms. -/
structure ZFAxioms (e : M) : Prop where
  empty : Memberless E e
  foundation : ∀ x, (∃ y, E y x) → ∃ y, E y x ∧ ∀ z, E z y → ¬ E z x
  pairing : ∀ a b, ∃ p, IsPair E p a b
  union : ∀ x, ∃ u, ∀ z, E z u ↔ ∃ y, E y x ∧ E z y
  power : ∀ x, ∃ p, ∀ z, E z p ↔ SetOver E e z ∧ ∀ w, E w z → E w x
  infinity : ∃ x, E e x ∧ ∀ m, E m x → ∃ s, IsSucc E s m ∧ E s x
  separation : ∀ (φ : Fml) (v : ℕ → M) (a : M),
    ∃ x, ∀ y, E y x ↔ E y a ∧ Holds E φ (Function.update v 0 y)
  replacement : ∀ (φ : Fml) (v : ℕ → M) (a : M),
    (∀ x, E x a → ∃! y, Holds E φ (Function.update (Function.update v 0 x) 1 y)) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Holds E φ (Function.update (Function.update v 0 x) 1 y)

/-- `(M, E)` is a model of ZF. -/
def ModelZF : Prop := Ext E ∧ ∃ e, ZFAxioms E e

/-- `(M, E)` is a model of ZFU (ZF with urelements allowed). -/
def ModelZFU : Prop := WeakExt E ∧ ∃ e, ZFAxioms E e

/-! ### The theory of the question -/

/-- `set(y)`: `y` is an element of something. Equivalently `y ∈ V`. -/
def IsSet (y : M) : Prop := ∃ z, E y z

/-- The source's definition: `x` is well founded if there is no `d` that meets `x` and in which every
element has an element in `d`. Here `d` ranges over all classes. -/
def WellFounded (x : M) : Prop :=
  ¬ ∃ d, (∃ m, E m x ∧ E m d) ∧ ∀ m, E m d → ∃ n, E n d ∧ E n m

/-- `|x| = |y|`: some class `f` of ordered pairs is a bijection from `x` to `y`. -/
def Equinumerous (x y : M) : Prop :=
  ∃ f, (∀ p, E p f → ∃ a b, E a x ∧ E b y ∧ IsOPair E p a b) ∧
    (∀ a, E a x → ∃! b, E b y ∧ ∃ p, E p f ∧ IsOPair E p a b) ∧
    (∀ b, E b y → ∃! a, E a x ∧ ∃ p, E p f ∧ IsOPair E p a b)

/-- `y` is a finite von Neumann ordinal, with `e` as zero: `y` is in every class that contains `e`
and is closed under `m ↦ m ∪ {m}`. -/
def FiniteOrdinal (e y : M) : Prop :=
  ∀ d, E e d → (∀ m s, E m d → IsSucc E s m → E s d) → E y d

/-- The axioms of the theory of the question other than extensionality. -/
structure TAxioms : Prop where
  /-- Every formula defines a class of sets (`y` is variable `0`). -/
  classes : ∀ (φ : Fml) (v : ℕ → M),
    ∃ x, ∀ y, E y x ↔ IsSet E y ∧ Holds E φ (Function.update v 0 y)
  /-- If `φ` is stratified, its quantifiers are bounded by `V` and its parameters are sets, then
  `{y ∈ V | φ}` is a set. -/
  stratification : ∀ (φ : Fml) (v : ℕ → M), φ.Stratified →
    (∀ i ∈ φ.free, i ≠ 0 → IsSet E (v i)) →
    ∃ x, IsSet E x ∧ ∀ y, E y x ↔ IsSet E y ∧ Sat E (IsSet E) φ (Function.update v 0 y)
  /-- A well-founded class of the same size as a well-founded set is a set. -/
  size : ∀ x y, WellFounded E x → WellFounded E y → Equinumerous E x y → IsSet E x → IsSet E y
  /-- The class `ω` of all finite von Neumann ordinals is a set. -/
  infinity : ∃ e, Memberless E e ∧ IsSet E e ∧
    ∃ w, IsSet E w ∧ ∀ y, E y w ↔ IsSet E y ∧ FiniteOrdinal E e y

/-- `(M, E)` is a model of the theory `T` of question 1. -/
def ModelT : Prop := Ext E ∧ TAxioms E

/-- `(M, E)` is a model of the theory of question 2: `T` with weak extensionality. -/
def ModelTU : Prop := WeakExt E ∧ TAxioms E

end Structures

/-- A theory, given by its class of models, is consistent: it has a (nonempty) model. -/
def Consistent (Model : ∀ {M : Type}, (M → M → Prop) → Prop) : Prop :=
  ∃ (M : Type) (_ : Nonempty M) (E : M → M → Prop), Model E

/-- Question 1 and question 2. -/
theorem main :
    (Consistent ModelNF → Consistent ModelZF → Consistent ModelT) ∧
    (Consistent ModelNFU → Consistent ModelZFU → Consistent ModelTU) := by
  sorry

end OMA.S_mo_353428
