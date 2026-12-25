import Mathlib

/-!
# Quiver algebras whose modules have a distributive submodule lattice

Source: https://mathoverflow.net/questions/412326
Credit: @SirMacke

The source asks for a classification, by quiver and relations, of the finite-dimensional quiver algebras
`A = kQ/I` such that every indecomposable right `A`-module has a distributive submodule lattice. It gives
no expected answer. `main` states a complete answer for every field `k`, every finite quiver `Q` and
every admissible ideal `I`: the condition holds if and only if

* `(Q, I)` is special biserial: at most two arrows start and at most two arrows end at each vertex, and
  for each arrow `b` there is at most one arrow `a` with `ab ∉ I` and at most one arrow `c` with `bc ∉ I`;
* every string of `(Q, I)` from a vertex to the same vertex is a directed path or the inverse of one.

Conventions. Paths are composed from left to right, so `ab` means first `a`, then `b`, which is the
convention for right modules. `IsQuiverAlgebra ρ` says that the map `ρ` from paths to `A` induces an
isomorphism `kQ/I ≅ A` with `I` admissible (`J ^ m ⊆ I ⊆ J ^ 2`, where `J` is the arrow ideal). Modules are
finitely generated, as usual for finite-dimensional algebras. Right `A`-modules are `Aᵐᵒᵖ`-modules.

A string is a walk along arrows and inverse arrows that never uses an arrow and its inverse in succession,
and in which every directed piece is a free path. A path is free if modulo `I` it is not a linear
combination of other paths. So the paths in `I` are not free, and neither are the two sides of a
commutativity relation `p - c q`; this is the usual notion of a string for special biserial algebras.
-/

namespace OMA.S_mo_412326

open Quiver

universe u

section Definitions

variable {k V A : Type u} [Field k] [Fintype V] [Quiver.{u} V] [Ring A] [Algebra k A]

/-- The map `ρ`, sending each path of the quiver `V` to an element of `A`, presents `A` as `kQ/I` with `I`
an admissible ideal of the path algebra `kQ`. -/
def IsQuiverAlgebra (k : Type u) [Field k] [Algebra k A] (ρ : ∀ {a b : V}, Path a b → A) : Prop :=
  -- `ρ` respects the multiplication and the unit of the path algebra
  (∀ (a b c : V) (p : Path a b) (q : Path b c), ρ p * ρ q = ρ (p.comp q)) ∧
  (∀ (a b c d : V) (p : Path a b) (q : Path c d), b ≠ c → ρ p * ρ q = 0) ∧
  (∑ v : V, ρ (Path.nil : Path v v) = 1) ∧
  -- the induced map `kQ → A` is surjective
  (Submodule.span k {x : A | ∃ (a b : V) (p : Path a b), x = ρ p} = ⊤) ∧
  -- its kernel `I` contains all paths of length at least `m`, for some `m`
  (∃ m : ℕ, ∀ (a b : V) (p : Path a b), m ≤ p.length → ρ p = 0) ∧
  -- and every element of `I` is a combination of paths of length at least `2`
  (∀ c : (Σ a b : V, Path a b) →₀ k, (c.sum fun p r => r • ρ p.2.2) = 0 →
    ∀ (a b : V) (p : Path a b), p.length ≤ 1 → c ⟨a, b, p⟩ = 0)

/-- `(Q, I)` is special biserial. -/
def IsSpecialBiserial (ρ : ∀ {a b : V}, Path a b → A) : Prop :=
  (∀ v : V, Nat.card (Σ w : V, (v ⟶ w)) ≤ 2) ∧
  (∀ v : V, Nat.card (Σ w : V, (w ⟶ v)) ≤ 2) ∧
  (∀ (v w : V) (b : v ⟶ w) (x y : Σ u : V, (u ⟶ v)),
    ρ (x.2.toPath.comp b.toPath) ≠ 0 → ρ (y.2.toPath.comp b.toPath) ≠ 0 → x = y) ∧
  (∀ (v w : V) (b : v ⟶ w) (x y : Σ u : V, (w ⟶ u)),
    ρ (b.toPath.comp x.2.toPath) ≠ 0 → ρ (b.toPath.comp y.2.toPath) ≠ 0 → x = y)

/-- A path is free if modulo `I` it is not a linear combination of the other paths. -/
def IsFree (k : Type u) [Field k] [Algebra k A] (ρ : ∀ {a b : V}, Path a b → A) {a b : V}
    (p : Path a b) : Prop :=
  ρ p ∉ Submodule.span k {x : A | ∃ q : Path a b, q ≠ p ∧ x = ρ q}

/-- A path of the quiver, as a walk. -/
def direct {a b : V} (p : Path a b) : Path (V := Symmetrify V) a b := Symmetrify.of.mapPath p

/-- The inverse of a path of the quiver, as a walk. -/
def inverse {a b : V} (p : Path a b) : Path (V := Symmetrify V) b a := (direct p).reverse

/-- `s` is a piece of the walk `w`. -/
def IsPiece {a b c d : V} (s : Path (V := Symmetrify V) c d) (w : Path (V := Symmetrify V) a b) : Prop :=
  ∃ (x : Path (V := Symmetrify V) a c) (y : Path (V := Symmetrify V) d b), w = (x.comp s).comp y

/-- The walk `w` is a string of `(Q, I)`. -/
def IsString (k : Type u) [Field k] [Algebra k A] (ρ : ∀ {a b : V}, Path a b → A) {a b : V}
    (w : Path (V := Symmetrify V) a b) : Prop :=
  (∀ (c d : V) (e : c ⟶ d), ¬ IsPiece ((direct e.toPath).comp (inverse e.toPath)) w ∧
    ¬ IsPiece ((inverse e.toPath).comp (direct e.toPath)) w) ∧
  (∀ (c d : V) (p : Path c d), IsPiece (direct p) w ∨ IsPiece (inverse p) w → IsFree k ρ p)

/-- The module `M` is indecomposable. -/
def IsIndecomposable (R M : Type u) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧ ∀ U W : Submodule R M, IsCompl U W → U = ⊥ ∨ W = ⊥

/-- The submodule lattice of `M` is distributive. -/
def HasDistributiveSubmodules (R M : Type u) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ U W X : Submodule R M, U ⊓ (W ⊔ X) = (U ⊓ W) ⊔ (U ⊓ X)

end Definitions

theorem main : ∀ (k V A : Type u) [Field k] [Fintype V] [Quiver.{u} V] [∀ a b : V, Finite (a ⟶ b)]
    [Ring A] [Algebra k A] (ρ : ∀ {a b : V}, Path a b → A), IsQuiverAlgebra k ρ →
    ((∀ (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M],
        IsIndecomposable Aᵐᵒᵖ M → HasDistributiveSubmodules Aᵐᵒᵖ M) ↔
      IsSpecialBiserial ρ ∧
        ∀ (v : V) (w : Path (V := Symmetrify V) v v), IsString k ρ w →
          ∃ p : Path v v, w = direct p ∨ w = inverse p) := by
  sorry

end OMA.S_mo_412326
