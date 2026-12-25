import Mathlib

/-!
# Jacobians of pointed curves

Source: https://mathoverflow.net/questions/317544
Credit: @SirMacke

Stanley Yao Xiao asks: do there exist Jacobian abelian varieties `A` defined over a number field
`K`, of dimension `g > 1`, such that for all algebraic curves `Y` defined over `K` with `Jac(Y)`
isomorphic to `A` over `K`, `Y` has no `K`-rational point?

Conventions.
* A curve over `K` is a smooth, proper, geometrically connected scheme of relative dimension `1`
  over `Spec K` (for curves over a field, proper and projective are the same).
* An abelian variety over `K` of dimension `g` is a commutative group scheme over `Spec K` that is
  smooth of relative dimension `g`, proper and geometrically connected.
* The curves in the question need not have a rational point, so the Jacobian cannot be described
  with an Abel-Jacobi map `Y ⟶ J` attached to a base point. We use the base-point-free form of its
  Albanese universal property. The Jacobian carries the difference map
  `δ : Y × Y ⟶ J`, `(x, y) ↦ [x - y]`, which is defined over `K` even when `Y(K)` is empty. It
  satisfies `δ(x, y) + δ(y, z) = δ(x, z)`, and every morphism `ψ : Y × Y ⟶ B` to an abelian variety
  satisfying the same identity is `g ∘ δ` for a unique homomorphism `g : J ⟶ B`. If `Y` has a point
  `y₀`, then `ψ` is recovered from `f = ψ(-, y₀)` by `ψ(x, y) = f(x) - f(y)`, so this is the usual
  universal property of `Y ⟶ J`, `x ↦ [x - y₀]`. In general the two agree by Galois descent, since
  `g` is unique. The property determines `(J, δ)` up to unique isomorphism, and it is invariant
  under isomorphisms of `J`, so "`Jac(Y)` is isomorphic to `A` over `K`" says exactly that `A`
  has the property for some `δ`.
* A `K`-rational point of `Y` is a section of `Y ⟶ Spec K`, that is, a morphism from the terminal
  object `𝟙_` of schemes over `Spec K`.

The theorem states the affirmative answer to the question.
-/

namespace OMA.S_mo_317544

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

/-- Schemes over `Spec K`. -/
abbrev SchemeOver (K : Type u) [Field K] :=
  Over (Spec (CommRingCat.of K))

/-- Commutative group schemes over `Spec K`; morphisms are homomorphisms over `K`. -/
abbrev GroupScheme (K : Type u) [Field K] :=
  CommGrp (SchemeOver K)

/-- `A` is an abelian variety over `K` of dimension `g`. -/
def IsAbelianVarietyOfDim {K : Type u} [Field K] (g : ℕ) (A : GroupScheme K) : Prop :=
  SmoothOfRelativeDimension g A.X.hom ∧ IsProper A.X.hom ∧ GeometricallyConnected A.X.hom

/-- `Y` is a smooth, projective, geometrically connected curve over `K`. -/
def IsCurve {K : Type u} [Field K] (Y : SchemeOver K) : Prop :=
  SmoothOfRelativeDimension 1 Y.hom ∧ IsProper Y.hom ∧ GeometricallyConnected Y.hom

/-- `ψ : Y × Y ⟶ B` satisfies `ψ(x, y) + ψ(y, z) = ψ(x, z)` for all `T`-valued points
`x, y, z` of `Y`, for every scheme `T` over `K`. -/
def IsDifferenceMap {K : Type u} [Field K] (Y : SchemeOver K) (B : GroupScheme K)
    (ψ : Y ⊗ Y ⟶ B.X) : Prop :=
  ∀ (T : SchemeOver K) (x y z : T ⟶ Y),
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift x y ≫ ψ) (CartesianMonoidalCategory.lift y z ≫ ψ) ≫ μ[B.X] =
    CartesianMonoidalCategory.lift x z ≫ ψ

/-- `J` is (isomorphic over `K` to) the Jacobian of the curve `Y`: `J` is an abelian variety with a
difference map `δ : Y × Y ⟶ J` through which every difference map from `Y × Y` to an abelian
variety factors by a unique homomorphism. No rational point of `Y` is needed. -/
def IsJacobianOf {K : Type u} [Field K] (Y : SchemeOver K) (J : GroupScheme K) : Prop :=
  (∃ d : ℕ, IsAbelianVarietyOfDim d J) ∧
  ∃ δ : Y ⊗ Y ⟶ J.X, IsDifferenceMap Y J δ ∧
    ∀ (B : GroupScheme K), (∃ d : ℕ, IsAbelianVarietyOfDim d B) →
      ∀ ψ : Y ⊗ Y ⟶ B.X, IsDifferenceMap Y B ψ →
        ∃! g : J ⟶ B, δ ≫ g.hom.hom.hom = ψ

theorem main :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (g : ℕ) (A : GroupScheme K),
      1 < g ∧ IsAbelianVarietyOfDim g A ∧
      (∃ Y : SchemeOver K, IsCurve Y ∧ IsJacobianOf Y A) ∧
      ∀ Y : SchemeOver K, IsCurve Y → IsJacobianOf Y A →
        IsEmpty (𝟙_ (SchemeOver K) ⟶ Y) := by
  sorry

end OMA.S_mo_317544
