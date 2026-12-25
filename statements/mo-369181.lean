import Mathlib

/-!
# Geodesics and potential function

Source: https://mathoverflow.net/questions/369181 (Bruno Peixoto)
Credit: @SirMacke

The source displays three equations on a manifold with metric g, in local coordinates:
  (1)  x'' + Γ(x', x') = 0,   (2)  (1) with g⁻¹ ∂V/∂x added,   (3)  (2) with g⁻¹ ∂R/∂x' added,
and asks what the potential and the dissipative term mean geometrically, and what the solutions of the two-point
boundary value problem are for (2) and (3), which are no longer geodesics in the strict sense.

The source gives no conjectured answer.  main states a precise one.  Everything is local, in a chart: U is an open
subset of ℝ^ι, g a smooth field of positive definite matrices, and x a C² curve in U on an open set I of times.
The Christoffel symbols are those of the Levi-Civita connection.  The kinetic energy is K = g(x', x')/2, the
normalization for which (2) is the equation of motion of K - V (the source writes K without the factor 1/2).

1. Boundary value problem, equation (3), any R.  On [t₀, t₁] the curve solves (3) if and only if, for every variation
   with fixed endpoints, the first variation of the action ∫ (K - V) equals the work ∫ ∂R/∂x' · η.
2. Boundary value problem, equation (2).  The solutions are exactly the critical points of the action ∫ (K - V) among
   curves with the same endpoints and the same time interval.  For V = 0 these are the geodesics.
3. Along solutions of (3) the energy K + V changes at the rate - x' · ∂R/∂x'.  For (2) it is constant.
4. Equation (2), modified metric on the same space.  Where V < e, a curve of energy e solves (2) if and only if,
   reparametrized by the time s with ds/dt = 2 (e - V), it is a geodesic of the Jacobi metric 2 (e - V) g.
   Such a reparametrization y always exists.
5. Equation (2), and (3) with R = c g(x', x') / 2: a modified metric in two more dimensions, valid at every energy.
   On U × ℝ² with coordinates (x, w, u) take the pseudo-Riemannian metric exp(c w) (g - 2 V dw²) + 2 dw du.
   Then x solves the equation if and only if (x(t), t, u(t)) is a geodesic, where - u is the action
   ∫ exp(c t) (K - V) dt.  For c = 0 this is equation (2).

Scope.  The question is open-ended, so this is one precise reading of it, not a claim quoted from the source.  For a
general R only 1 and 3 are stated, and no metric description is claimed.  Existence and uniqueness of solutions of the
boundary value problem are not treated.  The global topology of the manifold plays no role in these local statements.
-/

open Set
open scoped ContDiff

namespace OMA.S_mo_369181

section Definitions

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The partial derivative of f in the coordinate i. -/
noncomputable def pd (i : ι) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := fderiv ℝ f x (Pi.single i 1)

/-- A smooth pseudo-Riemannian metric on U. -/
structure IsPseudoMetric (g : (ι → ℝ) → Matrix ι ι ℝ) (U : Set (ι → ℝ)) : Prop where
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U
  symm : ∀ x ∈ U, (g x).IsSymm
  nondeg : ∀ x ∈ U, IsUnit (g x).det

/-- A smooth Riemannian metric on U. -/
structure IsMetric (g : (ι → ℝ) → Matrix ι ι ℝ) (U : Set (ι → ℝ)) : Prop where
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U
  posDef : ∀ x ∈ U, (g x).PosDef

/-- The Christoffel symbol Γ^j_{ik} of g. -/
noncomputable def christoffel (g : (ι → ℝ) → Matrix ι ι ℝ) (j i k : ι) (x : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ l, (g x)⁻¹ j l *
    (pd i (fun y => g y l k) x + pd k (fun y => g y l i) x - pd l (fun y => g y i k) x)

/-- The equation x''^j + Γ^j_{ik} x'^i x'^k + g^{ji} F_i(x, x') = 0 at time t. -/
def Equation (g : (ι → ℝ) → Matrix ι ι ℝ) (F : (ι → ℝ) → (ι → ℝ) → ι → ℝ) (x : ℝ → ι → ℝ) (t : ℝ) : Prop :=
  ∀ j, deriv (deriv x) t j + ∑ i, ∑ k, christoffel g j i k (x t) * deriv x t i * deriv x t k
    + ∑ i, (g (x t))⁻¹ j i * F (x t) (deriv x t) i = 0

/-- Equation (1): geodesics. -/
def Equation1 (g : (ι → ℝ) → Matrix ι ι ℝ) : (ℝ → ι → ℝ) → ℝ → Prop :=
  Equation g (fun _ _ _ => 0)

/-- Equation (2): a potential V. -/
def Equation2 (g : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) : (ℝ → ι → ℝ) → ℝ → Prop :=
  Equation g (fun x _ i => pd i V x)

/-- Equation (3): a potential V and a dissipation term R. -/
def Equation3 (g : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (R : (ι → ℝ) → (ι → ℝ) → ℝ) :
    (ℝ → ι → ℝ) → ℝ → Prop :=
  Equation g (fun x v i => pd i V x + pd i (R x) v)

/-- The kinetic energy g(v, v) / 2. -/
noncomputable def kinetic (g : (ι → ℝ) → Matrix ι ι ℝ) (x v : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, g x i j * v i * v j

/-- The action of the curve x on [t₀, t₁]. -/
noncomputable def action (g : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (t₀ t₁ : ℝ) (x : ℝ → ι → ℝ) : ℝ :=
  ∫ t in t₀..t₁, (kinetic g (x t) (deriv x t) - V (x t))

/-- The Jacobi metric 2 (e - V) g. -/
noncomputable def jacobi (g : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (e : ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  (2 * (e - V x)) • g x

/-- The metric exp(c w) (g - 2 V dw²) + 2 dw du, where w is the coordinate inr 0 and u is inr 1. -/
noncomputable def lift (g : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (c : ℝ) (z : ι ⊕ Fin 2 → ℝ) :
    Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (Real.exp (c * z (.inr 0)) • g (z ∘ Sum.inl)) 0 0
    !![-(2 * Real.exp (c * z (.inr 0)) * V (z ∘ Sum.inl)), 1; 1, 0]

/-- The curve (x(t), t, u(t)). -/
def lifted (x : ℝ → ι → ℝ) (u : ℝ → ℝ) (t : ℝ) : ι ⊕ Fin 2 → ℝ := Sum.elim (x t) ![t, u t]

end Definitions

theorem main : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : Set (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ)
    (V : (ι → ℝ) → ℝ) (R : (ι → ℝ) → (ι → ℝ) → ℝ) (I : Set ℝ) (x : ℝ → ι → ℝ),
    IsOpen U → IsMetric g U → ContDiffOn ℝ ∞ V U →
    ContDiffOn ℝ ∞ (fun p : (ι → ℝ) × (ι → ℝ) => R p.1 p.2) (U ×ˢ univ) →
    IsOpen I → ContDiffOn ℝ 2 x I → MapsTo x I U →
    -- 1. the boundary value problem for (3)
    (∀ t₀ t₁, t₀ < t₁ → Icc t₀ t₁ ⊆ I →
      ((∀ t ∈ Icc t₀ t₁, Equation3 g V R x t) ↔
        ∀ η : ℝ → ι → ℝ, ContDiff ℝ ∞ η → η t₀ = 0 → η t₁ = 0 →
          HasDerivAt (fun ε : ℝ => action g V t₀ t₁ (fun t => x t + ε • η t))
            (∫ t in t₀..t₁, ∑ i, pd i (R (x t)) (deriv x t) * η t i) 0)) ∧
    -- 2. the boundary value problem for (2)
    (∀ t₀ t₁, t₀ < t₁ → Icc t₀ t₁ ⊆ I →
      ((∀ t ∈ Icc t₀ t₁, Equation2 g V x t) ↔
        ∀ η : ℝ → ι → ℝ, ContDiff ℝ ∞ η → η t₀ = 0 → η t₁ = 0 →
          HasDerivAt (fun ε : ℝ => action g V t₀ t₁ (fun t => x t + ε • η t)) 0 0)) ∧
    -- 3. the energy balance
    (∀ t ∈ I, Equation3 g V R x t →
      HasDerivAt (fun s => kinetic g (x s) (deriv x s) + V (x s))
        (-∑ i, pd i (R (x t)) (deriv x t) * deriv x t i) t) ∧
    -- 4. solutions of (2) with energy e are the geodesics of the Jacobi metric
    (∀ e : ℝ, (∀ t ∈ I, V (x t) < e) → (∀ t ∈ I, kinetic g (x t) (deriv x t) + V (x t) = e) →
      IsMetric (jacobi g V e) {p ∈ U | V p < e} ∧
      (∀ (s : ℝ → ℝ) (J : Set ℝ) (y : ℝ → ι → ℝ), (∀ t ∈ I, HasDerivAt s (2 * (e - V (x t))) t) →
        IsOpen J → MapsTo s I J → ContDiffOn ℝ 2 y J → (∀ t ∈ I, y (s t) = x t) →
        ∀ t ∈ I, (Equation2 g V x t ↔ Equation1 (jacobi g V e) y (s t))) ∧
      (I.OrdConnected → ∃ (s : ℝ → ℝ) (y : ℝ → ι → ℝ), (∀ t ∈ I, HasDerivAt s (2 * (e - V (x t))) t) ∧
        IsOpen (s '' I) ∧ ContDiffOn ℝ 2 y (s '' I) ∧ ∀ t ∈ I, y (s t) = x t)) ∧
    -- 5. solutions of (2), and of (3) with R = c g(x', x') / 2, are projections of geodesics
    (∀ c : ℝ, IsPseudoMetric (lift g V c) {z | z ∘ Sum.inl ∈ U} ∧
      ∀ u : ℝ → ℝ, (∀ t ∈ I, HasDerivAt u (-(Real.exp (c * t) * (kinetic g (x t) (deriv x t) - V (x t)))) t) →
        ∀ t ∈ I, (Equation3 g V (fun p v => c * kinetic g p v) x t ↔ Equation1 (lift g V c) (lifted x u) t)) := by
  sorry

end OMA.S_mo_369181
