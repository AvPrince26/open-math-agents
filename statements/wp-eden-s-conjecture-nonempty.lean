import Mathlib

/-!
# Eden's conjecture for nonempty global attractors

Source: https://en.wikipedia.org/wiki/Eden%27s_conjecture
Proposal: https://lefttosolve.com/p/wp-eden-s-conjecture-nonempty
Context: https://github.com/lefttosolve2/open-math-agents/issues/186993

Eden's conjecture (A. Eden, 1987/1989) asserts that for a smooth autonomous dynamical system
admitting a nonempty compact invariant global attractor `K`, the supremum of the local Lyapunov
dimensions over `x ∈ K` is achieved at a stationary point or an unstable periodic orbit embedded
in `K`.

This statement matches the catalogue conventions of `wp-eden-s-conjecture` (the global flow `φ`
of a `C¹` autonomous ODE `x' = f x` on `ℝⁿ`, finite-time Lyapunov exponents from the singular
values of `Dφᵗ(x)`, Kaplan–Yorke dimension `kaplanYorke`, local Lyapunov dimension
`limsup_{t → +∞} kaplanYorke (ftle φ t x)`, compact invariant uniformly attracting global
attractor `K`, and non-stationary Lyapunov-unstable periodic orbits), while explicitly requiring
`K.Nonempty` inside `IsGlobalAttractor` to exclude the vacuous empty-set counterexample of
`wp-eden-s-conjecture`.

Note: The unrestricted form of Eden's conjecture for nonempty compact global attractors was
disproved by Matthew J. Colbrook (September 2026, doi:10.5281/zenodo.22883032) via an explicit
flow on `ℝ⁵` whose maximal local Lyapunov dimension is attained on an invariant two-torus
carrying an irrational linear flow rather than at any equilibrium or periodic orbit.

Credit: @yhay81
-/

namespace OMA.S_wp_eden_s_conjecture_nonempty

open Filter Metric

/-- The phase space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Matrix of a continuous linear endomorphism of `ℝⁿ` in the standard orthonormal basis. -/
noncomputable def mat {n : ℕ} (L : E n →L[ℝ] E n) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (L : E n →ₗ[ℝ] E n)

/-- Finite-time Lyapunov exponents `LEᵢ(t, x) = (1 / t) log σᵢ(Dφᵗ(x))` (unordered). -/
noncomputable def ftle {n : ℕ} (φ : ℝ → E n → E n) (t : ℝ) (x : E n) (i : Fin n) : ℝ :=
  Real.log ((Matrix.isHermitian_conjTranspose_mul_self (mat (fderiv ℝ (φ t) x))).eigenvalues i)
    / (2 * t)

/-- Sum of the `m` largest entries of `lam` (equal to `0` for `m = 0`). -/
noncomputable def topSum {n : ℕ} (lam : Fin n → ℝ) (m : ℕ) : ℝ :=
  ⨆ s : {s : Finset (Fin n) // s.card = m}, ∑ i ∈ s.1, lam i

/-- Kaplan–Yorke dimension of the family `lam`. -/
noncomputable def kaplanYorke {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  sSup {d : ℝ | 0 ≤ d ∧ d ≤ n ∧
    0 ≤ topSum lam ⌊d⌋₊ + (d - ⌊d⌋₊) * (topSum lam (⌊d⌋₊ + 1) - topSum lam ⌊d⌋₊)}

/-- Local Lyapunov dimension of the flow `φ` at `x`. -/
noncomputable def localLyapunovDim {n : ℕ} (φ : ℝ → E n → E n) (x : E n) : ℝ :=
  limsup (fun t : ℝ => kaplanYorke (ftle φ t x)) atTop

/-- `K` is a nonempty global attractor of `φ`: nonempty, compact, forward-invariant, and
uniformly attracting every bounded set. -/
def IsGlobalAttractor {n : ℕ} (φ : ℝ → E n → E n) (K : Set (E n)) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ (∀ t : ℝ, 0 ≤ t → φ t '' K = K) ∧
    ∀ B : Set (E n), Bornology.IsBounded B → ∀ ε : ℝ, 0 < ε →
      ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ y ∈ B, infDist (φ t y) K < ε

/-- The orbit of `x` under `φ`. -/
def orbit {n : ℕ} (φ : ℝ → E n → E n) (x : E n) : Set (E n) :=
  Set.range fun t : ℝ => φ t x

/-- `x` lies on an unstable periodic orbit: non-stationary, periodic, and not Lyapunov stable. -/
def OnUnstablePeriodicOrbit {n : ℕ} (f : E n → E n) (φ : ℝ → E n → E n) (x : E n) : Prop :=
  f x ≠ 0 ∧ (∃ T : ℝ, 0 < T ∧ φ T x = x) ∧
    ¬ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y : E n, infDist y (orbit φ x) < δ →
      ∀ t : ℝ, 0 ≤ t → infDist (φ t y) (orbit φ x) < ε

theorem main : ∀ (n : ℕ) (f : E n → E n) (φ : ℝ → E n → E n) (K : Set (E n)), ContDiff ℝ 1 f → (∀ x, φ 0 x = x) → (∀ s t x, φ (s + t) x = φ s (φ t x)) → (∀ t x, HasDerivAt (fun s => φ s x) (f (φ t x)) t) → IsGlobalAttractor φ K → ∃ x ∈ K, (f x = 0 ∨ OnUnstablePeriodicOrbit f φ x) ∧ localLyapunovDim φ x = sSup (localLyapunovDim φ '' K) := by sorry

end OMA.S_wp_eden_s_conjecture_nonempty
