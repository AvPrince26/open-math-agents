import Mathlib

/-!
# Existence (linear) parabolic second order system in non-divergence form

Source: https://mathoverflow.net/questions/302541
Credit: @SirMacke

The source asks for a theorem giving existence and uniqueness of solutions
`u ∈ L²(0,T; H²(Ω)) ∩ H¹(0,T; L²(Ω))`, with the corresponding a priori estimate, of
`∂ₜ uᵢ = ∑ⱼ aᵢⱼ(x,t) Δuⱼ` in `Ω × (0,T)`, `∂ₙ uᵢ = 0` on `∂Ω`, `uᵢ(0) = u₀ᵢ ∈ H¹(Ω)`,
where `Ω ⊂ ℝᵈ` is a bounded domain with smooth boundary, the system is parabolic in the sense of
Petrovskii and the only regularity assumed is `aᵢⱼ ∈ L²(0,T; H²(Ω)) ∩ H¹(0,T; L²(Ω))`; the case of
interest is `d ≤ 3`.  `main` is that theorem.

Conventions.
* A point of the cylinder is `(t, x) : ℝ × ℝᵈ`.  A function is in `L²(0,T; H²) ∩ H¹(0,T; L²)` iff it,
  its weak derivative in `t`, and its weak derivatives in `x` of order one and two are in
  `L²((0,T) × Ω)`.  Weak derivatives are tested against `C^∞` functions with compact support in the
  open set.
* Petrovskii: the roots `lam` of `det (lam I + |ξ|² a(t,x)) = 0` satisfy `Re lam ≤ -δ |ξ|²`, with one
  `δ > 0` for almost all `(t,x)`.
* For functions with two weak derivatives in `L²`, `∂ₙ u = 0` is equivalent to Green's identity
  `∫ (Δu φ + ∇u · ∇φ) = 0` for all `φ` smooth up to the boundary.
* The initial condition is the integration by parts formula in time against smooth `φ` vanishing for
  `t` near `T` (and beyond), not necessarily at `t = 0`.
* The constant of the a priori estimate may depend on everything except the data `u₀` and `u`.
* The source remarks that for `d ≤ 3` the coefficients are Hölder continuous "by embedding".  That is
  a remark on the hypotheses and not a further hypothesis, so it is not assumed here.  (For `d = 2, 3`
  the space-time class above also contains functions that are not Hölder continuous, so assuming
  Hölder continuity as well would give a different, weaker theorem.)
-/

namespace OMA.S_mo_302541

open MeasureTheory Set Topology
open scoped ContDiff

/-- `Ω` is locally the sublevel set of a smooth function with nonzero differential. -/
def HasSmoothBoundary {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ p ∈ frontier Ω, ∃ U ∈ 𝓝 p, ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ ∞ g ∧ g p = 0 ∧ fderiv ℝ g p ≠ 0 ∧ Ω ∩ U = {x | x ∈ U ∧ g x < 0}

/-- The space-time cylinder `(0,T) × Ω`. -/
def cyl {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) := Ioo 0 T ×ˢ Ω

/-- `g` is the weak derivative of `f` in the direction `v` on the open set `O`. -/
def IsWeakDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasureSpace V]
    (O : Set V) (v : V) (f g : V → ℝ) : Prop :=
  ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    ∫ z in O, f z * fderiv ℝ φ z v = - ∫ z in O, g z * φ z

/-- The `k`-th standard basis vector of `ℝᵈ`. -/
noncomputable def e {d : ℕ} (k : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1

/-- `u ∈ H¹(Ω)` with weak gradient `Du`. -/
structure IsH1 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (Du : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  memLp : MemLp u 2 (volume.restrict Ω)
  memLp_grad : ∀ k, MemLp (Du k) 2 (volume.restrict Ω)
  weak_grad : ∀ k, IsWeakDeriv Ω (e k) u (Du k)

/-- `u ∈ L²(0,T; H²(Ω)) ∩ H¹(0,T; L²(Ω))`, with weak derivatives `∂ₜu = ut`, `∂ₖu = Du k` and
`∂ₗ∂ₖu = D2u k l`. -/
structure IsParabolicSobolev {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (u ut : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Du : Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (D2u : Fin d → Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  memLp : MemLp u 2 (volume.restrict (cyl Ω T))
  memLp_t : MemLp ut 2 (volume.restrict (cyl Ω T))
  memLp_grad : ∀ k, MemLp (Du k) 2 (volume.restrict (cyl Ω T))
  memLp_hess : ∀ k l, MemLp (D2u k l) 2 (volume.restrict (cyl Ω T))
  weak_t : IsWeakDeriv (cyl Ω T) (1, 0) u ut
  weak_grad : ∀ k, IsWeakDeriv (cyl Ω T) (0, e k) u (Du k)
  weak_hess : ∀ k l, IsWeakDeriv (cyl Ω T) (0, e l) (Du k) (D2u k l)

/-- Uniform parabolicity in the sense of Petrovskii of `∂ₜ u = a Δu` on `(0,T) × Ω`. -/
def IsPetrovskii {d m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (a : Fin m → Fin m → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ z ∂(volume.restrict (cyl Ω T)),
    ∀ (ξ : EuclideanSpace ℝ (Fin d)) (lam : ℂ),
      (lam • (1 : Matrix (Fin m) (Fin m) ℂ) +
        Matrix.of fun i j => ((‖ξ‖ ^ 2 * a i j z : ℝ) : ℂ)).det = 0 → lam.re ≤ -δ * ‖ξ‖ ^ 2

/-- `u` (with its weak derivatives `ut`, `Du`, `D2u`) is a solution in
`L²(0,T; H²(Ω)) ∩ H¹(0,T; L²(Ω))` of the initial-boundary value problem with data `u₀`. -/
structure IsSolution {d m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (a : Fin m → Fin m → ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (u ut : Fin m → ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Du : Fin m → Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (D2u : Fin m → Fin d → Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  sobolev : ∀ i, IsParabolicSobolev Ω T (u i) (ut i) (Du i) (D2u i)
  equation : ∀ i, ∀ᵐ z ∂(volume.restrict (cyl Ω T)), ut i z = ∑ j, a i j z * ∑ k, D2u j k k z
  neumann : ∀ i, ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ →
    ∫ z in cyl Ω T, ((∑ k, D2u i k k z) * φ z + ∑ k, Du i k z * fderiv ℝ φ z (0, e k)) = 0
  initial : ∀ i, ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ →
    (∃ T' < T, ∀ t x, T' ≤ t → φ (t, x) = 0) →
    ∫ z in cyl Ω T, (u i z * fderiv ℝ φ z (1, 0) + ut i z * φ z) = - ∫ x in Ω, u₀ i x * φ (0, x)

theorem main : ∀ d : ℕ, 1 ≤ d → d ≤ 3 → ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
    IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → HasSmoothBoundary Ω →
    ∀ T : ℝ, 0 < T → ∀ (m : ℕ) (a : Fin m → Fin m → ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ i j, ∃ at' Da D2a, IsParabolicSobolev Ω T (a i j) at' Da D2a) →
    IsPetrovskii Ω T a →
    ∃ C : ℝ, ∀ (u₀ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
      (Du₀ : Fin m → Fin d → EuclideanSpace ℝ (Fin d) → ℝ), (∀ i, IsH1 Ω (u₀ i) (Du₀ i)) →
      (∃ u ut Du D2u, IsSolution Ω T a u₀ u ut Du D2u ∧
        ∑ i, ∫ z in cyl Ω T, (u i z ^ 2 + ut i z ^ 2 + ∑ k, Du i k z ^ 2 +
            ∑ k, ∑ l, D2u i k l z ^ 2) ≤
          C * ∑ i, ∫ x in Ω, (u₀ i x ^ 2 + ∑ k, Du₀ i k x ^ 2)) ∧
      (∀ u ut Du D2u u' ut' Du' D2u', IsSolution Ω T a u₀ u ut Du D2u →
        IsSolution Ω T a u₀ u' ut' Du' D2u' → ∀ i, u i =ᵐ[volume.restrict (cyl Ω T)] u' i) := by
  sorry

end OMA.S_mo_302541
