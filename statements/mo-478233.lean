import Mathlib

/-!
# Which shapes can roll down a tailor-made curve without jumping off?

Source: https://mathoverflow.net/questions/478233
Credit: @SirMacke

The source asks for non-circular shapes, with curves, such that the shape rolls down the curve under
(1) gravity, (2) a normal force at the contact point which keeps the shape from crossing the curve,
(3) a friction force at the contact point which prevents slipping, without ever jumping off and
without chaotic behaviour; and for a mathematical description of the curves in terms of the shape.
It doubts that an ellipse can do this. An answer is a non-circular shape with a curve and a proof.

The answer stated here. Let the boundary of a homogeneous shape be `r = ρ(χ)` in polar coordinates
about its centre of mass, with `ρ` continuously differentiable and `|ρ'| ≤ ρ / 4`. For every slope
angle `0 < α ≤ π/4` the shape rolls down the explicit curve `road ρ α`, the curve on which the centre
of mass moves along a straight line of slope angle `α`. This covers every ellipse with semi-axes
`b < a`, `a² - b² ≤ a b / 2` (that is `a / b ≤ (1 + √17) / 4 = 1.28…`), and these are not discs.
The class is a sufficient one: nothing is claimed about the shapes outside it.

Conventions. The vertical plane is `ℂ`, gravity points to `-I`, and the mass is 1 (it cancels).
"Rolls down without jumping" is for all times: contact at every time `t`, with strictly positive
normal force, while the height tends to `-∞`. "Not chaotic" means: the motion is given for every
initial contact point and every initial velocity, and two motions with nearby initial data separate
at most linearly in time (no exponential sensitivity).
Not claimed: that the motion with given initial data is unique, and anything about other placements
of the shape on the curve. Friction may be as large as needed, as in the source.
-/

namespace OMA.S_mo_478233

open Complex Filter MeasureTheory

/-- Centre of mass of the homogeneous shape `B`. -/
noncomputable def centroid (B : Set ℂ) : ℂ := ⨍ z in B, z

/-- Moment of inertia per unit mass of the homogeneous shape `B` about its centre of mass. -/
noncomputable def gyrationSq (B : Set ℂ) : ℝ := ⨍ z in B, ‖z - centroid B‖ ^ 2

/-- The planar cross product (torque). -/
def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- The shape `B` moved rigidly: centre of mass at `G`, rotated by the angle `θ`. -/
def placed (B : Set ℂ) (G : ℂ) (θ : ℝ) : Set ℂ :=
  (fun z => G + exp (θ * I) * (z - centroid B)) '' B

/-- A regular continuously differentiable curve, which is a graph over the whole horizontal axis. -/
structure IsCurve (c : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ 1 c
  forward : ∀ s, 0 < (deriv c s).re
  left : Tendsto (fun s => (c s).re) atBot atBot
  right : Tendsto (fun s => (c s).re) atTop atTop

/-- The unit tangent of the curve. The upward unit normal is `I * tangent c s`. -/
noncomputable def tangent (c : ℝ → ℂ) (s : ℝ) : ℂ := deriv c s / ‖deriv c s‖

/-- The points on the curve or below it. -/
def below (c : ℝ → ℂ) : Set ℂ := {z | ∃ s, z.re = (c s).re ∧ z.im ≤ (c s).im}

/-- Rolling motion of the homogeneous shape `B` on the curve `c`, at all times and without losing
contact: `G t` is the centre of mass, `θ t` the rotation angle, `c (σ t)` the contact point. -/
structure RollsOn (B : Set ℂ) (g : ℝ) (c : ℝ → ℂ) (G : ℝ → ℂ) (θ σ : ℝ → ℝ) : Prop where
  smoothG : ContDiff ℝ 2 G
  smoothθ : ContDiff ℝ 2 θ
  smoothσ : ContDiff ℝ 1 σ
  /-- The shape touches the curve in the contact point and is above the curve everywhere else. -/
  contact : ∀ t, placed B (G t) (θ t) ∩ below c = {c (σ t)}
  /-- The point of the shape at the contact point has velocity zero. -/
  noSlip : ∀ t, deriv G t + deriv θ t * I * (c (σ t) - G t) = 0
  /-- Newton's equations for the centre of mass and for the rotation, with a normal force `N > 0`
  (the curve only pushes) and a friction force `f` at the contact point. -/
  newton : ∀ t, ∃ N f : ℝ, 0 < N ∧
    deriv (deriv G) t = -(g * I) + (N * (I * tangent c (σ t)) + f * tangent c (σ t)) ∧
    gyrationSq B * deriv (deriv θ) t =
      cross (c (σ t) - G t) (N * (I * tangent c (σ t)) + f * tangent c (σ t))

/-- `B` rolls down the curve `c`, never jumps off, and is not chaotic. The motions are indexed by
the initial data `p = (initial contact parameter, its initial rate of change)`. -/
def RollsDown (B : Set ℂ) (g : ℝ) (c : ℝ → ℂ) : Prop :=
  IsCurve c ∧ Tendsto (fun s => (c s).im) atTop atBot ∧
  ∃ (G : ℝ × ℝ → ℝ → ℂ) (θ σ : ℝ × ℝ → ℝ → ℝ),
    (∀ p, RollsOn B g c (G p) (θ p) (σ p) ∧ σ p 0 = p.1 ∧ deriv (σ p) 0 = p.2 ∧
      Tendsto (fun t => (G p t).im) atTop atBot ∧
      (0 ≤ p.2 → StrictAntiOn (fun t => (G p t).im) (Set.Ici 0))) ∧
    ∀ p : ℝ × ℝ, 0 < p.2 → ∃ K δ : ℝ, 0 < δ ∧ ∀ q, dist q p < δ → ∀ t, 0 ≤ t →
      ‖G q t - G p t‖ + |θ q t - θ p t| ≤ K * (1 + t) * dist q p

/-- The shape with boundary `r = ρ(χ)` in polar coordinates. -/
def polarShape (ρ : ℝ → ℝ) : Set ℂ := {z | ‖z‖ ≤ ρ (arg z)}

/-- The tailor-made curve: the point at distance `ρ φ` perpendicularly below the line of slope
angle `α`, at arc length `∫₀^φ ρ` along this line. -/
noncomputable def road (ρ : ℝ → ℝ) (α : ℝ) (φ : ℝ) : ℂ :=
  exp (-(α * I)) * (((∫ u in (0 : ℝ)..φ, ρ u : ℝ) : ℂ) - I * ρ φ)

/-- The shapes of the theorem: polar radius about the centre of mass with `|ρ'| ≤ ρ / 4`. -/
structure Admissible (ρ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 ρ
  periodic : Function.Periodic ρ (2 * Real.pi)
  pos : ∀ χ, 0 < ρ χ
  slope : ∀ χ, |deriv ρ χ| ≤ ρ χ / 4
  centred : centroid (polarShape ρ) = 0

/-- The solid ellipse with semi-axes `a` and `b`. -/
def ellipse (a b : ℝ) : Set ℂ := {z | (z.re / a) ^ 2 + (z.im / b) ^ 2 ≤ 1}

/-- The polar radius of the ellipse about its centre. -/
noncomputable def ellipseRadius (a b χ : ℝ) : ℝ :=
  1 / √((Real.cos χ / a) ^ 2 + (Real.sin χ / b) ^ 2)

theorem main :
    (∀ ρ : ℝ → ℝ, Admissible ρ → ∀ g α : ℝ, 0 < g → 0 < α → α ≤ Real.pi / 4 →
      RollsDown (polarShape ρ) g (road ρ α)) ∧
    ∀ a b : ℝ, 0 < b → b < a → a ^ 2 - b ^ 2 ≤ a * b / 2 →
      (∀ (z : ℂ) (r : ℝ), ellipse a b ≠ Metric.closedBall z r) ∧
      Admissible (ellipseRadius a b) ∧ ellipse a b = polarShape (ellipseRadius a b) ∧
      ∀ g α : ℝ, 0 < g → 0 < α → α ≤ Real.pi / 4 →
        RollsDown (ellipse a b) g (road (ellipseRadius a b) α) := by
  sorry

end OMA.S_mo_478233
