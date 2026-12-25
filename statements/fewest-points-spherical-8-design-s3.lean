import Mathlib

/-!
# Fewest points in a spherical eight-design on the three-sphere

Source: problem `fewest-points-spherical-8-design-s3` of Left to Solve.

A finite set of distinct points on the unit sphere of four-space is a spherical design of strength
eight when the average of every real polynomial in four variables of total degree at most eight
over the set equals its average over the sphere. The entry asks for the least number of points of
such a design and, in the yes-or-no form stated here, whether that least number is ninety-five.

Encoding. Points live in four-dimensional Euclidean space, whose norm is the Euclidean one, so the
sphere condition is written directly with that norm; a finite SET gives distinctness for free. The
average over the sphere is the integral against the three-dimensional Hausdorff measure restricted
to the unit sphere, normalized by the total mass of that measure, which is how the normalized
surface measure is available here; polynomials are evaluated by reading a point as the tuple of
its coordinates.

`main` asserts both halves of the equality: some design of strength eight has exactly ninety-five
points, and every design of strength eight has at least ninety-five. Prove or disprove; disproving
either half settles the yes-or-no question negatively.
-/

namespace OMA.S_fewest_points_spherical_8_design_s3

/-- The surface measure of the unit sphere of four-space. -/
noncomputable def sm : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 4)) :=
  (MeasureTheory.Measure.hausdorffMeasure 3).restrict (Metric.sphere 0 1)

/-- The finite set is a spherical design of the given strength. -/
def IsDesign (t : ℕ) (X : Finset (EuclideanSpace ℝ (Fin 4))) : Prop :=
  (∀ x ∈ X, ‖x‖ = 1) ∧
    ∀ p : MvPolynomial (Fin 4) ℝ, p.totalDegree ≤ t →
      (X.card : ℝ)⁻¹ * ∑ x ∈ X, MvPolynomial.eval (fun i => x i) p =
        (sm Set.univ).toReal⁻¹ * ∫ x, MvPolynomial.eval (fun i => x i) p ∂sm

/-- The least number of points of a spherical eight-design on the three-sphere is ninety-five. -/
theorem main :
    (∃ X : Finset (EuclideanSpace ℝ (Fin 4)), IsDesign 8 X ∧ X.card = 95) ∧
      ∀ X : Finset (EuclideanSpace ℝ (Fin 4)), IsDesign 8 X → 95 ≤ X.card := by
  sorry

end OMA.S_fewest_points_spherical_8_design_s3
