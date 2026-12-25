import Mathlib

/-!
# The Bourgain-Rudnick restriction conjecture on the four-dimensional torus

Source: problem `bourgain-rudnick-restriction-four-torus` of Left to Solve.

For a compact smooth embedded hypersurface of the flat four-torus whose three principal curvatures
never vanish, is the square integral of an eigenfunction of the flat Laplacian over the
hypersurface bounded by a constant times its square integral over the torus, UNIFORMLY in the
eigenvalue and the eigenfunction?

Encoding of the eigenfunctions. On the flat torus, a smooth solution of the eigenvalue equation
with eigenvalue four times the square of the circle constant times `N` is exactly a FINITE linear
combination of the characters whose frequency vector has squared length `N`, so `ef` is that
combination and the hypotheses say the frequencies lie on that sphere of integer vectors. Because
the characters are orthonormal, the square integral over the torus is the sum of the squared
moduli of the coefficients, which is used directly on the right-hand side; this is the Parseval
identity, not an approximation, and it avoids integrating over the torus.

Encoding of the hypersurface. The conjecture is stated for a GRAPH piece: a compact set of the
first three coordinates, a smooth height function whose HESSIAN is nondegenerate there, and the
requirement that the graph is embedded in the torus, that is injective modulo the integer lattice.
This is equivalent to the conjecture for arbitrary such hypersurfaces and not a weakening: by
compactness every hypersurface with the stated curvature condition is a FINITE union of graph
pieces, each of them a compact smooth embedded hypersurface with boundary of the same kind - which
the entry explicitly allows - and the bound for a finite union follows from the bounds for its
pieces by adding them. For a graph, the second fundamental form is the Hessian divided by the
usual density, so all three principal curvatures are non-zero exactly when the Hessian is
nondegenerate. The surface measure is the density times the measure of the three coordinates,
written out.

`main` asserts the uniform bound; a proof of its negation is a hypersurface of this kind for which
no constant works.
-/

namespace OMA.S_bourgain_rudnick_restriction_four_torus

open MeasureTheory

/-- The `i`-th partial derivative. -/
noncomputable def pd {m : ℕ} (u : (Fin m → ℝ) → ℝ) (i : Fin m) (x : Fin m → ℝ) : ℝ :=
  fderiv ℝ u x (Pi.single i 1)

/-- The Hessian matrix. -/
noncomputable def hess (g : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 => pd (pd g j) i y

/-- The point of the four-torus above a point of the base. -/
noncomputable def lift (g : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : Fin 4 → ℝ := Fin.snoc y (g y)

/-- An eigenfunction: a finite combination of characters of one frequency sphere. -/
noncomputable def ef (F : Finset (Fin 4 → ℤ)) (c : (Fin 4 → ℤ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  ∑ k ∈ F, c k *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((∑ i : Fin 4, (k i : ℝ) * x i : ℝ) : ℂ))

/-- The restriction of an eigenfunction to a curved hypersurface is bounded by its norm, uniformly
in the eigenvalue. -/
theorem main :
    ∀ (K : Set (Fin 3 → ℝ)) (g : (Fin 3 → ℝ) → ℝ), IsCompact K → ContDiff ℝ (⊤ : ℕ∞) g →
      (∀ y ∈ K, (hess g y).det ≠ 0) →
      (∀ y ∈ K, ∀ z ∈ K,
        (∀ i : Fin 4, ∃ m : ℤ, lift g y i - lift g z i = (m : ℝ)) → y = z) →
        ∃ C : ℝ, ∀ (N : ℕ) (F : Finset (Fin 4 → ℤ)) (c : (Fin 4 → ℤ) → ℂ),
          (∀ k ∈ F, ∑ i : Fin 4, k i ^ 2 = (N : ℤ)) →
            (∫ y in K,
              ‖ef F c (lift g y)‖ ^ 2 * Real.sqrt (1 + ∑ i : Fin 3, pd g i y ^ 2)) ≤
              C * ∑ k ∈ F, ‖c k‖ ^ 2 := by
  sorry

end OMA.S_bourgain_rudnick_restriction_four_torus
