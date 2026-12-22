import OMAReductions.R_mo_23163_R1

/-!
# Reduction of mo-23163.R1.H2 via non-constancy and positive total degree `1 ≤ p.totalDegree`

Whenever `(finSuccEquiv ℤ n p).natDegree ≠ 0`, `p` cannot be a constant polynomial `C c`, hence
`p ≠ 0` and `1 ≤ p.totalDegree`.
-/

namespace OMA.R_mo_23163_R1_H2_R1

open MvPolynomial

/-- Positive `X 0`-degree under `finSuccEquiv ℤ n` forces `p ≠ 0`, `1 ≤ p.totalDegree`, and `p ≠ C c`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℤ),
    (finSuccEquiv ℤ n p).natDegree ≠ 0 →
    p ≠ 0 ∧ 1 ≤ p.totalDegree ∧ ∀ c : ℤ, p ≠ C c

/-- Tube hypersurface resultant existence equipped with `p ≠ 0`, `1 ≤ p.totalDegree`, and `∀ c, p ≠ C c`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (a : Fin (n + 1) → ℝ), a (Fin.last n) = 1 →
    (∀ i, IsAlgebraic ℚ (a i)) → ∀ p : MvPolynomial (Fin (n + 1)) ℤ,
    p ≠ 0 → 1 ≤ p.totalDegree → (∀ c : ℤ, p ≠ C c) →
    Irreducible p → (finSuccEquiv ℤ n p).natDegree ≠ 0 →
    (∃ e ∈ (eval₂ (Int.castRingHom (MvPolynomial (Fin (n + 1)) ℝ))
      (fun i => X i + C (a i)) (homogeneousComponent p.totalDegree p)).support,
      3 * e.degree ≤ p.totalDegree) →
    ∃ q : MvPolynomial (Fin (n + 1)) ℤ,
      Polynomial.resultant (finSuccEquiv ℤ n p) (finSuccEquiv ℤ n q) ≠ 0 ∧
      ∀ y : Fin (n + 1) → ℤ,
        (∀ i, |(y i : ℝ) - a i * (y (Fin.last n) : ℝ)| ≤ 1) →
        eval y p = 0 → eval y q = 0

theorem main : H1 → H2 → OMA.R_mo_23163_R1.H2 := by
  intro h1 h2 n hn a ha halg p hirr hdeg hmult
  obtain ⟨hp0, htd1, hnc⟩ := h1 n p hdeg
  exact h2 n hn a ha halg p hp0 htd1 hnc hirr hdeg hmult

end OMA.R_mo_23163_R1_H2_R1
