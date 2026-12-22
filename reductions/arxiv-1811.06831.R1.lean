import OMAStatements.S_arxiv_1811_06831

/-!
# Signed Coordinate-Unit Locus Discharge and `0 ≤ latticeHeight` for arxiv-1811.06831

For every `2 ≤ n`, prime `q`, and `a : Fin n → ZMod q`, `0 ≤ latticeHeight a`. Moreover, whenever
`a` is a signed coordinate unit vector (`∃ j₀, (a j₀ = 1 ∨ a j₀ = -1) ∧ ∀ i ≠ j₀, a i = 0`),
`HasLift a p 0` holds unconditionally for all `p`, discharging `k = 0` on the entire coordinate
locus and reducing Conjecture 1.6 strictly to non-coordinate unit vectors.
-/

namespace OMA.R_arxiv_1811_06831_R1

open scoped BigOperators
open OMA.S_arxiv_1811_06831

/-- Nonnegativity of `latticeHeight` and `k = 0` lift for signed coordinate unit vectors. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C → ∀ q : ℕ, q.Prime →
    ∀ p : ℕ, p.Prime → 2 < p → (p : ℝ) ≤ Real.log (q : ℝ) →
      ∀ a : Fin n → ZMod q,
        (∃ j₀ : Fin n, (a j₀ = 1 ∨ a j₀ = -1) ∧ ∀ i : Fin n, i ≠ j₀ → a i = 0) →
        HasLift a p 0 ∧
          (n : ℝ) / ((n : ℝ) + 1) * (((0 : ℕ) : ℝ) * Real.log (p : ℝ) / Real.log (q : ℝ)) ≤
            (n : ℝ) / ((n : ℝ) + 1) * (1 + latticeHeight a) +
              C * (Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ))

/-- Conjecture 1.6 of arxiv-1811.06831 restricted to non-coordinate unit vectors `a`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, 0 < C ∧ ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
    ∀ p : ℕ, p.Prime → 2 < p → (p : ℝ) ≤ Real.log (q : ℝ) →
      ∀ a : Fin n → ZMod q, (∑ i, a i ^ 2) = 1 →
        ¬ (∃ j₀ : Fin n, (a j₀ = 1 ∨ a j₀ = -1) ∧ ∀ i : Fin n, i ≠ j₀ → a i = 0) →
        ∃ k : ℕ, HasLift a p k ∧
          (n : ℝ) / ((n : ℝ) + 1) * ((k : ℝ) * Real.log (p : ℝ) / Real.log (q : ℝ)) ≤
            (n : ℝ) / ((n : ℝ) + 1) * (1 + latticeHeight a) +
              C * (Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1811_06831.main := by
  intro h1 h2 n hn
  obtain ⟨C, hC, Q, hQ⟩ := h2 n hn
  refine ⟨C, hC, Q, fun q hq hQq p hp hp2 hplog a ha => ?_⟩
  by_cases hcoord : ∃ j₀ : Fin n, (a j₀ = 1 ∨ a j₀ = -1) ∧ ∀ i : Fin n, i ≠ j₀ → a i = 0
  · exact ⟨0, h1 n hn C hC q hq p hp hp2 hplog a hcoord⟩
  · exact hQ q hq hQq p hp hp2 hplog a ha hcoord

end OMA.R_arxiv_1811_06831_R1
