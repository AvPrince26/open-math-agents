import FormalConjectures.Wikipedia.PierceBirkhoff

/-!
# Unconditional `n = 0` Proof and Dimension Split (`1 ≤ n ≤ 2` vs. `3 ≤ n`) for Pierce–Birkhoff (`R1`)

Unconditionally proves `PierceBirkhoff.pierce_birkhoff_conjecture` for `n = 0`: every function
`f : (Fin 0 → ℝ) → ℝ` is constant and represented by `g _ _ = MvPolynomial.C (f Fin.elim0)`.

Splits the remaining `1 ≤ n` regime at Mahé's solved dimension threshold `n = 2`:
- `H1`: Dimensions `n = 1, 2` (Louis Mahé's theorem).
- `H2`: Dimensions `3 ≤ n` (the open regime).
-/

namespace OMA.R_PierceBirkhoff_pierce_birkhoff_conjecture_R1

open PierceBirkhoff

/-- Solved low-dimensional regime (`1 ≤ n ≤ 2`, Mahé's theorem). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 2 → ∀ f : (Fin n → ℝ) → ℝ, IsPiecewiseMvPolynomial f →
    ∃ (ι κ : Type) (g : ι → κ → MvPolynomial (Fin n) ℝ), Finite ι ∧ Finite κ ∧
      ∀ x, f x = ⨆ i, ⨅ j, MvPolynomial.eval x (g i j)

/-- Open higher-dimensional regime (`3 ≤ n`) of the Pierce–Birkhoff conjecture. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ f : (Fin n → ℝ) → ℝ, IsPiecewiseMvPolynomial f →
    ∃ (ι κ : Type) (g : ι → κ → MvPolynomial (Fin n) ℝ), Finite ι ∧ Finite κ ∧
      ∀ x, f x = ⨆ i, ⨅ j, MvPolynomial.eval x (g i j)

theorem main : H1 → H2 → type_of% @PierceBirkhoff.pierce_birkhoff_conjecture := by
  intro h1 h2 n f hf
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨PUnit, PUnit, fun _ _ => MvPolynomial.C (f Fin.elim0),
      inferInstance, inferInstance, fun x => ?_⟩
    have hx : x = Fin.elim0 := funext (fun i => i.elim0)
    rw [hx]
    simp
  · by_cases hle2 : n ≤ 2
    · exact h1 n (by omega) hle2 f hf
    · exact h2 n (by omega) f hf

end OMA.R_PierceBirkhoff_pierce_birkhoff_conjecture_R1
