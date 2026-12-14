import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_8_R1

/-!
# Step-100 Orbit Milestone Reduction (`(88, 102) ↦ (431, 15)`) for `BeaverMathOlympiad.beaver_math_olympiad_problem_8.R1.H2`

Advances the canonical orbit `step^[k] (88, 102)` of Beaver Math Olympiad Problem 8 by 60 more
iterations (to total step 100 from `(10, 12)`) using `Function.iterate_add_apply`:
- `H1`: exact 60-step milestone `step^[60] (88, 102) = (431, 15)`;
- `H2`: halting condition `a = b / 2 + 1` along the remaining orbit starting from `(431, 15)`.
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_8_R1_H2_R1

/-- Exact 60-step milestone from `(88, 102)` to `(431, 15)` (step 100 of the BMO#8 orbit). -/
def H1 : Prop :=
  let step : ℤ × ℤ → ℤ × ℤ := fun p =>
    if p.2 / 2 < p.1 then (p.1 - p.2 / 2 - 3, 3 * ((p.2 + 1) / 2) + 6)
    else (3 * p.1 + 5, p.2 - 2 * p.1)
  step^[60] (88, 102) = (431, 15)

/-- Starting from `(431, 15)`, the BMO#8 orbit eventually satisfies `a = b / 2 + 1`. -/
def H2 : Prop :=
  let step : ℤ × ℤ → ℤ × ℤ := fun p =>
    if p.2 / 2 < p.1 then (p.1 - p.2 / 2 - 3, 3 * ((p.2 + 1) / 2) + 6)
    else (3 * p.1 + 5, p.2 - 2 * p.1)
  ∃ k : ℕ, (step^[k] (431, 15)).1 = (step^[k] (431, 15)).2 / 2 + 1

theorem main : H1 → H2 → OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_8_R1.H2 := by
  intro h1 h2
  rcases h2 with ⟨k, hk⟩
  refine ⟨k + 60, ?_⟩
  let step : ℤ × ℤ → ℤ × ℤ := fun p =>
    if p.2 / 2 < p.1 then (p.1 - p.2 / 2 - 3, 3 * ((p.2 + 1) / 2) + 6)
    else (3 * p.1 + 5, p.2 - 2 * p.1)
  have hcomb : step^[k + 60] (88, 102) = step^[k] (431, 15) := by
    rw [Function.iterate_add_apply, h1]
  change (step^[k + 60] (88, 102)).1 = (step^[k + 60] (88, 102)).2 / 2 + 1
  rw [hcomb]
  exact hk

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_8_R1_H2_R1
