import OMAStatements.S_mo_45742

/-!
# Exponential Growth `2 ^ n < euclidNumber n` and Index-Unboundedness Reduction for mo-45742

Because every prime is at least `2`, `2 ^ n + 1 ≤ euclidNumber n` (so `n < euclidNumber n`),
reducing `{p : ℕ | p.Prime ∧ ∃ n > 0, euclidNumber n = p}.Infinite` directly to index unboundedness
`∀ M : ℕ, ∃ n > M, (euclidNumber n).Prime`.
-/

namespace OMA.R_mo_45742_R1

open OMA.S_mo_45742

/-- Exponential lower bound `2 ^ n + 1 ≤ euclidNumber n` and deduction of `.Infinite` from index unboundedness. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ^ n + 1 ≤ euclidNumber n) ∧
  ((∀ M : ℕ, ∃ n : ℕ, M < n ∧ (euclidNumber n).Prime) →
    {p : ℕ | p.Prime ∧ ∃ n : ℕ, 0 < n ∧ euclidNumber n = p}.Infinite)

/-- Existence of arbitrarily large indices `n` for which `euclidNumber n` is prime. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ n : ℕ, M < n ∧ (euclidNumber n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_45742.main := by
  rintro ⟨_, hinf⟩ h2
  exact hinf h2

end OMA.R_mo_45742_R1
