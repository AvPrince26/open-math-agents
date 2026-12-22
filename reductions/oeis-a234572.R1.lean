import OMAStatements.S_oeis_a234572

/-!
# Even-Prime Exclusion (`r ≠ 2`), Certified Base `T 2` (`r = 3`), and Odd-Prime Unboundedness for oeis-a234572

At `r = 2`, `pt (2 - 1) = pt 1 = 1` is not prime, while at `r = 3`, `pt (3 - 1) = pt 2 = 2` certifies `T 2`;
hence every prime witness `r` satisfies `Odd r ∧ 3 ≤ r`, and `Set.Infinite {p : ℕ | T p}` reduces to
unboundedness over odd primes `r > 3`.
-/

namespace OMA.R_oeis_a234572_R1

open OMA.S_oeis_a234572

/-- Exclusion of `r = 2` (`¬ (pt 1).Prime`), verification of `T 2`, and odd-prime unboundedness reduction. -/
def H1 : Prop :=
  ¬ (pt (2 - 1)).Prime ∧ T 2 ∧
  ((∀ M : ℕ, 2 < M → ∃ r : ℕ, 3 < r ∧ Odd r ∧ r.Prime ∧ M < pt (r - 1) ∧ (pt (r - 1)).Prime) →
    Set.Infinite {p : ℕ | T p})

/-- Existence of odd primes `r > 3` yielding arbitrarily large partition primes `pt (r - 1)`. -/
def H2 : Prop :=
  ∀ M : ℕ, 2 < M → ∃ r : ℕ, 3 < r ∧ Odd r ∧ r.Prime ∧ M < pt (r - 1) ∧ (pt (r - 1)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234572.main := by
  rintro ⟨_, _, hinf⟩ h2
  exact hinf h2

end OMA.R_oeis_a234572_R1
