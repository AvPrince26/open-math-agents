import OMAReductions.R_mo_203667_R1

/-!
# Reduction of mo-203667.R1.H2 to non-monomial elements (`∀ g c, a ≠ single g c ∧ b ≠ single g c`)

In `MonoidAlgebra K G` over any group `G` and field `K`, every monomial `MonoidAlgebra.single g c`
is either `0` (`c = 0`) or a unit (`MonoidAlgebra.single g⁻¹ c⁻¹`), and hence never a zero divisor.
-/

namespace OMA.R_mo_203667_R1_H2_R1

/-- Monomials `MonoidAlgebra.single g c` are never nontrivial zero divisors in `MonoidAlgebra K G`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (K : Type) [Field K] (a b : MonoidAlgebra K G),
    ((∃ g : G, ∃ c : K, a = MonoidAlgebra.single g c) ∨
     (∃ g : G, ∃ c : K, b = MonoidAlgebra.single g c)) →
    a * b = 0 → a = 0 ∨ b = 0

/-- Kaplansky zero-divisor property for non-monomial elements in `MonoidAlgebra K G`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], (∃ g h : G, g * h ≠ h * g) →
    (∀ g : G, g ≠ 1 → orderOf g = 0) →
    (∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N.index ≠ 0 ∧ g ∉ N) →
    ∀ (K : Type) [Field K], ∀ a b : MonoidAlgebra K G,
      (∀ g : G, ∀ c : K, a ≠ MonoidAlgebra.single g c) →
      (∀ g : G, ∀ c : K, b ≠ MonoidAlgebra.single g c) →
      a * b = 0 → a = 0 ∨ b = 0

theorem main : H1 → H2 → OMA.R_mo_203667_R1.H2 := by
  intro h1 h2 G _ hnc htf hrf K _ a b hab
  by_cases ha : ∃ g : G, ∃ c : K, a = MonoidAlgebra.single g c
  · exact h1 G K a b (Or.inl ha) hab
  · by_cases hb : ∃ g : G, ∃ c : K, b = MonoidAlgebra.single g c
    · exact h1 G K a b (Or.inr hb) hab
    · exact h2 G hnc htf hrf K a b
        (fun g c h => ha ⟨g, c, h⟩) (fun g c h => hb ⟨g, c, h⟩) hab

end OMA.R_mo_203667_R1_H2_R1
