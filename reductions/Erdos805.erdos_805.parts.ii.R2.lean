import FormalConjectures.ErdosProblems.«805»

/-!
Splits `HasRamseyGraphs (fun n ↦ ⌊Real.log n ^ 3⌋₊)` across even (`n = 2 * k`) and odd
(`n = 2 * k + 1`) graph orders.
-/

namespace OMA.R_Erdos805_erdos_805_parts_ii_R2

open Filter Erdos805

/-- Locally Ramsey graphs along even orders `n = 2 * k`. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ G : SimpleGraph (Fin (2 * k)),
    IsLocallyRamsey G ⌊Real.log (2 * k : ℕ) ^ 3⌋₊ ⌈Real.log (2 * k : ℕ)⌉₊

/-- Locally Ramsey graphs along odd orders `n = 2 * k + 1`. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ G : SimpleGraph (Fin (2 * k + 1)),
    IsLocallyRamsey G ⌊Real.log (2 * k + 1 : ℕ) ^ 3⌋₊ ⌈Real.log (2 * k + 1 : ℕ)⌉₊

theorem main : H1 → H2 → type_of% @Erdos805.erdos_805.parts.ii := by
  intro h1 h2
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp h1
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp h2
  refine Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hN1 k (by omega)
  · exact hN2 k (by omega)

end OMA.R_Erdos805_erdos_805_parts_ii_R2
