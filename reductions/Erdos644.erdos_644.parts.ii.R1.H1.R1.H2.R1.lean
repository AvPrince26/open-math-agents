import OMAReductions.R_Erdos644_erdos_644_parts_ii_R1_H1_R1

/-!
# Subfamily-Size Threshold Split (`r = 4` vs. `5 ≤ r`) for `Erdos644.erdos_644.parts.ii.R1.H1.R1.H2`

Splits the near-superadditivity conjecture for hypergraph subfamily transversal bounds
`Erdos644.erdos_644.parts.ii.R1.H1.R1.H2` (`4 ≤ r`) cleanly at the first open subfamily size
`r = 4`:
- `H1`: first open subfamily size `r = 4`;
- `H2`: larger subfamily sizes `5 ≤ r`.
-/

namespace OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R1_H2_R1

/-- First open subfamily size `r = 4`. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ a b : ℕ,
    (Hypergraph.subfamilyTransversalBound a 4 2).toNat +
      (Hypergraph.subfamilyTransversalBound b 4 2).toNat ≤
      (Hypergraph.subfamilyTransversalBound (a + b) 4 2).toNat + C

/-- Larger subfamily sizes `5 ≤ r`. -/
def H2 : Prop :=
  ∀ r : ℕ, 5 ≤ r → ∃ C : ℕ, ∀ a b : ℕ,
    (Hypergraph.subfamilyTransversalBound a r 2).toNat +
      (Hypergraph.subfamilyTransversalBound b r 2).toNat ≤
      (Hypergraph.subfamilyTransversalBound (a + b) r 2).toNat + C

theorem main : H1 → H2 → OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R1.H2 := by
  intro h4 hge5 r hr
  by_cases hr4 : r = 4
  · subst hr4
    exact h4
  · exact hge5 r (by omega)

end OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R1_H2_R1
