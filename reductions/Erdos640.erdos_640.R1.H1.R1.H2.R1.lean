import OMAReductions.R_Erdos640_erdos_640_R1_H1_R1

/-!
# Chromatic Path Threshold Split (`k = 3` vs. `4 ≤ k`) for `Erdos640.erdos_640.R1.H1.R1.H2`

Splits the open highly-connected chromatic-path extraction core `Erdos640.erdos_640.R1.H1.R1.H2`
(`3 ≤ k`) cleanly between the base non-bipartite threshold `k = 3` (induced 3-chromatic path) and
higher chromatic numbers `4 ≤ k`:
- `H1`: base non-bipartite path chromatic threshold `k = 3`;
- `H2`: higher path chromatic thresholds `4 ≤ k`.
-/

namespace OMA.R_Erdos640_erdos_640_R1_H1_R1_H2_R1

/-- Base non-bipartite path chromatic threshold (`k = 3`). -/
def H1 : Prop :=
  ∀ a : ℕ, ∃ c M : ℕ,
    ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V) (U : Set V),
    (c < U.ncard ∧ ∀ X : Set V, X.ncard < c → (G.induce (U \ X)).Connected) →
    (M : ℕ∞) ≤ (G.induce U).chromaticNumber →
    (∀ v ∈ U, (G.induce (U ∩ G.neighborSet v)).chromaticNumber ≤ a) →
    ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      (3 : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber

/-- Higher path chromatic thresholds (`4 ≤ k`). -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ a : ℕ, ∃ c M : ℕ,
    ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V) (U : Set V),
    (c < U.ncard ∧ ∀ X : Set V, X.ncard < c → (G.induce (U \ X)).Connected) →
    (M : ℕ∞) ≤ (G.induce U).chromaticNumber →
    (∀ v ∈ U, (G.induce (U ∩ G.neighborSet v)).chromaticNumber ≤ a) →
    ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      (k : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber

theorem main : H1 → H2 → OMA.R_Erdos640_erdos_640_R1_H1_R1.H2 := by
  intro h3 hge4 k hk
  by_cases hk3 : k = 3
  · subst hk3
    exact h3
  · exact hge4 k (by omega)

end OMA.R_Erdos640_erdos_640_R1_H1_R1_H2_R1
