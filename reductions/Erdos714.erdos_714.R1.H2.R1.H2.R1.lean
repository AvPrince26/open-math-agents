import OMAReductions.R_Erdos714_erdos_714_R1_H2_R1

/-!
# `K_{4,4}` Base Case (`r = 4`) vs. Higher Ranks (`5 ≤ r`) Split for `Erdos714.erdos_714.R1.H2.R1.H2`

Splits the pure-`ℕ` Zarankiewicz lower-bound core `OMA.R_Erdos714_erdos_714_R1_H2_R1.H2` cleanly into:
- `H1`: the base open `K_{4,4}` threshold `n ^ 7 ≤ C * ex(n; K_{4,4}) ^ 4`;
- `H2`: higher complete bipartite ranks `5 ≤ r`.
-/

namespace OMA.R_Erdos714_erdos_714_R1_H2_R1_H2_R1

open SimpleGraph

/-- Base open `K_{4,4}` Zarankiewicz lower-bound case (`r = 4`). -/
def H1 : Prop :=
  ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    n ^ 7 ≤ C * (extremalNumber n (completeBipartiteGraph (Fin 4) (Fin 4))) ^ 4

/-- Higher complete bipartite ranks (`5 ≤ r`). -/
def H2 : Prop :=
  ∀ r : ℕ, 5 ≤ r → ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    n ^ (2 * r - 1) ≤ C * (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r))) ^ r

theorem main : H1 → H2 → OMA.R_Erdos714_erdos_714_R1_H2_R1.H2 := by
  intro h4 h5 r hr
  by_cases hr4 : r = 4
  · subst hr4
    exact h4
  · exact h5 r (by omega)

end OMA.R_Erdos714_erdos_714_R1_H2_R1_H2_R1
