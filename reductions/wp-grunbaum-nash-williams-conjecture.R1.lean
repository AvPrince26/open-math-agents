import OMAStatements.S_wp_grunbaum_nash_williams_conjecture

/-!
# Bipartite vs. Non-Bipartite Split for the Grünbaum–Nash-Williams Toroidal Hamiltonicity Conjecture (`R1`)

Splits 4-vertex-connected toroidal graphs into bipartite graphs (`H1`) and non-bipartite graphs (`H2`).
-/

open OMA.S_wp_grunbaum_nash_williams_conjecture

namespace OMA.R_wp_grunbaum_nash_williams_conjecture_R1

/-- Bipartite 4-connected toroidal graphs are Hamiltonian. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj],
    FourConnected G → Toroidal G → G.IsBipartite → G.IsHamiltonian

/-- Non-bipartite 4-connected toroidal graphs are Hamiltonian. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj],
    FourConnected G → Toroidal G → ¬ G.IsBipartite → G.IsHamiltonian

theorem main : H1 → H2 → type_of% @OMA.S_wp_grunbaum_nash_williams_conjecture.main := by
  intro h1 h2 V G _ _ _ h4 htor
  by_cases hb : G.IsBipartite
  · exact h1 V G h4 htor hb
  · exact h2 V G h4 htor hb

end OMA.R_wp_grunbaum_nash_williams_conjecture_R1
