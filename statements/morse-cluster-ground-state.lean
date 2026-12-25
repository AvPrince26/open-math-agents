import Mathlib

/-!
# Global minimum of the 38-point Morse cluster at range parameter 6

Source: problem `morse-cluster-ground-state` of Left to Solve (Community proposals, from the
Cambridge Cluster Database of Doye and Wales).

For `N` distinct points of `ℝ³` with pairwise distances `r` the Morse energy with range parameter
`6`, in reduced units, is the sum over unordered pairs of `exp (12 * (1 - r)) - 2 * exp (6 * (1 -
r))`. For `N = 38` the Cambridge Cluster Database lists the configuration `38E` of energy about
`-157.477108` as the putative global minimum, and no matching lower bound is known for any
configuration of this size.

Encoding. Points live in `EuclideanSpace ℝ (Fin 3)`, so `dist` is the Euclidean distance, and
`Function.Injective x` is the requirement that the `38` points be distinct. The sum over unordered
pairs is written as a double sum guarded by `i < j`. Since the configuration `38E` is explicitly
known, the open half of the question is the lower bound valid for every configuration, which the
source requires of any solution, so `main` states exactly that: no configuration of `38` distinct
points has energy below `-157.477109`, a rational bound just under the listed value. A proof of its
negation is a configuration of lower energy, the other answer the source allows.
-/

namespace OMA.S_morse_cluster_ground_state

/-- Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The Morse energy with range parameter `6`, in reduced units. -/
noncomputable def energy (x : Fin 38 → E3) : ℝ :=
  ∑ i : Fin 38, ∑ j : Fin 38,
    if i < j then
      Real.exp (12 * (1 - dist (x i) (x j))) - 2 * Real.exp (6 * (1 - dist (x i) (x j)))
    else 0

theorem main :
    ∀ x : Fin 38 → E3, Function.Injective x → (-157.477109 : ℝ) ≤ energy x := by sorry

end OMA.S_morse_cluster_ground_state
