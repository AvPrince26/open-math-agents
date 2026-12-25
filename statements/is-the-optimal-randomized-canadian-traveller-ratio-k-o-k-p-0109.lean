import Mathlib

/-!
# The randomized Canadian Traveller ratio, to leading order

Source: problem `is-the-optimal-randomized-canadian-traveller-ratio-k-o-k-p-0109` of Left to
Solve.

A traveller knows a road map and that at most `k` roads are blocked, but learns which ones only on
arriving at an endpoint. The competitive ratio of the best randomized strategy against the
shortest route through the open roads is at least `k + 1` and at most about `1.63 k`. Is the
leading coefficient ONE, that is, does the ratio divided by `k` tend to one?

Encoding of the question. The entry gives the equivalent form used here: for every margin there is
a threshold beyond which, for every map and pair of terminals, a SINGLE strategy achieves expected
length at most one plus the margin, times `k`, times the shortest open distance, for every
feasible blocked set. This avoids defining the ratio as a supremum of an infimum of a maximum, and
quantifies the strategy after the map but before the blocked set, which is the point of the
problem: the adversary fixes the blocked set BEFORE the traveller draws its randomness, but the
strategy may not depend on it.

Encoding of the map and the information. The graph is a finite undirected multigraph: edges with
two endpoints and positive rational lengths, parallel edges and loops allowed. At each visited
vertex the traveller learns, for free, which incident edges are blocked; the strategy is therefore
a function of the list of vertices visited and of the blocked edges INCIDENT TO THOSE VERTICES,
which is exactly the information the entry grants it and no more. Private randomness is a finite
probability space, with one deterministic strategy per outcome; by the standard equivalence for
games of perfect recall this is the same as letting the strategy randomize as it goes.

Encoding of the walk and its length. The walk moves along the chosen edge when that edge is open
and incident, and otherwise stays put; either way the chosen edge's length is charged, so a
strategy that names illegal edges forever pays an unbounded amount rather than sitting still for
free. Once at the target nothing more is charged, so the total charged, as a supremum over steps
in the extended non-negative reals, is the length walked until first arrival, and infinite exactly
when the traveller never arrives - each step costing at least the smallest length.

Encoding of the comparison. Rather than name the shortest open distance, the bound is required
against EVERY open walk from source to target, which for a non-strict inequality is the same as
against their infimum, and which also expresses feasibility of the blocked set: such a walk
exists.

`main` asserts the leading coefficient one; a proof of its negation bounds the ratio away from
`k`.
-/

namespace OMA.S_is_the_optimal_randomized_canadian_traveller_ratio_k_o_k_p_0109

/-- The edge is open and incident to the vertex. -/
def usable {V E : ℕ} (ends : Fin E → Fin V × Fin V) (F : Finset (Fin E)) (e : Fin E)
    (v : Fin V) : Prop :=
  e ∉ F ∧ ((ends e).1 = v ∨ (ends e).2 = v)

/-- The other endpoint of an edge at a vertex. -/
def other {V E : ℕ} (ends : Fin E → Fin V × Fin V) (e : Fin E) (v : Fin V) : Fin V :=
  if (ends e).1 = v then (ends e).2 else (ends e).1

/-- A walk from one vertex to another, through open edges. -/
def IsWalk {V E : ℕ} (ends : Fin E → Fin V × Fin V) (F : Finset (Fin E)) :
    Fin V → List (Fin E) → Fin V → Prop
  | a, [], b => a = b
  | a, e :: es, b => usable ends F e a ∧ IsWalk ends F (other ends e a) es b

/-- The blocked edges the traveller has already seen. -/
def obs {V E : ℕ} (ends : Fin E → Fin V × Fin V) (F : Finset (Fin E)) (hist : List (Fin V)) :
    Finset (Fin E) :=
  F.filter fun e => ∃ v ∈ hist, (ends e).1 = v ∨ (ends e).2 = v

/-- The traveller's position, the vertices visited and the length charged, after a number of
steps. -/
def run {V E : ℕ} (ends : Fin E → Fin V × Fin V) (len : Fin E → ℚ) (F : Finset (Fin E))
    (s t : Fin V) (A : List (Fin V) → Finset (Fin E) → Fin E) :
    ℕ → Fin V × List (Fin V) × ℚ
  | 0 => (s, [s], 0)
  | j + 1 =>
      let p := run ends len F s t A j
      if p.1 = t then p
      else
        let e := A p.2.1 (obs ends F p.2.1)
        if (e ∉ F) ∧ ((ends e).1 = p.1 ∨ (ends e).2 = p.1) then
          (other ends e p.1, other ends e p.1 :: p.2.1, p.2.2 + len e)
        else (p.1, p.2.1, p.2.2 + len e)

/-- The length walked until first arrival, infinite if the traveller never arrives. -/
noncomputable def walked {V E : ℕ} (ends : Fin E → Fin V × Fin V) (len : Fin E → ℚ)
    (F : Finset (Fin E)) (s t : Fin V) (A : List (Fin V) → Finset (Fin E) → Fin E) : ENNReal :=
  ⨆ j : ℕ, ENNReal.ofReal ((run ends len F s t A j).2.2 : ℝ)

/-- The randomized competitive ratio of the Canadian Traveller problem has leading coefficient
one. -/
theorem main :
    ∀ eps : ℝ, 0 < eps →
      ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
        ∀ (V E : ℕ) (ends : Fin E → Fin V × Fin V) (len : Fin E → ℚ) (s t : Fin V),
          (∀ e : Fin E, 0 < len e) → s ≠ t →
          ∃ (W : ℕ) (p : Fin W → ℝ) (A : Fin W → List (Fin V) → Finset (Fin E) → Fin E),
            (∀ w : Fin W, 0 ≤ p w) ∧ (∑ w : Fin W, p w) = 1 ∧
            ∀ F : Finset (Fin E), F.card ≤ k →
              ∀ es : List (Fin E), IsWalk ends F s es t →
                (∑ w : Fin W, ENNReal.ofReal (p w) * walked ends len F s t (A w)) ≤
                  ENNReal.ofReal ((1 + eps) * k * ((es.map len).sum : ℝ)) := by
  sorry

end OMA.S_is_the_optimal_randomized_canadian_traveller_ratio_k_o_k_p_0109
