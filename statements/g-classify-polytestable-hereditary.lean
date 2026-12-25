import Mathlib

/-!
# Deciding which hereditary properties are testable with polynomially many queries

Source: problem `g-classify-polytestable-hereditary` of Left to Solve, part of the Alon-Fox
programme.

Is there an algorithm that, given a FINITE LIST of forbidden induced subgraphs, decides whether
the hereditary property of having none of them as an induced subgraph is testable with a number of
queries polynomial in the reciprocal of the error parameter? Characterisations are known for
single forbidden graphs, and the case of the induced four-cycle was settled recently.

Encoding of the property. A graph is a symmetric irreflexive Boolean adjacency on a finite set of
nodes. A list of forbidden graphs is a list of pairs of a size and an adjacency on that size, and
`HasInd` says one is an INDUCED subgraph of another, that is some injection carries adjacency to
adjacency in BOTH directions, which is what induced means. The property is having no forbidden
graph as an induced subgraph, which is automatically hereditary.

Encoding of the testing. `dist` counts the unordered pairs on which two graphs differ, and a graph
is `eps`-FAR when every graph with the property differs from it in more than `eps` times the
square of the number of nodes. A tester is ADAPTIVE and randomized: at each step it names the pair
to query from the number of nodes, the error parameter, its random string and the answers so far,
and finally decides; `answers` runs it, and the probability of a decision is the fraction of
random strings giving it, counted with `Set.ncard`, so no measure on infinite strings is needed.
`PolyTestable` demands one tester whose number of queries is at most a constant times a fixed
power of the reciprocal of `eps`, accepting every graph with the property and rejecting every
`eps`-far graph, each with probability at least two thirds.

Encoding of the question. The classifying algorithm is a computable function of the explicit CODE
of the list of forbidden graphs, and must answer whether that list's property is polynomially
testable. Mathlib's `Computable` is the right notion of algorithm here, and the code is written
out so that the input is a bit string rather than an abstract object.

`main` asserts that such a classifying algorithm exists; a proof of its negation says the
classification is undecidable.
-/

namespace OMA.S_g_classify_polytestable_hereditary

/-- `j` in binary, prefixed by its length in unary; a prefix-free code of length `O(log j)`. -/
def code (j : ℕ) : List Bool := List.replicate (Nat.bits j).length true ++ false :: Nat.bits j

/-- A graph is symmetric and irreflexive. -/
def IsGraph {n : ℕ} (G : Fin n → Fin n → Bool) : Prop :=
  (∀ a b : Fin n, G a b = G b a) ∧ ∀ a : Fin n, G a a = false

/-- The first graph is an induced subgraph of the second. -/
def HasInd {m n : ℕ} (H : Fin m → Fin m → Bool) (G : Fin n → Fin n → Bool) : Prop :=
  ∃ f : Fin m → Fin n, Function.Injective f ∧ ∀ a b : Fin m, H a b = G (f a) (f b)

/-- The graph has no forbidden graph as an induced subgraph. -/
def Hered {n : ℕ} (Hs : List ((m : ℕ) × (Fin m → Fin m → Bool))) (G : Fin n → Fin n → Bool) :
    Prop :=
  ∀ h ∈ Hs, ¬ HasInd h.2 G

/-- The number of unordered pairs on which two graphs differ. -/
def gdist {n : ℕ} (G G2 : Fin n → Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G p.1 p.2 ≠ G2 p.1 p.2).card

/-- The graph is far from the property: every graph with it differs a lot. -/
def Far {n : ℕ} (Hs : List ((m : ℕ) × (Fin m → Fin m → Bool))) (eps : ℝ)
    (G : Fin n → Fin n → Bool) : Prop :=
  ∀ G2 : Fin n → Fin n → Bool, IsGraph G2 → Hered Hs G2 → eps * (n : ℝ) ^ 2 < (gdist G G2 : ℝ)

/-- An adaptive randomized tester: which pair to query, and the final decision. -/
structure Tester where
  ask : ℕ → ℝ → (ℕ → Bool) → List Bool → ℕ × ℕ
  dec : ℕ → ℝ → (ℕ → Bool) → List Bool → Bool

/-- The answer to a query, false outside the graph. -/
def gval {n : ℕ} (G : Fin n → Fin n → Bool) (p : ℕ × ℕ) : Bool :=
  if h : p.1 < n then if h2 : p.2 < n then G ⟨p.1, h⟩ ⟨p.2, h2⟩ else false else false

/-- The answers to the first `k` queries. -/
def answers {n : ℕ} (G : Fin n → Fin n → Bool) (T : Tester) (eps : ℝ) (r : ℕ → Bool) :
    ℕ → List Bool
  | 0 => []
  | k + 1 =>
      answers G T eps r k ++ [gval G (T.ask n eps r (answers G T eps r k))]

/-- The random string as an infinite one, zero past its end. -/
def tape {R : ℕ} (r : Fin R → Bool) (k : ℕ) : Bool := if h : k < R then r ⟨k, h⟩ else false

/-- The property is testable with polynomially many queries. -/
def PolyTestable (Hs : List ((m : ℕ) × (Fin m → Fin m → Bool))) : Prop :=
  ∃ (T : Tester) (c d : ℕ), 1 ≤ c ∧
    ∀ (eps : ℝ) (n : ℕ), 0 < eps → eps ≤ 1 → 1 ≤ n →
      ∃ q R : ℕ, (q : ℝ) ≤ (c : ℝ) * (1 / eps) ^ d ∧
        ∀ G : Fin n → Fin n → Bool, IsGraph G →
          (Hered Hs G →
            (2 : ℝ) / 3 ≤
              (({r : Fin R → Bool |
                  T.dec n eps (tape r) (answers G T eps (tape r) q) = true}.ncard : ℝ)) /
                2 ^ R) ∧
          (Far Hs eps G →
            (2 : ℝ) / 3 ≤
              (({r : Fin R → Bool |
                  T.dec n eps (tape r) (answers G T eps (tape r) q) = false}.ncard : ℝ)) /
                2 ^ R)

/-- The code of a graph: its size and then its adjacency. -/
def gcode {m : ℕ} (H : Fin m → Fin m → Bool) : List Bool :=
  code m ++ (List.ofFn fun a : Fin m => List.ofFn fun b : Fin m => H a b).flatten

/-- The code of a list of forbidden graphs. -/
def hscode (Hs : List ((m : ℕ) × (Fin m → Fin m → Bool))) : List Bool :=
  code Hs.length ++ (Hs.map fun h => gcode h.2).flatten

/-- Polynomial testability of hereditary properties given by forbidden induced subgraphs is
decidable. -/
theorem main :
    ∃ A : List Bool → Bool, Computable A ∧
      ∀ Hs : List ((m : ℕ) × (Fin m → Fin m → Bool)),
        (A (hscode Hs) = true ↔ PolyTestable Hs) := by
  sorry

end OMA.S_g_classify_polytestable_hereditary
