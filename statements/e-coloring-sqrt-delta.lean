import Mathlib

/-!
# Colouring with one more colour than the degree, below the square root of the degree

Source: problem `e-coloring-sqrt-delta` of Left to Solve, listed on Suomela's page of open
problems of distributed computing.

Is there a positive `eps` and a deterministic LOCAL algorithm that properly colours every
`n`-vertex graph of maximum degree at most `D` with `D + 1` colours in `O(D^(1/2-eps) + log* n)`
rounds? The known bound is of order the square root of `D` plus the iterated logarithm of `n`,
which makes the question sharp. The entry notes that another project has a formal version, which
was not compiled or reviewed there; this file is written from the entry's own wording and
compiles.

Encoding of the model. In the LOCAL model a node decides from everything it can see within `T`
hops. The algorithm is therefore ONE function of the canonical code of the radius-`T` ball of a
node, labelled by identifiers: `reach` is reachability within a number of hops, `ballNodes` the
nodes of the ball sorted by identifier, and `ballCode` the code of the ball, holding the node's
own identifier, the identifiers of the ball and the adjacency between them. Determinism and
locality are then automatic - there is no randomness and no access beyond the ball - and the same
function serves every node, which is what a distributed algorithm means. Identifiers are distinct
and below the square of the number of nodes, the usual polynomial range in this model, which is
also the range the known square-root bound is proved for and the source of the iterated-logarithm
term.

Encoding of the output. The algorithm returns a NUMBER, the colour, required to be at most `D`, so
the colours are the `D + 1` colours asked for, and adjacent nodes must get different colours,
which is properness. The maximum degree is the bound on the number of neighbours of every node.

Encoding of the round bound. A bound of order `D` to a power BELOW ONE HALF plus the iterated
logarithm is written without real exponents: there are naturals `p` and `q` with twice `p` less
than `q`, and the number of rounds raised to the power `q` is at most a constant times the sum of
`D` to the power `p` and the iterated logarithm to the power `q`. Since a `q`-th root turns that
sum into the sum of the roots, this says exactly that the number of rounds is of order `D` to the
`p/q`, an exponent strictly below one half, plus the iterated logarithm. `logStar` is the least
number of logarithms taking `n` to at most one.

`main` asserts that such an algorithm exists; a proof of its negation says that no exponent below
one half is achievable.
-/

namespace OMA.S_e_coloring_sqrt_delta

/-- `j` in binary, prefixed by its length in unary; a prefix-free code of length `O(log j)`. -/
def code (j : ℕ) : List Bool := List.replicate (Nat.bits j).length true ++ false :: Nat.bits j

/-- `u` is reachable from `v` in at most `k` steps. -/
def reach {n : ℕ} (adj : Fin n → Fin n → Bool) : ℕ → Fin n → Fin n → Bool
  | 0, v, u => decide (v = u)
  | k + 1, v, u => decide (v = u) || decide (∃ z : Fin n, adj v z = true ∧ reach adj k z u = true)

/-- The nodes of the radius-`T` ball of `v`, sorted by identifier. -/
def ballNodes {n : ℕ} (adj : Fin n → Fin n → Bool) (idf : Fin n → ℕ) (T : ℕ) (v : Fin n) :
    List (Fin n) :=
  ((List.finRange n).filter fun u => reach adj T v u).mergeSort fun a b => decide (idf a ≤ idf b)

/-- The canonical code of the radius-`T` ball of `v`, labelled by identifiers. -/
def ballCode {n : ℕ} (adj : Fin n → Fin n → Bool) (idf : Fin n → ℕ) (T : ℕ) (v : Fin n) :
    List Bool :=
  code (idf v) ++ code (ballNodes adj idf T v).length ++
    ((ballNodes adj idf T v).map fun u => code (idf u)).flatten ++
    ((ballNodes adj idf T v).map fun a =>
      (ballNodes adj idf T v).map fun b => adj a b).flatten

/-- One iteration of the binary logarithm, `k` times. -/
def logIter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => Nat.log 2 (logIter k n)

/-- The iterated logarithm: the least number of iterations taking `n` to at most one. -/
noncomputable def logStar (n : ℕ) : ℕ := sInf {k : ℕ | logIter k n ≤ 1}

/-- A deterministic LOCAL algorithm colours with one more colour than the degree in fewer rounds
than the square root of the degree. -/
theorem main :
    ∃ (A : List Bool → ℕ) (C p q : ℕ), 1 ≤ C ∧ 0 < q ∧ 2 * p < q ∧
      ∀ (n D : ℕ) (adj : Fin n → Fin n → Bool) (idf : Fin n → ℕ), 1 ≤ n →
        Function.Injective idf → (∀ v : Fin n, idf v < n ^ 2) →
        (∀ a b : Fin n, adj a b = adj b a) → (∀ a : Fin n, adj a a = false) →
        (∀ v : Fin n, (Finset.univ.filter fun u : Fin n => adj v u = true).card ≤ D) →
          ∃ T : ℕ, T ^ q ≤ C * ((D + 2) ^ p + (logStar n + 2) ^ q) ∧
            (∀ v : Fin n, A (ballCode adj idf T v) ≤ D) ∧
            ∀ v u : Fin n, adj v u = true →
              A (ballCode adj idf T v) ≠ A (ballCode adj idf T u) := by
  sorry

end OMA.S_e_coloring_sqrt_delta
