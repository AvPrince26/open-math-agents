import Mathlib

/-!
# Subquadratic colouring in the LOCAL model

Source: problem `e-local-subquadratic-colouring` of Left to Solve.

Linial's algorithm finds a colouring with `O(Δ ^ 2)` colours in `O(log* n)` rounds of the
deterministic LOCAL model, and a colouring with `O(Δ)` colours needs many more rounds. Is there,
for some positive `ε`, a deterministic LOCAL algorithm computing a colouring with `O(Δ ^ (2 - ε))`
colours in `O(log* n)` rounds, the constants not depending on the degree bound?

Encoding of the model. A graph on `n` nodes is a symmetric irreflexive adjacency matrix and the
identifiers are an injection of the nodes into the naturals. A deterministic algorithm of `T`
rounds is exactly a function of the radius-`T` ball of a node labelled by identifiers, so the
algorithm is given here as a function of `ballCode`, the canonical code of that ball: the nodes of
the ball sorted by identifier, their identifiers, and the adjacency bits of every ordered pair in
that order. Two balls isomorphic as identifier-labelled rooted graphs get the same code, so
locality needs no separate condition and no quantification over isomorphisms. `reach` is
reachability within `T` steps and `logStar` is the iterated logarithm, the least number of
iterations of the binary logarithm taking `n` to at most one.

The number of rounds is `C * (log* n + 1)`, in which the degree bound does NOT appear, which is
what the constants being independent of the degree means. The output of a node is its colour, a
natural number below `C * Δ ^ (2 - ε)` with a real exponent, and the colouring must be proper:
adjacent nodes get different colours.

`main` asserts that such an algorithm exists for some positive rational `ε` below one; a proof of
its negation is the lower bound ruling it out.
-/

namespace OMA.S_e_local_subquadratic_colouring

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

/-- A deterministic LOCAL algorithm colours with subquadratically many colours in `O(log* n)`
rounds. -/
theorem main :
    ∃ (eps : ℚ) (A : List Bool → ℕ) (C : ℕ), 0 < eps ∧ eps < 1 ∧ 1 ≤ C ∧
      ∀ (n D : ℕ) (adj : Fin n → Fin n → Bool) (idf : Fin n → ℕ), 1 ≤ D →
        Function.Injective idf → (∀ a b : Fin n, adj a b = adj b a) →
        (∀ a : Fin n, adj a a = false) →
        (∀ a : Fin n, ((List.finRange n).filter fun b => adj a b).length ≤ D) →
          (∀ v : Fin n, (A (ballCode adj idf (C * (logStar n + 1)) v) : ℝ) <
              (C : ℝ) * (D : ℝ) ^ (2 - (eps : ℝ))) ∧
            ∀ v u : Fin n, adj v u = true →
              A (ballCode adj idf (C * (logStar n + 1)) v) ≠
                A (ballCode adj idf (C * (logStar n + 1)) u) := by
  sorry

end OMA.S_e_local_subquadratic_colouring
