import Mathlib

/-!
# Directed reachability in semi-streaming with polylog passes

Source: problem `e-stream-reach` of Left to Solve.

Is there a randomized streaming algorithm deciding reachability from `s` to `t` in an `n`-vertex
directed graph with `n` times polylogarithmically many bits of memory and polylogarithmically many
passes over an adversarially ordered stream of edges?

Encoding. The stream is a list of ordered pairs of vertices, and quantifying over every list is
what makes the order adversarial. The memory of the algorithm is a bit string: `upd` takes the
memory and one edge and returns the new memory, `passes upd stream p` folds the stream `p` times,
carrying the memory from one pass to the next, and `ans` reads the answer off the final memory.
The memory bound is the condition that `upd` never lengthens the memory, so that a run started on
a string of `S` bits stays within `S` bits throughout; the algorithm is started on its coin
string, of that length, which is the usual way to give a streaming algorithm its randomness, and
no bound is placed on the computation that `upd` and `ans` perform, since the question is about
memory and passes alone.

Reachability is the reflexive transitive closure of the edge relation of the stream,
`Relation.ReflTransGen`. The success probability is the exact fraction of coin strings on which
the answer is correct, and it must be at least `2/3`. `main` asserts that such an algorithm exists
with `S = C * n * (log n + 2) ^ c` bits of memory and `C * (log n + 2) ^ c` passes; a proof of its
negation says that no algorithm achieves both bounds, which on the lower-bound side is the pass
lower bound asked for.
-/

namespace OMA.S_e_stream_reach

/-- The memory after `p` passes over the stream, starting from `st`. -/
def passes (upd : List Bool → ℕ × ℕ → List Bool) (stream : List (ℕ × ℕ)) :
    ℕ → List Bool → List Bool
  | 0, st => st
  | p + 1, st => passes upd stream p (stream.foldl upd st)

/-- The fraction of coin strings on which the answer is correct. -/
noncomputable def succProb (upd : List Bool → ℕ × ℕ → List Bool) (ans : List Bool → Bool)
    (stream : List (ℕ × ℕ)) (p R : ℕ) (s t : ℕ) : ℝ :=
  ({w : Fin R → Bool |
      (ans (passes upd stream p (List.ofFn w)) = true ↔
        Relation.ReflTransGen (fun a b => (a, b) ∈ stream) s t)}.ncard : ℝ) / 2 ^ R

/-- A randomized streaming algorithm decides directed reachability with semi-streaming memory and
polylogarithmically many passes. -/
theorem main :
    ∃ (upd : List Bool → ℕ × ℕ → List Bool) (ans : List Bool → Bool) (C c : ℕ),
      1 ≤ C ∧ 1 ≤ c ∧ (∀ (st : List Bool) (e : ℕ × ℕ), (upd st e).length ≤ st.length) ∧
        ∀ (n S p : ℕ) (stream : List (ℕ × ℕ)) (s t : ℕ), 2 ≤ n → s < n → t < n →
          (∀ e ∈ stream, e.1 < n ∧ e.2 < n) →
          S = C * n * (Nat.log 2 n + 2) ^ c → p = C * (Nat.log 2 n + 2) ^ c →
            2 / 3 ≤ succProb upd ans stream p S s t := by
  sorry

end OMA.S_e_stream_reach
