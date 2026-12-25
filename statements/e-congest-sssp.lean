import Mathlib

/-!
# Exact single-source shortest paths in the CONGEST model

Source: problem `e-congest-sssp` of Left to Solve.

Is there a randomized CONGEST algorithm computing EXACT weighted distances from a source in an
undirected graph with integer weights bounded by a polynomial, in a number of rounds that is the
square root of the number of nodes plus the hop diameter, times a polylogarithmic factor? An
approximation of that quality is known and matches the lower bound; the exact case is the gap, and
an approximation is explicitly not an answer.

Encoding of the model. A graph is a symmetric irreflexive adjacency matrix with natural weights,
positive on the edges and bounded by a power of the number of nodes. The LOCAL VIEW of a node is
all it knows at the start: the number of nodes, its own identifier, whether it is the source, its
OWN ROW of the adjacency matrix together with the weights of its incident edges, and its random
bits; `locCode` writes that as a bit string, so nothing of the rest of the graph can enter the
algorithm except through messages.

An algorithm is a pair of functions, since the model is synchronous: `snd` turns the round number,
the local view and the state into a message for each recipient, and `upd` turns the round number,
the local view, the state and the messages RECEIVED in that round into the next state. `stt` runs
them: messages are delivered only along edges, and a node's state at a round depends on its
neighbours' states at the previous one, which is exactly the synchronous model with no shared
memory. The CONGEST restriction is the bandwidth bound: every message sent along an edge has at
most `C * (log n + 1)` bits, imposed at EVERY round, which is what distinguishes CONGEST from
LOCAL.

Encoding of the problem. `Rch` is reachability with a total weight, so the distance `distV` is the
least weight of a walk from the source, and `reach` is reachability in at most `k` hops, so the
hop diameter `hopD` is the least number of hops within which every pair is reachable; the graph is
assumed connected, without which no such number exists. After the allotted rounds every node's
state must be exactly the code of its distance, `code` being the prefix-free binary code. The
rounds are `C * (sqrt n + hopD + 1) * (log n + 1) ^ C`, which is the bound asked for; randomness
is a private bit string per node and the probability of success is the fraction of bit strings on
which EVERY node is correct and the bandwidth bound holds, counted with `Set.ncard`.

`main` asserts that such an algorithm exists; a proof of its negation says that no randomized
CONGEST algorithm computes exact distances in that many rounds.
-/

namespace OMA.S_e_congest_sssp

/-- `j` in binary, prefixed by its length in unary; a prefix-free code of length `O(log j)`. -/
def code (j : ℕ) : List Bool := List.replicate (Nat.bits j).length true ++ false :: Nat.bits j

/-- `u` is reachable from `v` in at most `k` hops. -/
def reach {n : ℕ} (adj : Fin n → Fin n → Bool) : ℕ → Fin n → Fin n → Prop
  | 0, v, u => v = u
  | k + 1, v, u => v = u ∨ ∃ z : Fin n, adj v z = true ∧ reach adj k z u

/-- The hop diameter: the least number of hops within which every pair is reachable. -/
noncomputable def hopD {n : ℕ} (adj : Fin n → Fin n → Bool) : ℕ :=
  sInf {k : ℕ | ∀ v u : Fin n, reach adj k v u}

/-- `v` is reachable from the source by a walk of total weight `t`. -/
inductive Rch {n : ℕ} (adj : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℕ) (src : Fin n) :
    Fin n → ℕ → Prop
  | base : Rch adj w src src 0
  | step : ∀ (a b : Fin n) (t : ℕ), Rch adj w src a t → adj a b = true →
      Rch adj w src b (t + w a b)

/-- The weighted distance from the source. -/
noncomputable def distV {n : ℕ} (adj : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℕ)
    (src v : Fin n) : ℕ :=
  sInf {t : ℕ | Rch adj w src v t}

/-- The local view of a node: the size, its identifier, whether it is the source, its own row of the
adjacency matrix with the weights of its incident edges, and its random bits. -/
def locCode {n : ℕ} (adj : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℕ) (src : Fin n) (R : ℕ)
    (rnd : Fin n → Fin R → Bool) (v : Fin n) : List Bool :=
  code n ++ code v.val ++ [decide (v = src)] ++
    (List.ofFn fun u : Fin n =>
      if adj v u then true :: (code u.val ++ code (w v u)) else [false]).flatten ++
    List.ofFn fun i : Fin R => rnd v i

/-- The state of each node after `r` synchronous rounds; messages travel only along edges. -/
def stt {n : ℕ} (snd : ℕ → List Bool → List Bool → ℕ → List Bool)
    (upd : ℕ → List Bool → List Bool → (ℕ → List Bool) → List Bool) (loc : Fin n → List Bool)
    (adj : Fin n → Fin n → Bool) : ℕ → Fin n → List Bool
  | 0, _ => []
  | r + 1, v =>
      upd r (loc v) (stt snd upd loc adj r v)
        (fun u =>
          if h : u < n then
            (if adj v ⟨u, h⟩ then snd r (loc ⟨u, h⟩) (stt snd upd loc adj r ⟨u, h⟩) v.val else [])
          else [])

/-- A randomized CONGEST algorithm computes exact weighted distances in
`(sqrt n + hop diameter) * polylog n` rounds. -/
theorem main :
    ∀ b : ℕ, ∃ (snd : ℕ → List Bool → List Bool → ℕ → List Bool)
      (upd : ℕ → List Bool → List Bool → (ℕ → List Bool) → List Bool) (C : ℕ), 1 ≤ C ∧
      ∀ (n R : ℕ) (adj : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℕ) (src : Fin n), 1 ≤ n →
        (∀ a c : Fin n, adj a c = adj c a) → (∀ a : Fin n, adj a a = false) →
        (∀ a c : Fin n, w a c = w c a) → (∀ a c : Fin n, adj a c = true → 1 ≤ w a c) →
        (∀ a c : Fin n, w a c ≤ n ^ b) → (∀ v u : Fin n, ∃ k : ℕ, reach adj k v u) →
        R = C * (Nat.sqrt n + hopD adj + 1) * (Nat.log 2 (n + 2) + 1) ^ C →
          (2 : ℝ) / 3 ≤
            (({rnd : Fin n → Fin R → Bool |
                (∀ (r : ℕ) (v u : Fin n), adj v u = true →
                  (snd r (locCode adj w src R rnd v)
                      (stt snd upd (locCode adj w src R rnd) adj r v) u.val).length ≤
                    C * (Nat.log 2 (n + 2) + 1)) ∧
                ∀ v : Fin n,
                  stt snd upd (locCode adj w src R rnd) adj
                      (C * (Nat.sqrt n + hopD adj + 1) * (Nat.log 2 (n + 2) + 1) ^ C) v =
                    code (distV adj w src v)}.ncard : ℝ)) / 2 ^ (n * R) := by
  sorry

end OMA.S_e_congest_sssp
