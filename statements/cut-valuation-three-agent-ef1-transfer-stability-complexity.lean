import Mathlib

/-!
# Deciding whether three agents admit an envy-free-up-to-one and transfer-stable allocation

Source: problem `cut-valuation-three-agent-ef1-transfer-stability-complexity` of Left to Solve.

Given a finite simple graph of minimum degree at least one, whose VERTICES are the indivisible
items and whose value of a bundle is the number of edges leaving it, is there a deterministic
polynomial-time algorithm deciding whether the vertices admit an allocation to three agents that
is both envy-free up to one item and transfer stable? Such allocations always exist and are
computable in polynomial time for one, two, and four or more agents, but for three they can fail
to exist, so the existence question becomes a decision problem, and the entry asks whether it is
polynomial or complete for nondeterministic polynomial time. The problem is in that class, both
properties being checkable in linear time.

Encoding of the valuation. `cut` counts the edges with exactly one end in a bundle, so the
valuation is NON-MONOTONE, which is the whole difficulty: adding a vertex can lower the value. An
allocation is a function from vertices to the three agents, so the parts are a partition and may
be empty, and the bundle of an agent is the set of vertices assigned to it.

Encoding of the two conditions. `EF1` is the entry's: whenever one agent values another's bundle
strictly more than its own, SOME item of that bundle can be removed to bring it down to at most
the envier's value. `TS` is the entry's: there are NO two distinct agents and an item of the first
whose transfer to the second leaves the first no worse and the second no worse, with at least one
of the two strict; the inequalities are on the values before and after, and the strictness
disjunction is what makes transfer stability a genuine condition rather than a vacuous one.

Encoding of the algorithm. The machine is a Turing machine with a read-only input tape and a work
tape, one step being one bit operation; it must halt within a polynomial number of steps and its
halting state must say whether an allocation exists. The graph is coded as its size followed by
its adjacency bits.

`main` asserts that a polynomial-time decision procedure exists; a proof of its negation implies
the problem is not polynomial, which with membership in nondeterministic polynomial time is the
other horn of the entry's question.
-/

namespace OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity

/-- `j` in binary, prefixed by its length in unary; a prefix-free code of length `O(log j)`. -/
def code (j : ℕ) : List Bool := List.replicate (Nat.bits j).length true ++ false :: Nat.bits j

/-- A move of a head. -/
inductive Mv where
  | lft : Mv
  | rgt : Mv
  | stay : Mv

/-- The action of a transition: the next state, the bit written and a move for each head. -/
structure Act (Q : ℕ) where
  st : Fin Q
  wr : Bool
  mi : Mv
  mw : Mv

/-- A configuration: the state, the two head positions and the work tape. -/
structure SConf (Q : ℕ) where
  st : Fin Q
  ip : ℕ
  wp : ℕ
  wt : ℕ → Bool

/-- The new position of a head. -/
def mvp : Mv → ℕ → ℕ
  | .lft, p => p - 1
  | .rgt, p => p + 1
  | .stay, p => p

/-- One step of the machine. -/
def sstep {Q : ℕ} (tr : Fin Q → Bool → Bool → Act Q) (x : List Bool) (c : SConf Q) : SConf Q :=
  let v := tr c.st (x.getD c.ip false) (c.wt c.wp)
  { st := v.st,
    ip := mvp v.mi c.ip,
    wp := mvp v.mw c.wp,
    wt := Function.update c.wt c.wp v.wr }

/-- The configuration after `t` steps. -/
def srun {Q : ℕ} (tr : Fin Q → Bool → Bool → Act Q) (x : List Bool) : ℕ → SConf Q → SConf Q
  | 0, c => c
  | t + 1, c => srun tr x t (sstep tr x c)

/-- The initial configuration. -/
def sinit (Q : ℕ) (h : 0 < Q) : SConf Q :=
  { st := ⟨0, h⟩, ip := 0, wp := 0, wt := fun _ => false }

/-- The number of edges with exactly one end in the bundle. -/
def cut {n : ℕ} (G : Fin n → Fin n → Bool) (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ G p.1 p.2 = true ∧ (p.1 ∈ S) ≠ (p.2 ∈ S)).card

/-- The bundle of an agent. -/
def bundle {n : ℕ} (A : Fin n → Fin 3) (i : Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n => A u = i

/-- Envy-freeness up to one item. -/
def EF1 {n : ℕ} (G : Fin n → Fin n → Bool) (A : Fin n → Fin 3) : Prop :=
  ∀ i j : Fin 3, cut G (bundle A i) < cut G (bundle A j) →
    ∃ o ∈ bundle A j, cut G ((bundle A j).erase o) ≤ cut G (bundle A i)

/-- Transfer stability: no transfer of one item leaves both agents no worse and one better. -/
def TS {n : ℕ} (G : Fin n → Fin n → Bool) (A : Fin n → Fin 3) : Prop :=
  ¬ ∃ (i j : Fin 3) (o : Fin n), i ≠ j ∧ o ∈ bundle A i ∧
    cut G (bundle A i) ≤ cut G ((bundle A i).erase o) ∧
    cut G (bundle A j) ≤ cut G (insert o (bundle A j)) ∧
    (cut G (bundle A i) < cut G ((bundle A i).erase o) ∨
      cut G (bundle A j) < cut G (insert o (bundle A j)))

/-- The code of a graph: its size and then its adjacency bits. -/
def gcode {n : ℕ} (G : Fin n → Fin n → Bool) : List Bool :=
  code n ++ (List.ofFn fun a : Fin n => List.ofFn fun b : Fin n => G a b).flatten

/-- Whether three agents admit an envy-free-up-to-one transfer-stable allocation is decidable in
polynomial time. -/
theorem main :
    ∃ (Q : ℕ) (hQ : 0 < Q) (tr : Fin Q → Bool → Bool → Act Q) (ans hl : Fin Q → Bool) (C e : ℕ),
      1 ≤ C ∧
      ∀ (n : ℕ) (G : Fin n → Fin n → Bool), 3 ≤ n →
        (∀ a b : Fin n, G a b = G b a) → (∀ a : Fin n, G a a = false) →
        (∀ u : Fin n, 1 ≤ (Finset.univ.filter fun w : Fin n => G u w = true).card) →
          ∃ t : ℕ, t ≤ C * ((gcode G).length + 2) ^ e ∧
            hl (srun tr (gcode G) t (sinit Q hQ)).st = true ∧
            (ans (srun tr (gcode G) t (sinit Q hQ)).st = true ↔
              ∃ A : Fin n → Fin 3, EF1 G A ∧ TS G A) := by
  sorry

end OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity
