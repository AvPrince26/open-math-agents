import Mathlib

/-!
# Amortized probes of a deterministic linear-space dynamic dictionary

Source: problem `deterministic-linear-space-dynamic-membership-exponent` of Left to Solve.

In Yao's cell-probe model, a deterministic dictionary stores keys of twice the logarithm of the
capacity in bits, in a linear number of cells, and supports insertions and membership queries.
Every such dictionary needs a number of probes per operation of the order of the double logarithm
of the capacity, amortized; the best upper bound is that double logarithm raised to one plus a
vanishing exponent. Is the lower bound the truth, that is, is some dictionary amortized within a
constant factor of the double logarithm?

Encoding of the model. An operation is an ADAPTIVE decision tree over cells: it may read a cell
and branch on its contents, write a value to a cell, or stop with an answer, and its cost is the
number of cells it accesses, reads and writes alike. Branching on the full contents of a cell is
what makes the model the cell-probe one: no restriction is placed on the computation between
probes, so a lower bound in it is information-theoretic. The memory is a fixed initial contents of
the cells, each holding one word, and every key has its own insertion program and its own query
program, which is the most liberal reading - a structure may do anything that depends only on the
key and the cells it has read.

Encoding of the guarantee. A run threads the memory through the operations, accumulating the cost
and checking every membership answer against the keys inserted SO FAR, which is the correctness
requirement on every legal sequence. Legal means at most twice the capacity in operations with at
most the capacity in DISTINCT insertions, as the entry prescribes. The amortized bound is the
total cost over the whole sequence against the capacity times the double logarithm, with constants
independent of the capacity, so that quantifying the structure after the capacity but the
constants before it is what amortized order means.

`main` asserts that some linear-space dictionary meets the double-logarithmic bound; a proof of
its negation says the amortized cost divided by the double logarithm is unbounded for every
constant space factor.
-/

namespace OMA.S_deterministic_linear_space_dynamic_membership_exponent

/-- The word length: twice the logarithm of the capacity, rounded up. -/
def wb (N : ℕ) : ℕ := 2 * Nat.clog 2 N

/-- A cell-probe program: read a cell and branch on its contents, write a cell, or answer. -/
inductive Prog (S B : ℕ) where
  | rd : Fin S → (Fin B → Prog S B) → Prog S B
  | wr : Fin S → Fin B → Prog S B → Prog S B
  | out : Bool → Prog S B

/-- Running a program: its answer, the new memory and the number of cells accessed. -/
def exec {S B : ℕ} : Prog S B → (Fin S → Fin B) → Bool × (Fin S → Fin B) × ℕ
  | .rd c k, m =>
      let r := exec (k (m c)) m
      (r.1, r.2.1, r.2.2 + 1)
  | .wr c v p, m =>
      let r := exec p (Function.update m c v)
      (r.1, r.2.1, r.2.2 + 1)
  | .out b, m => (b, m, 0)

/-- Running a sequence of operations: the memory, the total cost, and whether every membership
answer was right for the keys inserted so far. -/
def runOps {S B : ℕ} (ins qry : Fin B → Prog S B) :
    List (Bool × Fin B) → (Fin S → Fin B) → List (Fin B) → (Fin S → Fin B) × ℕ × Bool
  | [], m, _ => (m, 0, true)
  | (true, x) :: os, m, ks =>
      let r := exec (ins x) m
      let q := runOps ins qry os r.2.1 (x :: ks)
      (q.1, r.2.2 + q.2.1, q.2.2)
  | (false, x) :: os, m, ks =>
      let r := exec (qry x) m
      let q := runOps ins qry os r.2.1 ks
      (q.1, r.2.2 + q.2.1, (r.1 == decide (x ∈ ks)) && q.2.2)

/-- The number of distinct keys inserted by a sequence. -/
def nins {B : ℕ} (os : List (Bool × Fin B)) : ℕ :=
  ((os.filter fun o => o.1).map fun o => o.2).dedup.length

/-- Some deterministic dictionary in linear space answers within a constant times the double
logarithm of the capacity, amortized. -/
theorem main :
    ∃ C A : ℕ, 1 ≤ C ∧ 1 ≤ A ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ (S : ℕ) (m0 : Fin S → Fin (2 ^ wb N)) (ins qry : Fin (2 ^ wb N) → Prog S (2 ^ wb N)),
          S ≤ C * N ∧
          ∀ os : List (Bool × Fin (2 ^ wb N)), os.length ≤ 2 * N → nins os ≤ N →
            (runOps ins qry os m0 []).2.2 = true ∧
              (runOps ins qry os m0 []).2.1 ≤ A * (Nat.log 2 (Nat.log 2 N) + 1) * N := by
  sorry

end OMA.S_deterministic_linear_space_dynamic_membership_exponent
