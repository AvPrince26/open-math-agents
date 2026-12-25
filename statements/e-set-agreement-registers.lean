import Mathlib

/-!
# Registers needed for obstruction-free k-set agreement

Source: problem `e-set-agreement-registers` of Left to Solve.

For all `n > k ≥ 1`, does every deterministic obstruction-free one-shot `k`-set-agreement protocol
for `n` processes using only atomic read/write registers need at least `n - k + 1` registers? That
many suffice, and lower bounds of the shape `n / k` are known; the consensus case `k = 1` took
decades and was settled at `n`.

Encoding of the model. A protocol gives each process an initial local state from its input, an
operation to perform in each local state, and a new local state from the value it has read; an
operation reads a register, writes a value to a register, or decides a value. Local states and
register contents are natural numbers, so neither the state space nor the register size is
bounded: the complexity measured here is the NUMBER of registers. A configuration holds the local
state of every process and the contents of every register. One step of a process applies its
operation: a read updates its state from the register, a write updates the register and its state,
and a process that has decided no longer moves, so a decided configuration is a fixed point for
it. A schedule is a list of processes and `runS` applies their steps in order, which is exactly an
asynchronous execution with an adversarial scheduler, since every interleaving is a list.

Obstruction-freedom: from every configuration reachable from every initial configuration, a
process running solo decides after finitely many of its own steps. Validity: a decided value is
the input of some process. Agreement: no `k + 1` processes decide pairwise distinct values, which
is the condition that at most `k` values are decided, stated without finite sets.

`main` asserts that every such protocol uses at least `n - k + 1` registers; a proof of its
negation is a protocol with fewer registers for some `n` and `k`.
-/

namespace OMA.S_e_set_agreement_registers

/-- An operation: read a register, write a value to a register, or decide a value. -/
inductive Op (r : ℕ) where
  | rd : Fin r → Op r
  | wr : Fin r → ℕ → Op r
  | dec : ℕ → Op r

/-- A protocol: an initial state from the input, an operation in each state, and a new state from
the value read. -/
structure Prot (n r : ℕ) where
  init : Fin n → ℕ → ℕ
  op : Fin n → ℕ → Op r
  upd : Fin n → ℕ → ℕ → ℕ

/-- A configuration: the local states and the register contents. -/
structure Conf (n r : ℕ) where
  st : Fin n → ℕ
  mem : Fin r → ℕ

/-- One step of process `i`. -/
def stepP {n r : ℕ} (P : Prot n r) (i : Fin n) (c : Conf n r) : Conf n r :=
  match P.op i (c.st i) with
  | .rd j => { c with st := Function.update c.st i (P.upd i (c.st i) (c.mem j)) }
  | .wr j v =>
      { st := Function.update c.st i (P.upd i (c.st i) 0), mem := Function.update c.mem j v }
  | .dec _ => c

/-- The configuration after a schedule. -/
def runS {n r : ℕ} (P : Prot n r) (sch : List (Fin n)) (c : Conf n r) : Conf n r :=
  sch.foldl (fun d i => stepP P i d) c

/-- The initial configuration for the inputs `x`. -/
def initConf {n r : ℕ} (P : Prot n r) (x : Fin n → ℕ) : Conf n r :=
  { st := fun i => P.init i (x i), mem := fun _ => 0 }

/-- The protocol solves `k`-set agreement and is obstruction-free. -/
def IsKSet {n r : ℕ} (k : ℕ) (P : Prot n r) : Prop :=
  (∀ (x : Fin n → ℕ) (sch : List (Fin n)) (i : Fin n), ∃ (t v : ℕ),
      P.op i ((runS P (List.replicate t i) (runS P sch (initConf P x))).st i) = Op.dec v) ∧
    (∀ (x : Fin n → ℕ) (sch : List (Fin n)) (i : Fin n) (v : ℕ),
      P.op i ((runS P sch (initConf P x)).st i) = Op.dec v → ∃ j : Fin n, x j = v) ∧
    ∀ (x : Fin n → ℕ) (sch : List (Fin n)) (f : Fin (k + 1) → Fin n) (vs : Fin (k + 1) → ℕ),
      (∀ a : Fin (k + 1), P.op (f a) ((runS P sch (initConf P x)).st (f a)) = Op.dec (vs a)) →
        ¬ Function.Injective vs

/-- Every obstruction-free one-shot `k`-set-agreement protocol for `n` processes uses at least
`n - k + 1` read/write registers. -/
theorem main :
    ∀ (n k r : ℕ) (P : Prot n r), 1 ≤ k → k < n → IsKSet k P → n - k + 1 ≤ r := by
  sorry

end OMA.S_e_set_agreement_registers
