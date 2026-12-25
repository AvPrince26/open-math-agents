import Mathlib

/-!
# Is TC0 strictly weaker than NC1?

Source: problem `tc0-vs-nc1` of Left to Solve (TCS500 catalogue).

Is there a Boolean function family computable by polynomial-size formulas (`NC1`) that, for every
fixed depth `d` and polynomial size bound, cannot be computed by depth-`d` circuits of AND, OR, NOT
and MAJORITY gates of that size (nonuniform `TC0 ≠ NC1`)?

Encoding. A function family assigns to every `n` a function `(Fin n → Bool) → Bool`. A formula is a
tree built from variables and constants with negation and binary conjunction and disjunction, and
its size is its number of nodes; the family is in nonuniform `NC1` if some `A, k` bound the sizes of
formulas computing it by `A (n + 1) ^ k`.

A threshold circuit with `n` inputs and `m + 1` gates assigns to every gate a variable, a constant,
the negation of an earlier gate, or the conjunction, disjunction or majority of a list of earlier
gates (unbounded fan-in; gates may be reused). Majority is `true` when at least half of the listed
inputs are `true`. Its size is its number of gates and its depth is the length of the longest path
to its last gate, whose value is the output. `main` asserts the positive answer: some family in
`NC1` is such that for every depth `d` and every polynomial bound infinitely many `n` admit no such
circuit. A proof of its negation answers the question negatively.
-/

namespace OMA.S_tc0_vs_nc1

/-- A Boolean formula over `n` variables. -/
inductive Formula (n : ℕ) where
  | var : Fin n → Formula n
  | const : Bool → Formula n
  | not : Formula n → Formula n
  | and : Formula n → Formula n → Formula n
  | or : Formula n → Formula n → Formula n

/-- The number of nodes of a formula. -/
def Formula.size {n : ℕ} : Formula n → ℕ
  | var _ => 1
  | const _ => 1
  | not f => f.size + 1
  | and f g => f.size + g.size + 1
  | or f g => f.size + g.size + 1

/-- The value of a formula on the input `x`. -/
def Formula.eval {n : ℕ} (x : Fin n → Bool) : Formula n → Bool
  | var i => x i
  | const b => b
  | not f => !f.eval x
  | and f g => f.eval x && g.eval x
  | or f g => f.eval x || g.eval x

/-- A gate number `k` of a threshold circuit. -/
inductive TGate (n k : ℕ) where
  | var : Fin n → TGate n k
  | const : Bool → TGate n k
  | not : Fin k → TGate n k
  | and : List (Fin k) → TGate n k
  | or : List (Fin k) → TGate n k
  | maj : List (Fin k) → TGate n k

/-- A threshold circuit with `n` inputs and `m + 1` gates. -/
abbrev TCircuit (n m : ℕ) := (i : Fin (m + 1)) → TGate n i.val

/-- The value of gate `i` on the input `x`. -/
def gateVal {n m : ℕ} (C : TCircuit n m) (x : Fin n → Bool) (i : Fin (m + 1)) : Bool :=
  match C i with
  | .var j => x j
  | .const b => b
  | .not a => !gateVal C x ⟨a.val, a.isLt.trans i.isLt⟩
  | .and l => l.all fun a => gateVal C x ⟨a.val, a.isLt.trans i.isLt⟩
  | .or l => l.any fun a => gateVal C x ⟨a.val, a.isLt.trans i.isLt⟩
  | .maj l => 2 * (l.filter fun a => gateVal C x ⟨a.val, a.isLt.trans i.isLt⟩).length ≥ l.length
termination_by i.val
decreasing_by
  · exact a.isLt
  · exact a.isLt
  · exact a.isLt
  · exact a.isLt

/-- The depth of gate `i`: the length of the longest path of gates below it. -/
def gateDepth {n m : ℕ} (C : TCircuit n m) (i : Fin (m + 1)) : ℕ :=
  match C i with
  | .var _ => 0
  | .const _ => 0
  | .not a => gateDepth C ⟨a.val, a.isLt.trans i.isLt⟩ + 1
  | .and l => (l.map fun a => gateDepth C ⟨a.val, a.isLt.trans i.isLt⟩).max?.getD 0 + 1
  | .or l => (l.map fun a => gateDepth C ⟨a.val, a.isLt.trans i.isLt⟩).max?.getD 0 + 1
  | .maj l => (l.map fun a => gateDepth C ⟨a.val, a.isLt.trans i.isLt⟩).max?.getD 0 + 1
termination_by i.val
decreasing_by
  · exact a.isLt
  · exact a.isLt
  · exact a.isLt
  · exact a.isLt

/-- Some family of polynomial-size formulas has no constant-depth polynomial-size threshold
circuits. -/
theorem main :
    ∃ F : (n : ℕ) → (Fin n → Bool) → Bool,
      (∃ A k : ℕ, ∀ n : ℕ, ∃ f : Formula n, f.size ≤ A * (n + 1) ^ k ∧ ∀ x, f.eval x = F n x) ∧
      ∀ d A k : ℕ, {n : ℕ | ∀ (m : ℕ), m + 1 ≤ A * (n + 1) ^ k → ∀ C : TCircuit n m,
        gateDepth C (Fin.last m) ≤ d →
          ∃ x : Fin n → Bool, gateVal C x (Fin.last m) ≠ F n x}.Infinite := by
  sorry

end OMA.S_tc0_vs_nc1
