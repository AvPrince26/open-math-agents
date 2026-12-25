import Mathlib

/-!
# Does NP have polynomial-size circuits?

Source: problem `np-not-in-ppoly` of Left to Solve (TCS500 catalogue).

Is there a language in `NP` that cannot be decided by any family of Boolean circuits of polynomial
size (`NP ⊄ P/poly`)? Exactly: some `L` in `NP` such that for all `A, k` infinitely many `n` have
no circuit of size at most `A (n + 1) ^ k` for `L` restricted to `n`-bit inputs.

Encoding. A language is a predicate on bit strings. It is in `NP` if there are a polynomial `p` and
a verifier `V : List Bool → Bool`, computable by a deterministic multi-stack Turing machine with a
polynomial bound on its number of steps (`Turing.TM2ComputableInPolyTime`, polynomially equivalent
to multitape Turing machines), with `L x ↔ ∃ w, w.length ≤ p.eval x.length ∧ V (pair x w) = true`,
where `pair x w` writes the length of `x` in a prefix-free binary code, then `x`, then `w`.

A Boolean circuit with `n` inputs and `m + 1` gates assigns to every gate an input variable, a
constant, a negation of an earlier gate or the conjunction or disjunction of two earlier gates (so
circuits are acyclic and gates may be reused); its size is its number of gates `m + 1` and its
output is the value of the last gate. `main` asserts the positive answer; a proof of its negation
answers the question negatively.
-/

namespace OMA.S_np_not_in_ppoly

/-- `k` in binary, prefixed by its length in unary; a prefix-free code of length `O(log k)`. -/
def code (k : ℕ) : List Bool := List.replicate (Nat.bits k).length true ++ false :: Nat.bits k

/-- The pair `(x, w)` as one bit string. -/
def pair (x w : List Bool) : List Bool := code x.length ++ x ++ w

/-- The language `L` is in `NP`. -/
def IsInNP (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool → Bool) (p : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime id Computability.encodeBool V) ∧
      ∀ x : List Bool, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (pair x w) = true

/-- A gate number `k` of a Boolean circuit. -/
inductive BGate (n k : ℕ) where
  | var : Fin n → BGate n k
  | const : Bool → BGate n k
  | not : Fin k → BGate n k
  | and : Fin k → Fin k → BGate n k
  | or : Fin k → Fin k → BGate n k

/-- A Boolean circuit with `n` inputs and `m + 1` gates. -/
abbrev BCircuit (n m : ℕ) := (i : Fin (m + 1)) → BGate n i.val

/-- The value of gate `i` on the input `x`. -/
def gateVal {n m : ℕ} (C : BCircuit n m) (x : Fin n → Bool) (i : Fin (m + 1)) : Bool :=
  match C i with
  | .var j => x j
  | .const b => b
  | .not a => !gateVal C x ⟨a.val, a.isLt.trans i.isLt⟩
  | .and a b => gateVal C x ⟨a.val, a.isLt.trans i.isLt⟩ && gateVal C x ⟨b.val, b.isLt.trans i.isLt⟩
  | .or a b => gateVal C x ⟨a.val, a.isLt.trans i.isLt⟩ || gateVal C x ⟨b.val, b.isLt.trans i.isLt⟩
termination_by i.val
decreasing_by
  · exact a.isLt
  · exact a.isLt
  · exact b.isLt
  · exact a.isLt
  · exact b.isLt

/-- The output of the circuit on the input `x`: the value of its last gate. -/
def output {n m : ℕ} (C : BCircuit n m) (x : Fin n → Bool) : Bool := gateVal C x (Fin.last m)

/-- Some language in `NP` has no polynomial-size circuits. -/
theorem main :
    ∃ L : List Bool → Prop, IsInNP L ∧
      ∀ A k : ℕ, {n : ℕ | ∀ (m : ℕ), m + 1 ≤ A * (n + 1) ^ k → ∀ C : BCircuit n m,
        ∃ x : Fin n → Bool, ¬(output C x = true ↔ L (List.ofFn x))}.Infinite := by
  sorry

end OMA.S_np_not_in_ppoly
