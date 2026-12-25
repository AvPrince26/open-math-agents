import Mathlib

/-!
# Polynomial-size d-DNNF lineages for safe unions of conjunctive queries

Source: problem `intensional-extensional-conjecture` of Left to Solve.

By the dichotomy of Dalvi and Suciu, probabilistic evaluation of a Boolean union of conjunctive
queries over tuple-independent databases is either in polynomial time, when the query is SAFE, or
hard for sharp-P. The question of Jha and Suciu is whether every safe query has lineages computed
by deterministic decomposable circuits of polynomial size.

Encoding of the data. A schema is a number of relations with arities, and over a domain of size
`d` a FACT is a relation together with a tuple of domain elements; an instance is a Boolean on
facts, so the facts present are the true ones. A query is a list of conjunctive queries, each a
list of atoms over a common set of variables, and it holds on an instance when some disjunct has a
valuation of its variables making all its atoms facts of the instance.

Encoding of the probability. Under tuple independence each fact of the instance is present
independently with its own rational probability, so the probability of the query is the sum over
the SUBSETS of the facts of the instance of the probability of that subset, counted as the product
of the probabilities of the facts kept and of their complements for those dropped, restricted to
the subsets on which the query holds. That sum is `prob`, written exactly, with no limit or
measure.

Encoding of safety. A query is SAFE when that probability is computable in polynomial time in the
size of the input, which is the polynomial-time side of the dichotomy. It is stated with
`Turing.TM2ComputableInPolyTime`, Mathlib's polynomial-time Turing machines, on an explicit
encoding of the input: the domain size, then for each fact, in the fixed order of the enumeration
of the finite type of facts, whether it is in the instance and, when it is, the code of its
probability, numerator sign, numerator and denominator. This is DATA complexity, the query being
fixed outside.

Encoding of the circuits. A gate is a literal, a constant, a conjunction or a disjunction, so
negation occurs only at the leaves, which is negation normal form; `dval` is the value of a gate
and `dvars` the set of variables below it. DECOMPOSABLE means that the two children of every
conjunction have disjoint variable sets, and DETERMINISTIC that no assignment satisfies both
children of a disjunction; the two together are what the `d` and the first `D` of d-DNNF stand
for. The LINEAGE of the query on an instance is the Boolean function sending a subset of the facts
to the truth of the query on it, and the circuit must agree with it on EVERY assignment, with a
number of gates polynomial in the number of facts of the instance.

`main` asserts the implication for every safe query; a proof of its negation is a safe query whose
lineages need superpolynomial deterministic decomposable circuits, which is what Jha and Suciu
conjecture.
-/

namespace OMA.S_intensional_extensional_conjecture

/-- `j` in binary, prefixed by its length in unary; a prefix-free code of length `O(log j)`. -/
def code (j : ℕ) : List Bool := List.replicate (Nat.bits j).length true ++ false :: Nat.bits j

/-- The code of a rational: the sign of the numerator, then the numerator and the denominator. -/
def ratCode (x : ℚ) : List Bool := decide (x.num < 0) :: (code x.num.natAbs ++ code x.den)

/-- A fact: a relation and a tuple of domain elements. -/
abbrev Fct (R d : ℕ) (ar : Fin R → ℕ) := Σ r : Fin R, Fin (ar r) → Fin d

/-- An atom: a relation and a tuple of variables. -/
abbrev Atom (R V : ℕ) (ar : Fin R → ℕ) := Σ r : Fin R, Fin (ar r) → Fin V

/-- A conjunctive query holds: some valuation makes all its atoms facts of the instance. -/
def CQHolds {R d V : ℕ} {ar : Fin R → ℕ} (cq : List (Atom R V ar)) (I : Fct R d ar → Bool) : Prop :=
  ∃ th : Fin V → Fin d, ∀ a ∈ cq, I ⟨a.1, fun i => th (a.2 i)⟩ = true

/-- A union of conjunctive queries holds: some disjunct holds. -/
def QHolds {R d V : ℕ} {ar : Fin R → ℕ} (q : List (List (Atom R V ar)))
    (I : Fct R d ar → Bool) : Prop :=
  ∃ cq ∈ q, CQHolds cq I

open Classical in
/-- The probability of the query on a tuple-independent instance. -/
noncomputable def prob {R d V : ℕ} {ar : Fin R → ℕ} (q : List (List (Atom R V ar)))
    (I : Fct R d ar → Bool) (pr : Fct R d ar → ℚ) : ℚ :=
  ∑ S ∈ (Finset.univ.filter fun f : Fct R d ar => I f = true).powerset,
    if QHolds q fun f => decide (f ∈ S) then
      (∏ f ∈ S, pr f) *
        ∏ f ∈ (Finset.univ.filter fun f : Fct R d ar => I f = true) \ S, (1 - pr f)
    else 0

open Classical in
/-- The encoding of an input: the domain size, then for each fact whether it is in the instance and,
if so, the code of its probability. -/
noncomputable def inpCode {R d : ℕ} {ar : Fin R → ℕ} (I : Fct R d ar → Bool)
    (pr : Fct R d ar → ℚ) : List Bool :=
  code d ++ ((Finset.univ : Finset (Fct R d ar)).toList.map fun f =>
    I f :: (if I f then ratCode (pr f) else [])).flatten

/-- The query is safe: its probability is computable in polynomial time. -/
noncomputable def Safe (R V : ℕ) (ar : Fin R → ℕ) (q : List (List (Atom R V ar))) : Prop :=
  ∃ A : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id A) ∧
      ∀ (d : ℕ) (I : Fct R d ar → Bool) (pr : Fct R d ar → ℚ),
        A (inpCode I pr) = ratCode (prob q I pr)

/-- A gate of a circuit in negation normal form. -/
inductive DGate (X : Type) (k : ℕ) where
  | lit : X → Bool → DGate X k
  | tt : DGate X k
  | ff : DGate X k
  | conj : Fin k → Fin k → DGate X k
  | disj : Fin k → Fin k → DGate X k

/-- A circuit in negation normal form with `m + 1` gates. -/
abbrev DCirc (X : Type) (m : ℕ) := (i : Fin (m + 1)) → DGate X i.val

/-- The value of gate `i` on the assignment `w`. -/
def dval {X : Type} {m : ℕ} (C : DCirc X m) (w : X → Bool) (i : Fin (m + 1)) : Bool :=
  match C i with
  | .lit x b => decide (w x = b)
  | .tt => true
  | .ff => false
  | .conj a b => dval C w ⟨a.val, a.isLt.trans i.isLt⟩ && dval C w ⟨b.val, b.isLt.trans i.isLt⟩
  | .disj a b => dval C w ⟨a.val, a.isLt.trans i.isLt⟩ || dval C w ⟨b.val, b.isLt.trans i.isLt⟩
termination_by i.val
decreasing_by
  · exact a.isLt
  · exact b.isLt
  · exact a.isLt
  · exact b.isLt

/-- The variables below gate `i`. -/
def dvars {X : Type} [DecidableEq X] [Fintype X] {m : ℕ} (C : DCirc X m) (i : Fin (m + 1)) :
    Finset X :=
  match C i with
  | .lit x _ => {x}
  | .tt => ∅
  | .ff => ∅
  | .conj a b =>
      dvars C ⟨a.val, a.isLt.trans i.isLt⟩ ∪ dvars C ⟨b.val, b.isLt.trans i.isLt⟩
  | .disj a b =>
      dvars C ⟨a.val, a.isLt.trans i.isLt⟩ ∪ dvars C ⟨b.val, b.isLt.trans i.isLt⟩
termination_by i.val
decreasing_by
  · exact a.isLt
  · exact b.isLt
  · exact a.isLt
  · exact b.isLt

/-- Decomposable: the children of every conjunction have disjoint variable sets. -/
def Decomposable {X : Type} [DecidableEq X] [Fintype X] {m : ℕ} (C : DCirc X m) : Prop :=
  ∀ (i : Fin (m + 1)) (a b : Fin i.val), C i = DGate.conj a b →
    Disjoint (dvars C ⟨a.val, a.isLt.trans i.isLt⟩) (dvars C ⟨b.val, b.isLt.trans i.isLt⟩)

/-- Deterministic: no assignment satisfies both children of a disjunction. -/
def Deterministic {X : Type} {m : ℕ} (C : DCirc X m) : Prop :=
  ∀ (i : Fin (m + 1)) (a b : Fin i.val), C i = DGate.disj a b →
    ∀ w : X → Bool,
      ¬ (dval C w ⟨a.val, a.isLt.trans i.isLt⟩ = true ∧
        dval C w ⟨b.val, b.isLt.trans i.isLt⟩ = true)

/-- Every safe union of conjunctive queries has deterministic decomposable lineage circuits of
polynomial size. -/
theorem main :
    ∀ (R V : ℕ) (ar : Fin R → ℕ) (q : List (List (Atom R V ar))), Safe R V ar q →
      ∃ C c : ℕ, ∀ (d : ℕ) (I : Fct R d ar → Bool),
        ∃ (sz : ℕ) (D : DCirc (Fct R d ar) sz),
          sz + 1 ≤ C * ((Finset.univ.filter fun f : Fct R d ar => I f = true).card + 2) ^ c ∧
            Decomposable D ∧ Deterministic D ∧
            ∀ w : Fct R d ar → Bool,
              (dval D w ⟨sz, Nat.lt_succ_self sz⟩ = true ↔ QHolds q fun f => I f && w f) := by
  sorry

end OMA.S_intensional_extensional_conjecture
