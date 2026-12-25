import Mathlib

/-!
# Multiple context-free languages that are indexed

Source: problem `mcfl-meets-indexed` of Left to Solve.

If a language has both a multiple context-free grammar and an indexed grammar, does it have a
WELL-NESTED multiple context-free grammar? A positive answer would follow from a suggestion of
Salvati, and it would say that two very different generalizations of the context-free languages
meet exactly in the class linguists use.

Encoding of multiple context-free grammars, after Seki, Matsumura, Fujii and Kasami. Each
nonterminal has a dimension and derives TUPLES of strings of that length. A rule has a head, a
list of body nonterminals and, for each component of the head, a sequence of items; an item is a
terminal or a variable naming the `l`-th component of the `j`-th body nonterminal. `WF` is the
well-formedness of a grammar: the number of components matches the dimension, every variable is in
range, and every variable of every body nonterminal occurs EXACTLY ONCE across the components of
the head, which is the usual linear and non-deleting restriction that defines the class. `Der`
derives a tuple by instantiating each component with the tuples derived by the body, and the
language is the set of strings derived by the start symbol, whose dimension is one.

Encoding of well-nestedness, after Kuhlmann and Kanazawa. `trace` is the sequence of variables of
a rule in the order they appear, reading the components of the head one after another. A rule is
well-nested when the components of each body nonterminal appear IN ORDER, and when no two distinct
body nonterminals CROSS, that is no four positions carry the first and third variable from one
body nonterminal and the second and fourth from another. Crossing is what well-nested grammars
forbid, and it is the only difference from the general class.

Encoding of indexed grammars, after Aho. A sentential form is a sequence of terminals and
nonterminals, each nonterminal carrying a stack of indices. Productions come in the three standard
forms: COPY, which replaces a nonterminal by a sequence of symbols, every nonterminal of which
inherits the whole stack; PUSH, which puts one index on the stack; and POP, which consumes the top
index and distributes the rest. Every indexed grammar has an equivalent one in these three forms,
so this is no restriction. A derivation is the reflexive transitive closure of one step, and the
language is the set of terminal strings reached from the start symbol with an empty stack.

`main` asserts the implication; a proof of its negation is a language with both kinds of grammar
and no well-nested multiple context-free grammar.
-/

namespace OMA.S_mcfl_meets_indexed

/-- An item of a component of a rule: a terminal, or the `l`-th component of the `j`-th body
nonterminal. -/
inductive Item (T : ℕ) where
  | tm : Fin T → Item T
  | var : ℕ → ℕ → Item T
  deriving DecidableEq

/-- A rule: a head, a list of body nonterminals, and one sequence of items per component. -/
structure Rule (N T : ℕ) where
  head : Fin N
  body : List (Fin N)
  comps : List (List (Item T))

/-- A multiple context-free grammar: a dimension for each nonterminal, rules and a start symbol. -/
structure MCFG (N T : ℕ) where
  dim : Fin N → ℕ
  rules : List (Rule N T)
  start : Fin N

/-- Well-formedness: the components match the dimension, variables are in range, and every variable
of every body nonterminal occurs exactly once among the components of the head. -/
def WF {N T : ℕ} (G : MCFG N T) : Prop :=
  G.dim G.start = 1 ∧ (∀ A : Fin N, 1 ≤ G.dim A) ∧
    ∀ r ∈ G.rules, r.comps.length = G.dim r.head ∧
      (∀ it ∈ r.comps.flatten, ∀ j l : ℕ, it = Item.var j l →
        j < r.body.length ∧ l < G.dim (r.body.getD j G.start)) ∧
      ∀ j l : ℕ, j < r.body.length → l < G.dim (r.body.getD j G.start) →
        (r.comps.flatten.filter fun it => decide (it = Item.var j l)).length = 1

/-- The tuples derived by a nonterminal. -/
inductive Der {N T : ℕ} (G : MCFG N T) : Fin N → List (List (Fin T)) → Prop
  | rule : ∀ (r : Rule N T) (vs : List (List (List (Fin T)))), r ∈ G.rules →
      vs.length = r.body.length →
      (∀ j : ℕ, j < r.body.length → Der G (r.body.getD j G.start) (vs.getD j [])) →
      Der G r.head
        (r.comps.map fun comp =>
          (comp.map fun it =>
            match it with
            | .tm a => [a]
            | .var j l => (vs.getD j []).getD l []).flatten)

/-- The language of a multiple context-free grammar. -/
def lang {N T : ℕ} (G : MCFG N T) : Set (List (Fin T)) := {x : List (Fin T) | Der G G.start [x]}

/-- The variables of a rule in the order they appear. -/
def trace {N T : ℕ} (r : Rule N T) : List (ℕ × ℕ) :=
  r.comps.flatten.filterMap fun it =>
    match it with
    | .tm _ => none
    | .var j l => some (j, l)

/-- A rule is well-nested: the components of each body nonterminal appear in order, and no two body
nonterminals cross. -/
def WellNestedRule {N T : ℕ} (r : Rule N T) : Prop :=
  (∀ p1 p2 : ℕ, p1 < p2 → p2 < (trace r).length →
      ((trace r).getD p1 (0, 0)).1 = ((trace r).getD p2 (0, 0)).1 →
        ((trace r).getD p1 (0, 0)).2 < ((trace r).getD p2 (0, 0)).2) ∧
    ∀ p1 p2 p3 p4 : ℕ, p1 < p2 → p2 < p3 → p3 < p4 → p4 < (trace r).length →
      ¬ (((trace r).getD p1 (0, 0)).1 = ((trace r).getD p3 (0, 0)).1 ∧
        ((trace r).getD p2 (0, 0)).1 = ((trace r).getD p4 (0, 0)).1 ∧
        ((trace r).getD p1 (0, 0)).1 ≠ ((trace r).getD p2 (0, 0)).1)

/-- A grammar is well-nested when all its rules are. -/
def WellNested {N T : ℕ} (G : MCFG N T) : Prop := ∀ r ∈ G.rules, WellNestedRule r

/-- A symbol of a sentential form: a terminal, or a nonterminal with its stack of indices. -/
inductive ISym (N T M : ℕ) where
  | tm : Fin T → ISym N T M
  | nt : Fin N → List (Fin M) → ISym N T M

/-- An indexed grammar in the three standard production forms. -/
structure IGram (N T M : ℕ) where
  cpy : List (Fin N × List (Fin N ⊕ Fin T))
  psh : List (Fin N × Fin M × Fin N)
  pop : List (Fin N × Fin M × List (Fin N ⊕ Fin T))
  start : Fin N

/-- The symbols of a production body, each nonterminal carrying the stack. -/
def expand {N T M : ℕ} (st : List (Fin M)) (al : List (Fin N ⊕ Fin T)) : List (ISym N T M) :=
  al.map fun y =>
    match y with
    | .inl A => ISym.nt A st
    | .inr a => ISym.tm a

/-- One derivation step of an indexed grammar. -/
inductive IStep {N T M : ℕ} (H : IGram N T M) : List (ISym N T M) → List (ISym N T M) → Prop
  | cpy : ∀ (u v : List (ISym N T M)) (A : Fin N) (st : List (Fin M))
      (al : List (Fin N ⊕ Fin T)), (A, al) ∈ H.cpy →
      IStep H (u ++ ISym.nt A st :: v) (u ++ expand st al ++ v)
  | psh : ∀ (u v : List (ISym N T M)) (A : Fin N) (f : Fin M) (B : Fin N) (st : List (Fin M)),
      (A, f, B) ∈ H.psh →
      IStep H (u ++ ISym.nt A st :: v) (u ++ ISym.nt B (f :: st) :: v)
  | pop : ∀ (u v : List (ISym N T M)) (A : Fin N) (f : Fin M) (al : List (Fin N ⊕ Fin T))
      (st : List (Fin M)), (A, f, al) ∈ H.pop →
      IStep H (u ++ ISym.nt A (f :: st) :: v) (u ++ expand st al ++ v)

/-- The language of an indexed grammar. -/
def ilang {N T M : ℕ} (H : IGram N T M) : Set (List (Fin T)) :=
  {x : List (Fin T) |
    Relation.ReflTransGen (IStep H) [ISym.nt H.start []] (x.map ISym.tm)}

/-- Every multiple context-free language that is indexed has a well-nested multiple context-free
grammar. -/
theorem main :
    ∀ (T : ℕ) (L : Set (List (Fin T))),
      (∃ (N : ℕ) (G : MCFG N T), WF G ∧ lang G = L) →
      (∃ (N M : ℕ) (H : IGram N T M), ilang H = L) →
        ∃ (N : ℕ) (G : MCFG N T), WF G ∧ WellNested G ∧ lang G = L := by
  sorry

end OMA.S_mcfl_meets_indexed
