import Mathlib

/-!
# Separating two timed languages by a deterministic timed automaton

Source: problem `deterministic-separability-timed` of Left to Solve.

Given two nondeterministic timed automata with silent moves, decide whether some deterministic
timed automaton, with any number of clocks and any constants, accepts every timed word of the
first and no timed word of the second. Is there an algorithm? It is known to be decidable when the
number of clocks of the separator is fixed in advance.

Encoding of the automata. Locations and clocks are naturals, so no dependent types appear and an
automaton is finite data that can be coded as a bit string. An atomic clock constraint is a clock,
a comparison and a RATIONAL constant, the comparisons being less than, at most, equal, at least
and greater than; rational constants matter, since a guard such as one half cannot be replaced by
an integer one without rescaling time. A transition is a source, a label, which is zero for a
silent move and `j + 1` for the letter `j`, a guard, a list of clocks to reset and a target; an
automaton is a number of locations, a number of clocks, a list of transitions and a list of
accepting locations, the initial location being zero.

Encoding of the semantics. A clock valuation sends clocks to reals; a delay adds the same amount
to every clock and a reset puts the listed clocks back to zero. A timed word is a list of pairs of
a letter and the delay since the previous letter. `Run` carries, besides the location and the
valuation, the time elapsed SINCE THE LAST VISIBLE LETTER, so that a silent move consumes time
without losing it: a visible transition appends the letter together with the whole delay
accumulated before it, which is the standard semantics of silent moves. A word is accepted when
some run on it ends in an accepting location.

A deterministic automaton has no silent moves and no two distinct transitions with the same source
and the same letter whose guards are jointly satisfiable. `Separates D A B` says that `D` accepts
every word of `A` and no word of `B`. `main` asserts that a computable function of the codes of
the two automata decides whether such a separator exists, computability being Mathlib's, with no
resource bound; a proof of its negation says that the problem is undecidable.
-/

namespace OMA.S_deterministic_separability_timed

/-- `j` in binary, prefixed by its length in unary; a prefix-free code of length `O(log j)`. -/
def code (j : ℕ) : List Bool := List.replicate (Nat.bits j).length true ++ false :: Nat.bits j

/-- A pairing of two strings, with the first one's length in front. -/
def pair (x w : List Bool) : List Bool := code x.length ++ x ++ w

/-- An atomic clock constraint: a clock, a comparison and a rational constant. -/
abbrev Atom := ℕ × ℕ × ℚ

/-- A transition: source, label, guard, clocks to reset, target. -/
abbrev Tran := ℕ × ℕ × List Atom × List ℕ × ℕ

/-- A timed automaton. -/
structure TA where
  locs : ℕ
  clks : ℕ
  trs : List Tran
  acc : List ℕ

/-- The atomic constraint holds in the valuation. -/
def atomHolds (v : ℕ → ℝ) (g : Atom) : Prop :=
  match g.2.1 with
  | 0 => v g.1 < (g.2.2 : ℝ)
  | 1 => v g.1 ≤ (g.2.2 : ℝ)
  | 2 => v g.1 = (g.2.2 : ℝ)
  | 3 => (g.2.2 : ℝ) ≤ v g.1
  | _ => (g.2.2 : ℝ) < v g.1

/-- Every atomic constraint of the guard holds. -/
def guardHolds (v : ℕ → ℝ) (gs : List Atom) : Prop := ∀ g ∈ gs, atomHolds v g

/-- The valuation after a delay. -/
def delay (v : ℕ → ℝ) (t : ℝ) : ℕ → ℝ := fun c => v c + t

/-- The valuation after resetting the listed clocks. -/
def resetC (v : ℕ → ℝ) (rs : List ℕ) : ℕ → ℝ := fun c => if c ∈ rs then 0 else v c

/-- A run of the automaton: the timed word read, the location, the valuation and the time elapsed
since the last visible letter. -/
inductive Run (A : TA) : List (ℕ × ℝ) → ℕ → (ℕ → ℝ) → ℝ → Prop
  | start : Run A [] 0 (fun _ => 0) 0
  | silent (w : List (ℕ × ℝ)) (l : ℕ) (v : ℕ → ℝ) (s t : ℝ) (tr : Tran) :
      Run A w l v s → tr ∈ A.trs → tr.1 = l → tr.2.1 = 0 → 0 ≤ t →
        guardHolds (delay v t) tr.2.2.1 →
          Run A w tr.2.2.2.2 (resetC (delay v t) tr.2.2.2.1) (s + t)
  | step (w : List (ℕ × ℝ)) (l a : ℕ) (v : ℕ → ℝ) (s t : ℝ) (tr : Tran) :
      Run A w l v s → tr ∈ A.trs → tr.1 = l → tr.2.1 = a + 1 → 0 ≤ t →
        guardHolds (delay v t) tr.2.2.1 →
          Run A (w ++ [(a, s + t)]) tr.2.2.2.2 (resetC (delay v t) tr.2.2.2.1) 0

/-- The automaton accepts the timed word. -/
def Accepts (A : TA) (w : List (ℕ × ℝ)) : Prop :=
  ∃ (l : ℕ) (v : ℕ → ℝ) (s : ℝ), Run A w l v s ∧ l ∈ A.acc

/-- The automaton is deterministic: no silent moves and no two distinct transitions with the same
source and letter whose guards are jointly satisfiable. -/
def IsDet (A : TA) : Prop :=
  (∀ tr ∈ A.trs, tr.2.1 ≠ 0) ∧
    ∀ tr1 ∈ A.trs, ∀ tr2 ∈ A.trs, tr1.1 = tr2.1 → tr1.2.1 = tr2.2.1 →
      (∃ v : ℕ → ℝ, guardHolds v tr1.2.2.1 ∧ guardHolds v tr2.2.2.1) → tr1 = tr2

/-- `D` separates the language of `A` from the language of `B`. -/
def Separates (D A B : TA) : Prop :=
  (∀ w : List (ℕ × ℝ), Accepts A w → Accepts D w) ∧
    ∀ w : List (ℕ × ℝ), Accepts B w → ¬ Accepts D w

/-- The code of a rational: its sign, the absolute value of its numerator and its denominator. -/
def ratCode (q : ℚ) : List Bool := decide (q.num < 0) :: (code q.num.natAbs ++ code q.den)

/-- The code of an atomic constraint. -/
def atomCode (g : Atom) : List Bool := code g.1 ++ code g.2.1 ++ ratCode g.2.2

/-- The code of a transition. -/
def tranCode (tr : Tran) : List Bool :=
  code tr.1 ++ code tr.2.1 ++ code tr.2.2.1.length ++ (tr.2.2.1.map atomCode).flatten ++
    code tr.2.2.2.1.length ++ (tr.2.2.2.1.map code).flatten ++ code tr.2.2.2.2

/-- The code of an automaton. -/
def taCode (A : TA) : List Bool :=
  code A.locs ++ code A.clks ++ code A.trs.length ++ (A.trs.map tranCode).flatten ++
    code A.acc.length ++ (A.acc.map code).flatten

/-- Separability of two timed languages by a deterministic timed automaton is decidable. -/
theorem main :
    ∃ f : List Bool → Bool, Computable f ∧
      ∀ A B : TA,
        (f (pair (taCode A) (taCode B)) = true ↔ ∃ D : TA, IsDet D ∧ Separates D A B) := by
  sorry

end OMA.S_deterministic_separability_timed
