import Mathlib

/-!
# Is planar minimum-dilation triangulation NP-hard?

Source: problem `minimum-dilation-triangulation-complexity` of Left to Solve.

Given a finite set `P` of at least three points in the plane with rational coordinates, not all on
one line, and a rational threshold `t > 1`, is it NP-hard to decide whether some straight-line
triangulation of `P` has dilation at most `t`, that is, whether for every pair of points of `P` the
triangulation contains a path between them of Euclidean length at most `t` times their distance?

Encoding. Points are pairs of rationals. Two segments cross when their relative interiors meet: the
intersection point of two segments with rational endpoints is rational, so the condition is stated
over the rationals and loses nothing; segments sharing only an endpoint do not cross, while a
segment containing another collinear segment does. A triangulation of `P` is a maximal
crossing-free set of segments between points of `P`, which is the standard description and makes
every point a vertex and every bounded face a triangle; it is given as a symmetric irreflexive
relation `T` on the point indices, maximal in the sense that any further pair would cross a segment
of `T`. A path is a list of indices whose consecutive pairs lie in `T`, and its length is the sum
of the Euclidean lengths of its segments; the dilation condition asks for a path of length at most
`t` times the distance of the two points, which avoids speaking of a shortest path.

Instances are bit strings: `code j` writes `j` in binary prefixed by its length in unary, an
integer is a sign bit and that code, a rational is its numerator and denominator, and an instance
lists the number of points, their coordinates and the threshold. A string that codes no valid
instance is a no-instance. `NP` is taken in its verifier form, equivalent to acceptance by a
nondeterministic machine in polynomial time. NP-hardness is stated as: every `NP` language reduces
to the yes-instances by a polynomial-time many-one reduction, the reductions being deterministic
multi-stack Turing machines with a polynomial bound on their number of steps
(`Turing.TM2ComputableInPolyTime`, polynomially equivalent to multitape Turing machines). `main`
asserts NP-hardness; a proof of its negation answers the question negatively. -/

namespace OMA.S_minimum_dilation_triangulation_complexity

/-- `j` in binary, prefixed by its length in unary; a prefix-free code of length `O(log j)`. -/
def code (j : ℕ) : List Bool := List.replicate (Nat.bits j).length true ++ false :: Nat.bits j

/-- A pairing of two strings, with the first one's length in front. -/
def pair (x w : List Bool) : List Bool := code x.length ++ x ++ w

/-- An integer: a sign bit and the code of its absolute value. -/
def intCode (z : ℤ) : List Bool := decide (z < 0) :: code z.natAbs

/-- A rational: its numerator and its denominator. -/
def ratCode (q : ℚ) : List Bool := intCode q.num ++ code q.den

/-- The instance: the number of points, their coordinates, then the threshold. -/
def instCode {m : ℕ} (p : Fin m → ℚ × ℚ) (t : ℚ) : List Bool :=
  code m ++ (List.ofFn fun i => ratCode (p i).1 ++ ratCode (p i).2).flatten ++ ratCode t

/-- The relative interior of the segment from `a` to `b`. -/
def openSeg (a b : ℚ × ℚ) : Set (ℚ × ℚ) :=
  {z | ∃ l : ℚ, 0 < l ∧ l < 1 ∧ z.1 = a.1 + l * (b.1 - a.1) ∧ z.2 = a.2 + l * (b.2 - a.2)}

/-- Two segments cross: their relative interiors meet. -/
def Crosses (a b c d : ℚ × ℚ) : Prop := (openSeg a b ∩ openSeg c d).Nonempty

/-- The Euclidean distance between two rational points. -/
noncomputable def dist2 (a b : ℚ × ℚ) : ℝ :=
  Real.sqrt ((((a.1 - b.1 : ℚ) : ℝ)) ^ 2 + (((a.2 - b.2 : ℚ) : ℝ)) ^ 2)

/-- `T` is a triangulation of the points `p`: a maximal crossing-free set of segments. -/
def IsTriangulation {m : ℕ} (p : Fin m → ℚ × ℚ) (T : Fin m → Fin m → Bool) : Prop :=
  (∀ i, T i i = false) ∧ (∀ i j, T i j = T j i) ∧
    (∀ i j k l, T i j = true → T k l = true → ¬ Crosses (p i) (p j) (p k) (p l)) ∧
    ∀ i j, i ≠ j → T i j = false → ∃ k l, T k l = true ∧ Crosses (p i) (p j) (p k) (p l)

/-- The length of a path given by a list of point indices. -/
noncomputable def pathLen {m : ℕ} (p : Fin m → ℚ × ℚ) : List (Fin m) → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => dist2 (p a) (p b) + pathLen p (b :: rest)

/-- The list of indices is a path of `T` from `i` to `j`. -/
def IsPath {m : ℕ} (T : Fin m → Fin m → Bool) (i j : Fin m) : List (Fin m) → Prop
  | [] => False
  | [a] => a = i ∧ a = j
  | a :: b :: rest => a = i ∧ T a b = true ∧ IsPath T b j (b :: rest)

/-- Every pair of points is joined in `T` by a path of length at most `t` times their distance. -/
def HasDilation {m : ℕ} (p : Fin m → ℚ × ℚ) (T : Fin m → Fin m → Bool) (t : ℚ) : Prop :=
  ∀ i j : Fin m, ∃ w : List (Fin m), IsPath T i j w ∧ pathLen p w ≤ (t : ℝ) * dist2 (p i) (p j)

/-- The string is a yes-instance: it codes a valid instance with a triangulation of dilation at most
the threshold. -/
def IsYes (w : List Bool) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℚ × ℚ) (t : ℚ),
    3 ≤ m ∧ 1 < t ∧ (¬ ∃ a b c : ℚ, (a, b) ≠ (0, 0) ∧ ∀ i, a * (p i).1 + b * (p i).2 = c) ∧
      w = instCode p t ∧ ∃ T : Fin m → Fin m → Bool, IsTriangulation p T ∧ HasDilation p T t

/-- The language `A` is in `NP`: a polynomial-time verifier with polynomially long witnesses. -/
def InNP (A : List Bool → Prop) : Prop :=
  ∃ (V : List Bool → Bool) (C k : ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime id Computability.encodeBool V) ∧
      ∀ x : List Bool,
        A x ↔ ∃ w : List Bool, w.length ≤ C * (x.length + 1) ^ k ∧ V (pair x w) = true

/-- Minimum-dilation triangulation is NP-hard. -/
theorem main :
    ∀ A : List Bool → Prop, InNP A →
      ∃ f : List Bool → List Bool,
        Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧ ∀ x : List Bool, A x ↔ IsYes (f x) := by
  sorry

end OMA.S_minimum_dilation_triangulation_complexity
