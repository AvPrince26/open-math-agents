import Mathlib

/-!
# Logarithmic dynamic planar convex hull with line-stabbing queries

Source: problem `topp-12-dynamic-planar-hull-line-stabbing` of Left to Solve, Problem 12 of The
Open Problems Project.

Points are inserted and deleted in the plane, and a query asks which edges of the current convex
hull a given line crosses. Is there an always-correct, possibly randomized data structure that
runs every fixed valid sequence of operations in expected total time proportional to the number of
operations times the logarithm of the largest set size? Near-logarithmic bounds are known; the
logarithmic amortized bound with arbitrary updates and edge-reporting queries is open.

Encoding of the machine. The model is the entry's REAL RAM, written out: integer registers, real
cells, exact arithmetic and comparison on reals at unit cost, indirect load and store, jumps and
halt. The operation sequence is the input - its length in the first integer register, the
operation kinds in the following ones, the coordinates in the real cells - and the random bits
follow the kinds, as zero-one values in integer registers, which is how a randomized real RAM gets
its randomness.

Encoding of the hull. No convex-hull machinery is needed: a pair of points of the current set is a
HULL EDGE when every point of the set lies weakly on one side of the line through them and no
point of the set lies strictly between them, the second clause being what rules out spurious edges
through collinear points. A line CROSSES such an edge when it meets the open segment. Validity of
a query is the entry's: the line misses every hull vertex and the hull has nonempty interior,
written as three points that are not collinear.

Encoding of the guarantee. Correctness is exact and for every random string: after the run the
output block of each query names exactly the hull edges that query's line crosses, in either
orientation and in either of the two slots. The running time is a step count per random string,
given as a function of it, whose AVERAGE over the random strings is at most a constant times the
number of operations times the binary logarithm of two plus the largest set size - the entry's
expected total time, with the expectation over the structure's randomness only.

`main` asserts that such a structure exists. Prove or disprove.
-/

namespace OMA.S_topp_12_dynamic_planar_hull_line_stabbing

open scoped Classical

/-- Twice the signed area: positive when the third point is left of the first two. -/
def cross (a b p : ℝ × ℝ) : ℝ := (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

/-- The point lies strictly between the two others. -/
def Btw (a b q : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q = (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

/-- The pair is an edge of the convex hull of the set. -/
def IsHullEdge (S : List (ℝ × ℝ)) (a b : ℝ × ℝ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (∀ q ∈ S, ¬ Btw a b q) ∧
    ((∀ p ∈ S, 0 ≤ cross a b p) ∨ ∀ p ∈ S, cross a b p ≤ 0)

/-- The point is a vertex of the convex hull of the set. -/
def IsHullVertex (S : List (ℝ × ℝ)) (p : ℝ × ℝ) : Prop := ∃ b, IsHullEdge S p b

/-- The hull of the set has nonempty interior. -/
def HasInterior (S : List (ℝ × ℝ)) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, cross a b c ≠ 0

/-- The line through the two points crosses the hull edge. -/
def Crosses (S : List (ℝ × ℝ)) (q : (ℝ × ℝ) × (ℝ × ℝ)) (a b : ℝ × ℝ) : Prop :=
  IsHullEdge S a b ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    cross q.1 q.2 (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2)) = 0

/-- An operation: insert a point, delete a point, or query with a line through two points. -/
inductive Op where
  | ins : ℝ × ℝ → Op
  | del : ℝ × ℝ → Op
  | qry : (ℝ × ℝ) × (ℝ × ℝ) → Op

/-- The effect of one operation on the current set. -/
noncomputable def apply1 (S : List (ℝ × ℝ)) : Op → List (ℝ × ℝ)
  | .ins p => p :: S
  | .del p => S.filter fun q => decide (q ≠ p)
  | .qry _ => S

/-- The set of points after a prefix of the operations. -/
noncomputable def cur (ops : List Op) : List (ℝ × ℝ) := ops.foldl apply1 []

/-- The sequence is valid: new insertions, present deletions, and queries as the entry requires. -/
def Valid (ops : List Op) : Prop :=
  ∀ i < ops.length, ∀ o : Op, ops[i]? = some o →
    (∀ p, o = Op.ins p → p ∉ cur (ops.take i)) ∧
    (∀ p, o = Op.del p → p ∈ cur (ops.take i)) ∧
    ∀ q, o = Op.qry q → q.1 ≠ q.2 ∧ HasInterior (cur (ops.take i)) ∧
      ∀ p ∈ cur (ops.take i), IsHullVertex (cur (ops.take i)) p → cross q.1 q.2 p ≠ 0

/-- The number is the largest size the set reaches during the sequence. -/
def IsMaxSize (ops : List Op) (n : ℕ) : Prop :=
  (∀ i ≤ ops.length, (cur (ops.take i)).length ≤ n) ∧
    ∃ i ≤ ops.length, (cur (ops.take i)).length = n

/-- The kind of an operation, as the input writes it. -/
def kind : Op → ℕ
  | .ins _ => 1
  | .del _ => 2
  | .qry _ => 3

/-- The four reals of an operation, as the input writes them. -/
def reals : Op → List ℝ
  | .ins p => [p.1, p.2, 0, 0]
  | .del p => [p.1, p.2, 0, 0]
  | .qry q => [q.1.1, q.1.2, q.2.1, q.2.2]

/-- An instruction of a real RAM. -/
inductive Instr where
  | nset : ℕ → ℕ → Instr
  | nadd : ℕ → ℕ → ℕ → Instr
  | nsub : ℕ → ℕ → ℕ → Instr
  | rcast : ℕ → ℕ → Instr
  | radd : ℕ → ℕ → ℕ → Instr
  | rsub : ℕ → ℕ → ℕ → Instr
  | rmul : ℕ → ℕ → ℕ → Instr
  | rdiv : ℕ → ℕ → ℕ → Instr
  | rcmp : ℕ → ℕ → ℕ → Instr
  | rload : ℕ → ℕ → Instr
  | rstore : ℕ → ℕ → Instr
  | jnz : ℕ → ℕ → Instr
  | jmp : ℕ → Instr
  | halt : Instr
  deriving DecidableEq

/-- A configuration: the program counter, the integer registers and the real cells. -/
structure Conf where
  pc : ℕ
  nm : ℕ → ℕ
  rm : ℕ → ℝ

open Classical in
/-- One step of the real RAM. -/
noncomputable def stepC (P : List Instr) (c : Conf) : Conf :=
  match P[c.pc]? with
  | none => c
  | some (.nset i v) => { c with pc := c.pc + 1, nm := Function.update c.nm i v }
  | some (.nadd i j k) =>
      { c with pc := c.pc + 1, nm := Function.update c.nm i (c.nm j + c.nm k) }
  | some (.nsub i j k) =>
      { c with pc := c.pc + 1, nm := Function.update c.nm i (c.nm j - c.nm k) }
  | some (.rcast i j) =>
      { c with pc := c.pc + 1, rm := Function.update c.rm i ((c.nm j : ℝ)) }
  | some (.radd i j k) =>
      { c with pc := c.pc + 1, rm := Function.update c.rm i (c.rm j + c.rm k) }
  | some (.rsub i j k) =>
      { c with pc := c.pc + 1, rm := Function.update c.rm i (c.rm j - c.rm k) }
  | some (.rmul i j k) =>
      { c with pc := c.pc + 1, rm := Function.update c.rm i (c.rm j * c.rm k) }
  | some (.rdiv i j k) =>
      { c with pc := c.pc + 1, rm := Function.update c.rm i (c.rm j / c.rm k) }
  | some (.rcmp i j k) =>
      { pc := c.pc + 1, rm := c.rm,
        nm := Function.update c.nm i (if c.rm j < c.rm k then 1 else 0) }
  | some (.rload i j) =>
      { c with pc := c.pc + 1, rm := Function.update c.rm i (c.rm (c.nm j)) }
  | some (.rstore i j) =>
      { c with pc := c.pc + 1, rm := Function.update c.rm (c.nm i) (c.rm j) }
  | some (.jnz i tgt) => if c.nm i ≠ 0 then { c with pc := tgt } else { c with pc := c.pc + 1 }
  | some (.jmp tgt) => { c with pc := tgt }
  | some .halt => c

/-- The configuration after `t` steps. -/
noncomputable def runC (P : List Instr) : ℕ → Conf → Conf
  | 0, c => c
  | t + 1, c => runC P t (stepC P c)

/-- The machine has halted. -/
def HaltedC (P : List Instr) (c : Conf) : Prop := P[c.pc]? = none ∨ P[c.pc]? = some Instr.halt



/-- The input: the length, the kinds and the random bits in the integer registers, the coordinates
in the real cells. -/
noncomputable def inputC {R : ℕ} (ops : List Op) (rho : Fin R → Bool) : Conf :=
  { pc := 0,
    nm := fun i =>
      if i = 0 then ops.length
      else if i - 1 < ops.length then (match ops[i - 1]? with | none => 0 | some o => kind o)
      else if h2 : i - 1 - ops.length < R then (if rho ⟨i - 1 - ops.length, h2⟩ then 1 else 0)
      else 0,
    rm := fun i =>
      if i < 4 * ops.length then
        (match ops[i / 4]? with | none => 0 | some o => (reals o).getD (i % 4) 0)
      else 0 }

/-- The two edges named by the output block of a query. -/
noncomputable def outEdges (c : Conf) (base i : ℕ) :
    ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (((c.rm (base + 8 * i), c.rm (base + 8 * i + 1)),
      (c.rm (base + 8 * i + 2), c.rm (base + 8 * i + 3))),
    ((c.rm (base + 8 * i + 4), c.rm (base + 8 * i + 5)),
      (c.rm (base + 8 * i + 6), c.rm (base + 8 * i + 7))))

/-- The output block names the pair, in either orientation and in either slot. -/
def Names (o : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) (a b : ℝ × ℝ) : Prop :=
  o.1 = (a, b) ∨ o.1 = (b, a) ∨ o.2 = (a, b) ∨ o.2 = (b, a)

/-- Dynamic planar convex hull admits logarithmic amortized line-stabbing queries. -/
theorem main :
    ∃ (P : List Instr) (C : ℕ),
      ∀ (ops : List Op) (n : ℕ), Valid ops → IsMaxSize ops n →
        ∃ (R : ℕ) (T : (Fin R → Bool) → ℕ),
          (∀ rho : Fin R → Bool, HaltedC P (runC P (T rho) (inputC ops rho)) ∧
            ∀ i < ops.length, ∀ q : (ℝ × ℝ) × (ℝ × ℝ), ops[i]? = some (Op.qry q) →
              ∀ a b : ℝ × ℝ, Crosses (cur (ops.take i)) q a b ↔
                Names (outEdges (runC P (T rho) (inputC ops rho)) (4 * ops.length) i) a b) ∧
          (∑ rho : Fin R → Bool, (T rho : ℝ)) / 2 ^ R ≤
            (C : ℝ) * (ops.length : ℝ) * ((Nat.log 2 (2 + n) : ℕ) : ℝ) := by
  sorry

end OMA.S_topp_12_dynamic_planar_hull_line_stabbing
