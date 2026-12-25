import Mathlib

/-!
# Polynomial-time maximum square-free 2-matching in general graphs

Source: problem `egres-102-exact-square-free-2-matching` of Left to Solve (EGRES Open Problem 102).

Is there a deterministic polynomial-time algorithm that finds a maximum-size square-free 2-matching
in an arbitrary finite simple graph?

Encoding. A finite simple graph on `n` vertices is a function `u` on the ordered pairs `i < j`
saying which pairs are edges, and `fadj` reads an edge set as a symmetric adjacency function. A set
of edges `F` is a square-free 2-matching of `u` when every edge of `F` is an edge of `u`, every
vertex meets at most two edges of `F`, and no four pairwise distinct vertices form a 4-cycle in `F`
(triangles are allowed). Its size is its number of edges, and it is maximum when no square-free
2-matching of `u` has more edges.

Instances and outputs are bit strings: `code k` writes `k` in binary prefixed by its length in
unary, giving a prefix-free code; the instance is the number of vertices followed by the adjacency
matrix row by row, and the output is the adjacency matrix of the edge set returned. The algorithm
is a deterministic multi-stack Turing machine with a polynomial bound on its number of steps
(`Turing.TM2ComputableInPolyTime`, polynomially equivalent to multitape Turing machines). `main`
asserts the positive answer; a proof of its negation answers the question negatively (and an
NP-hardness proof would give one). -/

namespace OMA.S_egres_102_exact_square_free_2_matching

/-- `k` in binary, prefixed by its length in unary; a prefix-free code of length `O(log k)`. -/
def code (k : ℕ) : List Bool := List.replicate (Nat.bits k).length true ++ false :: Nat.bits k

/-- The possible edges of a graph on `n` vertices. -/
abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- An edge set read as a symmetric adjacency function. -/
def fadj {n : ℕ} (F : Edge n → Bool) : Fin n → Fin n → Bool :=
  fun i j => if h : i < j then F ⟨(i, j), h⟩ else if h' : j < i then F ⟨(j, i), h'⟩ else false

/-- The number of edges in `F`. -/
def size {n : ℕ} (F : Edge n → Bool) : ℕ := (Finset.univ.filter fun e : Edge n => F e = true).card

/-- The number of edges of `F` at the vertex `v`. -/
def deg {n : ℕ} (F : Edge n → Bool) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun e : Edge n =>
    (F e && (decide (e.val.1 = v) || decide (e.val.2 = v))) = true).card

/-- `F` is a square-free 2-matching of the graph `u`. -/
def IsSqFree2M {n : ℕ} (u F : Edge n → Bool) : Prop :=
  (∀ e, F e = true → u e = true) ∧ (∀ v, deg F v ≤ 2) ∧
    ¬ ∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      fadj F a b = true ∧ fadj F b c = true ∧ fadj F c d = true ∧ fadj F d a = true

/-- `F` is a square-free 2-matching of maximum size. -/
def IsMaximum {n : ℕ} (u F : Edge n → Bool) : Prop :=
  IsSqFree2M u F ∧ ∀ F' : Edge n → Bool, IsSqFree2M u F' → size F' ≤ size F

/-- The code of a graph: the number of vertices, then the adjacency matrix row by row. -/
def graphCode {n : ℕ} (u : Edge n → Bool) : List Bool :=
  code n ++ (List.ofFn fun i => List.ofFn fun j => fadj u i j).flatten

/-- The code of an edge set: its adjacency matrix row by row. -/
def setCode {n : ℕ} (F : Edge n → Bool) : List Bool :=
  (List.ofFn fun i => List.ofFn fun j => fadj F i j).flatten

/-- A polynomial-time algorithm finds a maximum square-free 2-matching in every graph. -/
theorem main :
    ∃ A : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id id A) ∧
        ∀ (n : ℕ) (u : Edge n → Bool),
          ∃ F : Edge n → Bool, IsMaximum u F ∧ A (graphCode u) = setCode F := by
  sorry

end OMA.S_egres_102_exact_square_free_2_matching
