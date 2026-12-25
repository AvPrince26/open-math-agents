import Mathlib

/-!
# Order complexes of multiset partition posets as wedges of top-dimensional spheres

Source: problem `multiset-partition-poset-a2-a3-wedge-of-top-spheres` of Left to Solve.

For the multiset with `a` copies of one letter and `b` of another, the partitions of the multiset
ordered by merging of blocks form a poset with a least and a greatest element, and the order
complex of the open interval between them is the complex of chains of proper partitions. Babson
and Hersh proved it is collapsible or a wedge of TOP-DIMENSIONAL spheres for hook shapes; Krstic
has since found homology below the top dimension for the shape four-four, and the two families
left open are the shapes with second part two and with second part three.

Encoding. A block of the multiset is a PAIR of multiplicities, so a partition is a multiset of
nonzero pairs whose coordinate sums are the two multiplicities - no multiset-of-multisets is
needed. The order is the entry's: the reflexive transitive closure of ONE MERGE, which replaces
two blocks by their sum, and that closure is exactly refinement. The least element is all
singletons and the greatest is the single block, and the proper part excludes both.

The order complex is realized geometrically, as the union over chains of the convex hull of the
corresponding coordinate functions on the set of partitions, so the homotopy type is that of a
genuine topological space rather than of an abstract complex. A wedge of `k` spheres of dimension
`d` is the quotient of `k` spheres and one extra point by the relation collapsing the chosen base
points together, which for `k = 0` gives a single point - the entry allows a contractible complex
as a wedge of zero spheres.

`main` asserts both families: for second part two the complex is homotopy equivalent to a wedge of
spheres of dimension `a - 1`, and for second part three to a wedge of spheres of dimension `a`,
these being the top dimensions. Prove or disprove; the entry counts either family as a solution.
-/

namespace OMA.S_multiset_partition_poset_a2_a3_wedge_of_top_spheres

open scoped Classical

/-- A partition of the multiset: nonzero blocks whose coordinate sums are the two multiplicities. -/
def IsPart (a b : ℕ) (P : Multiset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ P, p ≠ (0, 0)) ∧ (P.map Prod.fst).sum = a ∧ (P.map Prod.snd).sum = b

/-- The least element: every block a singleton. -/
def bot (a b : ℕ) : Multiset (ℕ × ℕ) :=
  Multiset.replicate a (1, 0) + Multiset.replicate b (0, 1)

/-- The greatest element: one block. -/
def top (a b : ℕ) : Multiset (ℕ × ℕ) := {(a, b)}

/-- One merge: two blocks are replaced by their sum. -/
def Merge (P Q : Multiset (ℕ × ℕ)) : Prop :=
  ∃ x y : ℕ × ℕ, ∃ R : Multiset (ℕ × ℕ),
    P = x ::ₘ y ::ₘ R ∧ Q = (x.1 + y.1, x.2 + y.2) ::ₘ R

/-- The refinement order: finitely many merges. -/
def Refines : Multiset (ℕ × ℕ) → Multiset (ℕ × ℕ) → Prop := Relation.ReflTransGen Merge

/-- A partition in the open interval between the least and the greatest element. -/
def Proper (a b : ℕ) (P : Multiset (ℕ × ℕ)) : Prop :=
  IsPart a b P ∧ P ≠ bot a b ∧ P ≠ top a b

/-- A chain of the order complex: a nonempty finite set of proper partitions, totally ordered. -/
def IsChainOf (a b : ℕ) (C : Finset (Multiset (ℕ × ℕ))) : Prop :=
  C.Nonempty ∧ (∀ p ∈ C, Proper a b p) ∧ ∀ p ∈ C, ∀ q ∈ C, Refines p q ∨ Refines q p

/-- The coordinate function of a partition, a vertex of the realization. -/
noncomputable def vert (p : Multiset (ℕ × ℕ)) : Multiset (ℕ × ℕ) → ℝ :=
  fun q => if q = p then 1 else 0

/-- The order complex of the open interval, realized in the space of functions on partitions. -/
noncomputable def Delta (a b : ℕ) : Set (Multiset (ℕ × ℕ) → ℝ) :=
  ⋃ C : Finset (Multiset (ℕ × ℕ)), ⋃ _ : IsChainOf a b C,
    convexHull ℝ (vert '' (C : Set (Multiset (ℕ × ℕ))))

/-- The disjoint union of `k` spheres of dimension `d` and one extra point. -/
abbrev Pre (k d : ℕ) :=
  (Fin k × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ⊕ PUnit

/-- The points to be collapsed: the chosen base point of each sphere and the extra point. -/
def IsBase {k d : ℕ} : Pre k d → Prop
  | Sum.inl x => (x.2 : EuclideanSpace ℝ (Fin (d + 1))) = EuclideanSpace.single 0 1
  | Sum.inr _ => True

/-- The relation collapsing the base points to a single point. -/
def WRel (k d : ℕ) (x y : Pre k d) : Prop := x = y ∨ (IsBase x ∧ IsBase y)

/-- A wedge of `k` spheres of dimension `d`; for `k` zero, a single point. -/
abbrev Wedge (k d : ℕ) := Quot (WRel k d)

/-- The order complexes of the two families are wedges of top-dimensional spheres. -/
theorem main :
    (∀ a : ℕ, 2 ≤ a → ∃ k : ℕ,
        Nonempty (ContinuousMap.HomotopyEquiv (Delta a 2) (Wedge k (a - 1)))) ∧
      ∀ a : ℕ, 3 ≤ a → ∃ k : ℕ,
        Nonempty (ContinuousMap.HomotopyEquiv (Delta a 3) (Wedge k a)) := by
  sorry

end OMA.S_multiset_partition_poset_a2_a3_wedge_of_top_spheres
