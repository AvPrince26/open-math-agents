import Mathlib

/-!
# Gal's gamma-positivity conjecture for flag rational homology spheres

Source: problem `gal-gamma-positivity-flag-homology-spheres` of Left to Solve.

A simplicial complex is FLAG when every set of its vertices whose pairs are all edges is a face,
and it is a rational homology sphere when every link, the empty face's included, has the reduced
rational homology of a sphere of the matching dimension. For such a complex the h-polynomial is
palindromic, so it is a combination of the palindromic polynomials with non-negative exponents in
a unique way; Gal conjectured that the coefficients of that combination are NON-NEGATIVE. The
conjecture is now proved for flag homology spheres over the field with two elements, which covers
the integral and the simplicial cases, but a rational homology sphere need not be one of those,
and the rational case is open.

Encoding of the complexes. A complex is a finite family of faces, containing the empty face and
closed downwards. Flagness is quantified over sets ALL OF WHOSE VERTICES ARE FACES, which is the
entry's reading: a vertex outside the complex is not forced in. The link of a face is the faces
disjoint from it whose union with it is a face, and the dimension is one less than the largest
face size.

Encoding of the homology. The reduced rational simplicial homology is written out: a chain is a
rational function on the faces of one size, the boundary is the usual alternating sum over the
vertices, with the sign given by how many vertices of the face precede the one added, and chains
on the EMPTY face give the reduced theory. Vanishing homology at a size says every cycle is a
boundary; one-dimensional homology says there is a cycle, no non-zero multiple of which is a
boundary, such that every cycle is one of its multiples plus a boundary. Sizes count VERTICES, so
the sphere of dimension one less than a size is non-trivial at that size, and the degenerate
sphere of dimension minus one, the complex of the empty face alone, is the case of size zero.

Encoding of the two polynomials. The h-polynomial is the entry's sum over face numbers, and rather
than construct the gamma coefficients, the statement quantifies over ANY coefficients satisfying
the defining identity for all real arguments and concludes that they are non-negative; the
coefficients being unique, this is the conjecture and not a weakening.

`main` asserts gamma-positivity; a proof of its negation is a flag rational homology sphere with a
negative coefficient.
-/

namespace OMA.S_gal_gamma_positivity_flag_homology_spheres

/-- The family of faces is a simplicial complex. -/
def IsCx {n : ℕ} (K : Finset (Finset (Fin n))) : Prop :=
  (∅ : Finset (Fin n)) ∈ K ∧ ∀ s ∈ K, ∀ r : Finset (Fin n), r ⊆ s → r ∈ K

/-- The complex is flag: every set of its vertices whose pairs are edges is a face. -/
def IsFlag {n : ℕ} (K : Finset (Finset (Fin n))) : Prop :=
  ∀ s : Finset (Fin n), (∀ u ∈ s, ({u} : Finset (Fin n)) ∈ K) →
    (∀ u ∈ s, ∀ v ∈ s, u ≠ v → ({u, v} : Finset (Fin n)) ∈ K) → s ∈ K

/-- The number of faces with a given number of vertices. -/
def fv {n : ℕ} (K : Finset (Finset (Fin n))) (i : ℕ) : ℕ :=
  (K.filter fun s => s.card = i).card

/-- The link of a face. -/
def link {n : ℕ} (K : Finset (Finset (Fin n))) (s : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  K.filter fun r => Disjoint r s ∧ r ∪ s ∈ K

/-- The boundary of a chain, signed by the order of the vertices. -/
def bd {n : ℕ} (c : Finset (Fin n) → ℚ) (r : Finset (Fin n)) : ℚ :=
  ∑ v ∈ Finset.univ.filter fun v : Fin n => v ∉ r,
    (-1) ^ (r.filter fun u => u < v).card * c (insert v r)

/-- The chain is supported on the faces with a given number of vertices. -/
def IsChain {n : ℕ} (K : Finset (Finset (Fin n))) (j : ℕ) (c : Finset (Fin n) → ℚ) : Prop :=
  ∀ s : Finset (Fin n), c s ≠ 0 → s ∈ K ∧ s.card = j

/-- The reduced rational homology at this size vanishes. -/
def HomZero {n : ℕ} (K : Finset (Finset (Fin n))) (j : ℕ) : Prop :=
  ∀ c : Finset (Fin n) → ℚ, IsChain K j c → (∀ r : Finset (Fin n), bd c r = 0) →
    ∃ b : Finset (Fin n) → ℚ, IsChain K (j + 1) b ∧ ∀ s : Finset (Fin n), c s = bd b s

/-- The reduced rational homology at this size is one-dimensional. -/
def HomOne {n : ℕ} (K : Finset (Finset (Fin n))) (j : ℕ) : Prop :=
  ∃ z : Finset (Fin n) → ℚ, IsChain K j z ∧ (∀ r : Finset (Fin n), bd z r = 0) ∧
    (∀ a : ℚ, a ≠ 0 →
      ¬ ∃ b : Finset (Fin n) → ℚ, IsChain K (j + 1) b ∧ ∀ s : Finset (Fin n), a * z s = bd b s) ∧
    ∀ c : Finset (Fin n) → ℚ, IsChain K j c → (∀ r : Finset (Fin n), bd c r = 0) →
      ∃ (a : ℚ) (b : Finset (Fin n) → ℚ), IsChain K (j + 1) b ∧
        ∀ s : Finset (Fin n), c s = a * z s + bd b s

/-- The complex has the reduced rational homology of the sphere non-trivial at this size. -/
def HomSph {n : ℕ} (K : Finset (Finset (Fin n))) (j : ℕ) : Prop :=
  (∀ i : ℕ, i ≠ j → HomZero K i) ∧ HomOne K j

/-- The gamma coefficients of a flag rational homology sphere are non-negative. -/
theorem main :
    ∀ (n d : ℕ) (K : Finset (Finset (Fin n))), 1 ≤ d → IsCx K → IsFlag K →
      (∀ s ∈ K, s.card ≤ d) → (∃ s ∈ K, s.card = d) →
      (∀ s ∈ K, HomSph (link K s) (d - s.card)) →
      ∀ g : ℕ → ℝ,
        (∀ t : ℝ, (∑ i ∈ Finset.range (d + 1), (fv K i : ℝ) * t ^ i * (1 - t) ^ (d - i)) =
          ∑ i ∈ Finset.range (d / 2 + 1), g i * t ^ i * (1 + t) ^ (d - 2 * i)) →
        ∀ i : ℕ, i ≤ d / 2 → 0 ≤ g i := by
  sorry

end OMA.S_gal_gamma_positivity_flag_homology_spheres
