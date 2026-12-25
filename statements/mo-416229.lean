import Mathlib

/-!
# Standard sutured (?) Heegaard splitting

Source: https://mathoverflow.net/questions/416229
Credit: @SirMacke

Castro's relative trisections use, for integers `n ≤ k` and `b ≥ 1`, the compression body `C = C_{k,b,n}`
(`Σ_{k,b} × I` with `n` 2-handles attached along non-separating curves of `Σ_{k,b} × {1}`), `Z = C × I`, and
`∂ⁱⁿⁿ Z = (C × {0}) ∪ (Σ × I) ∪ (C × {1}) = Y⁻ ∪ Y⁺`, cut along `Σ × {1/2}`, where `Σ = Σ × {0} ⊆ C`.

The source asks
1. whether this is the standard genus `k` splitting, with `b` boundary components, of the handlebody of
   genus `2k - 2n + b - 1`;
2. how many pairs of parallel curves, how many pairs of dual curves, and how much untouched genus a Heegaard
   diagram of it on `Σ_{k,b}` has.

The theorem below states the answer.
1. `∂ⁱⁿⁿ Z` is homeomorphic to that handlebody only for `n = 0`. (The source takes this homeomorphism as an
   observation for all `n ≤ k`. For `n > 0` the core of a 2-handle in `C × {0}`, its copy in `C × {1}` and the
   annulus between them form a non-separating sphere, so the observation, and with it question 1, fails.)
2. Among the standard diagrams on `Σ_{k,b}` with `p` parallel pairs, `d` dual pairs and untouched genus
   `k - p - d`, exactly the one with `p = n`, `d = 0`, hence untouched genus `k - n`, presents the splitting.

All spaces are explicit topological models and "is" means homeomorphic, for splittings by a homeomorphism that
respects the two sides (hence also the Heegaard surface, which is their intersection).
-/

namespace OMA.S_mo_416229

open Complex

/-- The closed disc of radius `5 (2 k + b)` with the open unit discs about `0, 5, 10, …` removed,
`2 k + (b - 1)` of them. -/
def Planar (k b : ℕ) : Type :=
  {z : ℂ // ‖z‖ ≤ 5 * (2 * k + b : ℝ) ∧ ∀ j : ℕ, j < 2 * k + (b - 1) → 1 ≤ ‖z - 5 * (j : ℂ)‖}

instance (k b : ℕ) : TopologicalSpace (Planar k b) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- For `i < k` the boundary circles of the holes `2 i` and `2 i + 1` are glued by the reflection
`u ↦ -conj u`. It reverses the boundary orientations, so the quotient is orientable. -/
def surfaceGlue (k b : ℕ) (x y : Planar k b) : Prop :=
  ∃ i : ℕ, i < k ∧ ∃ u : ℂ, ‖u‖ = 1 ∧
    x.1 = 5 * ((2 * i : ℕ) : ℂ) + u ∧ y.1 = 5 * ((2 * i + 1 : ℕ) : ℂ) - (starRingEnd ℂ) u

/-- `Σ_{k,b}`, for `b ≥ 1`: the compact connected oriented surface of genus `k` with `b` boundary circles. -/
def Surface (k b : ℕ) : Type := Quot (surfaceGlue k b)

instance (k b : ℕ) : TopologicalSpace (Surface k b) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The closed unit disc and the interval `[-1, 1]`; a 2-handle is their product. -/
abbrev Disc : Type := {z : ℂ // ‖z‖ ≤ 1}

abbrev Thick : Type := {t : ℝ // -1 ≤ t ∧ t ≤ 1}

/-- The graph of a framed curve in `Σ_{k,b}`: `R u t q` says that the parametrised annulus
`S¹ × [-1,1] → Σ_{k,b}` sends `(u, t)` to `q`. -/
abbrev Framed (k b : ℕ) : Type := ℂ → ℝ → Surface k b → Prop

/-- The curve `c_i`: the common image of the boundary circles of the holes `2 i` and `2 i + 1`, with a collar
on both sides. The curves `c_i`, `i < k`, are disjoint and their union does not separate `Σ_{k,b}`. -/
def meridian (k b i : ℕ) : Framed k b := fun u t q =>
  ∃ x : Planar k b, Quot.mk _ x = q ∧
    ((0 ≤ t ∧ x.1 = 5 * ((2 * i : ℕ) : ℂ) + (1 + t : ℝ) * u) ∨
      (t ≤ 0 ∧ x.1 = 5 * ((2 * i + 1 : ℕ) : ℂ) - (1 - t : ℝ) * (starRingEnd ℂ) u))

/-- The curve `c_i*` dual to `c_i`: the segment from the hole `2 i` to the hole `2 i + 1`, which the gluing
closes up, framed by the parallel segments at heights `t / 2`. It meets `c_i` in exactly one point and is
disjoint from the other `c_j` and `c_j*`. -/
def dual (k b i : ℕ) : Framed k b := fun u t q =>
  ∃ x : Planar k b, Quot.mk _ x = q ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
    u = exp (2 * Real.pi * s * I) ∧
    x.1 = (((1 - s) * (5 * (2 * i) + √(1 - (t / 2) ^ 2)) +
      s * (5 * (2 * i + 1) - √(1 - (t / 2) ^ 2)) : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I

/-- The attaching relation of `m` 2-handles `D² × [-1,1]`, the `i`-th one along the framed curve `c i` in
`Σ_{k,b} × {1}`. -/
def handleGlue {k b m : ℕ} (c : Fin m → Framed k b)
    (x y : (Surface k b × unitInterval) ⊕ (Fin m × Disc × Thick)) : Prop :=
  ∃ (i : Fin m) (z : Disc) (t : Thick) (q : Surface k b),
    ‖z.1‖ = 1 ∧ c i z.1 t.1 q ∧ x = Sum.inr (i, z, t) ∧ y = Sum.inl (q, 1)

/-- `Σ_{k,b} × I` with 2-handles attached along the framed curves `c i` in `Σ_{k,b} × {1}`. -/
def Body {k b m : ℕ} (c : Fin m → Framed k b) : Type := Quot (handleGlue c)

instance {k b m : ℕ} (c : Fin m → Framed k b) : TopologicalSpace (Body c) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The surface `Σ_{k,b} × {0}` in the body. -/
def Body.bottom {k b m : ℕ} (c : Fin m → Framed k b) (q : Surface k b) : Body c :=
  Quot.mk _ (Sum.inl (q, 0))

/-- The standard compression body `C_{k,b,n}` (for `n ≤ k`). -/
abbrev CompressionBody (k b n : ℕ) : Type := Body (fun i : Fin n => meridian k b i)

/-- The inner boundary `(C × {0}) ∪ (Σ × I) ∪ (C × {1})` of `Z_{k,b,n} = C_{k,b,n} × I`. -/
def innerBoundary (k b n : ℕ) : Set (CompressionBody k b n × unitInterval) :=
  {x | x.2 = 0 ∨ x.1 ∈ Set.range (Body.bottom fun i : Fin n => meridian k b i) ∨ x.2 = 1}

/-- `Y⁻ = (C × {0}) ∪ (Σ × [0, 1/2])`, as a subset of the inner boundary. -/
def innerMinus (k b n : ℕ) : Set (innerBoundary k b n) :=
  {x | x.1.2 = 0 ∨
    (x.1.1 ∈ Set.range (Body.bottom fun i : Fin n => meridian k b i) ∧ (x.1.2 : ℝ) ≤ 1 / 2)}

/-- `Y⁺ = (Σ × [1/2, 1]) ∪ (C × {1})`, as a subset of the inner boundary. -/
def innerPlus (k b n : ℕ) : Set (innerBoundary k b n) :=
  {x | (x.1.1 ∈ Set.range (Body.bottom fun i : Fin n => meridian k b i) ∧ 1 / 2 ≤ (x.1.2 : ℝ)) ∨
    x.1.2 = 1}

/-- The handlebody `♮^g (S¹ × D²)` of genus `g`: a disc with `g` holes, times an interval. -/
abbrev Handlebody (g : ℕ) : Type := Surface 0 (g + 1) × unitInterval

/-- The space presented by a Heegaard diagram `(Σ_{k,b}; α, β)`: the bodies of `α` and of `β`, glued along
`Σ_{k,b} × {0}`. -/
def Presented {k b m m' : ℕ} (α : Fin m → Framed k b) (β : Fin m' → Framed k b) : Type :=
  Quot fun x y : Body α ⊕ Body β =>
    ∃ q : Surface k b, x = Sum.inl (Body.bottom α q) ∧ y = Sum.inr (Body.bottom β q)

instance {k b m m' : ℕ} (α : Fin m → Framed k b) (β : Fin m' → Framed k b) :
    TopologicalSpace (Presented α β) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The two sides of the splitting presented by a diagram. -/
def Presented.minus {k b m m' : ℕ} (α : Fin m → Framed k b) (β : Fin m' → Framed k b) :
    Set (Presented α β) :=
  Set.range fun x : Body α => Quot.mk _ (Sum.inl x)

def Presented.plus {k b m m' : ℕ} (α : Fin m → Framed k b) (β : Fin m' → Framed k b) :
    Set (Presented α β) :=
  Set.range fun x : Body β => Quot.mk _ (Sum.inr x)

/-- The `α` and `β` curves of the standard diagram with `p` parallel pairs and `d` dual pairs:
`α_i = c_i` for `i < p + d`, `β_i = c_i` for `i < p` (a parallel pair) and `β_i = c_i*` for `p ≤ i < p + d`
(a dual pair). For `p + d ≤ k` the remaining genus `k - p - d` of `Σ_{k,b}` is untouched. -/
def stdAlpha (k b p d : ℕ) : Fin (p + d) → Framed k b := fun i => meridian k b i

def stdBeta (k b p d : ℕ) : Fin (p + d) → Framed k b := fun i =>
  if (i : ℕ) < p then meridian k b i else dual k b i

/-- The splitting `∂ⁱⁿⁿ Z_{k,b,n} = Y⁻ ∪ Y⁺` is presented by the standard diagram with `p` parallel pairs and
`d` dual pairs. -/
def HasStandardDiagram (k b n p d : ℕ) : Prop :=
  ∃ h : innerBoundary k b n ≃ₜ Presented (stdAlpha k b p d) (stdBeta k b p d),
    h '' innerMinus k b n = Presented.minus (stdAlpha k b p d) (stdBeta k b p d) ∧
    h '' innerPlus k b n = Presented.plus (stdAlpha k b p d) (stdBeta k b p d)

theorem main :
    ∀ k b n : ℕ, n ≤ k → 1 ≤ b →
      (Nonempty (innerBoundary k b n ≃ₜ Handlebody (2 * (k - n) + (b - 1))) ↔ n = 0) ∧
      ∀ p d : ℕ, p + d ≤ k → (HasStandardDiagram k b n p d ↔ p = n ∧ d = 0) := by
  sorry

end OMA.S_mo_416229
