import Mathlib

/-!
# Polynomial smoothed complexity of FLIP for Max-Cut

Source: problem `g-flip-maxcut-smoothed-poly` of Left to Solve.

Does local search with single flips for Max-Cut have polynomial smoothed complexity on general
graphs? The known general bound is `φ` times `n` to the power `O(√log n)`, and polynomial bounds
are known on complete graphs.

Encoding of the local search. A graph is given as an edge list: a tail and a head for each of the
`m` edges, parallel edges allowed. A cut assigns a side to each vertex and `cutVal` is the total
weight of the edges whose endpoints lie on different sides. A single flip changes the side of one
vertex, and a sequence of flips is improving when each one strictly increases the cut value.
`flipSteps` is the greatest length of such a sequence, the number of steps of local search under
the worst pivot rule and from the worst starting cut; it is finite, since the value strictly
increases along the sequence and there are finitely many cuts, so the supremum over the naturals
is the right notion.

Encoding of the smoothed model. Each edge weight is drawn independently from its own density on
the unit interval bounded by `φ`: the measure is the product, over the edges, of the Lebesgue
measure with that density, the density vanishes outside the unit interval and is at most `φ`
everywhere, and each factor is a probability measure. This is the standard smoothed model, `φ`
measuring how concentrated an adversary may make the weights; `φ = 1` is the uniform distribution
on the unit interval.

`main` asserts that the expected number of steps is at most a fixed polynomial in the number of
vertices and `φ`; a proof of its negation says that the smoothed complexity is superpolynomial.
-/

namespace OMA.S_g_flip_maxcut_smoothed_poly

/-- The total weight of the edges crossing the cut. -/
def cutVal {n m : ℕ} (eu ev : Fin m → Fin n) (w : Fin m → ℝ) (S : Fin n → Bool) : ℝ :=
  ∑ e ∈ Finset.univ.filter fun e : Fin m => S (eu e) ≠ S (ev e), w e

/-- The greatest number of strictly improving single flips. -/
noncomputable def flipSteps {n m : ℕ} (eu ev : Fin m → Fin n) (w : Fin m → ℝ) : ℕ :=
  sSup {k : ℕ | ∃ S : ℕ → Fin n → Bool,
    (∀ j : ℕ, j < k → ∃ v : Fin n, S (j + 1) = Function.update (S j) v (!(S j) v)) ∧
      ∀ j : ℕ, j < k → cutVal eu ev w (S j) < cutVal eu ev w (S (j + 1))}

/-- Local search with single flips for Max-Cut has polynomial smoothed complexity. -/
theorem main :
    ∃ C c : ℕ, 1 ≤ C ∧
      ∀ (n m : ℕ) (phi : ℝ) (eu ev : Fin m → Fin n) (d : Fin m → ℝ → ENNReal), 1 ≤ phi →
        (∀ (e : Fin m) (x : ℝ), d e x ≤ ENNReal.ofReal phi) →
        (∀ (e : Fin m) (x : ℝ), x ∉ Set.Icc (0 : ℝ) 1 → d e x = 0) →
        (∀ e : Fin m, (MeasureTheory.volume.withDensity (d e)) Set.univ = 1) →
          ∫ w : Fin m → ℝ, (flipSteps eu ev w : ℝ)
              ∂(MeasureTheory.Measure.pi fun e : Fin m =>
                MeasureTheory.volume.withDensity (d e)) ≤
            (C : ℝ) * ((n : ℝ) * phi + 2) ^ c := by
  sorry

end OMA.S_g_flip_maxcut_smoothed_poly
