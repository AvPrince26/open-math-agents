import Mathlib

/-!
# Can binary codes beat the asymptotic Gilbert-Varshamov bound?

Source: problem `beat-gilbert-varshamov-binary` of Left to Solve (Computer science catalogue).

Write `A 2 (n, d)` for the largest number of words in `{0,1}^n` whose pairwise Hamming distances
are at least `d`. The Gilbert-Varshamov bound gives the rate `1 - H de` for relative distance
`de` in `(0, 1/2)`, where `H` is the binary entropy in bits. The question is whether some `de` in
`(0, 1/2)` admits a fixed gain `ep > 0` over that rate for infinitely many lengths `n`. Codes need
not be linear.

Encoding. A word of length `n` is a function `Fin n` to `Bool` and `hammingDist` counts the
positions where two words differ. Instead of naming the maximum `A 2 (n, d)`, the statement asks
directly for a code of the required size: since that number is a maximum, the inequality
`(1 / n) * Real.logb 2 (A 2 (n, d)) ≥ 1 - H de + ep` holds exactly when some code of length `n`
and minimum distance at least `d` has at least `2 ^ ((1 - H de + ep) * n)` words. The distance is
`Nat.ceil (de * n)`, as in the source, and the set of lengths where this happens is required to be
infinite. `main` asserts the positive answer, that the Gilbert-Varshamov rate can be beaten; a
proof of its negation says that it is the true asymptotic rate for every relative distance.
-/

namespace OMA.S_beat_gilbert_varshamov_binary

/-- The binary entropy of `x`, in bits. -/
noncomputable def H (x : ℝ) : ℝ := -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)

/-- `C` is a set of words of length `n` whose pairwise Hamming distances are at least `d`. -/
def IsCode (n d : ℕ) (C : Finset (Fin n → Bool)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

theorem main :
    ∃ de ep : ℝ, 0 < de ∧ de < 1 / 2 ∧ 0 < ep ∧
      {n : ℕ | ∃ C : Finset (Fin n → Bool), IsCode n ⌈de * n⌉₊ C ∧
        (2 : ℝ) ^ ((1 - H de + ep) * n) ≤ C.card}.Infinite := by sorry

end OMA.S_beat_gilbert_varshamov_binary
