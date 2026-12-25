import Mathlib

/-!
# Is the closure of the real solvable numbers under real roots of trinomials real closed?

Source: problem `trinomial-closure-of-real-solvable-numbers` of Left to Solve (proposed from
MathOverflow 518307).

Let `L` be the set of real algebraic numbers whose Galois closure over the rationals has solvable
Galois group, and let `M` be the smallest subfield of the reals containing `L` that is closed
under the following step: whenever `a` and `b` lie in `M`, `n` is at least `2` and a real `t`
satisfies `t ^ n + a * t + b = 0`, then `t` lies in `M`. The question asks whether `M` is the whole
field of real algebraic numbers.

Encoding. `IsSolv x` says that some nonzero rational polynomial annihilates `x` and has solvable
Galois group; this is the membership of `L`, because the minimal polynomial of `x` divides any such
polynomial, so its Galois group is a quotient of a subgroup of a solvable group. Note that
`IsSolvableByRad` of Mathlib is a different, smaller condition here: inside the reals it only allows
real intermediate radicals, which excludes the real roots of an irreducible cubic with three real
roots (casus irreducibilis), whereas those roots do lie in `L`.

`Mem` is the inductive closure that defines `M`: it starts from `L` and is closed under addition,
negation, multiplication, inversion and the trinomial step, which is exactly the smallest such
subfield (the constants `0` and `1` are in `L`). `main` asserts the positive answer, that `M` is
the set of all real algebraic numbers, equivalently that every odd-degree polynomial over `M` has a
root in `M`; a proof of its negation answers the question negatively.
-/

namespace OMA.S_trinomial_closure_of_real_solvable_numbers

/-- `x` is algebraic over the rationals and its Galois closure has solvable Galois group. -/
def IsSolv (x : ℝ) : Prop :=
  ∃ p : Polynomial ℚ, p ≠ 0 ∧ Polynomial.aeval x p = 0 ∧ Group.IsSolvable p.Gal

/-- Membership in the closure `M` of the real solvable numbers under real roots of trinomials. -/
inductive Mem : ℝ → Prop
  | base {x : ℝ} : IsSolv x → Mem x
  | add {x y : ℝ} : Mem x → Mem y → Mem (x + y)
  | neg {x : ℝ} : Mem x → Mem (-x)
  | mul {x y : ℝ} : Mem x → Mem y → Mem (x * y)
  | inv {x : ℝ} : Mem x → Mem x⁻¹
  | root {a b t : ℝ} {n : ℕ} : 2 ≤ n → Mem a → Mem b → t ^ n + a * t + b = 0 → Mem t

theorem main : ∀ x : ℝ, Mem x ↔ IsAlgebraic ℚ x := by sorry

end OMA.S_trinomial_closure_of_real_solvable_numbers
