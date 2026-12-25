import Mathlib

/-!
# Is there a run of eight terms with the same digit product under n to n + P(n)?

Source: problem `is-there-a-run-of-eight-terms-with-the-same-digit-product-un-p-0128` of Left to
Solve (proposed from OEIS A340907).

Let `P n` be the product of the decimal digits of a positive integer `n`, so `P n = 0` as soon as
`n` has a digit `0`. The question asks for positive integers `n` and `p` with `P (n + i * p) = p`
for every `i` below `8`: eight successive terms of the iteration `n` to `n + P n` sharing one
nonzero digit product. A positive answer is such a pair, a negative answer a proof that none
exists.

Encoding. `Nat.digits 10 n` lists the decimal digits of `n` from the least significant one, and is
empty for `n = 0`, so `P 0 = 1`; the hypothesis `0 < p` keeps that case and the degenerate runs of
digit product `0` out of the statement. Requiring the common value to be exactly `p`, the step of
the iteration, is what makes the terms successive: from `P (n + i * p) = p` the next term of
`n` to `n + P n` is `n + i * p + p`. Runs of seven terms are known, and no run has more than
`72` terms, so eight is the first open length. `main` asserts the positive answer; a proof of its
negation answers the question negatively.
-/

namespace OMA.S_is_there_a_run_of_eight_terms_with_the_same_digit_product_un_p_0128

/-- The product of the decimal digits of `n`. -/
def P (n : ℕ) : ℕ := (Nat.digits 10 n).prod

theorem main : ∃ n p : ℕ, 0 < n ∧ 0 < p ∧ ∀ i < 8, P (n + i * p) = p := by sorry

end OMA.S_is_there_a_run_of_eight_terms_with_the_same_digit_product_un_p_0128
