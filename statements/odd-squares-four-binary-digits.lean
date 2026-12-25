import Mathlib

/-!
# Odd squares with exactly four nonzero binary digits

Source: problem `odd-squares-four-binary-digits` of Left to Solve (Community proposals; stated as
Conjecture 2 by Aloui and coauthors, after Bennett, Bugeaud and Mignotte).

Let `s2 m` be the number of ones in the binary expansion of `m`. Is it true that every odd positive
integer `n` with `s2 (n ^ 2) = 4` lies in `{13, 15, 47, 111}`? The four listed numbers do satisfy
the condition, and the set of solutions is known to be finite, but the finiteness theorem does not
identify them; the list has been verified only for roots of small binary weight and for a subclass
given by its runs of ones.

Encoding. `Nat.digits 2 m` lists the binary digits of `m` from the least significant one, each `0`
or `1`, so their sum is `s2 m`, and the list is empty for `m = 0`. The hypothesis `Odd n` already
forces `n` to be nonzero in the intended reading, but `0 < n` is kept as in the source. `main`
asserts the conjectured classification; a proof of its negation is a fifth odd root, which would
answer the question negatively.
-/

namespace OMA.S_odd_squares_four_binary_digits

/-- The number of ones in the binary expansion of `m`. -/
def s2 (m : ℕ) : ℕ := (Nat.digits 2 m).sum

theorem main :
    ∀ n : ℕ, 0 < n → Odd n → s2 (n ^ 2) = 4 → n = 13 ∨ n = 15 ∨ n = 47 ∨ n = 111 := by sorry

end OMA.S_odd_squares_four_binary_digits
