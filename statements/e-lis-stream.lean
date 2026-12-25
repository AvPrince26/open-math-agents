import Mathlib

/-!
# A polylogarithmic-space one-pass estimate of the longest increasing subsequence

Source: problem `e-lis-stream` of Left to Solve.

Is there a randomized ONE-PASS streaming algorithm using polylogarithmically many bits that, on
every sequence of length `n` over the numbers from one to `n`, outputs with probability at least
two thirds a value between half the length of the longest increasing subsequence and that length
itself? Deterministically the right order of space for a constant factor is the square root of
`n`, and the randomized lower bounds are only logarithmic-squared. The entry notes that another
project has a formal version, which was not compiled or reviewed there; this file is written from
the entry's own wording and compiles.

Encoding of the quantity. `lis` is the length of the longest increasing subsequence, written as
the supremum of the sizes of index families that are strictly increasing and whose values are
strictly increasing; the set is bounded by the length of the sequence, so the supremum is the
maximum. No algorithm for it is needed, since it only has to be defined.

Encoding of the algorithm. `Alg` is a one-pass streaming algorithm: an initial memory, an update
that reads ONE symbol at a time, and a final output, each allowed to read the random string, which
is a finite string of as many bits as the algorithm asks for. The memory is an infinite sequence
of bits of which only the first `S` may be set, `S` being the space; `Supported` says this, and
the space bound is required of the memory after EVERY PREFIX of the stream, not only at the end,
since a streaming algorithm must respect it throughout. The pass is a left fold over the list, so
each symbol is read once and in order, which is what one pass means.

Encoding of the guarantee. The space is at most `C` times a power of the logarithm of `n`, which
is polylogarithmic, and the probability of success is the fraction of random strings on which the
output `v` satisfies both bounds, written as `lis x <= 2 * v` and `v <= lis x` so that no division
is needed. The estimate must work for every sequence of length `n` over the numbers from one to
`n`.

`main` asserts that such an algorithm exists; a proof of its negation is a polynomial randomized
space lower bound, the other half of what the entry asks for.
-/

namespace OMA.S_e_lis_stream

/-- The length of the longest increasing subsequence. -/
noncomputable def lis (x : List ℕ) : ℕ :=
  sSup {k : ℕ | ∃ f : Fin k → Fin x.length, StrictMono f ∧ StrictMono fun i : Fin k => x.get (f i)}

/-- A one-pass streaming algorithm: an initial memory, an update per symbol and an output. -/
structure Alg where
  init : ℕ → (ℕ → Bool) → (ℕ → Bool)
  upd : ℕ → (ℕ → Bool) → ℕ → (ℕ → Bool) → (ℕ → Bool)
  out : ℕ → (ℕ → Bool) → (ℕ → Bool) → ℕ

/-- The memory after reading a list of symbols, one at a time and in order. -/
def runA (A : Alg) (n : ℕ) (r : ℕ → Bool) : List ℕ → (ℕ → Bool) → (ℕ → Bool)
  | [], m => m
  | a :: as, m => runA A n r as (A.upd n r a m)

/-- Only the first `S` bits of the memory are set. -/
def Supported (S : ℕ) (m : ℕ → Bool) : Prop := ∀ k : ℕ, S ≤ k → m k = false

/-- The random string as an infinite one, zero past its end. -/
def tape {R : ℕ} (r : Fin R → Bool) (k : ℕ) : Bool := if h : k < R then r ⟨k, h⟩ else false

/-- A randomized one-pass streaming algorithm estimates the longest increasing subsequence within a
factor of two in polylogarithmic space. -/
theorem main :
    ∃ (A : Alg) (Rb : ℕ → ℕ) (C c : ℕ), 1 ≤ C ∧
      ∀ (n : ℕ) (x : List ℕ), 1 ≤ n → x.length = n → (∀ a ∈ x, 1 ≤ a ∧ a ≤ n) →
        (∀ (r : Fin (Rb n) → Bool) (j : ℕ),
          Supported (C * (Nat.log 2 n + 2) ^ c)
            (runA A n (tape r) (x.take j) (A.init n (tape r)))) ∧
        (2 : ℝ) / 3 ≤
          (({r : Fin (Rb n) → Bool |
              lis x ≤ 2 * A.out n (tape r) (runA A n (tape r) x (A.init n (tape r))) ∧
                A.out n (tape r) (runA A n (tape r) x (A.init n (tape r))) ≤
                  lis x}.ncard : ℝ)) / 2 ^ Rb n := by
  sorry

end OMA.S_e_lis_stream
