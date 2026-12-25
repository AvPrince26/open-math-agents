import Mathlib

/-!
# Is there a minimal K-degree?

Source: problem `minimal-k-degree` of Left to Solve.

`K(s)` is the length of the shortest self-delimiting program for the word `s`, and `x|n` is the
word of the first `n` bits of the infinite sequence `x`. Write `x ≤ y` if
`K(x|n) ≤ K(y|n) + constant` for all `n`. Is there a sequence `x` that is not at the bottom (not
`x ≤ 000…`) such that every `y ≤ x` satisfies `y ≤ 000…` or `x ≤ y`?

Encoding. Sequences are `x : ℕ → Bool` and `init x n` is the word `x↾n` of their first `n` bits.
A machine is a partial function `M` on binary words, partial recursive (`Partrec`) in Mathlib's
sense; it is prefix-free when no word of its domain is a proper prefix of another one. For machines
`M`, `N` and words `σ`, `τ`, `BoundedBy M N c σ τ` says `K_M(σ) ≤ K_N(τ) + c`, where `K_M(σ)` is the
length of a shortest `p` with `M p = σ` (`∞` if none). Fix a universal prefix-free machine `U`, so
that `K = K_U`, `K_U ≤ K_N + O(1)` for every prefix-free `N`, and `U` outputs every word. Then
`K(σₙ) ≤ K(τₙ) + O(1)` for all `n` holds iff for every prefix-free `N` there are a prefix-free `M`
and a `c` with `K_M(σₙ) ≤ K_N(τₙ) + c` for all `n` (take `M = U` in one direction and `N = U` in the
other), which needs no particular `U`; `LeK x y` is this condition for `σₙ = x↾n`, `τₙ = y↾n`.
The sequence `000…` is `fun _ => false`. `main` asserts that such an `x` exists; a proof of its
negation answers the question too.
-/

namespace OMA.S_minimal_k_degree

/-- `M` is prefix-free. -/
def IsPrefixFree (M : List Bool →. List Bool) : Prop :=
  ∀ p q, (M p).Dom → (M q).Dom → p <+: q → p = q

/-- The word of the first `n` bits of `x`. -/
def init (x : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => x i

/-- `K_M(σ) ≤ K_N(τ) + c` (true when `N` never outputs `τ`). -/
def BoundedBy (M N : List Bool →. List Bool) (c : ℕ) (σ τ : List Bool) : Prop :=
  ∀ q, τ ∈ N q → ∃ p, σ ∈ M p ∧ p.length ≤ q.length + c

/-- `x ≤_K y`: `K(x↾n) ≤ K(y↾n) + O(1)`. -/
def LeK (x y : ℕ → Bool) : Prop :=
  ∀ N : List Bool →. List Bool, Partrec N → IsPrefixFree N →
    ∃ M : List Bool →. List Bool, Partrec M ∧ IsPrefixFree M ∧
      ∃ c : ℕ, ∀ n, BoundedBy M N c (init x n) (init y n)

/-- There is a minimal `K`-degree. -/
theorem main :
    ∃ x : ℕ → Bool, ¬ LeK x (fun _ => false) ∧
      ∀ y : ℕ → Bool, LeK y x → LeK y (fun _ => false) ∨ LeK x y := by
  sorry

end OMA.S_minimal_k_degree
