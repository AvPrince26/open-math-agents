import OMAStatements.S_oeis_a014689

/-!
# Modulus-One Discharge (`m = 1`) for Sun's Prime-Index Residue Conjecture (oeis-a014689)

Because `Int.ModEq 1 a r` holds identically for all `a, r : ℤ`, both sets `{n > 0 | primeAt n ± n ≡ r [ZMOD 1]}`
coincide with `{n : ℕ | 0 < n}` and are infinite, reducing `oeis-a014689` strictly to `2 ≤ m`.
-/

namespace OMA.R_oeis_a014689_R1

open OMA.S_oeis_a014689

/-- Unconditional infinitude of both congruence sets at modulus `m = 1` for every `r : ℤ`. -/
def H1 : Prop :=
  ∀ r : ℤ,
    {n : ℕ | 0 < n ∧ Int.ModEq 1 (primeAt n - (n : ℤ)) r}.Infinite ∧
    {n : ℕ | 0 < n ∧ Int.ModEq 1 (primeAt n + (n : ℤ)) r}.Infinite

/-- Sun's prime-minus/plus-index residue conjecture restricted strictly to moduli `2 ≤ m`. -/
def H2 : Prop :=
  ∀ m : ℤ, 2 ≤ m → ∀ r : ℤ,
    {n : ℕ | 0 < n ∧ Int.ModEq m (primeAt n - (n : ℤ)) r}.Infinite ∧
    {n : ℕ | 0 < n ∧ Int.ModEq m (primeAt n + (n : ℤ)) r}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a014689.main := by
  intro h1 h2 m hm r
  by_cases hm1 : m = 1
  · subst hm1
    exact h1 r
  · exact h2 m (by omega) r

end OMA.R_oeis_a014689_R1
