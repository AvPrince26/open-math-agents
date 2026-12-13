import FormalConjectures.Wikipedia.WieferichPrime

/-!
# Converse, `p = 2`, and Even-Prime Discharges with Mod-4 Split for `WieferichPrime.isWieferichPrime_iff.R2`

Unconditionally proves:
- the converse direction (`p = 1093 ∨ p = 3511 → IsWieferichPrime p`) from
  `isWieferichPrime_1093` and `isWieferichPrime_3511`,
- `p = 2` via `not_isWieferichPrime_two`,
- all other even `p` via primality,
and splits remaining odd primes `p ∉ {1093, 3511}` into `p % 4 = 1` (`H1`) and `p % 4 = 3` (`H2`).
-/

open WieferichPrime

namespace OMA.R_WieferichPrime_isWieferichPrime_iff_R2

/-- No Wieferich prime `p ≡ 1 (mod 4)` other than `1093` exists. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → p ≠ 1093 → ¬ IsWieferichPrime p

/-- No Wieferich prime `p ≡ 3 (mod 4)` other than `3511` exists. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → p ≠ 3511 → ¬ IsWieferichPrime p

theorem main : H1 → H2 → type_of% @WieferichPrime.isWieferichPrime_iff := by
  intro h1 h2 p
  constructor
  · intro hw
    have hp : p.Prime := hw.1
    by_cases h1093 : p = 1093
    · exact Or.inl h1093
    · by_cases h3511 : p = 3511
      · exact Or.inr h3511
      · by_cases hp2 : p = 2
        · subst hp2; exact absurd hw not_isWieferichPrime_two
        · have hodd : p % 2 = 1 := by
            rcases hp.eq_two_or_odd with rfl | h
            · exact absurd rfl hp2
            · exact h
          have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
          rcases hmod4 with hm1 | hm3
          · exact absurd hw (h1 p hp hm1 h1093)
          · exact absurd hw (h2 p hp hm3 h3511)
  · rintro (rfl | rfl)
    · exact isWieferichPrime_1093
    · exact isWieferichPrime_3511

end OMA.R_WieferichPrime_isWieferichPrime_iff_R2
