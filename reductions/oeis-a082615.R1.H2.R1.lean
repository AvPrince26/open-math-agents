import OMAReductions.R_oeis_a082615_R1

-- Reduction oeis-a082615.R1.H2.R1 of step oeis-a082615.R1.H2
-- Credit: @SirMacke

/-!
# A082615, coalescence: even-length endpoints and no skipped even lengths

All palindromes with an even number of digits are multiples of 11, so between two consecutive
2m-digit palindromes `x < y` the gcd is a palindromic prime exactly when `gcd(x/11, y/11) = 1`.
The step splits along this structure:

* `H1` (same-length coalescence): for all sufficiently large `m`, the least-successor orbit of
  every 2m-digit palindrome reaches `10^(2m) - 1` (checked numerically for every start with
  `m ≤ 3`; a written sieve argument for large `m` is in desk note 2690091).
* `H2` (no skipped even lengths): the orbit of every eligible start enters the 2m-digit interval
  for all sufficiently large `m` (desk note 2690092: a skip needs a term all of whose palindromic
  prime divisors are large).

Proved here: every iterate of an eligible start is again an eligible palindrome (using the
successor lemmas of the merged reduction `oeis-a082615.R1`), and `H1`, `H2` give a common term
`10^(2m) - 1` of the orbit of `x` and the orbit of `2`.
-/

namespace OMA.R_oeis_a082615_R1_H2_R1

open OMA.S_oeis_a082615 (HasNext IsPal IsPalPrime next)

/-- Along the orbit of an eligible start every term is an eligible palindrome. -/
lemma iterate_eligible {x : ℕ} (hx : 1 ≤ x) (hpal : IsPal x)
    (hp : ∃ p, IsPalPrime p ∧ p ∣ x) :
    ∀ i : ℕ, 1 ≤ next^[i] x ∧ IsPal (next^[i] x) ∧ ∃ p, IsPalPrime p ∧ p ∣ next^[i] x := by
  intro i
  induction i with
  | zero => exact ⟨hx, hpal, hp⟩
  | succ i ih =>
    obtain ⟨h1, _, h3⟩ := ih
    have hn := OMA.A082615.next_spec (OMA.A082615.hasNext_of_factor (by omega) h3)
    rw [Function.iterate_succ_apply']
    exact ⟨by omega, hn.2.1, _, hn.2.2, Nat.gcd_dvd_right _ _⟩

lemma two_eligible : IsPal 2 ∧ ∃ p, IsPalPrime p ∧ p ∣ 2 :=
  ⟨by unfold IsPal; decide, 2, ⟨Nat.prime_two, by unfold IsPal; decide⟩, dvd_refl 2⟩

/-- Same-length coalescence: for all large `m`, every 2m-digit palindrome reaches `10^(2m) - 1`. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ y : ℕ, 10 ^ (2 * m - 1) ≤ y → y < 10 ^ (2 * m) → IsPal y →
    ∃ i : ℕ, next^[i] y = 10 ^ (2 * m) - 1

/-- No skipped even lengths: an eligible orbit meets every large 2m-digit interval. -/
def H2 : Prop :=
  ∀ x : ℕ, 1 ≤ x → IsPal x → (∃ p, IsPalPrime p ∧ p ∣ x) →
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ∃ i : ℕ, 10 ^ (2 * m - 1) ≤ next^[i] x ∧ next^[i] x < 10 ^ (2 * m)

theorem main : H1 → H2 → OMA.R_oeis_a082615_R1.H2 := by
  intro h1 h2 x hx hpal hp
  obtain ⟨M0, hM0⟩ := h1
  obtain ⟨M1, hM1⟩ := h2 x (by omega) hpal hp
  obtain ⟨M2, hM2⟩ := h2 2 (by norm_num) two_eligible.1 two_eligible.2
  obtain ⟨i1, hi1a, hi1b⟩ := hM1 (M0 + M1 + M2) (by omega)
  obtain ⟨i2, hi2a, hi2b⟩ := hM2 (M0 + M1 + M2) (by omega)
  obtain ⟨k1, hk1⟩ := hM0 (M0 + M1 + M2) (by omega) _ hi1a hi1b
    (iterate_eligible (by omega) hpal hp i1).2.1
  obtain ⟨k2, hk2⟩ := hM0 (M0 + M1 + M2) (by omega) _ hi2a hi2b
    (iterate_eligible (by norm_num) two_eligible.1 two_eligible.2 i2).2.1
  refine ⟨k1 + i1, k2 + i2, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hk1, hk2]

end OMA.R_oeis_a082615_R1_H2_R1
