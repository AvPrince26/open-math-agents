import OMAStatements.S_oeis_a272620

/-!
We use the three-square theorem below on 4n - s², or on (4n - s²)/9,
with s a positive square of the same parity as n. The inverse Hadamard
transform gives the required quadruple when the three coordinates have
suitable relative sizes. Reflections with normals (±1,±1,±1) arrange
these sizes. We choose s by congruences modulo 3456, checking the finite
initial segments by explicit witnesses. Multiples of 16 follow by scaling.
-/

/-!

The following three-square proof in namespace Nat is adapted from ATLAS,
MathlibExt/NumberTheory/QuadraticForms/LegendreThreeSquare.lean, commit
dcb77c85757e945810657e5dce688ae82ff8eb25. The module header was removed
and conditional rewrite lemmas were updated for this Mathlib version.

Source: https://github.com/Deicyde/atlas-lean/blob/dcb77c85757e945810657e5dce688ae82ff8eb25/MathlibExt/NumberTheory/QuadraticForms/LegendreThreeSquare.lean
Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
The upstream license is reproduced at the end of this file.
-/

namespace Nat

/-- Divisibility step of Ankeny's proof: a small nonzero lattice value divisible
by both `m` and `k` (which are coprime since `m ∣ k + 1`) and below `2 * m * k`
must equal `m * k`. -/
private theorem ankeny_lattice_value_eq {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hmk : m ∣ k + 1) {b : ℤ} (hb : (k : ℤ) ∣ b ^ 2 + (m : ℤ))
    {R X T : ℤ} (hne : ¬ (R = 0 ∧ X = 0 ∧ T = 0))
    (hRX : (m : ℤ) ∣ R - X) (hXT : (k : ℤ) ∣ X - b * T)
    (hlt : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 < 2 * (m : ℤ) * (k : ℤ)) :
    (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 = (m : ℤ) * (k : ℤ) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hVnn : (0 : ℤ) ≤ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    positivity
  have hVne : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 ≠ 0 := by
    intro hV0
    have e1 : (0 : ℤ) ≤ (k : ℤ) * R ^ 2 := by positivity
    have e2 : (0 : ℤ) ≤ X ^ 2 := by positivity
    have e3 : (0 : ℤ) ≤ (m : ℤ) * T ^ 2 := by positivity
    have g1 : (k : ℤ) * R ^ 2 = 0 := le_antisymm (by linarith) e1
    have g2 : X ^ 2 = 0 := le_antisymm (by linarith) e2
    have g3 : (m : ℤ) * T ^ 2 = 0 := le_antisymm (by linarith) e3
    obtain ⟨hR, hX, hT⟩ : (k : ℤ) * R ^ 2 = 0 ∧ X ^ 2 = 0 ∧ (m : ℤ) * T ^ 2 = 0 :=
      ⟨g1, g2, g3⟩
    have hR0 : R = 0 := by
      by_contra hR
      have hpos2 : (0 : ℤ) < (k : ℤ) * R ^ 2 :=
        mul_pos hkZ (sq_pos_of_ne_zero hR)
      linarith
    have hX0 : X = 0 := by
      by_contra hX
      have hpos : (0 : ℤ) < X ^ 2 := sq_pos_of_ne_zero hX
      linarith
    have hT0 : T = 0 := by
      by_contra hT
      have hpos2 : (0 : ℤ) < (m : ℤ) * T ^ 2 :=
        mul_pos hmZ (sq_pos_of_ne_zero hT)
      linarith
    exact hne ⟨hR0, hX0, hT0⟩
  have hVpos : (0 : ℤ) < (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 :=
    lt_of_le_of_ne hVnn (Ne.symm hVne)
  -- `k` divides the value, via `X ≡ b * T`.
  have hX : b * T ≡ X [ZMOD (k : ℤ)] := Int.modEq_iff_dvd.mpr hXT
  have hkV : (k : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    have e1 : (b * T) ^ 2 ≡ X ^ 2 [ZMOD (k : ℤ)] := hX.pow 2
    have e2 : (b * T) ^ 2 + (m : ℤ) * T ^ 2 ≡ X ^ 2 + (m : ℤ) * T ^ 2
        [ZMOD (k : ℤ)] := e1.add_right _
    have hrr : (b * T) ^ 2 + (m : ℤ) * T ^ 2 = (b ^ 2 + (m : ℤ)) * T ^ 2 := by
      ring
    rw [hrr] at e2
    have hzero : (b ^ 2 + (m : ℤ)) * T ^ 2 ≡ 0 [ZMOD (k : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hb _)
    have hfin : X ^ 2 + (m : ℤ) * T ^ 2 ≡ 0 [ZMOD (k : ℤ)] := e2.symm.trans hzero
    have hdvd : (k : ℤ) ∣ X ^ 2 + (m : ℤ) * T ^ 2 := by
      have h := hfin.dvd
      rwa [zero_sub, dvd_neg] at h
    have h1 : (k : ℤ) ∣ (k : ℤ) * R ^ 2 := dvd_mul_right _ _
    have h := h1.add hdvd
    rwa [← add_assoc] at h
  -- `m` divides the value, via `R ≡ X` and `k + 1 ≡ 0`.
  have hR : X ≡ R [ZMOD (m : ℤ)] := Int.modEq_iff_dvd.mpr hRX
  have hmV : (m : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    have e1 : (k : ℤ) * X ^ 2 ≡ (k : ℤ) * R ^ 2 [ZMOD (m : ℤ)] :=
      (Int.ModEq.refl _).mul (hR.pow 2)
    have hmid : (k : ℤ) * X ^ 2 + X ^ 2 ≡ (k : ℤ) * R ^ 2 + X ^ 2
        [ZMOD (m : ℤ)] := e1.add (Int.ModEq.refl _)
    have hring : (k : ℤ) * X ^ 2 + X ^ 2 = ((k : ℤ) + 1) * X ^ 2 := by ring
    rw [hring] at hmid
    have hkm : ((k : ℤ) + 1) * X ^ 2 ≡ 0 [ZMOD (m : ℤ)] := by
      have hcast : (m : ℤ) ∣ ((k : ℤ) + 1) := by exact_mod_cast hmk
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hcast _)
    have hfin : (k : ℤ) * R ^ 2 + X ^ 2 ≡ 0 [ZMOD (m : ℤ)] :=
      hmid.symm.trans hkm
    have hdvd : (m : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 := by
      have h := hfin.dvd
      rwa [zero_sub, dvd_neg] at h
    have h2 : (m : ℤ) ∣ (m : ℤ) * T ^ 2 := dvd_mul_right _ _
    exact hdvd.add h2
  -- `(m : ℤ)` and `(k : ℤ)` are coprime since `m ∣ k + 1`, so their product
  -- divides the value.
  have hiso : IsCoprime (m : ℤ) (k : ℤ) := by
    obtain ⟨t, ht⟩ := hmk
    refine ⟨(t : ℤ), -1, ?_⟩
    have h2 : ((k + 1 : ℕ) : ℤ) = ((m * t : ℕ) : ℤ) := by exact_mod_cast ht
    push_cast at h2
    linear_combination -h2
  have hmkV : (m : ℤ) * (k : ℤ)
      ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := hiso.mul_dvd hmV hkV
  have hmkZ : (0 : ℤ) < (m : ℤ) * (k : ℤ) := mul_pos hmZ hkZ
  obtain ⟨j, hj⟩ := hmkV
  have hjpos : 0 < j := by
    by_contra h
    push Not at h
    have hle : (m : ℤ) * (k : ℤ) * j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmkZ) h
    linarith
  have hjlt : j < 2 := by
    by_contra h
    push Not at h
    have hle : 2 * ((m : ℤ) * (k : ℤ)) ≤ (m : ℤ) * (k : ℤ) * j := by
      calc 2 * ((m : ℤ) * (k : ℤ)) = ((m : ℤ) * (k : ℤ)) * 2 := by ring
        _ ≤ ((m : ℤ) * (k : ℤ)) * j :=
          mul_le_mul_of_nonneg_left h (le_of_lt hmkZ)
    linarith
  have hj1 : j = 1 := by omega
  rw [hj1, mul_one] at hj
  exact hj

/-- Valuation step: if `-d` is not a square in `ZMod p`, then every value of
`X ^ 2 + d * T ^ 2` has even `p`-adic valuation. -/
private theorem even_padicValInt_sq_add_mul_sq_of_not_isSquare {p : ℕ} [Fact p.Prime]
    {d : ℤ} (hd : ¬ IsSquare (-(d : ZMod p))) (X T : ℤ) :
    Even (padicValInt p (X ^ 2 + d * T ^ 2)) := by
  have hp2 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have key : ∀ N : ℕ, ∀ X T : ℤ, X.natAbs + T.natAbs = N →
      Even (padicValInt p (X ^ 2 + d * T ^ 2)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro X T hNT
      by_cases h0 : X ^ 2 + d * T ^ 2 = 0
      · rw [h0, padicValInt.zero]
        exact ⟨0, rfl⟩
      by_cases hdvd : (p : ℤ) ∣ X ^ 2 + d * T ^ 2
      · have hT : (p : ℤ) ∣ T := by
          by_contra hT
          have hTz : (T : ZMod p) ≠ 0 := fun hz =>
            hT ((ZMod.intCast_zmod_eq_zero_iff_dvd T p).mp hz)
          have hcast : (X : ZMod p) ^ 2 + (d : ZMod p) * (T : ZMod p) ^ 2 = 0 := by
            have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
            push_cast at h
            exact h
          set x : ZMod p := (X : ZMod p) with hx
          set t : ZMod p := (T : ZMod p) with ht
          set δ : ZMod p := (d : ZMod p) with hδ
          have hx2 : x ^ 2 = -(δ * t ^ 2) := by linear_combination hcast
          have e2 : (t⁻¹) ^ 2 * t ^ 2 = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hTz, one_pow]
          have e3 : -(δ * t ^ 2) * (t⁻¹) ^ 2 = -δ := by
            have e4 : -(δ * t ^ 2) * (t⁻¹) ^ 2 = -δ * ((t⁻¹) ^ 2 * t ^ 2) := by
              ring
            rw [e4, e2, mul_one]
          have hsq : -(δ) = (x * t⁻¹) * (x * t⁻¹) := by
            have e : (x * t⁻¹) * (x * t⁻¹) = x ^ 2 * (t⁻¹) ^ 2 := by ring
            rw [e, hx2, e3]
          exact hd ⟨x * t⁻¹, hsq⟩
        have hT2 : (p : ℤ) ∣ d * T ^ 2 :=
          dvd_mul_of_dvd_right (dvd_pow hT two_ne_zero) _
        have hX2 : (p : ℤ) ∣ X ^ 2 := (dvd_add_left hT2).mp hdvd
        have hX : (p : ℤ) ∣ X := hpZ.dvd_of_dvd_pow hX2
        obtain ⟨X', hX'⟩ := hX
        obtain ⟨T', hT'⟩ := hT
        have hfactor : X ^ 2 + d * T ^ 2
            = (p : ℤ) ^ 2 * (X' ^ 2 + d * T' ^ 2) := by
          rw [hX', hT']
          ring
        have hSne : X' ^ 2 + d * T' ^ 2 ≠ 0 := by
          intro hcon
          apply h0
          rw [hfactor, hcon, mul_zero]
        have hpp : padicValInt p ((p : ℤ) ^ 2) = 2 := by
          have h1 : (p : ℤ) ^ 2 = (p : ℤ) * (p : ℤ) := by ring
          have hp0 : (p : ℤ) ≠ 0 := by
            have := hp2
            omega
          rw [h1, padicValInt.mul hp0 hp0, padicValInt.self hp2]
        have hval : padicValInt p (X ^ 2 + d * T ^ 2)
            = 2 + padicValInt p (X' ^ 2 + d * T' ^ 2) := by
          rw [hfactor, padicValInt.mul (by positivity) hSne, hpp]
        have eX : X.natAbs = p * X'.natAbs := by
          rw [hX', Int.natAbs_mul, Int.natAbs_natCast]
        have eT : T.natAbs = p * T'.natAbs := by
          rw [hT', Int.natAbs_mul, Int.natAbs_natCast]
        have hXle : X'.natAbs ≤ X.natAbs := by
          rw [eX]
          exact le_mul_of_one_le_left (Nat.zero_le _) hp2.le
        have hTle : T'.natAbs ≤ T.natAbs := by
          rw [eT]
          exact le_mul_of_one_le_left (Nat.zero_le _) hp2.le
        have hne00 : X ≠ 0 ∨ T ≠ 0 := by
          by_contra hcon
          push Not at hcon
          apply h0
          rw [hcon.1, hcon.2]
          simp
        have hltN : X'.natAbs + T'.natAbs < N := by
          have hXlt : X ≠ 0 → X'.natAbs < X.natAbs := by
            intro hneX
            have hneX' : X' ≠ 0 := by
              intro hcon
              apply hneX
              rw [hX', hcon, mul_zero]
            rw [eX]
            have hpos : 0 < X'.natAbs := Int.natAbs_pos.mpr hneX'
            calc X'.natAbs = 1 * X'.natAbs := (one_mul _).symm
              _ < p * X'.natAbs := by
                rw [one_mul]
                exact lt_mul_of_one_lt_left hpos hp2
          have hTlt : T ≠ 0 → T'.natAbs < T.natAbs := by
            intro hneT
            have hneT' : T' ≠ 0 := by
              intro hcon
              apply hneT
              rw [hT', hcon, mul_zero]
            rw [eT]
            have hpos : 0 < T'.natAbs := Int.natAbs_pos.mpr hneT'
            calc T'.natAbs = 1 * T'.natAbs := (one_mul _).symm
              _ < p * T'.natAbs := by
                rw [one_mul]
                exact lt_mul_of_one_lt_left hpos hp2
          rcases hne00 with hneX | hneT
          · have := hXlt hneX
            omega
          · have := hTlt hneT
            omega
        have ihE := ih _ hltN X' T' rfl
        rw [hval]
        obtain ⟨r, hr⟩ := ihE
        exact ⟨r + 1, by omega⟩
      · rw [padicValInt.eq_zero_of_not_dvd hdvd]
        exact ⟨0, rfl⟩
  exact key _ X T rfl

/-- Two-square step: from `m = R ^ 2 + N` and `k * N = X ^ 2 + m * T ^ 2`,
with `m` squarefree and no prime factor of `k` congruent to `3 mod 4`,
conclude `N` is a sum of two natural squares. -/
private theorem ankeny_exists_two_sq_of_rep {m k : ℕ} (hm : Squarefree m)
    (hk : 0 < k) (hmk : m ∣ k + 1)
    (hk4 : ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3)
    {R X T : ℤ} {N : ℕ} (hRm : (m : ℤ) = R ^ 2 + (N : ℤ))
    (hrep : (k : ℤ) * (N : ℤ) = X ^ 2 + (m : ℤ) * T ^ 2) :
    ∃ a c : ℕ, N = a ^ 2 + c ^ 2 := by
  by_cases hN0 : N = 0
  · subst hN0
    exact ⟨0, 0, by simp⟩
  rw [Nat.eq_sq_add_sq_iff]
  intro q hq hq4
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvdN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hqprime⟩
  have hpZq : _root_.Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hqprime
  have hqN : (q : ℤ) ∣ (N : ℤ) := by exact_mod_cast hqdvdN
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hqprime.ne_zero
  by_cases hqm : (q : ℤ) ∣ (m : ℤ)
  · -- Case `q ∣ m`: derive a contradiction from `-1` being a square mod `q`.
    have hqmN : q ∣ m := Int.natCast_dvd_natCast.mp hqm
    have hqk1 : q ∣ k + 1 := dvd_trans hqmN hmk
    rcases hqmN with ⟨m₁, hm₁⟩
    have hqm1 : ¬ q ∣ m₁ := by
      intro hd
      obtain ⟨t, ht⟩ := hd
      have hqq : q * q ∣ m := ⟨t, by rw [hm₁, ht]; ring⟩
      exact (Nat.squarefree_iff_prime_squarefree.mp hm) q hqprime hqq
    have hR2 : (q : ℤ) ∣ R ^ 2 := by
      have e : R ^ 2 = (m : ℤ) - (N : ℤ) := by omega
      rw [e]
      obtain ⟨a, ha⟩ := hqm
      obtain ⟨b, hb⟩ := hqN
      exact ⟨a - b, by linear_combination ha - hb⟩
    have hR : (q : ℤ) ∣ R := hpZq.dvd_of_dvd_pow hR2
    have hX2 : (q : ℤ) ∣ X ^ 2 := by
      have e : X ^ 2 = (k : ℤ) * (N : ℤ) - (m : ℤ) * T ^ 2 := by omega
      rw [e]
      obtain ⟨a, ha⟩ := dvd_mul_of_dvd_right hqN ((k : ℤ))
      obtain ⟨b, hb⟩ := dvd_mul_of_dvd_right hqm (T ^ 2)
      exact ⟨a - b, by linear_combination ha - hb⟩
    have hX : (q : ℤ) ∣ X := hpZq.dvd_of_dvd_pow hX2
    obtain ⟨R₁, hR₁⟩ := hR
    obtain ⟨X₁, hX₁⟩ := hX
    obtain ⟨N₁, hN₁⟩ := hqdvdN
    have hdiv : (k : ℤ) * (N₁ : ℤ) = (q : ℤ) * X₁ ^ 2 + (m₁ : ℤ) * T ^ 2 := by
      have h := hrep
      rw [hN₁, hm₁, hX₁] at h
      push_cast at h
      have h2 : ((k : ℤ) * (N₁ : ℤ)) * (q : ℤ)
          = ((q : ℤ) * X₁ ^ 2 + (m₁ : ℤ) * T ^ 2) * (q : ℤ) := by
        linear_combination h
      exact mul_right_cancel₀ hq0 h2
    have hNm : (N₁ : ℤ) = (m₁ : ℤ) - (q : ℤ) * R₁ ^ 2 := by
      have h := hRm
      rw [hN₁, hm₁, hR₁] at h
      push_cast at h
      have hcan : ((m₁ : ℤ) - (N₁ : ℤ)) * (q : ℤ)
          = ((q : ℤ) * R₁ ^ 2) * (q : ℤ) := by
        linear_combination h
      have hcan2 := mul_right_cancel₀ hq0 hcan
      omega
    have hdivZ : (k : ZMod q) * ((N₁ : ℕ) : ZMod q)
        = ((m₁ : ℕ) : ZMod q) * (T : ZMod q) ^ 2 := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hdiv
      simpa using h
    have hNmZ : ((N₁ : ℕ) : ZMod q) = ((m₁ : ℕ) : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hNm
      simpa using h
    rw [hNmZ] at hdivZ
    have hm1z : ((m₁ : ℕ) : ZMod q) ≠ 0 := by
      intro hz
      apply hqm1
      have hz' : ((((m₁ : ℕ)) : ℤ) : ZMod q) = 0 := by exact_mod_cast hz
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz'
      exact Int.natCast_dvd_natCast.mp hdvd
    have hkT : (k : ZMod q) = (T : ZMod q) ^ 2 := by
      have h := hdivZ
      rw [mul_comm ((m₁ : ℕ) : ZMod q) _] at h
      exact mul_right_cancel₀ hm1z h
    have hk1 : ((k : ℕ) : ZMod q) = -1 := by
      have hdvd : (q : ℤ) ∣ ((k : ℕ) : ℤ) + 1 := by exact_mod_cast hqk1
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
      have hz2 : ((k : ℕ) : ZMod q) + 1 = 0 := by
        simpa using hz
      linear_combination hz2
    have hsqN : IsSquare (-1 : ZMod q) := ⟨(T : ZMod q), by rw [← hk1, hkT, pow_two]⟩
    exact absurd hq4 (ZMod.exists_sq_eq_neg_one_iff.mp hsqN)
  · -- Case `¬ q ∣ m`: the valuation of `N` is even.
    have hqmB : ¬ q ∣ m := fun hd => hqm (by exact_mod_cast hd)
    have hqk : ¬ q ∣ k := fun hd => (hk4 q hqprime hd) hq4
    have hNq : ((N : ℕ) : ZMod q) = 0 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hqN
      exact_mod_cast h
    have hRmZ : ((m : ℕ) : ZMod q) = (R : ZMod q) ^ 2 + ((N : ℕ) : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hRm
      simpa using h
    have hnsqB : ¬ IsSquare (-((((m : ℕ)) : ℤ) : ZMod q)) := by
      intro hs
      have hRz : (R : ZMod q) ≠ 0 := by
        intro hz
        apply hqmB
        have h : ((m : ℕ) : ZMod q) = 0 := by
          rw [hRmZ, hz, hNq]
          simp
        have h' : ((((m : ℕ)) : ℤ) : ZMod q) = 0 := by exact_mod_cast h
        have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
        exact Int.natCast_dvd_natCast.mp hdvd
      obtain ⟨s, hs⟩ := hs
      have hRmz : (R : ZMod q) ^ 2 = ((((m : ℕ)) : ℤ) : ZMod q) := by
        have h := hRmZ
        rw [hNq, add_zero] at h
        exact_mod_cast h.symm
      have hsq1 : (-1 : ZMod q)
          = (s * (R : ZMod q)⁻¹) * (s * (R : ZMod q)⁻¹) := by
        have eR : (R : ZMod q) * (R : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ hRz
        have e : (s * (R : ZMod q)⁻¹) * (s * (R : ZMod q)⁻¹)
            = (s * s) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) := by ring
        have e3 : ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2 = 1 := by
          have e4 : ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2
              = ((R : ZMod q) * (R : ZMod q)⁻¹) ^ 2 := by ring
          rw [e4, eR, one_pow]
        have e6 : -((R : ZMod q) ^ 2) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹)
            = -1 := by
          have e7 : -((R : ZMod q) ^ 2) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹)
              = -(((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2) := by
            ring
          rw [e7, e3]
        rw [e, ← hs, ← hRmz]
        exact e6.symm
      exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨_, hsq1⟩) hq4
    have hmul : padicValInt q ((k : ℤ) * (N : ℤ))
        = padicValNat q k + padicValNat q N := by
      have hk0 : (k : ℤ) ≠ 0 := by
        have := hk
        omega
      have hN0' : (N : ℤ) ≠ 0 := by
        have := hN0
        omega
      rw [padicValInt.mul hk0 hN0', padicValInt.of_nat, padicValInt.of_nat]
    have heven := even_padicValInt_sq_add_mul_sq_of_not_isSquare (p := q) hnsqB X T
    rw [← hrep, hmul, padicValNat.eq_zero_of_not_dvd hqk, zero_add] at heven
    exact heven

/-- Jacobi step, case `m ≡ 1 (mod 4)`: `-m` is a nonzero square in `ZMod q`. -/
private theorem isSquare_neg_of_one_mod_four_case {q m : ℕ} [Fact q.Prime]
    (hq : q % 4 = 1) (hm : m % 4 = 1) (hdvd : m ∣ q + 1) :
    IsSquare (-((m : ℕ) : ZMod q)) ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 1, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  -- `q ≡ -1 (mod m)` as integers.
  have hmod : (q : ℤ) % ((m : ℕ) : ℤ) = (-1 : ℤ) % ((m : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hcast : ((m : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hdvd
    have h0 : ((q : ℤ) + 1) % ((m : ℕ) : ℤ) = 0 := Int.emod_eq_zero_of_dvd hcast
    have heq : (q : ℤ) - (-1) = (q : ℤ) + 1 := by ring
    rw [heq]
    exact h0
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq
  have hchim : ZMod.χ₄ (↑m : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hm
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg _ hqodd, hchiq, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four hm hqodd,
      jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hmodd, hchim]
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hsq, by simpa using hqm0⟩

/-- Jacobi step, case `m ≡ 3 (mod 8)`: `-m` is a nonzero square in `ZMod q`. -/
private theorem isSquare_neg_of_three_mod_eight_case {q m : ℕ} [Fact q.Prime]
    (hq : q % 4 = 1) (hm : m % 8 = 3) (hdvd : m ∣ 2 * q + 1) :
    IsSquare (-((m : ℕ) : ZMod q)) ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ 2 * q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ 2 * (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 2, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  -- `-2 * q ≡ 1 (mod m)` as integers.
  have hmod2 : (-2 * (q : ℤ)) % ((m : ℕ) : ℤ) = (1 : ℤ) % ((m : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd2 : ((m : ℕ) : ℤ) ∣ (-2 * (q : ℤ)) - 1 := by
      have hcast : ((m : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 := by exact_mod_cast hdvd
      obtain ⟨a, ha⟩ := hcast
      exact ⟨-a, by linear_combination -ha⟩
    exact Int.emod_eq_zero_of_dvd hdvd2
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq
  have hchi8 : ZMod.χ₈' (↑m : ZMod 8) = 1 := by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight, if_neg (by omega : ¬ m % 2 = 0),
      if_pos (Or.inr hm)]
  have hJq : jacobiSym ((q : ℤ)) m = 1 := by
    have h2q1 : jacobiSym (-2 * (q : ℤ)) m = 1 := by
      rw [jacobiSym.mod_left' hmod2, jacobiSym.one_left]
    have hsplit := jacobiSym.mul_left (-2 : ℤ) ((q : ℤ)) m
    have hneg2 : jacobiSym (-2 : ℤ) m = 1 := by
      rw [jacobiSym.at_neg_two hmodd]
      exact hchi8
    rw [hsplit, hneg2, one_mul] at h2q1
    exact h2q1
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg _ hqodd, hchiq, one_mul,
      (jacobiSym.quadratic_reciprocity_one_mod_four hq hmodd).symm, hJq]
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hsq, by simpa using hqm0⟩

/-- Jacobi step, case `m ≡ 2 (mod 4)`: then `q ≡ 1 (mod 4)` and `-m` is a
nonzero square in `ZMod q`. Here `m = 2 * m'` with `m'` odd. -/
private theorem isSquare_neg_of_two_mod_four_case {q m : ℕ} [Fact q.Prime]
    (hm : m % 4 = 2) (hdvd : m ∣ q + 1) (hq8 : q % 8 = (m - 1) % 8) :
    q % 4 = 1 ∧ IsSquare (-((m : ℕ) : ZMod q))
      ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hq4 : q % 4 = 1 := by omega
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmeven : Even m := Nat.even_iff.mpr (by omega)
  obtain ⟨m', hm'⟩ := hmeven
  have hm2 : m = 2 * m' := by omega
  have hm'odd : Odd m' := by
    rw [Nat.odd_iff]
    omega
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 1, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  have hmZ : ((m : ℕ) : ℤ) = 2 * ((m' : ℕ) : ℤ) := by exact_mod_cast hm2
  -- `q ≡ -1 (mod m')` as integers.
  have hmod' : (q : ℤ) % ((m' : ℕ) : ℤ) = (-1 : ℤ) % ((m' : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd' : m' ∣ q + 1 :=
      dvd_trans ⟨2, by rw [hm2]; ring⟩ hdvd
    have hcast : ((m' : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hdvd'
    have h0 : ((q : ℤ) + 1) % ((m' : ℕ) : ℤ) = 0 := Int.emod_eq_zero_of_dvd hcast
    have heq : (q : ℤ) - (-1) = (q : ℤ) + 1 := by ring
    rw [heq]
    exact h0
  have e1 : (-((m : ℕ) : ℤ)) = -(2 * ((m' : ℕ) : ℤ)) := by rw [hmZ]
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq4
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, e1, jacobiSym.neg _ hqodd,
      jacobiSym.mul_left, jacobiSym.at_two hqodd,
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hm'odd).symm,
      jacobiSym.mod_left' hmod', jacobiSym.at_neg_one hm'odd]
    have h2 : m' % 2 = 1 := Nat.odd_iff.mp hm'odd
    have hm'4 : m' % 4 = 1 ∨ m' % 4 = 3 := by omega
    rcases hm'4 with h1 | h3
    · have e41 : ZMod.χ₄ (↑q : ZMod 4) = 1 := hchiq
      have e81 : ZMod.χ₈ (↑q : ZMod 8) = 1 := by
        have hq81 : q % 8 = 1 := by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega : ¬ q % 2 = 0),
          if_pos (by omega : q % 8 = 1 ∨ q % 8 = 7)]
      have e4m : ZMod.χ₄ (↑m' : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four h1
      rw [e41, e81, e4m]
      norm_num
    · have e41 : ZMod.χ₄ (↑q : ZMod 4) = 1 := hchiq
      have e85 : ZMod.χ₈ (↑q : ZMod 8) = -1 := by
        have hq85 : q % 8 = 5 := by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega : ¬ q % 2 = 0),
          if_neg (by omega : ¬ (q % 8 = 1 ∨ q % 8 = 7))]
      have e4m : ZMod.χ₄ (↑m' : ZMod 4) = -1 := by
        rw [ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega : ¬ m' % 2 = 0),
          if_neg (by omega : ¬ m' % 4 = 1)]
      rw [e41, e85, e4m]
      norm_num
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hq4, hsq, by simpa using hqm0⟩

/-- An odd `a` coprime to `n` is coprime to `4 * n`. -/
private theorem ankeny_coprime_aux {a n : ℕ} (hodd : Odd a)
    (hcop : Nat.Coprime a n) : Nat.Coprime a (4 * n) := by
  have h2 : Nat.Coprime a 2 := by
    obtain ⟨t, ht⟩ := hodd
    have hbez : IsCoprime (((a : ℕ)) : ℤ) (((2 : ℕ)) : ℤ) := by
      refine ⟨1, -(t : ℤ), ?_⟩
      have htZ : ((a : ℕ) : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
      omega
    have h := Int.isCoprime_iff_nat_coprime.mp hbez
    simpa using h
  have h4 : Nat.Coprime a 4 := by
    have h := Nat.coprime_mul_iff_right.mpr ⟨h2, h2⟩
    rwa [show (2 : ℕ) * 2 = 4 from rfl] at h
  exact Nat.coprime_mul_iff_right.mpr ⟨h4, hcop⟩

/-- Dirichlet helper: a residue `a` coprime to `4 * m` yields a prime
`q ≡ a (mod 4 * m)` exceeding `4 * m`. -/
private theorem ankeny_dirichlet_prime {m a : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime a (4 * m)) :
    ∃ q : ℕ, q.Prime ∧ (4 * m) < q ∧ q % (4 * m) = a % (4 * m) := by
  have hne : NeZero (4 * m) := ⟨by omega⟩
  have hunit : IsUnit ((a : ℕ) : ZMod (4 * m)) :=
    (ZMod.isUnit_iff_coprime a (4 * m)).mpr hcop
  obtain ⟨q, hqgt, hqprime, hqeq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) hunit (4 * m)
  exact ⟨q, hqprime, hqgt,
    (ZMod.natCast_eq_natCast_iff' q a (4 * m)).mp hqeq⟩

/-- From `-m` a square mod `q`, get an integer root `b₀` with `q ∣ b₀ ^ 2 + m`. -/
private theorem ankeny_sq_root_mod {q m : ℕ} [NeZero q]
    (hsq : IsSquare (-((m : ℕ) : ZMod q))) :
    ∃ b₀ : ℤ, (q : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
  obtain ⟨s, hs⟩ := hsq
  refine ⟨((s.val : ℕ) : ℤ), ?_⟩
  have hsq0 : (((s.val : ℕ)) : ZMod q) = s := ZMod.natCast_zmod_val s
  have hcast : (s ^ 2 + ((m : ℕ) : ZMod q)) = 0 := by
    rw [pow_two, ← hs, neg_add_cancel]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast, hsq0]
  exact hcast

/-- The sum-of-squares ball in `Fin 3 → ℝ`: volume, convexity, symmetry,
openness. It is the preimage of the Euclidean ball under `WithLp.toLp`. -/
private theorem volume_setOf_sum_sq_lt_fin_three {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
        = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)
    ∧ Convex ℝ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
    ∧ (∀ x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2},
      -x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2})
    ∧ IsOpen {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
  have hmem : ∀ x : Fin 3 → ℝ,
      (∑ i, (x i) ^ 2 < r ^ 2)
        ↔ WithLp.toLp 2 x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    intro x
    rw [Metric.mem_ball, _root_.dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    rw [Real.sqrt_lt' hr]
  have hset : {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
      = WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    ext x
    simp only [Set.mem_preimage]
    exact hmem x
  have hvol : MeasureTheory.volume {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
      = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    rw [hset, (PiLp.volume_preserving_toLp (ι := Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet]
    exact EuclideanSpace.volume_ball_fin_three _ _
  have hconv : Convex ℝ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    rw [hset]
    exact Convex.linear_preimage (convex_ball _ _)
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  have hsymm : ∀ x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2},
      -x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    intro x hx
    change ∑ i, ((-x) i) ^ 2 < r ^ 2
    simp only [Pi.neg_apply, neg_sq]
    exact hx
  have hopen : IsOpen {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    rw [hset]
    exact Continuous.isOpen_preimage (PiLp.continuous_toLp 2 _) _ Metric.isOpen_ball
  exact ⟨hvol, hconv, hsymm, hopen⟩

/-- Minkowski for an ellipsoid in `ℝ³`: a real `3 × 3` matrix with nonzero
determinant sends some nonzero integer vector into the ball of radius `r`,
provided `8 * |det M| < (π * 4 / 3) * r ^ 3`. -/
private theorem exists_int_ne_zero_sum_sq_mulVec_lt
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hdet : M.det ≠ 0)
    (r : ℝ) (hr : 0 < r)
    (hvol : 8 * |M.det| < (Real.pi * 4 / 3) * r ^ 3) :
    ∃ u : Fin 3 → ℤ, u ≠ 0 ∧
      ∑ i, ((M.mulVec (fun i => ((u i : ℤ) : ℝ))) i) ^ 2 < r ^ 2 := by
  obtain ⟨hBvol, hBconv, hBsymm, -⟩ := volume_setOf_sum_sq_lt_fin_three hr
  set f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M with hf
  set S : Set (Fin 3 → ℝ) := f ⁻¹' {x | ∑ i, (x i) ^ 2 < r ^ 2} with hS
  have hSconv : Convex ℝ S := hBconv.linear_preimage f
  have hSsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    have hx' : f x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := hx
    have hneg : f (-x) ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
      rw [map_neg]
      exact hBsymm _ hx'
    exact hneg
  have hdetf : LinearMap.det f ≠ 0 := by
    rw [hf, LinearMap.det_toLin']
    exact hdet
  have hSvol : MeasureTheory.volume S = ENNReal.ofReal (|M.det|⁻¹) *
      (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    rw [hS,
      MeasureTheory.Measure.addHaar_preimage_linearMap MeasureTheory.volume hdetf,
      hBvol]
    congr 1
    rw [hf, LinearMap.det_toLin', abs_inv]
  have hFvol : MeasureTheory.volume
      (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico]
    simp
  have hfin : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have hDpos : 0 < |M.det| := abs_pos.mpr hdet
  have hlat : MeasureTheory.volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < MeasureTheory.volume S := by
    rw [hFvol, hfin, one_mul]
    have h2 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num,
        ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
    rw [h2, hSvol, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r ^ 3),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ |M.det|⁻¹),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hvol (inv_pos.mpr hDpos)
    have hinv : (8 : ℝ) = 8 * |M.det| * |M.det|⁻¹ := by field_simp
    rw [hinv]
    linear_combination hmul
  have : Countable
      ↥((Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup) :=
    inferInstanceAs
      (Countable ↥(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, hx0, hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) MeasureTheory.volume)
      hSsymm hSconv hlat
  have hymem : (↑x : Fin 3 → ℝ) ∈
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) :=
    x.2
  rw [Module.Basis.mem_span_iff_repr_mem] at hymem
  choose u hu using hymem
  have hAlg : ∀ n : ℤ, (algebraMap ℤ ℝ) n = (((n : ℤ)) : ℝ) := fun n => by simp
  have hu' : ∀ i, (((u i : ℤ)) : ℝ) = (↑x : Fin 3 → ℝ) i := by
    intro i
    have h1 := hu i
    rw [Pi.basisFun_repr, hAlg] at h1
    exact h1
  refine ⟨u, ?_, ?_⟩
  · intro hu0
    apply hx0
    have hy0 : (↑x : Fin 3 → ℝ) = 0 := by
      funext i
      have h1 : u i = 0 := by simp [hu0]
      simp only [← hu' i, h1, Int.cast_zero, Pi.zero_apply]
    exact Subtype.ext (by simpa using hy0)
  · have hM : M.mulVec (fun i => ((u i : ℤ) : ℝ)) = f (↑x : Fin 3 → ℝ) := by
      rw [hf, Matrix.toLin'_apply]
      congr 1
      funext i
      exact hu' i
    rw [hM]
    simpa [hS] using hxS

/-- Small lattice point step of Ankeny's proof: for `m > 0`, `k > 0` and `b : ℤ`
there are integers `R, X, T`, not all zero, with `m ∣ R - X`, `k ∣ X - b * T`
and `k * R ^ 2 + X ^ 2 + m * T ^ 2 < 2 * m * k`. -/
private theorem ankeny_exists_small_lattice_point {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (b : ℤ) :
    ∃ R X T : ℤ, ¬ (R = 0 ∧ X = 0 ∧ T = 0) ∧ (m : ℤ) ∣ R - X ∧ (k : ℤ) ∣ X - b * T ∧
      (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 < 2 * (m : ℤ) * (k : ℤ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![Real.sqrt (k : ℝ) * (m : ℝ), Real.sqrt (k : ℝ) * (k : ℝ),
        Real.sqrt (k : ℝ) * ((b : ℤ) : ℝ);
       0, (k : ℝ), ((b : ℤ) : ℝ);
       0, 0, Real.sqrt (m : ℝ)] with hM
  set r : ℝ := Real.sqrt (2 * (m : ℝ) * (k : ℝ)) with hr_def
  have hr_pos : 0 < r := by
    rw [hr_def]
    exact Real.sqrt_pos.mpr (by positivity)
  have hdetM : M.det
      = Real.sqrt (k : ℝ) * (m : ℝ) * ((k : ℝ) * Real.sqrt (m : ℝ)) := by
    rw [Matrix.det_fin_three, hM]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hsk : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
  have hsm : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hdetpos : 0 < M.det := by
    rw [hdetM]
    positivity
  have hdet : M.det ≠ 0 := ne_of_gt hdetpos
  have hsq : Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ)
      = Real.sqrt ((m : ℝ) * (k : ℝ)) := by
    rw [mul_comm ((m : ℝ)) ((k : ℝ))]
    exact (Real.sqrt_mul hkR.le _).symm
  have hsq2 : Real.sqrt (2 * (m : ℝ) * (k : ℝ))
      = Real.sqrt 2 * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
    rw [show 2 * (m : ℝ) * (k : ℝ) = 2 * ((m : ℝ) * (k : ℝ)) by ring,
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)]
  have ht1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)]
    norm_num
  have h8 : (8 : ℝ) < Real.pi * 4 / 3 * 2 * Real.sqrt 2 := by
    have hpi := Real.pi_gt_three
    have h3 : (3 : ℝ) < Real.pi * Real.sqrt 2 := by
      nlinarith [hpi, ht1, Real.pi_pos,
        Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
    linarith
  have hr2 : r ^ 2 = 2 * (m : ℝ) * (k : ℝ) := by
    rw [hr_def]
    exact Real.sq_sqrt (by positivity)
  have hvol : 8 * |M.det| < (Real.pi * 4 / 3) * r ^ 3 := by
    have e1 : |M.det|
        = (m : ℝ) * (k : ℝ) * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
      have e1' : Real.sqrt (k : ℝ) * (m : ℝ) * ((k : ℝ) * Real.sqrt (m : ℝ))
          = (m : ℝ) * (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ)) := by ring
      rw [abs_of_pos hdetpos, hdetM, e1', hsq]
    have e2 : r ^ 3
        = 2 * ((m : ℝ) * (k : ℝ))
          * (Real.sqrt 2 * Real.sqrt ((m : ℝ) * (k : ℝ))) := by
      have er3 : r ^ 3 = r ^ 2 * r := by ring
      rw [er3, hr2, hr_def, hsq2]
      ring
    have hP : (0 : ℝ) < (m : ℝ) * (k : ℝ) * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
      positivity
    have hmain := mul_lt_mul_of_pos_left h8 hP
    rw [e1, e2]
    linear_combination hmain
  obtain ⟨u, hu0, hult⟩ := exists_int_ne_zero_sum_sq_mulVec_lt M hdet r hr_pos hvol
  set T : ℤ := u 2 with hT
  set X : ℤ := (k : ℤ) * u 1 + b * u 2 with hX
  set R : ℤ := (m : ℤ) * u 0 + X with hR
  have e0 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 0
      = Real.sqrt (k : ℝ) * ((R : ℤ) : ℝ) := by
    rw [hR, hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have e1 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 1 = ((X : ℤ) : ℝ) := by
    rw [hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have e2 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 2
      = Real.sqrt (m : ℝ) * ((T : ℤ) : ℝ) := by
    rw [hT, hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hksq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hkR.le
  have hmsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hmR.le
  rw [Fin.sum_univ_three, e0, e1, e2, mul_pow, mul_pow, hksq, hmsq, hr2] at hult
  have hint : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2
      < 2 * (m : ℤ) * (k : ℤ) := by
    exact_mod_cast hult
  have hdivR : (m : ℤ) ∣ R - X := ⟨u 0, by rw [hR]; ring⟩
  have hdivX : (k : ℤ) ∣ X - b * T := ⟨u 1, by rw [hX, hT]; ring⟩
  have hne : ¬ (R = 0 ∧ X = 0 ∧ T = 0) := by
    rintro ⟨hR0, hX0, hT0⟩
    apply hu0
    have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have hu2 : u 2 = 0 := by
      rw [hT] at hT0
      exact hT0
    have hu1 : u 1 = 0 := by
      have hX' : (k : ℤ) * u 1 + b * u 2 = 0 := by
        rw [← hX]
        exact hX0
      rw [hu2, mul_zero, add_zero] at hX'
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero hk0 hX'
    have hu0' : u 0 = 0 := by
      have hR' : (m : ℤ) * u 0 + X = 0 := by
        rw [← hR]
        exact hR0
      rw [hX0, add_zero] at hR'
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero hm0 hR'
    funext i
    fin_cases i
    · simpa using hu0'
    · simpa using hu1
    · simpa using hu2
  exact ⟨R, X, T, hne, hdivR, hdivX, hint⟩

/-- Three-square assembly: from the auxiliary modulus (`m ∣ k + 1`,
`k ∣ b ^ 2 + m`, no prime factor of `k` is `3 mod 4`), the small lattice value
`m * k` yields `m` as a sum of three natural squares. -/
private theorem ankeny_exists_three_sq_of_aux {m k : ℕ} (hm : Squarefree m)
    (hk : 0 < k) (hmk : m ∣ k + 1) {b : ℤ} (hb : (k : ℤ) ∣ b ^ 2 + (m : ℤ))
    (hk4 : ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  obtain ⟨R, X, T, hne, hRX, hXT, hlt⟩ :=
    ankeny_exists_small_lattice_point hmpos hk b
  have hval := ankeny_lattice_value_eq hmpos hk hmk hb hne hRX hXT hlt
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hmpos
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hRle : R ^ 2 ≤ (m : ℤ) := by
    have h1 : (k : ℤ) * R ^ 2 ≤ (k : ℤ) * (m : ℤ) := by
      have hnn : (0 : ℤ) ≤ X ^ 2 + (m : ℤ) * T ^ 2 := by positivity
      linarith
    exact le_of_mul_le_mul_left h1 hkZ
  have hsq : ((((R.natAbs ^ 2 : ℕ))) : ℤ) = R ^ 2 := by
    exact_mod_cast Int.natAbs_sq R
  have hRnat : R.natAbs ^ 2 ≤ m := by
    have h2 : (((R.natAbs ^ 2 : ℕ)) : ℤ) ≤ ((m : ℕ) : ℤ) := by
      rw [hsq]
      exact hRle
    exact_mod_cast h2
  set N : ℕ := m - R.natAbs ^ 2 with hN
  have hNadd : R.natAbs ^ 2 + N = m := Nat.add_sub_cancel' hRnat
  have hRm : (m : ℤ) = R ^ 2 + (N : ℤ) := by
    have h2 : (N : ℤ) = (m : ℤ) - R ^ 2 := by
      rw [hN, Nat.cast_sub hRnat, hsq]
    linarith
  have hrep : (k : ℤ) * (N : ℤ) = X ^ 2 + (m : ℤ) * T ^ 2 := by
    linear_combination -hval - (k : ℤ) * hRm
  obtain ⟨a, c, hac⟩ := ankeny_exists_two_sq_of_rep hm hk hmk hk4 hRm hrep
  exact ⟨R.natAbs, a, c, by omega⟩

/-- Auxiliary modulus (Dirichlet plus reciprocity): for `m` with
`m % 8 ∈ {1, 2, 3, 5, 6}` there are `k > 0` and `b` with `m ∣ k + 1`,
`k ∣ b ^ 2 + m`, and no prime factor of `k` is `3 mod 4`. -/
private theorem ankeny_exists_aux_modulus {m : ℕ} (hm : 0 < m)
    (hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ∃ k : ℕ, 0 < k ∧ ∃ b : ℤ, m ∣ k + 1 ∧ (k : ℤ) ∣ b ^ 2 + (m : ℤ)
      ∧ ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3 := by
  have hcase : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcase with h4 | h4 | h8
  · -- Case `m % 4 = 1`: `a = 2 * m - 1`, `k = q`.
    have hm1 : 1 ≤ m := by omega
    have hodd : Odd (2 * m - 1) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime (2 * m - 1) m := by
      have haZ : (((2 * m - 1 : ℕ)) : ℤ) = 2 * (m : ℤ) - 1 := by omega
      have hbez : IsCoprime (((2 * m - 1 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-1, 2, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : (2 * m - 1) % 4 = 1 := by omega
    have ha_lt : 2 * m - 1 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = (2 * m - 1) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      refine ⟨4 * (q / (4 * m)) + 2, ?_⟩
      calc q + 1 = (4 * m * (q / (4 * m)) + (2 * m - 1)) + 1 := by omega
        _ = 4 * m * (q / (4 * m)) + 2 * m := by
          rw [add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
        _ = m * (4 * (q / (4 * m)) + 2) := by ring
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hsq, hne⟩ := isSquare_neg_of_one_mod_four_case hq4 h4 hdivm
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    refine ⟨q, hqprime.pos, b₀, hdivm, hb0, ?_⟩
    intro p hpprime hpk
    have h2 := hpprime.two_le
    rcases (Nat.dvd_prime hqprime).mp hpk with h | h
    · omega
    · rw [h]
      omega
  · -- Case `m % 4 = 2`: `a = m - 1`, `k = q`.
    have hm2 : 2 ≤ m := by omega
    have hodd : Odd (m - 1) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime (m - 1) m := by
      have haZ : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by omega
      have hbez : IsCoprime (((m - 1 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-1, 1, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : (m - 1) % 4 = 1 := by omega
    have ha_lt : m - 1 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = (m - 1) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      refine ⟨4 * (q / (4 * m)) + 1, ?_⟩
      calc q + 1 = (4 * m * (q / (4 * m)) + (m - 1)) + 1 := by omega
        _ = 4 * m * (q / (4 * m)) + m := by
          rw [add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ m)]
        _ = m * (4 * (q / (4 * m)) + 1) := by ring
    have hq8 : q % 8 = (m - 1) % 8 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have e8 : 8 * ((m / 2) * (q / (4 * m))) = 4 * (m * (q / (4 * m))) := by
        have hm2eq : m = 2 * (m / 2) := by omega
        calc 8 * ((m / 2) * (q / (4 * m)))
            = 4 * ((2 * (m / 2)) * (q / (4 * m))) := by ring
          _ = 4 * (m * (q / (4 * m))) := by rw [← hm2eq]
      have hq : q = (m - 1) + 8 * ((m / 2) * (q / (4 * m))) := by
        linear_combination -hdiv - e8
      rw [hq, Nat.add_mul_mod_self_left]
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hq4', hsq, hne⟩ := isSquare_neg_of_two_mod_four_case h4 hdivm hq8
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    refine ⟨q, hqprime.pos, b₀, hdivm, hb0, ?_⟩
    intro p hpprime hpk
    have h2 := hpprime.two_le
    rcases (Nat.dvd_prime hqprime).mp hpk with h | h
    · omega
    · rw [h]
      omega
  · -- Case `m % 8 = 3`: `a = (m - 1) / 2`, `k = 2 * q`.
    have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
    have hodd : Odd ((m - 1) / 2) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime ((m - 1) / 2) m := by
      have haZ : 2 * ((((m - 1) / 2 : ℕ)) : ℤ) = (m : ℤ) - 1 := by omega
      have hbez : IsCoprime ((((m - 1) / 2 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-2, 1, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa only [Int.natAbs_natCast] using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : ((m - 1) / 2) % 4 = 1 := by omega
    have ha_lt : (m - 1) / 2 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = ((m - 1) / 2) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ 2 * q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have e : 2 * ((m - 1) / 2) + 1 = m := by omega
      refine ⟨8 * (q / (4 * m)) + 1, ?_⟩
      calc 2 * q + 1 = 2 * (4 * m * (q / (4 * m)) + (m - 1) / 2) + 1 := by
            omega
        _ = 8 * m * (q / (4 * m)) + (2 * ((m - 1) / 2) + 1) := by ring
        _ = 8 * m * (q / (4 * m)) + m := by rw [e]
        _ = m * (8 * (q / (4 * m)) + 1) := by ring
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hsq, hne⟩ := isSquare_neg_of_three_mod_eight_case hq4 h8 hdivm
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
    obtain ⟨tq, htq⟩ := hqodd
    have hqoddZ : Odd (((q : ℕ)) : ℤ) := ⟨(tq : ℤ), by exact_mod_cast htq⟩
    obtain ⟨tm, htm⟩ := hmodd
    have hmoddZ : Odd (((m : ℕ)) : ℤ) := ⟨(tm : ℤ), by exact_mod_cast htm⟩
    have hqpos : 0 < q := hqprime.pos
    have hcop2q : IsCoprime (((2 : ℕ)) : ℤ) (((q : ℕ)) : ℤ) := ⟨-tq, 1, by omega⟩
    have hdivs : ∀ p : ℕ, p.Prime → p ∣ 2 * q → p % 4 ≠ 3 := by
      intro p hpprime hpk
      have h2 := hpprime.two_le
      rcases (Nat.Prime.dvd_mul hpprime).mp hpk with h | h
      · rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2'
        · omega
        · rw [h2']
          decide
      · rcases (Nat.dvd_prime hqprime).mp h with h1 | h2'
        · omega
        · rw [h2']
          omega
    by_cases hbodd : Odd b₀
    · have h2dvd : (2 : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
        have hsq_odd : Odd (b₀ ^ 2) := by
          rw [pow_two]
          exact hbodd.mul hbodd
        have heven2 : Even (b₀ ^ 2 + (m : ℤ)) := hsq_odd.add_odd hmoddZ
        obtain ⟨r, hr⟩ := heven2
        exact ⟨r, by omega⟩
      have h2q : (((2 * q : ℕ)) : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
        have h := hcop2q.mul_dvd h2dvd hb0
        have e : (((2 * q : ℕ)) : ℤ) = ((2 : ℕ) : ℤ) * (((q : ℕ)) : ℤ) := by simp
        rw [e]
        exact h
      exact ⟨2 * q, mul_pos (by norm_num) hqprime.pos, b₀, hdivm, h2q, hdivs⟩
    · have heven : Even b₀ := Int.not_odd_iff_even.mp hbodd
      have hbodd' : Odd (b₀ + ((q : ℕ) : ℤ)) := heven.add_odd hqoddZ
      have hqb : (q : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have e : (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ)
            = (b₀ ^ 2 + (m : ℤ)) + (q : ℤ) * (2 * b₀ + (q : ℤ)) := by ring
        rw [e]
        exact dvd_add hb0 (dvd_mul_right _ _)
      have h2dvd : (2 : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have hsq_odd : Odd ((b₀ + ((q : ℕ) : ℤ)) ^ 2) := by
          rw [pow_two]
          exact hbodd'.mul hbodd'
        have heven2 : Even ((b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ)) :=
          hsq_odd.add_odd hmoddZ
        obtain ⟨r, hr⟩ := heven2
        exact ⟨r, by omega⟩
      have h2q : (((2 * q : ℕ)) : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have h := hcop2q.mul_dvd h2dvd hqb
        have e : (((2 * q : ℕ)) : ℤ) = ((2 : ℕ) : ℤ) * (((q : ℕ)) : ℤ) := by simp
        rw [e]
        exact h
      exact ⟨2 * q, mul_pos (by norm_num) hqprime.pos, b₀ + ((q : ℕ) : ℤ), hdivm, h2q, hdivs⟩

/-- Squarefree case: every squarefree `m` with `m % 8 ≠ 7` is a sum of three
natural squares. -/
private theorem exists_three_sq_of_squarefree_of_mod_eight_ne_seven {m : ℕ}
    (hm : Squarefree m) (h7 : m % 8 ≠ 7) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have h4 : ¬ 4 ∣ m := by
    intro hdvd
    have h22 : 2 * 2 ∣ m := by
      have h44 : (4 : ℕ) = 2 * 2 := rfl
      rwa [h44] at hdvd
    exact (Nat.squarefree_iff_prime_squarefree.mp hm) 2 Nat.prime_two h22
  have hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6 := by
    have h8 : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have h0 : m % 8 ≠ 0 := by
      intro h0
      apply h4
      have hdvd8 : 8 ∣ m := Nat.dvd_of_mod_eq_zero h0
      omega
    have h44 : m % 8 ≠ 4 := by
      intro h44
      apply h4
      have hdiv := Nat.div_add_mod m 8
      omega
    omega
  obtain ⟨k, hk, b, hmk, hb, hk4⟩ := ankeny_exists_aux_modulus hmpos hmod
  exact ankeny_exists_three_sq_of_aux hm hk hmk hb hk4

/-- An odd natural is `1`, `3`, `5`, or `7` mod `8`. -/
private theorem odd_mod_eight {c : ℕ} (h : Odd c) :
    c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7 := by
  obtain ⟨t, ht⟩ := h
  omega

/-- Legendre's three-square theorem: a natural number `n` is a sum of three
    squares provided it is not of the form `4 ^ a * (8 * b + 7)`.
    Source: Soufiane Mezroui, Abdelmalek Azizi, and M'hammed Ziane,
    "On a Conjecture of Farhi", Journal of Integer Sequences 17 (2014),
    source TeX lines 122-127,
    https://cs.uwaterloo.ca/journals/JIS/VOL17/Mezroui/soufiane4.tex
    (full source SHA-256
    `e3121b115a35156b3aae46f175bfb165ab45588165b59569ce5d9061c52c104f`,
    normalized theorem-span SHA-256
    `fd5d4315a995eda1995848786e22b3563ea1dd2080f3a1598e907d36082a6180`).

    Proves `Wanted` entry `exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven`. -/
theorem exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven
    (n : Nat)
    (h : ¬ ∃ a b : Nat, n = 4 ^ a * (8 * b + 7)) :
    ∃ x y z : Nat, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, 0, by simp⟩
  obtain ⟨e, n', hn4, hn_eq⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 4 (by norm_num)
  have hn'pos : 0 < n' := Nat.pos_of_ne_zero fun h0 => hn.ne' (by rw [hn_eq, h0, mul_zero])
  obtain ⟨m, c, hmpos, hc, hcm, hmsq⟩ := Nat.sq_mul_squarefree_of_pos hn'pos
  have hcodd : Odd c := by
    by_contra hcon
    rw [Nat.not_odd_iff_even] at hcon
    obtain ⟨t, ht⟩ := hcon
    apply hn4
    have h4c : 4 ∣ c ^ 2 := ⟨t * t, by rw [ht]; ring⟩
    have hc2n : c ^ 2 ∣ n' := ⟨m, hcm.symm⟩
    exact dvd_trans h4c hc2n
  have hc2 : c ^ 2 % 8 = 1 := by
    have hodd8 := odd_mod_eight hcodd
    rw [Nat.pow_mod]
    rcases hodd8 with h | h | h | h <;> rw [h]
  have hnm : n' % 8 = m % 8 := by
    have e : (c ^ 2 * m) % 8 = m % 8 := by
      rw [Nat.mul_mod, hc2, Nat.one_mul]
      omega
    rwa [hcm] at e
  have hm7 : m % 8 ≠ 7 := by
    intro hm7
    apply h
    have hnm7 : n' % 8 = 7 := hnm.trans hm7
    have hn'' : n' = 8 * (n' / 8) + 7 := by omega
    refine ⟨e, n' / 8, ?_⟩
    rw [hn_eq, ← hn'']
  obtain ⟨x, y, z, hxyz⟩ :=
    exists_three_sq_of_squarefree_of_mod_eight_ne_seven hmsq hm7
  have h4e : (4 : ℕ) ^ e = (2 ^ e) ^ 2 := by
    have g1 : (4 : ℕ) ^ e = 2 ^ (2 * e) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have g2 : (2 ^ e) ^ 2 = 2 ^ (e * 2) := by
      rw [← pow_mul]
    rw [g1, g2, mul_comm e 2]
  have hfin : (2 ^ e * c * x) ^ 2 + (2 ^ e * c * y) ^ 2 + (2 ^ e * c * z) ^ 2
      = 4 ^ e * n' := by
    rw [← hcm, ← hxyz, h4e]
    ring
  refine ⟨2 ^ e * c * x, 2 ^ e * c * y, 2 ^ e * c * z, ?_⟩
  rw [hn_eq]
  exact hfin

end Nat

namespace Four
open OMA.S_oeis_a272620
def Sol (n : ℕ) := ∃ w x y z, P n w x y z

variable {n : ℕ} {s a b c : ℤ}

-- These four linear forms are orthogonal with squared length four.
-- The sign of c can be chosen to ensure divisibility by four.
lemma make (h : s^2+a^2+b^2+c^2 = 4*n) (hs : 0 < s) (sq : IsSquare s)
    (hab : b ≤ a) (hbc : |c| ≤ b) (hb : s ≤ b) (ht : b+|c| ≤ a+s)
    (ha : (s+a+b+c)%4=0) (he : (a-b)%2=0) (hf : (a-c)%2=0) : Sol n := by
  have h1 := le_abs_self c
  have h2 := neg_le_abs c
  let x := (s+a+b+c)/4
  let y := (s+a-b-c)/4
  let w := (s-a+b-c)/4
  let z := (a+b-c-s)/4
  have e1 : 4*x=s+a+b+c := by unfold x; omega
  have e2 : 4*y=s+a-b-c := by unfold y; omega
  have e3 : 4*w=s-a+b-c := by unfold w; omega
  have e4 : 4*z=a+b-c-s := by unfold z; omega
  have hy : 0 ≤ y := by omega
  have hx : 0 ≤ x := by omega
  have hz : 0 ≤ z := by omega
  refine ⟨w,x.toNat,y.toNat,z.toNat,?_,by omega,by omega,by omega,?_,?_⟩
  · rw [abs_le]; omega
  · rw [show w + (x.toNat : ℤ) + y.toNat - z.toNat = s by omega]
    exact sq
  · rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy, Int.toNat_of_nonneg hz]
    have eq : (4*w)^2+(4*x)^2+(4*y)^2+(4*z)^2=16*n := by
      rw [e1,e2,e3,e4]
      linear_combination 4*h
    linarith

lemma modSq (x : ℤ) : x^2 % 8 = (x%8)^2%8 := by
  exact Int.ModEq.pow 2 (show x ≡ x%8 [ZMOD 8] by simp [Int.ModEq])

lemma parity (x : ℤ) : x^2%8 = 4*(x/2%2) ∧ x%2=0 ∨ x^2%8=1 ∧ x%2=1 := by
  rw [modSq]
  have hx := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
  have hy := Int.emod_lt_of_pos x (by decide : (0:ℤ)<8)
  have h : x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨ x%8=6 ∨ x%8=7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num <;> omega

structure Bad (n : ℕ) (s : ℤ) : Prop where
  pos : 0 < s
  sq : IsSquare s
  par : (n:ℤ)%2=s%2
  no : ¬Sol n

lemma Bad.fail (d : Bad n s) (h : s^2+a^2+b^2+c^2 = 4*n)
    (ha : s ≤ a) (hb : s ≤ b) (hc : 0 ≤ c) (ht : b+c ≤ a+s) : False := by
  have hp := d.par
  have ps := parity s
  have pa := parity a
  have pb := parity b
  have pc := parity c
  have he : (a-b)%2=0 ∧ (a-c)%2=0 ∧
      ((s+a+b+c)%4=0 ∨ (s+a+b-c)%4=0) := by omega
  obtain ⟨he,hf,hg⟩ := he
  clear ps pa pb pc hp
  apply d.no
  have aux (u v w : ℤ) (H : s^2+u^2+v^2+w^2=4*n)
      (hu : s ≤ u) (hv : s ≤ v) (hw : 0 ≤ w)
      (h1 : v+w ≤ u+s) (h2 : (u-v)%2=0) (h3 : (u-w)%2=0)
      (h4 : (s+u+v+w)%4=0 ∨ (s+u+v-w)%4=0 ∨ (s+u-v+w)%4=0 ∨ (s-u+v+w)%4=0)
      (ho : w ≤ v) (ho' : v ≤ u) : Sol n := by
    rcases (show (s+u+v+w)%4=0 ∨ (s+u+v-w)%4=0 by omega) with hh|hh
    · exact make H d.pos d.sq ho' (by rw [abs_of_nonneg hw]; omega) hv (by rw [abs_of_nonneg hw]; omega) hh h2 h3
    · exact make (c := -w) (by simpa using H) d.pos d.sq ho' (by rw [abs_neg, abs_of_nonneg hw]; omega) hv
        (by rw [abs_neg, abs_of_nonneg hw]; omega) (by omega) h2 (by omega)
  have hs := d.pos
  rcases le_total b a with ba|ab
  · rcases le_total c b with cb|bc
    · exact aux a b c h ha hb hc ht he hf (by omega) cb ba
    · exact aux a c b (by linarith) ha (by omega) (by omega) (by omega) hf he
        (by omega) bc (by omega)
  · exact aux b a c (by linarith) hb ha hc (by omega) (by omega) (by omega)
      (by omega) (by omega) ab

lemma reflect (h : s^2+a^2+b^2+c^2=4*n) (he : (a+b-c)%3=0) :
    ∃ x y z : ℤ, s^2+x^2+y^2+z^2=4*n ∧ 3*x=a-2*b+2*c ∧ 3*y=b-2*a+2*c ∧
      3*z=2*a+2*b+c := by
  let t := (a+b-c)/3
  have et : 3*t=a+b-c := by unfold t; omega
  refine ⟨a-2*t,b-2*t,c+2*t,?_,by omega,by omega,by omega⟩
  linear_combination h + 4*t*et

-- For a triangle of three lengths, reflecting in the plane normal to
-- (1,1,-1) makes the third coordinate dominate. If this does not give a
-- solution then both remaining coordinates have absolute value below s.
lemma Bad.step (d : Bad n s) (h : s^2+a^2+b^2+c^2=4*n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : a ≤ b+c) (hu : b ≤ a+c) (hv : c ≤ a+b)
    (he : (a+b-c)%3=0) :
    a-2*b+2*c < 3*s ∧ b-2*a+2*c < 3*s ∧
    (∃ u v w : ℤ, s^2+u^2+v^2+w^2=4*n ∧ 0 ≤ u ∧ |v| < s ∧ |w| < s) := by
  obtain ⟨x,y,z,hh,hx,hy,hz⟩ := reflect h he
  have hs := d.pos
  have aux : |x|+|y| ≤ z+s := by rw [abs_eq_max_neg,abs_eq_max_neg]; omega
  have ex : |x| < s := by
    by_contra! h'
    exact d.fail (a:=z) (b:=|x|) (c:=|y|) (by rw [sq_abs,sq_abs]; linarith)
      (by rw [abs_eq_max_neg] at h'; omega) h' (abs_nonneg _) aux
  have ey : |y| < s := by
    by_contra! h'
    exact d.fail (a:=z) (b:=|y|) (c:=|x|) (by rw [sq_abs,sq_abs]; linarith)
      (by rw [abs_eq_max_neg] at h'; omega) h' (abs_nonneg _) (by omega)
  refine ⟨?_,?_,z,x,y,by linarith,by omega,ex,ey⟩ <;> have hhx := le_abs_self x <;> have hhy := le_abs_self y <;> omega

lemma two (a b c : ℤ) (h : (a^2+b^2+c^2)%3=2) :
    ((a+b-c)%3=0 ∨ (a+c-b)%3=0 ∨ (b+c-a)%3=0) ∧
    ((a+b-c)%3=0 → (a+c-b)%3=0 ∨ (b+c-a)%3=0 ∨ (a+b+c)%3=0) := by
  have f (x : ℤ) : x%3=0 ∧ x^2%3=0 ∨ x%3=1 ∧ x^2%3=1 ∨ x%3=2 ∧ x^2%3=1 := by
    have e : x^2%3=(x%3)^2%3 := Int.ModEq.pow 2 (show x ≡ x%3 [ZMOD 3] by simp [Int.ModEq])
    rw [e]
    rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with h|h|h <;> rw [h] <;> decide
  have := f a
  have := f b
  have := f c
  omega


lemma Bad.tri (d : Bad n s) (h : s^2+a^2+b^2+c^2=4*n)
    (ha : 0 ≤ a) (hb : s ≤ b) (hc : s ≤ c) :
    a+s < b+c ∧ b+s < a+c ∧ c+s < a+b := by
  have hs := d.pos
  refine ⟨?_,?_,?_⟩
  · by_contra! hh
    exact d.fail h (by omega) hb (by omega) hh
  · by_contra! hh
    exact d.fail (a:=b) (b:=c) (c:=a) (by linarith) hb hc ha (by omega)
  · by_contra! hh
    exact d.fail (a:=c) (b:=b) (c:=a) (by linarith) hc hb ha (by omega)

def Axis (n : ℕ) (s : ℤ) :=
  ∃ a b c : ℤ, s^2+a^2+b^2+c^2=4*n ∧ 0 ≤ a ∧ |b| < s ∧ |c| < s

lemma Bad.axis (d : Bad n s) (h : s^2+a^2+b^2+c^2=4*n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : (a^2+b^2+c^2)%3=2) : Axis n s := by
  have hs := d.pos
  by_cases h1 : b < s ∧ c < s
  · exact ⟨a,b,c,h,ha,by rw [abs_of_nonneg hb]; exact h1.1,by rw [abs_of_nonneg hc]; exact h1.2⟩
  by_cases h2 : a < s ∧ c < s
  · exact ⟨b,a,c,by linarith,hb,by rw [abs_of_nonneg ha]; exact h2.1,by rw [abs_of_nonneg hc]; exact h2.2⟩
  by_cases h3 : a < s ∧ b < s
  · exact ⟨c,a,b,by linarith,hc,by rw [abs_of_nonneg ha]; exact h3.1,by rw [abs_of_nonneg hb]; exact h3.2⟩
  have tr : a ≤ b+c ∧ b ≤ a+c ∧ c ≤ a+b := by
    by_cases hab : s ≤ a ∧ s ≤ b
    · have := d.tri (a:=c) (b:=a) (c:=b) (by linarith) hc hab.1 hab.2
      omega
    by_cases hbc : s ≤ b ∧ s ≤ c
    · have := d.tri h ha hbc.1 hbc.2
      omega
    by_cases hca : s ≤ c ∧ s ≤ a
    · have := d.tri (a:=b) (b:=c) (c:=a) (by linarith) hb hca.1 hca.2
      omega
    omega
  rcases (two a b c he).1 with e|e|e
  · exact (d.step h ha hb hc tr.1 tr.2.1 tr.2.2 e).2.2
  · exact (d.step (a:=a) (b:=c) (c:=b) (by linarith) ha hc hb (by omega) (by omega) (by omega) e).2.2
  · exact (d.step (a:=b) (b:=c) (c:=a) (by linarith) hb hc ha (by omega) (by omega) (by omega) e).2.2

lemma signed (a b c : ℤ) (h : (a^2+b^2+c^2)%3 ≠ 1) :
    ∃ v w : ℤ, |v|=|b| ∧ |w|=|c| ∧ (a+v+w)%3=0 := by
  have f (x : ℤ) : x%3=0 ∧ x^2%3=0 ∨ x%3=1 ∧ x^2%3=1 ∨ x%3=2 ∧ x^2%3=1 := by
    have e : x^2%3=(x%3)^2%3 := Int.ModEq.pow 2 (show x ≡ x%3 [ZMOD 3] by simp [Int.ModEq])
    rw [e]
    rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with h|h|h <;> rw [h] <;> decide
  have := f a
  have := f b
  have := f c
  rcases (show (a+b+c)%3=0 ∨ (a+b-c)%3=0 ∨ (a-b+c)%3=0 ∨ (a-b-c)%3=0 by omega) with e|e|e|e
  · exact ⟨b,c,rfl,rfl,e⟩
  · exact ⟨b,-c,rfl,abs_neg _,by omega⟩
  · exact ⟨-b,c,abs_neg _,rfl,by omega⟩
  · exact ⟨-b,-c,abs_neg _,abs_neg _,by omega⟩

lemma turn (h : s^2+a^2+b^2+c^2=4*n) (he : (a+b+c)%3=0) :
    ∃ x y z : ℤ, s^2+x^2+y^2+z^2=4*n ∧ 3*x=a-2*b-2*c ∧ 3*y=2*a-b+2*c ∧
      3*z=2*a+2*b-c := by
  obtain ⟨x,y,z,H,x',y',z'⟩ := reflect (c:=-c) (a:=a) (b:=b) (s:=s) (n:=n)
    (by simpa using h) (by omega)
  exact ⟨x,-y,z,by simpa using H,by omega,by omega,by omega⟩

lemma Bad.last (d : Bad n s) (h : s^2+a^2+b^2+c^2=4*n)
    (he : (a^2+b^2+c^2)%3=2)
    (ha : 6*s ≤ a) (hb : s ≤ b) (hc : s ≤ c) (hl : 3*s + 2*|b-c| ≤ a)
    (hp : b ≤ a) (hq : c ≤ a) : False := by
  have hs := d.pos
  rw [abs_eq_max_neg] at hl
  have := d.tri h (by omega) hb hc
  rcases (two a b c he).1 with e|e|e
  · have := (d.step h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e).1
    omega
  · have := (d.step (a:=a) (b:=c) (c:=b) (by linarith) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) e).1
    omega
  · have hv := (d.step (a:=b) (b:=c) (c:=a) (by linarith) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) e)
    have := hv.1
    have := hv.2.1
    omega

set_option maxHeartbeats 600000 in
-- Start near an axis, with a large and |b|, |c| small. One reflection
-- gives a triangle. Modulo three there is a second available reflection
-- besides the inverse. In the all-plus case use one further reflection.
lemma Bad.escape (d : Bad n s) (h : s^2+a^2+b^2+c^2=4*n)
    (he : (a^2+b^2+c^2)%3=2) (ha : 9*s ≤ a) (hb : |b| < s) (hc : |c| < s)
    (hr : (a+b+c)%3=0) : False := by
  rw [abs_lt] at hb hc
  have hs := d.pos
  obtain ⟨x,y,z,H,hx,hy,hz⟩ := turn h hr
  have h2 : (x^2+y^2+z^2)%3=2 := by omega
  have tr := d.tri H (by omega) (by omega) (by omega)
  rcases (two y z x (by omega)).2 (by omega) with e|e|e
  · have := (d.step (a:=y) (b:=x) (c:=z) (by linarith) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) e).1
    omega
  · have := (d.step (a:=z) (b:=x) (c:=y) (by linarith) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) e).1
    omega
  · obtain ⟨u,v,w,hh,hu,hv,hw⟩ := turn H (by omega)
    apply d.last (a:=-u) (b:=v) (c:=w) (by simpa using hh) (by rw [neg_sq]; omega)
    all_goals try rw [abs_eq_max_neg, max_def]; split
    all_goals linarith only [hs, ha, hb.1, hb.2, hc.1, hc.2, hx, hy, hz, hu, hv, hw]

lemma sqSmall {x y : ℤ} (h : |x| < y) : x^2 < y^2 := by
  nlinarith [sq_abs x, abs_nonneg x]

lemma Bad.ordinary (d : Bad n s) (h : s^2+a^2+b^2+c^2=4*n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : (a^2+b^2+c^2)%3=2) (hn : 21*s^2 ≤ n) : False := by
  obtain ⟨u,v,w,H,hu,hv,hw⟩ := d.axis h ha hb hc he
  have h2 : (u^2+v^2+w^2)%3=2 := by omega
  have hl : 9*s ≤ u := by
    by_contra! hl
    have := sqSmall (x:=u) (y:=9*s) (by rwa [abs_of_nonneg hu])
    linarith [sqSmall hv,sqSmall hw]
  obtain ⟨i,j,hi,hj,hij⟩ := signed u v w (by omega)
  have ei : i^2=v^2 := by rw [← sq_abs i,hi,sq_abs]
  have ej : j^2=w^2 := by rw [← sq_abs j,hj,sq_abs]
  exact d.escape (a:=u) (b:=i) (c:=j) (by omega) (by omega) hl (by omega) (by omega) hij


-- When all coordinates are divisible by three every reflection is
-- integral. The three pairs of inequalities from Bad.step together
-- bound each coordinate by 3s, contradicting the size of n.
lemma Bad.multi (d : Bad n s) (h : s^2+a^2+b^2+c^2=4*n)
    (ha : 0 ≤ a) (hb : s ≤ b) (hc : s ≤ c)
    (ea : a%3=0) (eb : b%3=0) (ec : c%3=0) (hn : 7*s^2 ≤ n) : False := by
  have hs := d.pos
  have := d.tri h ha hb hc
  obtain ⟨a1,a2,_⟩ := d.step h ha (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨b1,b2,_⟩ := d.step (a:=b) (b:=c) (c:=a) (by linarith) (by omega) (by omega) ha
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨c1,c2,_⟩ := d.step (a:=c) (b:=a) (c:=b) (by linarith) (by omega) ha (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have aa := sqSmall (x:=a) (y:=3*s) (by rw [abs_lt]; omega)
  have bb := sqSmall (x:=b) (y:=3*s) (by rw [abs_lt]; omega)
  have cc := sqSmall (x:=c) (y:=3*s) (by rw [abs_lt]; omega)
  linarith

set_option maxHeartbeats 800000 in
lemma Bad.narrow {Q : Prop} (d : Bad n s) (h : s^2+(3*a)^2+(3*b)^2+(3*c)^2=4*n)
    (ha : 0 ≤ a) (hb : |3*b| < s) (hc : |3*c| < s)
    (hn : 7*s^2 ≤ n) (hm : (a^2+b^2+c^2)%3 ≠ 1 ∨ s ≤ 4 ∧ Q) :
    ∃ t : ℕ, n = 9*t^2+4 ∧ s=4 ∧ Q := by
  have hs := d.pos
  have hl : 5*s ≤ 3*a := by
    by_contra! hl
    have := sqSmall (x:=3*a) (y:=5*s) (by rw [abs_lt]; omega)
    linarith [sqSmall hb,sqSmall hc]
  rcases hm with hm|⟨hm,hq⟩
  · obtain ⟨i,j,hi,hj,hij⟩ := signed a b c hm
    have ei : i^2=b^2 := by rw [← sq_abs i,hi,sq_abs]
    have ej : j^2=c^2 := by rw [← sq_abs j,hj,sq_abs]
    have hh : s^2+(3*a)^2+(3*i)^2+(3*j)^2=4*n := by linarith
    obtain ⟨x,y,z,H,hx,hy,hz⟩ := turn hh (by omega)
    rw [abs_lt] at hb hc
    rw [abs_eq_max_neg,abs_eq_max_neg] at hi hj
    have bi : -s < 3*i ∧ 3*i < s := by omega
    have bj : -s < 3*j ∧ 3*j < s := by omega
    exfalso
    apply d.multi H _ _ _ _ _ _ hn <;> omega
  · have hp := d.par
    have ps := parity s
    have pa := parity (3*a)
    have pb := parity (3*b)
    have pc := parity (3*c)
    rw [abs_lt] at hb hc
    obtain ⟨h4,ba,ca,aa⟩ : s = 4 ∧ b=0 ∧ c=0 ∧ a%2=0 := by
      obtain ⟨r,hr⟩ := d.sq
      have h1 : r^2 ≤ 4 := by rw [pow_two]; omega
      have h2 : |r| ≤ 2 := by nlinarith [sq_abs r]
      rw [abs_le] at h2
      have h3 : s=1 ∨ s=4 := by
        rcases (show r= -2 ∨ r= -1 ∨ r=0 ∨ r=1 ∨ r=2 by omega) with e|e|e|e|e <;> rw [e] at hr <;> norm_num at hr <;> omega
      omega
    subst b c
    refine ⟨(a/2).toNat,?_,h4,hq⟩
    have ht : a = 2*((a/2).toNat : ℤ) := by omega
    have e : (n : ℤ) = 9*((a/2).toNat : ℤ)^2+4 := by rw [ht,h4] at h; linarith
    exact_mod_cast e

lemma Bad.scaled {Q : Prop} (d : Bad n s) (h : s^2+(3*a)^2+(3*b)^2+(3*c)^2=4*n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hn : 7*s^2 ≤ n) (hm : (a^2+b^2+c^2)%3 ≠ 1 ∨ s ≤ 4 ∧ Q) :
    ∃ t : ℕ, n = 9*t^2+4 ∧ s=4 ∧ Q := by
  have hs := d.pos
  by_cases hab : s ≤ 3*a ∧ s ≤ 3*b
  · exact (d.multi (a:=3*c) (b:=3*a) (c:=3*b) (by linarith) (by omega) hab.1 hab.2
      (by omega) (by omega) (by omega) hn).elim
  by_cases hbc : s ≤ 3*b ∧ s ≤ 3*c
  · exact (d.multi h (by omega) hbc.1 hbc.2 (by omega) (by omega) (by omega) hn).elim
  by_cases hca : s ≤ 3*c ∧ s ≤ 3*a
  · exact (d.multi (a:=3*b) (b:=3*c) (c:=3*a) (by linarith) (by omega) hca.1 hca.2
      (by omega) (by omega) (by omega) hn).elim
  by_cases h1 : 3*b < s ∧ 3*c < s
  · exact d.narrow h ha (by rw [abs_lt]; omega) (by rw [abs_lt]; omega) hn hm
  by_cases h2 : 3*a < s ∧ 3*c < s
  · exact d.narrow (Q:=Q) (a:=b) (b:=a) (c:=c) (by linarith) hb
      (by rw [abs_lt]; omega) (by rw [abs_lt]; omega) hn (by simpa only [add_comm,add_left_comm,add_assoc] using hm)
  exact d.narrow (Q:=Q) (a:=c) (b:=a) (c:=b) (by linarith) hc
    (by rw [abs_lt]; omega) (by rw [abs_lt]; omega) hn (by simpa only [add_comm,add_left_comm,add_assoc] using hm)


-- Test for avoiding the forbidden three-square form using a bounded residue.
def clear8 (m : ℕ) : Bool :=
  (m%4 != 0 && m%8 != 7) ||
  (m%16 != 0 && m%32 != 28 && m%4 == 0) ||
  (m%64 != 0 && m%128 != 112 && m%16 == 0) ||
  (m%256 != 0 && m%512 != 448 && m%64 == 0)

lemma leg {m : ℕ} (h : clear8 (m%13824)) :
    ¬ ∃ a b : ℕ, m=4^a*(8*b+7) := by
  simp only [clear8, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rintro ⟨a,b,rfl⟩
  rcases a with _|_|_|_|a
  · norm_num at h; omega
  · norm_num at h; omega
  · norm_num at h; omega
  · norm_num at h; omega
  · rw [show a+1+1+1+1=a+4 by omega, pow_add, mul_comm (4^a), mul_assoc] at h
    norm_num at h
    omega

-- The residue of 4n - r⁴ modulo 13824 = 512 * 27 determines both
-- the sufficient three-square test above and the available reflections.
-- A weak test allows the exceptional family n = 9t² + 4 for r = 2.
def testRoot (i r bound : ℕ) (weak : Bool) : Bool :=
  let s := r*r
  let m := (4*i+13824-s*s%13824)%13824
  (0 < r) && (i%2 == s%2) && clear8 m &&
   ((m%3 == 2 && 21*(s*s) ≤ bound) ||
   (m%9 == 0 && 7*(s*s) ≤ bound && (m%27 != 9 || s == 1 || (weak && s == 4))))

lemma root_sound {n i r bound : ℕ} {weak : Bool} (hi : n%3456=i) (hb : bound ≤ n)
    (ht : testRoot i r bound weak) (no : ¬Sol n) :
    weak = true ∧ ∃ t : ℕ, n = 9*t^2+4 := by
  let s := r*r
  let m := 4*n-s*s
  simp only [testRoot, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne,
    beq_iff_eq] at ht
  obtain ⟨⟨⟨hr,hp⟩,h8⟩,ho⟩ := ht
  change i%2 = s%2 at hp
  have hs : 0 < s := Nat.mul_pos hr hr
  have le : s*s ≤ 4*n := by unfold s; omega
  have eq : s*s+m=4*n := by unfold m; omega
  have md : (4*i+13824-r*r*(r*r)%13824)%13824=m%13824 := by
    change (4*i+13824-s*s%13824)%13824=m%13824
    omega
  rw [md] at h8 ho
  have hl := leg h8
  have d : Bad n (s:ℤ) := ⟨by omega,⟨r,by simp [s]⟩,by omega,no⟩
  have ez : (s:ℤ)^2 + (m:ℤ) = 4*n := by
    rw [pow_two]
    exact_mod_cast eq
  rcases ho with ⟨h3,h21⟩ | ⟨⟨h9,h7⟩,ht⟩
  · obtain ⟨a,b,c,h⟩ := Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven m hl
    have hz : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=m := by exact_mod_cast h
    have hn : 21*(s:ℤ)^2 ≤ n := by
      rw [pow_two]
      exact_mod_cast h21.trans hb
    exact (d.ordinary (a:=a) (b:=b) (c:=c) (by omega) (by omega) (by omega) (by omega)
      (by omega) hn).elim
  · have em : m=9*(m/9) := by omega
    have hl' : ¬∃ a b : ℕ, m/9=4^a*(8*b+7) := by
      rintro ⟨a,b,he⟩
      apply hl
      refine ⟨a,9*b+7,?_⟩
      rw [em,he]
      ring
    obtain ⟨a,b,c,h⟩ := Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven (m/9) hl'
    have hz : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=↑(m/9) := by exact_mod_cast h
    have hm : 9*((a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2)=m := by omega
    have hn : 7*(s:ℤ)^2 ≤ n := by
      rw [pow_two]
      exact_mod_cast h7.trans hb
    change ((m%13824%27 ≠ 9 ∨ s=1) ∨ weak=true ∧ s=4) at ht
    have hc : ((a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2)%3 ≠ 1 ∨ (s:ℤ) ≤ 4 ∧ (s=1 ∨ weak=true) := by
      rcases ht with (he|he)|⟨hw,he⟩
      · left; omega
      · exact Or.inr ⟨by omega,Or.inl he⟩
      · exact Or.inr ⟨by omega,Or.inr hw⟩
    obtain ⟨t,et,es,hw⟩ := d.scaled (a:=a) (b:=b) (c:=c) (by linarith only [hm,ez])
      (by omega) (by omega) (by omega) hn hc
    exact ⟨hw.resolve_left (by omega),t,et⟩


-- Store w+x as u, so all the certificate arithmetic is on natural numbers.
def valid (n r x y u : ℕ) : Bool :=
  let z := u+y-r*r
  Nat.ble (r*r) u && Nat.ble u (2*x) && Nat.ble y x && Nat.blt z (x+y) &&
    Nat.beq (u*u+2*x*x+y*y+z*z) (n+2*u*x)

lemma valid_sound {n r x y u : ℕ} (h : valid n r x y u) : Sol n := by
  simp only [valid, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
  let z := u+y-r*r
  have hz : z + r*r = u+y := by unfold z; omega
  refine ⟨(u:ℤ)-x,x,y,z,?_,h3,by omega,h4,?_,?_⟩
  · rw [abs_le]; omega
  · refine ⟨(r:ℤ),?_⟩
    have e : (z:ℤ) + r*r = (u:ℤ)+y := by exact_mod_cast hz
    omega
  · have e : (u:ℤ)*u+2*x*x+(y:ℤ)*y+(z:ℤ)*z = (n:ℤ)+2*u*x := by exact_mod_cast h5
    linarith

def scan (f : ℕ → ℕ) (B : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, p =>
    let t := p / B / B % B
    valid (f k) (t%8) (p%B) (t/8) (p/B%B) && scan f B k (p/(B*B*B))

lemma scan_sound {f : ℕ → ℕ} {B k p : ℕ} (h : scan f B k p = true) :
    ∀ j < k, Sol (f j) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hj
    · exact valid_sound h.1
    · exact ih h.2 j hj

-- Each row covers i+3456*j. The header stores two roots, the number of
-- small cases, and the base used for the packed triples (x,u,8*y+r).
-- The first root covers the tail except possibly n = 9t² + 4.
-- The second covers that family for t ≥ 1024.
def row (i v : ℕ) : Bool :=
  let r := v%64
  let t := v/64%64
  let k := v/4096%4096
  let B := v/16777216%4096
  let p := v/68719476736
  (i%16 == 0) ||
    (testRoot i r (i+3456*k) true &&
      testRoot i t (9*1024^2+4) false &&
      scan (fun j => i+3456*j) B k p)

def Exceptional := ∀ j < 1024, Sol (9*j^2+4)

lemma row_sound (exc : Exceptional) {i v n : ℕ} (h : row i v)
    (hi : n%3456=i) (hn : n%16 ≠ 0) : Sol n := by
  simp only [row, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h|⟨⟨h,h'⟩,hc⟩
  · omega
  by_cases hs : n/3456 < v/4096%4096
  · have hh := scan_sound hc _ hs
    rwa [show i+3456*(n/3456)=n by omega] at hh
  by_contra no
  obtain ⟨_,j,hj⟩ := root_sound hi (by omega) h no
  by_cases hj' : j < 1024
  · exact no (hj.symm ▸ exc j hj')
  have hl : 9*1024^2+4 ≤ n := by nlinarith
  exact Bool.false_ne_true (root_sound hi hl h' no).1

def rows : ℕ → List ℕ → Bool
  | _, [] => true
  | i, v::vs => row i v && rows (i+1) vs

def Covers (i len : ℕ) := Exceptional → ∀ n : ℕ, n%16 ≠ 0 →
  i ≤ n%3456 → n%3456 < i+len → Sol n

lemma covers_of_rows (i : ℕ) (vs : List ℕ) (h : rows i vs) : Covers i vs.length := by
  induction vs generalizing i with
  | nil =>
    intro _ n _ lo hi
    simp at hi
    omega
  | cons v vs ih =>
    intro exc n hn lo hi
    rw [rows, Bool.and_eq_true] at h
    rw [List.length_cons] at hi
    rcases lo.eq_or_lt with e|e
    · exact row_sound exc h.1 e.symm hn
    exact ih (i+1) h.2 exc n hn e (by omega)

lemma join {i j k : ℕ} (h : Covers i j) (h' : Covers (i+j) k) : Covers i (j+k) := by
  intro exc n hn lo hi
  rcases lt_or_ge (n%3456) (i+j) with hh|hh
  · exact h exc n hn lo hh
  exact h' exc n hn hh (by omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma excOK : Exceptional :=
  scan_sound (f:=fun j => 9*j^2+4) (B:=2226) (k:=1024) (p:=1421858419281295096219264066689588324463366087901167414402153885167231957106112940158677225917109934071771601470193049319843418841309303018696265021615794199933090163370853716673020459875579002890261053520436067260372485208443602926636721089497292617221828074932336478623558167470852591874605708215083898537428235954188638146719788712975796676071746231342689031156874509874922670527407882749999581613330667834074084347681066051418560056738425220845501966187019356523766797818403990588861711913525934694698320757661041885140390100640645608659845629967345941866913805520069240682539044726411131069137849649551027651737524579850272520707512933450457481513271353986136711430429231245594114422990937301376819076186223989941414705901837497495211419196450699959039420507131793961053663306706130620311464167678160517866153957811950071436474383670162107204450821213667165624826957549843174027575639903001681584210466333207933392978540607289845019194334411338951910428023646255910043525725270982328158761236420566055490646080346225456708646123192958698568104673049921377086149517762189761853628404616225853014981952298811840744090115954841901275654042538692221241791616983250767743636553597152720596339746208144528393911134248671501296070152573159867458867680780705946872524795557726982993425174707384414663799249292120272526691978810767470090577325029486799668211239537916757569869594620054868071133014004581618402056829900946575072460915655699940022268850664203312346314176975066386511691816288764844058751256353685440362258482362140415066645805112601003857308778727595793490319340062896105461161538669777038154248730724830618222176225609661004213958039014167570292557118191994859657580933420358956259994407325502941963785284301306966395491072418662690242210562488484074552750261517999523109395047049172096853003806165066350193584016208531550591713529239340241267911749645307333919794701077490335530284188870196046674395891906796212313106357876496384500038952467047435453056569151268159294553448487077089210675878889630190342974442250740457366838880060894459473725675737748630330991303141901170229310857983845349101683083318783845883960550693671368053931824926869317558054193498999677285693880023492646593663069330902220123421232710887620915914377434095009102138058812602077251127996363163231233217937724040932297956478097318267589832555868385077686812436201238641820967171674508513148433037473507884678258688120989529587586090424208717285245880295355319168076922389692828007353590270313012938935618635736227650562479405547763282227948750044606939935363570635428934053399753524172165363737198707064859681327462040447008320888319679331306174786403066200362489790608593573849077812699341380222071678396035983939262369343856452311731945458894766535465749241074793790844628646124864529107959171132932014420490870916516655749252294768422723957665336748138040014695068740762037298296621105450424269333406113024109145528351760431737475394776069741261049732197587708423473341539291896135686882336935853163957173751681187227053468269526475673977757723755887740986517872755368078118431705372440046933812504280083394482183174514648084301655452669636761913750714875502607558976585639679775922128486931723778537520476399789587304890553175281464273692221640823805780018283362840763555985614372326097574880915552436985619290305279016601349354241763725550130047557483072761814068172479923910585154713469576021485786108688844779081281774821915167541464546318993607244666235816600827360715553829979523982824396011535628694899855725657438644015074537618412102157815057463363569089173312300702076130349073862534445498299114736018608979859448459326811063293976015921587114435451449318256946172008302349902691808151111349520572988929407308589226042579946820018501652333485527900680732580208569679370663746490355010223007476884204355387251354038519871279081552623283516396234719435153350747111962946721493565502091342390706596116270495481061162951038000305931987443397420133035263217756856578743098384350621259270583075575888730459846853132848458907515654503519701882011212274927471326425318446914908803921044931904455623785604140103432589911308251741517289821398631272829111397470451116632829671904943729229778718058423398769063089478279337042890618389767690081294129697045149392908884817618000583912761021530851827460999666162776160319864474923130790567670017698089188483382215245920270759225575164062143529603413497994846021043940917298249990989757085619979403010043908421309301051580394184820803755753929573264675718780292761697906618281231400446070191959707040068886314574923531289994612713863863591539030765467221448043495703943195785355824478435101629757396093830494974756666126779163819934124696518662520122670548590938713320491026349967036547120048697689256347511648180336126627668520297978106537410794424460264682017404498149149018204875140765300418182412774009466669684852917941971890170699175078955254353734683128634511402163637337724082575831820162906786134845537253640231080173219849016611197889951533515020656044615471903265085665435235584359123117658253634947780156878928021097430739693522763517096592704885256577032712172720213683555519350205534540047683782128538143115399193349826320537385476688422530100707220586361795697481063104865271394467196462209899729314315023294211304917361140156856060198446160162446045975668949958030850165344411559574765166387259871913832994097217505689808463707298746957893129028017118385595601399327157710067181768657459975240117691436685320848233039189420690572691616218637057527162943246190113096263508546990621591702195797972574946164446099993690283209344241584872380633215208429794672547791566379723583901390947277925188577883434452512152968417077734640353728112981171035462715211893048561064987602784838074454758506867550116428409702343765608687421096658949283952292585558112287892036330173371831629189082377678042687506856575570306350307719041245611212434444041653024135733664079779992407399027715001926306158313578196567529021719755269972913579986558378032760142946107595414889386105654580781060623362116277554524583643097267317981277837757500397433456792198418827194129656902840792141942334819056562659381760803785474866272673568486512949165588577662700892045414806682866779689973382640735010641316534342374409205203263198782142309879763874277342881080288731452762611774268815128869008540288360188136034507624102266067239458394116421660103556374284705643650382659034079232903454632049225270408631154184322034041867227801694331743543901863498873709854809364875655742076123869688973443530944721168688528167567381723932336208641489483622667582089752630442832283166696074838375107643459680800318316511049132301265639470199794061515265089207549117700697725696347246605635410359994032347307076320699747597255980111014146004926790106299536000121483439608720755924020737482738096289710694453928432931448016368506547067994110343243965726197876598799344386926078360641660684778354776054085862784690472010220346613267372603799272908465713450884089793591856527659682740504505482063696798110921754733665115930918197531961105096330008243379286800433630253658541118998661795242288009769701408857273010711042114393173379781813260531660430419669916582737494270645285603231386100057440394725800236124424659580442616830186694784215174871632296415237985532075822524218239349362440431221141042994982448410179323341086946100950537109195901251596547292366419352398055234725304934073650543299449600921801010755399521351880694655395686459715578192520139175462729577369896437903987672440781317938086927783396904063759546397663191499309517073331419564565206217902301218376813043315357345851676852155568060093831464635713016584951373270305875811562217468803193209339214135342161571612867519153769707089991620812720635442265463481014258987466909285373587442043196920357734682917720125226782610892115649395748204417831900487799953136253449962228545761891563570773732578767148953604433189181166230333241553022232979044103440808099945014126494558972407905178423034310011348849457105881619731825786923978825018897760491108606313989784119540161214371033436848301665947118033291747762592846880967734785694944639578527406330012295670480046709549779235231232027484938545264769037510420965139697211974150998410422971124606631413040449339222479972615485527044913673401333053489179528730757168471812834080765240034665191209225035218539498771961783681270373190490607772899715052531243174376134001112959935784438248583827581386206925692986762308154910416412649869173384661070760739175851976437147397293563572234387836792984865706309022586132104145775963297421033149786735092845191883400730361343944894795781318975804669785089317632841992008828564923709202143607374480311838351127765660325170746469632485129293590265833403340466301054237932413045067776568768375767526473444619245361095608791483311067397098743170453919390958493410930613693375063610375363209314193915561194084023335224034656049024436813138225807665954481584612044360386046284879574853247373179790460572849975626738569417727371318390948886417481806015370159909458833444553183103510017391235335345878093708163806097084808821844787320260083556005045735690217472370073192488986524214147159238336103201603586923542636331920234509353854773503143774325848357152592837468738996573128702915489186979620768189061647760928260976862737766267871714411874401746213543046081125098780724022974429877710960487544812381261252913016416395094908326246982251074164819683217506948812360537622748779160291258580290024109273885058083028917461759710422060713738826639394537823419885090328565886134911609690621500179699700055278538500650826330098990123690412701126114368561583649303055615514964703921252023841090581893039889687577140847754953979411472385489783948733122920884808275227038092650411606108237808487650059428606802243988684074962058804457967374112554304848055920448821519154620586792986493038060127691029367205271107920538606296542644040245973611947208819268373677809618654343775437225323948837829901118090960563824020941812699573851065626922655713489197380830756311136976322564408022878788768013757280756957561362697213610645469043804509046278896317157684920011660751540342746829751767207222010555314167046486494373261549836726593711863232755051468486182400891980980718478166391437733403133855201655722924491118561209251631555676240669408570905324) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch0 : Covers 0 96 :=
  covers_of_rows 0 [
    0,
    19817359260711395653,
    1555961027307924386954179115848535404196673732625858950,
    62603611082817,
    32396689496506084895500350572709514521568520976557185714057381409985847760033070193835161691874824520390867336178969482172249848515421253279181937059817137867751695034469261653880074874982180566734367162414011023606954597757590603757861203636701541837406176323966238637941644777343598127131836752162387918368364763605739984483498402226897302615079699848081677993836674989066738603707816838841180605337425341102058530683734400249261623547108275465764973539358218354823472092835198205969713165397172561894890493903950670335331955509927956993751710904952432057498126471980179597952279294376616733039933327622739482716248031761485631562388002482857159941263179552101545279964693858462295934895812110771347633483825049682109123929600164504820526974966362574265760713806879589712672733890106742744330141466942774391352757164746565790716084528382377159911313410951576168457166924135467093150332417740261525848944362932093375045007643042108933363240674841859893557603585427306760103754433062675385298325338518576815736556647263823033738200964521556582196401128684506624045350581973503149408468718965396462997682026863655621617156658223686345767208531065712515109719759412701945753588955556100721025679132541801785367565005745257057471831329228495077363051602388842464023271820813120902474940789768550232056141800650697439645004279727437793543971844117648548364321285346545202249462654453998107856558073353032461485672370303113952178072323161129527324257953398908008571894347996900342955281730703278764507811742011568572513027120145399315297186029064662144117508408656464393751237528448207576755258444486840507085261933061502746066025320843932002879564661458080564547020468647807646897483395519128590510040030810269869497948551676303404865984393688655897934412967665708812066483257426950666766300349638761686955654241973708482637417759706463989618498939762738734523157968722843656598223374330617916493352051868958282459336097437493527912007234308249820596925757345536296016292119773721666367937057574783764067908750599968380592563419787414976665556144718517716282752557483991315973120555541944061693989393326645256971220342276302340057887224447645772157532139973134019666030105519330080441087655219086575019633511375901765399455009933845869563414267348982371414095431298671573972511776062258781639440334035710622193229430465917866916546920130983523580764122715806826749499522489014292016504072967495458765856276221161042938732958231030649719575174840740707343275755917833820783125744164054860858058956534479411880219002345809242184493096302926273392796044724145545083616749972067176851049065532952982493303821378676266393893490452965252133185005806181292831757670651092854867449020027484245306541800053531698607246799861780560848980502370625842668060409754353723591029806009102688270580595962621029535098200147891130476479680013069840138036682859762964,
    1168281440451,
    343647719554,
    16777281,
    3719047413215553878379689804101243988330676639085134214,
    63359525326913,
    45286286168324,
    1855492985027,
    86380566810754,
    933973283933767716156736563859659940029288903,
    168694064008457874991370877527422755152732828602625720710,
    63428244803649,
    0,
    381118519972035,
    45355005644930,
    81491159301052440901,
    74673404881721784923755601176009004650364927352324032070022,
    16777281,
    87205200531586,
    381187239448771,
    962156564610,
    16777281,
    546064435162924670200371934830329885104533375402320626054,
    16777281,
    2003301454282643982038430628190645649952834097660313345895675142699826770673720080341101459786367123079238640472800308078351474755161138698647029194400405826438315659288585431377521740569463680889329234365565430741501652719138877132801944606332591186373354989550566395180955172867983864518769016878642174356837810828998449247070942639662653930109355675833527406739128216337920884435301785088136602175426863838105375174796854084913177732868021718817644512057394968160564859979504275734573159732265567773358313831543409941586865359434791406804879338524669256054917872870389028831552800196600472764400773761063796941378146098888790069989687991490265596565858699753566714887856125766484991278772972985135426857587445627191241180337369373646957367834867388601395905512102293229228582353686078973190506679438111401655552119416902330327083349621733692656854414357927514588188117905746282430686158616467671834883365222348881131402808854285883567583991245959139069391175148073794660231406003629652264708626068618628861505801727839804267473084447495139988144543741886408990755693494059378579491045758966481261991613552478725689575671449823898992210327790832352586960121253444635076782040684657218500495390531988293908927215917862460611397306013655890818919975247636623686395806545466662447254128206216089975602972169155951792651259998924234470025268287366756785231644016243064887176426501388132851309742995029607293877664462188445874735718734365614637488723301435225406810296447720544071692443978709637578720039668727057384370409894662618694551734022508697351672861174214904186102156640175177562719178536507899311281465657120768166470392272613474143163814034018879020976235452807189286003479209572422234325835501430825464581478965548077716048123347652084510249712661943164354035243869275863151576786156835683461477969889859370360983990010406643049704493828945094221359357805221278950084992253893856435150761599688937834001623344401098591550297079638037351115204881266903878239490782680350390282444217047953999760234824631596487691658937450732142528214905530014663354240680977544443725272172525927901121919287517522645964821515551967825079475071809244183752826906078039533523644980068050402984307207164706403422607056888610795934848224437279256302505245280091508623989108313856138690419776105503630571817822368407896440252800638574921570717114578901118106234907872186793321729080156083813508236160234490374018799459503902496533114374306623219541860650663900260633251323180478138873590547031205224097379057756758725718209507717700831930748643448299784000594103025212777153953810391182243950341946728940911838085702394910747887380123438713620350478335962725389410467078821296317379968315233253194646462183829404330168952549787896921929137313414630751463036947491857623817729820073512617099068840864132480293416299821308579924145208649580541594657128409770162339278934148587803499642202455313624403353558881288669415064761924871220358043745778940627390955700216253902747851261926044586233286145148655917635516502245223690269517050039863231580305451949697248963267948449951118838788952527895639714819786375067988307789210206298173264677818464125668835247951518970845787698237795945890171234542858427380242951969936172327994998634381435536976256635611427702887557899224886131268996759146112548894695531669239798672839717714557186708670328470488526426562854724653567231556341958148102154903313452252859364394183326843308942710736149683708964355673297174944749390687281511952261424389462760853782799467520729853843736979257772140006831191378116174864271413906844753063066011166673958979484331602209868971205578076221027246002676916813366647726761461207860340432437392539518228257580343739307431147499693728998720079107670737471578447933796923752140492262818513059882994897243509424329340248990963455408252488479251592326101492507119725049329581205881927544658714122909706423271016910367721652930199075482480380075695623368213118846523104780031525837013261976824982650378519465157052000706415154756221106610524655927393069291878731380391950301685348561015759410974322901248185275306804983048530784398900888540741488096379249239053928304308765831268118633971748365000269579343607177035888256389366601508718887222895355154087141601067411393558793520377680266464784813986877912470,
    382424190030019,
    46042200412290,
    2446229524935195219884454845261035884999,
    0,
    16777281,
    9951932282141123908281503963830915037861751661391923540351517255680880024331474168083745018349762995948883515013305516918911335900036979985245916796899978,
    4466866655427,
    1030998728904834,
    2326134839789431122356277269592800366521246890529860222309341276331389214459039344047622333234139725707773969729399419715070859545872124396638322730900885697652766671362297463336327330924030055268072073849232953482299724413604032955825265427481787030948119331572974551681929023053986608808863706327021352057115607442668801874783760830200770872663257422503962348459847511790935292834148504096783851963030380745670486277005128123095245315665209354816866984781,
    797593832853596128951601845669712617608926098492238102918,
    16777281,
    320370485761026,
    4879183515843,
    1992965492866,
    16778305,
    247967858849716872571298226746347288245455041657256301068678,
    16777281,
    1580691913045807216458965433751540009220841438540414009089666929367265663531165521863492786599412428884645285263416151672993190979460609260989474469796729173692100257835682452454339822059641936723314017824697071056462280297017537918546347423309634294721239979094486246190540750812006584260759716709384658015862480033084271968659821374587058053831256168087887112775143529644988436814916550833240546511677021973755284174344286488641495901305033381067603706858752766109467421776020622999689204928071216190109930096252092742423661831253542260196447044359864579504222062278362310214097425193774623338527129647365251982222,
    381324678402243,
    0,
    6982085577213396590899271254813432822416408172797777583495732994102032268112002838967927864199712310989381692692591285851015722436504990091769700046961598597653881880091984124095490608570586514032819445569285920252879563,
    410681073867410149151722821888102098609566282767494224576902,
    16777281,
    7529254169726633068360153346376267400960360446531536204676888302088,
    6184870351043,
    1855543316610,
    8303193957005082501445,
    409822066308450445580366561933643279264178054221621395846,
    16777281,
    321607436341378,
    1165276603224259,
    88167273205890,
    16777281,
    620163829718249946615646769005644411727088480191200133510,
    16777281,
    0,
    385035530145987,
    47416589947010,
    11490898251855886240861283053458706944455,
    2638077122399972073086040921756516634314208778619651331109579678815197685674521491789647124486970119647806753790133153162874834831608626049749913753319437885735253417368110572440476359810564099480909820253780775510380625514615926695696132690480204446502800160182855558748501913353337310987974257220556105192161787605343338587259662824014648733993405252208313117775976477240976620301485436704952302603211206873907040637409455747893431409934537384218749029580170448028450895327981512362201418976325634966017754272373621605515309442273204764160453454516388500497591872606984465875404895606627351298620378589454775595253568294222198282010850939561896635889292720022323248733392920539706338565829299674012465369103963418778724459462209893312672144856374982438623935165941864301537103420020597240892671218395777682047577531666864715624654269346995099270175186534327445161028528600940215317913164555493739065330953180730464438357773974042628514985288652080878305293381388189485479802437427779273233510181736475992367585055524281377548,
    16777281,
    2956173722814369227751893344234564096618549686908355584844169497055752,
    1168850016014531,
    320507924713602,
    92364771435061715269,
    410780565488115408539105830264268688366218431073871757702,
    16777281,
    89679101694082,
    385104249622723,
    3229949628546,
    16777281,
    0,
    16777281,
    46866834133252,
    1170636722409667,
    47485309423746,
    4569362513575701864481209480769378996679,
    6723069670769021706788671122068323555003980005449643622790,
    16777281,
    482188819892881684177994702757022940136458580601135191559030819195213494123827647097058020733918160496853831107759061125792178569563129380998530718624731786,
    9208560881859,
    48103784714370,
    237998477285344480104180982468500144885054571861126590356605989779414337674985837060361171606154085723374166769544517132923628018210217640873086524514888420116247968204567992590580503441319091988241955742453304337092068652248583141222827595584115083599720322274242577432127047280608811317357611363444447333822568137775346352621033182832036809053486893217411959465128888742276834346847979548598761592700733768342564191320504339543887696885254104109111980150989645,
    31998280480593066239865337013116335998447366708380619740628943238,
    16777281,
    321744875295746,
    1170705441886403] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch96 : Covers 96 96 :=
  covers_of_rows 96 [
    0,
    16778305,
    512851043442466529631019178142180955332546460996172022150,
    16777281,
    90788646726068634230147563579723093091016512942618962475101530043251566940098125634321037175039964854605386485613600032064446550796675997600207982566932279855554850785457444183467389538937139857619192020923064785691361272714213419557978987441004802185722969836710380374832785258755162710098162604136924011156076142690012677494253008068004597285614922704405378717420692999573636628187567940372069481940371495409084478707711245883686309964823476765428218332165719196925900463696350938229949873876846900523078969131334506056758093970256435674545983858039251503290098910384578746896734411960927540434287250728980716630871171982,
    10445511463107,
    2397416938541186,
    620892120480993318718492400315240419389502457567245836244507832671252198220522676677664830989034829643060914070493908667514933957492129602164991081709909436854496751768662649219880539985633935372239412304140338090551207825844532941552739019,
    903160254274845662900869943004095338320002997514177380742,
    16777281,
    1200862837469655132516017926867461199791599535150728586062288949768,
    1476369707962563,
    1034709580648578,
    318747723321609036101,
    137596293779842451908469929899442983036245200154372662657414,
    16777281,
    0,
    11063986753731,
    4879233847426,
    16777281,
    1324224957997194401499243036116618977584783459029436367667590,
    16777281,
    48790979481860,
    4979139111030979,
    322981825876098,
    614918995080150490059734577229672923288007,
    755351906513186556306856939501965924458765979984272064902,
    16777281,
    6565309155511551222576918850823809456881019051416881121545858199829620605413230208153065514049942561103912732823461651865073171267217115592985410090914442,
    1169056174444739,
    4741811671170,
    129290777020447334725,
    0,
    16777281,
    16777346,
    12988148879555,
    114526217811005546756,
    16777281,
    1052924513746701968693308313143164852308878124073105785222,
    16777281,
    325318288085252,
    385310408052931,
    1038214273962114,
    102060577287979605932125543208872900219130311,
    75010470398751892692027919089802404531463161666420672070022,
    16777281,
    368135340092582151656730110216573297354482979533031687740777143781295351344056085541694322014438114386677741622331375117975491835325971006558403690168930954,
    4984911547076803,
    0,
    10286521886595357520973314627399304843009974175213999163840632443002972379040913414010636079034538250312590393690970159441541859179683041979653476361536781905825337933962059216244258029641798990425386335667754901449306018548071765386182948858475584589182839366172666393286766038668660845443851391661941075663310162946388920993563035934593759571132768398298163006063303960922188731443544377891995017327908854210633394102501323426242730506487999491011269837015205521792793027405,
    5708986927390259909358783977473951658353410790452149220311430,
    16777281,
    16778242,
    388952540319939,
    4466950541442,
    16778305,
    615752764845762520221244315458635081750149453413370331526,
    16777281,
    4264549621785144179099528912815443912976182645535603809577219143532987783132076503853928125350769647022445836884779177050408996421463219291368376111640648631667689140187103009236279831748371049259752799245466242637352450873814061519041713361210623991472748960477312943683572609248192608739448923147441555938488175002939046203557989134104818120709083525585642667405266342454240970038942856153097363212725130798823394669323975294866240376672027645810658981410349604108777280010789505854669731302086029146786448121876823761447935048918365791323193178717796114247503855322563908402677915786116260441886889709861659534,
    1174416293630147,
    106309231841410,
    30704787309134036927637980086776700645505970398329758408027344422815446750897945516611570363257763466581181121276872618969300607044340335951651682910987534907044864407694216918605915736999156522006255017919890523378590200251933387,
    1275178844080704288424177251829140139557730731954442109318,
    16777281,
    0,
    4987797765099715,
    70987404021890,
    130216162565145239877,
    249550309644180688937011386235785725309378010764959587271046,
    16777281,
    16777346,
    389021259796675,
    6734693273730,
    16777281,
    274737305777761196179497009826216122968502182119212333433222,
    16777281,
    107958499283204,
    16424156270787,
    72499232510082,
    6456154836779816595740465608092651901383,
    0,
    16777281,
    8271789392388960120145875839535522490049129560213987060270915162632,
    17248789991619,
    1041718967275650,
    15563717246613201221,
    2867304800076235302738387583694651841114058719265839677830,
    16777281,
    16777346,
    390258210377923,
    6528551620738,
    16777281,
    2522556129863167940674536830255202738274307275279346897551750,
    16777281,
    125000946290948,
    1176271719502019] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch192 : Covers 192 96 :=
  covers_of_rows 192 [
    0,
    25409126354506270758506946262089995407815,
    2121322448499861634084025165891221987255807428729067569542,
    16777281,
    141053625146818065293724359717821533487585001612433277872834771362652947337803165469388107238213717136499504900359262081913461513309174780906688022069466945074617805283042644112759228884855278239738026081986515642417966065252408193083563891202020978429660072935643850658802889963236302404041528932805206626247003393843524049805599715339418451190106135607532593460188397091188697518254673807501283520100668624761205191450516104904974433204954503668817120909563707398714378945070618642237479852162445294698181476565981544465639124452917556345352234210682017643849863471173523663198342024199394186034717159097455426794693085087546631340323991217896517394338463904753691953804694603870202147387494931090172927043644798719370335287705097524796262915245488717399475228593679389313457531797768058802623891349044222977291327976656856171464334953767814698619931815897013271507719412103762513296446400850284635364470371582502953802622173047962062776270748432911174287876526116868112904661064028621440140794346293991448445556804996183210391266803243488820822799066593717268006494393242698592193854684310531667374787272460977846123503767177797782035215212591912680425413960801340832162589465983958918248231744815579574098743280685350228149543121561862251453251129227141522803163613249149407053727998013426885360411578098074149371265639400772633398726584895194635299849592816520763308874323800637717813723211932754719390057872039067055757865153899959376352309701475326005268057669494560416107067266672080904076545446455641067817724580246323982230553393322805562593485000544750030944870462638264640535430169601696623748084260867278154831433037424113058026427425072307959903354093842351885182491025583714258557209902057647875484991986327720470335613029471835523927483372301540802297991930094878279520102097551045382432895334828740748960933510902282587629352869552828831571018119469138128430475841978295642822139471770804118340819191175634159203659832876866140132523589710187417775188192706871141962603586554375346475500662499654967829122066524599319006484682552185846732530983098988193319168170513688461807456464951061027981168478213454599788956324261443649069499133471423347857626770086492211052766046140617593753857635379344864053004814548052560284252330712908058701932160034516662160601804965235589900137710908504696381605237148588612113304978170798054487271173245451179203653612372148722437870921807127922790778828742498790045471280008755730016550125070705295869328297315363361124846763534524548890787676115143416499513926193628224167177260162522593258924011644780969471488626546693846573396630503342137819392348577945767420555362307239335791914308033278375566614967316264346033584027086318502731036585528204295341700609871418571897114486201609988996739342437775448074412157989612667009279037078378007941188182163181473897383071213378351285425056791560552090710744617684471390535867644012889909465636361865628398418804740856921054981903399692925619975228542037454891961106107521301012375300144323760144028740818372981923391170907381787463259290468373735519451568278721561247989123189881408191640496615712128623531805322384371940708740274085341453270338908905362800215526202246036104209635829496532378512715515689859319257376530758116717065138915931406891482166203119357479136856438974064345326374327892267931151213990120711512096646981538481808109575209114512456921559395545438839144807553549789477219379040432342052741051789731289578404095602497325958172611176301964910251313736429114453434108725746499227762885685869154989171383484451969549314889517652392251712436321579631086554205800303822441694984714431178685796586218828374279317611172188477722489264395726078525163089059121542903679944026013573586835241506063719433868714123888260700265218167908501190068929317061242128991548124090197212090804850961802574358375153888128359230222998655110616393733147809719695060567788041825289618863737390963715277944045093118713772504013257145479200026415949939648195113516779774626910016585690651564395461842552059008488452599832770600958710702737395802884500020090428295678184182511180273574617735611468299681814351753156848113997498102276826338230349625989043285037418600350345240200231810903926176677728007210680788302494441176317010390132310769206950167422213009578572477512397345966907736064248794057959653473233534287083000102795307913422539073123596715347382863694812198855223182380856946279914910496750597171254147074131868815729316203391264109444118151463901015563604152999246517253888177469369433915760448607974636113903173308023404869275335161668376167257270557892106638856513685855731891514818014811280955319274921691846269805610375258605692642851932619590167547176003835007501205926546995318738919777525011315698608035753300824059676929321114121962107341320039500014854394392523641647707423066516731369178733140471201470189804451206019946257654989663445585192868044647409147168593597377233920502417524286341549911239302106788972167901282551501240862949663045623762988592451751946361523249594045922053685871230123210349379084044984796941516152534651790164971478731180140385477110950420826035304666866576442914786368171037646821870624212155627634452063353979992613766095417593033732786400395579800397882733115007199602852993631798841415069322430814763612417276750283259471157360211108607626080381888293024796109694674568383778443044178049069954768224323227874680121848840931606505739092377204342749711349407824251588910437335030795773409558549896822218815265565876320136616949460674640983530252166143278585823473790402915138405828328893870525705001264863291560366312303742289036860723508120437129811889824703101345675668392488310286400399431209802870538947838181151541798617742279831873500594108809759054245776507729072975825254500296726411724871892559680242235618375791987167798623926736367537543923044246678504037403616219448175847348321747246167861808281248230633436692437229616842298212405331585023822953196368587094664107247869067336775705079219595164660249835237343954836958669179956835342602138646228374383982201736602562033527802659752902230106410225833242030637812086456745143765292236022591729999161623903835112423515025791326631502110075395950597661913873725836365907614622473663506757672170044001815148118229214693682205758150125923653973238108460804519404957551008461893227295732651685330677292225535428482985914651329818667644433275376310746808646159617551085998389704902000656518788097309678452803419089080320805178227477682147136806919021993684850992925181551463917443157778394333030295036135265402595610353044153603569834106726679839369676295198607103117672710679889133141525679293706889309426675013644868476763246339046321399996149993116929335303018114577465697975978834629753518558441490184482085714248513031592427056157769188792976425969686445996974787527411232891239637207686683083968301284412440379595395585384033829141030375536527285479582213777196789198570602869491281129263688553792327575385437664279901594340533827077803303812512433595565110848794903622800732812219478642013321652176101666193150458602712876102867154873445661991315545516975658875082037614344174622490825531218566788645725482111602426285912385581780662829798336264900208911312902157717417129957281882379488950711923952574916679919803207463617049558254121306855944372546079167879573403156790376811615345549347640645707106276620749351884958889103253862005506991509044862073569603700020043998584421585070796981436205758341534338785862110339473326303582763575065128903884190769813156008973257791821401138119194529217006313412909395980368450218345337091794849740984057371493880777823682663413397928829330396453562295162477201572652331288825993507958917508945551665043227135315019801242269495036902654364386727108138166230544718826635300699386046914167321847364200225345168596923187624276635864218723180276069999474505917330896169885456237683837832249175051959828955682351676580319102901494485338357738645696993224655859407948484917355905717990624059623754552512047087242173738990445168692252947893658683669341262760768998674770572378608905381347341777165123406759995772321375227166136477570288620635613702588444687098800041900602933410054953798552586510894707783853915204513259713093023467478088493740075766799073638066532779058219712588289442413309713876974879568889726287450067606560221589981127664475685327038662454440385560140879412470406469020407563479646059648454575342981247464771192090717107657251476176960589343891472664737946475586683823563413085593281365377670612715832717772470928324635047706336870922633891015853971652451080899893590299753381445976918536793123358576160493219645555356798243959915981893096676622031478854302476153464109760387744893989519266693697112761350761463698518766490746402061180006492770269695363755587289607038318538772790967652884131156987831328605807627697613342634773020444583890432382501005090073867067304475799155385481767190996824085900552057259626319154579696260974225708440366893004412069861049595459648220256824209490959443819296930747913440447186331736790799938545180046402301171967912312495198664782119547754413629192472542805054423915923861678511142033599073250137809544548587531717062854011463649014903556155058796845198498890319199547929829034297218812185175736411261802721211019281799475801976874375921571832450748097055563028759636001279107154612361270106554113365604107232235179782141661912526361797132992504518240987422010774979895070584356611200416141413805889461548152339310382488430018537686401945787342380049670288824123881061426118589337922151882304874579241553052381516090384430496519788430343298268766964206381271768550456173271380744758755376534630129600880517518312478361773258206863578809196550501609797431496868160466533416506129854396069586415085496022050538188125753211246322999632026405313821884263485492369592496070934395404391296748861968505416058430243371431752557167103931467773587983671352262666890004423766974836938218185073118411572181028766559143106325636371858865663041719431503545044053087493371942221243808025348485508880861300730645867024635602307513079383062212988567827078853126599396780671991513774174631637481741441312820456739679630284028919562157640989789562187294761607836708987599880221360066106444884317146695789489338816301443344052594553781879344612937358037382388744891250355085794521208761824991905748089744023157962813290048255082287182587235135603679215735070110363367453811487815762788052478957769616658504740327087218174377458445870568385600716755853481958394157497861438702480281280867973209297616260481858292087464714558204855040311569703268173091994864632950976896379023786607914530684795237380409041068201653053946331595519917993224880522323726609077714829445600312029410957571730236270249554669013095312834901962252890166610587187001169577000637486124539080275061540900019804435381678851698690747166292635460059176097360630759251745103570626744587847312849135168373325290983579370653803478583475775711875762168327542034993846896723515496813744638034779419948888164273708345764558903590516120095992928205184726470119023054181811386366087291797779534327718647377401009598784572537959698109526071507658375472933057877153727399188084681033257311400864748529410650882727650083353676734585089338358077308348475751223604463646238506345906108106311047453262455719503157410863103928032751089610872612164142432440371039345119083967413016792789135976564974233191135016017456843280049073352014247208712888934261562936490226951627062900186876339380981271433540193122363151538404599930241283301191718407182571256296111799445036172883685984888884520768715630596358476307030390477313696342456072689644159815490774248771925971409847466844650374017229819169817558707891368268090990993985341043004881767674770292855160493201144192065736117925970673364429945517947871119747080472003178141339587243036242066061649947232892142797467833771034391914720002697309528102818452119739180869710585754826639590562069205294842439517015264157465285815805635154454370076,
    385447847006403,
    1040069699833986,
    3972087852202676718404530600006092104765299288946356245476278885670572946940738646241187534950265319490708586859272747016613797872609981048998027579719103423985514866261930242938266918946521362752666800900478248714423537983264109789067274136302230836644593935770452483819002097504016387252025328115947481559275478561447448124049723380409921725425971083615232678224702052070922916882049881720602898159215347877632427097742465209466093630496153373500097490053210957,
    821361244227538827395634304518530248129513058758309628117382,
    16777281,
    16778242,
    18898057433283,
    4626951775981698,
    16778305,
    1636739905711783952953094153270577766759443028600510513542,
    16777281,
    0,
    19585268977859,
    324356215410818,
    564112263485318082275324150841855535010547729403532272549148256160062996592015717701868367480862344887609704213707380331298265747015204905880295317394940312655581581216915648699446963874021736984853520996364863992477377227,
    367269187982033944053550108510720199978046230623061031289222,
    16777281,
    3649053771414364110032371728460133235944352975965938073771404464648,
    389158698750147,
    6184971014274,
    18864331100304449861,
    1862185964347660396102898579243697469443198748265684173190,
    16777281,
    16777346,
    19722691154115,
    9002452783234,
    16777281,
    0,
    16777281,
    87342656262404,
    1174622452060355,
    1038420432392322,
    146904855080864035848147152471270264689095,
    75012644731959246262032429511616472282286298856320026050950,
    16777281,
    2028358201162757854753216711518702962805899606547108760573727248904,
    4993707640099011,
    8865030606978,
    116743188600999387461,
    502082445255559287705190851534288465758338188425739999674758,
    16777281,
    16777346,
    1176409158455491,
    0,
    16777281,
    92225499809676767547955190488157404836598126495901037920646,
    16777281,
    88167289983236,
    22265328570563,
    324424934887554,
    189965348827532345999373071348344511549895,
    2195844360975379175497244774132974174730747345063374782854,
    16777281,
    4047199668555399783752951364473954335300069813507094294423613992379163891390246895816760257420447669465651773433427244788751773566947015064087505523528330,
    4993776359575747,
    147128634577026,
    14648355853541700599641292245851792337987480146660077190785977395747740791728742957702722944222818172358755384184348201847150347795548228966163569728321446751474829223056449813110198360926123465459553612596858600828922181763531763554776155569972512147962679574208726863482918969380990377532318466183321256661547276719850049293211873427771411887756426179162127014828996109995963243274746615694407380347172528680087759843323235743334572793681328448333,
    591776016245909434005221268773636405561861232906263888262,
    16777281,
    0,
    390464368808131,
    8590169477250,
    16778305,
    259522909303864260591959252968148802215222617593820445780185330267260973748420167887807988415325670054605421024113874698954642730146927357902235272525205368520184602339258261139933849346769419359913611378531955821450084667033713870962472960646609608117710125971057230019601247650966106684367384635717367650619728785881094655960644719211992920148524372419488691451518651578171982790541471514804471559860376582289324215369140976651480317090125602738862069730386716641401115475602002036190353787476953055361603953730568697564078894166284715790756442010005029015321770502759669039458546987459009604072792937953981826314073996150010427717984382611041824936114708330925416792553394996677195776985381955043057822580348864394260587672849075038006047194036480560540798505297130892865615071000428954645442194192478733318309461885296952259613261515515268414840047778741725999559828921867626472415280061342759442458893303876323493277521366600955815568260523892949296088818873585719291927064271138242645688895523119185650732212665512270226188,
    16777281,
    403101747716830890644293497615905796995562574306565312396056789319628901496827706352001237808223094777495126489210708473185227909877474138784759994703913254948695812363790842679375685147839847404011723806531785099892246562975309943032866930875076138884480427744145906643382828686315409605152282059568012835170909152540577984947577164977734553478354050806894213540970084237478643027203391741223070989241477067654566616064897615056488548776905115050698320136355314058660027495501266487848554852278113529698182486649800671261540278009841112885502602919003213977131395194556905675084593086606490267654357186884197092221838,
    4985255144460483,
    327929628201090,
    46857504811842753580162605648730041915369741399972014549587389448750392055431822868674450093417183962143764948993153594108334012124170602371952958126267193431525435265907452788143113642905568678533662359817483120129963691467467,
    1363064855425841771278354719617504970056265525222296289670,
    16777281,
    19829564869818127824794064220126715669599198716860027861465458315784,
    392869550493891,
    102667116351618,
    270036613898862338373,
    0,
    16777281,
    16777346,
    4996662577598659,
    116342308999298,
    16777281,
    1241401147825784363762372047508672786755931965054471143814,
    16777281,
    460558251856132,
    24670543810755,
    4635541710573698,
    8973254381111925977872109796075665117639,
    56307520998927962578806723498018714775481174857576873816260998,
    16777281,
    976251930398962612235323774384261844967708425921136261505629590024,
    8446243005010115] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch288 : Covers 288 96 :=
  covers_of_rows 288 [
    0,
    198539123316240687429,
    75428514281097081941438593889107695657201828403921958240646,
    16777281,
    16777346,
    26732128112835,
    11476387500162,
    16777281,
    3695603145760059158582121133255268330216236985151536529798,
    16777281,
    327998347677956,
    1181769277640899,
    118266454347906,
    1773997343991701801324958802577251652039,
    1356784390324221948604933654693076636743303120526166229382,
    16777281,
    0,
    27762920263875,
    1047079086461058,
    478947583163098533289641519362662165472548394128900444550507778122428929723191711194037055340437829151747111592782210096068754832069751661921296113317925257177371254313371135448948671574009320287773278709545691399352333749179566509495710152118344301855380331042700509861490463617582493590603552994714668869425618092421147478283374070767790574136210182337353820432986126746198469345873559829743486281836735952058549220978430991723793982235638735693,
    2128752672114306395727331960073258225265514630396329217291601590894405601265977839788345923770668696916235265694961636228827094321974661850658059200335029369282410261459289407972821719715784177783942403409173948062961942711260954012890727694135553482387467551295911920312247984027168829406013347408962343491075030809049796851731065252889665093512389140437671034900062941047810485202591517882799666689546758788720590853654706100922942471791550951794880683219015316978581027425720902000087628896331355987238315110166387200366599011576273662383668882515006386767999625514549387048859027640792542252210182461972887569057779599467424285320285563804815467099641983150137062611455953834019007697676507614858452314289496088773572407258679880822858018908069813787083544105717105904768638227020187205983700231875405037255494695212656418657823026549782273355736468098870483617863691355869642342655613666108105155692858698876498065294248156841925987028204209220504076101668175921071973757990448708103885587786043371808502476503805731240912872204,
    16777281,
    16778242,
    27481263585628355,
    11270245847170,
    16778305,
    1486956712775352380069190159219775377696907851520588939654,
    16777281,
    730288325704234465146718149583116378596699865241011552042103391498818713898843328053495463959928923711158291269005579076031191742223148050603128388023155206791169505635671768137584764031954898243571805624856378128241444920140446102528712384182033176075078288691704079192135066343626053494257975484132873891267511041484310942401653221453275422633003752045688960443946945561334118882047845277778275364258338607090758637037798732687233084528998614418660697795878148001938299436046482207740036729836579177923536073943009411759557171949133577286446338768321662936060010776595000420886699132017129855842594731255691916236612494,
    394175220551875,
    119228527022210,
    92387960012657167520611465670134549004862319326782826468146344364116585993347798885829625799563414037903945287156294348127687582834600225116716678834502097461718549832080941543135800355257538817579071115573532968322754273995,
    0,
    16777281,
    3399975640494557420913088109875743873311347931643048851272043106824,
    27419339657411,
    518945206215286726916,
    98111030170998546757,
    2914316066519061510243798584624003498003660753909464465798,
    16777281,
    16777346,
    4993982518005955,
    326898836050050,
    16777281,
    1732574244792117647218123591859967947137124131667898575913350,
    16777281,
    134965303972100,
    1174828610490563,
    0,
    10053717036335940299697203365398771239244231,
    1209337406486014567556518745492420339193139734249203597702,
    16777281,
    11214223491699234019296235873035033208153373291879563105364544098824,
    29824504565955,
    16777346,
    244393016121930817861,
    3824123774206792926469363385598045282747731034891410768262,
    16777281,
    16777346,
    4996868736028867,
    16777346,
    16777281,
    1822896918631771988085760273777682846963245478352219308422,
    16777281,
    0,
    19494067389862083,
    16777346,
    29579973002639215685321501219071853613511,
    1127656045489726985730638449121268262900117306624631984128390,
    16777281,
    68023555811039638208387919370510188023777385522113133238977915922587797922716990774078126151866749885497434492222098969163834939594677767278579754192687754,
    389433576657091,
    16777346,
    10056258049221012611374547504617253908029213170403887622221305733072146666707072805639821911081365490634860768447428224454663479997751249767559021827411006201463284439655347122933196677217338160175727269316011237973190141180913609928761107113079648168096639212752192375380970723365126929471943333485420979508323440764764560441059291806554962637979165529447839017359541814726175749707366407048448801972387995139304278036442483066291046832848624657229,
    1655742134069420747118555999766592404731624927421953769862,
    16777281,
    16778242,
    30855296716995,
    16777346,
    16778305,
    0,
    16777281,
    1585270614558608656071652245422730024365756390241381603907590642066754072366212849238807858777597591249574853407520197197936104071364271626099161358864126559179366422046291538554155626459846464723424910705710425643970140749681664089242098438885139295692319984270924373709588313118449645207313358779877806507628677755466447828479718820344913921513744538347992899242780905732722513545885906355248138360263185854292153884603753563536418378721128597096890446831075295016106432423103220755187537449915936503472677799458155245827435878837139712742291023607175038689577091079923424450819110377318610347476368300435459859342,
    5002572452597955,
    143848317844182802692,
    12145707140224622579075058321405884217333910607608921760608953943792871064518423363788941138843384602075196179055213868748063894739849323897174827906662617035888885196176413030335808894113070112817612406158120865336681917026119312075,
    149603212709733055575080684191758601265882648745887750193542,
    16777281,
    7287079036580469368485988791086133427530656417989985178445376688648,
    96551183585475,
    16777346,
    117607359385576677701,
    5881900578444536807567648292062685142595796988481174063055238,
    16777281,
    16777346,
    8453252391637187] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch384 : Covers 384 96 :=
  covers_of_rows 384 [
    0,
    16777281,
    16992753473761861742462631959863563698217102859242750116230,
    16777281,
    4644131645165828,
    393144428400835,
    16777346,
    4560521642384575989638340125616580614705607,
    3198264058869840884205574849123047237773662759885136232838,
    16777281,
    637934973277250273814371708508031405043028834508075779489020285448,
    34016409424067,
    16777346,
    450833592696029847877,
    1612077089931714918059702888549098290480235795840143229318,
    16777281,
    0,
    19498671594803395,
    16777346,
    16777281,
    250611175678281555573438444184310119628197508915406858912134,
    16777281,
    170493306999044,
    394381378982083,
    16777346,
    329492880774116294003505460619346203079,
    612748583279826679193283717296370824335638390092936247280006,
    16777281,
    35492930377601535416008996990248529871492193208691558921832072959535330937240801365456710323457362387239115679987942979169517080749443654261540062446572170,
    8456688365473987,
    16777346,
    71832671637591801560960203954856762670258278494015823078909320731874620725604905736814501591003515128817106101829707948265740363799894451757358565053758837133747003024679381485217582782180597808239325392984024427345410970445364401504109494811251562968373616080302475890111472977069720724727943894611775562377379135849954441574996547744133531346437917653958210858899918898505488551978583296572156316851773435756306525209167677459768077349661418317,
    0,
    16777281,
    16778242,
    35803149373635,
    16777346,
    16778305,
    2542596387619642803143006828839259192871891905079479927174,
    16777281,
    3753034254272118029129173022642780380878739174140647258687179481742580903140337416325694538720032742686462260273731106784006169239324547433290335961587479306848516907919297351953439758268894580405625970007904552354173898753725315833160560975047143323089836919808951172826423622359843814543998789998717297610700579171393305353668821208493861964970641434048864301829195557665407914616477220802847310750289701876018202820522550382082773234055452424364844544937791345541601078115530599010887587436991054829522468696147424767029827315425441494879323146218611241302061687252955504354883023520428174150422766695218044134024078,
    396786560667843,
    16777346,
    754790627871416616761862351186835768173730190575042436033732582208606366799850438523897820451805400767875289343605400362204385948685995542900023398461587518433406629096563116511762554202589539201562163979197122308989352269174837442717942900974283,
    4836691584519693926411532304656708802093205210533840409362822,
    16777281,
    2631504040156786124317040071127776532715650570619766539398389337985544,
    1185548848861379,
    0,
    649632694161345880389,
    2855719974051057512584642056017284012820547918022433603974,
    16777281,
    16777346,
    8456757084950723,
    16777346,
    16777281,
    409091055076582370710255206034873917552810791858565225152902,
    16777281,
    173998000312580,
    27506827230974147,
    16777346,
    2693809960365578999502622028190911058375,
    2920978612728570730138438454869599739234911872937864757638,
    16777281,
    0,
    39514001117379,
    16777346,
    180769164589696819525,
    882355669810546405166285410334165918109884896474100665173419979069643794476330964002697994631104402734727750544149910400622336766926195307455254179615265001668437437752495385334668040093812170208029557795869019432041489197497789079420746592621104814465000362456984022817442185727551009234687918907966373058414202310940273581235458402942898428684088468528497217594966297883476170859709881713294678383805404303669666509677479276031369724252927752470534439021809770380929705670097518901410243491906261259442199254019011962018432382265827061636690991805975230762696846571927432884604302246644689848094430199907294966736259951626946010195057909602006305520439650908513590651545458790399617800603229463674794673976498820713223922062506496877258674974510107806443755059878506786153594444072363328241036731936636574680554926326548568432142535013184490454004823876869043813240096492865336260601796865210987951721181411173622072842190571348366152968432537711010972872832581080759946343482762515823727560591178769059287941175129764520716,
    16777281,
    16777346,
    396855280144579,
    16777346,
    16777281,
    1010455977910628756036282796536759144432912807714285977990,
    16777281,
    191658922610948,
    1187335555256515,
    16777346,
    3953212646857164900051749929662613049799,
    0,
    16777281,
    5321902522197940245580458208585595432485598156375867934724118262044079763813939369451916253359309354469643282024952895748335840715763950593791698539729546,
    40750951698627,
    16777346,
    2991217629464776137957595866717411573338031617254303404875577784985900533278780568258848956747564967694390079972440777908044938645652001303641247154275746090318109759343712473206568612083769352059600593819758765757596689490128541488940815535752557098422469225958194600422519447492630394443829262223307605315178223120405834343745626316585638529005488398882355246792656763772480249681744198347433695623027988367571097706518496878127292514075648845,
    445864622206874441188265607320788601527946025138664859795846,
    16777281,
    16778242,
    40407371092163,
    16777346,
    16778305,
    2097909521532742959362660121757976618549298666124984035869062,
    16777281,
    520807631362216224354064810405201727411170145096789644764073931195068531997676108607939811499546863479968836139409629992005557295054844960349249769728705811033199878498594451402395603207000664278705785920682051485060642402451832723123798986052800871150541134421005112341563903119506197355464926526565926209602594529645152914420165594944929036564000497305543661502183218286358535655550822793577850807541241317063452438639073527273582989020941887969802826514831575024187619653894860285010315163150013626049630390171338600117610003008834991840140480363821832470167673162352944977370389413119894396907279784785700250510,
    1176821475315907] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch480 : Covers 480 96 :=
  covers_of_rows 480 [
    0,
    663159786151768712986462639168292410371838360198162908867412418017385809691024573097259942850003332687534910443900126852301862183865566185081165813063511852475800611091138324237342367069505053042415861198971531298680018273690315,
    1259330845653983065119232095579617675049898620321668301190,
    16777281,
    19689179970301509942321840479551309056489962610765825707123156871899288072,
    398092230725827,
    16777346,
    161012705904463716677,
    6628853669491491206087055219675678531064932690558187504006,
    16777281,
    16777346,
    1187404274733251,
    16777346,
    16777281,
    5364984637115424490294222859366905464287983305007063662982,
    16777281,
    0,
    8456894523904195,
    16777346,
    2886511780627523566303904669499551404487,
    224192348557863834907877668762503995122105141286168627806598,
    16777281,
    980242592474160380695574973226412225775072859523839284737394905608,
    1182181594501315,
    16777346,
    11152580801642828407109,
    303322583438909818357732198730789133897901636885174426829190,
    16777281,
    16777346,
    44324381266115,
    16777346,
    16777281,
    0,
    16777281,
    177502693626116,
    43224852861123,
    632248488163111084292,
    8884466191462106783234802938760218563015,
    2253115525510888733184028267355627708572341428025529762182,
    16777281,
    19954543862028816438944245309588664108518963663152412532821475485123789585118312186828906422636744274889303100028169646257927876692205229749782061294637706,
    437331068719299,
    16777346,
    176711050064889514149797185517570400207643703359345234200246219090312182516612817793906862768220104833221246077967591768966268190689503970723049079940986997326444577357105319254077933376823722087017423202109424617062239150611647699011014201660523045137321111411967886625632041384724450027912029859809808847936486856894413140273591169054679553218288607566980434681022795923800110015989022267971281964675157922579250505640767284458632196626771094379582647621944320845,
    1134333381736547827467008880919387970960558130054857926672774,
    16777281,
    16778242,
    396992719098051,
    0,
    16778305,
    1944520913546097398393631925485071245608295960045781321286022,
    16777281,
    327683953819008841559098356315946238236988638130386606765823077164578015066048063549172133293485990101598429791649075725855562363921940202688137042657122192270131158660713326103141507576396622805953612811777603201285200934644027831893951944540016065548157404817588258456242266582953310210298522156074635064248154805498588012518729916584484000967296575459517145857901470616565807870025252486369923693474905571669642474059999822897056996930866659929472263727259189816799807902462661126813895912495123921034554626869527487088261265170529165750055175474267807940756745829765983234794672994351265976537436701997100490351502,
    19507948724162755,
    16777346,
    322223475594294389089798081904953824115344179994460848945598776293191534536533851913715780710623739819653962051669882826987245703510431252398501748064096711865452668687596283698138646136671311531433804298447732053569893876201214189110688955661316509283771083,
    2105666689189463893335543894210190476830887897526052094342,
    16777281,
    2029983107043998707502066696123496611743183893981125826101739819528,
    1185755007291587,
    16777346,
    27230051150914920773,
    2663313456490262088859014858515648024327770226776038474118,
    16777281,
    0,
    44461803442371,
    16777346,
    16777281,
    1327903509492339416747766973633678142098664597967401981608326,
    16777281,
    197843675517188,
    1182250313978051,
    16777346,
    603451561256274754716504710454335001031,
    11317928493514283961077004847205180608416511168191360172422,
    16777281,
    550284661420613622463153921785493506488361521628487271332475469580931731976,
    8463766471577795,
    16777346,
    8408284238318632182085,
    0,
    16777281,
    16777346,
    27527168196088003,
    16777346,
    16777281,
    4152967789598132131829443731684041353903652203186180096390,
    16777281,
    564187256328452,
    19512484209627331,
    16777346,
    11483490246648045892723957577788495516103,
    99139358199968222590854653815194152577023898434568623140929926,
    16777281,
    433204963889327313448736406706393451567187815035137528589260071869864660475554621870193391688070516647149347403242733073264548025710480764765738894335496842,
    5011505984573635] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch576 : Covers 576 96 :=
  covers_of_rows 576 [
    0,
    238163728505873878565743303880492599076571580048073735142813237780660879360201329317131294194862533419905788461263664575413891517127628145600500356560518928155658865867800932086520202122482942416032266342455090216302034770290024781263100586166196179234187503520659559845029700959380342212175758880618198138869029277913027453435595277228659490327119873426472460994555629756480125340503454120267245581773770704555942122300742413586678102107455413857033912924218189,
    150103985339207722579430958097832111018478228784228484546950,
    16777281,
    1868758672944807421669218273805921020585237283390750320431045500750804471570316905586784426732978317420079491185573665966948453434955011215021290701883002041129533757491210384241350851199676282046155794779291100277658468629257769261228450864198111811594414733431372140186654739167107582572590326619613887334703834283948074191545711991389765971823936648525774359932218299251508029459037382016985284672240222559585118727191445494773437509513858824196972735622743474759794302452064272348363426294899882309190860082012248450666851735650642096182994376348196577750609561973413209409432208213843064851052687073039657271220298253064437384645447089822890229778514775429974148742294606282249188175405734487799454588986810531854772448617510215619353298495118649436178016246694308011516155722221808103139383371019618473376598825383897504577350737353156271552840591066150580354220965844091122787356592069928242782724446960506949994579241531321989497366481756236358760604401628252583429691487736548774405974835898105305203347309002912611569212439955871839996605996199749077861078131840975612185334742027562669072,
    48241391440067,
    16777346,
    16778305,
    2403689271981004390288124119236685262480236507336229814662,
    16777281,
    521312857466610063721461452792781686048816648537800825250375653623517745287368228700560111230688590794132319095567552527114543557833092081059779604767867877954407347736875900955437351100887345421884523014396390123536301833484934101922877985889465484261712641391307950535596922514655998559179871855743714742656287271385139845396617083741395494174865204330421886155071984713866873670203351676574995731694979396547526874724082584076074029836571507267188129786437284041144600411889463179505726011235459544419260574932039685540373843037072482506333529082980784192639795279855877609429339517433583448061084204645109523342,
    27527236915564739,
    16777346,
    441789888453467029746923274477922311330232577581018392894830523905640120736306747853849920717419887440258433714771838311942828139521942803271837235453671301130138634807999192517507142629409693077306049879645312711753018926093310824561134816036708025408015734719767243,
    139096913551687335747736021102987721933747690321736487698822,
    16777281,
    0,
    50440448250051,
    16777346,
    19205225609508692293,
    1605681632330113557165874678573785273688086448645371383021958,
    16777281,
    16777346,
    4997281052889283,
    16777346,
    16777281,
    4784490217554127815875974601606669417223067002154854154630,
    16777281,
    42163138035629076378928856375956986983672878302404037063026836174248572080662657918576290477523276676066780453931632260419081286784358172654271114450552856241183685094285826598777942151516510478995931395256785645511061799068404272116786163707711883981216025250925741640603517113351632390755328678904484011546861111671247667815384133726808751555827100704691402449292864146927028768346497259544640373553876172957648320186304605956123613487233986914523909521864367167839579246527689367010357278677873755514881462363588550804842473178337705710803321417843895389531279049067936541817013051101676565042276364727478743590036366,
    51883557261507,
    16777346,
    2146851422905274424207900048742200202491875783,
    0,
    16777281,
    4502397404900763578956028213876072441308925172034428981215718576648,
    5014392202596547,
    16777346,
    17870391967653830981,
    2552071612550139095501846253952434718228364420218475282822,
    16777281,
    16777346,
    400703570841795,
    16777346,
    16777281,
    1096450791315794876346609452739519458795314287532253552607622,
    16777281,
    258248145899780,
    1191115126476995,
    0,
    1977710779647153009816895527074596732817863,
    10550805932764495527007214088428890186186540871474355405190,
    16777281,
    172960800043575468778318981603390691453558950969343594838459090373911436135245444391724526375872000013633654319798401566365241979508296748212595088647344778,
    532438858076355,
    16777346,
    735095389258210579509087073034569659677984923913554591302130588068588558605274103336044358183509914672840424398949949744140698304197183034182049800456164394584963751244190348300380389064614968178751616207069036603051247872977201899353714099611985059216814703507834438797003949712624800181814853284620503524218893050772137205322030530889151973629366800016243444825395136717101981641713607430497948295314961178665955773245281240032782240827067684549711587845949845504329491277,
    6450362217930149930959978848676743905746961189215720735110,
    16777281,
    16778242,
    49596359698813123,
    16777346,
    16778305,
    1937247481527041969133865885592588971482162219304426806477190,
    16777281,
    0,
    54769775284419,
    16777346,
    11394762353526217100707666583631200410907047500952277588892521720541332101529376619469326034460134285469724041165970082798959548692294493280012034728885100626660325573283198029017448640358614908480171002935048307361499594903352197492076831435,
    1110941596305402278003652882053214496058712027520259338268944379983415121029790730672464030208446962335901766297359102480103071766924695901954312687620379033724249152669048262061766142506945677409096276027120964884438688993647026960370788881304332270250794004276423614571488722819532367230419099039629549472084028885899937086119835463412156619829673575918102660317952274054011527085621106006723963342247655358317771322389717994111730233776741191286583420078268219112123188843629135692674028617349896825416740006895248594041207625743986078931359925606824035838760422761090356182400353673967309387496133729271236182962452836899925553813798564810981887894485386178664508195710529539264551401838570163091064060483596525218651290561705834508305391879860928810166737603368119545606055737823983859839067671619995871642317927421194754323059148994829649374970416560127091593905282724977431790211800803698713728613405109483740319875319173308454612797866199601404808299347280625908314704267687574456236067910371991357733852031666873100,
    16777281,
    6232184546563308717843999096601041558645319907186216114488610951688,
    5011643423527107,
    16777346,
    181981891349236949317,
    448600562559800335603152459574811247075516412802947828711814,
    16777281,
    16777346,
    445165089067203,
    16777346,
    16777281,
    0,
    16777281,
    12539518754230532,
    1192901832872131,
    16777346,
    25457151840667396324803716456341108183495,
    4239721308368522857879905561858242976371963559008370983302,
    16777281,
    8300108943441267079501518897235734567121605182436709552151972581896,
    56212884295875,
    16777346,
    13463834442087415161157,
    2097934901269915101620745720613681897488268434733408544915846,
    16777281,
    16777346,
    49571826845618371] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch672 : Covers 672 96 :=
  covers_of_rows 672 [
    0,
    16777281,
    1333638272528165083981003210544748029527763918184993816966,
    16777281,
    4644543962026244,
    49590312384860355,
    16777346,
    2566435839869406879195993975808420692906439,
    5385476410214563397430141161083266022119861446426916787618182,
    16777281,
    34864601403262224912162540333331666565075071280000600302290621880437582064530720519435973643727367075456306948718503282670328960616178197663767871562535562,
    49608660485148867,
    16777346,
    23093454250148850771459024818389967530331035860843441834178035001425526253696397764317714410628045033184413963526335983992481723421909209596589988565096680229583197487505855364061912743301914125762760059857259471640904087262975601934459781303457993354824607418215041589397189953978720875689108716611734899636131476025692548694296884980845769634302652520668544043182008354719969590971534668303700516562865283965529787882639479839924965224899779208013,
    2229782761063161251458967089440599487201507241336191877510,
    16777281,
    0,
    446470759125187,
    16777346,
    16778305,
    881909870189443948067339857512534667361320086003941033564696230166840093938140254575692046633203074690879441186991464743501879445508345786526943298284981459958026241838849424549937276086628062181768546107721295453694456256793206711796813354389315538225696524693722094802917308324744316975813007670906085309447846765624137068927653778419032879833510748867018715947718127273633108202746604048860001370866337356961359736447789052901131804061549227098272636445886845071239202170675872039876953015292548364848095684263202334525598015714325875572369238262001967132272608151109248784854433298630734527153177292593669978712342128073501032474399125027745666829261123670887514628587836394535598243157662897968199296577341501198214402331881702626703339387390908196469548261970771411731685138198306975813283770338391113193744618157464354004193490896162296856800388499195562463489997221606961033849474366324081032434149897998342561287710914806816951596051960547860974735203990155461932310542644544017233876161423492455371589046005626561292,
    16777281,
    94594428261476182356492911793212464393137100119436730613503180981506828917226847755391366198518617747298642157529550636101071687311157940524575121181934763083544576437597951600652436846159241629639007315083866692030451633839515693382978581588962727083984626168607540368603972439492324015529377267569716465175030339121367692906840377986886868863777387337494124166478498395546826746738227619471117113615201542156000534699376157310112384599183382666267211530595690040554180242410782391049283833468793736949064071349662957762619412946552008982135500889522661435859645775530019749177176229625370013490489920468571358815118,
    1192970552348867,
    16777346,
    1284213874732097394032032848161859277335896507147649040102576369626467973402106403393164762810428419394705064545095638397725052331196114839580271522446250297204114402860161073153156749714300790424148842306009908750452185735209738980385403055497931,
    1736814638413964459226779905988399774384396837174240117126,
    16777281,
    656177633616961182115761215708488313941613497680467396256107156603752167905969200594238840149310233021444641248887766320264016332610941693294956168943512798013239363730080684734304595564153043531750375949254112190084260714348145467618780210807072361145462271408005518925228028037948930104221964392430673108208316347881578663258061345886117865419568341870099546973163551203847657005749192317931878103327335130749651222652624944854371816358928685795763542645421576450373902320796123100738058698124019837361459159529379445707832471317004784686664277725181006453822270510403366339715435680980385782636705267891335100127805153832356488719406482580683250305971161560762504542504618908283273636413698561818571046547619583948420580870897250832793618791526323185164303451696907987526885664567261457441313775884614977300566470359626956204591312271803144152846310945616447176544406722113521876710522247684672950456984274711188384298396650846111717227251850551188121307881583474440632315369863028135124044841440093074570129087263838781547791531583284166248918261526227477588131035940618041741091159269908545462265307487901835619227801442662097009757651688141139720805499227227332134562699157136455833207516422016542606905723873129286915983316910387637833196838949638247007047193734024875240455067759086515902436758911030755106963016116700429902112173470412816760875769804969171734520027050252410234838201742351591536104054849801483020811070060689772071793858570604798977246638226031123592865173985453352742169070104213047728038252149963301740530590343307974078046484360095287179104762099283969571802622004933353405224679130210956855694690257730769418640083971708412293984747293271945495052996510605750930062152067360999514553838504151787873112594249692047088401849177007377570000868212188160531034233563158724908423044783658059087115479542630251674287673804824952902506214386217521935699547300713609150548293972704644667280623421306481565301429379023758712947664057127157130642483116216153298170757944832991877431027798437073664010588614830622239757379345640590216270817856628959127669202468223419632376273268353619874785162660361878362086037647278359269202235392712585368763772390059872132294758759997180692167381817107310070682041275838694862813891615569726209797222694265064496524121601558932384818666550560580774527457210169217789926869252447404522526019466490486207727262204867594400512082132129547468293188183559020542574523402084577583193008443434349243720973656752868507418352739172932321996013069068407350972248031972372341347504477087087602182638830033895094445366418673877476703561924997620293140240170354660887100470771747409068614024184727335107393225334074916468961428958584957624416254521197778041149922399530487848523739649694141741618528243765935141056084125047960303262149965686970139478548186804631882619025550916519400481384677790795760921674388720838700910494258912537921466854077415197978297817029106071691530790766596057516839113258133868740943212314654057194903658254114349295768915568153722492669667870623102159492331855107470023262451700139665373071821237562383672817027589189225883126046487272844962567182099795856100770417211437842253772740038198834356906898850282921199482276015864086534162344496002717809135908904191290972917411499507936702552063422420098844008872827727047090366799990450668740468311665238604828756359036414424676537045639366203956114990381768959569875061147231329919834494141092853078897148281801776413192187558702254546257943064574067080174371507031263124884301401230322485796363755033428560506754787120953678476598910874780760851903915807288743554008851365853479452991169596737765310000924883610394631729685599675189125521074551791386349691645456000761981577105849741462607771605126849917996929235974656109440085058479334447887906150617075501567604485915860617645434885106694188313007082872715470798040701822018265237701007823993642965125298457710797903824643238125802347720411956746755115677279289058286276541983178848735985187704936907960219387724799315793885218207802940967292548210126676374407605923046917148839470500991806664289169343315311340451992202820687820408152430895946818053867047633139617994782183477642019049473987156868409139205461693613899430153275421697855214815622224923499312442726903862835196315883179870990101461391426220118656190267249672511864316023005503144154436703664865141530571218670881747475575439257755338566073486930361526394887126114709327289029428488642035114986507328487702591336667277781100856987478551024007439826254303577774951390359855168307443024471345669483988757127863391575560410390549205612358024200723551397739406941148202228150786002945008753353088359973261405283130230281449197947424218073446510236125478154109916578116050329611606564555296093355061867894884706461691272849306401607978054242502791156439312499029516572961058639284270781655838584107932432072194790266934569110851645241848388893520861342310575534517531443228993017457253955836207585112603850938804207852688043555910538139419431545135072175499495260395054632482032052790289420872797802562367458309858825989247939026540859977732069165530344685502354910568489563674455607453161399647980936421442666925440857512372652852388302667002970490292335857088965894109083986356464679850695816151388691849915641056226729600438488078142530518341380657383017703281346327339221799509234561023841527224886627877059652744805926666008401183621624987780602376085399798212097602596535451960939461459164825897372325336019164847073237123445736822185480076421235710512023178318103116814012807365748998727566294147870306204819199729579228215841646274949202703656483105476639849816131936153864070275334914481717231720585590789596416991900729610074797451129419071986433683554281851141469347405118406539902487793132443143893172201957638384817462305688191615246344845675673703686288422621818136275734064646905746069057976042520254235177669458348807552225158580963076514903654837250806771950462697797029569710462746190723712204265275801219088856254508306866459428353033599899856285893656455689130077498090384449395457377963983124935785518041324070442800736365424671859760649173180569390974036711982034672383519299578890445748941952039225591055340762386989375418959333900380059301219744277579571043292226469892637165637629079818114457390366743902146312127155921096551247713720669375880036978765281297106276148853567169654008204250875918026423351721741189413794585994412466955542130297148524418465556001587896199635044218894360349367447399593665252794651480328741693028957812666096044378330729521190153719206121207229288786412899499158081558408777007259602097114096807718435015755528633409471043036577463695303433801934395879388621273504601170195211433405555762350872634819768044776624160244974186698145333120812448748714217150231017262447575743025259138325603420810591175709684918455594806933276794132107417830414983268746025258021057630484371322859381490802202588306680693715198465491354745689210365030428752108521417705110190176966149320879886579355053447768751303831971933138588182326785763314765897563367719780467792493341258181524634661397229303945327611671029195607891730113441665838607267023799473257189837287688525497951572741993408928863598031489987868722067160820575796055420562362645048142038815765722971447745997516211482405484445889156523452449265160990911654543583223515293153867052499279138287684209476313987767804224097852289035339066347465780155943329188481702598412241107546337813578567364348708577401092933253900039085021710966072969182335306881751227573624307760381412641591104538125139008812612163399482763470403202144313321979769529594139829957367137655239777809805901186461330190193706285649601825908284265621160996024881555763872756143391092930370383786469373724092550951361096377062913535001761346035852546834136381389230052518133086530532016111414626283558272955088261874283286003452978942953320641635956633152568557046130487304088416892285476664270005484328006498940974296072408015733133554191391600756031976347442739347996076130283717633472133602961079571810031388449376295858315955918065523482959306713346891019635190138123387147925660780945052179290928901362639730242360119331045491987883719676378949704494564138904230756057437340468570581530461824829280831009501079271297309581274647918352627615456379741195966625414264824272983376905129076958652837971747153398241634613189136357322157972714299731979582808787904231909138534475983727442079886975967853854868760150273597204122327069337290383345550973686780803842798285558733477983887129731703041332973998642566246171851967899977973094976253544950973755409342590427399423109005045255950144352260446916941299286576196942434220371464669499947997720425421852972572408479386928286546907779538161131182483098,
    19521692619509955,
    16777346,
    147027921715813425477,
    0,
    16777281,
    16777346,
    49608729204625603,
    10265412092204907766020,
    16777281,
    412782677416711571321272124086349410454207244479492735926662,
    16777281,
    2418788695806212,
    60404789153987,
    16777346,
    66056471861530335910137934008908962238321095,
    251149024691698968201851866374212301108075795232095180194182,
    16777281,
    4509076003112279293430584460992354585767658954541644192339139269128,
    27537544837075139,
    0,
    8448611736574681424197,
    2407030706677710154291642377272571286722694688810062610822,
    16777281,
    16777346,
    59099102318787,
    16777346,
    16777281,
    2703219544640021841207949652100262048667241139492192551302,
    16777281,
    464475278807300,
    19521761338986691,
    16777346,
    559221165052911842738371409218539179428827591,
    139396803823439540012956633252323243162106478311595795579270,
    16777281,
    0,
    541097512145091,
    16777346,
    705800023874159746860942193600736183465024553470470297687333135101876791497947219986048178128614683272224427709990131811191036629280194815292531079912704532087159052768608496486336739013190453296779733153675007206382567232490812288606925519725304020102961526869453213765650647267732225365335109340720975306556882093993697956411355973142444289518785180239109417951620086542730501190112529042811703997559219309463497427095231317218047471637474570067254524084437549039196532119937869,
    1606782082677838731009919683403087307281771500873735859110278,
    16777281,
    16778242,
    49596565857243331,
    16777346,
    16778305,
    3092293483953048016213843733524023142778283137956545855878,
    16777281,
    47311787704873390655569651646986647386343739714111265541123852005987472962449435828964892943184538282034396841296319411176462144625871805680637271464670610346277931663504466156635081605732496099294920586537078804080296044744388449664895036916583946435126408538869732036390010083079301242767570474410655003879545470991877378625104802511847091783604704469067990406714513332548644059843165779063242751008296928283965589713929267664755233617888240774871786350856653602949842590004611162782366673528907614002140159922261139930012413924451194370823058666674540879559387553738018223719913812831233825088463389913707242382,
    49614913957531843,
    16777346,
    45760017320888798305217190328594887653964440256210175134744630893599974440152456950347304698343502038049606919667875744590716190804893976360329859227801259056752047230982637292149329003086973703330568060402538703257787112565629643,
    0,
    16777281,
    7586961829148477867726724247058608610394513143282088431287449719304,
    5020302077595843,
    178855285243735187716,
    370423718213012431173,
    2259582454663570698703671578663303647755692379768811979142,
    16777281,
    16777346,
    60542211330243,
    16777346,
    16777281,
    4235093191741754189510152977402053087590775882211886685520262,
    16777281,
    269793017991428,
    8474280551518403] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch768 : Covers 768 96 :=
  covers_of_rows 768 [
    0,
    109688367369767423614683117075262366403285447,
    888493513795710188738124816287484473915551602458247896793478,
    16777281,
    16896540609376849176105775254338305046093836738499554993414346936840,
    62603845963971,
    16777346,
    2349692867806612169029,
    5108739343453217417647358740194122907512191661310946083206,
    16777281,
    16777346,
    64253113405635,
    16777346,
    16777281,
    170086803344186679245731377047972792141965603998193388913030,
    16777281,
    0,
    592568416997571,
    16777346,
    9834292622014302056560083960294304403911,
    224694235545548062235303258912571693925026436925673240035718,
    16777281,
    2037507822131927192536689116814184887571057642206331628699669094859349900622618810283349965615083911632367393625022361880131540171453500262850247050482314,
    5020370797072579,
    16777346,
    1217490296649288102514904380507294612113524955518055488090808678238698129258599618057731088354336483703486565709069566412161035449276617120494859453911135130079974044236553874747976287824938001154985578534545527096629746954424935723752444333824721854288703540620313281930654151039184558360230178739504525930790566521369016490915831521343149530722740077681686682244035173273299373371818228580227375993575672550427657984807799428913987735276784689997,
    2651369784934405365740246448011440278030582987162971570566,
    16777281,
    16779394,
    64086548697583811,
    16777346,
    16778305,
    0,
    16777281,
    12542827481332109154224549691480669339261241236967161883963368161636142623216129218415207129378988905092678950232782972320125562784215927052187269758461490567937292241778167732349434431975339327373969190155201228070392822282156647697506638468048318422129185208040738998743162290695995305347077682637248607536976732467281636870091970016319991678468437027082510003829956809284839507410777971479222473049841290744662188754706213396870845811596846708576687136561996237771623137876367400262487162740509744966590973978362823308362374599414359317298476722169035915145235568185169105900080313988255314715614039100130386830,
    64940274618563,
    16777346,
    1976131390372446920347110485222542731987774049751451925880646821900657473577797088443980391583785783783420308359243890788614122194970424651737835241484754341502227171356082915904642702669000404522770626770097890577414239480434107998923,
    3451661782947525937116849150326554695883451258939518255494,
    16777281,
    30993722332773468697819209674105801639195257372851582832134483825693192,
    8477716525355203,
    16777346,
    662917514266975150405,
    98732758752706968644679351127840222782194919614756626297291142,
    16777281,
    16777346,
    594080245485763,
    0,
    16777281,
    1537463392589981768601609596367810288436324083482780270982,
    16777281,
    338031508721924,
    69200915730627,
    16777346,
    52711941174849532924692322424506675428885287367,
    2705987085357093007198397530056121214234545764049788895622,
    16777281,
    2266976798326016973806828097302531394951134433232675759892077777416,
    1193176710779075,
    16777346,
    335336595041422418245,
    1605157952644045027990986924631608235818389954116660657947014,
    16777281,
    0,
    5023257015095491,
    16777346,
    16777281,
    711684830728477813062584338548502039824559857507393656243651978136510413469518656047761109347406433211799665121586404956724027704921679159842187212874769944927981422937634076783422717878468306824188124979986401887515049003826644359166962754193948613413980997074368115229492586917062993193570563053424569977520936260701485013941485390212903505966356203214863341632959664787715423294619539453831866564444631362687554150200035897834837197568931827496001314554085682903981788657590810216814215480554766662374360107045874802913933153795321833712405659984036190058373139957115517221020449784351617923236832082146359132167921604598731607685416053880012978114518988208590059855375703365325396957217210227513482837636994877543142319099307607531373607071180853524837215363963876570710781722768223549091531408664263926369754601611112294597697065845391486465778378474926338108571805618885549195015599539512772343207410727429614054333716817561290026357586966935956783682721769694550840744278677283522390562610437685669927882183228396228055655180,
    16777281,
    2416658392027396,
    697571811004611,
    16777346,
    176514253552696356544976449485992801781961159,
    3002266678485980752853403213641980152751884631088472031622,
    16777281,
    15625126126384515585666234939808040736901704889299760211531310380166801867296643575886630431669131404734661115821765416473139054435867233929974881845405645183930648143942282,
    545426839179459,
    16777346,
    87590601215661383565483571602919222125440242358245852906402207799675472262676307892767776870290248944985649693306158845302726043634452968645655221308876970107611283578543418789540835286051967708115256131189603681410613278576394859985804611477668836961150784950670191203536854206069480891368004556028887316241653921135535845460301729128869275756682120891890237458485860539046142582021165072563320739693579420637924260096584414822814018384708215629,
    0,
    16777281,
    16778242,
    1196681404092611,
    16777346,
    16778305,
    5029420199393145769582208262921310151475259378527216107910,
    16777281,
    68284593708054158346466701481381892215759853889004515058375738670861614962062641263923143440085833682779457797094277369217080919918228955266700605789422868954291470391696805452901613236513944788129217069329400138139708618539585758044125299993609519022828101248056830758002078164540682012555849853183630585381109485688632271656078074706470501727624989155559860176372186099022766950673788333516156864220160091580744103121792580137477603890900040373192438675863215097107785912174961973507134305779164422128603580889727217635386112171077067421560255571450311405613076887029816891110720801617782723464042713052569293976248837006,
    64066551329853635,
    16777346,
    2452014030782717481070442381099439777838916323445836156108253207517117489765683450687075761305955398527988892875458512665364575691853126138039079924795822704504752271611101535903759765901721891684458275440421915990645919263297233611,
    4075767852790421491899060898464748719268549390542133818065286,
    16777281,
    3429800418467667645082176785629505194666474552557282626058420523528,
    1186167324152003] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch864 : Covers 864 96 :=
  covers_of_rows 864 [
    0,
    44921371775115206981,
    2870200624940911225763412999208278166911322106399572394374,
    16777281,
    16777346,
    72499450613955,
    16777346,
    16777281,
    9271118256748041398839569495621669495836889074173661446534,
    16777281,
    610023180865796,
    5020508236026051,
    16777346,
    12240929035526881894136676257577487204110791,
    4769531700403321293515073945200725108841029691448991187334,
    16777281,
    0,
    73805137449155,
    16777346,
    183194618108777079109,
    543664805028134463481115547216322861369133394965460194197894,
    16777281,
    16777346,
    597103902462147,
    16777346,
    16777281,
    1075773378683305283043487791720516507569326092953752461934982,
    16777281,
    7424446658152415339546034724910374359940367165917412428096691655024387623478775431607006343977211821007972769028810823759501059176721691113304917989664005800713576153416250489755446810768723011942122928955958854878820926980917550551966655488539132993706339191710056342762670838383444006061665908443142072630965896454668807680429130899123945402428858401210427015253265406092184999694672482927498650566510908287724388163060755200570289484203162159983758172614411710813719351792917666136495996179566070984116277437328372731775172026125124160529022254882745128289657193329656447408529626750936194641419178936869895044936254668741684571366219085212572054840691580221348873561428211704800981255638792275258070894547049609687335054617555014772106112533635374829310638069285089806076323045905082733554175230517911041788724887609442822358134784601876174450925546588958440103462405368415104620290582148632917034612576398536415053640292783880298001133453785380167291372538764630815014210848171718754008577479536024501565527809332694035013741533405934258989465248722745070958058681046971499890901688217247332977330897096246982272567419272042894993227392456572095548493860244457919390119093943151955638822406111898228996305368234624467855922196997121822612070178617922887695796568287658913901177297287618925059911964328295980683392260922154856414553762066098709596006318985135772373088607597308197632850280099549556979228692970677316440518592104071489612920108469226828747029614703961513372368661282044428717010467488536513735189440307241518524277128334329109613581653920273394749876835092030925802822133652500038586566162722916167338685026181360277986399542785892803840319104720152408270007079002301612709585934055569949116601816690240160973098337445094476112276088073303767496104659251356175661074159494122463044608607693160936142377642914497649307617583807125517285639083668964491911317704202766647199136685013946072417476365435390764233914399281128611019105605569562474115632282317710227823479695205096828143560769974220322390720655484590758745029120030412848894706990708626756121930038989967631193140113824599699414932779153854266836962332383368148076558180208016002782100500802566787747445618208085617069730747932788474545672326627703583583538467532085356087183389394128591368161524009915717540320832570632830756228872854655886177482627080027237301709753166083483032515665406868394003573599280799227213898148308548456942791368335219322744926925724687580770217043266357050196083856697474595869642574096253626052309979159767504042244348699607052905761141486936502210791185634619041029963229467940540821276987070143860358931568677997542140253518301644806794248410299362644996155226898789248443133020196518858674674578833683558560306064005532566582481832635420529076203762482726057384187860687924842014009899274173989538293495962106632600539972733772862202176823920071964775605109658844120474346486516160542089425523296434885887870480733701057126961868962358374096854256025986960508303002437830973418757482032970352629397456450201215585867333107429842089586250892083537366647661115484826094609010208168834926737343286383470612789605351276723053194478259511850929688596143020460355031629327997174618754133699528748511498019243763755037428466356911241961638848989832087771662704026715405990339291458959337288556418925231898026980711627116977250299338958110719167518206630559869883295782220750971150977536103510752740642718721109561009629327689865833206240100796234302665198694263137751622376501959387402359071312967745850048673227620680562034812036586609768670285644193872815072381962126783615315412557165798569189296328771323441969755054253820267509802214227297806978132407867515632447413207466565013321258957876148614093204314869239501231196988780577537536437304465098954177273528640204440729212635016758123400750290832250958339218342367619943015458068973955820335768140469409794768398871408051009732068805398199075604297885494746879246194188088300816318635336814080531206793050677372445875922130006940479986987396891829700975345896722785324100461907080931100720956007271614020936874386329946824382269456347651612111341943247007025763520550743549719241429438721685621675367197635815435172306462831158570395915963108889056723609565412888399027816328312657587507400428280535127714559692748182,
    1198468110487747,
    16777346,
    279756407268628502731651321395285854278087,
    0,
    16777281,
    6537747169490401055211604407991494635746193597103902149140594959798459620023089500183208310059204190031798316785672250716708019914936511113941362774459018,
    74148718055619,
    636309743267511017732,
    23029751766041832318637899987598200119447500048376717225861066365854937245600157478981245422342880302667182638618440470566430730632506944027050389574402938207322581914249269354157524045074053933846859356248838716322574826180164045310424078419241170723634148660033892999412883579263604607808573652239766077518914046031924028180588090941959822180227718536808275292204572982936709748779199483951811339641934672202494258698849893156638629450838901498701,
    113683353643554986611203593511707430745274712763951122252166,
    16777281,
    16778242,
    755845944053955,
    16777346,
    16778305,
    1328838310956482394826654620630224971093430904343560456274310,
    16777281,
    27061091016744156612995840280490457159094452795834885651408812675711492948662357045605066760437150263513234975806211027905839357407778228842765622067605347910333863000604478438195052645044199440909982288094023045653754277780420225204716779647871439319339248030832939635168472747460729997374161892068945533335515580483854321084070560943822956613054758049358896856979446124230135215820216208596122274980778741067099409723733725282652765187840011064217073902892971142022469807398122644745955114849363132086920908100619299500423483047754839483219769013700046418460351289824676259057160764746048564997758965143430292366,
    1191527443337411,
    0,
    84556816519998497665269223375005372664692606975104859426526976115007981616266973947107176234868543836961850357411905445961205057132047717416909794400050384664333796921297391448465140779990185246824658087617097440304339778646678853247691,
    1740583126555508505992159446540188598305302922956174819718,
    16777281,
    2278087724141460382057939450836622254078459597528140363384785768968,
    64106752223744195,
    16777346,
    704168880771397,
    275500413387615817700248452807783437357494145998921236775302,
    16777281,
    16777346,
    49627489621774531,
    16777346,
    16777281,
    6685584508401139769661130608165703521635567090935525310854,
    16777281,
    0,
    598615730950339,
    16777346,
    1267000022315140384075779215315098415419847,
    561681666489296003653448946030258192171603934886387706265990,
    16777281,
    3881952402595304298856694053376554542734973477222408869684837388808,
    1198536829964483,
    16777346,
    419120508047685,
    5293300577658125265097768071059260814890001791971615605126,
    16777281,
    16777346,
    1188022750023875,
    16777346,
    16777281,
    0,
    16777281,
    349576380813572,
    27553006719340739,
    16777346,
    635513067508188981866802236088621239128519,
    2738059634647542402175223571729641534323263141111387947398,
    16777281,
    33043442923123425507100034420345803014110912033058435772337717644162112635586392552671297138031061994126238842454973787019884608688478076875824821256842,
    78959098204355,
    16777346,
    1854818868386691883347153465005114048637328190052369956977448319526296833141207850651454391055804496856448117294623146489427127774930182744796728049104307673999001408223016089056217306733729156250080505192945243120332470407312145359661400655616930890311408681059901780383512187881681272499853727268654506517935982257036163426672721834369432700694601675683157129923052628602221985594015913262788979850119657029136870088296967926122814657136018056675461454785687998999445562443670349,
    110633998469841369605868015081945559122519974184427316293610275206,
    16777281,
    16778242,
    5023463173525699] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch960 : Covers 960 96 :=
  covers_of_rows 960 [
    0,
    16778305,
    2857585187517713029107250585152317391756401806717824827782,
    16777281,
    777752546136416303871549281570202943758655687125852642799991048700078820595387770113896879365624477444181738230074809262577702212224250439675752987296734285820464554902715085211542303864711839798964468952348899322052709949946186173945923388461584100840383356055002982709485454000062943073219838545047101651667326243121986216521767288586275958686808350068728637587205801631487602314876794150517805453937250689128562697620948358239858949911206761744233763774296858359182647180966993779095284280500256025545787663143549699907404074054092452907435510354163545352040224511155003936644267445187445716654540376063841954701866090568512732856613058217724188241814881690078423852397767259436062793423744688457889239789460839342926464260585737296563840052482924489916698531483974191197135107096431979048596640158397916899153366086059983194508276807126648222327049026704900951440097197766932059562404907973773499341139890350570595116210663515914891394777459575416461028699311144673565397242397214009612284260108343272660910571453569129225127056930928823012131234377294688984414654438733344992093220314162632424856685338119315531528170235729051211131432555647286236468086337267985994097842643653759575843319094157511167126967896137557720544254929536997850859456304356776301934031650949501466984628855848903400685028606317962573941045070596068778688702512262106782544082637954226003488306633435702045994127759678617818669867004652546376091559518274610520693166847937431281900696086002841880587205007266821935967499184870860391770527792153832582559445756407551764098892491793296238834180411565606637152406070447666801436311500330183908926145051722000988618918422108465575553591164616033952486408719497064222670465349306763751544222796639375555433111394471138490394773795132883990378748125941640977813901071465581099129952921821007858297682174295578105990615231025329275206528426063465607170882498696251736519882003561864701984344608586972044944640703018946190743168228160013894366215386958183778121345695619422670640525545843417402094548294104597924552446335707166982919816953116162927769101405131332439745775482684135231574404031384301532816594006654579033668693924999384293356264933093852756215535749519270242826020655040161635885926892945105208101471838331917683931933954842604686906968066079865515214025459989469419758737686423223173322044305242213096467936503377113185462416136334862724193105914301188253403721255301817057020729279906057671551785026161121912780095370891914220917245940876584659562880402549182221145175579674274515024405796286341568108213976811255070542036484785993557325308473414576024283339516517207498096627325698745942443808727363965510414578750586791824943285060023727465467223744119186866261555220244109464820747074159519052434377195755965241934774088570337581391990250804689327610699687032235597920293831800693206975836632567459963495151133642244405505270750307302594711900905843678252099353989801328747597474561175997170605972099472964832049867358560886760826289985433774570617074236525993485232643226417872193693848359297513627466596411665833192700916372124533855452856976109027475217242514890065254709328693443384423340383641589221280267425579901936888601925095289960001895855850598191559114628266660376087389612267046465378597554947976822002350252401656014653497527778967012339656683329064700754010002348779396316799276270600998248990076244107978528548184041153615145156840181340961115031429205277847835156447299353580694754287463894935594932461020244812304830708131406265709607110723472920401103308783883440269173942006128699381790539324576911476537564622240112390727061374334541846359589635238192410543657830986807910417024932661803077764586777640696237340379926331906082026633124911886249522371382990063210986773306456673879483470178900157449694149524850471971196671914577623467925309081795236216169501639497736121081267923387873950314115750380325698759650348532389247777701535801174256221104052772712964083657062885129317836875705226952169616646495624638123561249512123029648080119181877304785427300328935053887863073873614459938264058665294358100776805186695072807627847734348172068393742664637319765891411470762272582934946507998644904684415615703687000439566803633662836158998437796047391764999210734405496064927599623572554224891897221571472348588023926310433389123186467891351479467441560554333622335867793608693447844455111404448444723395929369563123585162208783606178303569830532610647435312518037228161235497822535004763759079334956256446583950567286023794673158204797974213143126717003798903850706080870910605305917843001882422367438687015827307543713887561401688819859820144697950075371829856084159242911243135951277297225152590306250098205300557953061719819837925085106156115972389964749332022161646571882756531789820031322755993584955198777235667639165946333081973341615337312904803310243783276681559229411986023936018440437501163153090141599249233646199385844058277481705143631044925133051147071069048216167795596174370176813812940220458054053110902749234047275561360972775388998166002014160151223434053695342049463753139060339006239389648829625564722620622938334723764587739582281234736098021624818318406250494900781560003765543112572472787102321260921420091313381949226377199201865488655218551570426487933442204320838188241101372573488971490469010840025303539374954780983001023507777747421084242205492959812979203088402063553444901017235694170863101583290150796116397313171685499795778845127535070610838209887673032398760156457405622192198991376931234575284837316907931241918619237418960443318193920475431647808620281024056017809561747621562913431879126662044125379108099768182800729978683895654749656620272247043163478528544275763520380351921694266528377384641043418940319674713217590207748136089954575877056437296721871080778806329867543065250964498333663088086329074210413509641525186351682985999360740772704595201920846850556606756176441316634794318285484752050038899265756674464563149473863369499978048229487138651490100014963851308993148689146240164390182354119868303192304255214068814419646247019749962898960773477259543514524481436561990901007106605240830755172993775644126299715241726181454789521190690624181914167151728063462938146678749435076757809318158925320775440110966963385952119125631087078264429641821321905945080101498889920287906093164683480522929401382601987259334240986153507673251804087797982838201314505361378693094620653024790729595062890260179854215815067587323435553513973051503452964581306017782875322606947003818035444864283759623875634947280277212524222085928064380805159713905641313951966128442723933923108545304944128990425281881476744997005971385987097097069279530570382152756895526022684536953050595848171258549875267331339386443729366592122343312276822858754666907482407250466081674909341383849131027190907310069471932460590523879236924954681594974498221378185165269667848438867193218666439891468030683942727728897951814830355372017179334234899351009296171901602506587310994271995795644079958774126934633759934487796105767768671337035172603502065221176433754959194181901411457285857077521150392261294376922792996889951457409222410655394304848364342481343360763447762076119456701199062362445235508457017321417274393697245068186401712836821026584693051761318668434331799103735995662734195311099335207849587120789850198665429366244544691327907190829665138114578906881606207431994143928837271863729320401886920537192107165881225059739726767560797148963892847912128614884101442530889585726776644592626441766852651841550088901907777549138944277376588302412419578649432717444394639528009502888807568163011017452259339019497065949351743052897228882231628841653811022331583398342732190952397240127334060224816576413245558380808504110815628968104143282687139880825511471979236459657520539429437899673729108709775993728664872453485572422504347989440646078058505065726384839424711680828075722984152400344034177897063650650010497844542774002162143887053959518675414017404508852375730853091652866011317766867290123730269585231040876586913906591779270637558446920368264981765526259707859394457857387199958538645120046689887468780418299959247554001121856682540127874304581901628879670244183857835922666724128562111146418986625502388614340125511636446393479890937974145265137865249765972316900294795745527870633437105544329328687349430402941594545417517566365352041841667603870995707211727982782507169769696608977717027010110231001918802518902639286917927049434433347068581580250306730079112983665115051014929896998923938746453759533412881273450824547321918720464811992822158918759586990837919338664622581019458219986987416042755929159326999007662378954407746905594869308652343280962345649585984760885742350436013534405085552624801760515060481454148345089133575445344027026979410012664670456141756745786893810101143042867542724240470834628217243593230753380973516484183408402099719521709681923201511305299148737108171092017156162055707679512705394670470556265940747494849840509218244884783721677681153421019924058983877766735069881950674610312104080421328874176183536537041562770028862175024609975354235476645164756436064844840853988304352981376495558346190190674859077075050435591239891945244501843366541150638269149829283786209967332722173039755950140908125860495907569627132089585797485737053407093179478745130393365903700376229104154664887254959451478371068361230921904172013505030798726061264010844213100105715821443041161719408891715242701002109893270009450517338461523702577330527549436312572275480543993000009131791266038332295397561126687683421642679906289381233317234240705010804845000587741524853611592564867120281324174930762499885914375051578676434460361497173472655431566940017005767830018288153260902696162740893035480209367065261053306329965061670291533028147803562179069463932943171868541708920850726354222118712914878019712991387791036839259481988326583712011771400873064602812218806067331087791114128796936163649221587762484979353551423840646281897229070530186285158578721446705102825839420504292007471092091948245384518173528879431249433863700498686306342344916089890795933874280871147672230680817830624781958162914522810819606949151106419628121653002221853157733311948802446326225403786811186778285392700187201779728855967799066169079037637607029944339477932420510598309575434876126524444625083158740826793053255136489938604146350759761834538248051126224848701698508393518629847554174388078881519438121454470740638916517844254387204957419220339468700946880367954764416915093789710778105449074152750474828052315226268061714861998219530536168512258689369686084246150469145080137697422380547256494054375155428884753086543490778381036384441636070601639153454450145009673493483903614166700889443274047598894102524277520219989753948138141202916989554162855257977982630395053279574373988226812559165884359430120338488050269535425351982920628627343623138948639670653048066207512027468005161088239709042668938512499829774925811573399480456004619371321299295380023252332371772583886675941776721858634846506078556175714764018502617253895627832326355752429872746100545806932959117028590487662697718628160897324273920976837896669908487869644731921645826624034047224298936130565400595107165627541796576215607557496575728240762613654622912400989093849084809275370411975004133796500189715679376513780678811790576874618159862722385083320154504648059806528789788966014911887992913255746248791726462578528775910086614184126145341536293388722839598918404533292267999378706250222553486917075958371504648554997234028523706409233689600106425709888453636228592835570054983109869021686709870193910927645155089679623385460106380824706483281786844258708778912643528327024373888818202176042140964767206041772351737121725584781145605277259626871048596689526171199862338098962774754856933141504051449383896551709683734953693016718469425350159553673754399641930973847221071424791906710667521358481534012053724962837927232566438594435614855350300042195144342393600669767319130767165024886027108430628060915627114182744450875318521696680037518210265418631028264849274490517118504925596207353672569602444416172210555042325103328572027624252559441848982133717294748965930873435656171464077621617381515355578756846006553923692949675010012052217039970193962946462199788471717998978971953724395246967750809402311111045845242724555485382757484922610194482304124283706677833646138133663550474972153733308236148890422345537471325529525431553502602960007091420310705749603394570417960929137042528895620165585865725427679852723175747568657486741810904728911849068930794372905535552539836925217087161255246256158494165581001486470331864781912530732677748189862967998035776225076400197913027457740221137061601213334911964393906770505102121745552489843429495011953590078906775875365011346868234355791291480530511828127061959580130874724585977271303749535363195852620665104984369549152995205736272619142192821166034092811074795429323990455244729133696465449150775014496997260496351523608684299741426061241997255136480110399536185788732152783544847451298609357584281104250789403027987273025634813861488033732925331481153125075326082455141188189977881454533553106245993075443817336337785619167734221142910341799029659881852692851829516170544128569435202038093072255414473454940953481320899484379087658506880890850842600412127374493593958700991723814775775660108071207310143247776248952541034155303974033392971075349760659446344893852213125382557765640487507638206712251007550737821414468386177256183819932178358405431542073297970142428068495997717585636385715046067771284553854697809591561995991071308278679392459497518139364564789523353843739916449458607758970261037620339936319206518041411709924426621437907453491416079773609468353530913633971731675869248947341929722488064540487952648761151446599637874436223356966295775549471847872388861050002853490164869268767346471639030843325373869431939508645631664521929864461240412604535301063072597970123397090865796168753074200448427366981212526261920338894458632231918761967646550242214412572718309170502643463957504749070690316018845355805854449273075360687020075973197324068059731522184104999186215666826264057299449913782367962579621360241765723457503484049059599927545956865871914275151202857419948995590391385714507815190537394933717804148646910961820903339959109841906404758666168888764920105868794164608278785615352519522115905715303768872112724202967418165564652460966015156460662491428167398063528303419269558641753702780792741276007816734194726328533084828329558097367443919623854800104356439157229530061195061481555952095407447863376311331392711331942838206496769877351008568827894150827149941476586650708867731769594872088705633217496804468397527053615479092015970334994983475507470672099176787914700412408796754344317600950446770016489423962186660347556731330334080740848977504704222184352096462470628190839319832481742120557520936912139338957080505146117996707018598025062759183319609006750003465043402697040878310893798604603765951107841211088327976483806471735170698012692826075779026158156054063680814183113306719387094785837039253652350676221787413556473606471495675172060534532853051196265860198418634216648876856198949017767399064621246020161890094509403477024488454971988285141104684965678579901006868392734169232215358593142169774052530094227711997016867235492663469583772520385397383136227344739038580038117857909522602418779963271736599517577139319326482853212411398316325890350682498221125363050053071193904991363603428529534574059674200447951081723036773918466037623769212074409293317760979087158988810496356638055356495304815775521689180867025520510907618801866134340751297412382645334050644380286576619472946079639473447958028864468055215612363993351034689701685129935106615765714320453520696390722543301256907476908215639333711326146324562304177013859851580102912262798479855257309363570128605759931503482308963905836259659437556720091417630136525957096257860212619005020361068847453525837923502412164625884633404986231090167264112033000377424381864187116650589588567731706745461440336863339127290903828490056498132039124743577817323183380550147637080682107635628721177373053744137143228119574805712183438911611656590804757040758498659848106988131080354949393292301628833943610531008832760195440288259066124532621841602999828684370278130441204760694668250233403532502732096516971576247250692924327381236668868457030106240368637907067080293991420586721069391811944428313499757580811892807554460149470092778858526720919855502623361875133008553551576963138669988955420129443158909433419096721992817177826606935141607209033517553735137937597641361095931240833888772548316752367458800210851782217189162918561485031145534934699022068901485216106818368734125234633952575823693275089394237607850668851760015508022044540414416402542716918045505926364459455552722131006468997454152844144953759752570746169483498253304962958566808342034169518123914587208912047880835287915863336743481573399877625096229640326073879903692600166433280673122421034775679022002244023863792406747690484764332895878364362304102761640895089191715499247228656612110448307318574592595411154017016432262763458226987534916548636048338347253283342668423127501167774294692131688182431899311017307810563798406211507147631347016191346444382001399762975579768917102965023616630277589447748188272137220090464253470303368150033346301868261382567239750343235642152369960316945053722155555681628787820796071991431452493814908038341890167854433306048997358177662138807280885022111857646429828788348421250979300123896542903338182642913293419004668689350641536531591038039718851241204811338258838555724341163686703113614442109316609636748690729882198517640570727329595636557720753103042919770288277296842267088563948927208370075006579141379583237294104510490584922810403319693782912777415086438959891325182347237581198886188872388107567084485510020888630522443249310045087643404593643213307368902784360566825758073598245918528727642791438968041299031333434934378620519689694932028514789101764855441707281885453535896151294976472373714305726245903301752520804788042825657495940574765009140056517152477384580520300577341580953989885403323641768361920846747813101917880816534055234671595363305515767465786910805811944182461942646828566978887180203698765735035180646624516488004677380114360926140635910014413123320748865779166760609244041049040967783591345197415916864022215014008817966275580306730037824086491923314395186660694119475177823084934958165776844615757976759890770707626121999094549536536274992312971022155811254691771967905865650473606415236376018784936558107594395241478764428392754509937725368188625629883641578071149652874113851093269137671377550442419523368704338217669084357802916168331415330901939844951904187208334370521109030116337289203088769207754098281267131054726115297794162096117820902161613504267613506138178872835911565597607033002435343093409235040812466486205757520909036621921395385675245871487330126601123065464961142282355735487321527906770131110818685504769868040053387938811560631200911339392835872619472748739099069882264587175746112862332249164028378582936330189191687381942791773080175824670183504267055594655903709544409122851564334546325475388338852193843490573662956792186909298182837141121049958218608865551070026219314558236876505465323909599704147349210180688082479839233278009227779223168315855922868140107629235416417463219203422945419805998672790321881708479918608928663089733226751245390069288351687350497675073428838393724009657210797455692643609028564399051604184933395266811297720724027805045868408525214886574044673278813703602716198863257586106880447685196934299622074176344177477398846690543745171593566434930222963241058320860585420623803901478946947662365651159365796343147556415120312887405550688097176891802148025260298802977804339952702304931133944635179848666196781786350905988339341062432961932931983820914033652946680857028012215816312735752104069428214219392340469358148578063815488500474891129354591624708837174306610179891708070586891378859696689914809216288437642180744217587008756151468141700857306923779465065959727668161169551004256324436526000849630376856716275238747319349953516996454837228004253398811129144331996445762937157345953541578141988254522502111522285401751938356468160555045963571281323870078618123295885420939115285235571172904621259612771437161849511896145435937139642271423485820596648364355341445803575325823342654822716598069113894168079053448836877079921550302156033135931306491576369780536607143820434741631190980795606267951647333960996060092022981083120277382632376066944405114728417379716346129840921744922943996932430519090144879259870311714724473781792108398986656229451351110701804337584329488689359695460995765877895372184532089517499104099158386772212242617746025936304929597251277205099201873182573638601085831297578266549900053134301905332864660033699155714873400370785854172431247850022344025470343646368783182692874144930712179748418856718794863528551488096731931764878874776461178203881281029194541247979015944238441782768462888784746560092954455016925826631568607684129899121941981537192304422733856,
    64113486732464323,
    16777346,
    16309862074853817500800952084951787064677833553442754219249621446087116065928917494521705650715582507294307873460980864707091424487011346179331184502765687060425603876002433879992442866447571040744939728935058220668644269303293344662538384865312760523,
    184450997907931704093190352709115764392303259942641232544134,
    16777281,
    2284719915236407999327713719119995963437362337697471655962082316808,
    77447252938947,
    16777346,
    652697975918917,
    9649445669882185302102237531026612738573059347711277433222,
    16777281,
    0,
    762717891727555,
    16777346,
    16777281,
    371859612775496056077628849804985493532553316352132061888902,
    16777281,
    400153949245700,
    707467415654595,
    16777346,
    14295305160785030130772360270082510877118919,
    907358210873715492889875656551941830425878258266318848426374,
    16777281,
    5059140271857815769797542897184378077561154478748135529606291279188805237658866944074112353428633878757526708507546531900981963431519616847956755082,
    77859620131011,
    16777346,
    81169523553603909,
    0,
    16777281,
    16777346,
    27558091960619203,
    16777346,
    16777281,
    2236469270434720449956766186906002744739348111146967138694,
    16777281,
    2437068076617988,
    5029166890094787,
    16777346,
    5563028840797132427975182754718663621759431,
    504260266102802203323104239111309142240252717250037453717894,
    16777281,
    64032574052336167744786583903018919138206025428787379120806433097594830162471274269382797905440518294451783036458968121444998751179843835112014474,
    8467820920705219,
    0,
    5614081190077882771417061235270294379873910000738450384626777037733836684286368975188961030161861782893645886096032631914853576740649485452050908806858818041223120541732963672762660219787018519296272257823349764555259368465495405957861578595771228820620338653320808939767409483181771328826424833076558064419011884548250741779370509589031047356647409851683743827541058789319019915986675386957374365236142294472938196171430247680023985050647663160983325745997,
    613854188509607408268598388518297533322243753190030877688198,
    16777281,
    301702281056130537255817548355204054879098326360674141486544523035994951468684225783539818483927025557575155427129659906726969975622101788032562502302212274549482273281218322057196484065061540651563633868507814890773808420268480228788687281804618441159443011906417629029820601598190428363220103953916810074910146528038716858215050154902797344487149352643613983436776706143207918733555777879866587080529947877457054914578460955497714524824705689820694018118545817300424890302039533730268076849671713197975351170722908334517374143996145319210135075819502182134313390466545147900316280625737146034967188461766329238276098182543084655183076690792061803498300899381061288709810031425529124348927779528062003931045817395256200219378270195199550038545583789008309255804900594945785137892779557163661534964671416788231885704802171427081586531744090297215621795133723386419631880212018152633048537331311117998257513481029910778790974398241242751598991415525104106759069225932939683102687149789306131874078339351329725677634169945486974944695790779580930191739981241148203749331326477885315852244456338641936,
    79096520380611,
    16777346,
    16778305,
    6472943755865685367917471829519185422121411355124594409862,
    16777281,
    9522041132408550750841954411018838169948883681611651220702118196474677450798823422651931396431763121145736420072248552143241902720245365491180863811997914199735789644916242791120475784220852839366585078509717977676205706746614700341276940278920552855930888844590798670688183271351166326847654326913221109384767888196525754639575972856999556096894568993634895202928553357666362360897116143182488084885929929974310825480924428105859567479644951396505563617745108780700329615596171630421021175744456761946942433056161796068652757933328423323697248585922036715402248923007212683287705261023114079667944287683555904250766,
    123804392859111619,
    16777346,
    46228623936444875895947294475336718294639596953101704806906515522379987146155625674773256286033136623682220304583787307417018305929835731008747462975727089764270616177198332048824406644205293793470827645656489881436011066372235746702648544020360098027266763,
    4672376362599470354273146773042195879256965735797764005069190,
    16777281,
    0,
    64106958382174403,
    16777346,
    424274468802885,
    25377146002869613717334077572131646610316883729787760131601402583462641775972345538976114602340347599721589117446336780856518943750955974974729009827694468827900755776494887053165751135714577887442633172549982342403167054324434008604964033325027892509905223771101133232105655714993200150761030712174183091069259626007204264421551208884365849178869797546000510771339721366516022158161852537796650227642371994356227636970391848594408865097960995001879027166671463526033511353690953409684860596970266102324421727814261284892781207151074115182324844095242911063180776662351452604248042621245978917019902387317979494694598895425354611887244098660833750421186232674783336148001103220631145458414706160920071820594289616743228172746608690229089692439093240195011426400240133543550842249613483684346664302523115068039988375828807434503378292913551260817947225555874790880913523598372307751453742507853413974954406485017085859816301870381818007220743057077886035555904667911243466206802926565220410654429133744290910607954428884935436,
    16777281,
    16777346,
    1198674268917955,
    16777346,
    16777281,
    543677931851509539532178299655284642067632609317712035873158,
    16777281,
    405514068431108,
    766153865564355,
    16777346,
    2704470374556569085352561333461082722759,
    0,
    16777281,
    369213899894226858183673824595415963514764143474913432338952,
    5029235609571523,
    16777346,
    64120289960661317,
    4513633012936505951864329954827891795063458911013220417926,
    16777281,
    16777346,
    87136749490371,
    16777346,
    16777281,
    10363209380185592963069069254949769386654221243648604175892870,
    16777281,
    430390535786756,
    101012891070632131] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch1056 : Covers 1056 96 :=
  covers_of_rows 1056 [
    0,
    211559635321404885783379200925578429485511,
    613638438150956699269242625469342639652466319523588174020998,
    16777281,
    532866024550315467521228864068551125120710356586600485095894481248396469444608876920681837559668425562305285631153143463894427446030205943273308810,
    84113058959555,
    16777346,
    2067375313772560194583578355228046838682754814144906127316822456604369004900678585286323850901346690894139860607029343123388761929644498559728932536044542604193378463895406585631942373134709339767795703700296618519579544582888869574894157394848025608944374972960301641727044802732296335847140379812117559101462263888495672315510588907635375530474315203717880660080451634965099381033500223419387885339402778615740334892373124749165770269876038116173,
    10109815057819733399410411236720457523990209224415872319878,
    16777281,
    16778242,
    82670000279747,
    16777346,
    16778305,
    656512015107831607631050508672574991015620306377045065105798,
    16777281,
    0,
    88992175362243,
    16777346,
    1062663363939830424173766272199275753745659631817881541652560059580448623541192502323043760034026090991252413819021430788330473304241049949165609311139182914973924023615630301757165773552064875196171769504565168297605862778270665311815384447160102942794443,
    12270761582712632141668446991005901211985367992311968252788180920170795924239698323559752018181299843330155087946274226973167276099138661941485730098953693861629666446653463931795260426978504582749709900369089090766315326339892113267181663784405846277565251897178471478400195504734466488698396349412908262566234036529340056447632328680225547551145895508429646373420886334247883096283557021064363259937566340084747670397771845301830842185584868827976469009901781382179075956619109556794600134922263016130847256062331447633267422892501845491576664740742151754623107350822093323944693181165323235000638491177355727195999849077764415473404941380994973463564143366312153902765567924478903845582288482308554494161044247073915693628800614197791742890501718572818003936834040361796690936745442937412010727821564343734984435652259066157960851976676183511040748375602234105844332355720773208235285765688033895938181348671128515857715000058738087156661055333391173028383970600766954124552010973069989253417465874974436268438986050356372236,
    16777281,
    735305549702773364617634317660969783372709787563212924813832,
    1278320159232195,
    16777346,
    27563245921374533,
    46777968911380263146567652519071042626617233432534145073542,
    16777281,
    16777346,
    88442436325571,
    16777346,
    16777281,
    0,
    16777281,
    2439404538827012,
    5032121827594435,
    264390612825537519876,
    8766360626673396729110486448631640510919,
    3729525125517018280756805464914396800163727318308106568070,
    16777281,
    732682385711923811597168445312473365352728617110191567045128,
    19535780112240835,
    16777346,
    90366581674309,
    2208606169713655589663124606012674780483668071436216627659142,
    16777281,
    16777346,
    8488299324772547,
    0,
    16777281,
    10563935276872068608809872780778658276372833683875483910534,
    16777281,
    4672993825394948,
    712415217979587,
    16777346,
    3963888990538038173627911248217326506439,
    6380609954493634396986073954444176458188060539950685258118,
    16777281,
    2282761352522054935742285318802764106849067436333675871694467530577929099333878044947158610615593337944441264138197850133686854489596479478406660746,
    1202247681708227,
    16777346,
    2978947755464603232294647573876355571230009868336489740438808359829290454036477944131526170937335197424750299716058372977646457028383241905320142269267769988802526892410784808902216948802415179615286575548520336474940407186124973795340739702444706436120466842671865624549514343892260412642300274630144053997184088077984407181382698025039264221402193576325766903523230023316289367975344748798803010949571459081585966774029936498759092716109774830079002499551727719186703271043917,
    8426321424742137418823098474718395436807293753377815560582,
    16777281,
    0,
    101028490391851203,
    16777346,
    16778305,
    251162052101436672620507653283141148168247898004734114562438,
    16777281,
    1073315493700091754148802457411704461760343089361655344029308731695508582777879625521025784317399095527117735321427638382767608808656008247335101660175872908220329829321542147231005996816885235690815996469375244195337756842718307040065388187580510755830139979317173397580915104958690834484337651997781884538832589700179212660289532342206482225977075898329421889673922564346943479892051911448473245051076026009026359531924105410288846159481282592941623008364910239669834870881584100466635534152443122288232754175936800731527624420686044990407949156465185047887572745119183194663528133160586345419503795225789522830,
    944687116456131,
    16777346,
    50555285796046758049100479241126054981468388146137632960108800882593522180673849063464498791695109065631209490722574349198642074919179777672035018380172533367910468846377822946338847174349056937899463039888353091072509861814987,
    2338442983931572556550867918287789926564350592665586648514950,
    16777281,
    837533863976491819842796693198885020313202204439769272844808,
    92703027105987,
    16777346,
    5032190547071301,
    0,
    16777281,
    16777346,
    94214872371395,
    313908816490977566980,
    16777281,
    3157475362024432593959153008968108125870112666057592308102,
    16777281,
    836728801726724,
    8478197561692355,
    16777346,
    33641623240991668937424656674281336415998407,
    1212830456308879131892023084903416437650396828722441351034111558022,
    16777281,
    2137831050443428983346149950053827296453408163092809799205384,
    101028559111327939] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch1152 : Covers 1152 96 :=
  covers_of_rows 1152 [
    0,
    429428429558085,
    140294427291156899855366604357614896922924426312068422992262,
    16777281,
    165335595728319134194752380857548532409168098822261488211785152175183175850829372176754245737191141029784970635351363011722595197162316393073782433910345580135039622646038467039679176308524091342597543697437708026424072745638963136079243950840702007558828830380612525483173786618656238204389468425429907006812574139597909803488312691981940424886554154467730621087969831384199380433038613803152276884629275248944893407850971035199318740447166137705322495036800517226517383817752572715344513934563089563264631380981830226831776745109746338484920023685578351948115853533267441706808451472724768937045224840928800682972242092291378427138802394380147413161269219829563035335841536892376071341512896099161173141070000887324717050051963819606925771031308510131877796786437642279127856486094307503475466854192392937660042220403233070997340891538885499295148445049223155953338048095795449692114355777198398570079795729777214542622931657078902141816662077650558241102796302600097459600127920826732813410271361708606937312232030083574301456061661151015754401546446425275824560973968495379095415538286351376,
    771307826319555,
    16777346,
    16777281,
    411714426520974474317679340445492092341875447256061998825862,
    16777281,
    47951215408976132,
    1204034388103363,
    16777346,
    8151230722317359290441665416521356165534151,
    1560332827467800658317672720610845410191701442472289184547206,
    16777281,
    0,
    94558452977859,
    16777346,
    2005856132121816977274843031694346370794174864636350052792210082260451600406045030577061568814871781013036044915407884491145339519378717243500618305714655311140407758912058332658230867814210986755356393691867543452932948119988773403470756763174234661356928233815735292098021090031326412600963736042830876731013482475841890554116193979454187998603294310399503795377149047539064828097793180592225537019138970860767860021857906700687601796602330603561805,
    1138860525710360187920744293252345735830338452750536336769414,
    16777281,
    16778242,
    49646250038923459,
    16777346,
    16778305,
    13205762141741390591877565749758141441579258942584078238086,
    16777281,
    409688712658865414932635026321859568074173514481063603238900920471427147897927172715126696537908913164926550497580201071624076254663697914353679374582306163847257625043544355492135652849884591691113000794987845948854800740529217495115966838141690568951069949010682645793679594350089589224147279477670676154971745812976486355710204718873574317886932219929652486459461920893703116775592498175692410583133852375453576984142083109369784595138808922291235412329287894654761306375796884748161662893976407180713119130891570267349469551573723761636729068481705257116660993205702603517725406352943202608450934733919185371718542,
    101013097229062339,
    16777346,
    97312943464476716093162597440696801410400908848118069704554357052330763022112702362159159686198931793654883516539686829692384820423515628783958168468519991689777504281217463443929691988530297127169619885769634566888920628876950218817184576168651,
    0,
    16777281,
    208056770349347531945748163724162095320568050431824758866440,
    49627901938634947,
    16777346,
    97582143508805,
    413237955836864826325511570481709795606733885932376292360582,
    16777281,
    16777346,
    19549317849157827,
    16777346,
    16777281,
    1328854355446026820717926404897499181537505758939816529002886,
    16777281,
    4670313765802244,
    8488436763726019,
    0,
    234482882801498198945053349470953034183,
    7641179833415845716444139698716869241710208155258181419398,
    16777281,
    682003963035679942472650207630840363742638073669727347644858888,
    773025813237955,
    16777346,
    527147575808325,
    47587432594147176736325734338310470097401570874077598482822,
    16777281,
    16777346,
    1204103107580099,
    16777346,
    16777281,
    3455047776010881747857328976370812668926270878098688868742,
    16777281,
    0,
    64133896417054915,
    16777346,
    1546679482066481049219824971917993682424263,
    189089774027663617105949939958951859938742934828508509490418815261551552712000959541868468752144863751765665250889026029944479927175148509842092202971393808554497785517195452635076259840525156952929569707482641712098987035896527008281250217065627468388794351216903532770970986376537811576864368693740896317426368948774971261748328497667129279867012706604752536653041830196960316852804212875592649238502353005113347439594323138818333940353248361083019577084204864671018169386453489287514417820460800764207765677690287418160939093511861051011876297293697965535327817876726860680946739827420245432972860706227139385029025016107277797622550621340774454765607303380533433382988881868741418369282549657939834752305175667027176224199775941821445230172210117219588710655592881469279681298731390512503167113042535448911581598133106274397682371558669304893843932942616767259894023289342943481972455950478963173510204113348865127993390934876493407060359804939725998884544945394500268414219642419282643121445178757807234735097570405114636,
    16777281,
    114216518758935190111779319916085796296390622227138627696864081576985165928432120744968616942550656929839604077257349176367317307819469373855318666,
    956231988547779,
    16777346,
    168113880170932131637052680801770512459276302411560301490260565208483366750208778889288348438097109050699520042286129891152987970804214885385112997132210065808964230399001783425703735029436815397881139504597573508712374156022385847528583567086772635049895456310112033245011300368113050515078253831718006009488577095640149509357764049873730512467028976855488129555266825481872967015834014329454947685061437351526950741542136485930128975689463590027010240173399182642017425907534504781,
    8757284692889845242868998209701943744516599596944334029190,
    16777281,
    16778242,
    99987308417219,
    16777346,
    16778305,
    0,
    16777281,
    619451905448457341009241253333242788569632224585831264156431975340487216383851893844437696851493853645804473587562208656967933548670560366959427362026717092051377191063236643846530100395049425080362244808736924073267243621697324310199109392059488822318621076655053985334639824006006603491821348315246299277793550547375177502493409595285886009077019778767935457336865816446187693687253082708898080091672095174133311688320127917894413227972972038448592832714179344300929709518220291219145275300553098484717275912900502151154641082711297365295656299548390290128474330525962662480986527914301126255059458366709752718,
    96826246041795,
    16777346,
    564432394318086844816786980907619367366751659392394708054566688310038739480404506357694318810498986710430492936916957644365880777381994804289738374658146539080677151946074496629606302972383952063459873023067621279877717491968945181029425867,
    5826406651062895698855274722119316366912631839685966070150,
    16777281,
    631798005201669672335503759490970580337727934833259972069982728,
    98887830343875,
    16777346,
    81191582505636165,
    4097703072494930698782549844078093558908295826572115435306647942,
    16777281,
    16777346,
    5012330618294467] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch1248 : Covers 1248 96 :=
  covers_of_rows 1248 [
    0,
    16777281,
    140000734508851319038527428563052995967168272099733252637062,
    16777281,
    416234306801924,
    98269304721603,
    16777346,
    3168637234544712140403634845046584398279,
    63217401058493787719802646235238542224493726233086843191686,
    16777281,
    338167974606617939025549142630349366219901388920648441561608,
    49646387477876931,
    16777346,
    1205889813975365,
    253518372408497930394156440955418075602852554218577468621190,
    16777281,
    0,
    896102429626563,
    16777346,
    16777281,
    6935320797859333972639162473585314258352009059232162171093382,
    16777281,
    960492612882692,
    1387240546635971,
    16777346,
    7061329878585515348153644905848080200389063,
    3456252179190923749405577729970838631826140539233872413062,
    16777281,
    1715650880604200375051664719305760879326143519286774137811751827189218972547404588227722535703819719751090729703192466166313163576681409113957155466,
    1295018992079043,
    16777346,
    232506643959533036329191905411069831418990667756609336373090151612270660271926320624128672709033711637214754685115501345311906451009339585127193232792934222517515729538268503633103233054724399156783956145280026355416754428061930148679734420113391697310289604914600685981602923169771810246279312526685286135942368937478947044835383221703334574194784435691712659983981741099146163880990233339407566080348172222079802541984114345712090864039604349961306137858636401278902752587785037,
    0,
    16777281,
    16778242,
    5038031702593731,
    347098844567745601796,
    16778305,
    4782408832862028106145179555946512051317444679837438476678,
    16777281,
    1172497918469997279453300292365620859178531687096047498652786262642601484387261280758402936037404604162365149238067855897736681673660019607525134166645476333298610677278609493881876127213305134834125031509147092843174640973449578573989857336210786510316313274334736151791770281577835879847713622335491595657812950018389242815909898123978618844027248593800446279226302643185017009411104196741641764038952672083965942589953125022694815610517263790158859735345617574482146395642956951110258837884084705146259361905418896625226863527383155248694855691992021764067321657816006217698746046347745211895232216293688073683002254,
    19553922054099139,
    16777346,
    358284884968323726078212213603839423529223082574262246524986808197166991627564820149703490938331056955012218970464301382240030987436518944042614374908998374102902836615715345372194505928772295646092384880239287844092177834697419,
    369602336009641072746436805737672461927571532880890763968902,
    16777281,
    98498890546336739967742503107822946597223416146682764154929672,
    8495308711399619,
    0,
    8491941457039685,
    1076891725269688935586073081550423736836220052014802290114950,
    16777281,
    16777346,
    100124730593475,
    16777346,
    16777281,
    29347661571187921563486586612664891387548634794794208493958,
    16777281,
    447089368633604,
    27573622562361539,
    16777346,
    41960618055940544293116526929404013894980039,
    139408354398567319569679471932822617915540277480587016569222,
    16777281,
    0,
    1088448295342275,
    16777346,
    532920011854149,
    3378371606993842730119824891066277499387481018375146037084550,
    16777281,
    16777346,
    1296874417950915,
    16777346,
    16777281,
    952944181165266242570209133484841657731552578951186967724422,
    16777281,
    533882118082820,
    962004424593603,
    16777346,
    486822172418704439806094164098040838771143,
    0,
    16777281,
    3519796292784726839221938479582880068787406024620357244320773853698397095083055119848066799884059222144750715808183288669394989875920487445900116618,
    109195751854275,
    16777346,
    26087333719142610010538466283605031288860007563388194565893269659239408770455264022198964428615543730989925258832114106677718337201585135313400088139616704387171401467625181446730637780076728241954415899185675586675091503029596893531383830006355923881561489024575716606373526795067008502718804704775602699286678207671344526587715672527023771207867254016977391834941718966367926963277705021733854807251992035455616266970323674532427487808390931277,
    1299851161524714716009909724355979507447838919847111309689222,
    16777281,
    16778242,
    64134102575485123,
    16777346,
    16778305,
    4103214501390011454858244340565148727072552515608328326298501510,
    16777281,
    47802440476685307396336435389000857865421640564546280587384819702929538986429152744461974176317054841999911276202282376645591636630234094526967520393126818684316787017042657760164852126416455555433331242622412882184944115448906817866781616083156794273199541963531236974607142243414227250986995027480663990937066661331240896196800933668707822940482644911711456711090286925006734897530144731251743008608791795577394392415311375210021474484128567658417168244566011352377267542739468291458831064948960281087128539871135567059761863679123619595855602974393052387298762144821423867907420229290299745278573818159621006,
    1581166943539395] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch1344 : Covers 1344 96 :=
  covers_of_rows 1344 [
    0,
    670130328246193041607060434784095106987081927677069614033156433968887863647661140348127862917012204881047024153875689802177531590303623731829873438640190364801313452097033209248264287143746906850017954369298318125825370972349131,
    5568738471805130957965360199792632830242865620668743975302,
    16777281,
    785809298345797931951897318160876758818750870492779301077512,
    8498744685236419,
    16777346,
    628371415372101,
    2418671841313183077589273960804186680921127306379525128582,
    16777281,
    16777346,
    105759744463043,
    16777346,
    16777281,
    3753555543466069893991851699485142543818938401300450148742,
    16777281,
    0,
    111257336156355,
    16777346,
    3974357481959514829997081423547270713799,
    114914060736089067875767928660817160303194258363753678537094,
    16777281,
    337812618543268065373694406462473187238542168671433047179784,
    963928569942211,
    16777346,
    109539332460869,
    505164357881176899419651126010807008605176739150125047251334,
    16777281,
    16777346,
    8488642922156227,
    16777346,
    16777281,
    0,
    16777281,
    4664884927140100,
    1393012982681795,
    16777346,
    24536920934133713499309424943571860585468359,
    2865166155506796278417268006271717544335284142410410525062,
    16777281,
    825851528377512406039396749522377632206206321774984789263284304528412345282656017264110413436516548411635960870969810373124579698639517790280359952238449345162,
    5040986640093379,
    16777346,
    18437099632829087279017445645525095951976701254863325989786991711004343906430832495380249652807068851445788453465866774031239526037387917120718614556189199787519280761909038333623614073127676773100166393394923227998571156236880781086109054285094871494807643507103351245919538449505451855627784495586711455861536487186428314855586046659749682357645879032351088536802218719863886835236780326058925929003655993095406715463650572445844739045369253852583124038238605909109053301581,
    748123085123717696315886488844482550281616937014411749523846,
    16777281,
    16778242,
    1587351696445635,
    0,
    16778305,
    170100979080219456798156287203081216146590489312428623430022,
    16777281,
    25103160916044155343375937986810395991086378790534198642608441129236348386951834308671903817779684098238935482848751666335352663900614043416165883177654540819809374871542292558976633984672757870943141718331971336760719447081063712946718007960100226496350284030042979961560749522130541541774983283067995041002033206086144699546673366072691006897800662848849057014378339282734400530665557531006595451701486786255854597500443625097801912457288124557793627889619199159309799673015449574269699776703828926736585653736644838393425804232732045830513415705841974910704972419817246772788574495431880153215670995582751947728402702242845261932132342945703308593483983904908252996352243700893215289728537404797222938568017854854949704562404422376620177780413401083923727556673208569244696656082419563011615751502267839447469328197414932180535074995190733054462386369971028797405455701257457988796479200758647722931051147275095078092854922521406964132187557889781271147829395147207322583056695275853367788151682199206015600032240499427213561208657289681578778669082231553118909695405078056799260951671345006455915996553537609508917255514705088061954033277807987707921396938514226890731018841378604918730743268271012482931831470307468520118171866444107821072618727849118649705155905538010079782886465418534177283686636289224572811729328875984773698905218566842863850239957926446233199086110960171994984026497037024797653523923122016318855612768376080932342724868146126591272235558189392805628906196563187798573991435469881535577214923702916970226321413126026729268535977157526913877671168767311552860490128350009665444869178024199670282704228253695681976629328179768432481524233708300300602577662993224448733574878151711179650259263765800740922302543770896775934882083179699885707245554640024357081379019743337725015863612361841432808708306404769367267922845811618948964811407618372836123377963065555823758264709547332791491218905865233912292842790312094219959019024488393661709641600496032379856089640904745248883602658444271798763856646704374241540976975122514255299927089350424334651505473409547966752339563862919193835320677820995259497177807035145333910236842525995244561772884525729645287646326529690798181251684571663507214195427214398234832379796173453213109534707145515576335423285392978628325611905148581937217695347884431772179076334933324441048232988631770976795998618815738573486150885914156939323427721538349205696741929268353593900934619359668139440149813138451198172750239262283123009296798612590441232831814555459033275099703323415550053982094854943274468715689312941109256674987048104097042274141190704681490167078053770904732671420900532215069457234037325100081160761716503354214013489336680367166779140269361925654976024289438522749489524583811753416651181173819208197339598886035035051644825192579261378844820548709101817022603478188008241294374743849589777929792715577508737372078352606377813473746096666171779817964392898886075702151978409721418186620195363600724684031114300013014486709468442069780411101940646179643971464485615918867068762125782909321354546430975393490492342223186326304905557247178607539323271625554007598229851580152758995844758177718438621686081060874883901615789494406260453324965626940620941054807637657615227047763584075699183004298191570610718884718548166274755779582641109815126918816943758118088770104085573581587567587977042914177284183717649935020105029972938111768179775797386320852741850012158810127078665755663156894955383310099937678800982668422643562544664939984557755900629254922907703971339417195427431594163982024893698096347535637015860873787341624839815163279407591176696873843853099474874542224000986358700659033220829377359525612706387061571783059461717090101398559692702482636555743875637913945471500615272762987105895025599664073638457257051885418024589227107464788397550089305408584604305640099661659120323059054207398740427445678237109087618434983741542890775535408020528287128292230964619469541551335859518087034421099488448037492875644824948307669873210726669882073678470540014885565912997172738715707690137352251857739923558072319747051325926795462520889657235591894165484173179334724766159709792831723168646928266966896180952545246044422861008867768134579121312768793066805756126387896336689832521724038219363579450177676490134,
    8498813404713155,
    16777346,
    842492783853708099689545182016301692615742591866215597393713503576597294054153617582454994542512552505953964428538971239423960224069750096411236393421314359452728987982042902500540223584397246698931802430512628668339998059948199586235647323605289940187865014987,
    4402829911782121662305666740196201233729513682379821056390,
    16777281,
    1829044444224286347568752569572711858449084552037004742787592,
    27573760001315011,
    16777346,
    107683889811781,
    41134507810832499485371572583721688037044537720339320308102,
    16777281,
    0,
    901668707242179,
    16777346,
    16777281,
    108205960135514159787333614853960349287824013936536768283453001852787904338062319870754643972793155229952748058134485310594923475437113061535644110941612499240193105663235123327809244996974588928448813143732811499807522755413308244105185108406248567107595882887369341948071500749769163483081385641315682709830734885332792536271869423189548491964498575126757978448854875892698894406676621355249595730115228205410436647884786533103857980664142984818785298706859547810542623275792478966291238448419457231227330046509070615621008532070004395544504974389367967148365176979434303884861967713168567920163126991922618224166561716238164668817217697635097412567317379515118278124872130811688419047574255776801541430003528724625526870418976022558075209446481322883818509807445595496859761991026883185936185731060472508750073224204762095084352939558155884025472491816677017030339555086412636952124610199054137364504070269022046263268154438964965499417571478861112739972693291914187473807871082005680055887949969321454673474913797495711588672268,
    16777281,
    2430745884758276,
    1300585269694659,
    16777346,
    50306188147355390347266429308077242077639,
    3099106840419692229718742866447503648165730383863717331334,
    16777281,
    99055239155211525578413814740496001884940284656992783198880264,
    49664941736595651,
    16777346,
    1394937128030533,
    0,
    16777281,
    16777346,
    27528267707715779,
    16777346,
    16777281,
    1101407312862713385498821963955771814769310670710006962225542,
    16777281,
    36126929790701828,
    115380504760515,
    16777346,
    167655377607409311516094436971536116273402311,
    2786816649079648108582624706138726246842728255265853906387334,
    16777281,
    85669233750909754116162401121594286401570585715422416728381214491615028049457859979578896613854884482507762464711644766056285193251428600062270325386,
    5038237861023939] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch1440 : Covers 1440 96 :=
  covers_of_rows 1440 [
    0,
    10753455195441618268967359628366501615837688778815047472073685965180413827648247164046667087982392104413562644371467710716184120874405444358672198506385436724806052310016453076149936104422572850669799407091977870878408822288406463045664529095225616999371596205341128494491872961461404779811791834225523388246602980703801372468968429595384028976517378566163165473328163979438557236109709342821797729125368586821813896845635430174917016091742503206326334847383977509233485,
    6355070176139648515256291866368084358048329721525118730630,
    16777281,
    16778242,
    64147571592925379,
    16777346,
    16778305,
    3311120227656932741284615778310942356735532914548758577542,
    16777281,
    543035310483066802781373846435179929848823360680643597389434972709143070097770677693295959904058584977492014430554409649755922152262292013288898564922143578175970967461847437603032608325071251299066354123789553562230389009013848688364862373000807573080388436675911127554393411452773998022413365196396655620885469201460721995776993316982847063099469207124734866514225043372353958543477495263100691940834496983478609085069111437032264294488688995750309726347213336342400837322679348247627418006237317223745519927628823184832392024377008628206989148046100179639525475299455690019648418714053193974164326748297143575438,
    5021126711316675,
    16777346,
    745535975311446055843985248149625984491264952939800610880751813120930954942161788492363821487236379942730506459211268085440023189088604977230476995364058905290742434865418117162864971491349181642688691075549381048678867659,
    208497052307897090501986419617465354201704994905242768277894,
    16777281,
    0,
    1100817801154755,
    16777346,
    538692447899973,
    40266517989139397545348801426662934817242147969048493443393410430187220768535333268522759222180752986407253808068684194968471377784244153952901411146228564143468957515535443624189399550185219182020481230488743755493821015538789142582387949145130816446531094602400862698989146018614015670930743129658275855384737079980139531825341793876362369134133961338060103308198547361982234389431240502768975082787695929864527223863791861262038025269232945563248375879685717669639260998274050847113842572936063705471496703321454678344209432300470139733498687956828623018198945402743500260314308472062677026284760744106632715119759729438945245025503081346542334010271789339967714236221877011782799758904375426880242117611117104778126293070374662044047113118258280785490952066069486981022329900189446060793375258365452224562345187470378561186661080151773756221466691484076092127158823949481839702046211653006609188727645684444472182168820800639832509590099666415383415646305608157930192558810314125158124367256543414807706960685009090372364,
    16777281,
    16777346,
    967776860639427,
    16777346,
    16777281,
    1568137136082014850974558789416186036576648162941810717524358,
    16777281,
    410098509628189991211831132095234468672536252347175404966120021236701639065675106783275323590935417687324897663583375562579779218259097604509075574043794349668079572564732778827694704803887031332127075982915351214699651089586961256908644887467595450354866624959424193217153145986542320310069320007151289493504223631748348459992599570499638502112658688006580866126085577863989545427527023818930107103700961148357516267557892976584781396495435046316192225689981629006045721174196744294439155135459239365107183582619649769624666265743150882352217683637701798198191291776663914492843512416201247416273352896457201636664206,
    1302440695566531,
    16777346,
    3974406635552454815037015838606248399303,
    0,
    16777281,
    113813781312983267197244282696387857582980650570476723143176,
    117442089062595,
    924851425520851624196,
    2681709430575429,
    3460042517542975789002796095081956858626405824057829261702,
    16777281,
    16777346,
    101060101351149763,
    16777346,
    16777281,
    3093839878465871123125550109382429114199409699650146779824518,
    16777281,
    2439816855687428,
    179424975524991171,
    0,
    47604833713887836162735420552042886566269383,
    1773741531238880176552731125980235952139476609005328678289798,
    16777281,
    10344926749781632020889472719158953221885086237299549745897136277050582453697717306221829806272374869252711920477571768490441617523355465889511195274,
    19563130463981763,
    16777346,
    500736773876557670705350977387270529641266516343917505514433962814029485646661309072319743413230223028505434747877311933469644294972405275184128883519264205995557579308319151027145744202305714279998157684183279160016407201647324286373387888457636994009101329355766757369721255904877428872995773641285465267325028995874177926911091407959731219888885785927838292483532486352957302095709526194504801437769326075882917558183518691958451640220105310819109458412015119267856098125,
    1206236110442333600636378185808402723625234657897588245692806,
    16777281,
    16778242,
    5038306580500675,
    16777346,
    16778305,
    19788762303633673962578005549570845574561927637684939948422,
    16777281,
    0,
    115586713522371,
    16777346,
    84255543310927989113654432601777702339981059861110544465187268679533335177362714111895527787118675312974826650024184645412456940928928844834568625767801353630977042866796254546296601335155089190099749699227054784868553299307489606718579403,
    1242987238371758779819353507117586052536347072171554258321798,
    16777281,
    410205948428125377870118998820569932526122871987850384015880,
    27583930483871939,
    16777346,
    115517926936901,
    21250602043499206330365961884642791789221251308537597952390,
    16777281,
    16777346,
    969701005988035,
    16777346,
    16777281,
    0,
    16777281,
    1165414142841092,
    1398785418727619,
    345698944439115849988,
    29648394111504841616532711622223872414151,
    11948840201621447394840458553008275204643288255743005852038,
    16777281,
    15401762769748023931702790183834107914150187934727461478105608,
    122389941719235,
    16777346,
    1496573250900293,
    99159846883313252971435534690377387455441065592361539055157638,
    16777281,
    16777346,
    5021195430793411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch1536 : Covers 1536 96 :=
  covers_of_rows 1536 [
    0,
    16777281,
    748649829516667405228267949208862004389813911544724291879302,
    16777281,
    12552094418473220,
    123489419792579,
    16777346,
    2570989191529510431167537574708979827757511,
    5765713128850237114174579766320244133250996741072144597382,
    16777281,
    64248317513004598890786952958809413487686160520494755270692483078021231108364984647202086981372977860327515825532633488008178732496983730100978314,
    5041192798523587,
    16777346,
    500547986464788886769144464152520282132459274783252530341433750502473324806600131390571403050133226397198543937512026605737859653917323635886469667546060417883707749182978147460951123507947365460679032575713293807907932267450162248426668811204248846132851020100726302348902787071360074198941265628686678394690722215269118885127488731819237865192183822606559750496560467596625681442432953983975644207685916214638399722073940970958286627238134519994467938120451606999543817037,
    3757345978531419902403257147345239687434285223226967622022,
    16777281,
    0,
    101052473489232067,
    16777346,
    16778305,
    3373965536956510954609678760560470457889490272603900638953862,
    16777281,
    47338510865513766407804112382325194405350182514764581315207915859356882328411576099711537183938110992163617455090611679137400312419152913830729124501242696937696327493239230943386419434927791501349343453712416542256747649713769910856760104343264937646444440493622896718340806551960337816593085087033061499770059651483235252075591846915626596515671513629313555919041741629085337644391021962915498067732022016645929847285431854532785108359806507506891428130695969726601301969084584214672308475488522562629986784529594736430889408223379583709976802849948529144512734579044932338459860506128009874986301773316649968526,
    49665147895025859,
    16777346,
    2200781443159815924123760519642538362343729196196590525069956958128885000495038598591456683130596046588500986002732257735659198353123138721845060029998374815302428407805302144959157804104519425411303329380690401342587640746205899,
    373399238501222185149635902295049059275807439083669494464902,
    16777281,
    344750634688763799715745059560351855730239321943061919029099963727092394482247421866078420435328492305862287361555874655593957343915956315974315530695347974421866782430190945842060202198034214240854718599064674014938167504339315855685478430070191864670244471111700288544150322992815990785362866254467707081310188307965759774601511769357236595827238559563736093388745513279909958607739897689798278619403177304445087528060575898700679472069727745509350152775843181157176443806415126213297295458720340764576652609838697823248028961916983438295333223441769678606037084242472148966489340590621599428752994883679393905010209777848709292193791493146603757483955725381363244880159497593595185912109030647830700705397533980977484400878768026546276929067318601066625892391389291009384461604753984054372889176761317034974254191934431351707275874347509753307523565619329620939835902281483677853302478778389098990267695185104078003391099672128094382230598312309125629176532281608015040120355715833787501479769493314444738994347614944919729525258746097945540182611164495810397668150944228222915323094645809375103818936340901603295481181163649058210414521171325295258791468997689113245078852180569959916720285975185386302569341686352405075140469467225534473712141536151100975447694500982848678359817505909521081808858090814439721167013100758056278972273424323422056021697325970718417221553626260032915782770889018648703146607885146841654135699196761345296045818175726139978244174779562420364697293690580689629746780078554559961293918101347652488899107845191424581051444015139963203414386003909381995785676772422901008632847930853118166833730545619044865430361280948018608077719955295858596187528466877877641350061107473310011958667103579251983808500642530170603526902135611477488581460899645748103284755073462964227824881821789680004264141714909245285243962719201026341958880842700298244749593723833385787926759813519836940692251795330375164395297000508558951749707081380726306239909056046827499617612712344361959939970719505610302695013290982961809385821999827822372774452076347943010225172753834454439895680068303313550063368286457643189737622095256518833770854269715552013609334463188445204386191215842839655120708643477393609856597688128340364153394857824823336462974638223082853977280711646379260017565530935118774243395003694532450928587178644142028654919408681079981261767502537900122585280957954448650217041242559661792094502575460749439989189140042307612103228919012769512156707328924558632969661828627895142246821124023586667713006811669409385456809483868666387435195940888976736653942214694051081304793984182141608425026278326758767287656373490624579724393112253596302383256468371844151388099063091083291639991358475814876771305702847012049229563200004159521153155035249570249258127813397986967735194356059423043684614479391931871410808986542044929178385194783480573797673179873340637342320971287439554886090224677651278982917311117002788049251307012330880090379559547389097164528320645222106628440603240806898488308901239460270583199492508026343297912925465083882223388674483771891956850948980982912097768404596470790603411791162025958987654057424425182322294608842971811576312463988091485645941461040850762927151168956662673581796000241419830267439654008713197704642469542520148698851620522983946151058971933097859764794985921259802926542146561999270416252216082719580247031284797735671449791722805709380165892383799532230748047877858799834037322862118230739317505614880860957952408851921105732340838026341654181316182485353768108870211969392445988341427959967651725609743032558956041819856118196594006677490950166321267330286722331994912720194066308716030532236722582894570248665960063573624497512881994951314819318290619912554629392869841700362005888676038496563069856279326871629534635882942046477774550620082135216880018526043633612180416359900883334504920035957579801843900079029287508314707222818841815132715312178955360512486974356677292948868549646713369141667105063584109157416026277176352100166810205412932999592637380506037655210575713985313144445778133095913194253923694339013547913636720880740469514222958473960980435547112582689391855996306804994195280234963670458007629653902957761315692859423260928950975875055654502732890194672393286495084791294601267874799150003782195387693527535848064197225771761298829878288504767224733351921705049021246643237761658935876651611798250997753220394071944896222317155344683678066308270508997829746355564071563094678813704435537470425618866911149862235967574909665856408777294845100296191349398972986966172894715334582376976920251298852185505234682311264222042040167424763356486775412530063849121703258591333471414449868187437266478407168068886899583133741174399269046954449681834694592172860316870622199633745090403984356320102684115689767885317616021766390260292878178430585254870965580146741984956262969536024764407801119404003744402925991318084011558710581794189634865825491962254107560556976365232456125776705304714015046479392049593813243803668657146789059083653083114883258893202749758250752601966146548133281846999437533801167135775163786361109062665650911202843178067606218806102094120910575133039533525602471550847394083263579792807880226430065278423905543155300439085778571971454002846946562757230411711930777112205936169536451197096190305297039145039052668835256916426990247053400245774693929898379004704720330889893839848077107414243609237268142680238999104792139465742907213132896727472131059901011408285480751110082647380091750010464728594542314015504491070038776404393010841260383643335567695174335042666004509349638891377038987897769961081716461134223542054523554347757916738966074926702827183307706307809272919652735884276170470245750470419878956336148420781083935657491015618474485665834792709153303308483943727518247711033684028823263746683508226044789143430460188214304777568079331621346630663822007114175060438750918364161814255363990751701102314872417491071253549669613237008613146038039047301600013410354615707940559333498740203625690164647752707609398040492050727674323805515913795883261351976197722336637531552368086446652629827874963963778593742144191783311871078079688429389468022801408622582790749670922077039391051307838879328544768303505823571693880204026341603984489477449690251867998518060988388073278536800950655420536294351050981690542900454483487490112141022759631046866007129458579084993879269536653653704803898282938659686221758980858189696358701483350820223459769013495520700166696476459336474808380152854182501357662715743156906330166647050115564660023522994540115863255575456880500479019761944330753267088097525822963892140988177054495267924974440373009574560871216681859092741938024565155082625757317138201616525070832148905083836738420056998516653537595618045414534000698254375553375624160381038626970982882594909435482013211543978570754433911731844124764971049400872492633336624818615555887626771104057003246942836520885693514183721178831407047065213431857247553876494783589831333715989595626006526797015406739389781343151747854918718891052139664318629238390350848274138389377576409267355062924231155223189505585198521905561018953537047175756373888718497486023221627015158289431897443578167209253137527090876037160475715990762812325610382828648388376494417433406355616880864263446921972411779717205794834583465682762776623923214324650966998819295866325123645821290187648112914669339642678665678306954461477053748780920285730479585810483925422289963424613405913795669108488741733126428873511807015722320116258720181118065704331316058396621503657835955084903088960164096877187958058780068832598960887526417822785134320845269231029342528521679175590588863673623646034275455286823807488163629751575369508257288034820905576157694558986057315370706545553988777065563116158965849095137995371455048137647590518038956791687635092472675434338494315471638233736965586902335538144765349867400534070765324501165278966968439218753002630999187713117699700932825560431576757878266177234026838542472512457290772831628310340212960354570452765951904514435661281049416373801381389808541840019881419828378537075019842474461539436354066868045416074673463938093479761961048950687735997954450288592854348783026805542773781232234990508129268370462472877244962857010137891240853842750180200915672592848679346631604546823827172704767206323738427644568386848938482470937440164862296397695492111204448495003109030356260872299855030419832144473913041837289530371849836682210693716255534090353631901121385711300040450615329524083270781169444424827419346225417193370595858340326784783235418161847316900915929998332537283147855703002422658789977261626169808442848449568860434907628702539635642680552955626795565756524977152806991028158533025261210,
    126925427183811,
    16777346,
    49671263928455493,
    0,
    16777281,
    16777346,
    121565257666755,
    16777346,
    16777281,
    4053804841652477281448594704730007455097029627158477177222,
    16777281,
    978428396310788,
    1312954876170435,
    16777346,
    17367306659315905805407858406826090451399,
    452740978891456809868560304716792135332248560200422491455878,
    16777281,
    1955898715372187870454007247333176114215564363111830896280072,
    1107002554060995,
    0,
    125619723571525,
    4367039965631518286645886282358683383083007927245334413702,
    16777281,
    16777346,
    129193169916099,
    16777346,
    16777281,
    3906267197778059655255069017410913376000394330269521314182,
    16777281,
    643970770145540,
    1599721202258115,
    16777346,
    125680959741132504163436070477840677760684487,
    413837826356538721566281610213903924441844542772426303373702,
    16777281,
    0,
    5046896515092675,
    16777346,
    216386069459438996246434688880462438812052227370722766619560808274848524422946791006238264004032393795652257348310004546738139785943758666509389105528190061117370570551329967332696069204384161009673657589470069519481594538783103645376152949748022874904906501348854426911051847652826332892604325833604659391393516315678154317477730854179462764171829196592100891876903035855518456880980261158349760315902113598985554783668295105429415287301939110733,
    56654084645865790960089163804015261893289652929798606864230355496320014692934517101222633433992977544989759768691514600806184465529154221865462428560275471991064638315495307614995349815194792324932080956271487468492283943182775440271275701062798845012200241506710136711368549017463031484935495128371930989603099003283575142443969527408355344705399498400091422780479406594464487938092268978557602262244829515965655577294564392779039135536716803023415282768240302609691499778565820812965021842998178764113458286902813494715967239447775741634831648498773293932147269288195120284267600577398110683910874428793099524574085063120316041973019124542339335149467518911701744204539253850703565446836832449683768016506587096683696272791798019419083121663689001515578467423004256048284659376339172904051014106899226541317531445578033054424150100200719660822188700453295526867228175888865875334404768981566113490427761248907368970338156149553077377182891726419741128685869177297804529316201372668478064269255681873087073688662202543633851148,
    16777281,
    16778242,
    101060307509579971,
    16777346,
    16778305,
    207850816206397222610640185558770167567083042011900207464838,
    16777281,
    385637172173303803445400551489662552936789618629331222022194016145707985318897400724506316521359954722813876952909280277842220163411419438754522934527758961057707707963351413483064928292335844544252983965129319086146236055712190350867803768555559584348571537889909617968098904469762820289118053174328217650855554910106890493537944194318769888299530433471144224124761579319436058355136168653119251482509774816718240008598974940356726678700659729359522484354190959704694276469729687830159381288635476478315935199756584375075783427091559653605671981388800998456668002313028809604340421806582813259372985741603797754979946713161955066330168538094780231492887438,
    8505822791340227,
    16777346,
    398293511674557374849953836874547036051132655718973902899898709426399348498186079540443795931613289454971392558643424960865214176620730453571379012864504130523407220126672335970427927056729587144834248098155049012963988239812780747,
    0,
    16777281,
    1829808250015977676688482055836356911387620034361000936374792,
    128437272449219,
    16777346,
    1704174823674181,
    5491458802173998597801021839470628435779242374479912927622,
    16777281,
    16777346,
    123626841968835,
    16777346,
    16777281,
    809470550420473978926352689538461670215413024024877938540934,
    16777281,
    552436376801540,
    5038444019454147] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch1632 : Covers 1632 96 :=
  covers_of_rows 1632 [
    0,
    667541262734184779773745927032494117319,
    3463168596188556395702944271139420332268072918686172742022,
    16777281,
    1145555477316413604351039773893536942229514611166196147454472,
    101037011606966467,
    16777346,
    653935060717893,
    3870531687165622168892450639868561488497071220157126799294854,
    16777281,
    16777346,
    1601782786560195,
    16777346,
    16777281,
    254313588731706181733237589158405968470633454449353671344518,
    16777281,
    0,
    133728655380675,
    16777346,
    41448093655853051307567776295617263887733191,
    1827162540633646934791428357352482475521230087806403565617542,
    16777281,
    532881369112296435630730889260925635848254857557470653973259653261462382829296277022793092198573679425007630747639626797260454475909399762585076362,
    5046965234569411,
    16777346,
    103059334325192590731283630541279420182933745991712506400409733264903645284720478821984047400678627156729673507988649998157083986426644005929239837948914129686404996043224062655875918246472992194075997893752930826580299341801490147474053200317153627559539128863671684036350673700512033933722539564379157883842208090813706755691597288563212202878094925761771174921931817171019069957270548023782530660485958413345780076365241985747668182365081695896436187981,
    412377383023011301058971421494881600720419220676923348779398,
    16777281,
    16779394,
    1918442185691331,
    16777346,
    16778305,
    0,
    16777281,
    223964637007755830346105296801814395227493818502298038426673284745683264849735474832141981244706544501616689219402625279152695540554241425412698562713300463408788008673549344639945638626961861944790405561303891185054875705645160717044161613660535113131324626063866006364788602916939911627395410214588729422416657675944295031426041210787926436800554073778511365685257486529715220132205844643045649672427220758880542473364777180885443037512252320833423825941357497465897154238735556508781803146601152174765367717568806552685097764888071505161642201421319169279464842385690738291367791041694273150862553471979686033941390,
    179453425388359875,
    342822754649443934468,
    30752974897771428827769400323869868528411475861448424868192422363444299576878727880415996888160072475405010068678869362160124729021746190494782468622481089046332442606333619446549710455612516012580694831616734410716040801416241867,
    448657763107831753288280294056764029363059482694935864443270,
    16777281,
    38888185531169970769771609766126533676846385467304635160923767304,
    8509258765177027,
    16777346,
    123921903164330309,
    7770007953479891372766221858706622141333346216147855292361638278,
    16777281,
    16777346,
    1394799789740227,
    0,
    16777281,
    253531700211729218247748164962039624848666766513610306912646,
    16777281,
    554497961103620,
    129880331129027,
    16777346,
    221815988129584971121251228807215246301221319,
    8915877135490333424404869295596890873650477790878022795654,
    16777281,
    738732556463044212016617724011681813542048598954275728556552,
    27558916594340035,
    16777346,
    1502551845376325,
    309035071823766388861436475795585336352982750228008201650566,
    16777281,
    0,
    1182250397864131,
    16777346,
    16777281,
    505709185936872198489078355955317959909698335808505186910598,
    16777281,
    2444489780105476,
    16777411,
    16777346,
    4607763890647930502469233370701519034102337991,
    7146596443823794714343731390309988944224642439834492764550,
    16777281,
    84735375498557776786912771702420788949195456036849918351961989545961900716330452585178583421666277461157449622992782680179250218801644391228510138614410,
    16777411,
    16777346,
    78050221954280967346909604658423837822512986720871025992282971334254545139555209648972062228478730565988453786747010442173484262087903150323127357573610018217511500235157466276985010892568721768038136728050813624762362778289382938792501032309989827178881960982602443375972198480729564443902361309773593973429567449873866444387544896036783763993787613566617878277725907079485069828583286043772551315907905926123921380593002488628699462179291084493041148749,
    0,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    3463742880340683002390099368071921871405479362990486618502,
    16777281,
    68599038949875419077692418993064302870773392297340338915209265702485331529318253116981082732223038459392753568751023450510997548509560005058133479975815209728258352588233344897273135801113692653167004346642942707329371666298525569901217441150022184713852877501537824531179684487206220770613143582655302924455019224696098589784943942026437269941841501683992691552108595874169924566025565010693557675609602452358946988241266611310705327747769923314983622080122486267365923296318243583887736211575156431094960832246523774233303324171426977364560330368738036254850502949348796586637218915104876924785494957656700086444942,
    16777411,
    16777346,
    4019771515881408529521664705960507349557856466814625940000009983706966161079105617045115716493003385104641834640398207872917742506250629441702802437489437749735871306438174275703600083175120550564025782214485736933198355516455248587,
    8358557760507900087755662833986770712049439562855155568550164752793990,
    16777281,
    19243735073333260870055930539291742284320092622072335483044360,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch1728 : Covers 1728 96 :=
  covers_of_rows 1728 [
    0,
    140119583494469,
    1079093217423735277607695016660950335907695496837906932203910,
    16777281,
    54390614287501617380964859588575187569452891891385390127005011579009615209095426362937701149477474156003180006510056337294629884998977894261314420500876985414519284278676822251163120546447243048311886672166738392312813320387227476292569824303421810513956240915006890122703361268365587110544165986826104701807379538451898913700255081430270342600942430987832815553125990625298963988004140845762526002891110321784718079407982723059693185607786688982302818340408440730161756468447674347314960050476148393464897018355417124121250058495203095720233631128344541338505623687187744013819270715959180366609573118518780947639995494282416677671092067705533133027652764952736791437525603159780921208091129099202621709970440669966514895951379644017055883578142763732385800838221960096557359733923137911229438273343890862141464608600621730314381510533566818564158660154728605189171593236742052021553257601534315385266758320240410611506285591281913599300594058596578022649688521824076055197482475861157369175554512017409972151090482282825774648263555303066598866251810603540408279459822196251804332073682907129512758692145950416289302644264363220237156459531336341786834638647345608815953315647148766628609391741751102970254518681520971300844506934543101270431241067411564565580636066982285644565714965840834544895060219070047143200837425253751887724090652649327899514004772075353105828191683163489077045646833321545762018018297117368149872575542754797766727227998092727466772147403307328306974453431885076788568324174235704624367371589674276382561559170147476616436060003115515908032297180157678256107275869702664873331294724497606220909508503375777494968151551734771564032193360780930413586751234613017070818198631808258393558664410580000514324406004005918197628451821852549056949191912340375212422914359361395127387601851711149166360015500610066224266942361733879217001451634491014154206541072412692895019134183644595919526886822399358400684640927217386816237758206348835247399218189016633714647373751207519361596803589724982466874280621364611640141255045411337725468385254648730105178684948205517207483284278516930868743778097758894213934186611013133439903732803681747443912594193129671002507424505202807368156897524822591292033857666001695183788783416477567500063858361837798540975823159538848672069621832932116700188366792095137771657673739326863329043389698300248205852163953623172211283036744393109817236734993616942740753438223387823056213780060530594379721813575606466739390610756593749256704999369479654005063630545902637200976953371556946018355945691946741175140653435408209704051354969924934895052375292934503968948592811482360996839905674773058837219819478398234785936724994770877440663725727502830662630370845736987996173076117427072187256615579378354071943427712515425355848575137152940339245765399662373247706335230264982761612314323538007591734115649102189890804161139782041176070572754196,
    16777411,
    16777346,
    16777281,
    48885814626635246718465740954505278682929023451818430071174,
    16777281,
    2440023014117636,
    16777411,
    16777346,
    25492294444335832994469830006147886495060423,
    6359274805861933310424967833675137761922647498006735126918,
    16777281,
    0,
    16777411,
    16777346,
    773300842139973,
    748655892074904995019922729092981086042546211477510149931398,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    10720901756467231814696960203131359330581921867366676857222,
    16777281,
    38048629127388618923248154295596788720104873836842068312722910321276481674297387180589731446435263816707904463155840111223439114865748852991664340846226455181377477682978835418556593558350665072588990053102256249812948495354835691811854446047487609781520982457775466482831779510423456172010799123005151441721383297312638167181481818491898405119212821356934560567206147260538728607526130917320290150927795886980697385149032231195591580656792931582192235123898378168422370280724628696466281157522427765607891402182554204822032955480456064446297787472469406976323146926776397032724523651419241557042541272067554252886652542817677431994014059869615689955051743876576269807796015572670196913872884107775797879918457971222802010438376345253985756438874044888169606009741817317057871704577620603193104403514033200787932316643427855758180875722691996023763063477526557326790606694188032764559795960678158426218974053256584745835506976456974614347317952197762711886266938950424038515133983101035825796989809918654172482940239575014053937908420049894819914272854259312913309977517187414000730486036371688003454168734404942052767335666302340297958289861039978932953984773985750820125256194983472451005118455044115828611360069226245438724027193273687813276992696161729416437224541492029858556401940918184464492206681855767090885672805066391464270055043798748101605413322677056463696992052478255439213536656728652704675293616481459231947244105915429810733683449095847503849398571038017151132511157931671552223741265924395261922466095839968039911651696277959037333509041674182561788134350640114943275597262901393016341321335069685877008035045792064251840890783313218306401295965330081546863984813654892849106097882926307276397734521542617493237732906956127631361050389301753907730337771273665964622497254004367694397590316152409507260217258957764060562977677608258888475395934216408306663360404395431694828116405219050634586759019146104970949758398366108945877172833797075026782657126621244551695141842120621554481400574605017623821798671191094430135887324973251095186172197007813355465307196417546049498786275426986507600371475888166095652564009190534458603529884743000420884426741150202645460896331631150468752174214496395470583420443765370045653343841579748076597712972828524530256090054276246532634857180386832843022882679536738598234937358333089990358691765873961085811620642242845785021543571153738422957215180596585344707078140714095997230667693296322392555916791440992644583805047187028132932786422269403986220037041866067603237915258452481885107599987140817986995170486102013259147021216529621470435667714702137257368190870386874647671914470267378341642932513075266184797535514426434304130107225284959872589699177498098222673802322263549688090968108511430692481362212062181699803366288329640390119247986311807812343310541490567948549450491593494489114484987400917956556532261605235158623939172369216565663486622545405418535569080485227399974121323827243283668583237291590505743280694032218331626091037490248946407793870132868342863744594631247486507994977819591458096834459226351727206366527410452561659498939625809308439770854224361229925923437741099238917427510890638384458836385913371335993065736047332384137323776282519718446062303961927300183497893066410322393182567565522073869088263347344139025320951066244367700255996210537888632882360684504048803480938077538083682213626302600009518180410325966048253118635025637715577046592806387976437753062426205134606224015719340603819344834783971688548559506520505950425732085620387639733808735349215503830871210750974709793750977298048785667434369770596732048986831251449533508062477733391780019803447377658859552448502208548809884871235578131812502513528374147989585805987849700870492155884383375124726411449825403234650161721705551078903876378865305094977467489288978998869096174998520292485657893391897121662596669719708739918938724245089694428755044834951285209307649718633876386302322483592757119041606454130132288269565267314927840398910591370756704199699134684125620648487535743406520560753076295446807406860553612913041141213634199141993260069747956848529625626824765548776865269868603246339594593968958064386349226789694625666244904783330700377222780564847897099706419663733664339300158703380293394603287958,
    16777411,
    16777346,
    102501573717285309977081753431171162114642375,
    0,
    16777281,
    10363722378616491722220662102459264258806056981384617912112811587582284192144793162032459247772263017226187364356208407325483524073944805657381257866,
    16777411,
    16777346,
    500926092925351843452467969847090393608394738564285829339607820703592967618580920584304776569908385199613673818053308558262039780518052686187061987154800184242226462870954115893854570032509042631527985644763193336397549732574114705244342863450696669365136419299942443517935475417015442433973887532907559834775493577108848818897571059581808656887638580755000178536032988777157287185331000558985310854970624836172354634026885357239033428854708593972276476844944248986549855053,
    909588504622860732458416829094933169510127654823429612274054,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    6982279692468845453024988505425175277136875422486127618064774,
    16777281,
    2140958671038600508557713311286557855866890861428226003945497518594770555947052407156997908659175052641829930636452409642490483989342598131902188343927989599379420411200551161425738284408727935218580704629112195220552712718854079168630600086422305193298493988786405122977342217089815272371136674729375656778005717772542807684093648664385493887373314663594609573344749128694081164096828105049616414846733364213763928311093479192205530808181000521269123624590049488925212182656630541266020147299166547913531387247319468910721667829826138318190780045885192046508017397572963164941830959209662959935292450106952180622,
    16777411,
    0,
    313271542518487090246567883935776923829952419691521240882469292329258903146079596077861229204849856922937905259110127821305847690973409544216410577094304727091192633982421123735339896083698576984597703470609969853844910878498309476415297390791794746059,
    10345110559675798071892198337117654304891787422325689844102,
    16777281,
    682800902525434354575679474403242792048982565763603205137138184,
    16777411,
    16777346,
    212561369902354757,
    10146451602820092667427305652715000884007402095530492330374,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    1147781024733105303697078617911388869549170462938951342653830,
    16777281,
    0,
    16777411,
    16777346,
    946370579607495286650632474497489092093170119,
    3138197502279766099489963285992155178295486716251910516181029031852247723265074401765015040875609383281186927595148295264891319028048232633893352643310258008496580866595714494629973829687941458694387008128612398667144690515744157804703766763644555957756900759080247041373980012156648634333656735168873622066601010991660011931021175805764913773035179968914879023476480405277379323467809284579126827027762205691126222329493357931372955909929885724060913055424049336561215985514891371033782903703950724630465701857206257851759127605176361180887305137118836380430247168089373799847390538315202492640178621502071496319328516033248230188807227521349521746004324801806355116277754968990518740012048937450792340391375892212723614051734745253437151025919449593096202227931553316535090196824702227346872411516753021862308746768406167046270042652492306620410312820716394896002068542022114863065520263383802510688095564680224800941633450845094620895529940177330552177763105360570443167591438913326622726684023023174844682155426770025403652760332,
    16777281,
    2407978397649438730826662142866784578293470229063451442971144,
    16777411,
    16777346,
    660325972054341,
    141194726280914028982083146653345441370632949183748834886022,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    0,
    16777281,
    16777476,
    16777411,
    16777346,
    17374384806434266963156106400916322668999,
    48897569652902272432489869674067919357454940910829296451974,
    16777281,
    85542750326939257895610110824820095285969850593446238487608881909205405565260632262413223492151146988364700065572401461191558521353830036925627581066,
    16777411,
    16777346,
    238438770624274485278672777122362424719827898325914584012283411180632714007382768787992879972744794480536580644981395923325840440258006655587236893280197366962057082951257034773979875182828613586036057443005050532619234980748811103212492513485580694419661461453434677990605733819388795036828390236765523718506419167535705305007411750277602828264762626408436830196661145380196131123274735231930118006400173586851952659006218682953941821268917595119957050199876429,
    1212837997681023493299709701150570378132297749779865239957538898310,
    16777281,
    16778242,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch1824 : Covers 1824 96 :=
  covers_of_rows 1824 [
    0,
    16778305,
    1333424073695834747400116189284689738083737798733473970684294,
    16777281,
    5539100345049565480783367089117061997427319490612292915786446968187157662140730354253254192440708424105200142250864195178141732626621436262587523562024241786237064973430131801104163770332287845301968717436561136268708603545761671955165670383861308534139362442692037161320473193526602753119507284800900841858966981868657405740224780796151660621526659895951691202089103197464542252592664586081404590923259706104766230875190313571981140446189847074095844134333902456482117663493648719542250440033675039449558755321754953951424540151451400648651487071753864226322297893455429686347702878084755108429771340355630706637202318,
    16777411,
    16777346,
    1842500347109652764685453652717767854251110835609635392123595412383808132759707360832923661333842328888777104374986456076014451633720342587694246383549715923817437463371593978789441964029046787359042007488336575851145137120993995,
    3613957699442039921544420148081509364874787268170658906502,
    16777281,
    209372425314074482992940100181235186714024835486942788354568,
    16777411,
    16777346,
    1335632303493445,
    6939387394787966838484306980442656777418775782429193961862,
    16777281,
    0,
    16777411,
    16777346,
    16777281,
    24176149569605383965620482748505500714867475475633800127788702845869304378639342116464501986491708622072370447952769518790353334771193379017660394950514001248704334871574868450696191328985446678837378409344682995219807147336105950878592912808925115545370775857514848280126397351405288207902901603296873622569689544390873609604206018076603957886997919522152661077450307583809277186641078130875063066888712816312521798971511251478530479397779067774876149221558621934278662611987533243238588445192339361050666387418345241737526408776243531125630696665208471952058227665562418337088277826339880430534592023773044273208854123313364916622979874019263063873699479504787196599964403437853157686823531045825985170617060403317163200439071280046537318198298855893185585330013421923616027027656226807381917252474911387078979348628718294865557535350305543766374957177971164640984294627027678729694660505537503500368302121555508360980012704138175430701711382856692167489505495019207865542206767953722478250728941432829725658636005958552637661964,
    16777281,
    16777476,
    16777411,
    16777346,
    18842304385399285807329134943652020358238663,
    3020105399896322673518196661273788360632985025889649590662,
    16777281,
    2189766900623486239304674328656006151518858994125387032448855341620828453715221834290791427220033564884846499581698180299472157233513786501414439174794,
    16777411,
    16777346,
    780310228767045,
    0,
    16777281,
    16777346,
    16777411,
    2330390490312098193668,
    16777281,
    6578234019540482912974301022617367014635073623597569311110,
    16777281,
    16777476,
    16777411,
    16777346,
    16555833336535881913216340212460898243015,
    254320401878122900236549083079205216971771793964349545021830,
    16777281,
    4209171603008517793003227644909334930015184139115951709913717934722577307261101882479964662648529453801994764289436669486666819520252289295166030474,
    16777411,
    0,
    452043120797331047344550296697173371947937851941194504789539275655650742837693660547955217630137624752088185480774477946981254816850648408023656886731728617374853966199406808640449572833282659440950289832400423972505610145052060354754659385341401489670159124322585908040640121343097909298664355753998327175124078387090895731044624716051305692030868537980086617972970443121730031125849569355721879722169600047862490191667459128073037880597398761438347240269,
    11103647481907456135610632663893643257787526318847200100742,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    891730229821373051091284388212569709751041342438219345592710,
    16777281,
    1994224271634533598303622356899837832083983075600465147947489305116843248651309218724057069237606590712030670775612489084756519759093169267392365047393829914008912524718965168694571618530553015103782525552547361137704786639992000070807444425349425057941197387874403622084912990584143099203532205502969668290640732496665041836731249881165628526116302053222940207963963080077544407884288133916035914350347047843119357920869917638593466432712895998976157812728869825324573291296200894342749855619113469951970691423479752103909664860400310485716704319467283777948381549571929504675671646142553028990257906321440695182,
    16777411,
    16777346,
    353312247563640596317180446920517945409510920986236725680029817339658312385990431602693220623794202179724941937401178095822361644513830242692909752319889255948364454227576458165902059000687141422332091519163712872600551154379,
    749442072073951636011091383375898729194244292233574179963270,
    16777281,
    0,
    16777411,
    16777346,
    5052875109568837,
    790060066765975812490601393149732618437284637765734519308678,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    4207540753854789011615167441846065559511059347417358958982,
    16777281,
    16777476,
    16777411,
    16777346,
    14033949419061648853730489783066701091271,
    0,
    16777281,
    7817819648776482426878817955986981969890720870718435754017288,
    16777411,
    924927298420237934852,
    8516268151804229,
    547539345019522932625279430061308940517194200278454541255046,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    4080525398549771083169536171967134132847441481098577022321030,
    16777281,
    16777476,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch1920 : Covers 1920 96 :=
  covers_of_rows 1920 [
    0,
    1349027432425658879906842373555269555737031,
    11060447423883652129969995785899038930519852041318011273606,
    16777281,
    73449667629975593845132050132995180172834352718865873163708356468187365497953741190156182430811073081884421415997168244335258713395253296707759952807773032869325242064627741835523384299516442673218852190997845388422038748590798900425565239613994029656749722165219997453242153257055813484799056513855403992513776405321099401580235641758210089413876104840930433515561850633149156477638629237540469640525215665086282388661704820110589133828548006506320158697174724954580221855092611252537400230436229492915074164229239179185844337358345378250496239328595598195747547881821750963046033297448374397582025787869573801008265620074316202389113744670144807661232015262411468360253056487095983150894231907053214544602319723654327605113410020739897995118391889363103145986554473980483682857130350242560322861399532200794458796073077842597251023976285941382281639321518433175705034672003385848999302615274271261451769016581572433272124243313114815327829560389636481527205477786843304027854826123992557190532719537709829695156253862079382624721049781268167349124998340247514815277199407984090201364155529756117105357178547382740591775294767086379611245124913008258820170701885071888977224933073550664793769265815436415776008476416194573472686749770900874406407768049154428642878116791979408902398967425521795448545222800146137424406956472050933099755783573164007365651883460801132325053098112731200763351001603834177528268838469928228934361409517157015370931022919376410022548287640201633438516097939806202413463231480236879333234586202092867453113782288250622539317190839303773809077647203554129992576039341394175845551882019646661068807101181593827448096989470475528626169453973909651376671172415176194086526046497550634628707185328403795699186541524312530773907344725446300886483327341725491782997806395876894484352883051027086962823783738605277298887333043777795382110169846123789621661899242423595261559596181332504681315494834567965073893547081574781972047419751456303691060529474375712432036579986487508434335244194664001279226168715628722120091302746229310052037373436687023394237623567842432672400193488556479792857760077924708089320434022968041866039194924843414311213802067855355787553083840904283726393959157775002608135980326305091281999222175728138433948387323572017684739623187884317292566182004770401064166953277553595446867958537600033680609476190729861424734502320633691703791607720263904086875645448257732102119235749994757770400347157339293545703153112179371808990399207990466371709439236105265057687217931332837340109151464107598065645041578785679745814851990664184804447161971467824495769571087098286602805752795265901659252348689467957155819877522354078974916556562046336545135374282224959157680759442797435333045706974113673135081108323011117842005044781950819049909222468561399983163587239133792794043558150009264566659178687288228666570075819756673290734541987140564394067401432866729757442403175638602556764167221967587924479552151536643882925523816503155220226386610859320425737141895860536583972556637160700035409781575361792061678537856143067371404815050257803171767433355684932788984321830659714848199377353670822677544572503997190348667271405872192093591376455998006521725224488883481845091799446800622515949156495831374995835465791504109774246188110568253625296383180205398977885989965405250563656598619282079076773398171253866031759813326030029563149751392737294896045496767875112932927717579809263414598070760957146511808525542569344375770209843860474904759481676883975842809308497321601815912354629363301505624057782229400497723869104972682873922238907114791474724726323584867305676482617865538735531879332624762101925046350007070263913044869150529620506558094394948274655524906005482493202037213253216857505812269305272030067188376837825822226905407342612502877505753351265641422237429491587223988103536095899176197778280510735531095075828050102015482698868965948870691272205938820362486300750267392322433565093772476416803431280078510438002474738072155379635844496250422461487504964020652497081669229979952433081064951775957528030099491362608974362313873224085747529966549023947041514893042437090827447289397826700483071466432968389067770635219183005651587570326163764441834847885533111248214203353793668220165563303744720341669445481553953086870385928238005762603842992500013204287367929153725588684370083083903906285303029307270040638546647104163484961256488831533058319680657232305507089198688586561575901055512096217152610456589427543110819886223586576489585751275282049470252198117054518887359485283846063498488841729093808544068136556137152841605810551057893978487644447571576367245303366023886033537305715359550462353174712663670152511226435816078150212108967012985750451171861489032445714121999414250940632515267210816849188448480689132378408574041977498469682314786546498689738861212805547521626639270273843967687090837462629079901169287143140032100776568826785668426501667929613614413123582402337132891995877213193411736417099871798072224701880709892260361207081722796648608644097098663967146041341791468977742656544735587361661501555269776357967616129409243598557442298988888213912411868006898489230951988583356461123047735181708707941470732145099416668880308627441740634610558024968648089881020523077786139292965762352953678057950115581565302961723221165625966975166712453427024821984426078138486663541457173572553279458841554620485903320300050751710644906227121521026989814760870257518156260034125919184647894198001170238755282092970942260193049392423339726173746550600661736529460597451707962211271908539576945598392867929554434135780677041431776341864250923636988528342335186081327180689489920258494100879017816268696765625996885298835139228550974233119040831600460266582828857546252711870506615883821064600062232289142197833308311003334662959077713655295499354505978466220482570002325058021312870606048338988621415003229628930783301178082563972320888849609397360558106348936036373601594650215015880585032158541998128157694978743813558342901727748893060561881735083151684052253941394673059367165744848004001787192466419898912723637452623019420145730532089876144603662707196579908333789271885175283929965242271814727665913085112960823742848991011789613994352593935812020378502697495622179167669161868290140631602270389023408905636291727609061878568934035250097066456758192215801045328987090208478260814771251129506663369406561338635456470441912697835777294748301255076618942769349602915124240550472597159535662731396252946860889488189860930991207161871862908704411068081040257719222634300454644325445628561364754859798866066117331126637447583754497262850167410753344550546770834019257011795579552994993860547795271130054617849156920743537253320327997811905257844162328997444337504821129478374533659076979422575696684082963146659771775670212185905351818897694149514376694161568855358904303655442731805870468258938746772958676056733838079347858221082416047540268475883623868349679690094875754248088668859046097160130219901676816904420082654281150212730597118593699087267602899257915458017471582257102754856859351408188962356333607622739606353825355703076968987901966401994319375139774030552705188521886866924955435550965999261060761356062744609092842401433179082933886811822959646846909514001593629571283452015725847933339088296587222946078918241606210243954472202232668493959305228493858800381624112051042732081445888397736330874526780834811929386818952475617627450244331169201413681776888486884860990198294030133136168467557027502944969771140862293611193549764000425925371833901479126988013348209479820193679021932671333699883368580276519944846326165565920896636457203841300189604449167788045573057530217695528937301097913060123968341298486026876783466417582334372460402755747607729593568596849046150924707698865312789019463034473085023387600750710186940275803156419097472989799608887317873092752107946509209598199553412843273468170629215109369181147761817373393591645043871194858809794884442529895475299444294683137439241242633068618480472677164829937937836046475881685861135233129283259551765071735985933668934381104964492196424999751939163876911207896510583006342196916374054215850919260227381593153740492444487533183974706838848659950259002582818576476761473387408129596977055131417977970753807188610033779995866901704707738529777510332291734240014264377843791376242101986675722409083399520690939019998525407474584342759875090742115780033959116932815164110493489252745566761538404388150977000106662041747757359509921887644798059791893641600089424576081833115169008264646054919936531394605518565471518429178412874102503918208063653459707803100762983975956159981365519272300544282559058517536021606490781648523224520404641568981950756394902653880915676415811996221600930766672640292634460120992572572517734498833878222427689601824238346111636392872331204970661865329963002290290967090533277223744309928375609224374860230477072557208225148637006434923145886416147163447583384320050271939757794757215275138980138472764824550830776287056094360861368768713089548561445252575774387306605962763001983586466902890877865435580371124200117694034373433133422320935689149239001370780418537402204392645940330887250313233811880971135766147534119485996830471068371015694245238540774308829316965692878421285517582324617820662568433180089961282587328182370989699178907603016802626620739139498774270153308141490987924000201628373979583726695232907018659801010365595119713679328080339714937453409092981447034767462042529764914934098620865874796284296972426397535104512925064385385206569610734585851109784451817046240314820890552623659405578651847080673470209554271138207201404708303646167723037336321273181356953462623045818169683788243605997969503297180602639507934272353338154766880892366167103332654091647384168343327523243190046235319038308260866051852437446912372622658062630733606582741479332210358042057973968069108076082946259823814295200464061129670704865189151249081285177750228795888807841275928777803143923120673120341337129735731428284357674366836798002114163198036915852185282225355408505838207669752160448230282250752092180375886449561909922178532127417345622048988038425291703887698478774057344628094426638936667671395435251899669134470265150768064710272220201369864702807117048497318529652600806545314611213130406177294139425746100830535229365894510598239423068888676725736254243722464545453950029109133198792876198913015840703692167782501829608545587238466034104267960253364921460816867810063657092201758317245257538876754125533488184870159783385585283520130683672821591531168969860301053440198072405106909909787460775081886518648865589044109938517537722516005598368747641092795500043978478694595125462212668920722166329874732090558990209329047751661021137209615415749866142225817313950636333507714462302727406089031221262745671817597497718138485679553952196732759412780444600412043363121234313163029975262166812017702000448524646203787150398201626302525500418147402433526188275408376085986432427175413669872401923693600867783678015230827707744017707989150319685302512510855036955098741780363710042069242786236810531296916834634336352616362481878045670370283177468794937244412498424175177404857252384476466626557914420957885125126703119148855441088738564473638343689591803889848471551570555569281559671181476587429417740003423482037159350700882104981593509512546327340912782814463081872569139310735547235306832327188609294135973464237490639031256953734056535361137536635551938931816465182961235918629654033311392207803138658071083830270068371586248555342602068088365621072326442475115962496566036939047358206105847636196994403931738131317774845854334938190930976282988960040765412542931699088646465650212991647416004625761985823938963539622984372748298823154862632400809265624289296774001987813533866915984494493428155434429546077806021938115389470066002680314656799691441003837213166283259694161101831148253215857898271849151324761606195670743095859366543186164589386570286222786961449900531657319870343472015148718409808975091484,
    16777411,
    16777346,
    501115146153769267123281498242066433217632834391413366618400524911557639363770492893118887954296213453560066781253176969026738952448133747972716395022802990715460374915654431007829065854337865214239545054956612928435153092470868742074047870924104428070413720871591500351840483657950577823680987701580379723344007701821348327623157136044769810294000729124411369425551156802893982995115269948757624358077539066118234438250648953003672846387430604483402295792852978464343696205,
    4503639909403765753735030835204411353894916696726237643142,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    255104813178344597865588983209917890224485638705482215489926,
    16777281,
    0,
    16777411,
    16777346,
    25533487502420661319954063594065708560063023029815565363782437424591314287641531823010036216063396193826887085326940676082676379832853237464700845817928702285330813152452538685831488583879089349538195157294937292992013003,
    1613385386994295941779543393953398957656827237460780855099782,
    16777281,
    1574561672576424014247410626062296753298002789773513543320109576,
    16777411,
    16777346,
    64181519014433093,
    22841388876089868593601829361770060221082494837312108659078,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    0,
    16777281,
    16777476,
    16777411,
    16777346,
    12252288218257319741285172690341762470793671,
    1945811335327940189703342042663797675111087993467414306128262,
    16777281,
    2409242489927926369152338098793014497747692387436290407170568,
    16777411,
    16777346,
    5050126330499397,
    747092115670544459221151950503891620367540952446604951978374,
    16777281,
    16777346,
    16777411,
    0,
    16777281,
    4651047203060581794195428588164920279558613262834475984781702,
    16777281,
    16777476,
    16777411,
    16777346,
    3460892417761363030004657818755458568049095,
    103019967681061716148489112372620924030187539959909055496582,
    16777281,
    2086716911940579257800144275841231699498129130948314788194792376381831727540417826578511504149340328725285361196582239622092489158300394158353579003690959498,
    16777411,
    16777346,
    63958538944490186013460006870767888571991739879172888980913055287764688407355357543472173108822668107760106666538792629304787793156617265164711286865872870736430329780382563334511742050726498067805592962271034968738150228664710978271787645953340159618766890614455366476993288507590599127115773373753249208175342894774858040538920272222294086257219354549238670108961485967219791419739444867332808666148525671157821011789446278661817046255066626513152638068078287688567303828995802869262832017580877,
    20512564964729522661978807751178633262944419102982739624326,
    16777281,
    0,
    16777411,
    16777346,
    16778305,
    2132249866157909032489753663049600476643840178791705200977760831996212601651927820938164532761844064701524459356356178518707258926527735438362916798979284025937212962803387626238178693268917776311682914489328000571877359173333926474417990444424950010787669292662518638219722606676037511121830458430009113761042915153293109474566175152953694891509015694187014262181330331440600250469652879144823275654139581509018605219258576977564607246883134212597056377056818499535466973989656667888105366128245845732244624291875665676991673126984149544543637209752784279313531216405492461203938526155170936283443360248825302850499620760772518509879810099623399258594930014696512373990549775382931538221467845587866749421117588806142724891505925230123748971647563019889780482762359240518979532941719099221865929159398111294836932930731774252710915971595303605993656693439274783807051403579517738537931645204020791693153673102857801510020306282090588140238241893929171418828439923164477385317566283079837649446502081836360582359500920650423052264204,
    16777281,
    1076502643897106869482622517988469000106812383621735393166363217028930352510147502530868234987749162185569881858681953708022708694188803831976810115197824329049424085297401949561727112349531268718995116558502575562803545008995232603171425641964115888123193498966659302510439695105208744321138898115965045170951681184733226698699797025346790685481246220135484456615188528656369365971774743826895718269119729808021720739726606075981725472702889668643772691490043030841557457400575865945530720609919277768908358070137950436364006255599367711293418635197549988632155320215076406862473025596835395439252371953651344270,
    16777411,
    16777346,
    11199862526918528976962394274324585532343611179857488266150259513283624639377690770188528616988514539714253264823532208084816814273851078847120477655406828811757758709568842904323123556037810446054760842858021970807670039243,
    30747487352245120835116523946064998789967459943176885797254,
    16777281,
    4520590542853702208935013855172813079003766121808819747145252083892744,
    16777411,
    16777346,
    787319615394117,
    0,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    661784757099688294565890073590214190638886960987221818114438,
    16777281,
    16777476,
    16777411,
    16777346,
    11898598894174456106782589923056244773319,
    2538314994758025923470388557390787480778582848150903455777158,
    16777281,
    3742315850473218886852460644336708609935824355803148020908552,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch2016 : Covers 2016 96 :=
  covers_of_rows 2016 [
    0,
    2689131134062917,
    14892793308995794484945479451427321736038205634388298858886,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    606646228648448177259169168385229664699197868206243107078534,
    16777281,
    16777476,
    16777411,
    16777346,
    6630539735922432011351638159942960042439,
    505536671337092060010561444546361427103418798031558255083910,
    16777281,
    0,
    16777411,
    16777346,
    387829766753359527899177750616453735669068492201492122710396995345060388055615027764982438036846463029707061513924012071283937247967062527503845459205823570998457619002184580789235048849093291272167705017877487699233706805622660454538214584482716745522651342451885322560487529964973379179332999536688488466595729094224172098675910593999915579962598406624949902214922199170209430606852270727262772034470836843872366327282683896190700563564441166485650138139577846833997,
    254326048223443864779343870896905422025018473486026864099718,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    5501130023268661813931169107350112016228682713377376600454,
    16777281,
    109528449704445205800184885291993599136096911012770135017450732378197549360433323591974051776321607369984084731492462976753056513153595283191985639478428777633119702775224740773489734734610850606117445048619588644184772935662139821765344346819137257096561701280614366895272351103453298698132941414876180606314628484608993698414965365068643809095478764687032123244817049278063486143428548668444794196053742848059054366734509835546483109664201054186938363342792014020773828775846242712265321820551106698548472507846970412851703102551420548590943209757248888725083668894135880152822608384174080501976800882327487181796729742,
    16777411,
    16777346,
    1286924705159301761073254061724274694908476969376202580965810879756418881952853911167012243265202686478814228659972350400486185680014125972654179006078908103718729988300664240785700050723388542886561225509906577849162261195,
    0,
    16777281,
    376062020138757041144569865266063954697769278300222532911624,
    16777411,
    4668183462023428,
    1344703274422597,
    6799430416107826408948746740088465083309292412892788851078,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    1152230582237773370194441239726067854471810475741316605051270,
    16777281,
    16777476,
    16777411,
    0,
    166805901617662380238430084617690152980935,
    749968664125768600753318428576322094997449508446160977691014,
    16777281,
    2673254988254869845097850507263172941228172038771560169898504,
    16777411,
    16777346,
    5033083900268869,
    13788861112002210816681087638720852284211855136100553097606,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    5848771256309361356522071058318805508342090971311922774406,
    16777281,
    0,
    16777411,
    16777346,
    14249099143048040452433761306321098920391,
    2344746243665497997618971235519428404344000651400379472314758,
    16777281,
    1144372808556597279305327099038069577209062958511466792584738860616070479388491456922787594045681797922730944716525984127171092348205884667106247306,
    16777411,
    16777346,
    376264476555945481359121202802626390013361929253143951510650912698771493476136782084290706136095029493961694581479456624688634005099685578458044690862091657908583537300996862499460138455459810221695869386550489215394021493818741155438815561638743009180786943571022033394260231522604905880843400355325418071127328556620857893444852477125689845789751785647230701216310719300156020252789665687882678909579625197010158281378065649246153600178204156749,
    504640230484372003722234993736920768771198342426303951569286,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    0,
    16777281,
    9040930560422973675996671488180385498656611863638471458169159693719530397382395007290556802291618004510119187356447140515854886708612515375641917761710067538815688220525160845393276423701971558430841202057541111795395891707116416633892705553662510587342896568358995024950231095992121182335545391057606528949847955366818819901357466668038532522886869963084138156343663819809669006803741973076694538025062804344366285354139040011625797391990740709245808786603354947956243573709987352795600907851648908187917848439040408015216393593945924206524809445224803804627787271361053479254184012251962184805109557265403468948066067342,
    16777411,
    16777346,
    2455402768313471779878794831581907451152525933718609064648992130398282313114709581901850452328859641106999095188132216306495360610572850724199977107100157052151198384287794474725795292252581517806063532500676053860049060133450408651,
    9244721525424815795080901842234449181096771596644366975366,
    16777281,
    2407985462108634122664190939249584701356808532855930130301448,
    16777411,
    16777346,
    917817952047429,
    3375020066020746700936363428311591345198306817927468193710470,
    16777281,
    16777346,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch2112 : Covers 2112 96 :=
  covers_of_rows 2112 [
    0,
    16777281,
    8461289057708569175147490690881120424503854164161322844550,
    16777281,
    16777476,
    16777411,
    16777346,
    8954169691314791810251389156348420706759,
    1301204840156532121800258699887222622376695718132026435469702,
    16777281,
    1022499382963680618806870960487953131792932209769456223683080,
    16777411,
    16777346,
    37581652410503493,
    20428622991082928931361459557564090546266316440317309518214,
    16777281,
    0,
    16777411,
    16777346,
    16777281,
    48961111205404107466646407786543553427040846379689557698314630,
    16777281,
    16777476,
    16777411,
    16777346,
    466275822242294493069950803417193731084743,
    910543205740076778237654341298306945269725135330156098912646,
    16777281,
    11021392667210328860842350439807273423223323918973369084099586977509197512134183616040284571205314478608479751232746902802308469354512188876609276751200906,
    16777411,
    16777346,
    296154270827215338939023625357441362754199851725232017163563115513936774092323584329496897118281015988524578192378496234941158046358536613965244613734311977471628405140714794435747359561081072591607283644139289994956946474844961395456703099490233891985523822622467130708030187710191898876176667883013238437265931094819213777234058349585351367096440842137696340063778034163188281392749976251351007346939903503130543125459710987098547962316739134347072222538212173,
    0,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    11492294144862807354044509292795528221902529848657475305862,
    16777281,
    141848549653157962847720593117808473285805800516911943441576281165197907278545644233076293560933416254127006964470827337717789026089447853167214418113496853885390584882938683720079761730949971454380808672759975264271883692516631372245417176336799347936173222620915080163943549332191147492124699960319989953764092380489256480484347052044349506355391766276983913876816012705252662710102744745444832911337007880966368153478808072316189129005062057006525458770981003659051224163044512559641276639270680943885514981288636210365956563431918013984411553711938228857787227467546190998968705469301169914006783471894179643299654352309219877384672046888615745479566,
    16777411,
    16777346,
    14950125364143939497463538125160228550410936259717413474850323992240441899206783124206814645279735112576736736682503512474326524906236375501211482248792975442754385332703393302735728472026412351216113849131892686144433280144083683238603,
    9864554656794581763698127766836368119015202634881645001343366,
    16777281,
    1076938507085098312182771524433061590012332017025260542001672,
    16777411,
    0,
    8523277538431301,
    454129399105978814139391375568413427442906642732432115138950,
    16777281,
    3860202613508537442670009883826950979558290525518273320885550085950111738499192018306579212171487052341494951322382468652874475150773649817597537055040710218862006786073098731798352224755900009437988061993489620611200168930819998542572533607005511771587276932545863219932168423647073261262303810888814974696427973671449255185429411894442901100606487015336970571453787928776693010076147378418621142547263068630225408306781149194705238539899055862607924666071824206044942464705357131111811400345910761124066537857338332559556909067897358428596794589054793175918994276149403582251469472378834207637785381076493285770792757158566330380964488158722019834419134278633776611197018050922948618185270742863159403970029606161046889175385622265312612743288443164305930416426378081363022475199314776847321348823193067823518856357849109794530486787164972301821661778872502502029729462236451696978557062846809050742395748016038673516748625710730601714593363644851693219520640152812541396463412909588720551321285865525710259968144265304085621028522984773900474224206401759047879340460294000245522448045706280765795366203445634054284427444040988270751142157196849615417453886605296937430217024298794917468720500448083650418131031424936833407915452155914987437331322636768106265548224851356039507347546207039347963911136579393468774247642151294149014367854802321569198686394493622076487009068522668871797022537220977787075947074783310004161954130362042232956937269278167973518631968406495280621949304620222883384873351246398138526162456119065229209097297904877006952007443081445072574018146150451015369688035716993643803573576812117022908859301927364307672615131047373596942557781881656824161846535979271866753831631181700425907028319959447959686529163471335971935987961446230423466159848075047536623907769695360696297003294510514231658791098915146293862524232663598007416499460479876405445822415091785695110025099490338516681402599852417457576086358630270086443701770962864841959456241729321558231952899107113512965113100810554940013685829625687863840261867949053063026539872206986361424535451673193051869206114579303430215511776253428086669915185312534816950619290049637963237867769440711030418668637954949975619419467724037474001655646904581017831462375604653817565018165926448025718555153188846256464780007496415038707004708425231289434528569026890099977673496361588571485765369707667553867528979336543714903192972280398618770062858463081241652260942364711404605278092738178024721295942094058704209631398323242042612210532562243969040118419865455337137195253510970787573376117272825646828453742030598521504075153006253958588892312744803557435570868280546622554447966856454085080123719210242515640224089609796395583371588019603413538985212004620830683470215545565446020952817536559485559893004025823097779319640305782576302068759361285371741460,
    16777411,
    16777346,
    16777281,
    18909598557998179697082005424327126681344898458009955500422,
    16777281,
    16777476,
    16777411,
    16777346,
    210315047552777622991812891653036855751,
    3838045249546301969333104296954464594218439227059506020742,
    16777281,
    0,
    16777411,
    16777346,
    794329002021189,
    886401092014899312876525971732487110585839762046280926053800953037062034525870570025347850509296643353300840410076371912981219054038490969229100326743087431519962387680332119864971328397505897991956274568703143732895848585003745284540605994127692417573709783088049588501098900384795333955332594075786050276409606460095021392201437762114098436413568292727374338799486790363919295385890396894836517527865517426362599996659307464399094204336154967977569053537015677536277470634907030236130237130348981819510359668107652239809012047221603307547389603555267539841585523774193767165493421046351592752022182935689574602693013583452126656699147455461886454688714579438030865478896483494888191522376961402207061476901624763911930479129963334199396782773389117374883593933502741279310756458931253902288924420175975505490794777306110002843276098139076502478634879102844392793189629416043500114254564422280383241731758249209482798194006387216218021872181504578917104428745939576483797469291697915468484508637463678793601205059082135266060,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    895823742399460102182373841285896054286589658273464409162118,
    16777281,
    16777476,
    16777411,
    16777346,
    1574860894678573639766480043818960998650311,
    0,
    16777281,
    3289284457991954955281177538493026540131503919302352229392957549900572320278282280012996115049543802819768910531292022895313122645060934466034250738091246218,
    16777411,
    16777346,
    183128556348201756839951132438218529224294290940283047415644188563162536828660638962553050660631599209412531231712369274574157277361399128273357606318872501985477773205015008592256901621866095554942448774680129150928082493333579065018708286538068774403428691201395697182202296723341066786661208065316451439052765860962843664230110831729817272652312211774584366735860491411617459676327040751962165783969879312163182679654377714758420441434416683052260988789581,
    7159623536496797998256699961924101530963909198657936720262,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    1215385225529977362477892036514525967006786300476090370463641928070,
    16777281,
    12543019786315216647721416213471991138282468224766944436447386611508404087434912208936402054810874271512905935511416937774305408837434135688446694417820175270633492241467175799919557824377185888177827214343911631018910881045986941124184272726022494552013490790500507755162961281980533319231585731616605839714435868092039301116080339911435180342885990262815494871592019548148539084250607056140607288500441540083751124061546182241092548168171380592950600055285108973385577740631041146524270365939665947375030902595293104904125481877595377387086866080600748368304982193772476105216649681418327120045279157287777526670,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch2208 : Covers 2208 96 :=
  covers_of_rows 2208 [
    0,
    121689354617126627011815186745117013812098474917111964375501248873849522548047775439860982796404728364535220293011265638778890718286133090300302814488857407291554313087945313253525930304167774295318232391477803997249377665147595,
    1776496791015133442309171576097945138508723918590741114290566,
    16777281,
    1571537301735715997547754651343487105768361640729494605970177819144,
    16777411,
    16777346,
    1590650331992389,
    63456721292948279222068316256736164440618186609292321259910,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    738754900212855647851984091503595732323721336348805215322502,
    16777281,
    0,
    16777411,
    16777346,
    280496228440561437842015713427642495553991,
    432858362329027347673724561986728969638467938367194422240325354638804705466938803157442385041291227436088901715696670753457953042001664627326649290166507511688869540741078983269483073556994807744861596642479890091259384961986141150852799244324424386351002136638676279863496818371371671658950690407661560276111862721595328303709334698987046623811332802638426608226049496215101295494144827076571803260644503538692560771367550753376965735179804279331533088474796500284728672326144345106780069514664541718274068887678134628875641014631383866515195816988579638174923615725440763591352160715370510252784767537330914240451682674635456104094698361816094797668349289467486509481455771843753815033389980373070573023488421882729084658140120113352885883280382155680857211982298724152547026634999762514550618799620704931716583543266635698492269591068896094498539116949879926740143231112274638453276688858568687765276399946096782117228964264376446087834953671137926492913347959431291427319473745132667403739976211153397272099018855591835067148,
    16777281,
    7203737550891438548127743386706319841187887145567706526851415441928,
    16777411,
    16777346,
    925445813965125,
    12890919774492729310024408482453353068003577456121029362054,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    0,
    16777281,
    16777476,
    16777411,
    2209125622616324,
    159631154728493546635579721869510595015,
    25969570511498681014968632037301135495305288165318797066630,
    16777281,
    597854914586835319804500823350658186499554346225530255259878215282143970619351772877459363065717184028631391133284023536097187045960905403272880202813883018,
    16777411,
    16777346,
    584129122463271657373650720262686893859608990676733772689435326823887059437863734536785937902207106759403271876697424695784281955418041085501718423398851624031388156790022329675345505014342475649041631522573462199755527083647560070261931834203085397593051263621016927917532383078361754484107424377152943671549025298590608944821068145017308927677404767862949981202935250073615623471151299578144254929313796415670631765444755385962301081095385412030761958430280495001745204045,
    20708130068822815727887205780572439514204344344689181850632582,
    16777281,
    16778242,
    16777411,
    0,
    16778305,
    10191469579421159418513372834862723773874965993525780447622,
    16777281,
    1310032606532147107261811295219052668996470556632915264049526558928634725335276526131340700387896731430977967543899836913775945999350142583466336351888317267180200022947359597047257690364465025819941251706130699564038455222566094967214523116530212156920434868952814295376759450960037034277934360513161356760775839014006099523894089803924188366698992202634725387668558654681445003813501009244839608466809444867561543751484164476527225691512341846804535518209644291782131651545689718476260419700848377541060059387747540798922016035011687724806394212930950739504245383900546088205803648477420108397177833254458633402770318,
    16777411,
    16777346,
    395478620829683996088890230037026910965599948893033571033604984027465543757558210158198245931981638581914124961928857920748007683024505042075967549073048641791811290005911048847670994971304359012465303784276110076096438655229481675,
    5722581411673418849300968617502587415854605795554173682054,
    16777281,
    376070447828641590464647098256059628431780762956273413030408,
    16777411,
    16777346,
    1593124233154885,
    616915477303797326348287083416248258966106366371241941565830,
    16777281,
    0,
    16777411,
    16777346,
    16777281,
    505361480917203255084779441160990826233191520888661274034566,
    16777281,
    16777476,
    16777411,
    16777346,
    9857198424534308671406701273510018306503,
    8205391958399257942968014760089174842143655854140364456326,
    16777281,
    38473039897881268867935769607933627846047511810601681855589679624,
    16777411,
    16777346,
    1049965556142405,
    0,
    16777281,
    16777346,
    16777411,
    869508176679172,
    16777281,
    210031793645307283598182577583002329926675385278784348389766,
    16777281,
    16777476,
    16777411,
    16777346,
    8562369312564876241841506512471494341185991,
    120605002997455818794183346558392203120091375628827135769084294,
    16777281,
    351049614905086983326884179543122415029796297376859381132681663576159918484937390851486491499023229655142885694542413345353714438161752301653541514,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch2304 : Covers 2304 96 :=
  covers_of_rows 2304 [
    0,
    74447741388627350661751594707241773549817230850483182379080652350559179940454003868817559252485463863217756372238113006908873445877600810807141511126756894882342879679579320380828851403200749268030055338058131719588927183217321241320132246312158507471780661579011738379431358072996841714355040967701241769980385349107372408266888411763986497002021695401729053133081203501003412266188290602629881575754313366268230106234192231616806882539038339703461817974558104752464717,
    6115173620335407600203992640038973610536504575258248905094,
    16777281,
    11284882667587645511805958449242615419340199149136388963352865622443439931767459122700723063384906779250469986423687324581865072192878676992013403999217048988347914809287695991637252576226965592973492003323658754005324059324470825756164179928572976434301704829055505496123507690056587515310170722670941154158032578504703597781261464682242604354448949868751190059902022785458667096443105536945427996492274917959670299206169942949909761274929524213551591518033622947562442830673662940365997193425027984845480429596439028156296956152511789063338287652328760738221590227380659947044721247932571887656160648316158224871378050479226382066176233147420813769483845697497196250021833944919803571359347388087353677340690557797936531271117360321475179341850691399848933964606522884295551261714525024384296017319575713943063214786384601100633951024355249448326986190474114943958898525852353636177982084927702509224768713088815905798987699968267133030195575500964912082146586071406836255004713392422540543160201846671760459077158794061860210504797999069677498996241853597447474213638276880140076132619280,
    16777411,
    16777346,
    16778305,
    1210039013640807674870690209174318872228468629867751870071174,
    16777281,
    42672596959702466716220133498107994495440948888563805862582106228195058240342058693331041682213022108703230262373663099060858343304304777749066900121904134879744196669280275330596242795845658843803351037355991922010113153646829808136833207895001383586123750676814305625757990286201207723200652989908916464099238840069879352871931551292511227211193917571375952683789175404868901842726427757798289060994557497906903749594797705739232632136513683158830756442752069814535854544361691534742170288720048407535387352584620317534593311312179852697352722582138810288939621770298350875494767351026922443203965995844968440718,
    16777411,
    16777346,
    10738541665608993896698777460913475740371194251849037231406421517723838528232368038541665845910081410236001433411712112421832164571498750611013608924802232120358638924258000923247934713177146440006949477208208066547861333641646486769163533669067,
    8727541462712142830919244171707975390840413949997690683782,
    16777281,
    0,
    16777411,
    16777346,
    2065364443730245,
    255897807752365517189750578338804546344325104528110695514502,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    617133466330023997612689944024529060026487831307693154402694,
    16777281,
    28923596429060994031908202771809279466080716598229097809713371687377692742519260491111371907618298126801330059733579693630474496958373527635345432938825168774682491802387318369674833822362753147231442280153675504316438914297852624377598930212206172108913597507369622624956919762199392656954141269758121436895883962140900546090664522903342310748546762329054045746965693356299233345295026332312946004235051904461615093928637648827227545653347369822783578635916917265091967498326442348149637601938058094394394112017980949367425683470896631830354888617694513928028003921677207001166346642365455061726982850584917631886,
    16777411,
    16777346,
    3353264237352322788746370605089046546379461063,
    0,
    16777281,
    1577490164001131670070119857361114312734833646236211613291020808,
    16777411,
    16777346,
    186848928338245,
    13818301780371818520805233045675770025074826274338737521030,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    1336168288955899135710695982011368713779544641526967079829894,
    16777281,
    16777476,
    16777411,
    0,
    1115654490094713774608593094512621937250759,
    739137646593393708945597342901226741098000660649233061282182,
    16777281,
    720233880037512792654372112632578341060372034800049479076392608926156002948230730130155741147094249183736933392804050538130638999640664968208258942121602660086282318298474459377010271841597370738988323759352010623588123861835365629206025539181436745471800809504965961911100833973055757235618590985803175829705370792998727499475677081978926352078572574394934776325389110076325397049085920439264836959014716023222940001568435128144953618645148461259971013728358880177845304215823626194002979300273609407188761090537406154084891241464649293079216964473802995778211288337718500766728133146844274426336086194758889879449687342476823517140823867615832139646222331572908741015219303781721590508205213189328695707820491498479336766480411290890635547057076912770556579334161270526344269326382715140334927976722490579216915264342364096380432063213940453215723057426550387759013766502291610494865334554215832633576081564598939275805138271642465364151275232484655486210045625137588037361892135137406810359338145404465820456914523744438583624042904845562068332329841836588307135147338799736651262514033545566123068366903293476405120205461537699720811622811077748447346544465594058420878768221516545379725781886188961109140525003537218800625083388480007986996889171186105134605552917356032884884785030963332084105850713779649884424674046072668611179800883327975174371603448078344617451769966869795680931385641737499670635943464612161483800355235254503937672655703722517358128406000926543243754034594147581410610814036554843064219599362969763420683443519063247064102719791186008256070128421973400576246898202159089018841580306656702367428343229907773184399887226195175492776624623267909912249474975993507665895685787932103334949046218752864054620087429785538161461423689074267669761587228053919349138625633994464152385251920401399226882202613448786745669393701108027732568852818252100187263262430243581090277337765715940674235250655810628362532722437493355710849486197327598778238214924352492916116116583075861231635582567690091009225217074087907346693148129582316431624559865477795559867713691256676534572392567848405423926616154118083333323276652885924361575872849981403107598427148833019610736221456190304809044439236922075107547812020833277838666277177555288720672652543719078835121570596485533976043230627702982232379946892255204787213185756812621228283005461505979656584893572011745621246409401786771181712222535743601697958779084018583893640514312800311251953805714875996697661088770193919127768787228865842527793437746693839984916882838442744534319945249735575797347838776853432506427880255916568432011108420608738044795844872766831592882730567392778515852215028550837741570850491929804349169457161544842332210404907273542186487358432121078554644105262342615237686672479237088185712507707615339743845981262111415417507322148715047634519276572346357530774123341140234979093186262827059425506378238722596385284054679715478551806911920920066276703098392276653389803528735937084110502661634763010925600828498427933347552184281559824108399638288538337346784979134481869043719492146012312693192785197880271847783690280351433222997796937811504199354666662023113088734782774640146121235688045484977581144701693318241094978461594979611952536933202229996505564201484971238283084176691925634830057869210757663401237339159530952576179641448852677474909404660921575664738124504927940057047292146243805430566876728982416735056870618516913454200768749279293414904129328110032766789410166236073980057235772663440227362326040866237331546687310127524053356066065652355855204532090222121926883304302869390260541278175180446128501556812231179902030613770318372185782190767745023257313469190002615014188423034206600834326042559171469369435288235895222814669615964336534735651636027938618397304824206060093115122466103195834562258287939315442943786872336885325274530723726093407352482272681883401233724408006900427543610845374229707370200575682408406683145520035932558408392255715247222785599599459078561296774300827919005021053540789853721146464465434885518647468236748090223248465056524962786782269124976324592774573328075118729074693154751664699048866950661731836459907969844781766770303289422037279047613853709590547140981678056934990872410886315741802387960056595834070614265204634889908136979582752846073880467982335094653474363733615179402924121254019457541933925401862808970841243214583614009202445724308758590160899576575802035193764836881002279686551936655392810236548550483220556992257990867677811420158511478531270229203520923552578338228460875399188632432044317141714556801512202750674989020699690690170157098078358704170150957783771116118876394630010188889403628079900367621481438635723864340089522579908925920096219962069665632539906255228374440132723510565294554405532379629039136919187021805552488851952946469960592060051391860611030698942467191384022668097905309151420587142785278077016762134103790313218861495920697863870231843194851561287923209349052929615102141975747381414543596473820554441169734527358083140697833433022086841741931553050317592625461875379029874597030007491804681350178429270154048694640832625000012581788424708425045662072655306866231382996833910486909534330368313515350587048359432569509921044312028394162636538256526766212228483165384409043438782140847028365886178814018528635172114864139199015079781267242079165286159757131969159675098878187431169643854398592510226735593899843716523945988249997750721388714332051145510938039325452191482261181328766164776134429593799626629060870255075199429740474527423005037126861083462663610587273426973894799520665248265107308673615365375892300437583366089595159127185623271418165969810740094672672034328130438366643894602840422261186276287945665350976186795156213390292054975995340076335594178478063193255928709112806904533205657743399201295173046607705567822671057191237593704254450397288119995690172470373749543320012765224357794743028590039142944475472979654235195791663100834758103399463184530546417349815485689218679096304116677935201634700689739397843361235715408252684313094118987607264621467374292190121421405415893089349549920684443782263858093874110275209097905001072027896577704271520293173408224119071572145253292464534107214153725203236856445170795831806751930063384508642446094777609257672595810331821859786125732058778940441773140593243299798659880073691838075961447129729872796182057948934097798165905842698922170485407789090793262969558117294493768191560625425062751757406017980532403924432267763719481729536883356852377253778640869104749667521130258988559989094117265652674585188001468199991327722918272690100701175480838232152471488780562480548688470527210850870270450691770243846172228068689020327947005286434346815650568105981143680168917304209497741374056219837111609411419941922665005460575702571480815793077046057895788572442067306997852718754719133501757288547617066092506787471836974147647150497498886530240702500763560731588494453405596655899755223974243402027938333352691722723315506253008299117556303174992957370665177339702271184459486822699497245424818289618307148431578118125835640021243055259263643340780474554286944410623747984803560336780109226439517660012808035337502253626401073363614906188893677564849691995310840425496699236255861778249644506085764296928758956643059338008645762082050864236976663768614625369683453004568932972144380065148195701508097441175677392187221174914293861183083183352400946296564354268518454866865490774736075070579396467277551100177190257812740306915649375369392552004545586631012470667092046506674171831259839035990998732121358300406971461803167599897038149342294834199647216160973248257934819751565973570777979998488593666790500207622398542321257870860920047689566970238988934630498621122653317118734335231166670092748928946500329347738705023175354944820975090776587883297153553776391281194479074595573411182277480072981407651135827561171426849684093369524361155488283376119731427802400213268023753526866248808665338756834078581173673554301659480585662182920151672820901480954077276285985076161989632523750052704312380835827032609170578496890322944271503020916048742756391813269828604330903150230423128314225306661402041458555378349402919183715235949458068923455337082157686981083771847235362277481131556674318436738838344597118668676156261942863225543188575649917153596377708147957697247118745106880192763269546310130331509685484056111309846004690841185991626961222642054443889201005550144704652764486859579033796338156853732696846163671110032687170540566459611055208435925430885797509414435286140550732629331584386357489258468804952475633162465299054545240528237560029199592823433437548199641877433214437200202092255165608188290915232711207982662502797399149944873858401836264850506283081593399461264847071479031020298554094759736445727506502608987618730406840868506474226496112054020863896844730359622057928121156623493792100473137766977247672515395706524257153637424784760354122145724282017512363150107573124970973632058475543648685420575045102816040769114752364454006989934113429748518607810230266231984582497128778615929096999888183871611273337807418684738548221243385532333040540211993194759361711314561092545475961467887450030634108620246525602047582079175790166544144947488633378398711356674198171426855971781914994752349074879379072699877959181255925099334008559221084398704001041541867033033109507748975391299607098131067414353202777754481298748099684480295380822433635950980044612821317479304430989738419974906169913861362982302073390550887522190375216006410145199072220178676357375005197835156381117998165668943786696566543652966213752938223249598473378314030504091860031569978509622819528334638359941395313345024439985915868313080033538064355172691685020143530510533328468996878645926420123961666740472862188910780637875253144364763665625093413595109699846957018724925668985703873018718177960855860428149619003198305885556443004052520810809909271803636170159310887693722081516964397654327484830273310718989699994148360892073805681617990609367227861304197462421609623587533564950360340034103014574482080621348060561473292856681446723955657260584195747582782224672372664889055561243086567772122724905844762337467182494333347897201219668559695617256654013208160601392715133410899176058972733901313081981367959499627443909866418032013683555080803775633725632016238973699613216939989374339893227531366394099502569753706392220760417971860195107811368672321131611009230450277253338505570497014622716931283942986212154355038416641440738127715497300368486931095670514777065216800942872026774548370916263647194818238819008927737974710661189297599400401531782567890111855876558350499889370611979721241105617865949896275423695695759744359962172059193722061040945214634289049582356299252537956292224110893192878121026844620626147192893309540378395041094417369322894338524928367050813293138969919609046593402728269413717389382085397440205765506746142088779682209680379471779510050786840465200839813441377571612374756178329771834289364480154375067659546411270380412194228641060907378265784525701884092882754517162385795005878052455762339096796773997333735884415583172683139126580937610898487593051644321207355593711589578861778583637612068603639680120885873077420325038096452410154337121749793845118143066858947501819257680231215063356738226123915278172610938224704195690597941221486986187983272941517618276328753347282412089530449996310527615146923579192177350785081292587436315654212279347943230577383196338448218330457719633097062963279316601567300544570594472417502358426003089500875562848718853216705508099841930248730614239097987423248809758472590363462666547241609166304027723267995122179947182114485951458251726060066137081709912791083646953618694832088138002983279443612532322914851721981847946973036558436304610374382733171682220685953495785798193360887862754261209089600257169514793952876187147742826080970809730258259981885511407475786287197464108890456591128910684838274374991623404709948360298429948747200321592245145098313071777836958812083966459107100,
    16777411,
    16777346,
    243876276005888291845331906968020416988913229098340448308453734992360891972453910063561825698837242196213874995190119901037363625798620428840911200427992199295814397138092496854183980391597036105536252453568944379276626228129235215319148438185179259331734212950071639311441200792475572390828555603982960346011518543491649556069356433631597592867753487928692220726752217100908078896288808730724683392242314199941019756748082250919234188561451557709,
    413475555976099409935081065470452457065149027329362104451462,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    9881545252311556503717191146903494923617850303017375531398,
    16777281,
    0,
    16777411,
    16777346,
    17043211026698901636091915714436932825558277868036770540431917838060845043893945576744736703985371725324990513833765818751425417258048685966632956410910744035983175198255958259708558057235577755434184314942097352525374095624360651,
    396505239577398153328419606809395135763894054114833582100452911043846756903017474254854301578803322322628776341668108961887113343101550129474579741367082562344812386479867041299663905359029810338602612684373125293127616236159803176151307546824399543894469710356505232027508295122872771991955294636769375633110718977106116425695987394138362135504394037489703416310280987271286656361909592193687787287116385552733307312866239745513115875431971873588605714682665391055872556351475910238562188569596287072069064941112514804484435838649230580794349120437454246169403833299625475985371706925329959836764102426680078975391269540752400051126688736855918754995765384659712404010615469588547262991300152201558259300256130483525345225350091134452034098858788316242546400503861527842325320169848722000032559934585923719703881166182160050461757521112789779738193865129454666466516474933563459676157911660134982852392749356992015230024985717248874630164375984373937158430130119273596000442500479979758934197928735862173230750027436039732716300,
    16777281,
    1464882332265854767086702641722987180087687237886046963270152,
    16777411,
    16777346,
    335821365422592325,
    1613952924130205781777234469990043509867791713088179072434566,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    0,
    16777281,
    16777476,
    16777411,
    16777346,
    252877945582248773002309016420859531719,
    411742038863162140396715678835988846638575153591081989341574,
    16777281,
    1208783411325170078385225804128842679061741731386088780497416,
    16777411,
    16777346,
    933073675882821,
    1921273833736945225845913001271022915249058784150943384502662,
    16777281,
    16777346,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch2400 : Covers 2400 96 :=
  covers_of_rows 2400 [
    0,
    16777281,
    255900029185382866687498808962037347410163880915294704664966,
    16777281,
    16777476,
    16777411,
    16777346,
    14041003743655536318255261654104800252359,
    13804912777164947399522048618589460769838172967520834716038,
    16777281,
    1435525686179993768646154429844670053532595947456285564062380467598127543747008257268030824550414559933026747794862426550324031310935798303785304714,
    16777411,
    16777346,
    479890648635399416171455241360312803344793469446212465017200084120501995595146105864298766902151303704422328346836184454783828235206033786696670988587892779093719768108915647028713979207536737447839856249721526797079105582568363632073353956884250331104780847399006390312200328910933868734210481661263699439978776459780763987770953561898533588131145420026508630371753013043650677748553428715742642161126362803492837662522723287664772291264711467853,
    2272014781110148453590272273404685273275662617155150863696262,
    16777281,
    0,
    16777411,
    16777346,
    16778305,
    374186436601762698539477313343752473192529068188888847122822,
    16777281,
    2343887363963949449143518748898330432006590151194659662697857576685376855468334417885111000369345538080640668461492290376928150450073547912900262896291416672667258844569189044165351372288008796634717298844086406608141664725226822015621963609813271232177429877401793380654083495148909062400954399844178658623098986501231989954050370275469355281166068120197258778632181284823531316461488556985728875030458010887566347006827098613621022045235560091091264821305677203250467571359510713057728956421324583540587542563701491460839066668760049567026083714367545313934111705964947506439620243167199308343877350220345220220117902,
    16777411,
    16777346,
    2226406217705934676802783261806665523029553488869523314202433186742343598825615339294247188428291058502971449334564351299307491578418490455692975193935484651765230611349385716204657793590723534079420907658646578300320862923,
    12898198141101240104251987597520031922436879284124197618054,
    16777281,
    2853445248435036351293411838196092791028091604878415923980456609644662897240090398931684241236205560094191864883675780481133262014636635348570010247392602142603211061493197160287458097502603906990176745450993360680350260548810286905883266939907777769432678142507493708977065560789361625546440694843039150915866174378174232395191503563015700876207733814952419468388367235654548885345036533552042760121579820317614188021535096624107075700990411058737083404431394043148440736830623256907769877055557228762226817678815518133177004525719222438746330235558769600825502720764878930386742035384117448144457142379437267507437646726181766253546396198225863031472455963987944305593234509206975767068550104955037479473928959013496390695514672561761850066618664966619393374731760984339717058052713794407853032267469344428329141528484567853848953289279119838655702038496483701343080346215608430977094561855763166226405699324067772599598906086162774218621634794883081940236090588965580058020999203039234681377680445059294770044706334843398513782289895599626379648756908605212199596021076206132317745568233321359175920512140450502139909144434571371290743267652258241588986807385014612663016006669165154799197117789257362738083391925170681981610079178606531695553408830215278857915406303132529022361053851825173280667550426241679291459876535809101793210589987155136932150693966546815238268489155924417798031389099076888975782649996898469386461431370519969136871642272086860483364559745421106404302974907504554741749022828858460269082494907549990823379106647068197630157034618344933572481839010891616296368187914264111867111627379075765028572150845613180738899263163262384627799014884606289092032536707874567573997745259217936818046025497128768475867964996742392319923120958460177066594840204285678171896334958587317685992543064337034949347846731313803839000836462174807055453304695293802531465331873984793269525553776677034684818772817826538350594334491973732812173925401508791280034662332799713981338710344339740767764292579624284420297658515335538595685978747994654442595467001586976533994953521701734544617151969974381508229462985097024825005124907094670741920148785355815207419188244795258350611257672369010173199212698127626132858725531748537148321259730125706163437764314243654487300829718876319507156537399695128093310447867088031998096604630904896259063546657372282500220511515003779707908544052843480982229084487991299602608905789263245583073329197048082206609083245210851950219360503038630989194382179419959803574456669526246114925679319057837331920447161866310500872214647326492258192533991917035538421810133789558168280079610193866503291730409664001083673769434866781846707386185888860116163730396139288702181879968487388269366304770916208307543375102770781364050408925545713896451015898867779617022549064389139992907035818522018740654373608594872774616687115316385349721691330408499315041409406262415652812739573791009648707372482786456005599375881612464450670055550239073105875095542737134088653870719646079355280840266209170264264187858794504276134079121328628598313351066660109414064550246282794838061473351094686839693286024816183833930683947122216834822332413411142554866249399658526251852995690397915940747019762208117108760752892123086549750858847749844357741198849359850705905653487622506582764335720223044609304883494069199534473706437711104648610167230623561924942903240396108288892040552767920922466023228355821325171780565556850291387411097778298324691782022005374832057058848531349367145777814568379702945542190563580097130331006571341905648381110698854820557121114794795223916288611089836066637973794236055184410372300230494802674248022050588266261487457196827538303486521362098859900911448545824540559551267711805506880408809839099158329918145633612751279695362197394499065495564648898490241544999823156676542642523602556125001380656589190889293458584698999865290522966890165578201725935061189700638505907857585544357216135182842106288104057253017366117574280456515703457792863916904059724657472904876794640084954737361460253295698562603503563709229823954656514887878056048956192279227629194696296953178995756561920803310153118584627407079539013639807465116565712853637807765299138182471273244928647609457332802463162995734336437521995165944685168181674785505146089631925688414872099290478593276771723810779634427240226956964788286835351726637648630417893694150196242664685075619708315655232153041438544593264240942166113372507211295740276592334663297593999726220963288339821160814449370309580543645453184508005501948083314197934406081411720193116585075209319498588869747642448313685990637733434665998974105580680103002642438491088481884821015566303596072888728450105692922877436527723160193818159439799075910177732907249789301334658152360887279785622637441509923811549893043312798530143219987694464899770203279501500302833719951844703770298497339874527235755130501673777452216930120654724677017825079612215562209156629302689536273776857531553062056723005033992242416421230986627000987845724827000964257114395104029221275135403595820608570663000818860158898554392617241373169707671218506308405581213357103255222705106331030110618294628729116736947586090676373768821989612983005145792650565610982671207850714946214379923674072932681871171107067056772037900303133490077231443920446144084990762870192972744500799580575146869605263997627742107548708290991972729966397839847643751789127978490228876152957498178043950754483642295080149880698317900229514702323345950153356270009679369357780428867482633828368308762311864390460892489497424025777876323215094058199708373196892765445938957701789150740510815354268113052285964362636206935249063396729380231544380203015731578554215381230482418948613891386765273875291142626598108981910832148114486501886347084466212295340333074710866562833576957403820484378769141665778920923461321609837454354436522518760103604412457289168109950441032885805081069676650788566021955364294395573376881213888766937859340202834251903531220712916048771150177032726546299943966204679335696363312644877937242244348231695554799791191867866127535689683152473097935232599830712290066256218390710831457512998936762470182210649511621215831265609719060266230226818886079826156462826503570730447579569280283558486212455018814993602437745433436836842145856948728197332233989084176223161558325175310076586477116505519888432813797415136463415015784315784597976306440116291946101989561316891060143247713358524040162140805267186839268751379989812249545074071126881410886546108948016869282165594925648707413726996833062614756073386226726773568708353324520899960859793215566749982529489296599975674282132640812687439658791652050472042005924198194800165725916823543778141957290825447376412905444440387656224498750690950469166887674456319731006220527112516701368220662479240868027914236783744115519566166387749509141018758962228345814211690434236314518453772043066598779102828955404400414105036294228575003612719770559186053450928025662508336059262956691266856490733378074814507623041404692213904517223461361946870678779280217918121666860528764363651655931964933893083221087711843048476558817569404368588628839079909464813079583756186229265044991535702200095194797061031919950351332637967594366305559433185454690321970911425841199391371750549402734542205210577830082962076448944149238226108242186674212833305109201266513907237656916966060841129084964855368298999813283150981585632777176152696700390055119160922002630725696494876796994510398288447190289237631842249983891856832785946800707925538272265305563323525985173557375117359753501429312336669586098180412645029152036159606317932357267561048318384428021751144601866484343379453304874508629342331818463417156438054655895704237796456158020280437272142442311188359177106779680442891885235240999300882478481193014473468219300389677008682616404469415117001769597213862556582577802982776868237592464003489826328693990511640936767894496019294334810717037604664324508277888872056534538220722763044062061312171421448050402767029791948925470772707453741787007354513628611484321936609819005125965904135008171976406606683674038279475838101195823442507171720102838157968066603469760940528721852423411994321858289598140362462162717437153002563203815271821104957388249956609022054304469971596850797997420931083242807498822721357571581911965071509225459162129311788233944973137767672352042531121277429791698163477996439306596259515382347111867721329058742714155764350784142338701306517556786369034169190049971599182193109961996547971509726404566659715737336881810026676400374292522499142382407483829246880088139385317438223025461154209088655769794400319433607461546533580520103214216225224203106725294692026560597469800925309196983760402890722287185155738,
    16777411,
    16777346,
    5059059862475077,
    0,
    16777281,
    16777346,
    16777411,
    12583980255678724,
    16777281,
    6944367019889047917017962424313766569105669821980231937851782,
    16777281,
    16777476,
    16777411,
    16777346,
    76129850618299632987531052055828575048135,
    4855817134926900896751732771942513330155221621828076343165318,
    16777281,
    1081849115103365688881859235688295291293348401761590764929544,
    16777411,
    0,
    64208731927220549,
    9610811858972642764011263484595583301146293839278630797702,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    15617842887609330984992498597643823804357364069200560161158,
    16777281,
    16777476,
    16777411,
    16777346,
    108863863338455708335214942046599365284295,
    800210466372495750777079367889654300502602626581331401802118,
    16777281,
    0,
    16777411,
    16777346,
    69944745686529836475391407933381293462352696301148835116762962194163684077379475342361166203302344695173736464790659895171079205693473352306010067761182556817592435001258285933674966629463246010488548002324714317520424005884569798284206682875734524487065687517985067876883862171083391649216291447759232046574243832864200105294374639585664494209358352064237058858751086080804397055483189932207265633967307173065193017439704402842443171868060798952451904922994272699886137352796274500424130376949098062669,
    6957562174093219713114949655640670929136768851697897291415942,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    18175671319931156413721928847141371862368015351821052707206,
    16777281,
    7151982883986218665693550944558548365709447439553867413067204243833687686435554138994988203944570285330304373866489382295237457263506038234723686012586284124494325979913415550988042835818852910027502596071049747084903302292616210554302097552316759636576887844817345646172691859844246763976562823216265207037521078363394387539462025885823212867826965592864034395332987839860372454507646133283657413088087596805575885523616098945934571060849806830219541662773779884254369649523251274784786249516546785118635389780872807518377720937809164096666725671265857190165139038160881676757904079876100755719420795135068812888228420182926,
    16777411,
    16777346,
    32533947772963304239906423513309788401958774656381599984084618777239630608079496822068576964011450973503569582107589594250253381038131577338293117421869357012235000787201737876895014752553352731293021959030513990787189378302202571,
    0,
    16777281,
    13141151654599068962890548006515946074628564418472755456934408,
    16777411,
    16777346,
    197844044616005,
    1336626672181782324347512320788819134197853970026360656134534,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    3660378128620166616313600053559589757589644271048563819053446,
    16777281,
    16777476,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch2496 : Covers 2496 96 :=
  covers_of_rows 2496 [
    0,
    212949233321493667030069835645430821782747632071,
    1572882501297032126051702894642481701037488995643504275259782,
    16777281,
    2679805195007624668709896290493428335453997538284642653733384,
    16777411,
    16777346,
    1074704567767365,
    7026962959900164543534477753003728674845199519767955800454,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    502028218377759286677381682573191976809488492450095430664582,
    16777281,
    0,
    16777411,
    16777346,
    8563726467021983186113478889433145058283975,
    750243385572415199400031296482187671091308045171725692862854,
    16777281,
    1786015089332409323971647401227391974375034992656638205089991115544864049248226889443636240601303233450017466548532899527299081289631260076731875978,
    16777411,
    16777346,
    729717295022903798394299830318838639507039537323783240462449310724606012590565960689160867334070569253828292136709311208329255028277727696347665233129122106059164758743591737848708569618480119101632857298727678510431635816707110034297775076615903899155483138926645933382060240216547791877149922205669360264287970025357633085627586590555639782925280726224699314510195197564063789086454531145766908844507314893914530912469484637173758713085897533827807881994855593678247136902488909,
    9253832961141185550932059687223605927561535871499576050054,
    16777281,
    16779394,
    16777411,
    16777346,
    16778305,
    0,
    16777281,
    87332483476077619831746800427233747375302974846655396929271021872382689086941304573030165825157994238757993018349213129025985450638868931175668796820678979514189492361488918211797343754597528427284919583034932544310425892025641717742884001421888166911988629159859908921272864544422683589379271980883968544693303448651625817998157777878989584682149738267271038609741313191091584571023650619891876028524326914072292631618039846551595311021666829352052794594294048802497799810455019708959463305580442513525205217237881385327056693259277388018543101216471400461958945819778202705426422115449145513854616971004598346638,
    16777411,
    16777346,
    137228294500209551456563343398623988889617403629074684577916615717261942407986567483062489756305853841589079194931234715240428924318157268224880929787982321080542256029911560371970096203138015070213667845713826310189427017310655179,
    45284830149132430966323778237873367475164689006929909940614,
    16777281,
    610439235288693121754678187026400906288305359110516898824712,
    16777411,
    16777346,
    2438305094308165,
    3385135904912924141679596848061904553770622849214758774669702,
    16777281,
    16777346,
    16777411,
    0,
    16777281,
    5639539835579098528731883934995640234113919992330014720390,
    16777281,
    16777476,
    16777411,
    16777346,
    16044490555200439717984775712477185855943,
    3874492878862657532542592511835715564975366324448035141091718,
    16777281,
    611066680443360379284954581289836830828364785336593443488264,
    16777411,
    16777346,
    2042618414371141,
    8734054849784783710160543510260473732948817761998328594822,
    16777281,
    0,
    16777411,
    16777346,
    16777281,
    13744293331214393202835600917525661311794804569314761685855975263254681118701209106081123052254626481175297806920415993470083863000286695081223182472926105615779015009115567855953003315390300644032768168775668260176984999029588237838061357625583999316765121453514654432913790648650411903412289078379120094802665277984143724043206279394841555282087625817069683032931695346563623424073921545898394722571421721063716150055974629496577106502517572049852439142787718696498366915581369011354226376381725039645879526974507941561522646332135257293165048808057772324259700290582729230383792722762981136631624759793224665305471820895324472213533219078067047689213806727726993327851771264020384055415080335804606383662102688815293487810318630548498144647289601625095118851247544508239333990954916757979554978643951334078374583798416481528954230885976657048282467020895029395481504924768683689740603850257901008678929440617007064809878749363288846915944986475329321240701757833191532818186678126939466315223842724950837092082509634190073364210444,
    16777281,
    16777476,
    16777411,
    16777346,
    1332736059478892950546823677535073322684871,
    961409473160048730727462005743139940518712402896002444460422,
    16777281,
    1652343254247402749810043792205090942608667962385719752714976714059018418633581522419559468773739814493568629347887183511293021340333438070940846871317398154,
    16777411,
    16777346,
    122971963195121111119887709537326088423075677318699813384370453004880925250165541572868410658206400112343406708718578361891717154518938893927219300187949171045492382815545233790346445920196082127378018810284850744814426941075501304114597553861087764221327420460628394339114301712591614106560771504768560385339292925250645541334499655284397167990260649075577271835815138941128884099166146575370394147672201219916590341189292902382905100951580712429743740188599117,
    0,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    6906247154836720432693067045555950597539696957353338372486,
    16777281,
    3171571661364940453587986630475645551218983047196132065671129223261233183404464703562584156285745783439492169449429736076661622215212340317004758765554779729529598999532603806353007619252465485764111426725482214606669733972568841019175415286006820518269547211983809963214383733677348089950436724190566463153036396840119597316069154878358527890864318658149998312137902912383205277873570345160097096961711381686044889769440077495733390527247437109403694702318268175541856884774833717020628012694364746660708380854480720216127502413546734612694226301814378539069136956008232257251689254685406811155710751284077147775886,
    16777411,
    16777346,
    2841878580734380387843951041681893768722892081013207039696056840707584191550379668508236553641133681257297852396179925808252769480279361959040958307224235607322990057792277927553625172989390927327062536315153204499147,
    4108787359673468405865681296961385086123243256490432009389244806,
    16777281,
    1468294166696377996400794101113415749305410916575449012273672,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch2592 : Covers 2592 96 :=
  covers_of_rows 2592 [
    0,
    940701537800517,
    4007937625029319233753169564323797620146598384636481612317062,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    897201122962145404257390116397142543681090722056827809333638,
    16777281,
    16777476,
    16777411,
    16777346,
    683570624957306046793074060770222473761223,
    117395231937223193794078713766838407996177841336624173056390,
    16777281,
    0,
    16777411,
    16777346,
    3025513006240069,
    24188191159722514444196551471926536378410322061729356605180427317886891315067203418907493433705380612608071415440548125710482658428429924685151198359107086924290417963026894183187340117945873758019883762926550068328204762294672774208911810918045885858166756213297966531475889337224623480857697536616893867897497630168293331405987598182902888274851574589983184626458884494070023188456729656793089441657201002740383554122162233649859940406405214253305533329125762468055996743774893230046658544420464423372160068661872892990986280576570922858836801517672197329538540785543335586346464538961871139863525645925166810609028444967773683665072415841253093870841700790184896392693079970181705715433567873993912127135932705063174962544969270384160731940293430905227639874010405413645210816749609030854854252699113777411036316080700033521020989876715303123638451520361407067915363725425599294339054683691566882803338228327816553107628163419106181577249177106451530018506302377635659291739141182290464986582490742290718527162764113280282125068,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    4058530169528727930678724674816488697709925083291327970443654,
    16777281,
    109982822771986851257397380194317334446778453992070999656935960749317380856281725906848604917294777547027013372496304832104264409013795029103789299337769905309471982458396085216908729354701528401241141363705853142775612789809730882447263047899329253004729972995632364234018510379187013509574579801665443626068244448948366352418032134073224739656785149851819904432481907774104918795197126718966781031020339890406387365585884863893980525955485471486913187682570974086346877947673768549438340175422846913372807349878419402104125996395099584582212022235079555663419641752520011293553732682024859715389821603277596316512439654976977592660543430380044907032413470694943546180047381782102446288710346232785907646899827743971543191093677829066376451578601122037065673961273820403670522192151309061613193776725679979383937100456947355177913171500114666922730497434955277195817265528177844125761195978207273150121945470266922809495273409748273663984552829081605448212988982870853753135610720898780314582048037829473165228964468952851534693358220798492324392671354353382541243110246661979994924851254740843273985508989482190433290018162470260918852227265974173751183245546131278315581465805610944498707974290833852847030268393774330174443083476606568173844234823036768990088525020290473002968446199788700076243448688704111160592953462558055297197629995496499535597998926778191762100207643550634503491121720288330277975268512792599896133168090015038052354825298691076664427943656580673381435833778977633019563358578161036156557523859451658424628338959997088070811213440639940673109099624067737549853482886874794180062954833445571763249885693903385713454062995172626647401462547903176094839115230344139118672236351100688810896012735137827211614337665643449489987655326342198895693824682637673579175077620173352221592059923478332131110541246680476399019889273798533282076281008624708198955146684653816869616307681291855804982753742990536366034473986444974884578031408735704791034266207940632237680199328209082015220173738814641388361596243724200510468399094541298342213543919149171190105016142732802040951048932966460001382571721583194197057291641580904867752552100932109454872225717428184457609850531248775719172012922133077079091022154381575018051975172507072741352293462395325661962204074128685838552763815358193735141905278141880525984377114746565802661595495148251759808460683315883803140792334217386851736675273136528265709263442111214852247103129424691328419839771704879745886098522559697890875255291371790915195338091717498984236074060952032347551066481492742055904200074786114906045725761903762124058352632025911868542498316439357019621801028435988629153840774760766363730563130709738864294621968074987206166264335714246317686574744876778350137974451556321072969301157960110216510426306990868409477316911010578735723332644995437321213560379926923761021272901754856136801811692768594824712882812591917772859850718110802710812821860161634471771435720921186931139122889826375538658814150211425215037023183758196228886979879811256024214163836396555973646913075621644198387517937259128719683543273398680254846987011432430445057453202083334174402811895068599851715514914850871150563531955457890895068060246199618711657309193748163777706895359684310498259048515472329506483652126949044033215524388570538768681296907611798822469268554282413589074974195132640694189435654128895585711882333639433299155559915968288905455806319304237123257419533127701032809995175194421448661654290735792393535037668819520172158062386446296875631478114284078462349629285026614120557592552457582925997547930528074253789078708710555387084942319026723320640522053383590801859705879334264470058858220603712256963290555647299335258090178076335436473331426712031337722963974944536708191553362362083799151954487616601648498878251902315060844640090070153789411751201884623497590419706351824240420417633985319644027958111167329753838660743033155842505104020339351693913286089265694224806391980107265848544440792381352082015831610234175133820486379390701573165082893106370533579013154827527913347067969999774231321042612847067399067769452838746668507439650988069025098925648265851669664801682959123077488059161718889833070701787634123499713244540506579000529526496045407104940217465937041810454848918,
    16777411,
    16777346,
    21410146625551277568136111529961430471111,
    0,
    16777281,
    32579037227848694411709307170028153227859676259429148547866484572204352982112357598971713188334873824272699703501046958759451372549940721907483274,
    16777411,
    2467648327651588,
    3507381018579496435068540385025925054779168423061792292631440785332268504998458159773217240839788154965473282476285456667109890445422372304442486011391881899245343354680782990529883963432506709330122823139810972390210018140104568762518566082764311142255281496782872709693606958468611699567713524531294492088320548636328467675831667923751101379579628640008760814655608757265386730911724994020729026431082348611852660768377162558528094479673744139085,
    895391705580842235500238156285855397302703691298198033301894,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    794783910936526328853208025663196332694761405555715147334022,
    16777281,
    1301639572730978372890830025402554661857971280853605743820805525033042411578525331281301117934702038153600028271349213936382063028874462461294790064559486647091888362054278252776346879790464768943074899938517894719259485975539886161885300793483203503335921305581491511540651821179244653517360724694422487225919398651427881985037475376858550957639765772619430461379859414043158053290011825640121080354768496715287693631852403004220737052663690959671509430671304554842632252202428414919975515366402202117368117233832574465053130765404065220209006384244085483876470904066439227136017779535752868840829104371282232009614,
    16777411,
    0,
    86972663154875244896116739828817650061061185190183625446622737122467385229198834757655327943387521469684862675968506354232748012619806643925923374324259268360911939002679987255452917111112274128385153271818649240970131537025136972491,
    24447207316998842330101078479545296185365689382482516935046,
    16777281,
    5867011572110388839379841452761121759175156460488599606952456,
    16777411,
    16777346,
    1082950904975685,
    29489316630093484591432832404240766479041449673252841488774,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    10632919872231296377367665949665594774919655240571442725254,
    16777281,
    0,
    16777411,
    16777346,
    739815016636845653316672267971446410575892935,
    376462682059834911697389796400680441635185262309109026292102,
    16777281,
    959560776456893203634457643187747875624273371314161937580552,
    16777411,
    16777346,
    198393766875461,
    56947571316607995556529866847813857477255230207440074080646,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    0,
    16777281,
    16777476,
    16777411,
    2975622766792964,
    636620318796181690222527901859830638334407,
    9258726497214057609019689012222721930449294415113981297030,
    16777281,
    17093494662584377369452058801560472371541064431130983408739937317843276726809796664160637959834219176331249584319861624063717370452772547907058483850,
    16777411,
    16777346,
    3896585468088829953703757755712534375429909894847441403763553125604135804105815699043629758157203619055147567213735618866351288089623933731717550140949361427480093308532967086109624872897096624143202688848667307200525174664575308500254714346012212298153706832601262586466225778786129506998930953976505920664955260753543657895114205057789583919327038542522048694692473602187887678371637424417673771255360181971904633032547617812457001533562711991158439801713410695146903481460691890069275738233643877743698765,
    17220756456166412528280740382316819886787224009303080501805446,
    16777281,
    16778242,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch2688 : Covers 2688 96 :=
  covers_of_rows 2688 [
    0,
    16778305,
    3392883865792840853783099504029172138550595848055759032058246,
    16777281,
    1713558988244353643506903563457219618561995630562033031254247192045484749123336763915848316865368303435107897587322607343664666623272263756474523616319434710777744177086895338931116370079420473479061435921614225896179209906176198763905300503618278787888504534820549135695165457461468044326247911338662292443625360423151763728003653966646648728886645946594915128794615200119610133401395385468848009944246466494445058829185346587188081910904295961881318527537810713777771411386698160521930149135270229897652197812540860618621954795548517735609325061349122940445456169495345780012387142195492471401222647007007683858162230188989464555677009705331645326517902133033419827698098856037687053812729346567855577674974124429073630649993375775773898084291331998280461150498993116469073234118556691365811401924791990678061813589797906152253429820129595660379087994410689612053179808478801613566653867785337015183281946848287740379325595516608642357606717985544826117622445103309146435012940270988440456520810390109406277519889264321611476253263003560828011101829148423803862900572570689094109061471098640653785597400686812875536914673831567480056196614904275361771005377081698087762750375119780148839774401760812619819816483567994447131686241157453628152312411496344228307917002782070019528306198459782055215363230633114288962687231267771017011689586461481513854022197626421125936796299675477559974903212587868121407418709597290433586233587355359401702810400940983115039061044286455113986395642403855394533544897666471876989753782318852692766440364140079705236761798591901340871493105840905339079183593701547442788475663657884311945865644226768788000052908072856308023677059640844518564915460273714147422975397751358248707451516847371437771731359568379417960560118296698612982149188931198903903025719777838604569157606269232933462231012411088256086801058079212892858591288791461488808867769174229015809370840647022164371500331465480165549422946057441965778135773993615583873893967361796287816117215202287516700081397847737456545961686356025612669437764210248383562861694102505326800876582172164531330496292528790577048811386161658477524564901385914198464671121481597164857624600201972834300121321550967550649789171975303004678701550148272905688902529215319678834847379624566179043324800162816676861583459083613948470453082205129735493200683424671550185720667204452566389146026505610290041622133390397956450129192955462508239507954429040777978646072574502921472045798245784811829166563698136831865951753604887405984772232773637339046860257876275160855651151227555164261346002208000881474195847533730438390368068198982165687135704778829235552615736936892285367684412642901521244315435822900105092171874667136725563157222924492490394581192564108606575397975044291512055499849373279714863848992418586621379084037855978683808087141934312961958584660640047714346424922294114398648343629521893006698429503945691523235439723657789466030863904610549544392637014044123321814177158180230146457069947256449825173261639498193636323129866229687572471913455197359510882787326333918492679617912346349845333160469443954656759118258379979518437033125333579249352278025497188797724363112680992175422843489630469311978666664346629371719278843034446761073570657080343801389805856259191305253584842964748212693994407096688195440342937150274325936009021233090992442790090520411224549574170068194823238198235691758913630740106843365374899713212525855745891675184890756478315785156578850229444796546396655315019848133604118547688169552330302911108232262838177442632339608066465588407510176841366535506528021651173847990096081133190664757834993552987417481313548040914444853420851324665590062520902272953252389902014052545055932272515708039022152532990442575524354836924330128162195646918934344180154815979211809174768685769737838227340969055406843388707441613689555283110467672473440486236712043366655268519343482381254273205710409570815500153953529307972993539570805449317064539137333833734504115083827347249114728971903589590453004920586455348102108666991967777438131319555890357053293962130701581264330763838080276269233071733088092799238940383781793968595670055597488804979683935808184836153950539090624533883251853664694602889623172968250597876161844553944479470469558884726727947169254525253051330565617587639635679670239610005550445876511074078104939331834962959409377177569528299064624507315494120559973216318560426222105008387311641454343392791647384791997424102333055310753663506757323681591329739935278310120379547786947849503130502553286761856885460610826395441160674347620409078171622950104521867092944196353913083422399044749710843066122585924095290392115205938765505595767663490446839780949497823167048508464740678110954414661179431385174680901277258002198843450443083349698965418890091757207115704888257673250033958429622843091588171069818890224694461330287312907870427209732361077043917170928390164274049468156668021909675098675328379013296394110427844965303362475197542640286360700040748797317178576303640278398620818870436898029093282422677026624307964969719157764722314798145566058085374124337347566130250979002481051887480347842802114732999181821511197026537487706669295965065463945487034013874508530110012337733804246133524575146135046358194211590778623907875298013648650431218785822398704379649464609547770436900133495680879743156431104630725307534205197788077916182289487065937422930235984968547833338529849645445708645215358297612951047732340194106507638329076085662332043484660675726173782708033965827507573624893069003313217482639996680145720850813543596963637275589048034515062918878481230571284318485004305891321759725249615687317907380313180925777424490557761802747591925729694028431853026958949187708339118412669109453577500752490240143533011513702396414193773736066883589111497791221582425548496977158694391351667994460587374534380251303551453511465739925563783538472810313238411629909247009685971543640629431326820559933891265000767023610516546084622118479236637826597494663991431336473609094756828928547216638166661213156371372749929246764582475714877662135124659467339466571651859321625002637973210317727911844837186784417140587801881403500707831235098837258919239611510909203848696984933324135703789066681468001826863036578591310487233891400180708048616261536920138514341478928435912555491058568137818204669783351511332176506489151813408898783685038723712230331847459937469775187267767270261464582888476227675962632687223517539018962180675386767183185418607056327043890058875507714730463332288902400447877118333321832660877381572831879512133329438858499604636431669867115963805004572411094884570522060618846665143801476736289454225687543161884493935561854363836532918723712771557384119452405422708803378043869189810494549259941314398904465226087433623083325974911313930139284800231401988482960058634916590598940479033245303090784873532459493876490492400791417164742182700660298396928654836821538097133909327492700277160694582417831570699263809350154685843545765990530114589158546008991789705671081946043262310061064529629938601840050967610293207943375981969104856413894970860670294950017826360144525716019421593615181874650451869016513980205343004580352647717870174758076494154543430337873626057626194135223083230521210509650192338234902378456371081868535110809980145303470477110485127414049802127939663526682093122004400041011725880659656905531879314004015788823498574289161722474917797996559623196885464480088290335216386204165163680667860581639898692116427372881227205310360547464468785118188957658966011903316592049848169032846548163167432325986445015005945959870307446246384042710442323066484574825434022624727488989988202288996457513082128474402424569789391949199639427297066427307925816997893604788719188098371121202862531198772281271030237735444440767976831565907051698373312374100287351687410730262618547482418898667370042241298239340078826268366807604952880340921391187112216903603065214088750677634604959581257296924252637192004236657703471351910549850945383092607573895442301629842910526609966350328195912870327732979343145071084169503467811557886995733705907198483377610062142930598879058389295959146350655895301170287176353091009042436646816060288241162949208480749286254193321566250535896896558167765865689360385228536970155505797387740826019066950075685588858163687297954661987093124960757233241770721656691982385803957203401870720657419932230322068700598501681917337904958524689464496825477965605242310091056355460440646069721423001824738714455441893575283506048871610280690922819476616442951879013135052442641696035666086106377504383830257635684403971967871511951738874184233095994927336092247539633504714952081638873609924901534207430034298025944212563508090085344631276267517410410411825272953455838024639824605570030378888804983865810416288493269735873351116576926076568800057211194936502534763299638014318014603207491287004766834971000284817656228257985061667351377028239272119539149537489011226353617963109478157092072456797914627579019135880502645924614466786977224553154885924928809482217618640997564667696615650709428133371266601514739508385817912052966948324712509803697800033567184037913362577051011968260607593346791069435837842422082015793191172251610856522372745187495433659670183019632342937953666767099661169012207947656924808439494701304628763107985828188264439419640715353393738783431515186268348897050520101722395138973392854327215084278514458525246325497011547331738428313679342742592352678493851945093229984301150277165194354159184394022555673606333967165875355175404769268019818947924804672877090955412130710548532269214274671583855589763417314456197463425627652035530341360554033354550322593834516339987552757842816476961230529625747109134997754594021230706725205516557884896347020395117179158637216683832073693254427152406930073556142272342941870142530895295661488087896194111553403544021906541231854328177911831296183108910411821344054719650897723396013029138105775098516194212729432203546290506777953272497984604994197833629518449354940793273562204644351803702964860737197302167717374355159770633149514105384654164351830938488406684230633426118159701416538772303814729648596206147421460568658655561663991926100220856999930683880953737557654205677312806521018851349329536678041236349696557213181045585485751860288790261428341106293462869235012387066717538017466875549048299768256698620163281289680273886572619993888430800988205922891708237855430543727263418256736202053003169154324238159401481272310430988286720391895118326828295002967320365531627099177909670310973438783303533043449727481110007646470441266990434172684920037799022981074798292384222726038177353403316939827759247466753440331645676653439646378385308394687313978017471670694711048469317099641469495293810179539880301154242480649412828647934564719145754508225389919164575710939125813052600990477125156858435173889726696560954747062364878236301604266180404635177877548093791530080473700317637438551343603886877104213739485409747835618046094093583343501255390955037632940065913020411184823180335517346664131715811953980041088464242199797885536487397975514649491903530788089357322591580370628041453293156459522098211028636133058084287801061074251544442946123579373611286575851438282112301552647017384596889539281657897293903014042987855865900899056976998171604081456103215953832317086208917266866755770642415645367569234497061693009609264017323310860258157183537924255295904995450025380356514171916536310580536448836435118699702821370355866563868145633858754277004389479783095027293519743953187887509333313573506645955394066461862898302762985318511319145795673840283652457801721242916119730641539274822321938619732540447225012295080010127393985805009294513274100149746229447318262441785261381295895722070001563899173286316840809940383930045984711101903074984448563843135245455185795420659725536783239793282720761580525409460934397783118753279676503288277387596378681168540800962374821630645539134191359507818043710798078459426248449195236646540185849454097963071251143743239856639406871317816155186277455085894400422170227696186706859283745039332293802015595913639928793038694040514027734780424692227414801429085516411763505878989008268907628784166119335828480886455701299244731696269656380116491905736319631925468860505634993165303105195126291714418807164460451348717064782934413738365361915165479601365382024828897909726642302242860467951995789635379758857192760921136408971947941769490771094929285204315420456181716136678026901879636678534467093833102539727590290845256901243251198587388623858776790502591479153397134580203260315869643794242618497382656807059232907471540101066150294201015439942773376900141617077461722426815683536418251853617706570031177206434941513700309401019399712915659044426405705056334283847791268368100993115411892377125750832065837856628668702726572079665417925390912070031734469343545448844535396690881158282117288997213484765054540975530482492991856981831023887406766971828447462019521726799888026080700297513806863778558072224808465731531444292568414566218157443631305232876545781969785207388287233877286600444990526091462068595904421656554490637036808119114254338043073458866666909535315542397991732117649096822220034975453266249117778789371153828407181907586895368590815673152618920994089292367220075885109354126339547542245916010077649573892070741272443652406610579409197331180138707486621132436361828912257825329168634006382709327578379894690248287144570672087985664337937754339058214515387648114056274259000619018989199093589701945818712253570152618028065050249085227634731574144201197438986084566812660150374244631177140902433221150362461920185014657917238122316058802030477168814539784773767023690140339420006989767243741600052798457473156406129442346576272110843177056970731753871219312480699090864714243470055215728757349358560145760960963496855593383798940556538254074070028938241969320290587211542480835912662332573696464513072531483361730488737558950264911370687133635585554215328469278357423207688544240289238266557627573668829742639257737560339533926941224220207437745618845117795730765197932882110862481880921841087082620474654959207355333288170009141608433451698926738619971739635863233119681877096550207951175939152795574728526617719998544185604998098443521999199363232944165473551690479556891744498408779793081203831085586249239857355219258705025666166796886637946383835388418769179551247789237513141874204270723475609274039688516214972511327236839506714502549096288750297131347678655662736145380291640976775195698328063506524742979936401395419323787833261929347418086441110814617299260726343576455763456713966882104050296838951168505480631797855828988983637789690191123514065450183123808835356905471478100310721114378592215224093640526111167169627520651853502014019152333869769007556944249460160744608773230883751295547162903475853249768055880385881459310416871674848527369978225267068714380734500973128816708484698909604674353616824011080874027073242903845381430480264118328675551410006302327127110931614743349240755493080299381392662647633105906271559527552978115536735740854312418252290280654259887955060704638609597484936553191999873218724043205859599593827676066138387887245903812004695754104592812138476071678119039890558113649438595699099032462326333038390650066106271418682888339908264881883845723852108050377280737938167957223731413356530912702750956840528935609095708947225059808395720920764869703053921026870790951453992140781345999115966407009142682032813925637991706135736254848363572306600884771874474046285486591709246259973377574017119806542161064219191522993311258550220638651231917958972869129034953486024044057492057681292971070381266053804940181695449404470482594957219627575379640569293162438366730202757368511896906874910513171109624556948548388517542571883097060337332709735539867869396920619434546094955761814191083571792692688717329767733505131047075394872208554875016148522683626532876289414758459542837283736661198264461317345267471347252309742928076460887157149335543753773387595898327128084998904741897817882726882471774212111521213901315244540261140930824656902118493028749552149221508568928758058877813928121784755607870591165278877194154221252120155320175763696998710230834052675140422884015676464744813604423496035445935565345371343057110442361510925062669444415779199036443069416460646547656750449236292664403607720071457019588400576668539099583494101462321846955864300064273120048758719941791678279768196914414870041357597373586526855411302427057514222055516134085170897252895217805794354184509361618032173189718029304563711934125363090107403090165582477540551931137660822193353023759417308584179546901770094901326098026654657922422602562476616669445201240139553037316449477305636255965915018908608602410109714990133333998950236455810927145746897571638475911818714184491902978705633165771259090175173536853195312034177773081779125531092331276871394140331771501190554722310478884171438519084507090735038633269819456638440043744239112758419612160309429901050421421410511072485272165419073526183058081873592829648630266393013839761476724481458336672233782277057234807810526638404694758793947354559788269139414075683045096999309850091741497585634323496659995326115658140120596326406737579172536616316809839547506714416292881511021074350945892031106832219416969591542463836691934730261718316418006764200993498585325167785828632568081977997792362542595734449972543140020466692642194232516049240900578385584871157861194165261384345803281143237330306886098998132021318166435115451296539465010908431174651503876239818816936427138290869567955344013078669573770603865823623303989425969786287930754836779958892516295285619954257613234320940397390417269345647945758442250484189143842536961983625097323469832316201826024523392193606522689967279885831070195256300661128243892492197565184322498943402908497045183592402438936686027087606748965605737261532266468344098063845000302467530256387318557034938407794234537241734908557574928340457113022771435573606979477812601795713046975091600941069379054008707699363807964734370609401182934263917985521151972978228267543479146502278719721652616407160551854147876179898892514225583477822438338707201794891149565339211207326687827825875826849526072472109421556751524451705374706320651506250733258373651924097342264913280902386076795728636801794402831996781580211528084531976258484846856665780850989619961607739879388464633232967810838696170986080499676135233048621637940787997846658487727012025969954116990274142338156024281054255519140060629156334227434237518199530591897501338869345921988008516562829294349897110359910450467940232287645616284300580181255484673060396240651921965681474487462012492248150704811039714799121161401032219451798893477739952373831693836240592708849483771249120640030327779334297837699842141380907947249793971182120153216928663119719937270135145561975572203261077401804864628719383563149926950968865627601512007227840887868483281328504019454052261013739797290806700555675086005036356604092172853953702933682715670324455605572285968817147050717968063563794888798522006987722803435031949383520363775711465854533727066090531441708328828155717518212323545821436897611133478377291008885308365603565424449341831282433295736479025488031473296241236335635904719083851929007999980966380624130680393860986673634335168312636074322397901800935663448874302475935905919764340412216081516210378848586732963813015707554336274083311171252533899201348734976295203508524477856426319231613282249145615865075055588668544259617612271010710990281722011590251375889766989546135101214556553387431674070664011551934730928467503635869882572690158282570506386908895450394151996163491061753748001264638873532229358481218219505742960196849769688781075512817559973503764868340642959946678104464901683140085891140316247715935764079598631541672585082726970972548725384307077589279886585304051898198805774093985664614089462619708876015706090225681457185061500464730558609669286153201086474791619927081892954671935049550860888588824527372066096126870845179068038459176440609287813376674358150535601532230233728862978539043229732411884498752136454436196029215821459378929946283211361084656815068194171474987936288114286534750747553985509940941913205727090412124372772927300054220749000715633565270302944881837999150981798870573882946709986547342130961283188645514145878658293589958192101858492254803301271699366856742218818997487951053591103324161365426571022196087649417076804418166850417033484093262463728903880652548055120134902187678973824291490987748124152711365290125291936807188605331155348760075075798977428347315121124131813327255415266459473559095011906638136656273703075242574112927739743452903842511060377687336565349110731899801826787214966908141655207897035700539773535137650912765768808773015596395090162189736264487748321668950366469613158038570287651230138643525234685368219135000624763316841160853160023963224755729153356118878699298182426795809049844262940446852364502970616188438420606114376926498320827721800068048843332553156561149660982907826385010362013753683517605829267543205248186195517300494625848079708348403422862172167397442405448829783357385403204142839379667121474199306001643135072887270816433846929887729235939193272073380367637941456259104,
    16777411,
    16777346,
    11044752503550564929821385606072384661231528587379665178865884465246671348420908166667209290850612409883981198049997221702208295636816176721690806080277227911587958360316708835752883852572803768270419859344876946470527588859237067,
    17206198519243260176486917594159266130551040308372284932486,
    16777281,
    1893664316414871477445088069488969904477997910796395834540552,
    16777411,
    16777346,
    249607558908612933,
    31956994279433490493834517294595107752267220432676416684422,
    16777281,
    0,
    16777411,
    16777346,
    16777281,
    4858980205736401601211041291976321791329928831820443351548294,
    16777281,
    16777476,
    16777411,
    16777346,
    6765331962360828024796846105536871425659335,
    455966154312534159493841179265921807581007758973382688801158,
    16777281,
    9226693027958742605174385658233842633824763696848255235289440955312956904278042911899098687869715489392398165814506466392134401020892797273972490890,
    16777411,
    16777346,
    1226231064301893,
    0,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    255124504569242813038435645716200379391570645008460948734342,
    16777281,
    16777476,
    16777411,
    16777346,
    25767059509474928663979320296038570498457620935,
    6618382142848444222173997097546445959065268157216194711028102,
    16777281,
    2860471524466059089428653922919813910672239635510176448648655815674419906409073698076983418417928309657720029618506729159510637115018563821580141194,
    16777411,
    0,
    152974649664900787493561370061926945695112500550513584978678677772495202992936803365480862040027850185248069014502741948120810719942938790645537641247031563706515566643497040723494227069170650644507504772323264719819842435578325020538162673373580524940790608549123524040574561599773163139891615124612732866287797855816812734553154997956247466390189156636495440962883044784303875182205640930892054063916794850795167318514809569870944395397689668084189864781,
    7247271677492183591063829551096605219168719803288303731078,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    67592023929428958090990205838760518066318534742528734822790,
    16777281,
    955672913271600229837319993035127797388988551913569456899534082562314554089599803784999019998949876816294626364685992418940810085422678180447732452610159947442941076564711987469162199986501941392357843505290255122244537614113955057269727693139103206205582536898132347285580621865697394289881687503110552796694524891014824966464916365142028929195261741925869745952943885978992212471576860287348795479974530684570408131984525978276558019958142170430749436697931730451607111813180511886633658067890641193293755532974810933287508618477609764330771915274919133828370668944259160210681957106954743637208165323423967667086,
    16777411,
    16777346,
    395706595556623356555920964748526495410866793424873276875918629500117848195123475923684800234821281544569584431133827294222297072082592877554770944064270928065387757610698903457515831168590543668167573220208536389237142910276850379,
    456873118275665024743250993098662194724065882781457324212614,
    16777281,
    0,
    16777411,
    16777346,
    211587939963205,
    566012106553447708910353611559867527869349665110920934359169386862040572077439608912124111484311529135723675641990318322494762368284806269310699458162635242130145810479643183029607251060173951259003998423797137771773224910293353086417481558073518869765972788924564537377002893999682298923408554885315771263047302898586617049824638693557822619660810208434914054853879726731003958207675354103885443062830427400277072756796193929302508663176625229529233356861722020639635246975612898384887604242068133390639723398284925798862228294872949924253178660515914445922658396662147999067425484577740390996739415448730421558511976883951640504691245761753241832081742414959267379484908806056526312576719505930462907187411770711979746037691048396745609639917794407600292979245338563855338309257437435417726367067811976154566419665862597036337711798493274039418058086243451200189616587724632962595270821626734712563022252215738434849591464113402647639125423735749082313082678583522285066290558750241139858524841034870960246745347937352016652,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    9260495353320832102090441634882504567502698232340925153670,
    16777281,
    16777476,
    16777411,
    16777346,
    1075001959913847173067197663886193807348167,
    0,
    16777281,
    821017257923392915651206308324079530472043848915528729002504,
    16777411,
    16777346,
    123997975625077061,
    1105236670704258730637678295333544657169736886118878401298822,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    26703104138689512124736623105326377056043533660566559218703827334,
    16777281,
    16777476,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch2784 : Covers 2784 96 :=
  covers_of_rows 2784 [
    0,
    246970871102314771213056159725060641223,
    14726928540975830202264927561714965947087737161114821099910,
    16777281,
    1431294714458384071671509844235948745406178807442950900331755881831596042534989888786764210164917898888799301677210249209022170763879998209440957066,
    16777411,
    16777346,
    8703049964112534435264507940663221924914366858858411397434891737049716473419049214754772444892588125557713768391024820617212211389855434005477974309194189796992609415646355863092825774014787894005985151696283798856834747807332401613844144748555068743005588733384739894988506241381792042867680850940254472965699922588891288402645870162480461912007135127882670916737350120974446738830557918589873648080048210167892080234539862729681874522355662037837,
    7464625721114278786803536029125206363285764064298200498566,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    19784479500621456692121868039888423421602755035735223468422,
    16777281,
    0,
    16777411,
    16777346,
    397951658604788205925115664480168336178154083823640576226197313740683663858544783543725165745120055855307502888908939268846556275640609667689421179709585933369033637999391301446055880893293715465592289083238225725653897931,
    6957627995075744531455146287451830205683164907261235627590022,
    16777281,
    550845175138036072293060901673013009075582307686453495235080,
    16777411,
    16777346,
    2059523405648197,
    1492800068685243320600551880515417762643267655027991290872198,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    0,
    16777281,
    16777476,
    16777411,
    1133803384869124,
    191001107445593300218040592315489210823,
    996634251505317172500631497432077415205933647264131491856774,
    16777281,
    1892746474482127103320830133552196121332829509642193693868552,
    16777411,
    16777346,
    1091197242184005,
    2559378715810414009943787013925981873346432092791620767875462,
    16777281,
    16777346,
    16777411,
    0,
    16777281,
    456876883399629003488707139872473862980806570181108296614278,
    16777281,
    16777476,
    16777411,
    16777346,
    2358843969844372727833369819318374755226055,
    16506230699289906339667942146811078262004494034469336530321798,
    16777281,
    265683866057055874682106428622210503161347355496184999117192893753290004882737891600937982485466704186235070443369901867387399017003119309349598610058,
    16777411,
    16777346,
    18458316892146530153121807874015387219269848266852588391418604460327647116560954748710319845277607939511144948547741736431683640122311713231566222676257885305957792734903693769623545898494462994032227332267212877804458070522588606816933392367766247283382670959872164517662136623652230991084052395429927388116134470120278808674657542458417579179022521089737543926386044661909302436651028315721536427443416284696758004710977180687113955623458019327654115886000797827093047255885,
    1307751619805756297346066935443241958456106232901847111205254,
    16777281,
    0,
    16777411,
    16777346,
    16778305,
    550303312161036514083743423154421594631863848310663708443014,
    16777281,
    79786670509818865843829977479116249315857849000794464061073687651821598205933186233646506577590913536545030747960264534213326280112251412986077050761373008218269583321155257793845626425080642476322861015485133758052092540288228312128822285672559414121058272965895606314070352957668226002993784668552045245371530431716630126744583490818586764220101349378977099871324565432914356971928764478210771759323394258978833314062856113597039264470229787558460426393811282504074740307244240463880782022800275219841023362800228150965346988326064587858913475466926081546565462233067459782018709488317204473042564338574,
    16777411,
    16777346,
    5060842602562606677689417792136485774485251543768813724709481863890099537763131015896227363358336897437137675544474668215051036205765669783923049343660811081390681859316832046890713204644204753456770280582691537050493758404158423518586983115,
    22126704618908613588363037591552436775010375714052958617990,
    16777281,
    1494954303457059217984584559232950038025525859435504875843298789458440,
    16777411,
    16777346,
    5067924674974021,
    0,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    549215399873834314383962925923687585059291060980910483603846,
    16777281,
    16777476,
    16777411,
    16777346,
    3573954951451262582814537408022744907403719,
    56502215062814114292949202820780507161084999170187274037002630,
    16777281,
    1307105188334028323186120162194556188202147082034094771569160,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch2880 : Covers 2880 96 :=
  covers_of_rows 2880 [
    0,
    5059403459858757,
    1777885710138262609331314513793436432877577705401320399208838,
    16777281,
    5308832895239054573950453359966076014258879850288219535502863365279240475904055232090917288211810396327763004718885874046869244683799625084638412211375788173128371359644705890761942740357082271738605794906254827687640761380799126855388359369038610422633533235808198013020803893529115666939446076300369054687483315652323220122936028749409736761296666009932051711001037955722214305596491019731074043245922666722566394506845777733390028264075082995783063696453816198847250451607457698553124868809099906069807024661326353438627483467272988577070635198127231960583768431755796094926576686592419321187096414592289079863343465345214592227474202129777747728547404738021182646291041033455036029032419876527165630869155790428609913268454317180617496707752051578303278472968144123344912690166081809587796916329434172580163476634521867676336972301929144815427870193459242480020634157011346910296751494119593061027658870693690296418031262240532017516148828815502331773800206396143352481256233302109456123418125618918499333374199400743974778433517768073763782003284341427863439737780251637859344,
    16777411,
    16777346,
    16777281,
    42695022522185895793166801203775235703811180666317422231942,
    16777281,
    16777476,
    16777411,
    16777346,
    9001915612240540801750968696296840384967,
    29122922108696299072493132877538187633068561027092818461062,
    16777281,
    0,
    16777411,
    16777346,
    17095845085286640401876474456968639631326894300315058047011928620569524714479181527445430650243253020708104872290991399610778652263083507019269383358196282516248678373502968760107475724010122925184085976530134466823931367729285829688225284548389168974573697588445468532712123573845145508817635231922314870823118081888630039376080018266792033517102673538062941758126210089434762201742906654456285132823444381829047093861688801468194652917867160516932764200616180518842823685209039693,
    1158940911239542871152977494149829683320104168724539509866886,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    2350238167386270059304762985602270366974065269591526321717638,
    16777281,
    1721791442614375931651384331719892164825239297659500692012598687186464111705085779225685100211683065332367591249839022725078348351156516186143749653860957599246988525943334364882477282394817307197406732555645711274390792028679775217101797978041852783381116235486770122928076475778029442103214180193183405789105119108288846475617083472606056968219999316365922107715571138184214669871082497435536409603123579626667994788343337009471253236096939389462962393302807138991997130214359002908839313492787559272796155595512454188309710299759080535150819702847191054096900700642354985750958588079416526972242054402958,
    16777411,
    16777346,
    23215159815843969920325881154991197524143467443608829559131422682451278452896830544595559041117584316704798061924046752322401785733045987644709258333530001748813365716674424031636526654840419792814399940394780406980888729080523,
    0,
    16777281,
    19220636852760322475027967149915723320564890063443800379916808,
    16777411,
    16777346,
    230417126920517,
    16564959052982789854488777476743277536382336845304362467718,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    1105618995124582532890682313745612140246307933355208188395910,
    16777281,
    16777476,
    16777411,
    0,
    11954003284369296638709343104078287229383,
    2344800053190893254025977020019827564836852197198894163067270,
    16777281,
    53845360799332256608307147260746471510549114454545838909031481864,
    16777411,
    16777346,
    1243960689299781,
    1307758654409365318418764520718779315953299144284820570407302,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    16092025123951156097441568384604250164394726891104071876998,
    16777281,
    0,
    16777411,
    16777346,
    526453616392012845741280221173926547163206087,
    2643028895850560545813150096072912654991300846175186717234526155724527908855860041632715743303386122098086411399623732195997151113861803241546394024558291620100922136298719352854563577478262138360588246001309863902543087773964297297052437136999225949590190755068783251938457315742498686613141925713660152623256863277845437127144638522537505496095441165510204864063076241625664249051224421762553908281919999403049368624982203628974315962680150234317399720138431435178642457998963040741250618192961823905768140231819811713216807698727732312129550872551450792181847575323972590813579143420627778156898931750966561212469493645760060771492942367240837411013757448340790194117257904984624985980315951899109170370410735344669947330859673034714401637671685342883937234524805341002911843591094301598739768745442038344873492716494335787314899086854715567529150439015933201990365485424053759609800746403957453352306944605545097666373691253696597186428120714758107322442784594683469698968979530574667480061495067942163221786758099734356748,
    16777281,
    3213138154429663907627521358397545883156775334950778191152425920926199767868281793807068264146224624135252694356145620632774147277186553241527206538,
    16777411,
    16777346,
    1883254401018729687029504393903658425435203261645577142869250937621912305514191119497794386227958361667329939540724600829597261883967833776713049022968782414720543253153363264572183446406013819802203442725941461697395046199500031821711554403015869325825465626498959861691261283111067020129764769814212521820606969015032558793289119829558132830001055884958550577031663467127293732708407953031806034308515140101936602497717349297615103694351105400931950329402063031497888589,
    8221392818442679899527858374093740520476675412563278725510,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    0,
    16777281,
    9272650726698483730711875272738766215244200586254840302320199033491932313979465386819150647287334197457647386218744506828131472239976813357431042030639475395686324345354124551209044655056526780123293970972904199373197881334595139027226160696369994656972388361360805930923344880857547441161658184943845332541991679076163004837275807610484019696600012780700598879125889981046105775244483840426077411153502822368160543400596447471486857164571592689121511449105108509610703613860964699799131552523258778552619401716951390212676555619233309587885287627652906079501280692184692354686913891401211219568374033085158286,
    16777411,
    16777346,
    198488235054508044501613889535591946455874787355500541772490494236097574500310157581183387736281063186796798365708170235391253651052780089860732836676953541531513621307261920361807574512323781722186696723055749535748811,
    20913091776368611066186944349392327592580619631432510243206,
    16777281,
    19253208133079911938038561649462995878214655891635407016722952,
    16777411,
    16777346,
    19613845437813061,
    25868603584508590451850865819445172173051401128472964554064262,
    16777281,
    16777346,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch2976 : Covers 2976 96 :=
  covers_of_rows 2976 [
    0,
    16777281,
    9787089311365900198729259251537075566806666030653114450310,
    16777281,
    16777476,
    16777411,
    16777346,
    199099972917087867977409214349425263047,
    45337469074091011453900117360164386455827782109999887581574,
    16777281,
    552481262848443075242898212830389913638169115925749734343176,
    16777411,
    16777346,
    2067975901286725,
    1105998790599284798626117113834699354195213963913776525771142,
    16777281,
    0,
    16777411,
    16777346,
    16777281,
    1185543560758594270533556698297187770100952429547867045893048615791262102606634288073647999205555244090795425960549464302580161945014323338783492843071796401373350935484846575691728885877845090664872793813986912998856580011345011784136209020208965789762253205920388055511033108021047174486193263158170637226062619995935592894053691359395305185031901318950350826002875957058340729311177464181440509568916324898766065110775648726067317841304208183265946179829715276061292437871954340023379938595484488463747320195708341005229776235051919624093711130210833025143384187393855492132449793837041437670797259215352987194997501472106748283062377137089451425022590862422763832694956226260478320416422629194157372212360579123358367337753329660284365243393496759659344400044152336329811121893992765493729920631147705947994192047127494669642397564467839250701653984676462756095080610020166250293839097968454234394796559942169618185165585200183662378092677917406979650168613567871597206556695828390777477738067744344192784960614503905912939276,
    16777281,
    16777476,
    16777411,
    16777346,
    4968887637740049410220823150608839,
    13787085459195153105842875941908068727545918492487255622022,
    16777281,
    140208143491912223684556457832473902572613078944849324956086399247740037564077605498931345026335921779732145986897185847171619638223989640777764521984650,
    16777411,
    16777346,
    32810437983327888491424781150349768976836867388266744345949715405710074364087015606977369512403859283034148586882357889069249211588330855311834235155463766573277768070495687515612088940506940498782968859301436611660655525773616903764867573158757258704963778561765914689997865729677894563092566403543366166994648917544409435161736780358205194950847841187301670976945949574113524797286255790708461813941767144165633102614815578581508943234130018678894002301329461187405,
    0,
    16777281,
    16778242,
    16777411,
    26449921661997316,
    16778305,
    256697466942409307967379281857511397183825473379440640688518,
    16777281,
    572094772723822823882801012219578378634308079058669237875687023811992604789314147846533929060353134709131204543229518097146674724823885180949603956826483638413788069481074833516488781393249828779052267925957952569164768264321609654868121545981943193184850764212391737412349680652535738285661341133187407361250754782498061612150935988136869010976871045893808732955012092089784430811855583451429404823718310590560111289122751100389384980509990516504893242869666084238707166303078442623467496947303644949273043017913562342432979915800171999077386821661947005641061842597792491944671867854169005414115160243250189198,
    16777411,
    16777346,
    196020366855382925196060167240354022104368900713477174370479767823766660310924240597194949845653413304867960251570734947384477734905927470758277194495709726585539833941790696184793015019353427803954239295610837708632535619026192808661707,
    3745131741240511304888321105998859256146038757388060813459846,
    16777281,
    1211631077999312918723781410204490900276891423048333439042056,
    16777411,
    0,
    236327001919813,
    1061132264821279482174898673259957461821932300249624966,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    4122334508787903758458355308880227829200988338680198,
    16777281,
    16777476,
    16777411,
    16777346,
    8316501297105465336580421447598535,
    1765918949371314444990104451585723718459211129057670,
    16777281,
    0,
    16777411,
    16777346,
    1099443579392325,
    38596824445808703323503609636889219805021923016995206,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    108272700171406305494218008054866317213886078609551750,
    16777281,
    16777476,
    16777411,
    16777346,
    39543200021448824767259034394996785607,
    0,
    16777281,
    1431297372968305743060667127927669086302301635502613870922171493110385372478163962806114270328698888229539188786497717004299071286149610809535316618,
    16777411,
    2740464683847940,
    48699630757720302119398343737676941410655593010950629182767105170343069161074499071525468139010882576608216628454534223567744958002638710210231375891219412585080290753353836832582304966952474491751433663177671799381005448832946882568467824994208057040916395950079275717346646130114539809778080811219577026957439845492216042343442687723476165646038828872999708769553633052994864494074009273541350251045335599253824419901345198866610494320939340621,
    1318080467933682765719183559871092800341590583308678,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    13089620506800925974930158065384747079675953976239485318,
    16777281,
    9082018442598111955986059433451605397768373711221601236501782833469302551259316607751852556831040170389021089194958953560975036227375270709198737711154680504821751685470594767845472941991069950784229766188406795624234991354780507362254994537505715145729227892252806951620539616482234160563320564362750481889882852579222661671486230987420658323998812699647423018052028945180961824859342352400624017468095904708981035203406338893097510726642905877401821852404657126492931406557028177263365114955310212815333545713892401064340142552963980856545033016804993883073437070226612914932845013541833401739654799348622,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch3072 : Covers 3072 96 :=
  covers_of_rows 3072 [
    0,
    164971627869027455185345713628179842850118134540507503491983963828986952188540418421518004747697510927255544440355175932584835138014367554259936207565982107315518742633869238704166369055571160017784855002616089413527439266507,
    214216516894628846375346996078059367758035524060737926,
    16777281,
    100173845273863445524030704337210571268339919172553078671966728,
    16777411,
    16777346,
    2167481720377669,
    3607470861080192788421596075505255046697137058751738246,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    10324634929930351770714348623579023168186612484960646,
    16777281,
    0,
    16777411,
    16777346,
    288756546500554977745640406139335,
    1252899885222477267695968610272368896521032733506433414,
    16777281,
    549224932421117160228209226661634763013508543501325047988744,
    16777411,
    16777346,
    1252825501798725,
    1194151407650557665805172823710558063667566203662726,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    0,
    16777281,
    16777476,
    16777411,
    16777346,
    705428088864590340334179254779527623,
    93434771361405786698889351953029899421898583314559366,
    16777281,
    85305283883842332905843503408529958384704647621594911745706064526350652679767758374160570905263707877498783000921734845220594004793482685656140859394037601202568512138,
    16777411,
    16777346,
    2271316722982224121188616375747110570074826920148707476274411988108218187950954152004559044345651410002785849215865538513817421815966142947242237129136400972589057355056340793608594318999243348947906428590665767554278292442834545132624521299254859322202592135426069208220254886638061697820192740439516404019816085191608563418430757106981065398993275603163071172762264479379943297126049290389878878396156227767263370605414433724779825051567238002828787795071821,
    154803838379708072425384974944594640799576783056826758,
    16777281,
    16778242,
    16777411,
    0,
    16778305,
    3260222099834598713789876891728287807200329239392646,
    16777281,
    25879630356416990868221664785483836713208633298962497420422224604453210996859189908578122734306476747626873606017340990405391153655077532502487318401750076150563356000726490005719697151170605267954888904082173928678368494762402582708999533769581115643506551630057935024402930652296032489486549750542241555382670818341525422051543015891417350239819262358566848902205007287416785094575370020436625209583951745632639537528703958225198425829108883608811498499051088512730355831240466280602356447811918309518414969220420908313221838678227890032971468692933766860725414776099950093697326101271473466003089103912227726,
    16777411,
    16777346,
    68525591838345051497442260291097943835027594473722101734392155336395485269876954694485008200298788570616056849892040080317749273120769114916388797690744757906400687126812141039468839713347824994226833065396382207263226574368554472139,
    90362058475205638864288763819101154422506255269523846,
    16777281,
    99778054629715837135605589057137834297949861826446551324590600,
    16777411,
    16777346,
    3279912626557253,
    2688366144642787177571929405809258788756694428053894,
    16777281,
    0,
    16777411,
    16777346,
    16777281,
    6161656324088253440696901264931985581392382651554708281889524937296933234562328531771856840371285581018244568913866204898538025190871382280155656013042161912977642866107092459763867132184923434828346431645530164715403935789588445380455723953451488709130924538334081571050751722267431221971010185631479516813699146764849280494807318063406839790465442174353959275786744745739634075286199210949776247965919609912840763161357220057469649796234251285640844121609290715490273670442651453598239054348024460810755281715399024632792018190034989468378773122430846473378596450737145104027386126109362210065759149368552743402342596167100295011064789048836510944246816233333995141104965592634708519238175871361878105200903322129940463047861184729808630978567008524688297828121171116266214989630387080307168346401111338809481805989415834925459709673019976923872974158493553008628200732884508128450060053961520813500372856529953357168285730961630904434749120281572055954538872040932933826023573779450470122625142238977673496461231189419090700,
    16777281,
    16777476,
    16777411,
    16777346,
    41346870152246046838297960989262365127,
    386005077370931926639297262633002251854845194291671430,
    16777281,
    3738600600178490362539451687685832915064460739724813015220744,
    16777411,
    16777346,
    5079469547065669,
    0,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    1865680986552400242768944240212214428719803116056966,
    16777281,
    16777476,
    16777411,
    16777346,
    1494606118977484769838847244648903,
    822461616696998528405692876244282493111396472768516092294,
    16777281,
    8781086861176768395149643935562024355988338224884129737084717008477279216820099217400655439976725213974538981377845558398906062468255879930295960202,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch3168 : Covers 3168 96 :=
  covers_of_rows 3168 [
    0,
    88193575587237687331134742296097619050327711472267231859871328366079265351644232206802317130263758878532650723011531948214723103879800896621312175469077132995317129452817539174356802249257585735638026778981201514863170779229859245023559757822005817259372412987937828564394974064977639109999014920823458257729940307818163333127861801756076309170343217017531307771028893029302523985952064510544899463330912880116538818900927340724197924257614203573204166640216029202335771517783964232422221,
    55183966520027635106436126867260985805506272198422918,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    2386559648828330009403736191272052432934503190655366,
    16777281,
    154395257491685060908664220603886309533965124966557395941872554990040347062490224206503993890926777964548303194164327228211021972412230203926187258293890964129789386936931978806522613742949641373312371051903392929335619234592481393003972056173887647598599310685925868386011196214967462938802199055479407441856788359248852011352207403641755663304472831179352710069858013219611528749024249676689505344192300697897062296044173570943351586062081602221600112252133295989142741684104424951151617113446201234360429601121192510948607534814992150181663582841367994599060183267402288475011108569601614709648577422,
    16777411,
    16777346,
    7051548250109169916826214185818510436261184360536045051050290155357984856747645809719624113686607937819420332540942319430584775291886366509451362232268423878445105199730562512112892543942377977585541424931185742539,
    5876562596180023356579361179850450405942877944312198,
    16777281,
    0,
    16777411,
    16777346,
    27630797167006021,
    752197082212114498670364605902206524420541379820679558,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    3557371904217810917740072979484706589847997722423686,
    16777281,
    633743093403891248691766481173128788398890036210954207816216117467471740895642748934848281277240349909662945523618280553861620524713654430137881699713805457623202622389683046348627450619005907040623984179997864531038709078981770535469578700650111440571282248823024891531328477071797292075796823960513280885116926870399821792170881626569369710920058362384521032579546833439367903619801667930745820331693608192189819908382343710515871654163169880191069614549201856102196573776861474237272140289035394203166342439661342082871874913219245367235241565524453195038364121604901478137484254412553432747097319521391006606,
    16777411,
    16777346,
    19272790575792109182248135851786695,
    0,
    16777281,
    668354841550109169666346513017523257579584108205822319821320,
    16777411,
    3292694466007300,
    2076428396925253,
    2758442494031530264302041910344053342811648073691526,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    219181276898246499790663858419389944462117607963652486,
    16777281,
    16777476,
    16777411,
    0,
    2856412198910146242503270347223089607,
    229761535885568465459856151983249439237413151176683910,
    16777281,
    127224085079551536227292730130360470928911689909137850424712091522018861264825035867897002779400640924751556441911329127352047070935277227074757149322,
    16777411,
    16777346,
    4801973915517934897101874142183564263109461363804771071213529462128038262097850585678389975012468429938434630782557285001531434155268293404913707673589938532637642571133782897998723672983411717289395022929981023416837447521908722260806138075604947330294207976284906000341019096024783689336805559048049684222830116004984855681687663698720443156688688130356992331753802612139653448887382968498056506816991245772791706408834092807394324936220335117133,
    3752238423927441698280230801287558652769804824375686,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    90362443400876267413421959726443009442823542277173638,
    16777281,
    0,
    16777411,
    16777346,
    123404533471344213917055929410691627430744980710478504728032610433138277451134885492476913970123646486642764222194246539379231332455787927686442599273381155713438819680362019625876651275040754562253200228396610157835138865435890379,
    890931156828090868505720037463497921056029688092193158,
    16777281,
    19269967200619629572186934967109594251512773300473817779438088,
    16777411,
    16777346,
    5076720767996229,
    4078996275969500249966395515838769256654753794912646,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    0,
    16777281,
    16777476,
    16777411,
    16777346,
    3495880350777549323696102431430558151,
    3655407895752089474809794519906996549546365927059846,
    16777281,
    1777975111734094382752228617635295209681530623441021551991077241352,
    16777411,
    16777346,
    1416103028855109,
    540237870935080606995474640672728601028461844598297987150214,
    16777281,
    16777346,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch3264 : Covers 3264 96 :=
  covers_of_rows 3264 [
    0,
    16777281,
    161186969607409376459180143849958122656474550029545862,
    16777281,
    16777476,
    16777411,
    16777346,
    7622642463729607516949195912135111,
    1518150856221850753798112634333052055525595413508486,
    16777281,
    226867174505718669382044875294275126642287839228455513277045010997423651504792028192060147418631132780313237351622869589033190730243481830867157642,
    16777411,
    16777346,
    51379616083716617626611472741615453652077479692844155982576996092466819952746178954936292744323309371433555349158294859932947994298446401971035697611828116587141160227623188957317963157920072198059956766182535425203717081872330269016868895334506037617113268640670181009447360006019309124940334995112991245210199693836692842630340255236840557871233004011594819075613832914349329768413013604556732168189499854434038141180731431517851195930215998666389847835324432225101,
    153629357541009545122680499233318176978696006214381958,
    16777281,
    0,
    16777411,
    16777346,
    16778305,
    54948843827116165109750434751456246072792767514308998,
    16777281,
    20150031234313709187484320829632851620259191276231921412252080686961005982147649656048198608679707676652661330173330898424091969981900329576117242382710657193911559348355041510268821558855472456379744674660088316402415662778052372596146900570355623592840511191531288771698298212376829553504013240078583814245153607923555151936791729488360883686508059767738762266157912536786298796161943007702642234513354122594956463399914301768660390617846495144810408944422358498814975696017024156191345112908926338579913517559693136214771747153554619470006753912194652822666198842383307423835025561409450399970300842894,
    16777411,
    16777346,
    4566823020307014503651437128035250365594407032435425940218372162935671170684481086967037284777777196839808989870724723488605505503736855359895070863227309301912240310469618683975511789700943765034000910495210439194229985995,
    153216006689514723611513390176897971491919385302430086,
    16777281,
    6844290808009551647462928415154825889129499880551594260381736029488606911522158543504713810795721000498263680557920393555370437528235895403854653713477870076885627454144227925820052166815971011625544476362930773604335221571658724141184172717931142746683910640387309453736836997059895242974192744205086768371315860774008999050601610534666455926243653884053223296115514995335157747044106077898318272741525341760516648829072318890257194199713305769289641573713655410378908386685621273977080115094355068291775568376078717577733755559471363355105029187840715743214460100004321015192226647637922169810890674528323841253695342577718261644097560030342772649152075223627791228402189622688616767818248057078313250476786499363437337025822021326161049144765913778886557769851628588950363102463553338468164415299542794027103313759346797228360319350884740426841913982213913045577839149534535075703041258619967404787986465696117570332785485079868372082234758193300395967053905440220889203926873576330899953048037031245256484644706576087367261645339574239946105978427864489025060627138589315270378739312949036236215101270810010719756192630881830625761164830349485296238169111038779830036838941324455986933166008023226132583265904058735777199296727291748087036640731406015874589413992132329345845746218791535934110787968003211148647450370842322065932283910919757645608492677669660310283484731610095324354185113154125943160767184283611732270216697449315461461808418826040804831062502726928012200852456850879419386627786391357043556110477574429735053166927341890730748264537922144766320141303964153852322143915835122952658484790853765022781623734701472696027914147895077781900883951126115888419886380306991952430154266861685685161919707110488078739883310965729293901760342149987563457811784608333243655412477282263691227970037240360875096944713926780039418040313431781834279656009910553935333772561619352015714516133203822927292675603009877223870265420164727109679821261738245829371532580953497006963016288798521156587879421077488577564667712593022667744012330251104149288100869774350676220395962447596316226297654743500442205752891295421418249374071598144142271518045192719451800696062882594366196129489300066104385293594595565597809899976355874708242845373745737665168145613980195150989189247210595177975821536530384458556386324392302575083266977428295505937858139801503738179068163904848622117970867275312863206032718921172434336663755906750890602913381928734076500237771987482380168158740184582060413594563724498155918641635333720582441840703561199596060064735309471365418247968928371753184914184635789428743168709974038194204411018709675746656499748341434653395195288716245184340588922824644575081226081675604006677116921015790619978039809604583905710935365877654017015541463425992962044130866532987346975621990959800392037900200705904513874684802436690136122247522194839349001593895581631621335034667796207680854642694639157390328835395348573832680208453018971581931568730485799625592529494749583050446362858457371559934008112743243130030332941897383714198901422403342280608711244074057568883674126636781239131865796732046544954928356153726579527709641399214067880255952196271558037450673918864274494671048624369995768842571960233927372861519973821724576626829979800980158694702958120808887198088508988534450904979494083733396895404353017122129549702763931425438801196494598347165740825693874950195019664364141916028921617670601322057854393324908946556241187365167291145907346889251619540835867181102942719206196654594669077655466328152366888501379197943936807591461200016428222084831931620357271413914606510635790943430426169273261211581985759316466939060309585064067143270184299532575980077993258522425459851248764079175409669230249562855665996720519586545990474748312589578326892677419741513103642271781879964729151335553406227020580965686688149009065412863224001469596660523208022972120532180179124364600101384656318524487893569346544056527508405107882169047368221059925716921390999385309978975445158969386325373781198213202830671508785214049089162731303731081628980907698413619063459556395642625279135783406581110991497925443582383725431341936162169364968066839231565593649685589665423261201506871616463258683226471121066784533539801194355137777813213400706876099555220415912430975641004312290341683182128440188725406672066688181084863886125743644332841788908692942342962628787867652657850477132798705024841999659448679789279309348025976185266680871790027561249297409422816550283272085795645653403643573248953593797462758154362568806833774751071812438938963723563202632235351999025575982607804699004400450959708419281936279931918345840985514435204874804531120624087804126096528704429916246840826129054394700681690208851220983938766583365624632773850661212968301743461127704083776785203941568415029337138005218337518878216568233885775271273018705015329249194704920132819288006895403887841060009690610999643402526585954677414809690350254089043156475464706051909545161544186806222847785397734622141662100583870981513726168022582106081048345908466554295677256354809802281091357917420727032764868104827888308972580622346507747233626708961320279737620572224008550771984498073966584808116859415240922777064486314901961803645664903232113242905571539107084550809654842770337859541957355023258778652001862854070063249883605520754016174726900490895758181932808911165033677932849918039473768055502283249646528890318098873095251244128082047913595351230133429329567200598815092705456401847918237288788366253505180051778569966668697703861317235895154529455339143085598140307118602834463972239464150198496262341659319276642968055736340267355437338592773039705436602384814823760166125279659187700235491568321404396172382420607073607724362927959125864416056389604654955218261652067861538757702792706059553065925173540455536523828367638990746635224751454878782956229016337469070695166197475650945254341759216151542565800257118854604968524227961101472528602161941515884644142106611617278764933610620679516125012392216815942809983066274856577040757668817934952211139256303062463874585688407852266587906727463987286115640616535775822694683859984975144343965869220503268989695119497914471099428815665584392136710184622975699794091684582779557298922805312773553137952420760521531926286414530168622083617239305330565870407230370337143569601902569025238907698922086584051699701805473232925438644352007766326457096346343636714566680716740846975203948480569847327789320491811151289911969652221504069434159704472462442405094499654199622506396808522944538678170684552803148343784594794466424950462850789692541197159237628998895764841551262528189544837623912789936645082272668564745267626084657311134935013114769601286182695330312087004558409650329237096864300490448691264820588306031354833876349984773411479318305453532291607941845991362920554972174855646929298767594740288200174692606610626215434038387676310150814216858660813787701246771002182103731754071808725861900262992209430458156545795503071798422547712455640864281958022922933673007444451374840577285216165069761041237102859450862016881050910416323925716362288567218940186366416673930259371528111230630239062375573282053493645667423619935507575145196238249974705498023527989826155186809810515203988169776699027829215779429488989377679150750923463404468361571599192681084729749607496624783523364113218763087075277995093763947922171869854012838142832943154980102898291179888867584404339000855283460194571437333234745684065817495135973001051258318896577922808027812924885482525468052670974577786053660834296246058865227659641643973640846105908256532391316831753509142357206342949723917234042726885064270453962308923321031341930771059574187819569208431549370834849283523266169442357243105196968289114599029725764006063475629683170052401857189016209531593073268613596636838102109845245071968032611465260889269923531282357439051572179063667524848086714943465597505244390921549856708588241572614255871380418068667487579217398207726971137995976482125270532548551324344889418326238622543848541336548310535339767971799765524992881763357170253709622615693311559419296187505713051420629255647910394410782373485088565239060860980556089248672652322997719245602866295073355953562423646064286403822851977348513452632686740905937679019604796783061774517715618692184688007682801009101795049130350047209035285408829436914787945102002371351227971794140776916036676448604659632485593787517668495037004688554557800489667149268719852955872515229184304441110796458534037885200210261134390059380374746528884138788286535939477107624063364153743236928197347094276141927906413689901386462731556454154117114195224289566993171380777792536672637674122029003855542303358283840698304414996122,
    16777411,
    16777346,
    1261690314297669,
    0,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    304861101786176229966458843378690471584867632231248262,
    16777281,
    16777476,
    16777411,
    16777346,
    1358378176770931223248211437879837127,
    457266779766285731059187588988186773450119424314995078,
    16777281,
    8982819774886729467112535798352260070965007854174012293808648,
    16777411,
    0,
    27656017214968133,
    108274285272146560273609997161150750160656350765412742,
    16777281,
    877867859020189792500649633322783138400566768992517893812896110413763210984947490312355262527506290803982691308995036331922811371403743633967816702071233074515712237049868843756083950714305533341492182816864365691862912388906689429696507248924151247405806565734452455383372006965822950292859299327977588685174872603434597595291051009438922715577606054226633094000769509127046717304188923490486568677160644068148827957427136853218602086781724308221055089004121721491971444929516262700553246825737551248107350982751124949320431551266242228456193654354607888806512254181593011194668612293581697064388256276827052592193863249624836321114331965864390110122578838962400335158643442576268301224584023436556410102272634849123619751304418603699839429523351443091910026496648988518809329282609466999694921891184234309452522309487125284015447936187058934311289446234375100553087603264470708274173905924502314758893322810144703072008074351391648445584480675534527142124633174226143501239712449451822663628519487149429725247456899942028764332025277115798347682466746515018909737857472521371665424,
    16777411,
    16777346,
    16777281,
    765725902673187970555927375614990337742141874954596742,
    16777281,
    16777476,
    16777411,
    16777346,
    10656502564093527443925256676327879,
    93241663653881400574101044303671641898500523089228166,
    16777281,
    0,
    16777411,
    16777346,
    5373771286957085629464255301412747131858571999188955323240995983606026989284302503459971772469488101641494591218822044981791329668866712891613833254479400066201638695911852630313445416472453113555576169246891502767420844900524011604764861228128275404472929944707420318012589994255880614644573819503034167307071487735918316548465993125380505386037506978973943160930174955999020158915449468775680566797764672322450110526545449134378229412070835175362122943640077315285947213,
    1318409565132841718697736246963353440118812369506503431634075880334353036733568893664838371694348639689476737740239658722246716803849582386460354295202148105545967652596131308018693346268399858175033509172629272885628653619065180444464157093865177780745077882831114968326966134783320433108948973373177490045877976065401467185871724731362438842565313938186917064119646775049567560639985301545833204526272145370054570564511331243533445263384954511128947426998511605307912124416967567638151726803497726815762443321280065925452911331570748657217958157642567001843187285767697921026771073699421289758829778053645208474142958090399446334647774151892145872414199093161266515440102037446920769635035915669764712057706194249422224893736067948272135771405314815788296400359108622747357157851732200614949540267852784759528288840677455287701439173545493117084964300961451243116869126259802172225454251975226656476241231013397096017197037707213559633541060782663885967761063621798438263746601831474240083301191994363244516014839646579581708,
    16777281,
    16778242,
    16777411,
    16777346,
    16778305,
    1622873471291230013593678997461707631923093269672326,
    16777281,
    1188940313640425775994427254495581268042731892280155969276011220313968101269607861662538888679994256758706398272720264922002144795953665949984726899043343898111297913259595916298077739536349815877369746393349381849584221973911751905748081781179290201343503587570482629635196353939525422675771965422804389288053090139683555674800401376827073240894226305189915025523100708953031388046989681105732141473154669564864150789978570433440267531235038420058534817752104441785043050562983677148521418731406044176185533745346484141468477884663229953086277176917631288695191572720400109244660935433538299782933598674732017148150207374,
    16777411,
    16777346,
    1811326187598029782403856040728751847059568900769722955827766935361552048206009254934579646927905091857167043527153322891502037635399372054137805981357325835133722237513912002522272279747782119662675835746778699082076951061058071679691,
    0,
    16777281,
    1085151648465621063990745972405285438236902670951306108109320,
    16777411,
    16777346,
    264776932397381,
    4802281362508877957577788791241998592336499656651142,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    3764507712702762576778547991058058921305873687389434246,
    16777281,
    16777476,
    16777411] (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma batch3360 : Covers 3360 96 :=
  covers_of_rows 3360 [
    0,
    15358642111032378597546903007985156551,
    457108419709883212281610738453781215803060398569058694,
    16777281,
    379503570230563056262056832200224151241641308842769424351752,
    16777411,
    16777346,
    2179026592469317,
    3947721366629390548285682427354001021347293523112326,
    16777281,
    16777346,
    16777411,
    16777346,
    16777281,
    359169037243497149229110936123524185675330979874500998,
    16777281,
    0,
    16777411,
    16777346,
    173047309476345382228755063578313159,
    120387200379848367347668846239298240004289062379679284135608431328443500665655039101053835896699275140060252781081066664358548593296907247536435224248696254612876083274960910265434166829301650483982978631502436140787577678252116134226375341866993550646461385613891755628871286486513124636987085267222640807418993321801875812179206954534144692665105544907726184380771683927894691002572445009102424694349556156679407648326360961289807649818683363496451711109135898077967319249521967993977878451937899530610713938344600124104213332341346153241240710869254708481554398326686593538102584910716652993865960320075742327255253046781836376504162878119984750773047737858315919000339566082852131701924703704909369493428522216430942782990575538283193356654261868982110341927420493253345703243870019890359678595318372985003505860603885060741893972490062069349070130280210403043283344735218310127976365090963081854489976469296236461378456370957994859295545763568518065805697966005956623520449837436227291756910988754935184037144004231947020,
    16777281,
    1051534683789880422615902639304825432315997435253855728823169533740140543397940056233129619855286185280512168009214339277427272852584639786454696586,
    16777411,
    16777346,
    128983497244458726088106153691947749245602027179364957375658329783246488568743416700824096096722600206631495500836570261122927292577339539593893616511379152183202027790783827085863803335437517984733027283306548365935490263338118407067749662986277188517067302662815126792159163187603348482283236342886958401568712052833400987671011986992472580998720988830543441510115065761538638806620770384897978032744391051607708920233771579185360922477452362128790349,
    3850830907563104654561874131453892902321735916876166,
    16777281,
    16779394,
    16777411,
    16777346,
    16778305,
    0,
    16777281,
    1131868228812711573933126852954987332246385301211218654591643393573813282992186155970718106739246612323537704291064319549053704716161976568504670518828809359172189797772432463403785797123788198535631808698705828915080320013072673211821143644632784088624338328544197306622223617796389550615144554208805656018684977279596199273040298835177446192395580559847443223111210775861226157297953552914230033688016286516750132708626315585564725018334358166754125174030211824566322448657752162170241241290754752486540916881676949106196664473979255588869059334423667418276450311161720089287998741296138403954550424899736462,
    16777411,
    1182181896491268,
    22252059513278211023808031240228868934467501959253018802599961809409772658644054894884173739046068259075057637722128323422792074325164271816693192387762730229839400106616150439417070343760650262378188463966219525838459595,
    161305304547220381763719085839854309656704722778747270,
    16777281,
    11090078236829578176397188049203103727648503749171930573341192,
    16777411,
    16777346,
    1425586316644677,
    3667069387929034311719713691640104707744527958467965318,
    16777281,
    16777346,
    16777411,
    0,
    16777281,
    183607212819000717245557031389350226122934038523048326,
    16777281,
    16777476,
    16777411,
    16777346,
    2569108494214792814115240946975175,
    9861022350443319194009282975709455420860823391728006,
    16777281,
    3235128309285114961851095573001239830974750573589713655988744,
    16777411,
    16777346,
    37632985859625285,
    131826577210366857452484379869179105949365060715442566,
    16777281,
    0,
    16777411,
    16777346,
    16777281,
    229680767515796508922895706650150449889569207092277638,
    16777281,
    16777476,
    16777411,
    16777346,
    50324695783199677593141170229232071,
    320279650176557823851106642562134411210625034743738758,
    16777281,
    127224187727453617505045082910637361274847198397078226103868717104203206790938960179352176332781304909144376548231783420966759618253319548479530418826,
    16777411,
    16777346,
    95313445827472620650244475715891968979960268430988427856324839981510157158661420080138848587606900329969505793281242868042425918544476753032514212771815175394944372904111916418137306538032211192700109915719090177306953362512953016152561418655001353214147313702220970102343304715844201951234652696000229280420169217932131652729000206854540515519343596955496417076376587902579101399973989346218494193268375104818159020951134851740751626511904094987482741051401600990381186276661630621525486048077,
    0,
    16777281,
    16778242,
    16777411,
    12592364031840516,
    16778305,
    10629159857983032771248930091007322949775219987870086,
    16777281,
    16491017017133317027962946349839267359320410218360538568721427917167457809086748250023262293382088003592056021479293575936239361584014158924876550963364365876519519745543151647972373343169852084236783116428676282337621235163637494040908962251405109149802400417074910629521862216203861200695079697669679888797940362803418826774423371946652046188245807368347057303385781234167034822351030474015917513174550965029843848113116555313626863974957991957196089103804728712464495557090647803521491740679172949511724835970112551912069520084535989195360287037304892535127348068623503665794378627487062939422528939283342,
    16777411,
    16777346,
    903266706650191134759848657197895389202357492054818598878007869740809198849477904719962259922779376088852222957584552699150690667986205579808027879043528540637550794091596514587179238653241104867175285123511074109711428494639035878045595493061323,
    823564458548185723556130794024186628405924109250056974726,
    16777281,
    1303222613090752683482701409555923636187582299547241763865096,
    16777411] (by decide +kernel)

lemma allCases : Covers 0 3456 :=
  (join (join (join (join (join batch0 batch96) (join batch192 batch288)) (join (join batch384 batch480) (join batch576 (join batch672 batch768)))) (join (join (join batch864 batch960) (join batch1056 batch1152)) (join (join batch1248 batch1344) (join batch1440 (join batch1536 batch1632))))) (join (join (join (join batch1728 batch1824) (join batch1920 batch2016)) (join (join batch2112 batch2208) (join batch2304 (join batch2400 batch2496)))) (join (join (join batch2592 batch2688) (join batch2784 batch2880)) (join (join batch2976 batch3072) (join batch3168 (join batch3264 batch3360))))))

open OMA.S_oeis_a272620

lemma scale16 {m : ℕ} (h : Sol m) : Sol (16*m) := by
  obtain ⟨w,x,y,z,hw,hy,hz,ht,⟨r,hr⟩,he⟩ := h
  refine ⟨4*w,4*x,4*y,4*z,?_,by omega,by omega,by omega,?_,?_⟩
  · rw [abs_le] at hw ⊢; omega
  · refine ⟨2*r,?_⟩
    push_cast
    linear_combination 4*hr
  · push_cast
    linear_combination 16*he

lemma positive {n : ℕ} (h : Sol n) : 0 < OMA.S_oeis_a272620.a n := by
  let S := {t : ℤ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  have fin : S.Finite := by
    apply ((Set.finite_Icc (-(n:ℤ)) (n:ℤ)).prod
      ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset
    rintro ⟨w,x,y,z⟩ ⟨hw,_,_,_,_,he⟩
    change |w| ≤ (x:ℤ) at hw
    change w^2+(x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2=n at he
    have ge (t : ℤ) : t ≤ t^2 := by
      rcases le_or_gt t 0 with h|h
      · exact h.trans (sq_nonneg _)
      nlinarith [show 1 ≤ t by omega]
    have hx : (x:ℤ) ≤ n := by linarith [ge x,sq_nonneg w,sq_nonneg (y:ℤ),sq_nonneg (z:ℤ)]
    have hy : (y:ℤ) ≤ n := by linarith [ge y,sq_nonneg w,sq_nonneg (x:ℤ),sq_nonneg (z:ℤ)]
    have hz : (z:ℤ) ≤ n := by linarith [ge z,sq_nonneg w,sq_nonneg (x:ℤ),sq_nonneg (y:ℤ)]
    rw [abs_le] at hw
    simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Iic]
    omega
  obtain ⟨w,x,y,z,hp⟩ := h
  exact (Set.ncard_pos fin).mpr ⟨(w,x,y,z),hp⟩

end Four

theorem OMA.solution : type_of% @OMA.S_oeis_a272620.main := by
  intro n hn
  apply Four.positive
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : n%16=0
    · have h := Four.scale16 (ih (n/16) (by omega) (by omega))
      rwa [show 16*(n/16)=n by omega] at h
    exact Four.allCases Four.excOK n hd (by omega) (by omega)

/-
Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
