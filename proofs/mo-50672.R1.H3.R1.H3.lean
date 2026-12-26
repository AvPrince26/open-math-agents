import OMAReductions.R_mo_50672_R1_H3_R1
import Mathlib

open scoped BigOperators

/-- Every element of `AlgebraicClosure (ZMod p)` is fixed by some positive iterate of
the Frobenius endomorphism `x ↦ x ^ p`. -/
private lemma exists_frob_period (p : ℕ) [Fact p.Prime] (x : AlgebraicClosure (ZMod p)) :
    ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x := by
  let E : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p)) :=
    IntermediateField.adjoin (ZMod p) ({x} : Set (AlgebraicClosure (ZMod p)))
  have hx : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional (ZMod p) E := IntermediateField.adjoin.finiteDimensional hx
  have : Finite E := Module.finite_of_finite (ZMod p)
  have : Fintype E := Fintype.ofFinite E
  let d : ℕ := Module.finrank (ZMod p) E
  have hcard : Fintype.card E = p ^ d := by
    have h := Module.card_eq_pow_finrank (K := ZMod p) (V := E)
    simpa [Nat.card_eq_fintype_card, ZMod.card, d] using h
  have hd_pos : 0 < d := by
    have hgt : 1 < Fintype.card E := Fintype.one_lt_card
    rw [hcard] at hgt
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    simp [hd0] at hgt
  refine ⟨d, hd_pos, ?_⟩
  let xe : E := ⟨x, IntermediateField.mem_adjoin_simple_self (ZMod p) x⟩
  have hpow : xe ^ (p ^ d) = xe := by
    rw [← hcard]
    exact FiniteField.pow_card xe
  exact congrArg Subtype.val hpow

/-- If `x ^ (p ^ d) = x`, then `x ^ (p ^ (k * d)) = x` for every `k : ℕ`. -/
private lemma frob_period_mul {K : Type*} [CommSemiring K] {p d : ℕ} {x : K}
    (hx : x ^ (p ^ d) = x) (k : ℕ) : x ^ (p ^ (k * d)) = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, pow_add, pow_mul, hx, ih]

/-- If `x ^ (p ^ T) = x`, then `n ↦ x ^ (p ^ n)` is periodic with period `T`. -/
private lemma frob_periodic {K : Type*} [CommSemiring K] {p T : ℕ} {x : K}
    (hx : x ^ (p ^ T) = x) (n : ℕ) : x ^ (p ^ (n + T)) = x ^ (p ^ n) := by
  rw [Nat.add_comm, pow_add, pow_mul, hx]

/-- Any periodic rational sequence with positive period has a rational generating function
with denominator `1 - X ^ T` (whose constant term is `1 ≠ 0`). -/
private lemma rational_of_periodic (a : ℕ → ℚ) {T : ℕ} (hT : 0 < T)
    (hper : ∀ n, a (n + T) = a n) :
    ∃ num den : Polynomial ℚ, den.coeff 0 ≠ 0 ∧
      den.toPowerSeries * PowerSeries.mk a = num.toPowerSeries := by
  let num : Polynomial ℚ :=
    ∑ i ∈ Finset.range T, Polynomial.C (a i) * Polynomial.X ^ i
  let den : Polynomial ℚ := 1 - Polynomial.X ^ T
  refine ⟨num, den, ?_, ?_⟩
  · have hcoeff : den.coeff 0 = 1 := by
      simp [den, Polynomial.coeff_sub, Polynomial.coeff_X_pow, hT.ne]
    rw [hcoeff]
    exact one_ne_zero
  · change ((den : Polynomial ℚ) : PowerSeries ℚ) * PowerSeries.mk a =
      ((num : Polynomial ℚ) : PowerSeries ℚ)
    have hden : ((den : Polynomial ℚ) : PowerSeries ℚ) = 1 - PowerSeries.X ^ T := by
      simp only [den, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
        Polynomial.coe_X]
    rw [hden]
    ext k
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
    have hshift :
        PowerSeries.coeff k (PowerSeries.X ^ T * PowerSeries.mk a) =
          if T ≤ k then a (k - T) else 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      by_cases h : T ≤ k
      · simp [h, PowerSeries.coeff_mk]
      · simp [h]
    rw [hshift]
    have hnum : PowerSeries.coeff k ((num : Polynomial ℚ) : PowerSeries ℚ) =
        if k < T then a k else 0 := by
      rw [Polynomial.coeff_coe]
      simp only [num, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hk : k < T
      · simp [Finset.sum_ite_eq', Finset.mem_range.mpr hk, hk]
      · simp [Finset.sum_ite_eq', hk]
    rw [hnum]
    by_cases hk : k < T
    · have hnot : ¬ T ≤ k := not_le.mpr hk
      simp [hk, hnot]
    · have hle : T ≤ k := le_of_not_gt hk
      have heq : a (k - T) = a k := by
        have := hper (k - T)
        simpa [Nat.sub_add_cancel hle] using this.symm
      simp [hk, hle, heq]

theorem OMA.solution : OMA.R_mo_50672_R1_H3_R1.H3 := by
  classical
  intro p hp K m S hS F
  let s : Finset (K × K) := hS.toFinset
  have hper_pt : ∀ z : K × K, ∃ d : ℕ, 0 < d ∧ z.1 ^ (p ^ d) = z.1 ∧ z.2 ^ (p ^ d) = z.2 := by
    intro z
    obtain ⟨d1, hd1, h1⟩ := exists_frob_period p z.1
    obtain ⟨d2, hd2, h2⟩ := exists_frob_period p z.2
    refine ⟨d1 * d2, Nat.mul_pos hd1 hd2, ?_, ?_⟩
    · simpa [Nat.mul_comm] using frob_period_mul h1 d2
    · exact frob_period_mul h2 d1
  choose d hd_pos hd1 hd2 using hper_pt
  let T : ℕ := ∏ z ∈ s, d z
  have hT_pos : 0 < T := Finset.prod_pos fun z _ => hd_pos z
  have hF_per : ∀ n : ℕ, F (n + T) = F n := by
    intro n
    ext z
    simp only [F, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hzS, hm⟩
      have hzs : z ∈ s := hS.mem_toFinset.mpr hzS
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem d hzs
      have h1 : z.1 ^ (p ^ T) = z.1 := by
        rw [show T = k * d z by simpa [T, Nat.mul_comm] using hk]
        exact frob_period_mul (hd1 z) k
      have h2 : z.2 ^ (p ^ T) = z.2 := by
        rw [show T = k * d z by simpa [T, Nat.mul_comm] using hk]
        exact frob_period_mul (hd2 z) k
      refine ⟨hzS, ?_⟩
      rwa [frob_periodic h1 n, frob_periodic h2 n] at hm
    · rintro ⟨hzS, hm⟩
      have hzs : z ∈ s := hS.mem_toFinset.mpr hzS
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem d hzs
      have h1 : z.1 ^ (p ^ T) = z.1 := by
        rw [show T = k * d z by simpa [T, Nat.mul_comm] using hk]
        exact frob_period_mul (hd1 z) k
      have h2 : z.2 ^ (p ^ T) = z.2 := by
        rw [show T = k * d z by simpa [T, Nat.mul_comm] using hk]
        exact frob_period_mul (hd2 z) k
      refine ⟨hzS, ?_⟩
      rw [frob_periodic h1 n, frob_periodic h2 n]
      exact hm
  refine ⟨0, ?_, ?_⟩
  · intro n _
    exact hS.subset (fun z hz => hz.1)
  · simpa [zero_add] using
      rational_of_periodic (fun n => ((F n).ncard : ℚ)) hT_pos (fun n => by simp [hF_per n])
