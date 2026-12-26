import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Proof of Hasse's bound over ZMod p (p >= 5) via Manin's elementary degree recurrence
-- on twisted curve points P_n = Frob + n * P_0 in RatFunc (ZMod p).

namespace HasseProof

open Polynomial

/- ### Part 1: Elementary integer quadratic bound -/

private lemma nat_mul_eq_prime_cases {p a b : ℕ} (hp : p.Prime) (h : a * b = p) :
    (a = 1 ∧ b = p) ∨ (a = p ∧ b = 1) := by
  have ha : a ∣ p := ⟨b, h.symm⟩
  rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl
  · exact Or.inl ⟨rfl, by simpa using h⟩
  · have hb : b = 1 := by
      have ha0 : 0 < a := hp.pos
      nlinarith
    exact Or.inr ⟨rfl, hb⟩

private lemma quad_nonneg_imp_lt {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {t : ℤ}
    (hquad : ∀ n : ℤ, 0 ≤ n ^ 2 - t * n + (p : ℤ)) :
    t ^ 2 < 4 * (p : ℤ) := by
  let k : ℤ := t / 2
  have hmod : t = 2 * k ∨ t = 2 * k + 1 := by omega
  rcases hmod with ht | ht
  · have hk := hquad k
    rw [ht] at hk
    have hle : k ^ 2 ≤ (p : ℤ) := by nlinarith
    have hne : k ^ 2 ≠ (p : ℤ) := by
      intro heq
      have hnat : k.natAbs * k.natAbs = p := by
        have h1 : ((k.natAbs * k.natAbs : ℕ) : ℤ) = (p : ℤ) := by
          rw [Nat.cast_mul, ← sq, Int.natAbs_sq, heq]
        exact Int.ofNat.inj h1
      rcases nat_mul_eq_prime_cases hp hnat with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hlt : k ^ 2 < (p : ℤ) := lt_of_le_of_ne hle hne
    rw [ht]
    nlinarith
  · have hk := hquad k
    rw [ht] at hk
    have hle : k * (k + 1) ≤ (p : ℤ) := by nlinarith
    have hne : k * (k + 1) ≠ (p : ℤ) := by
      intro heq
      have hnn : 0 ≤ k * (k + 1) := by omega
      have hnat : k.natAbs * (k + 1).natAbs = p := by
        have h1 : ((k.natAbs * (k + 1).natAbs : ℕ) : ℤ) = (p : ℤ) := by
          rw [← Int.natAbs_mul, Int.natAbs_of_nonneg hnn, heq]
        exact Int.ofNat.inj h1
      rcases nat_mul_eq_prime_cases hp hnat with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hlt : k * (k + 1) < (p : ℤ) := lt_of_le_of_ne hle hne
    rw [ht]
    nlinarith

/- ### Part 2: Degree of rational functions and triple coprimality -/

section RatFuncDeg

variable {K : Type*} [Field K]

private noncomputable def degRat (r : RatFunc K) : ℕ :=
  max r.num.natDegree r.denom.natDegree

private lemma natDegree_mul_unit (P : K[X]) (u : K[X]ˣ) :
    (P * (u : K[X])).natDegree = P.natDegree := by
  by_cases hP : P = 0
  · simp [hP]
  · rw [Polynomial.natDegree_mul hP u.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]

private lemma degRat_eq_of_coprime {r : RatFunc K} {A B : K[X]}
    (hB : B ≠ 0) (hcop : IsCoprime A B)
    (hr : r = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) :
    degRat r = max A.natDegree B.natDegree := by
  have heq : r.num * B = A * r.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hB).mpr hr
  have hdvd1 : B ∣ r.denom := by
    have : B ∣ A * r.denom := ⟨r.num, by linear_combination -heq⟩
    exact hcop.symm.dvd_of_dvd_mul_left this
  have hdvd2 : r.denom ∣ B := by
    have : r.denom ∣ r.num * B := ⟨A, by linear_combination heq⟩
    exact r.isCoprime_num_denom.symm.dvd_of_dvd_mul_left this
  have hassoc : Associated B r.denom := associated_of_dvd_dvd hdvd1 hdvd2
  obtain ⟨u, hu⟩ := hassoc
  have huA : A * (u : K[X]) = r.num := by
    have h1 : r.num * B = A * (B * (u : K[X])) := by rw [heq, hu]
    have h2 : r.num * B = (A * (u : K[X])) * B := by rw [h1]; ring
    exact (mul_right_cancel₀ hB h2).symm
  unfold degRat
  rw [← hu, ← huA, natDegree_mul_unit, natDegree_mul_unit]

private lemma degRat_algebraMap (P : K[X]) :
    degRat (algebraMap K[X] (RatFunc K) P) = P.natDegree := by
  have h := degRat_eq_of_coprime (r := algebraMap K[X] (RatFunc K) P) (A := P) (B := 1)
    one_ne_zero (isCoprime_one_right) (by simp)
  simpa using h

private lemma degRat_X : degRat (RatFunc.X : RatFunc K) = 1 := by
  rw [← RatFunc.algebraMap_X, degRat_algebraMap, Polynomial.natDegree_X]

private lemma degRat_X_pow (n : ℕ) : degRat ((RatFunc.X : RatFunc K) ^ n) = n := by
  rw [← RatFunc.algebraMap_X, ← map_pow, degRat_algebraMap, Polynomial.natDegree_X_pow]

private def IsTripleCoprime (P Q R : K[X]) : Prop :=
  ∃ u v w : K[X], u * P + v * Q + w * R = 1

private lemma isTripleCoprime_of_no_irred {P Q R : K[X]} (hR : R ≠ 0)
    (hirr : ∀ r : K[X], Irreducible r → r ∣ P → r ∣ Q → r ∣ R → False) :
    IsTripleCoprime P Q R := by
  classical
  let g1 : K[X] := EuclideanDomain.gcd P Q
  let g : K[X] := EuclideanDomain.gcd g1 R
  have hgR : g ∣ R := EuclideanDomain.gcd_dvd_right g1 R
  have hg0 : g ≠ 0 := fun h => hR (zero_dvd_iff.mp (h ▸ hgR))
  have hgu : IsUnit g := by
    by_contra hnu
    obtain ⟨r, hr_irr, hr_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg0
    have hrg1 : r ∣ g1 := dvd_trans hr_dvd (EuclideanDomain.gcd_dvd_left g1 R)
    exact hirr r hr_irr
      (dvd_trans hrg1 (EuclideanDomain.gcd_dvd_left P Q))
      (dvd_trans hrg1 (EuclideanDomain.gcd_dvd_right P Q))
      (dvd_trans hr_dvd hgR)
  obtain ⟨u0, hu0⟩ := hgu
  have hg_eq : g = g1 * EuclideanDomain.gcdA g1 R + R * EuclideanDomain.gcdB g1 R :=
    EuclideanDomain.gcd_eq_gcd_ab g1 R
  have hg1_eq : g1 = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q :=
    EuclideanDomain.gcd_eq_gcd_ab P Q
  refine ⟨(u0⁻¹ : K[X]ˣ) * (EuclideanDomain.gcdA g1 R * EuclideanDomain.gcdA P Q),
          (u0⁻¹ : K[X]ˣ) * (EuclideanDomain.gcdA g1 R * EuclideanDomain.gcdB P Q),
          (u0⁻¹ : K[X]ˣ) * EuclideanDomain.gcdB g1 R, ?_⟩
  have h1 : ((u0⁻¹ : K[X]ˣ) : K[X]) * g = 1 := by
    rw [← hu0]
    exact_mod_cast u0.inv_mul
  calc
    ((u0⁻¹ : K[X]ˣ) : K[X]) * (EuclideanDomain.gcdA g1 R * EuclideanDomain.gcdA P Q) * P +
      ((u0⁻¹ : K[X]ˣ) : K[X]) * (EuclideanDomain.gcdA g1 R * EuclideanDomain.gcdB P Q) * Q +
      ((u0⁻¹ : K[X]ˣ) : K[X]) * EuclideanDomain.gcdB g1 R * R
      = ((u0⁻¹ : K[X]ˣ) : K[X]) *
          ((P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q) *
            EuclideanDomain.gcdA g1 R + R * EuclideanDomain.gcdB g1 R) := by ring
    _ = ((u0⁻¹ : K[X]ˣ) : K[X]) * g := by rw [← hg1_eq, ← hg_eq]
    _ = 1 := h1

private lemma isTripleCoprime_vieta_lhs {A1 B1 A2 B2 : K[X]}
    (h1 : IsCoprime A1 B1) (h2 : IsCoprime A2 B2)
    (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) :
    IsTripleCoprime (A1 * A2) (A1 * B2 + A2 * B1) (B1 * B2) := by
  apply isTripleCoprime_of_no_irred (mul_ne_zero hB1 hB2)
  intro r hr hA hS hB
  have hrp : Prime r := hr.prime
  have hA' : r ∣ A1 ∨ r ∣ A2 := hrp.dvd_or_dvd hA
  have hB' : r ∣ B1 ∨ r ∣ B2 := hrp.dvd_or_dvd hB
  have hnot1 : ¬ (r ∣ A1 ∧ r ∣ B1) := fun ⟨h1a, h1b⟩ => hr.not_isUnit (h1.isUnit_of_dvd' h1a h1b)
  have hnot2 : ¬ (r ∣ A2 ∧ r ∣ B2) := fun ⟨h2a, h2b⟩ => hr.not_isUnit (h2.isUnit_of_dvd' h2a h2b)
  rcases hA' with hA1 | hA2 <;> rcases hB' with hB1' | hB2'
  · exact hnot1 ⟨hA1, hB1'⟩
  · have hmul : r ∣ A2 * B1 := by
      have : A2 * B1 = (A1 * B2 + A2 * B1) - A1 * B2 := by ring
      rw [this]
      exact dvd_sub hS (dvd_mul_of_dvd_left hA1 B2)
    rcases hrp.dvd_or_dvd hmul with hA2 | hB1'
    · exact hnot2 ⟨hA2, hB2'⟩
    · exact hnot1 ⟨hA1, hB1'⟩
  · have hmul : r ∣ A1 * B2 := by
      have : A1 * B2 = (A1 * B2 + A2 * B1) - A2 * B1 := by ring
      rw [this]
      exact dvd_sub hS (dvd_mul_of_dvd_left hA2 B1)
    rcases hrp.dvd_or_dvd hmul with hA1 | hB2'
    · exact hnot1 ⟨hA1, hB1'⟩
    · exact hnot2 ⟨hA2, hB2'⟩
  · exact hnot2 ⟨hA2, hB2'⟩

private lemma associated_of_triple_coprime {P1 Q1 R1 P2 Q2 R2 : K[X]}
    (hR2 : R2 ≠ 0)
    (ht1 : IsTripleCoprime P1 Q1 R1) (ht2 : IsTripleCoprime P2 Q2 R2)
    (hP : P1 * R2 = P2 * R1) (hQ : Q1 * R2 = Q2 * R1) :
    ∃ u : K[X]ˣ, R1 = R2 * (u : K[X]) ∧ P1 = P2 * (u : K[X]) ∧ Q1 = Q2 * (u : K[X]) := by
  obtain ⟨u2, v2, w2, h2⟩ := ht2
  have hdvd1 : R2 ∣ R1 := by
    refine ⟨u2 * P1 + v2 * Q1 + w2 * R1, ?_⟩
    calc R1 = (u2 * P2 + v2 * Q2 + w2 * R2) * R1 := by rw [h2, one_mul]
      _ = u2 * (P2 * R1) + v2 * (Q2 * R1) + w2 * R2 * R1 := by ring
      _ = u2 * (P1 * R2) + v2 * (Q1 * R2) + w2 * R2 * R1 := by rw [← hP, ← hQ]
      _ = R2 * (u2 * P1 + v2 * Q1 + w2 * R1) := by ring
  obtain ⟨u1, v1, w1, h1⟩ := ht1
  have hdvd2 : R1 ∣ R2 := by
    refine ⟨u1 * P2 + v1 * Q2 + w1 * R2, ?_⟩
    calc R2 = (u1 * P1 + v1 * Q1 + w1 * R1) * R2 := by rw [h1, one_mul]
      _ = u1 * (P1 * R2) + v1 * (Q1 * R2) + w1 * R1 * R2 := by ring
      _ = u1 * (P2 * R1) + v1 * (Q2 * R1) + w1 * R1 * R2 := by rw [hP, hQ]
      _ = R1 * (u1 * P2 + v1 * Q2 + w1 * R2) := by ring
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd hdvd1 hdvd2
  refine ⟨u, hu.symm, ?_, ?_⟩
  · have h : P1 * R2 = (P2 * (u : K[X])) * R2 := by rw [hP, ← hu]; ring
    exact mul_right_cancel₀ hR2 h
  · have h : Q1 * R2 = (Q2 * (u : K[X])) * R2 := by rw [hQ, ← hu]; ring
    exact mul_right_cancel₀ hR2 h

private lemma max_natDegree_vieta_lhs {A1 B1 A2 B2 : K[X]}
    (h1 : IsCoprime A1 B1) (h2 : IsCoprime A2 B2)
    (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) :
    max (A1 * A2).natDegree (max (A1 * B2 + A2 * B1).natDegree (B1 * B2).natDegree) =
      max A1.natDegree B1.natDegree + max A2.natDegree B2.natDegree := by
  by_cases hA1 : A1 = 0
  · subst hA1
    have hB1u : IsUnit B1 := isCoprime_zero_left.mp h1
    have hdB1 : B1.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hB1u
    have hdB1B2 : (B1 * B2).natDegree = B2.natDegree := by
      rw [Polynomial.natDegree_mul hB1 hB2, hdB1, zero_add]
    have hdA2B1 : (A2 * B1).natDegree = A2.natDegree := by
      by_cases hA2 : A2 = 0
      · simp [hA2]
      · rw [Polynomial.natDegree_mul hA2 hB1, hdB1, add_zero]
    simp [hdB1, hdB1B2, hdA2B1]
  · by_cases hA2 : A2 = 0
    · subst hA2
      have hB2u : IsUnit B2 := isCoprime_zero_left.mp h2
      have hdB2 : B2.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hB2u
      have hdB1B2 : (B1 * B2).natDegree = B1.natDegree := by
        rw [Polynomial.natDegree_mul hB1 hB2, hdB2, add_zero]
      have hdA1B2 : (A1 * B2).natDegree = A1.natDegree := by
        rw [Polynomial.natDegree_mul hA1 hB2, hdB2, add_zero]
      simp [hdB2, hdB1B2, hdA1B2]
    · have hAA : (A1 * A2).natDegree = A1.natDegree + A2.natDegree :=
        Polynomial.natDegree_mul hA1 hA2
      have hBB : (B1 * B2).natDegree = B1.natDegree + B2.natDegree :=
        Polynomial.natDegree_mul hB1 hB2
      have hAB : (A1 * B2).natDegree = A1.natDegree + B2.natDegree :=
        Polynomial.natDegree_mul hA1 hB2
      have hBA : (A2 * B1).natDegree = A2.natDegree + B1.natDegree :=
        Polynomial.natDegree_mul hA2 hB1
      have hS_le : (A1 * B2 + A2 * B1).natDegree ≤
          max (A1.natDegree + B2.natDegree) (A2.natDegree + B1.natDegree) := by
        calc (A1 * B2 + A2 * B1).natDegree
            ≤ max (A1 * B2).natDegree (A2 * B1).natDegree := Polynomial.natDegree_add_le _ _
          _ = max (A1.natDegree + B2.natDegree) (A2.natDegree + B1.natDegree) := by rw [hAB, hBA]
      rw [hAA, hBB]
      by_cases hcmp : A1.natDegree + B2.natDegree = A2.natDegree + B1.natDegree
      · omega
      · have hS_eq : (A1 * B2 + A2 * B1).natDegree =
            max (A1.natDegree + B2.natDegree) (A2.natDegree + B1.natDegree) := by
          rcases lt_or_gt_of_ne hcmp with hlt | hgt
          · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw [hAB, hBA]; exact hlt),
                hBA]
            omega
          · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hAB, hBA]; exact hgt),
                hAB]
            omega
        rw [hS_eq]
        omega

end RatFuncDeg

/- ### Part 3: Twisted elliptic curve arithmetic in `RatFunc (ZMod p)` -/

section CurveArith

variable {p : ℕ} [Fact p.Prime]

private lemma zmod_two_ne_zero (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma zmod_four_ne_zero (hp5 : 5 ≤ p) : (4 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h)
  have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma zmod_eight_ne_zero (hp5 : 5 ≤ p) : (8 : ZMod p) ≠ 0 := by
  have h2 := zmod_two_ne_zero (p := p) hp5
  have : (8 : ZMod p) = 2 * 2 * 2 := by ring
  rw [this]
  exact mul_ne_zero (mul_ne_zero h2 h2) h2

private noncomputable abbrev fPoly (a b : ZMod p) : (ZMod p)[X] :=
  X ^ 3 + C a * X + C b

private noncomputable abbrev fpPoly (a : ZMod p) : (ZMod p)[X] :=
  C 3 * X ^ 2 + C a

private noncomputable abbrev phi2Poly (a b : ZMod p) : (ZMod p)[X] :=
  X ^ 4 - C (2 * a) * X ^ 2 - C (8 * b) * X + C (a ^ 2)

private lemma derivative_fPoly (a b : ZMod p) :
    Polynomial.derivative (fPoly a b) = fpPoly a := by
  simp only [fPoly, fpPoly, Polynomial.derivative_add, Polynomial.derivative_X_pow,
    Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
    zero_mul, zero_add, mul_one, add_zero]
  norm_num

private lemma fPoly_natDegree (a b : ZMod p) : (fPoly a b).natDegree = 3 := by
  unfold fPoly
  have h1 : (C a * X + C b : (ZMod p)[X]).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simpa using lt_of_le_of_lt h1 (by decide : 1 < 3)

private lemma fPoly_ne_zero (a b : ZMod p) : fPoly a b ≠ 0 := by
  intro h
  have := fPoly_natDegree a b
  rw [h, Polynomial.natDegree_zero] at this
  omega

private lemma phi2Poly_natDegree (a b : ZMod p) : (phi2Poly a b).natDegree = 4 := by
  have hrest : (- C (2 * a) * X ^ 2 - C (8 * b) * X + C (a ^ 2) : (ZMod p)[X]).natDegree ≤ 2 := by
    have h1 : (-C (2 * a) * X ^ 2 : (ZMod p)[X]).natDegree ≤ 2 := by
      rw [← C_neg]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h2 : (C (8 * b) * X : (ZMod p)[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h3 : (C (a ^ 2) : (ZMod p)[X]).natDegree ≤ 0 := by simp
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 (by omega))
  have heq : phi2Poly a b = X ^ 4 + (- C (2 * a) * X ^ 2 - C (8 * b) * X + C (a ^ 2)) := by
    unfold phi2Poly; ring
  rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simpa using lt_of_le_of_lt hrest (by decide : 2 < 4)

private lemma bezout_f_fp (a b : ZMod p) :
    (C (18 * a) * X - C (27 * b)) * fPoly a b +
      (-C (6 * a) * X ^ 2 + C (9 * b) * X - C (4 * a ^ 2)) * fpPoly a =
    -C (4 * a ^ 3 + 27 * b ^ 2) := by
  unfold fPoly fpPoly
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

private lemma isCoprime_f_fp {a b : ZMod p} (hΔ : (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) ≠ 0) :
    IsCoprime (fPoly a b) (fpPoly a) := by
  let Δ : ZMod p := 4 * a ^ 3 + 27 * b ^ 2
  refine ⟨C (-Δ⁻¹) * (C (18 * a) * X - C (27 * b)),
          C (-Δ⁻¹) * (-C (6 * a) * X ^ 2 + C (9 * b) * X - C (4 * a ^ 2)), ?_⟩
  calc C (-Δ⁻¹) * (C (18 * a) * X - C (27 * b)) * fPoly a b +
        C (-Δ⁻¹) * (-C (6 * a) * X ^ 2 + C (9 * b) * X - C (4 * a ^ 2)) * fpPoly a
      = C (-Δ⁻¹) * ((C (18 * a) * X - C (27 * b)) * fPoly a b +
          (-C (6 * a) * X ^ 2 + C (9 * b) * X - C (4 * a ^ 2)) * fpPoly a) := by ring
    _ = C (-Δ⁻¹) * (-C Δ) := by rw [bezout_f_fp]
    _ = C (Δ⁻¹ * Δ) := by simp [← map_mul, mul_neg, neg_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hΔ, map_one]

private lemma phi2Poly_eq (a b : ZMod p) :
    phi2Poly a b = fpPoly a ^ 2 - C 8 * X * fPoly a b := by
  unfold phi2Poly fpPoly fPoly
  simp only [map_mul, map_pow, map_ofNat]
  ring

private lemma isCoprime_f_phi2 {a b : ZMod p} (hΔ : (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) ≠ 0) :
    IsCoprime (fPoly a b) (phi2Poly a b) := by
  obtain ⟨U, V, hUV⟩ := isCoprime_f_fp hΔ
  refine ⟨U ^ 2 * fPoly a b + 2 * U * V * fpPoly a + C 8 * X * V ^ 2, V ^ 2, ?_⟩
  rw [phi2Poly_eq]
  calc (U ^ 2 * fPoly a b + 2 * U * V * fpPoly a + C 8 * X * V ^ 2) * fPoly a b +
        V ^ 2 * (fpPoly a ^ 2 - C 8 * X * fPoly a b)
      = (U * fPoly a b + V * fpPoly a) ^ 2 := by ring
    _ = 1 := by rw [hUV, one_pow]

private noncomputable abbrev fRF (a b : ZMod p) : RatFunc (ZMod p) :=
  algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (fPoly a b)

private lemma fRF_eq (a b : ZMod p) :
    fRF a b = (RatFunc.X : RatFunc (ZMod p)) ^ 3 + RatFunc.C a * RatFunc.X + RatFunc.C b := by
  unfold fRF fPoly
  simp [map_add, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]

private lemma fRF_ne_zero (a b : ZMod p) : fRF a b ≠ 0 :=
  RatFunc.algebraMap_ne_zero (fPoly_ne_zero a b)

private def OnCurve (a b : ZMod p) (pt : RatFunc (ZMod p) × RatFunc (ZMod p)) : Prop :=
  pt.1 ^ 3 + RatFunc.C a * pt.1 + RatFunc.C b = pt.2 ^ 2 * fRF a b

private noncomputable def negPt (pt : RatFunc (ZMod p) × RatFunc (ZMod p)) :
    RatFunc (ZMod p) × RatFunc (ZMod p) :=
  (pt.1, -pt.2)

private noncomputable def addP0 (a b : ZMod p) (pt : RatFunc (ZMod p) × RatFunc (ZMod p)) :
    RatFunc (ZMod p) × RatFunc (ZMod p) :=
  let lam := (pt.2 - 1) / (pt.1 - RatFunc.X)
  let u' := lam ^ 2 * fRF a b - pt.1 - RatFunc.X
  (u', -pt.2 - lam * (u' - pt.1))

private noncomputable def subP0 (a b : ZMod p) (pt : RatFunc (ZMod p) × RatFunc (ZMod p)) :
    RatFunc (ZMod p) × RatFunc (ZMod p) :=
  let lam := (pt.2 + 1) / (pt.1 - RatFunc.X)
  let u' := lam ^ 2 * fRF a b - pt.1 - RatFunc.X
  (u', -pt.2 - lam * (u' - pt.1))

omit [Fact p.Prime] in
private lemma negPt_negPt (pt : RatFunc (ZMod p) × RatFunc (ZMod p)) :
    negPt (negPt pt) = pt := by
  rcases pt with ⟨u, w⟩; simp [negPt]

private lemma onCurve_negPt {a b : ZMod p} {pt : RatFunc (ZMod p) × RatFunc (ZMod p)}
    (h : OnCurve a b pt) : OnCurve a b (negPt pt) := by
  simpa [OnCurve, negPt] using h

private lemma addP0_negPt (a b : ZMod p) (pt : RatFunc (ZMod p) × RatFunc (ZMod p)) :
    addP0 a b (negPt pt) = negPt (subP0 a b pt) := by
  rcases pt with ⟨u, w⟩
  simp only [addP0, subP0, negPt, Prod.mk.injEq]
  constructor
  · have h1 : (-w - 1) / (u - RatFunc.X) = -((w + 1) / (u - RatFunc.X)) := by ring
    rw [h1, neg_sq]
  · have h1 : (-w - 1) / (u - RatFunc.X) = -((w + 1) / (u - RatFunc.X)) := by ring
    rw [h1, neg_sq]
    ring

private lemma subP0_negPt (a b : ZMod p) (pt : RatFunc (ZMod p) × RatFunc (ZMod p)) :
    subP0 a b (negPt pt) = negPt (addP0 a b pt) := by
  have h := congrArg negPt (addP0_negPt a b (negPt pt))
  rw [negPt_negPt, negPt_negPt] at h
  exact h.symm

private lemma onCurve_addP0 {a b : ZMod p} {pt : RatFunc (ZMod p) × RatFunc (ZMod p)}
    (hc : OnCurve a b pt) (hne : pt.1 ≠ RatFunc.X) :
    OnCurve a b (addP0 a b pt) := by
  rcases pt with ⟨u, w⟩
  have hsub : u - RatFunc.X ≠ 0 := sub_ne_zero.mpr hne
  have hfX : RatFunc.X ^ 3 + RatFunc.C a * RatFunc.X + RatFunc.C b = fRF a b := (fRF_eq a b).symm
  have hcu : u ^ 3 + RatFunc.C a * u + RatFunc.C b = w ^ 2 * fRF a b := hc
  have hdiff : (u - RatFunc.X) * (u ^ 2 + u * RatFunc.X + RatFunc.X ^ 2 + RatFunc.C a) =
      (w - 1) * (w + 1) * fRF a b := by
    linear_combination hcu - hfX
  unfold OnCurve addP0
  dsimp only
  set lam : RatFunc (ZMod p) := (w - 1) / (u - RatFunc.X)
  have hlam : lam * (u - RatFunc.X) = w - 1 := div_mul_cancel₀ _ hsub
  have hdiff2 : u ^ 2 + u * RatFunc.X + RatFunc.X ^ 2 + RatFunc.C a =
      lam * (w + 1) * fRF a b := by
    apply mul_left_cancel₀ hsub
    calc (u - RatFunc.X) * (u ^ 2 + u * RatFunc.X + RatFunc.X ^ 2 + RatFunc.C a)
        = (w - 1) * (w + 1) * fRF a b := hdiff
      _ = lam * (u - RatFunc.X) * (w + 1) * fRF a b := by rw [← hlam]
      _ = (u - RatFunc.X) * (lam * (w + 1) * fRF a b) := by ring
  set u' : RatFunc (ZMod p) := lam ^ 2 * fRF a b - u - RatFunc.X
  have hu' : u' + u + RatFunc.X = lam ^ 2 * fRF a b := by dsimp [u']; ring
  -- u'^3 + a u' + b - (u^3 + a u + b) = (u' - u)(u'^2 + u' u + u^2 + a)
  -- and (-w - lam (u' - u))^2 f - w^2 f = lam (u' - u) (2 w + lam (u' - u)) f
  -- Notice: (u'^2 + u' u + u^2 + a) - lam (2 w + lam (u' - u)) f
  --   = (u' + u + X)(u' - X) + (u^2 + u X + X^2 + a) - lam(2w + lam(u'-u)) f
  --   = lam^2 f (u' - X) + lam (w + 1) f - lam (2w + lam(u' - u)) f
  --   = lam f (lam(u - X) + 1 - w) = 0 !!
  have hkey : (u' ^ 2 + u' * u + u ^ 2 + RatFunc.C a) -
      lam * (2 * w + lam * (u' - u)) * fRF a b = 0 := by
    calc (u' ^ 2 + u' * u + u ^ 2 + RatFunc.C a) - lam * (2 * w + lam * (u' - u)) * fRF a b
        = (u' + u + RatFunc.X) * (u' - RatFunc.X) +
            (u ^ 2 + u * RatFunc.X + RatFunc.X ^ 2 + RatFunc.C a) -
            lam * (2 * w + lam * (u' - u)) * fRF a b := by ring
      _ = (lam ^ 2 * fRF a b) * (u' - RatFunc.X) + (lam * (w + 1) * fRF a b) -
            lam * (2 * w + lam * (u' - u)) * fRF a b := by rw [hu', hdiff2]
      _ = lam * fRF a b * (lam * (u - RatFunc.X) - (w - 1)) := by ring
      _ = 0 := by rw [hlam, sub_self, mul_zero]
  linear_combination hcu + (u' - u) * hkey

private lemma onCurve_subP0 {a b : ZMod p} {pt : RatFunc (ZMod p) × RatFunc (ZMod p)}
    (hc : OnCurve a b pt) (hne : pt.1 ≠ RatFunc.X) :
    OnCurve a b (subP0 a b pt) := by
  have h1 := onCurve_addP0 (onCurve_negPt hc) (by simpa [negPt] using hne)
  rw [addP0_negPt] at h1
  simpa [negPt_negPt] using onCurve_negPt h1

private lemma subP0_addP0 {a b : ZMod p} {pt : RatFunc (ZMod p) × RatFunc (ZMod p)}
    (hne1 : pt.1 ≠ RatFunc.X) (hne2 : (addP0 a b pt).1 ≠ RatFunc.X) :
    subP0 a b (addP0 a b pt) = pt := by
  rcases pt with ⟨u, w⟩
  have hsub1 : u - RatFunc.X ≠ 0 := sub_ne_zero.mpr hne1
  set lam : RatFunc (ZMod p) := (w - 1) / (u - RatFunc.X)
  set u' : RatFunc (ZMod p) := lam ^ 2 * fRF a b - u - RatFunc.X
  set w' : RatFunc (ZMod p) := -w - lam * (u' - u)
  have hsub2 : u' - RatFunc.X ≠ 0 := sub_ne_zero.mpr hne2
  have hlam : lam * (u - RatFunc.X) = w - 1 := div_mul_cancel₀ _ hsub1
  have hslope : (w' + 1) / (u' - RatFunc.X) = -lam := by
    rw [div_eq_iff hsub2]
    dsimp [w']
    linear_combination hlam
  change ((((w' + 1) / (u' - RatFunc.X)) ^ 2 * fRF a b - u' - RatFunc.X),
      -w' - ((w' + 1) / (u' - RatFunc.X)) *
        ((((w' + 1) / (u' - RatFunc.X)) ^ 2 * fRF a b - u' - RatFunc.X) - u')) = (u, w)
  rw [hslope]
  ext
  · dsimp [u']; ring
  · dsimp [u', w']; ring

private lemma addP0_subP0 {a b : ZMod p} {pt : RatFunc (ZMod p) × RatFunc (ZMod p)}
    (hne1 : pt.1 ≠ RatFunc.X) (hne2 : (subP0 a b pt).1 ≠ RatFunc.X) :
    addP0 a b (subP0 a b pt) = pt := by
  have h1 : (addP0 a b (negPt pt)).1 ≠ RatFunc.X := by
    rw [addP0_negPt]; simpa [negPt] using hne2
  have h2 := subP0_addP0 (a := a) (b := b) (pt := negPt pt) (by simpa [negPt] using hne1) h1
  rw [addP0_negPt, subP0_negPt] at h2
  have h3 := congrArg negPt h2
  simpa [negPt_negPt] using h3

private lemma vieta_sum {a b : ZMod p} {pt : RatFunc (ZMod p) × RatFunc (ZMod p)}
    (hc : OnCurve a b pt) (hne : pt.1 ≠ RatFunc.X) :
    (addP0 a b pt).1 + (subP0 a b pt).1 =
      2 * ((pt.1 + RatFunc.X) * (pt.1 * RatFunc.X + RatFunc.C a) + 2 * RatFunc.C b) /
        (pt.1 - RatFunc.X) ^ 2 := by
  rcases pt with ⟨u, w⟩
  have hsub : u - RatFunc.X ≠ 0 := sub_ne_zero.mpr hne
  have hfX : RatFunc.X ^ 3 + RatFunc.C a * RatFunc.X + RatFunc.C b = fRF a b := (fRF_eq a b).symm
  have hcu : u ^ 3 + RatFunc.C a * u + RatFunc.C b = w ^ 2 * fRF a b := hc
  unfold addP0 subP0
  dsimp only
  field_simp [hsub]
  linear_combination -2 * hcu - 2 * hfX

private lemma vieta_prod {a b : ZMod p} {pt : RatFunc (ZMod p) × RatFunc (ZMod p)}
    (hc : OnCurve a b pt) (hne : pt.1 ≠ RatFunc.X) :
    (addP0 a b pt).1 * (subP0 a b pt).1 =
      ((pt.1 * RatFunc.X - RatFunc.C a) ^ 2 - 4 * RatFunc.C b * (pt.1 + RatFunc.X)) /
        (pt.1 - RatFunc.X) ^ 2 := by
  rcases pt with ⟨u, w⟩
  have hsub : u - RatFunc.X ≠ 0 := sub_ne_zero.mpr hne
  have hfX : fRF a b = RatFunc.X ^ 3 + RatFunc.C a * RatFunc.X + RatFunc.C b := fRF_eq a b
  have hcu : w ^ 2 * fRF a b = u ^ 3 + RatFunc.C a * u + RatFunc.C b := hc.symm
  unfold addP0 subP0
  dsimp only
  field_simp [hsub]
  have hw4 : w ^ 4 * fRF a b ^ 2 = (w ^ 2 * fRF a b) ^ 2 := by ring
  calc _
      = w ^ 4 * fRF a b ^ 2 - 2 * (w ^ 2 * fRF a b) * fRF a b + fRF a b ^ 2 -
        2 * (w ^ 2 * fRF a b + fRF a b) * ((u - RatFunc.X) ^ 2 * (u + RatFunc.X)) +
        ((u - RatFunc.X) ^ 2 * (u + RatFunc.X)) ^ 2 := by ring
    _ = ((u - RatFunc.X) ^ 2 * ((u * RatFunc.X - RatFunc.C a) ^ 2 -
          4 * RatFunc.C b * (u + RatFunc.X))) := by
        rw [hw4, hcu, hfX]; ring

/- ### Part 4: The degree parallelogram law `degRat u₊ + degRat u₋ = 2 * degRat u + 2` -/

private lemma degRat_add_sub {a b : ZMod p} (hp5 : 5 ≤ p)
    (hΔ : (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) ≠ 0)
    {pt : RatFunc (ZMod p) × RatFunc (ZMod p)}
    (hc : OnCurve a b pt) (hne : pt.1 ≠ RatFunc.X) :
    degRat (addP0 a b pt).1 + degRat (subP0 a b pt).1 = 2 * degRat pt.1 + 2 := by
  set u := pt.1
  set up := (addP0 a b pt).1
  set um := (subP0 a b pt).1
  let A := u.num
  let B := u.denom
  let A1 := up.num
  let B1 := up.denom
  let A2 := um.num
  let B2 := um.denom
  have hB : B ≠ 0 := RatFunc.denom_ne_zero u
  have hB1 : B1 ≠ 0 := RatFunc.denom_ne_zero up
  have hB2 : B2 ≠ 0 := RatFunc.denom_ne_zero um
  have hcop : IsCoprime A B := RatFunc.isCoprime_num_denom u
  have hcop1 : IsCoprime A1 B1 := RatFunc.isCoprime_num_denom up
  have hcop2 : IsCoprime A2 B2 := RatFunc.isCoprime_num_denom um
  let D : (ZMod p)[X] := (A - B * X) ^ 2
  let Nsum : (ZMod p)[X] :=
    C 2 * ((A + B * X) * (A * X + C a * B) + C (2 * b) * B ^ 2)
  let Nprod : (ZMod p)[X] :=
    (A * X - C a * B) ^ 2 - C (4 * b) * B * (A + B * X)
  have hABX : A - B * X ≠ 0 := by
    intro h0
    apply hne
    have hAB : A = B * X := sub_eq_zero.mp h0
    have hu : u = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) B := (RatFunc.num_div_denom u).symm
    rw [hu, hAB, map_mul, RatFunc.algebraMap_X, mul_div_cancel_left₀ _ (RatFunc.algebraMap_ne_zero hB)]
  have hD0 : D ≠ 0 := pow_ne_zero 2 hABX
  have hsum_rf : up + um =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) Nsum /
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) D := by
    have hs := vieta_sum hc hne
    have hu : u = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) B := (RatFunc.num_div_denom u).symm
    change up + um = 2 * ((u + RatFunc.X) * (u * RatFunc.X + RatFunc.C a) + 2 * RatFunc.C b) /
      (u - RatFunc.X) ^ 2 at hs
    rw [hs, hu]
    have hBm : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) B ≠ 0 := RatFunc.algebraMap_ne_zero hB
    have hDm : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A - B * X) ≠ 0 :=
      RatFunc.algebraMap_ne_zero hABX
    have hsubm : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) B - RatFunc.X ≠ 0 := by
      rw [← hu]; exact sub_ne_zero.mpr hne
    dsimp only [Nsum, D]
    simp only [map_add, map_sub, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      map_ofNat]
    field_simp [hBm, hsubm]
  have hprod_rf : up * um =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) Nprod /
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) D := by
    have hp := vieta_prod hc hne
    have hu : u = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) B := (RatFunc.num_div_denom u).symm
    change up * um = ((u * RatFunc.X - RatFunc.C a) ^ 2 - 4 * RatFunc.C b * (u + RatFunc.X)) /
      (u - RatFunc.X) ^ 2 at hp
    rw [hp, hu]
    have hBm : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) B ≠ 0 := RatFunc.algebraMap_ne_zero hB
    have hsubm : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) B - RatFunc.X ≠ 0 := by
      rw [← hu]; exact sub_ne_zero.mpr hne
    dsimp only [Nprod, D]
    simp only [map_add, map_sub, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      map_ofNat]
    field_simp [hBm, hsubm]
  have hP_eq : (A1 * A2) * D = Nprod * (B1 * B2) := by
    apply RatFunc.algebraMap_injective (ZMod p)
    have hup : up = algebraMap _ _ A1 / algebraMap _ _ B1 := (RatFunc.num_div_denom up).symm
    have hum : um = algebraMap _ _ A2 / algebraMap _ _ B2 := (RatFunc.num_div_denom um).symm
    have h1 : (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A1 * A2)) /
        algebraMap _ _ (B1 * B2) =
        algebraMap _ _ Nprod / algebraMap _ _ D := by
      rw [← hprod_rf, hup, hum, div_mul_div_comm, ← map_mul, ← map_mul]
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (mul_ne_zero hB1 hB2))
      (RatFunc.algebraMap_ne_zero hD0)] at h1
    simpa [map_mul] using h1
  have hQ_eq : (A1 * B2 + A2 * B1) * D = Nsum * (B1 * B2) := by
    apply RatFunc.algebraMap_injective (ZMod p)
    have hup : up = algebraMap _ _ A1 / algebraMap _ _ B1 := (RatFunc.num_div_denom up).symm
    have hum : um = algebraMap _ _ A2 / algebraMap _ _ B2 := (RatFunc.num_div_denom um).symm
    have h1 : (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A1 * B2 + A2 * B1)) /
        algebraMap _ _ (B1 * B2) =
        algebraMap _ _ Nsum / algebraMap _ _ D := by
      rw [← hsum_rf, hup, hum, div_add_div _ _ (RatFunc.algebraMap_ne_zero hB1)
        (RatFunc.algebraMap_ne_zero hB2)]
      simp [map_add, map_mul, mul_comm]
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (mul_ne_zero hB1 hB2))
      (RatFunc.algebraMap_ne_zero hD0)] at h1
    simpa [map_mul] using h1
  have htc_lhs : IsTripleCoprime (A1 * A2) (A1 * B2 + A2 * B1) (B1 * B2) :=
    isTripleCoprime_vieta_lhs hcop1 hcop2 hB1 hB2
  have htc_rhs : IsTripleCoprime Nprod Nsum D := by
    apply isTripleCoprime_of_no_irred hD0
    intro r hr hNp hNs hDr
    have hrp : Prime r := hr.prime
    have hq : r ∣ A - B * X := hrp.dvd_of_dvd_pow hDr
    have hrB : ¬ r ∣ B := by
      intro hB'
      have hA' : r ∣ A := by
        have : A = (A - B * X) + B * X := by ring
        rw [this]
        exact dvd_add hq (dvd_mul_of_dvd_left hB' X)
      exact hr.not_isUnit (hcop.isUnit_of_dvd' hA' hB')
    have hNs_mod : Nsum - C 4 * B ^ 2 * fPoly a b =
        (A - B * X) * (C 2 * ((A + B * X) * X + (B * X ^ 2 + C a * B))) := by
      dsimp only [Nsum, fPoly]
      simp only [map_mul, map_ofNat]
      ring
    have hNp_mod : Nprod - B ^ 2 * phi2Poly a b =
        (A - B * X) * (X * (A * X + B * X ^ 2 - C (2 * a) * B) - C (4 * b) * B) := by
      dsimp only [Nprod, phi2Poly]
      simp only [map_mul, map_pow, map_ofNat]
      ring
    have hd1 : r ∣ C 4 * B ^ 2 * fPoly a b := by
      have : C 4 * B ^ 2 * fPoly a b = Nsum - (Nsum - C 4 * B ^ 2 * fPoly a b) := by ring
      rw [this, hNs_mod]
      exact dvd_sub hNs (dvd_mul_of_dvd_left hq _)
    have hd2 : r ∣ B ^ 2 * phi2Poly a b := by
      have : B ^ 2 * phi2Poly a b = Nprod - (Nprod - B ^ 2 * phi2Poly a b) := by ring
      rw [this, hNp_mod]
      exact dvd_sub hNp (dvd_mul_of_dvd_left hq _)
    have hrf : r ∣ fPoly a b := by
      rcases hrp.dvd_or_dvd hd1 with h4B | hf
      · rcases hrp.dvd_or_dvd h4B with h4 | hB2'
        · have hu4 : IsUnit (C (4 : ZMod p)) := (zmod_four_ne_zero hp5).isUnit.map C
          exact (hr.not_isUnit (isUnit_of_dvd_unit h4 hu4)).elim
        · exact (hrB (hrp.dvd_of_dvd_pow hB2')).elim
      · exact hf
    have hrphi : r ∣ phi2Poly a b := by
      rcases hrp.dvd_or_dvd hd2 with hB2' | hphi
      · exact (hrB (hrp.dvd_of_dvd_pow hB2')).elim
      · exact hphi
    exact hr.not_isUnit ((isCoprime_f_phi2 hΔ).isUnit_of_dvd' hrf hrphi)
  obtain ⟨c, hcD, hcP, hcQ⟩ :=
    associated_of_triple_coprime hD0 htc_lhs htc_rhs hP_eq hQ_eq
  have hmax_eq :
      max (A1 * A2).natDegree (max (A1 * B2 + A2 * B1).natDegree (B1 * B2).natDegree) =
      max Nprod.natDegree (max Nsum.natDegree D.natDegree) := by
    rw [hcP, hcQ, hcD, natDegree_mul_unit, natDegree_mul_unit, natDegree_mul_unit]
  have hlhs := max_natDegree_vieta_lhs hcop1 hcop2 hB1 hB2
  -- Now prove max Nprod.natDegree (max Nsum.natDegree D.natDegree) = 2 * max A.natDegree B.natDegree + 2
  have hBX : (B * X).natDegree = B.natDegree + 1 := by
    rw [Polynomial.natDegree_mul hB Polynomial.X_ne_zero, Polynomial.natDegree_X]
  have hrhs : max Nprod.natDegree (max Nsum.natDegree D.natDegree) =
      2 * max A.natDegree B.natDegree + 2 := by
    by_cases hgt : B.natDegree < A.natDegree
    · have hA0 : A ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hgt; omega
      have hAX : (A * X).natDegree = A.natDegree + 1 := by
        rw [Polynomial.natDegree_mul hA0 Polynomial.X_ne_zero, Polynomial.natDegree_X]
      have hCaB : (C a * B).natDegree ≤ B.natDegree := Polynomial.natDegree_C_mul_le a B
      have hAX_sub : (A * X - C a * B).natDegree = A.natDegree + 1 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)]
        exact hAX
      have hsq : ((A * X - C a * B) ^ 2).natDegree = 2 * A.natDegree + 2 := by
        rw [Polynomial.natDegree_pow, hAX_sub]; omega
      have hABX_add : (A + B * X).natDegree ≤ A.natDegree := by
        exact (Polynomial.natDegree_add_le _ _).trans (max_le le_rfl (by omega))
      have htail : (C (4 * b) * B * (A + B * X)).natDegree ≤ B.natDegree + A.natDegree := by
        calc (C (4 * b) * B * (A + B * X)).natDegree
            ≤ (C (4 * b) * B).natDegree + (A + B * X).natDegree := Polynomial.natDegree_mul_le
          _ ≤ B.natDegree + A.natDegree :=
              Nat.add_le_add (Polynomial.natDegree_C_mul_le _ _) hABX_add
      have hNp_deg : Nprod.natDegree = 2 * A.natDegree + 2 := by
        dsimp only [Nprod]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)]
        exact hsq
      have hD_deg : D.natDegree ≤ 2 * A.natDegree := by
        dsimp only [D]
        rw [Polynomial.natDegree_pow]
        have : (A - B * X).natDegree ≤ A.natDegree :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl (by omega))
        omega
      have hNs_deg : Nsum.natDegree ≤ 2 * A.natDegree + 1 := by
        dsimp only [Nsum]
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · have h2 : (A * X + C a * B).natDegree ≤ A.natDegree + 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) (by omega))
          exact (Polynomial.natDegree_mul_le).trans (by omega)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_pow]; omega)
      rw [hNp_deg]
      omega
    · have hle : A.natDegree ≤ B.natDegree := Nat.le_of_not_lt hgt
      have hsub_deg : (A - B * X).natDegree = B.natDegree + 1 := by
        rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by omega)]
        exact hBX
      have hD_deg : D.natDegree = 2 * B.natDegree + 2 := by
        dsimp only [D]
        rw [Polynomial.natDegree_pow, hsub_deg]; omega
      have hAX_le : (A * X).natDegree ≤ B.natDegree + 1 :=
        (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_X]; omega)
      have hCaB : (C a * B).natDegree ≤ B.natDegree := Polynomial.natDegree_C_mul_le a B
      have hABX_add : (A + B * X).natDegree ≤ B.natDegree + 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) (by omega))
      have hNp_le : Nprod.natDegree ≤ 2 * B.natDegree + 2 := by
        dsimp only [Nprod]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · rw [Polynomial.natDegree_pow]
          have : (A * X - C a * B).natDegree ≤ B.natDegree + 1 :=
            (Polynomial.natDegree_sub_le _ _).trans (max_le hAX_le (by omega))
          omega
        · calc (C (4 * b) * B * (A + B * X)).natDegree
              ≤ (C (4 * b) * B).natDegree + (A + B * X).natDegree := Polynomial.natDegree_mul_le
            _ ≤ B.natDegree + (B.natDegree + 1) :=
                Nat.add_le_add (Polynomial.natDegree_C_mul_le _ _) hABX_add
            _ ≤ 2 * B.natDegree + 2 := by omega
      have hNs_le : Nsum.natDegree ≤ 2 * B.natDegree + 2 := by
        dsimp only [Nsum]
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · have h2 : (A * X + C a * B).natDegree ≤ B.natDegree + 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le hAX_le (by omega))
          exact (Polynomial.natDegree_mul_le).trans (by omega)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_pow]; omega)
      rw [hD_deg]
      omega
  unfold degRat
  change max A1.natDegree B1.natDegree + max A2.natDegree B2.natDegree =
    2 * max A.natDegree B.natDegree + 2
  rw [← hlhs, hmax_eq, hrhs]

/- ### Part 5: Multiples `Q m = m • P₀` and non-degeneracy of `P n = Φ + n • P₀` -/

private noncomputable def Q2 (a b : ZMod p) : RatFunc (ZMod p) × RatFunc (ZMod p) :=
  let m : RatFunc (ZMod p) := (3 * RatFunc.X ^ 2 + RatFunc.C a) / (2 * fRF a b)
  let u2 : RatFunc (ZMod p) := m ^ 2 * fRF a b - 2 * RatFunc.X
  (u2, -1 - m * (u2 - RatFunc.X))

private lemma rf_two_ne_zero (hp5 : 5 ≤ p) : (2 : RatFunc (ZMod p)) ≠ 0 := by
  have h : (algebraMap (ZMod p)[X] (RatFunc (ZMod p))) (C (2 : ZMod p)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr (zmod_two_ne_zero hp5))
  simpa [map_ofNat] using h

private lemma rf_four_ne_zero (hp5 : 5 ≤ p) : (4 : RatFunc (ZMod p)) ≠ 0 := by
  have h : (algebraMap (ZMod p)[X] (RatFunc (ZMod p))) (C (4 : ZMod p)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr (zmod_four_ne_zero hp5))
  simpa [map_ofNat] using h

private lemma Q2_fst_eq (a b : ZMod p) (hp5 : 5 ≤ p) :
    (Q2 a b).1 =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (phi2Poly a b) /
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (C 4 * fPoly a b) := by
  have h2 : (2 : RatFunc (ZMod p)) ≠ 0 := rf_two_ne_zero hp5
  have h4 : (4 : RatFunc (ZMod p)) ≠ 0 := rf_four_ne_zero hp5
  have hf0 : fRF a b ≠ 0 := fRF_ne_zero a b
  have hfX : fRF a b = RatFunc.X ^ 3 + RatFunc.C a * RatFunc.X + RatFunc.C b := fRF_eq a b
  unfold Q2 phi2Poly fPoly
  dsimp only
  simp only [map_add, map_sub, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
    map_ofNat]
  rw [← hfX]
  field_simp [h2, h4, hf0]
  rw [hfX]
  ring

private lemma degRat_Q2 {a b : ZMod p} (hp5 : 5 ≤ p)
    (hΔ : (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) ≠ 0) :
    degRat (Q2 a b).1 = 4 := by
  have h4 : C (4 : ZMod p) ≠ 0 := Polynomial.C_ne_zero.mpr (zmod_four_ne_zero hp5)
  have hB0 : C 4 * fPoly a b ≠ 0 := mul_ne_zero h4 (fPoly_ne_zero a b)
  have hu4 : IsUnit (C (4 : ZMod p)) := (zmod_four_ne_zero hp5).isUnit.map C
  have hcop : IsCoprime (phi2Poly a b) (C 4 * fPoly a b) := by
    obtain ⟨U, V, hUV⟩ := (isCoprime_f_phi2 hΔ).symm
    obtain ⟨u4, hu4eq⟩ := hu4
    refine ⟨U, V * ((u4⁻¹ : (ZMod p)[X]ˣ) : (ZMod p)[X]), ?_⟩
    have hinv : ((u4⁻¹ : (ZMod p)[X]ˣ) : (ZMod p)[X]) * C (4 : ZMod p) = 1 := by
      rw [← hu4eq]; exact_mod_cast u4.inv_mul
    calc U * phi2Poly a b + V * ((u4⁻¹ : (ZMod p)[X]ˣ) : (ZMod p)[X]) * (C 4 * fPoly a b)
        = U * phi2Poly a b + V * ((((u4⁻¹ : (ZMod p)[X]ˣ) : (ZMod p)[X]) * C 4) * fPoly a b) := by ring
      _ = U * phi2Poly a b + V * fPoly a b := by rw [hinv, one_mul]
      _ = 1 := hUV
  rw [degRat_eq_of_coprime hB0 hcop (Q2_fst_eq a b hp5), phi2Poly_natDegree]
  have hd : (C 4 * fPoly a b).natDegree = 3 := by
    rw [Polynomial.natDegree_C_mul (zmod_four_ne_zero hp5), fPoly_natDegree]
  rw [hd]
  rfl

private lemma onCurve_Q2 {a b : ZMod p} (hp5 : 5 ≤ p) : OnCurve a b (Q2 a b) := by
  have h2 : (2 : RatFunc (ZMod p)) ≠ 0 := rf_two_ne_zero hp5
  have hf0 : fRF a b ≠ 0 := fRF_ne_zero a b
  have hfX : RatFunc.X ^ 3 + RatFunc.C a * RatFunc.X + RatFunc.C b = fRF a b := (fRF_eq a b).symm
  unfold OnCurve Q2
  dsimp only
  set m : RatFunc (ZMod p) := (3 * RatFunc.X ^ 2 + RatFunc.C a) / (2 * fRF a b)
  have hm : 2 * m * fRF a b = 3 * RatFunc.X ^ 2 + RatFunc.C a := by
    dsimp [m]; field_simp [h2, hf0]
  set u2 : RatFunc (ZMod p) := m ^ 2 * fRF a b - 2 * RatFunc.X
  have hu2 : u2 + 2 * RatFunc.X = m ^ 2 * fRF a b := by dsimp [u2]; ring
  have hkey : (u2 ^ 2 + u2 * RatFunc.X + RatFunc.X ^ 2 + RatFunc.C a) -
      m * (2 + m * (u2 - RatFunc.X)) * fRF a b = 0 := by
    calc (u2 ^ 2 + u2 * RatFunc.X + RatFunc.X ^ 2 + RatFunc.C a) -
          m * (2 + m * (u2 - RatFunc.X)) * fRF a b
        = (u2 + 2 * RatFunc.X) * (u2 - RatFunc.X) +
            (3 * RatFunc.X ^ 2 + RatFunc.C a) -
            m * (2 + m * (u2 - RatFunc.X)) * fRF a b := by ring
      _ = (m ^ 2 * fRF a b) * (u2 - RatFunc.X) + (2 * m * fRF a b) -
            m * (2 + m * (u2 - RatFunc.X)) * fRF a b := by rw [hu2, ← hm]
      _ = 0 := by ring
  linear_combination hfX + (u2 - RatFunc.X) * hkey

private lemma subP0_Q2 {a b : ZMod p} (hp5 : 5 ≤ p)
    (hΔ : (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) ≠ 0) :
    subP0 a b (Q2 a b) = (RatFunc.X, 1) := by
  have hne : (Q2 a b).1 ≠ RatFunc.X := by
    intro h
    have h1 := degRat_Q2 hp5 hΔ
    rw [h, degRat_X] at h1
    omega
  have hsub : (Q2 a b).1 - RatFunc.X ≠ 0 := sub_ne_zero.mpr hne
  unfold Q2 at hsub ⊢
  set m : RatFunc (ZMod p) := (3 * RatFunc.X ^ 2 + RatFunc.C a) / (2 * fRF a b)
  set u2 : RatFunc (ZMod p) := m ^ 2 * fRF a b - 2 * RatFunc.X
  set w2 : RatFunc (ZMod p) := -1 - m * (u2 - RatFunc.X)
  have hslope : (w2 + 1) / (u2 - RatFunc.X) = -m := by
    rw [div_eq_iff hsub]
    dsimp [w2]; ring
  unfold subP0
  dsimp only
  rw [hslope]
  ext
  · dsimp [u2]; ring
  · dsimp [u2, w2]; ring

private lemma eq_neg_Q2_of_addP0_eq_X {a b : ZMod p} (hp5 : 5 ≤ p)
    {pt : RatFunc (ZMod p) × RatFunc (ZMod p)}
    (hc : OnCurve a b pt) (hne : pt.1 ≠ RatFunc.X) (hX : (addP0 a b pt).1 = RatFunc.X) :
    pt = negPt (Q2 a b) := by
  rcases pt with ⟨u, w⟩
  have hsub : u - RatFunc.X ≠ 0 := sub_ne_zero.mpr hne
  have h2 : (2 : RatFunc (ZMod p)) ≠ 0 := rf_two_ne_zero hp5
  have hf0 : fRF a b ≠ 0 := fRF_ne_zero a b
  have hfX : RatFunc.X ^ 3 + RatFunc.C a * RatFunc.X + RatFunc.C b = fRF a b := (fRF_eq a b).symm
  have hcu : u ^ 3 + RatFunc.C a * u + RatFunc.C b = w ^ 2 * fRF a b := hc
  set lam : RatFunc (ZMod p) := (w - 1) / (u - RatFunc.X)
  have hlam : lam * (u - RatFunc.X) = w - 1 := div_mul_cancel₀ _ hsub
  have hlam2 : lam ^ 2 * fRF a b = u + 2 * RatFunc.X := by
    unfold addP0 at hX
    dsimp only at hX
    have hX' : lam ^ 2 * fRF a b - u - RatFunc.X = RatFunc.X := hX
    calc lam ^ 2 * fRF a b = (lam ^ 2 * fRF a b - u - RatFunc.X) + u + RatFunc.X := by ring
      _ = RatFunc.X + u + RatFunc.X := by rw [hX']
      _ = u + 2 * RatFunc.X := by ring
  have hdiff : (u - RatFunc.X) * (u ^ 2 + u * RatFunc.X + RatFunc.X ^ 2 + RatFunc.C a) =
      (w - 1) * (w + 1) * fRF a b := by
    linear_combination hcu - hfX
  have hdiff2 : u ^ 2 + u * RatFunc.X + RatFunc.X ^ 2 + RatFunc.C a =
      lam * (w + 1) * fRF a b := by
    apply mul_left_cancel₀ hsub
    calc (u - RatFunc.X) * (u ^ 2 + u * RatFunc.X + RatFunc.X ^ 2 + RatFunc.C a)
        = (w - 1) * (w + 1) * fRF a b := hdiff
      _ = lam * (u - RatFunc.X) * (w + 1) * fRF a b := by rw [← hlam]
      _ = (u - RatFunc.X) * (lam * (w + 1) * fRF a b) := by ring
  have h2lam : 2 * lam * fRF a b = 3 * RatFunc.X ^ 2 + RatFunc.C a := by
    have hw1 : w + 1 = 2 + lam * (u - RatFunc.X) := by
      calc w + 1 = 2 + (w - 1) := by ring
        _ = 2 + lam * (u - RatFunc.X) := by rw [hlam]
    have h1 : lam * (w + 1) * fRF a b = 2 * lam * fRF a b + lam ^ 2 * fRF a b * (u - RatFunc.X) := by
      rw [hw1]; ring
    rw [h1, hlam2] at hdiff2
    linear_combination -hdiff2
  have hlam_eq : lam = (3 * RatFunc.X ^ 2 + RatFunc.C a) / (2 * fRF a b) := by
    rw [eq_div_iff (mul_ne_zero h2 hf0)]
    linear_combination h2lam
  unfold negPt Q2
  dsimp only
  rw [← hlam_eq]
  have hu_eq : u = lam ^ 2 * fRF a b - 2 * RatFunc.X := by
    calc u = (u + 2 * RatFunc.X) - 2 * RatFunc.X := by ring
      _ = lam ^ 2 * fRF a b - 2 * RatFunc.X := by rw [← hlam2]
  ext
  · exact hu_eq
  · rw [← hu_eq]
    calc w = 1 + (w - 1) := by ring
      _ = 1 + lam * (u - RatFunc.X) := by rw [← hlam]
      _ = -(-1 - lam * (u - RatFunc.X)) := by ring

private lemma eq_Q2_of_subP0_eq_X {a b : ZMod p} (hp5 : 5 ≤ p)
    {pt : RatFunc (ZMod p) × RatFunc (ZMod p)}
    (hc : OnCurve a b pt) (hne : pt.1 ≠ RatFunc.X) (hX : (subP0 a b pt).1 = RatFunc.X) :
    pt = Q2 a b := by
  have h1 : (addP0 a b (negPt pt)).1 = RatFunc.X := by
    rw [addP0_negPt]; simpa [negPt] using hX
  have h2 := eq_neg_Q2_of_addP0_eq_X hp5 (onCurve_negPt hc) (by simpa [negPt] using hne) h1
  have h3 := congrArg negPt h2
  simpa [negPt_negPt] using h3

/-- `Qseq a b k` represents `(k + 2) • P₀` for `k : ℕ`. -/
private noncomputable def Qseq (a b : ZMod p) : ℕ → RatFunc (ZMod p) × RatFunc (ZMod p)
  | 0 => Q2 a b
  | k + 1 => addP0 a b (Qseq a b k)

private lemma Qseq_all {a b : ZMod p} (hp5 : 5 ≤ p)
    (hΔ : (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) ≠ 0) :
    ∀ k : ℕ,
      OnCurve a b (Qseq a b k) ∧
      degRat (Qseq a b k).1 = (k + 2) ^ 2 ∧
      (Qseq a b k).1 ≠ RatFunc.X ∧
      (∀ m, k = m + 1 → subP0 a b (Qseq a b k) = Qseq a b m) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      have hdeg := degRat_Q2 hp5 hΔ
      have hne : (Q2 a b).1 ≠ RatFunc.X := by
        intro h; rw [h, degRat_X] at hdeg; omega
      exact ⟨onCurve_Q2 hp5, hdeg, hne, fun _ h => by omega⟩
    | succ m =>
      obtain ⟨hcm, hdegm, hnem, hsubm⟩ := ih m (Nat.lt_succ_self m)
      have hc' : OnCurve a b (Qseq a b (m + 1)) := onCurve_addP0 hcm hnem
      have hpar := degRat_add_sub hp5 hΔ hcm hnem
      have hsub_deg : degRat (subP0 a b (Qseq a b m)).1 = (m + 1) ^ 2 := by
        cases m with
        | zero => rw [show Qseq a b 0 = Q2 a b from rfl, subP0_Q2 hp5 hΔ, degRat_X]; rfl
        | succ r =>
          rw [hsubm r rfl]
          exact (ih r (by omega)).2.1
      have hdeg' : degRat (Qseq a b (m + 1)).1 = (m + 1 + 2) ^ 2 := by
        change degRat (addP0 a b (Qseq a b m)).1 = _
        have h1 : degRat (addP0 a b (Qseq a b m)).1 + (m + 1) ^ 2 = 2 * (m + 2) ^ 2 + 2 := by
          rw [← hsub_deg, ← hdegm]; exact hpar
        nlinarith
      have hne' : (Qseq a b (m + 1)).1 ≠ RatFunc.X := by
        intro h; rw [h, degRat_X] at hdeg'
        have h3 : 3 ≤ m + 1 + 2 := by omega
        have : 9 ≤ (m + 1 + 2) * (m + 1 + 2) := Nat.mul_le_mul h3 h3
        rw [sq] at hdeg'
        omega
      refine ⟨hc', hdeg', hne', ?_⟩
      intro r hr
      have hrm : m = r := by omega
      subst hrm
      exact subP0_addP0 hnem hne'

/-- Frobenius point `Φ = (X^p, f(X)^((p-1)/2))`. -/
private noncomputable def FrobPt (a b : ZMod p) : RatFunc (ZMod p) × RatFunc (ZMod p) :=
  ((RatFunc.X : RatFunc (ZMod p)) ^ p, (fRF a b) ^ (p / 2))

private lemma onCurve_FrobPt (a b : ZMod p) (hp5 : 5 ≤ p) : OnCurve a b (FrobPt a b) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    omega
  have h2div : 2 * (p / 2) + 1 = p := by omega
  have hfpow : (fPoly a b) ^ p = X ^ (3 * p) + C a * X ^ p + C b := by
    have h1 := FiniteField.expand_card (K := ZMod p) (fPoly a b)
    rw [ZMod.card p] at h1
    rw [← h1]
    unfold fPoly
    simp only [map_add, map_mul, map_pow, Polynomial.expand_X, Polynomial.expand_C]
    rw [← pow_mul, mul_comm p 3]
  unfold OnCurve FrobPt
  dsimp only
  have hlhs : ((RatFunc.X : RatFunc (ZMod p)) ^ p) ^ 3 +
      RatFunc.C a * (RatFunc.X : RatFunc (ZMod p)) ^ p + RatFunc.C b =
      (fRF a b) ^ p := by
    unfold fRF
    rw [← map_pow, hfpow]
    simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [← pow_mul, mul_comm p 3]
  rw [hlhs, ← pow_mul, mul_comm (p / 2) 2, ← pow_succ, h2div]

private noncomputable def Ppos (a b : ZMod p) : ℕ → RatFunc (ZMod p) × RatFunc (ZMod p)
  | 0 => FrobPt a b
  | n + 1 => addP0 a b (Ppos a b n)

private noncomputable def Pneg (a b : ZMod p) : ℕ → RatFunc (ZMod p) × RatFunc (ZMod p)
  | 0 => FrobPt a b
  | n + 1 => subP0 a b (Pneg a b n)

private noncomputable def Pseq (a b : ZMod p) : ℤ → RatFunc (ZMod p) × RatFunc (ZMod p)
  | Int.ofNat n => Ppos a b n
  | Int.negSucc n => Pneg a b (n + 1)

private lemma prime_ne_sq {p m : ℕ} (hp : p.Prime) : p ≠ m ^ 2 := by
  intro h
  have hmul : m * m = p := by linarith [sq m]
  rcases nat_mul_eq_prime_cases hp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hp.ne_one (by omega)
  · exact hp.ne_one (by omega)

private lemma Ppos_props {a b : ZMod p} (hp5 : 5 ≤ p)
    (hΔ : (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) ≠ 0) :
    ∀ n : ℕ, OnCurve a b (Ppos a b n) ∧ (Ppos a b n).1 ≠ RatFunc.X ∧
      (∀ m, n = m + 1 → subP0 a b (Ppos a b n) = Ppos a b m) := by
  have hp : p.Prime := Fact.out
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hne : (FrobPt a b).1 ≠ RatFunc.X := by
        intro h
        have hd : degRat (FrobPt a b).1 = p := degRat_X_pow p
        rw [h, degRat_X] at hd
        omega
      exact ⟨onCurve_FrobPt a b hp5, hne, fun _ h => by omega⟩
    | succ m =>
      obtain ⟨hcm, hnem, hsubm⟩ := ih m (Nat.lt_succ_self m)
      have hc' : OnCurve a b (Ppos a b (m + 1)) := onCurve_addP0 hcm hnem
      have hne' : (Ppos a b (m + 1)).1 ≠ RatFunc.X := by
        intro hX
        have hPm : Ppos a b m = negPt (Q2 a b) := eq_neg_Q2_of_addP0_eq_X hp5 hcm hnem hX
        -- Walk backwards: for all k ≤ m, Ppos (m - k) = negPt (Qseq k)
        have hback : ∀ k ≤ m, Ppos a b (m - k) = negPt (Qseq a b k) := by
          intro k
          induction k with
          | zero => intro _; simpa [Qseq] using hPm
          | succ k ihk =>
            intro hk
            have hk' : k ≤ m := by omega
            have hcur := ihk hk'
            have hstep : m - k = (m - (k + 1)) + 1 := by omega
            have hsub := (ih (m - k) (by omega)).2.2 (m - (k + 1)) hstep
            rw [← hsub, hcur, subP0_negPt]
            rfl
        have h0 := hback m le_rfl
        rw [Nat.sub_self] at h0
        have hdeg0 : degRat (Ppos a b 0).1 = p := degRat_X_pow p
        have hdegQ : degRat (negPt (Qseq a b m)).1 = (m + 2) ^ 2 := by
          simpa [negPt] using (Qseq_all hp5 hΔ m).2.1
        rw [h0, hdegQ] at hdeg0
        exact prime_ne_sq hp hdeg0.symm
      refine ⟨hc', hne', ?_⟩
      intro r hr
      have : m = r := by omega
      subst this
      exact subP0_addP0 hnem hne'

private lemma Pneg_props {a b : ZMod p} (hp5 : 5 ≤ p)
    (hΔ : (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) ≠ 0) :
    ∀ n : ℕ, OnCurve a b (Pneg a b n) ∧ (Pneg a b n).1 ≠ RatFunc.X ∧
      (∀ m, n = m + 1 → addP0 a b (Pneg a b n) = Pneg a b m) := by
  have hp : p.Prime := Fact.out
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hne : (FrobPt a b).1 ≠ RatFunc.X := by
        intro h
        have hd : degRat (FrobPt a b).1 = p := degRat_X_pow p
        rw [h, degRat_X] at hd
        omega
      exact ⟨onCurve_FrobPt a b hp5, hne, fun _ h => by omega⟩
    | succ m =>
      obtain ⟨hcm, hnem, haddm⟩ := ih m (Nat.lt_succ_self m)
      have hc' : OnCurve a b (Pneg a b (m + 1)) := onCurve_subP0 hcm hnem
      have hne' : (Pneg a b (m + 1)).1 ≠ RatFunc.X := by
        intro hX
        have hPm : Pneg a b m = Q2 a b := eq_Q2_of_subP0_eq_X hp5 hcm hnem hX
        have hback : ∀ k ≤ m, Pneg a b (m - k) = Qseq a b k := by
          intro k
          induction k with
          | zero => intro _; simpa [Qseq] using hPm
          | succ k ihk =>
            intro hk
            have hcur := ihk (by omega)
            have hstep : m - k = (m - (k + 1)) + 1 := by omega
            have hadd := (ih (m - k) (by omega)).2.2 (m - (k + 1)) hstep
            rw [← hadd, hcur]
            rfl
        have h0 := hback m le_rfl
        rw [Nat.sub_self] at h0
        have hdeg0 : degRat (Pneg a b 0).1 = p := degRat_X_pow p
        have hdegQ : degRat (Qseq a b m).1 = (m + 2) ^ 2 := (Qseq_all hp5 hΔ m).2.1
        rw [h0, hdegQ] at hdeg0
        exact prime_ne_sq hp hdeg0.symm
      refine ⟨hc', hne', ?_⟩
      intro r hr
      have : m = r := by omega
      subst this
      exact addP0_subP0 hnem hne'

private lemma Pseq_addP0 {a b : ZMod p} (hp5 : 5 ≤ p)
    (hΔ : (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) ≠ 0) (n : ℤ) :
    addP0 a b (Pseq a b n) = Pseq a b (n + 1) := by
  cases n with
  | ofNat k =>
    rfl
  | negSucc k =>
    cases k with
    | zero =>
      change addP0 a b (Pneg a b 1) = Ppos a b 0
      exact (Pneg_props hp5 hΔ 1).2.2 0 rfl
    | succ m =>
      change addP0 a b (Pneg a b (m + 2)) = Pneg a b (m + 1)
      exact (Pneg_props hp5 hΔ (m + 2)).2.2 (m + 1) rfl

private lemma Pseq_subP0 {a b : ZMod p} (hp5 : 5 ≤ p)
    (hΔ : (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) ≠ 0) (n : ℤ) :
    subP0 a b (Pseq a b n) = Pseq a b (n - 1) := by
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      rfl
    | succ m =>
      rw [show Int.ofNat (m + 1) - 1 = Int.ofNat m by simp]
      exact (Ppos_props hp5 hΔ (m + 1)).2.2 m rfl
  | negSucc k =>
    rfl

private lemma degRat_Pseq_step {a b : ZMod p} (hp5 : 5 ≤ p)
    (hΔ : (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) ≠ 0) (n : ℤ) :
    degRat (Pseq a b (n + 1)).1 + degRat (Pseq a b (n - 1)).1 =
      2 * degRat (Pseq a b n).1 + 2 := by
  have hc : OnCurve a b (Pseq a b n) ∧ (Pseq a b n).1 ≠ RatFunc.X := by
    cases n with
    | ofNat k => exact ⟨(Ppos_props hp5 hΔ k).1, (Ppos_props hp5 hΔ k).2.1⟩
    | negSucc k => exact ⟨(Pneg_props hp5 hΔ (k + 1)).1, (Pneg_props hp5 hΔ (k + 1)).2.1⟩
  have h := degRat_add_sub hp5 hΔ hc.1 hc.2
  rw [Pseq_addP0 hp5 hΔ n, Pseq_subP0 hp5 hΔ n] at h
  exact h

/- ### Part 6: Exact degree of `P (-1)` via Euler's criterion and factorization of `X^p - X` -/

private lemma prod_X_sub_C_eq :
    (∏ x : ZMod p, (X - C x : (ZMod p)[X])) = X ^ p - X := by
  have hp : p.Prime := Fact.out
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hroots : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
    have h := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    simpa [hcard] using h
  have hmonic : (X ^ p - X : (ZMod p)[X]).Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]
    exact_mod_cast hp.one_lt
  have hdeg : (X ^ p - X : (ZMod p)[X]).natDegree = p :=
    FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) (p := p) hp.one_lt
  have hcard_roots : (X ^ p - X : (ZMod p)[X]).roots.card = (X ^ p - X : (ZMod p)[X]).natDegree := by
    rw [hroots, hdeg]
    exact hcard
  have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard_roots
  rw [hroots] at hfac
  rw [Finset.prod_eq_multiset_prod]
  exact hfac

private lemma degRat_Pseq_neg_one {a b : ZMod p} (hp5 : 5 ≤ p)
    (hΔ : (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) ≠ 0) :
    (degRat (Pseq a b (-1)).1 : ℤ) =
      (p : ℤ) + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by
    have := hp.eq_two_or_odd; omega
  have h2div : 2 * (p / 2) + 1 = p := by omega
  have hchar2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  let f : (ZMod p)[X] := fPoly a b
  let XpX : (ZMod p)[X] := X ^ p - X
  let N : (ZMod p)[X] := f * (f ^ (p / 2) + 1) ^ 2 - (X ^ p + X) * XpX ^ 2
  let D : (ZMod p)[X] := XpX ^ 2
  have hXpX0 : XpX ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) (p := p) hp.one_lt
  have hD0 : D ≠ 0 := pow_ne_zero 2 hXpX0
  have hPm1_eq : (Pseq a b (-1)).1 =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) N /
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) D := by
    change (subP0 a b (FrobPt a b)).1 = _
    unfold subP0 FrobPt
    dsimp only
    have hsub0 : (RatFunc.X : RatFunc (ZMod p)) ^ p - RatFunc.X ≠ 0 := by
      have : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) XpX ≠ 0 :=
        RatFunc.algebraMap_ne_zero hXpX0
      simpa [XpX, map_sub, map_pow, RatFunc.algebraMap_X] using this
    have hN_map : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) N =
        fRF a b * (fRF a b ^ (p / 2) + 1) ^ 2 -
          (RatFunc.X ^ p + RatFunc.X) * (RatFunc.X ^ p - RatFunc.X) ^ 2 := by
      let φ := algebraMap (ZMod p)[X] (RatFunc (ZMod p))
      have hφf : φ f = fRF a b := rfl
      have hφX : φ X = RatFunc.X := RatFunc.algebraMap_X
      show φ (f * (f ^ (p / 2) + 1) ^ 2 - (X ^ p + X) * (X ^ p - X) ^ 2) = _
      rw [map_sub, map_mul, map_pow, map_add φ (f ^ (p / 2)) 1, map_pow, map_one,
        map_mul, map_add φ (X ^ p) X, map_pow, map_pow, map_sub, map_pow, hφf, hφX]
    have hD_map : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) D =
        (RatFunc.X ^ p - RatFunc.X) ^ 2 := by
      dsimp only [D, XpX]
      rw [map_pow, map_sub, map_pow, RatFunc.algebraMap_X]
    rw [hN_map, hD_map]
    field_simp [hsub0]
    ring
  -- Step A: natDegree N = 2 * p + 1
  have hfp : f ^ p = X ^ (3 * p) + C a * X ^ p + C b := by
    have h1 := FiniteField.expand_card (K := ZMod p) f
    rw [ZMod.card p] at h1
    rw [← h1]
    dsimp only [f, fPoly]
    simp only [map_add, map_mul, map_pow, Polynomial.expand_X, Polynomial.expand_C]
    rw [← pow_mul, mul_comm p 3]
  have hN_expand : N = X ^ (2 * p + 1) +
      (X ^ (p + 2) + C a * X ^ p - X ^ 3 + C b + C 2 * f ^ (p / 2 + 1) + f) := by
    have h1 : f * (f ^ (p / 2) + 1) ^ 2 = f ^ p + C 2 * f ^ (p / 2 + 1) + f := by
      have hpow : f * (f ^ (p / 2)) ^ 2 = f ^ p := by
        rw [← pow_mul, mul_comm (p / 2) 2, mul_comm f, ← pow_succ, h2div]
      have hmid : f * (2 * f ^ (p / 2)) = C 2 * f ^ (p / 2 + 1) := by
        rw [pow_succ, map_ofNat]; ring
      calc f * (f ^ (p / 2) + 1) ^ 2
          = f * (f ^ (p / 2)) ^ 2 + f * (2 * f ^ (p / 2)) + f := by ring
        _ = f ^ p + C 2 * f ^ (p / 2 + 1) + f := by rw [hpow, hmid]
    have h2 : (X ^ p + X : (ZMod p)[X]) * XpX ^ 2 =
        X ^ (3 * p) - X ^ (2 * p + 1) - X ^ (p + 2) + X ^ 3 := by
      dsimp only [XpX]
      have e1 : (X ^ p : (ZMod p)[X]) ^ 3 = X ^ (3 * p) := by rw [← pow_mul, mul_comm]
      have e2 : (X ^ p : (ZMod p)[X]) ^ 2 * X = X ^ (2 * p + 1) := by
        rw [← pow_mul, mul_comm p 2, ← pow_succ]
      have e3 : (X ^ p : (ZMod p)[X]) * X ^ 2 = X ^ (p + 2) := by rw [← pow_add]
      calc (X ^ p + X) * (X ^ p - X) ^ 2
          = (X ^ p) ^ 3 - (X ^ p) ^ 2 * X - X ^ p * X ^ 2 + X ^ 3 := by ring
        _ = X ^ (3 * p) - X ^ (2 * p + 1) - X ^ (p + 2) + X ^ 3 := by rw [e1, e2, e3]
    dsimp only [N]
    rw [h1, hfp, h2]
    ring
  have hN_deg : N.natDegree = 2 * p + 1 := by
    have hrest : (X ^ (p + 2) + C a * X ^ p - X ^ 3 + C b +
        C 2 * f ^ (p / 2 + 1) + f : (ZMod p)[X]).natDegree < 2 * p + 1 := by
      have hd_f : f.natDegree = 3 := fPoly_natDegree a b
      have h1 : (X ^ (p + 2) : (ZMod p)[X]).natDegree ≤ p + 2 := by simp
      have h2 : (C a * X ^ p : (ZMod p)[X]).natDegree ≤ p :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have h3 : (X ^ 3 : (ZMod p)[X]).natDegree ≤ 3 := by simp
      have h4 : (C b : (ZMod p)[X]).natDegree ≤ 0 := by simp
      have h5 : (C 2 * f ^ (p / 2 + 1) : (ZMod p)[X]).natDegree ≤ 3 * (p / 2 + 1) :=
        (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_pow_le).trans (by rw [hd_f]; omega))
      have h6 : f.natDegree ≤ 3 := by omega
      have hbound : ∀ (P Q : (ZMod p)[X]) (m : ℕ), P.natDegree < m → Q.natDegree < m →
          (P + Q).natDegree < m := fun P Q m hP hQ =>
        lt_of_le_of_lt (Polynomial.natDegree_add_le P Q) (max_lt hP hQ)
      have hbounds : ∀ (P Q : (ZMod p)[X]) (m : ℕ), P.natDegree < m → Q.natDegree < m →
          (P - Q).natDegree < m := fun P Q m hP hQ =>
        lt_of_le_of_lt (Polynomial.natDegree_sub_le P Q) (max_lt hP hQ)
      refine hbound _ _ _ (hbound _ _ _ (hbound _ _ _ (hbounds _ _ _ (hbound _ _ _ ?_ ?_) ?_) ?_) ?_) ?_
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    rw [hN_expand, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simpa using hrest
  -- Step B: Exact multiplicity v x of (X - C x) in gcd(N, D)
  have hqcases : ∀ x : ZMod p, quadraticChar (ZMod p) (f.eval x) = 0 ∨
      quadraticChar (ZMod p) (f.eval x) = 1 ∨
      quadraticChar (ZMod p) (f.eval x) = -1 := by
    intro x
    by_cases h0 : f.eval x = 0
    · left; rw [h0]; exact quadraticChar_zero
    · right; exact quadraticChar_dichotomy h0
  let v : ZMod p → ℕ := fun x => (1 - quadraticChar (ZMod p) (f.eval x)).toNat
  have hv_int : ∀ x : ZMod p, (v x : ℤ) = 1 - quadraticChar (ZMod p) (f.eval x) := by
    intro x
    dsimp only [v]
    rcases hqcases x with h | h | h <;> rw [h] <;> norm_num
  have hv_le' : ∀ x : ZMod p, v x ≤ 2 := by
    intro x
    have h := hv_int x
    rcases hqcases x with hc | hc | hc <;> omega
  have hfacXpX : XpX = ∏ x : ZMod p, (X - C x) := (prod_X_sub_C_eq (p := p)).symm
  have hXsub_dvd_XpX : ∀ x : ZMod p, (X - C x) ∣ XpX := by
    intro x
    rw [hfacXpX]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
  have hXsub2_dvd_D : ∀ x : ZMod p, (X - C x) ^ 2 ∣ D := by
    intro x
    exact pow_dvd_pow_of_dvd (hXsub_dvd_XpX x) 2
  have heval_pow : ∀ x : ZMod p,
      (f ^ (p / 2)).eval x = (quadraticChar (ZMod p) (f.eval x) : ZMod p) := by
    intro x
    rw [Polynomial.eval_pow]
    have h := quadraticChar_eq_pow_of_char_ne_two' hchar2 (f.eval x)
    rw [ZMod.card p] at h
    exact h.symm
  have hdvd_N : ∀ x : ZMod p, (X - C x) ^ (v x) ∣ N := by
    intro x
    rcases hqcases x with h0 | h1 | hm1
    · have hvx : v x = 1 := by have := hv_int x; omega
      rw [hvx, pow_one]
      have hfx0 : f.eval x = 0 := by
        by_contra hne
        rcases quadraticChar_dichotomy hne with h | h <;> omega
      have h1 : (X - C x) ∣ f := Polynomial.dvd_iff_isRoot.mpr hfx0
      have h2 : (X - C x) ∣ (X ^ p + X) * XpX ^ 2 :=
        dvd_mul_of_dvd_right (dvd_trans (hXsub_dvd_XpX x) (dvd_pow_self _ (by decide))) _
      exact dvd_sub (dvd_mul_of_dvd_left h1 _) h2
    · have hvx : v x = 0 := by have := hv_int x; omega
      rw [hvx, pow_zero]
      exact one_dvd N
    · have hvx : v x = 2 := by have := hv_int x; omega
      rw [hvx]
      have hroot : (f ^ (p / 2) + 1).eval x = 0 := by
        rw [Polynomial.eval_add, Polynomial.eval_one, heval_pow, hm1]
        norm_num
      have h1 : (X - C x) ^ 2 ∣ (f ^ (p / 2) + 1) ^ 2 :=
        pow_dvd_pow_of_dvd (Polynomial.dvd_iff_isRoot.mpr hroot) 2
      exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right (hXsub2_dvd_D x) _)
  have hndvd_N : ∀ x : ZMod p, v x < 2 → ¬ (X - C x) ^ (v x + 1) ∣ N := by
    intro x hvlt hdvd
    rcases hqcases x with h0 | h1 | hm1
    · have hvx : v x = 1 := by have := hv_int x; omega
      rw [hvx] at hdvd
      have hdvd_left : (X - C x) ^ 2 ∣ f * (f ^ (p / 2) + 1) ^ 2 := by
        have : f * (f ^ (p / 2) + 1) ^ 2 = N + (X ^ p + X) * XpX ^ 2 := by dsimp [N]; ring
        rw [this]
        exact dvd_add hdvd (dvd_mul_of_dvd_right (hXsub2_dvd_D x) _)
      have hndvd_fac : ¬ (X - C x) ∣ (f ^ (p / 2) + 1) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_add,
          Polynomial.eval_one, heval_pow, h0, Int.cast_zero, zero_add]
        exact one_ne_zero
      have hcop_fac : IsCoprime ((X - C x) ^ 2) ((f ^ (p / 2) + 1) ^ 2) := by
        refine (IsCoprime.pow_left (IsCoprime.pow_right ?_))
        exact (Polynomial.irreducible_X_sub_C x).coprime_iff_not_dvd.mpr hndvd_fac
      have hdvd_f : (X - C x) ^ 2 ∣ f := hcop_fac.dvd_of_dvd_mul_right hdvd_left
      obtain ⟨Q, hQ⟩ := hdvd_f
      have hfp0 : (fpPoly a).eval x = 0 := by
        rw [← derivative_fPoly a b]
        change (Polynomial.derivative f).eval x = 0
        rw [hQ, Polynomial.derivative_mul, Polynomial.derivative_pow]
        simp
      have hf0 : f.eval x = 0 := by
        rw [hQ]; simp
      obtain ⟨U, V, hUV⟩ := isCoprime_f_fp hΔ
      have hev := congrArg (Polynomial.eval x) hUV
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_one] at hev
      change U.eval x * f.eval x + V.eval x * (fpPoly a).eval x = 1 at hev
      rw [hf0, hfp0, mul_zero, mul_zero, add_zero] at hev
      exact zero_ne_one hev
    · have hvx : v x = 0 := by have := hv_int x; omega
      rw [hvx, zero_add, pow_one] at hdvd
      have hfx_ne : f.eval x ≠ 0 := by
        intro h0; rw [h0, quadraticChar_zero] at h1; omega
      have hNev : N.eval x = 0 := Polynomial.dvd_iff_isRoot.mp hdvd
      have hXpX_ev : XpX.eval x = 0 := Polynomial.dvd_iff_isRoot.mp (hXsub_dvd_XpX x)
      have hcalc : N.eval x = f.eval x * 4 := by
        change (f * (f ^ (p / 2) + 1) ^ 2 - (X ^ p + X) * XpX ^ 2).eval x = f.eval x * 4
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_add (p := f ^ (p / 2)), Polynomial.eval_one, heval_pow, h1,
          Int.cast_one, Polynomial.eval_mul, Polynomial.eval_pow, hXpX_ev]
        ring
      rw [hcalc] at hNev
      exact mul_ne_zero hfx_ne (zmod_four_ne_zero hp5) hNev
    · have := hv_int x; omega
  -- Step C: Define G and H, show G * H = D, G ∣ N, N = G * A, IsCoprime A H
  let G : (ZMod p)[X] := ∏ x : ZMod p, (X - C x) ^ (v x)
  let H : (ZMod p)[X] := ∏ x : ZMod p, (X - C x) ^ (2 - v x)
  have hGH : G * H = D := by
    dsimp only [G, H, D]
    rw [← Finset.prod_mul_distrib, hfacXpX, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← pow_add, Nat.add_sub_cancel' (hv_le' x)]
  have hG0 : G ≠ 0 := fun h => hD0 (by rw [← hGH, h, zero_mul])
  have hH0 : H ≠ 0 := fun h => hD0 (by rw [← hGH, h, mul_zero])
  have hG_dvd_N : G ∣ N := by
    dsimp only [G]
    refine Finset.prod_dvd_of_coprime ?_ (fun x _ => hdvd_N x)
    intro x _ y _ hxy
    refine IsCoprime.pow_left (IsCoprime.pow_right ?_)
    have hne : (y - x : ZMod p) ≠ 0 := sub_ne_zero.mpr hxy.symm
    refine ⟨C (y - x)⁻¹, -C (y - x)⁻¹, ?_⟩
    calc C (y - x)⁻¹ * (X - C x) + -C (y - x)⁻¹ * (X - C y)
        = C (y - x)⁻¹ * C (y - x) := by simp only [map_sub]; ring
      _ = C ((y - x)⁻¹ * (y - x)) := by rw [← map_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
  obtain ⟨A, hGA⟩ := hG_dvd_N
  have hcopAH : IsCoprime A H := by
    have htc : IsTripleCoprime A A H := by
      apply isTripleCoprime_of_no_irred hH0
      intro r hr hrA _ hrH
      have hrp : Prime r := hr.prime
      have hex : ∃ x ∈ (Finset.univ : Finset (ZMod p)), r ∣ (X - C x) ^ (2 - v x) :=
        hrp.exists_mem_finset_dvd hrH
      obtain ⟨x, _, hrxpow⟩ := hex
      have hne_exp : 2 - v x ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at hrxpow
        exact hr.not_isUnit (isUnit_of_dvd_one hrxpow)
      have hvlt : v x < 2 := by omega
      have hrx : r ∣ X - C x := hrp.dvd_of_dvd_pow hrxpow
      have hassoc : Associated r (X - C x) :=
        hr.associated_of_dvd (Polynomial.irreducible_X_sub_C x) hrx
      have hXsub_dvd_A : (X - C x) ∣ A := hassoc.symm.dvd.trans hrA
      have hXsubv_dvd_G : (X - C x) ^ (v x) ∣ G :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
      have hcontra : (X - C x) ^ (v x + 1) ∣ N := by
        rw [hGA, pow_succ]
        exact mul_dvd_mul hXsubv_dvd_G hXsub_dvd_A
      exact hndvd_N x hvlt hcontra
    obtain ⟨u, w1, w2, h⟩ := htc
    exact ⟨u + w1, w2, by linear_combination h⟩
  have hPm1_AH : (Pseq a b (-1)).1 =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A /
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) H := by
    rw [hPm1_eq, hGA, ← hGH, map_mul, map_mul,
      mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hG0)]
  have hG_deg : G.natDegree = ∑ x : ZMod p, v x := by
    dsimp only [G]
    rw [Polynomial.natDegree_prod _ _ (fun x _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero x))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hH_deg : H.natDegree = ∑ x : ZMod p, (2 - v x) := by
    dsimp only [H]
    rw [Polynomial.natDegree_prod _ _ (fun x _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero x))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hA0 : A ≠ 0 := by
    intro h0
    have hN0 : N = 0 := by rw [hGA, h0, mul_zero]
    rw [hN0, Polynomial.natDegree_zero] at hN_deg
    omega
  have hGA_deg : G.natDegree + A.natDegree = 2 * p + 1 := by
    rw [← Polynomial.natDegree_mul hG0 hA0, ← hGA, hN_deg]
  have hGH_deg : G.natDegree + H.natDegree = 2 * p := by
    rw [← Polynomial.natDegree_mul hG0 hH0, hGH]
    dsimp only [D]
    rw [Polynomial.natDegree_pow]
    have hXpX_deg : XpX.natDegree = p :=
      FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) (p := p) hp.one_lt
    rw [hXpX_deg]
  have hdeg_Pm1 : degRat (Pseq a b (-1)).1 = A.natDegree := by
    rw [degRat_eq_of_coprime hH0 hcopAH hPm1_AH]
    exact max_eq_left (by omega)
  have hsum_v : (G.natDegree : ℤ) =
      (p : ℤ) - ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b) := by
    rw [hG_deg, Nat.cast_sum]
    calc ∑ x : ZMod p, (v x : ℤ)
        = ∑ x : ZMod p, (1 - quadraticChar (ZMod p) (f.eval x)) :=
          Finset.sum_congr rfl fun x _ => hv_int x
      _ = ∑ _x : ZMod p, (1 : ℤ) - ∑ x : ZMod p, quadraticChar (ZMod p) (f.eval x) := by
          rw [Finset.sum_sub_distrib]
      _ = (p : ℤ) - ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul, mul_one]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [f, fPoly]
          simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
  rw [hdeg_Pm1]
  omega

/- ### Part 7: Final assembly of Hasse's bound -/

theorem hasse_bound (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (a b : ZMod p)
    (hΔ : (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) ≠ 0) :
    (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b)) ^ 2 < 4 * (p : ℤ) := by
  have hp : p.Prime := Fact.out
  set t : ℤ := ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b)
  let d : ℤ → ℤ := fun n => (degRat (Pseq a b n).1 : ℤ)
  have hd0 : d 0 = (p : ℤ) := by
    dsimp only [d]
    change (degRat (FrobPt a b).1 : ℤ) = (p : ℤ)
    rw [show (FrobPt a b).1 = (RatFunc.X : RatFunc (ZMod p)) ^ p from rfl, degRat_X_pow]
  have hdm1 : d (-1) = (p : ℤ) + 1 + t := degRat_Pseq_neg_one hp5 hΔ
  have hstep : ∀ n : ℤ, d (n + 1) + d (n - 1) = 2 * d n + 2 := by
    intro n
    dsimp only [d]
    exact_mod_cast degRat_Pseq_step hp5 hΔ n
  have hd_pos : ∀ k : ℕ, d (k : ℤ) = (k : ℤ) ^ 2 - t * (k : ℤ) + (p : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simpa using hd0
      | succ m =>
        cases m with
        | zero =>
          have h0 := hstep 0
          norm_num at h0 ⊢
          linarith
        | succ r =>
          have hr1 := ih (r + 1) (by omega)
          have hr0 := ih r (by omega)
          have hs := hstep ((r : ℤ) + 1)
          have h1 : ((r : ℤ) + 1) + 1 = ((r + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
          have h2 : ((r : ℤ) + 1) - 1 = (r : ℤ) := by ring
          have h3 : ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [h1, h2, h3] at hs
          push_cast at hr1 hs ⊢
          linarith
  have hd_neg : ∀ k : ℕ, d (-(k : ℤ)) = (-(k : ℤ)) ^ 2 - t * (-(k : ℤ)) + (p : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simpa using hd0
      | succ m =>
        cases m with
        | zero =>
          push_cast
          linarith
        | succ r =>
          have hr1 := ih (r + 1) (by omega)
          have hr0 := ih r (by omega)
          have hs := hstep (-((r : ℤ) + 1))
          have h1 : -((r : ℤ) + 1) + 1 = -(r : ℤ) := by ring
          have h2 : -((r : ℤ) + 1) - 1 = -((r + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
          have h3 : -((r : ℤ) + 1) = -((r + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [h1, h2, h3] at hs
          push_cast at hr1 hs ⊢
          linarith
  have hquad : ∀ n : ℤ, 0 ≤ n ^ 2 - t * n + (p : ℤ) := by
    intro n
    have hnn : 0 ≤ d n := Nat.cast_nonneg _
    cases n with
    | ofNat k =>
      have := hd_pos k
      simpa using this ▸ hnn
    | negSucc k =>
      have := hd_neg (k + 1)
      have heq : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]
        push_cast
        ring
      rw [← heq] at this
      exact this ▸ hnn
  exact quad_nonneg_imp_lt hp hp5 hquad

end CurveArith

end HasseProof

theorem OMA.solution :
    OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 :=
  fun p _ hp5 a b hΔ => HasseProof.hasse_bound p hp5 a b hΔ
