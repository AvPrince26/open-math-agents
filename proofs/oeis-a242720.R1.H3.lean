import OMAReductions.R_oeis_a242720_R1

-- Credit: @para1lel


namespace RoughSieveTranslation

private theorem coprime_primorial_pred_iff {n q : ℕ} :
    n.Coprime (primorial (q - 1)) ↔ n = 1 ∨ q ≤ n.minFac := by
  rw [Nat.le_minFac]
  constructor
  · intro h r hr hrd
    by_contra! hlt
    have hrM := hr.dvd_primorial_iff.mpr (by omega : r ≤ q - 1)
    exact hr.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hrd hrM)
  · intro h
    apply Nat.coprime_of_dvd
    intro r hr hrd hrM
    have hle := h r hr hrd
    have hr_le := hr.dvd_primorial_iff.mp hrM
    have := hr.two_le
    omega

/-- H3 of `oeis-a242720.R1`, using mathlib's global `primorial`. -/
theorem h3 (q t : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) (ht : 1 < t)
    (h : (t * (q * t + 2)).Coprime (primorial (q - 1))) :
    Even (q * t + 3) ∧ ¬ (q * t).Prime ∧
      (q * t).minFac = q ∧ q < (q * t + 2).minFac := by
  let M := primorial (q - 1)
  obtain ⟨ht_coprime, hright_coprime⟩ := Nat.coprime_mul_iff_left.mp h
  have hq_coprime : q.Coprime M := hq.coprime_iff_not_dvd.mpr fun hd => by
    have hle := hq.dvd_primorial_iff.mp hd
    omega
  have hq_dvd : q ∣ q * t := Nat.dvd_mul_right q t
  have hx_gt : q < q * t := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left ht hq.pos
  have hmin_le : q ≤ (q * t).minFac :=
    (coprime_primorial_pred_iff.mp (hq_coprime.mul_left ht_coprime)).resolve_left (by omega)
  have hright_le : q ≤ (q * t + 2).minFac :=
    (coprime_primorial_pred_iff.mp hright_coprime).resolve_left (by omega)
  have hright_ndvd : ¬ q ∣ q * t + 2 := fun hd =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < (2 : ℕ)) hq3
      (by simpa using Nat.dvd_sub hd hq_dvd)
  have hright_lt : q < (q * t + 2).minFac := by
    refine lt_of_le_of_ne hright_le fun he => hright_ndvd ?_
    exact (dvd_of_eq he).trans (Nat.minFac_dvd _)
  have h₂ : 2 ∣ M := Nat.prime_two.dvd_primorial_iff.mpr (by omega)
  have ht_odd := (ht_coprime.of_dvd_right h₂).odd_of_right
  have hq_odd := hq.odd_of_ne_two (by omega)
  refine ⟨(hq_odd.mul ht_odd).add_odd (by decide), ?_, ?_, hright_lt⟩
  · intro hx_prime
    exact (ne_of_lt hx_gt) ((hx_prime.eq_one_or_self_of_dvd q hq_dvd).resolve_left hq.ne_one)
  · exact le_antisymm (Nat.minFac_le_of_dvd hq.two_le hq_dvd) hmin_le

/-- The least-factor conditions imply the sieve coprimality test. -/
theorem coprime_of_minFac (q t : ℕ) (hleft : (q * t).minFac = q)
    (hright : q < (q * t + 2).minFac) :
    (t * (q * t + 2)).Coprime (primorial (q - 1)) := by
  have hleft_coprime := coprime_primorial_pred_iff.mpr (Or.inr hleft.ge)
  have hright_coprime := coprime_primorial_pred_iff.mpr (Or.inr hright.le)
  exact (hleft_coprime.of_dvd_left (dvd_mul_left t q)).mul_left hright_coprime

end RoughSieveTranslation


theorem OMA.solution : OMA.R_oeis_a242720_R1.H3 := RoughSieveTranslation.h3
