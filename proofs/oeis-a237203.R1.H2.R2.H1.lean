import OMAReductions.R_oeis_a237203_R1_H2_R2

/-!
Credit: @ihor-sokoliuk. Euler's formula with cancellation of the primes
already occurring in the base, followed by cancellation of square factors.
-/

namespace OMA.SunScale

lemma cancel_sq (a b : ℕ) (hb : 0 < b) : IsSquare (a * b^2) ↔ IsSquare a := by
  constructor
  · rw [isSquare_iff_exists_sq, isSquare_iff_exists_sq]
    rintro ⟨c, hc⟩
    have div : b^2 ∣ c^2 := by rw [← hc]; exact dvd_mul_left (b^2) a
    obtain ⟨k, rfl⟩ :=
      (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp div
    refine ⟨k, Nat.eq_of_mul_eq_mul_right (pow_pos hb 2) ?_⟩
    rw [hc, mul_pow, mul_comm]
  · exact fun h => h.mul (IsSquare.sq _)

lemma support_formula (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    let S := m.primeFactors \ d.primeFactors
    (d*m).totient * (∏ p ∈ S, p) = d.totient*m * ∏ p ∈ S, (p-1) := by
  intro S
  have split (f : ℕ → ℕ) :
      (∏ p ∈ (d*m).primeFactors, f p) =
      (∏ p ∈ S, f p) * ∏ p ∈ d.primeFactors, f p := by
    have sub : d.primeFactors ⊆ (d*m).primeFactors :=
      Nat.primeFactors_mono (dvd_mul_right _ _) (Nat.mul_pos hd hm).ne'
    rw [← Finset.prod_sdiff sub]
    have diff : (d*m).primeFactors \ d.primeFactors = S := by
      rw [Nat.primeFactors_mul hd.ne' hm.ne']
      ext p
      simp only [S, Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [diff]
  have pos : 0 < ∏ p ∈ d.primeFactors, p :=
    Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp
  apply Nat.eq_of_mul_eq_mul_right pos
  calc
    _ = (d*m).totient * ∏ p ∈ (d*m).primeFactors, p := by rw [split (fun p => p)]; ring
    _ = d*m * ∏ p ∈ (d*m).primeFactors, (p-1) := Nat.totient_mul_prod_primeFactors _
    _ = m * (∏ p ∈ S, (p-1)) * (d * ∏ p ∈ d.primeFactors, (p-1)) := by
      rw [split (fun p => p-1)]
      ring
    _ = _ := by rw [← Nat.totient_mul_prod_primeFactors d]; ring

end OMA.SunScale

theorem OMA.solution : OMA.R_oeis_a237203_R1_H2_R2.H1 := by
  intro d m hd hm
  let S := m.primeFactors \ d.primeFactors
  have pos : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  have ratio := OMA.SunScale.support_formula d m hd hm
  change (d*m).totient * (∏ p ∈ S, p) = d.totient*m * ∏ p ∈ S, (p-1) at ratio
  rw [← OMA.SunScale.cancel_sq _ _ pos,
      ← OMA.SunScale.cancel_sq (m * ∏ p ∈ S, p*(p-1)) _ (Nat.totient_pos.mpr hd)]
  apply iff_of_eq
  apply congrArg (fun a : ℕ => IsSquare a)
  rw [Finset.prod_mul_distrib]
  calc
    _ = d.totient * ((d*m).totient * ∏ p ∈ S, p) * (∏ p ∈ S, p) := by ring
    _ = _ := by rw [ratio]; ring
