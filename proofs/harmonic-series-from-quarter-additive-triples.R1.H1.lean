import OMAReductions.R_harmonic_series_from_quarter_additive_triples_R1

/-!
Proof of `harmonic-series-from-quarter-additive-triples.R1.H1`:
elementary divisor parametrization of `u < v < w` (`4 ≤ u`) satisfying `v * w = u * (v + w)`
as `v = u + d`, `w = u + u * u / d` for `0 < d < u` with `d ∣ u * u`.
-/

theorem OMA.solution : OMA.R_harmonic_series_from_quarter_additive_triples_R1.H1 := by
  intro u v w hu
  constructor
  · rintro ⟨huv, hvw, heq⟩
    have hprod : (v - u) * (w - u) = u * u := by
      zify [show u ≤ v by omega, show u ≤ w by omega] at heq ⊢
      linarith
    refine ⟨v - u, by omega, ?_, ⟨w - u, hprod.symm⟩, by omega, ?_⟩
    · by_contra hge
      have h1 : (v - u) * (v - u) < (v - u) * (w - u) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have h2 : u * u ≤ (v - u) * (v - u) := Nat.mul_le_mul (by omega) (by omega)
      omega
    · have hdiv_eq : w - u = u * u / (v - u) :=
        Nat.eq_div_of_mul_eq_right (by omega) hprod
      omega
  · rintro ⟨d, hdpos, hdlt, hdvd, rfl, rfl⟩
    have hmul : d * (u * u / d) = u * u := Nat.mul_div_cancel' hdvd
    have hlt : u < u * u / d := by
      by_contra hle
      have h1 : d * (u * u / d) ≤ d * u := Nat.mul_le_mul_left d (by omega)
      have h2 : d * u < u * u := Nat.mul_lt_mul_of_pos_right hdlt (by omega)
      omega
    refine ⟨by omega, by omega, ?_⟩
    have h1 : (u + d) * (u + u * u / d) = u * u + u * d + u * (u * u / d) + d * (u * u / d) := by
      ring
    rw [h1, hmul]
    ring
