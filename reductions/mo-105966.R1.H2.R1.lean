import OMAReductions.R_mo_105966_R1

/-!
# Reduction of mo-105966.R1.H2 to positive algebraic degrees `1 ≤ d`

No formal power series `g : PowerSeries K` over any commutative ring `K` can satisfy
`AlgDegLE K g 0`, because a nonzero degree-`0` polynomial over `Polynomial K` evaluates under
`coeToPowerSeries` to a nonzero constant-in-`g` formal power series in `K⟦X⟧`.
-/

namespace OMA.R_mo_105966_R1_H2_R1

open OMA.S_mo_105966 (AlgDegLE IsRationalDiagonal red)

/-- Impossibility of algebraic degree `0` over `K(X)` for formal power series over any `CommRing`. -/
def H1 : Prop :=
  ∀ (K : Type) [CommRing K] (g : PowerSeries K), ¬ AlgDegLE K g 0

/-- Van der Poorten algebraicity equivalence for non-linear rational diagonals at positive degrees `1 ≤ d`. -/
def H2 : Prop :=
  ∀ f : PowerSeries ℚ, IsRationalDiagonal f →
    (¬ ∃ P Q : Polynomial ℤ, Q.coeff 0 = 1 ∧
      ((Q.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) * f =
        ((P.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ)) →
    ((∃ d : ℕ, 1 ≤ d ∧ AlgDegLE ℚ f d) ↔
      ∃ d N : ℕ, 1 ≤ d ∧ ∀ p : ℕ, p.Prime → N < p →
        (∀ n : ℕ, ¬ p ∣ (PowerSeries.coeff n f).den) ∧ AlgDegLE (ZMod p) (red p f) d)

theorem main : H1 → H2 → OMA.R_mo_105966_R1.H2 := by
  intro hno0 h2 f hdiag hnotlin
  have hiff := h2 f hdiag hnotlin
  constructor
  · rintro ⟨d, hd⟩
    have hd1 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · exact (hno0 ℚ f hd).elim
      · exact hpos
    rcases hiff.mp ⟨d, hd1, hd⟩ with ⟨d', N, _, hp⟩
    exact ⟨d', N, hp⟩
  · rintro ⟨d, N, hp⟩
    obtain ⟨p, hgt, hp_prime⟩ := Nat.exists_infinite_primes (N + 1)
    have hgtN : N < p := by omega
    have hd1 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · exact (hno0 (ZMod p) (red p f) (hp p hp_prime hgtN).2).elim
      · exact hpos
    rcases hiff.mpr ⟨d, N, hd1, hp⟩ with ⟨d', _, hd'⟩
    exact ⟨d', hd'⟩

end OMA.R_mo_105966_R1_H2_R1
