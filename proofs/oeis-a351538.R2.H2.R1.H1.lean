import OMAReductions.R_oeis_a351538_R2_H2_R1

open OMA.S_oeis_a351538

private theorem uniqueCandidate :
    ∀ m : Fin 151, m.val % 2 = 1 → 3 ≤ m.val.primeFactors.card → m.val = 105 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a351538_R2_H2_R1.H1 := by
  intro k hk h hc
  have e := uniqueCandidate ⟨k/2, by omega⟩ (by have := h.1; dsimp; omega) hc
  change k/2 = 105 at e
  have := h.1
  have eq : k = 210 := by omega
  subst k
  have s := h.2.1
  rw [sigma, ArithmeticFunction.sigma_one_apply] at s
  exact (by decide +kernel : (∑ d ∈ Nat.divisors 210, d) % 4 ≠ 2) s |>.elim
