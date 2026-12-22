import OMAReductions.R_mo_23163_R1_H2_R1


open MvPolynomial

theorem OMA.solution : OMA.R_mo_23163_R1_H2_R1.H1 := by
  intro n p hdeg
  have hnc : ∀ c : ℤ, p ≠ C c := by
    intro c hpc
    apply hdeg
    rw [hpc]
    have hc : finSuccEquiv ℤ n (C c) = (c : Polynomial (MvPolynomial (Fin n) ℤ)) :=
      (finSuccEquiv ℤ n).commutes c
    rw [hc, Polynomial.natDegree_intCast]
  have hp0 : p ≠ 0 := by
    simpa using hnc 0
  refine ⟨hp0, ?_, hnc⟩
  by_contra hlt
  have htd0 : p.totalDegree = 0 := by omega
  apply hnc (coeff 0 p)
  ext m
  by_cases hm0 : m = 0
  · subst hm0
    rw [coeff_C, if_pos rfl]
  · rw [coeff_C, if_neg (Ne.symm hm0)]
    by_contra hcm
    have hmem : m ∈ p.support := mem_support_iff.mpr hcm
    have hsup : (m.sum fun _ e => e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ => s.sum fun _ e => e) hmem
    have hle : (m.sum fun _ e => e) ≤ 0 := htd0 ▸ hsup
    apply hm0
    ext i
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_cases hmi : m i = 0
    · exact hmi
    · have hi : m i ≤ m.sum (fun _ e => e) :=
        Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hmi)
      omega
