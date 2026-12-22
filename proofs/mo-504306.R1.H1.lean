import OMAReductions.R_mo_504306_R1

open OMA.S_mo_504306

theorem OMA.solution : OMA.R_mo_504306_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro hall
    obtain ⟨H, hH⟩ := hall 1
    let m : ℕ := max H 1
    have hm1 : 1 ≤ m := le_max_right H 1
    let B : ℤ := (m : ℤ) ^ 2
    have hmax : H ≤ max (1 : ℤ).natAbs B.natAbs := by
      have hmH : H ≤ m := le_max_left H 1
      have hB : m ≤ B.natAbs := by
        have : (m : ℤ) ≤ (m : ℤ) ^ 2 := by nlinarith
        have hnn : (0 : ℤ) ≤ B := by positivity
        omega
      exact hmH.trans (hB.trans (le_max_right _ _))
    have hdisc : 4 * (1 : ℤ) ^ 3 + 27 * B ^ 2 ≠ 0 := by
      have : (0 : ℤ) ≤ B ^ 2 := sq_nonneg B
      linarith
    have hmin : ∀ p : ℕ, p.Prime → ((p : ℤ) ^ 4 ∣ (1 : ℤ)) → ¬ ((p : ℤ) ^ 6 ∣ B) := by
      intro p hp hdvd
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      have hp2sq : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
      have hp4 : (16 : ℤ) ≤ (p : ℤ) ^ 4 := by
        have h4eq : ((p : ℤ) ^ 2) ^ 2 = (p : ℤ) ^ 4 := by ring
        nlinarith
      have hle1 : (p : ℤ) ^ 4 ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
      linarith
    obtain ⟨color, hcol⟩ := hH 1 B hmax hdisc hmin
    let P : IntegralPoints 1 B := ⟨(0, (m : ℤ)), by simp [IntegralPoints, B]⟩
    let Q : IntegralPoints 1 B := ⟨(0, -(m : ℤ)), by simp [IntegralPoints, B]⟩
    have hPQ : P ≠ Q := by
      intro hEq
      have hy : (m : ℤ) = -(m : ℤ) := congrArg (fun R : IntegralPoints 1 B => R.val.2) hEq
      omega
    have hc : color P = color Q := Subsingleton.elim _ _
    have hsep := hcol P Q hPQ hc
    simp [P, Q] at hsep
  · intro k hk2 D hD A B
    classical
    refine ⟨fun P => if 0 ≤ P.val.2 then ⟨0, by omega⟩ else ⟨1, by omega⟩, fun P Q hPQ hc => ?_⟩
    by_cases hD0 : D = 0
    · subst hD0; exact Nat.zero_le _
    · have hD1 : D = 1 := by omega
      subst hD1
      have hx_ne : P.val.1 ≠ Q.val.1 := by
        intro hx
        have hP : P.val.2 ^ 2 = P.val.1 ^ 3 + A * P.val.1 + B := P.property
        have hQ : Q.val.2 ^ 2 = Q.val.1 ^ 3 + A * Q.val.1 + B := Q.property
        have hy2 : P.val.2 ^ 2 = Q.val.2 ^ 2 := by rw [hP, hQ, hx]
        by_cases hPy : 0 ≤ P.val.2
        · by_cases hQy : 0 ≤ Q.val.2
          · have hy : P.val.2 = Q.val.2 := by nlinarith
            exact hPQ (Subtype.ext (Prod.ext hx hy))
          · simp [hPy, hQy] at hc
        · by_cases hQy : 0 ≤ Q.val.2
          · simp [hPy, hQy] at hc
          · have hy : P.val.2 = Q.val.2 := by nlinarith
            exact hPQ (Subtype.ext (Prod.ext hx hy))
      exact Int.natAbs_pos.mpr (sub_ne_zero.mpr hx_ne)
