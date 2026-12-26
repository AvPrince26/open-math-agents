import OMAReductions.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem primeTest (x : ℕ) (lo : 51 < x) (hi : x ≤ 2502)
    (h : x.gcd (Nat.factorial 51) = 1) : x.Prime := by
  have hc := Nat.coprime_iff_gcd_eq_one.mpr h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, ?_⟩
  intro d hd hd' dvd
  have hs : x.sqrt < 51 := Nat.sqrt_lt.mpr (by omega)
  have h' := (hc.of_dvd_left dvd).eq_one_of_dvd (Nat.dvd_factorial (by omega) (by omega))
  omega

private theorem table : ∀ i : Fin 75,
    ∃ p : Fin 108, 51 < p.val ∧ p.val.gcd (Nat.factorial 51) = 1 ∧
      (2204+4*i.val-p.val).gcd (Nat.factorial 51) = 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi ho
  obtain ⟨k,hk⟩ := ho
  let i : Fin 75 := ⟨k-550,by omega⟩
  have h := table i
  rw [show 2204+4*i.val = 2*n+2 by dsimp [i]; omega] at h
  obtain ⟨p,hp,ep,eq⟩ := h
  exact ⟨p.val,2*n+2-p.val,primeTest _ hp (by omega) ep,primeTest _ (by omega) (by omega) eq,by omega⟩
