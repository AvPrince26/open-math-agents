import OMAReductions.R_Lemoine_lemoine_conjecture_R1_H2_R1_H3_R1

private theorem primeOfCoprime (x : ℕ) (lo : 105 < x) (hi : x ≤ 11001)
    (h : x.gcd (Nat.factorial 105) = 1) : x.Prime := by
  have hc := Nat.coprime_iff_gcd_eq_one.mpr h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, ?_⟩
  intro d hd hd' dvd
  have hs : x.sqrt < 105 := Nat.sqrt_lt.mpr (by omega)
  have h' := (hc.of_dvd_left dvd).eq_one_of_dvd (Nat.dvd_factorial (by omega) (by omega))
  omega

private def hit (n : ℕ) : Prop :=
  ∃ q : Fin 152, 105 < q.val ∧ (q.val % 6 = 1 ∨ q.val % 6 = 5) ∧ q.val.gcd (Nat.factorial 105) = 1 ∧
    (n-2*q.val).gcd (Nat.factorial 105) = 1

private instance (n : ℕ) : Decidable (hit n) := by
  unfold hit
  infer_instance

private theorem table : ∀ i : Fin 167, hit (10005+6*i.val) := by
  decide +kernel

theorem OMA.solution : OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H3_R1.H1 := by
  intro n lo hi mod6 _ _ _ _ _ _ _
  let i : Fin 167 := ⟨(n-10005)/6, by omega⟩
  have h := table i
  rw [show 10005+6*i.val = n by dsimp [i]; omega] at h
  obtain ⟨q,hq,rq,primeQ,primeP⟩ := h
  exact ⟨n-2*q.val,q.val,primeOfCoprime _ (by omega) (by omega) primeP,
    primeOfCoprime _ hq (by omega) primeQ,by omega,by omega,by rcases rq with h|h <;> omega,by omega⟩
