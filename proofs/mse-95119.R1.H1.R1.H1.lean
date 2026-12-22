import OMAReductions.R_mse_95119_R1_H1_R1


theorem OMA.solution : OMA.R_mse_95119_R1_H1_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro hp
    have hdvd : 17 ∣ 36 ^ 2 ^ (2 * 1) + 1 := by norm_num
    rcases hp.eq_one_or_self_of_dvd 17 hdvd with h | h <;> norm_num at h
  · intro k hk
    have hpow : 2 ≤ 2 ^ (2 * k) := by
      have h1 : 1 ≤ 2 * k := by omega
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) h1
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hpow
    have hdvd : 72 ∣ 36 ^ 2 ^ (2 * k) := by
      rw [hm, pow_add]
      exact dvd_mul_of_dvd_left (by norm_num : 72 ∣ 36 ^ 2) (36 ^ m)
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]
    omega

