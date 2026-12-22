import OMAReductions.R_mo_142292_R1_H2_R1


private lemma fermat_gt_one {k : ℕ} : 1 < Nat.fermatNumber k := by
  unfold Nat.fermatNumber
  have : 0 < 2 ^ (2 ^ k) := Nat.pow_pos (by norm_num)
  omega

private lemma prime_dvd_fermat_mod {k p : ℕ} (_hk : 1 ≤ k) (hp : p.Prime)
    (hdvd : p ∣ Nat.fermatNumber k) : p ≡ 1 [MOD 2 ^ (k + 1)] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    unfold Nat.fermatNumber at hdvd
    have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
    have h2_dvd : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2_dvd).mp hdvd
    omega
  have hcast0 : ((Nat.fermatNumber k : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (Nat.fermatNumber k) p).mpr hdvd
  unfold Nat.fermatNumber at hcast0
  push_cast at hcast0
  have hpow_neg1 : (2 : ZMod p) ^ (2 ^ k) = -1 := eq_neg_of_add_eq_zero_left hcast0
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h1 | h2
    · exact hp.ne_one h1
    · exact hp_ne2 h2
  let u : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2_ne0
  have hu_half : (u ^ (2 ^ k) : (ZMod p)ˣ) ≠ 1 := by
    intro hu1
    have hval : ((u ^ (2 ^ k) : (ZMod p)ˣ) : ZMod p) = 1 := congrArg Units.val hu1
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, u] at hval
    rw [hpow_neg1] at hval
    have h2_eq0 : (2 : ZMod p) = 0 := by linear_combination -hval
    exact h2_ne0 h2_eq0
  have hu_full : (u ^ (2 ^ (k + 1)) : (ZMod p)ˣ) = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, u]
    rw [pow_succ, pow_mul, hpow_neg1]
    norm_num
  have hdvd_ord : orderOf u ∣ 2 ^ (k + 1) := orderOf_dvd_of_pow_eq_one hu_full
  obtain ⟨j, hj_le, hord_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_ord
  have hj_eq : j = k + 1 := by
    by_contra hj_ne
    have hj_le_k : j ≤ k := by omega
    have hdvd_k : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 hj_le_k
    rw [← hord_eq] at hdvd_k
    exact hu_half (orderOf_dvd_iff_pow_eq_one.mp hdvd_k)
  rw [hj_eq] at hord_eq
  have hord_dvd_card : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [hord_eq, ZMod.card_units p] at hord_dvd_card
  have hp_ge2 : 2 ≤ p := hp.two_le
  rw [Nat.ModEq]
  obtain ⟨q, hq⟩ := hord_dvd_card
  have hp_eq : p = 2 ^ (k + 1) * q + 1 := by omega
  have h1_lt : 1 < 2 ^ (k + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [hp_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt h1_lt]

theorem OMA.solution : OMA.R_mo_142292_R1_H2_R1.H1 := by
  intro k hk htest
  by_contra hnotp
  have hne1 : Nat.fermatNumber k ≠ 1 := Nat.ne_of_gt fermat_gt_one
  let p := (Nat.fermatNumber k).minFac
  have hp : p.Prime := Nat.minFac_prime hne1
  have hdvd : p ∣ Nat.fermatNumber k := Nat.minFac_dvd _
  have hsq : p * p ≤ Nat.fermatNumber k := by
    have h := Nat.minFac_sq_le_self (Nat.zero_lt_of_lt fermat_gt_one) hnotp
    simpa [sq, p] using h
  exact htest p hp hsq (prime_dvd_fermat_mod hk hp hdvd) hdvd
