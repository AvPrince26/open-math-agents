import OMAReductions.R_mo_121719_R1_H2_R1


theorem OMA.solution : OMA.R_mo_121719_R1_H2_R1.H1 := by
  rintro p n m hp ⟨G, grp, hcardG, hembed⟩
  letI : Group G := grp
  have hposG : 0 < p ^ m := Nat.pow_pos hp.pos
  have hfinG : Finite G := Nat.finite_of_card_ne_zero (by omega)
  haveI : NeZero (p ^ n) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
  have hcardH : Nat.card (Multiplicative (ZMod (p ^ n))) = p ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  obtain ⟨e, hinj⟩ := hembed (Multiplicative (ZMod (p ^ n))) hcardH
  have hcard_le : Nat.card (Multiplicative (ZMod (p ^ n))) ≤ Nat.card G :=
    Nat.card_le_card_of_injective e hinj
  rw [hcardH, hcardG] at hcard_le
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le
