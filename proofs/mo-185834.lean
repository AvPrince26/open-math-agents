import OMAStatements.S_mo_185834
theorem OMA.solution : type_of% @OMA.S_mo_185834.main := by
  intro A _ 𝒜 _ hcomm n β hn hβ hu a
  have h := hcomm n n β β hβ hβ
  have hodd : Odd (n * n).natAbs := Int.natAbs_odd.mpr (hn.mul hn)
  rw [hodd.neg_one_pow, neg_one_zsmul] at h
  obtain ⟨u, rfl⟩ := hu
  have h2 : (2 : A) * ((u * u : Aˣ) : A) = 0 := by
    rw [Units.val_mul, two_mul]
    nth_rewrite 1 [h]
    rw [neg_add_cancel]
  have h3 : (2 : A) = 0 := (Units.mul_left_eq_zero (u * u)).mp h2
  rw [nsmul_eq_mul, Nat.cast_ofNat, h3, zero_mul]
