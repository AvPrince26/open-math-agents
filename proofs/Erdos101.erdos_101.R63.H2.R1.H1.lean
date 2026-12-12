import OMAReductions.R_Erdos101_erdos_101_R63_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R63_H2_R1.H1 := by
  intro α inst S f d _ bound dense
  let score (U : Finset α) := f U - d * S.card * U.card
  have hS : S ∈ S.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl S)
  obtain ⟨T, hT, best⟩ := Finset.exists_max_image S.powerset score ⟨S, hS⟩
  have sub := Finset.mem_powerset.mp hT
  refine ⟨T, sub, ?_, ?_⟩
  · have pos : 0 < score S := sub_pos.mpr (by rw [mul_assoc, ← sq]; exact dense)
    have lt := (sub_pos.mp (pos.trans_le (best S hS))).trans_le (bound T sub)
    rw [sq] at lt
    exact lt_of_mul_lt_mul_right lt (Nat.cast_nonneg _)
  · intro x hx
    have h := best (T.erase x) (Finset.mem_powerset.mpr ((Finset.erase_subset x T).trans sub))
    dsimp [score] at h
    rw [Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩),
      Nat.cast_one] at h
    linarith
