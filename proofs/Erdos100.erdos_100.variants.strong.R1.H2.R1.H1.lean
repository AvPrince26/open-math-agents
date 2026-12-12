import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1.H1 := by
  classical
  intro n d hn nonneg _ sym sep bound
  let s := Finset.univ.image (fun p : Fin n × Fin n => d p.1 p.2)
  have mem (i j : Fin n) : d i j ∈ s :=
    Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩
  let o : Fin n := ⟨0, by omega⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_pos.mpr (show s.Nonempty from ⟨_, mem o o⟩)).ne'
  let e := s.orderIsoOfFin hk
  let c := fun i j => e.symm ⟨d i j, mem i j⟩
  let v := fun a => (e a).val
  have val (i j : Fin n) : v (c i j) = d i j :=
    congrArg Subtype.val (e.apply_symm_apply ⟨d i j, mem i j⟩)
  have onto (a : Fin (k+1)) : ∃ i j, c i j = a := by
    obtain ⟨⟨i,j⟩, _, h⟩ := Finset.mem_image.mp (e a).property
    exact ⟨i, j, e.injective (Subtype.ext ((val i j).trans h))⟩
  have realize (a : Fin (k+1)) : ∃ i j, v a = d i j := by
    obtain ⟨i,j,rfl⟩ := onto a
    exact ⟨i,j,val i j⟩
  let t := fun a => v a - (a.val : ℝ)
  have mono : Monotone t := by
    apply Fin.monotone_iff_le_succ.mpr
    intro a
    have lt : v a.castSucc < v a.succ := e.strictMono Fin.castSucc_lt_succ
    obtain ⟨i,j,h⟩ := realize a.castSucc
    obtain ⟨p,q,g⟩ := realize a.succ
    have gap := sep p q i j (by rw [← g, ← h]; exact lt.ne')
    rw [← g, ← h, abs_of_pos (sub_pos.mpr lt)] at gap
    simp only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    linarith
  have low (a : Fin (k+1)) : 0 ≤ t a := by
    apply le_trans _ (mono (Fin.zero_le a))
    obtain ⟨i,j,h⟩ := realize 0
    simpa [t, h] using nonneg i j
  have high : t (Fin.last k) < (n : ℝ) - ↑(k+1 : ℕ) := by
    obtain ⟨i,j,h⟩ := realize (Fin.last k)
    have b := bound i j
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at b
    simp only [t, h, Fin.val_last, Nat.cast_add, Nat.cast_one]
    linarith
  have size := sub_pos.mp (lt_of_le_of_lt (low _) high)
  refine ⟨k+1, c, t, by exact_mod_cast size, onto, ?_, mono,
    fun a => ⟨low a, lt_of_le_of_lt (mono (Fin.le_last a)) high⟩, ?_⟩
  · intro i j
    exact e.injective (Subtype.ext ((val i j).trans ((sym i j).trans (val j i).symm)))
  · intro i j
    unfold t
    rw [val]
    ring
