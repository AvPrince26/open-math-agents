import OMAReductions.R_Erdos483_erdos_483_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos483_erdos_483_R2_H1_R1.H1 := by
  intro k N hk hN hnf
  haveI : NeZero (3 * N + 1) := ⟨by omega⟩
  unfold Erdos483.Forces at hnf
  push_neg at hnf
  obtain ⟨χ, hχ⟩ := hnf
  let c : ZMod (3 * N + 1) → Fin (k + 1) := fun x =>
    if h1 : 1 ≤ x.val ∧ x.val ≤ N then
      (χ ⟨x.val - 1, by omega⟩).castSucc
    else if h2 : 2 * N + 1 ≤ x.val ∧ x.val ≤ 3 * N then
      (χ ⟨3 * N - x.val, by omega⟩).castSucc
    else
      Fin.last k
  have hneg_val : ∀ x : ZMod (3 * N + 1), x ≠ 0 → (-x).val = 3 * N + 1 - x.val := by
    intro x hx
    have hxv : 0 < x.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero x).mp hx)
    have hnxv : 0 < (-x).val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero (-x)).mp (neg_ne_zero.mpr hx))
    have hlt1 : x.val < 3 * N + 1 := ZMod.val_lt x
    have hlt2 : (-x).val < 3 * N + 1 := ZMod.val_lt (-x)
    have hadd : (x.val + (-x).val) % (3 * N + 1) = 0 := by
      rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
    have hsum_pos : 0 < x.val + (-x).val := by omega
    have hge : 3 * N + 1 ≤ x.val + (-x).val := Nat.le_of_dvd hsum_pos (Nat.dvd_of_mod_eq_zero hadd)
    have hsub := Nat.mod_eq_sub_mod hge
    rw [hadd, Nat.mod_eq_of_lt (by omega)] at hsub
    omega
  have hsym : ∀ x : ZMod (3 * N + 1), c (-x) = c x := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [c]
    · have hnv := hneg_val x hx
      have hxv0 : x.val ≠ 0 := mt (ZMod.val_eq_zero x).mp hx
      have hlt : x.val < 3 * N + 1 := ZMod.val_lt x
      by_cases h1 : 1 ≤ x.val ∧ x.val ≤ N
      · have hn1 : ¬ (1 ≤ (-x).val ∧ (-x).val ≤ N) := by omega
        have hn2 : 2 * N + 1 ≤ (-x).val ∧ (-x).val ≤ 3 * N := by omega
        simp only [c, dif_pos h1, dif_neg hn1, dif_pos hn2]
        apply congrArg Fin.castSucc
        apply congrArg χ
        ext
        dsimp
        omega
      · by_cases h2 : 2 * N + 1 ≤ x.val ∧ x.val ≤ 3 * N
        · have hn1 : 1 ≤ (-x).val ∧ (-x).val ≤ N := by omega
          simp only [c, dif_neg h1, dif_pos h2, dif_pos hn1]
          apply congrArg Fin.castSucc
          apply congrArg χ
          ext
          dsimp
          omega
        · have hn1 : ¬ (1 ≤ (-x).val ∧ (-x).val ≤ N) := by omega
          have hn2 : ¬ (2 * N + 1 ≤ (-x).val ∧ (-x).val ≤ 3 * N) := by omega
          simp only [c, dif_neg h1, dif_neg h2, dif_neg hn1, dif_neg hn2]
  have hno : ∀ (a b d : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ N) (hb1 : 1 ≤ b) (hb2 : b ≤ N)
      (hd1 : 1 ≤ d) (hd2 : d ≤ N), a + b = d →
      χ ⟨a - 1, by omega⟩ = χ ⟨b - 1, by omega⟩ →
      χ ⟨b - 1, by omega⟩ = χ ⟨d - 1, by omega⟩ → False := by
    intro a b d ha1 ha2 hb1 hb2 hd1 hd2 hab h1 h2
    exact hχ ⟨⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩, ⟨d - 1, by omega⟩, by dsimp; omega, h1, h2⟩
  have hfree_LR : ∀ x y : ZMod (3 * N + 1),
      (1 ≤ x.val ∧ x.val ≤ N) → (2 * N + 1 ≤ y.val ∧ y.val ≤ 3 * N) →
      x + y ≠ 0 → c x = c y → c y = c (x + y) → False := by
    intro x y hx hy hxy hcxy hcyz
    have hxy0 : (x + y).val ≠ 0 := mt (ZMod.val_eq_zero (x + y)).mp hxy
    have hadd : (x + y).val = (x.val + y.val) % (3 * N + 1) := ZMod.val_add x y
    have hy1 : ¬ (1 ≤ y.val ∧ y.val ≤ N) := by omega
    simp only [c, dif_pos hx, dif_neg hy1, dif_pos hy] at hcxy
    have hχxy : χ ⟨x.val - 1, by omega⟩ = χ ⟨3 * N - y.val, by omega⟩ :=
      Fin.castSucc_injective k hcxy
    have hne_sum : x.val + y.val ≠ 3 * N + 1 := by
      intro heq
      rw [heq, Nat.mod_self] at hadd
      exact hxy0 hadd
    have hlt_a_b : x.val < 3 * N + 1 - y.val ∨ 3 * N + 1 - y.val < x.val := by omega
    rcases hlt_a_b with hlt | hgt
    · have hsum_v : (x + y).val = x.val + y.val := by
        rw [hadd]
        exact Nat.mod_eq_of_lt (by omega)
      have hz1 : ¬ (1 ≤ (x + y).val ∧ (x + y).val ≤ N) := by omega
      have hz2 : 2 * N + 1 ≤ (x + y).val ∧ (x + y).val ≤ 3 * N := by omega
      simp only [c, dif_neg hy1, dif_pos hy, dif_neg hz1, dif_pos hz2] at hcyz
      have hχyz : χ ⟨3 * N - y.val, by omega⟩ = χ ⟨3 * N - (x + y).val, by omega⟩ :=
        Fin.castSucc_injective k hcyz
      have h1 : χ ⟨3 * N + 1 - (x + y).val - 1, by omega⟩ = χ ⟨x.val - 1, by omega⟩ := by
        have : (⟨3 * N + 1 - (x + y).val - 1, by omega⟩ : Fin N) = ⟨3 * N - (x + y).val, by omega⟩ := by
          ext; dsimp; omega
        rw [this, ← hχyz, ← hχxy]
      have h2 : χ ⟨x.val - 1, by omega⟩ = χ ⟨3 * N + 1 - y.val - 1, by omega⟩ := by
        have : (⟨3 * N + 1 - y.val - 1, by omega⟩ : Fin N) = ⟨3 * N - y.val, by omega⟩ := by
          ext; dsimp; omega
        rw [this, hχxy]
      exact hno (3 * N + 1 - (x + y).val) x.val (3 * N + 1 - y.val)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2
    · have hsum_v : (x + y).val = x.val + y.val - (3 * N + 1) := by
        rw [hadd]
        have hge : 3 * N + 1 ≤ x.val + y.val := by omega
        have hlt2 : x.val + y.val - (3 * N + 1) < 3 * N + 1 := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      have hz1 : 1 ≤ (x + y).val ∧ (x + y).val ≤ N := by omega
      simp only [c, dif_neg hy1, dif_pos hy, dif_pos hz1] at hcyz
      have hχyz : χ ⟨3 * N - y.val, by omega⟩ = χ ⟨(x + y).val - 1, by omega⟩ :=
        Fin.castSucc_injective k hcyz
      have h1 : χ ⟨(x + y).val - 1, by omega⟩ = χ ⟨3 * N + 1 - y.val - 1, by omega⟩ := by
        have : (⟨3 * N + 1 - y.val - 1, by omega⟩ : Fin N) = ⟨3 * N - y.val, by omega⟩ := by
          ext; dsimp; omega
        rw [this, hχyz]
      have h2 : χ ⟨3 * N + 1 - y.val - 1, by omega⟩ = χ ⟨x.val - 1, by omega⟩ := by
        have : (⟨3 * N + 1 - y.val - 1, by omega⟩ : Fin N) = ⟨3 * N - y.val, by omega⟩ := by
          ext; dsimp; omega
        rw [this, hχxy]
      exact hno (x + y).val (3 * N + 1 - y.val) x.val
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2
  refine ⟨c, hsym, fun x y hx hy hxy hcxy hcyz => ?_⟩
  have hxv0 : x.val ≠ 0 := mt (ZMod.val_eq_zero x).mp hx
  have hyv0 : y.val ≠ 0 := mt (ZMod.val_eq_zero y).mp hy
  have hzv0 : (x + y).val ≠ 0 := mt (ZMod.val_eq_zero (x + y)).mp hxy
  have hxlt : x.val < 3 * N + 1 := ZMod.val_lt x
  have hylt : y.val < 3 * N + 1 := ZMod.val_lt y
  have hzlt : (x + y).val < 3 * N + 1 := ZMod.val_lt (x + y)
  have hadd : (x + y).val = (x.val + y.val) % (3 * N + 1) := ZMod.val_add x y
  by_cases hx1 : 1 ≤ x.val ∧ x.val ≤ N
  · by_cases hy1 : 1 ≤ y.val ∧ y.val ≤ N
    · have hsum_v : (x + y).val = x.val + y.val := by
        rw [hadd]; exact Nat.mod_eq_of_lt (by omega)
      simp only [c, dif_pos hx1, dif_pos hy1] at hcxy
      have hχxy : χ ⟨x.val - 1, by omega⟩ = χ ⟨y.val - 1, by omega⟩ :=
        Fin.castSucc_injective k hcxy
      by_cases hz1 : 1 ≤ (x + y).val ∧ (x + y).val ≤ N
      · simp only [c, dif_pos hy1, dif_pos hz1] at hcyz
        have hχyz : χ ⟨y.val - 1, by omega⟩ = χ ⟨(x + y).val - 1, by omega⟩ :=
          Fin.castSucc_injective k hcyz
        exact hno x.val y.val (x + y).val
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hχxy hχyz
      · have hz2 : ¬ (2 * N + 1 ≤ (x + y).val ∧ (x + y).val ≤ 3 * N) := by omega
        simp only [c, dif_pos hy1, dif_neg hz1, dif_neg hz2] at hcyz
        exact Fin.castSucc_ne_last _ hcyz
    · by_cases hy2 : 2 * N + 1 ≤ y.val ∧ y.val ≤ 3 * N
      · exact hfree_LR x y hx1 hy2 hxy hcxy hcyz
      · simp only [c, dif_pos hx1, dif_neg hy1, dif_neg hy2] at hcxy
        exact Fin.castSucc_ne_last _ hcxy
  · by_cases hx2 : 2 * N + 1 ≤ x.val ∧ x.val ≤ 3 * N
    · by_cases hy1 : 1 ≤ y.val ∧ y.val ≤ N
      · rw [add_comm x y] at hxy hcyz
        exact hfree_LR y x hy1 hx2 hxy hcxy.symm (hcxy.trans hcyz)
      · by_cases hy2 : 2 * N + 1 ≤ y.val ∧ y.val ≤ 3 * N
        · have hge : 3 * N + 1 ≤ x.val + y.val := by omega
          have hsum_v : (x + y).val = x.val + y.val - (3 * N + 1) := by
            rw [hadd, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          simp only [c, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_pos hy2] at hcxy
          have hχxy : χ ⟨3 * N - x.val, by omega⟩ = χ ⟨3 * N - y.val, by omega⟩ :=
            Fin.castSucc_injective k hcxy
          have hz1 : ¬ (1 ≤ (x + y).val ∧ (x + y).val ≤ N) := by omega
          by_cases hz2 : 2 * N + 1 ≤ (x + y).val ∧ (x + y).val ≤ 3 * N
          · simp only [c, dif_neg hy1, dif_pos hy2, dif_neg hz1, dif_pos hz2] at hcyz
            have hχyz : χ ⟨3 * N - y.val, by omega⟩ = χ ⟨3 * N - (x + y).val, by omega⟩ :=
              Fin.castSucc_injective k hcyz
            have h1 : χ ⟨3 * N + 1 - x.val - 1, by omega⟩ = χ ⟨3 * N + 1 - y.val - 1, by omega⟩ := by
              have e1 : (⟨3 * N + 1 - x.val - 1, by omega⟩ : Fin N) = ⟨3 * N - x.val, by omega⟩ := by ext; dsimp; omega
              have e2 : (⟨3 * N + 1 - y.val - 1, by omega⟩ : Fin N) = ⟨3 * N - y.val, by omega⟩ := by ext; dsimp; omega
              rw [e1, e2, hχxy]
            have h2 : χ ⟨3 * N + 1 - y.val - 1, by omega⟩ = χ ⟨3 * N + 1 - (x + y).val - 1, by omega⟩ := by
              have e1 : (⟨3 * N + 1 - y.val - 1, by omega⟩ : Fin N) = ⟨3 * N - y.val, by omega⟩ := by ext; dsimp; omega
              have e2 : (⟨3 * N + 1 - (x + y).val - 1, by omega⟩ : Fin N) = ⟨3 * N - (x + y).val, by omega⟩ := by ext; dsimp; omega
              rw [e1, e2, hχyz]
            exact hno (3 * N + 1 - x.val) (3 * N + 1 - y.val) (3 * N + 1 - (x + y).val)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2
          · simp only [c, dif_neg hy1, dif_pos hy2, dif_neg hz1, dif_neg hz2] at hcyz
            exact Fin.castSucc_ne_last _ hcyz
        · simp only [c, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_neg hy2] at hcxy
          exact Fin.castSucc_ne_last _ hcxy
    · by_cases hy1 : 1 ≤ y.val ∧ y.val ≤ N
      · simp only [c, dif_neg hx1, dif_neg hx2, dif_pos hy1] at hcxy
        exact Fin.castSucc_ne_last _ hcxy.symm
      · by_cases hy2 : 2 * N + 1 ≤ y.val ∧ y.val ≤ 3 * N
        · simp only [c, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_pos hy2] at hcxy
          exact Fin.castSucc_ne_last _ hcxy.symm
        · by_cases hsum_lt : x.val + y.val < 3 * N + 1
          · have hsum_v : (x + y).val = x.val + y.val := by
              rw [hadd]; exact Nat.mod_eq_of_lt hsum_lt
            have hz1 : ¬ (1 ≤ (x + y).val ∧ (x + y).val ≤ N) := by omega
            have hz2 : 2 * N + 1 ≤ (x + y).val ∧ (x + y).val ≤ 3 * N := by omega
            simp only [c, dif_neg hy1, dif_neg hy2, dif_neg hz1, dif_pos hz2] at hcyz
            exact Fin.castSucc_ne_last _ hcyz.symm
          · have hge : 3 * N + 1 ≤ x.val + y.val := by omega
            have hsum_v : (x + y).val = x.val + y.val - (3 * N + 1) := by
              rw [hadd, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
            have hz1 : 1 ≤ (x + y).val ∧ (x + y).val ≤ N := by omega
            simp only [c, dif_neg hy1, dif_neg hy2, dif_pos hz1] at hcyz
            exact Fin.castSucc_ne_last _ hcyz.symm
