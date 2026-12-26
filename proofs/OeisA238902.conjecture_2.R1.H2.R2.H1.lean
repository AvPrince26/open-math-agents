import OMAReductions.R_OeisA238902_conjecture_2_R1_H2_R2

open Finset

/-- An odd non-square has a residue with Jacobi symbol `-1`. -/
theorem a238902_exists_neg_one : ∀ n : ℕ, Odd n → ¬ IsSquare n → ∃ u : ℕ, jacobiSym (u : ℤ) n = -1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hodd hsq
  have hn1 : n ≠ 1 := by rintro rfl; exact hsq ⟨1, rfl⟩
  have hn0 : n ≠ 0 := by rintro rfl; exact hsq ⟨0, rfl⟩
  set p := n.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hn1
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hp2 : p ≠ 2 := by
    intro h; rw [h] at hpd; exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)
  have := Fact.mk hp
  obtain ⟨k, hk⟩ := hpd
  by_cases hpk : p ∣ k
  · obtain ⟨k', hk'⟩ := hpk
    have hn' : n = p ^ 2 * k' := by rw [hk, hk']; ring
    have hk'0 : k' ≠ 0 := by rintro rfl; simp at hn'; exact hn0 hn'
    have hlt : k' < n := by
      rw [hn']; have : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
      exact lt_mul_left (Nat.pos_of_ne_zero hk'0) this
    have hodd' : Odd k' := by
      rw [hn'] at hodd; exact (Nat.odd_mul.mp hodd).2
    have hsq' : ¬ IsSquare k' := by
      rintro ⟨r, hr⟩; exact hsq ⟨p * r, by rw [hn', hr]; ring⟩
    obtain ⟨u, hu⟩ := ih k' hlt hodd' hsq'
    by_cases hpk' : p ∣ k'
    · refine ⟨u, ?_⟩
      have hcop : Int.gcd (u : ℤ) p = 1 := by
        have h1 : Int.gcd (u : ℤ) k' = 1 := by
          by_contra hne
          have := jacobiSym.eq_zero_iff.mpr ⟨hk'0, hne⟩
          rw [this] at hu; norm_num at hu
        rw [Int.gcd_natCast_natCast] at h1 ⊢
        exact Nat.Coprime.coprime_dvd_right hpk' h1
      have : NeZero k' := ⟨hk'0⟩
      have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
      rw [hn', jacobiSym.mul_right, jacobiSym.pow_right, jacobiSym.sq_one hcop, one_mul, hu]
    · have hco : Nat.Coprime p k' := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpk'
      let c := Nat.chineseRemainder hco 1 u
      refine ⟨c.1, ?_⟩
      have h1 : jacobiSym (c.1 : ℤ) p = 1 := by
        rw [jacobiSym.mod_left' (b := p) (a₂ := 1)]
        · exact jacobiSym.one_left p
        · have := c.2.1; unfold Nat.ModEq at this; exact_mod_cast this
      have h2 : jacobiSym (c.1 : ℤ) k' = -1 := by
        rw [jacobiSym.mod_left' (b := k') (a₂ := u)]
        · exact hu
        · have := c.2.2; unfold Nat.ModEq at this; exact_mod_cast this
      have : NeZero k' := ⟨hk'0⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      rw [hn', jacobiSym.mul_right, jacobiSym.pow_right, h1, h2]; norm_num
  · have hco : Nat.Coprime p k := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpk
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hn0 hk
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
    have hc : legendreSym p (a.val : ℕ) = -1 := by
      rw [legendreSym.eq_neg_one_iff', ZMod.natCast_zmod_val]; exact ha
    let c := Nat.chineseRemainder hco a.val 1
    refine ⟨c.1, ?_⟩
    have h1 : jacobiSym (c.1 : ℤ) p = -1 := by
      rw [jacobiSym.mod_left' (b := p) (a₂ := (a.val : ℕ)), ← jacobiSym.legendreSym.to_jacobiSym]
      · exact hc
      · have := c.2.1; unfold Nat.ModEq at this; exact_mod_cast this
    have h2 : jacobiSym (c.1 : ℤ) k = 1 := by
      rw [jacobiSym.mod_left' (b := k) (a₂ := 1)]
      · exact jacobiSym.one_left k
      · have := c.2.2; unfold Nat.ModEq at this; exact_mod_cast this
    have : NeZero k := ⟨hk0⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [hk, jacobiSym.mul_right, h1, h2]; norm_num

theorem oma_leaf_OeisA238902_conjecture_2_R1_H2_R2_H1 : ∀ m M : ℕ, ¬ m.IsTriangular →
    2 * (∑ a ∈ Finset.range M, jacobiSym (a : ℤ) (8 * m + 1)) ≤
      (Nat.totient (8 * m + 1) : ℤ) := by
  intro m M htri
  set n := 8 * m + 1 with hndef
  have hn1 : 1 < n := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact absurd ⟨0, rfl⟩ htri
    · omega
  have : NeZero n := ⟨by omega⟩
  have hsq : ¬ IsSquare n := by
    rintro ⟨r, hr⟩
    have hro : r % 2 = 1 := by
      rcases Nat.even_or_odd r with ⟨s, hs⟩ | ⟨s, hs⟩
      · subst hs; exfalso; have : (s + s) * (s + s) = 4 * (s * s) := by ring
        omega
      · omega
    obtain ⟨s, rfl⟩ : ∃ s, r = 2 * s + 1 := ⟨r / 2, by omega⟩
    apply htri
    refine ⟨s, ?_⟩
    unfold Nat.triangular
    have h8 : 8 * m = 4 * (s * (s + 1)) := by
      have : (2 * s + 1) * (2 * s + 1) = 4 * (s * (s + 1)) + 1 := by ring
      omega
    have : s * (s + 1) = 2 * m := by omega
    omega
  obtain ⟨u, hu⟩ := a238902_exists_neg_one n (by rw [hndef]; exact ⟨4 * m, by ring⟩) hsq
  set f : ℕ → ℤ := fun a => jacobiSym (a : ℤ) n with hf
  have hper : ∀ a, f (n + a) = f a := by
    intro a; simp only [hf]
    apply jacobiSym.mod_left'; rw [Nat.cast_add]; simp
  have htri3 : ∀ a, f a = 0 ∨ f a = 1 ∨ f a = -1 := fun a => jacobiSym.trichotomy _ _
  -- the full period sums to zero
  set u0 := u % n with hu0
  have hu0j : jacobiSym (u0 : ℤ) n = -1 := by
    rw [← hu]; apply jacobiSym.mod_left'; rw [hu0, Int.natCast_mod, Int.emod_emod_of_dvd _ (dvd_refl _)]
  have hcop : Nat.Coprime u0 n := by
    have : Int.gcd (u0 : ℤ) n = 1 := by
      by_contra hne
      have := jacobiSym.eq_zero_iff.mpr ⟨by omega, hne⟩
      rw [this] at hu0j; norm_num at hu0j
    rwa [Int.gcd_natCast_natCast] at this
  obtain ⟨v0, -, hv0⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hn1
  have key : ∀ x y a, x * y % n = 1 → a < n → x * (y * a % n) % n = a := by
    intro x y a h ha
    have h1 : x * (y * a % n) ≡ x * y * a [MOD n] := by
      rw [mul_assoc]; exact (Nat.mod_modEq _ _).mul_left _
    have h2 : x * y * a ≡ 1 * a [MOD n] :=
      Nat.ModEq.mul_right _ (by unfold Nat.ModEq; rw [h, Nat.mod_eq_of_lt hn1])
    have h3 := h1.trans h2
    unfold Nat.ModEq at h3
    rw [h3, one_mul, Nat.mod_eq_of_lt ha]
  have hsum0 : ∑ a ∈ range n, f a = 0 := by
    have hb : ∑ a ∈ range n, f (u0 * a % n) = ∑ a ∈ range n, f a := by
      apply Finset.sum_nbij' (fun a => u0 * a % n) (fun a => v0 * a % n)
      · intro a _; exact mem_range.mpr (Nat.mod_lt _ (by omega))
      · intro a _; exact mem_range.mpr (Nat.mod_lt _ (by omega))
      · intro a ha
        exact key v0 u0 a (by rw [mul_comm]; exact hv0) (mem_range.mp ha)
      · intro a ha
        exact key u0 v0 a hv0 (mem_range.mp ha)
      · intro a _; rfl
    have hm : ∀ a, f (u0 * a % n) = - f a := by
      intro a; simp only [hf]
      rw [← jacobiSym.mod_left' (a₁ := ((u0 * a : ℕ) : ℤ)), Nat.cast_mul, jacobiSym.mul_left, hu0j]
      · ring
      · push_cast; simp
    simp only [hm, sum_neg_distrib] at hb
    linarith
  -- squares count the units
  have hsq_sum : ∑ a ∈ range n, (f a ^ 2 + f a) = (Nat.totient n : ℤ) := by
    rw [sum_add_distrib, hsum0, add_zero, Nat.totient, natCast_card_filter]
    refine sum_congr rfl fun a _ => ?_
    simp only [hf]
    by_cases h : n.Coprime a
    · rw [if_pos h]; apply jacobiSym.sq_one
      rw [Int.gcd_natCast_natCast]; exact h.symm
    · rw [if_neg h]
      have : jacobiSym (a : ℤ) n = 0 := by
        apply jacobiSym.eq_zero_iff.mpr; refine ⟨by omega, ?_⟩
        rw [Int.gcd_natCast_natCast]; exact fun h' => h (Nat.Coprime.symm h')
      rw [this]; norm_num
  have hterm : ∀ a, 2 * f a ≤ f a ^ 2 + f a := by
    intro a; rcases htri3 a with h | h | h <;> rw [h] <;> norm_num
  have hnn : ∀ a, 0 ≤ f a ^ 2 + f a := by
    intro a; rcases htri3 a with h | h | h <;> rw [h] <;> norm_num
  -- bound for every prefix
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  by_cases hM : M ≤ n
  · calc 2 * ∑ a ∈ range M, f a = ∑ a ∈ range M, 2 * f a := by rw [mul_sum]
      _ ≤ ∑ a ∈ range M, (f a ^ 2 + f a) := sum_le_sum fun a _ => hterm a
      _ ≤ ∑ a ∈ range n, (f a ^ 2 + f a) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hM) fun a _ _ => hnn a
      _ = _ := hsq_sum
  · obtain ⟨M', rfl⟩ : ∃ M', M = n + M' := ⟨M - n, by omega⟩
    have := ih M' (by omega)
    rw [sum_range_add, hsum0, zero_add]
    rw [Finset.sum_congr rfl (fun x _ => hper x)]
    exact this
theorem OMA.solution : OMA.R_OeisA238902_conjecture_2_R1_H2_R2.H1 := by
  unfold OMA.R_OeisA238902_conjecture_2_R1_H2_R2.H1
  exact oma_leaf_OeisA238902_conjecture_2_R1_H2_R2_H1
