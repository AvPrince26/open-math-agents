import OMAReductions.R_Erdos470_erdos_470_parts_ii_R2_H2_R3_H2_R1

/-!
# Separating proper powers in a short quotient window

Credit: @ihor-sokoliuk

The ratio of successive e-th powers, for e at least two, is too large
for two of them to fit in the window. This only uses the scale upper
bound on C. The exponent then gives an injection into a logarithmic interval.
-/

namespace QuotientRows

lemma separation {d C x y e : ℕ} (hd : 2 ≤ d) (hc : C ≤ 4 * d ^ 3)
    (he : 2 ≤ e) (hx : C < (d + 1) * x ^ e) (hy : d * y ^ e < C) :
    y ≤ x := by
  by_contra! hlt
  have top : y ^ e < (2 * d) ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    exact (hy.trans_le hc).trans_eq (by ring)
  have cap : x ≤ 2 * d := by
    by_contra! hh
    exact (Nat.not_le_of_gt top)
      ((Nat.pow_le_pow_left (show 2 * d ≤ y by omega) 2).trans
        (Nat.pow_le_pow_right (by omega) he))
  have square : (d + 1) * x ^ 2 ≤ d * y ^ 2 := by
    calc
      _ ≤ d * (x + 1) ^ 2 := by nlinarith [Nat.mul_le_mul_right x cap]
      _ ≤ _ := Nat.mul_le_mul_left d (Nat.pow_le_pow_left hlt _)
  obtain ⟨t, rfl⟩ : ∃ t, e = 2 + t := ⟨e - 2, by omega⟩
  rw [pow_add, ← mul_assoc] at hx hy
  exact (Nat.not_le_of_gt (hy.trans hx))
    (Nat.mul_le_mul square (Nat.pow_le_pow_left hlt.le _))

end QuotientRows

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R3_H2_R1.H2 := by
  intro d C U A hd hc ha
  have repr (q : ℕ) (hq : q ∈ A) : ∃ a e : ℕ, 2 ≤ a ∧ 2 ≤ e ∧ a ^ e = q :=
    (ha q hq).2.2.2
  choose! a e facts using repr
  have inject : Set.InjOn e (A : Set ℕ) := by
    intro q hq r hr eq
    obtain ⟨_, h2, hq'⟩ := facts q hq
    obtain ⟨_, _, hr'⟩ := facts r hr
    rw [← eq] at hr'
    have qlo := (ha q hq).1
    have qhi := (ha q hq).2.1
    have rlo := (ha r hr).1
    have rhi := (ha r hr).2.1
    rw [← hq'] at qlo qhi
    rw [← hr'] at rlo rhi
    have hab := QuotientRows.separation hd hc h2 qlo rhi
    have hba := QuotientRows.separation hd hc h2 rlo qhi
    rw [← hq', ← hr', le_antisymm hba hab]
  have maps : Set.MapsTo e (A : Set ℕ) (↑(Finset.Icc 2 (Nat.log 2 U)) : Set ℕ) := by
    intro q hq
    obtain ⟨ha', he, eq⟩ := facts q hq
    refine Finset.mem_Icc.mpr ⟨he, Nat.le_log_of_pow_le (by decide) ?_⟩
    exact (Nat.pow_le_pow_left ha' _).trans (eq.le.trans (ha q hq).2.2.1)
  have bound := Finset.card_le_card_of_injOn e maps inject
  rw [Nat.card_Icc] at bound
  omega

