import OMAReductions.R_Erdos1003_erdos_1003_R1

namespace OMA.R_Erdos1003_erdos_1003_R1_H2_R3

open scoped Nat

-- Each of 1, 2, 3 belongs to a different square class.
def H1 : Prop :=
  ∀ a b k : ℕ, 0 < a → a < 4 → 0 < b → b < 4 → a * b = k ^ 2 → a = b

-- Seek a square totient at a pronic number, with a large common divisor
-- of the two component totients.
def H2 : Prop :=
  ∀ N : ℕ, ∃ n d : ℕ, N ≤ n ∧ 1 ≤ n ∧ n + 1 < 4 * d ∧
    d ∣ φ n ∧ d ∣ φ (n + 1) ∧ IsSquare (φ (n * (n + 1)))

theorem main : H1 → H2 → OMA.R_Erdos1003_erdos_1003_R1.H2 := by
  intro rigid search N
  obtain ⟨n, d, hn, hp, hd, ⟨a, ha⟩, ⟨b, hb⟩, r, hr⟩ := search N
  have dp : 0 < d := by omega
  have small : ∀ m x : ℕ, 0 < m → m ≤ n + 1 → φ m = d * x → 0 < x ∧ x < 4 := by
    intro m x hm hmn hx
    have pos := Nat.totient_pos.mpr hm
    have bound := Nat.totient_le m
    rw [hx] at pos bound
    constructor
    · exact Nat.pos_of_mul_pos_left pos
    · apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
      rw [mul_comm d 4]
      omega
  obtain ⟨ap, al⟩ := small n a hp (by omega) ha
  obtain ⟨bp, bl⟩ := small (n + 1) b (by omega) le_rfl hb
  have cop : n.Coprime (n + 1) := by simp
  rw [Nat.totient_mul cop, ha, hb] at hr
  have eq : d ^ 2 * (a * b) = r ^ 2 := by
    rw [← sq r] at hr
    rw [← hr]
    ring
  have dr : d ∣ r := by
    rw [← Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)]
    exact ⟨a * b, eq.symm⟩
  obtain ⟨k, rfl⟩ := dr
  rw [mul_pow] at eq
  have ab := rigid a b k ap al bp bl (Nat.eq_of_mul_eq_mul_left (by positivity) eq)
  refine ⟨n, hn, hp, ?_⟩
  rw [← Nat.totient_mul_prod_primeFactors, ← Nat.totient_mul_prod_primeFactors,
    ha, hb, ab]
  ring

end OMA.R_Erdos1003_erdos_1003_R1_H2_R3
