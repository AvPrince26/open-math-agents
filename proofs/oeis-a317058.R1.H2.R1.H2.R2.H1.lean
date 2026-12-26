import OMAReductions.R_oeis_a317058_R1_H2_R1_H2_R2

-- Step oeis-a317058.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a317058.R1.H2.R1.H2.R2
-- Credit: @benfavre
-- H1 := ∀ m : ℕ, 2 ≤ m → ¬ m.Prime → Squarefree m → Even m →     ¬ (∀ p : ℕ, p.Prime → p ∣ m → (p - 1) ∣ (m - 1) ∧ p ∣ (m / p - 1))
-- Proof: m = 2k with k odd (squarefree) and k ≠ 1 (m not prime). The least prime factor q of k is odd,
-- so q - 1 is even, yet it would divide the odd number m - 1.

theorem OMA.solution : OMA.R_oeis_a317058_R1_H2_R1_H2_R2.H1 := by
  unfold OMA.R_oeis_a317058_R1_H2_R1_H2_R2.H1
  intro m hm hnp hsf he h
  obtain ⟨k, hk⟩ := he
  have hk2 : ¬ 2 ∣ k := by
    rintro ⟨j, rfl⟩
    have h4 : 2 * 2 ∣ m := ⟨j, by omega⟩
    have := hsf 2 h4
    simp at this
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hnp (by subst hk; norm_num)
  have hq : k.minFac.Prime := Nat.minFac_prime hk1
  have hqk : k.minFac ∣ k := Nat.minFac_dvd k
  have hqm : k.minFac ∣ m := hk ▸ dvd_add hqk hqk
  have hq2 : k.minFac ≠ 2 := fun h2 => hk2 (h2 ▸ hqk)
  obtain ⟨r, hr⟩ := hq.eq_two_or_odd'.resolve_left hq2
  obtain ⟨c, hc⟩ := (h _ hq hqm).1
  rw [hr] at hc
  have : m - 1 = 2 * (r * c) := by
    rw [hc]; rw [show 2 * r + 1 - 1 = 2 * r by omega]; ring
  omega
