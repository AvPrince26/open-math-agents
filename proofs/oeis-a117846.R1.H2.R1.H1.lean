import OMAReductions.R_oeis_a117846_R1_H2_R1

/-!
# Logarithmic carry budget bound for A117846 (`H1`)

Between consecutive carries `u` doubles at each step while remaining positive
and bounded above by the time index `k`, so any carry-free run starting at `a`
satisfies `2 ^ (k - a) ≤ u k ≤ k`, hence `k - a ≤ Nat.log 2 k`. Tracking the
start `a` of the current carry-free run yields
`k ≤ m + (w k + 1) * (Nat.log 2 k + 1)` by induction on `k - m`.
-/

private lemma run_inv (m : ℕ) (u w : ℕ → ℕ)
    (hu : ∀ k ≥ m, 0 < u k ∧ u k ≤ k)
    (hstep : ∀ k ≥ m, (u (k + 1) = 2 * u k ∧ w k = w (k + 1)) ∨ w k < w (k + 1)) :
    ∀ t : ℕ, ∃ a : ℕ, m ≤ a ∧ a ≤ m + t ∧
      u (m + t) = 2 ^ (m + t - a) * u a ∧
      a ≤ m + w (m + t) * (Nat.log 2 (m + t) + 1) ∧
      m + t - a ≤ Nat.log 2 (m + t)
  | 0 => ⟨m, le_rfl, le_rfl, by simp, Nat.le_add_right _ _, by simp⟩
  | t + 1 => by
    obtain ⟨a, hma, hak, hpow, ha_le, hlen⟩ := run_inv m u w hu hstep t
    have hmt : m ≤ m + t := Nat.le_add_right m t
    have heq : m + (t + 1) = m + t + 1 := by omega
    rw [heq]
    have hlog_mono : Nat.log 2 (m + t) ≤ Nat.log 2 (m + t + 1) :=
      Nat.log_mono_right (by omega)
    rcases hstep (m + t) hmt with ⟨h2, hw⟩ | hlt
    · have hsub : m + t + 1 - a = (m + t - a) + 1 := by omega
      have hpow' : u (m + t + 1) = 2 ^ (m + t + 1 - a) * u a := by
        rw [h2, hpow, hsub, pow_succ]
        ring
      refine ⟨a, hma, by omega, hpow', ?_, ?_⟩
      · rw [← hw]
        exact le_trans ha_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) m)
      · have hpos_ua : 1 ≤ u a := (hu a hma).1
        have hpow_le : 2 ^ (m + t + 1 - a) ≤ m + t + 1 := by
          calc 2 ^ (m + t + 1 - a)
              ≤ 2 ^ (m + t + 1 - a) * u a := Nat.le_mul_of_pos_right _ hpos_ua
            _ = u (m + t + 1) := hpow'.symm
            _ ≤ m + t + 1 := (hu (m + t + 1) (by omega)).2
        exact Nat.le_log_of_pow_le (by omega) hpow_le
    · refine ⟨m + t + 1, by omega, le_rfl, by simp, ?_, by simp⟩
      have hmt_le : m + t ≤ m + w (m + t) * (Nat.log 2 (m + t) + 1) + Nat.log 2 (m + t) := by
        omega
      have hsucc : m + t + 1 ≤ m + (w (m + t) + 1) * (Nat.log 2 (m + t) + 1) := by
        rw [Nat.add_mul, one_mul]
        omega
      exact le_trans hsucc (Nat.add_le_add_left
        (Nat.mul_le_mul hlt (Nat.add_le_add_right hlog_mono 1)) m)

theorem OMA.solution : OMA.R_oeis_a117846_R1_H2_R1.H1 := by
  intro m u w hu hstep k hk
  have hkt : m + (k - m) = k := by omega
  obtain ⟨a, _, hak, _, ha_le, hlen⟩ := run_inv m u w hu hstep (k - m)
  rw [hkt] at hak ha_le hlen
  rw [Nat.add_mul, one_mul]
  omega
