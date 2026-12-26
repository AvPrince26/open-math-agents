import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Step: a prime p passes trial division up to sqrt p, because a divisor d with 2 ≤ d ≤ sqrt p < p
-- would have to equal p. The map tc rotates each block 7a, ..., 7a + 6 below 7 k and fixes the
-- rest, so tc^[j] i = i - i % 7 + (i % 7 + j) % 7 for i < 7 k (induction on j). Taking j = 7 and
-- j = 3 gives the two identities.

namespace OMA.Mo198749Tc

def T (k i : ℕ) : ℕ := if i < 7 * k then (if i % 7 = 6 then i - 6 else i + 1) else i

theorem T_lo (k i : ℕ) (h : i < 7 * k) : T k i = i - i % 7 + (i % 7 + 1) % 7 := by
  unfold T
  split_ifs <;> omega

theorem T_hi (k i : ℕ) (h : ¬ i < 7 * k) : T k i = i := by
  unfold T
  rw [if_neg h]

theorem iter_lo (k i : ℕ) (h : i < 7 * k) : ∀ j, (T k)^[j] i = i - i % 7 + (i % 7 + j) % 7 := by
  intro j
  induction j with
  | zero => simp; omega
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, T_lo k _ (by omega)]
    omega

theorem iter_hi (k i : ℕ) (h : ¬ i < 7 * k) : ∀ j, (T k)^[j] i = i := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, T_hi k i h]

theorem prime_part : ∀ p : ℕ, Nat.Prime p →
    (decide (2 ≤ p) &&
      (List.range (Nat.sqrt p + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))) = true := by
  intro p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  by_cases h2 : d < 2
  · exact Or.inl h2
  · right
    intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
    · omega
    · have hs : Nat.sqrt p < p := Nat.sqrt_lt_self hp.one_lt
      omega

theorem main1 : (∀ p : ℕ, Nat.Prime p →
    (decide (2 ≤ p) &&
      (List.range (Nat.sqrt p + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))) = true) ∧
  (∀ (n k : ℕ), 7 * k ≤ n →
    let tc : ℕ → ℕ := fun i => if i < 7 * k then (if i % 7 = 6 then i - 6 else i + 1) else i
    let tc3 : ℕ → ℕ := fun i => if i < 7 * k then i - i % 7 + (i % 7 + 3) % 7 else i
    ∀ i < n, tc i < n ∧ tc^[7] i = i ∧ tc (tc (tc i)) = tc3 i) := by
  refine ⟨prime_part, ?_⟩
  intro n k hkn tc tc3 i hi
  have htc : tc = T k := rfl
  rw [htc]
  by_cases h : i < 7 * k
  · have h1 := iter_lo k i h 1
    have h3 := iter_lo k i h 3
    have h7 := iter_lo k i h 7
    simp only [Function.iterate_one] at h1
    refine ⟨by omega, by rw [h7]; omega, ?_⟩
    show (T k)^[3] i = tc3 i
    rw [h3]
    simp only [tc3, if_pos h]
  · refine ⟨by rw [T_hi k i h]; exact hi, iter_hi k i h 7, ?_⟩
    show (T k)^[3] i = tc3 i
    rw [iter_hi k i h 3]
    simp only [tc3, if_neg h]

end OMA.Mo198749Tc

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := OMA.Mo198749Tc.main1
