import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1

-- Step OeisA259667.conjecture_1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA259667.conjecture_1.R1.H2.R1.H1.R1
-- Credit: @seionwon
-- H1 := ∀ k : ℕ, k ≤ 300 → (k % 18 = 5 ∨ k % 18 = 17) → OeisA259667.a (2 ^ k - 1) = 1 → k = 5

private def hasDigitTwo (N : ℕ) : ℕ → Bool
  | 0 => false
  | m + 1 => Nat.beq ((N / 3 ^ m) % 3) 2 || hasDigitTwo N m

private lemma hasDigitTwo_sound (N : ℕ) : ∀ m, hasDigitTwo N m = true → 2 ∈ Nat.digits 3 N
  | 0, h => by simp [hasDigitTwo] at h
  | m + 1, h => by
    simp only [hasDigitTwo, Bool.or_eq_true] at h
    rcases h with h | h
    · exact OMA.R_OeisA259667_conjecture_1_R1_H2_R1.two_mem_digits m N (Nat.eq_of_beq_eq_true h)
    · exact hasDigitTwo_sound N m h

private def checkRange : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if (Nat.beq (n % 18) 5 || Nat.beq (n % 18) 17) && !Nat.beq n 5 then
      hasDigitTwo (2 ^ n - 1) 10
    else true) && checkRange n

private lemma checkRange_sound :
    ∀ n, checkRange n = true →
      ∀ k, k < n → (k % 18 = 5 ∨ k % 18 = 17) → k ≠ 5 → 2 ∈ Nat.digits 3 (2 ^ k - 1)
  | 0, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk, hmod, hne => by
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact checkRange_sound n h.2 k hlt hmod hne
    · have hcond : ((Nat.beq (k % 18) 5 || Nat.beq (k % 18) 17) = true) ∧ ((!Nat.beq k 5) = true) := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq]
        refine ⟨hmod, ?_⟩
        cases hb : Nat.beq k 5 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) hne
      have hd : hasDigitTwo (2 ^ k - 1) 10 = true := by
        have h1 := h.1
        rw [if_pos hcond] at h1
        exact h1
      exact hasDigitTwo_sound (2 ^ k - 1) 10 hd

private lemma check301 : checkRange 301 = true := by decide +kernel

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1.H1 := by
  intro k hle hmod ha
  by_contra hne
  have hpos : 0 < k := by omega
  have hno := (OMA.R_OeisA259667_conjecture_1_R1_H2_R1.odd_and_no_two ha hpos).2
  exact hno (checkRange_sound 301 check301 k (by omega) hmod hne)
