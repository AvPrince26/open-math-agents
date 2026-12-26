import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R2_H3_R1

-- Step OeisA253187.conjecture_1.R2.H1.R2.H3.R1.H1: hypothesis H1 of reduction OeisA253187.conjecture_1.R2.H1.R2.H3.R1
-- Credit: @MattGaiser
-- H1 := ∀ d : ℕ, d ≤ 300 → Squarefree d → d % 24 = 7 → d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →     (∃ a b c : ℕ, a % 6 = b % 6 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d) →     ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

theorem OMA.solution : OMA.R_OeisA253187_conjecture_1_R2_H1_R2_H3_R1.H1 := by
  intro d hd hs h hm _
  have hd' : d = 7 ∨ d = 31 ∨ d = 55 ∨ d = 79 ∨ d = 103 ∨ d = 127 ∨
      d = 151 ∨ d = 175 ∨ d = 199 ∨ d = 223 ∨ d = 247 ∨ d = 271 ∨ d = 295 := by omega
  rcases hd' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (hm (by simp)).elim
  · exact (hm (by simp)).elim
  · exact ⟨5, 1, 1, by decide, by decide, by decide⟩
  · exact ⟨5, 1, 3, by decide, by decide, by decide⟩
  · exact (hm (by simp)).elim
  · exact ⟨5, 1, 5, by decide, by decide, by decide⟩
  · exact ⟨5, 7, 1, by decide, by decide, by decide⟩
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 5 (by decide) (by decide)).elim
  · exact ⟨5, 1, 7, by decide, by decide, by decide⟩
  · exact ⟨5, 7, 5, by decide, by decide, by decide⟩
  · exact ⟨11, 1, 1, by decide, by decide, by decide⟩
  · exact ⟨11, 1, 3, by decide, by decide, by decide⟩
  · exact ⟨5, 1, 9, by decide, by decide, by decide⟩
