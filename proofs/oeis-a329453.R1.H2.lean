import OMAReductions.R_oeis_a329453_R1

-- Step oeis-a329453.R1.H2: hypothesis H2 of reduction oeis-a329453.R1
-- Credit: @xmx-114514
-- H2 := (∀ k : ℕ, ({v | ∃ f, Good f ∧ (∀ i < k, f i = (terms k).getD i 0) ∧ f k = v} : Set ℕ).Nonempty) →     Function.Injective a

open OMA.S_oeis_a329453

theorem OMA.solution : OMA.R_oeis_a329453_R1.H2 := by
  intro h
  have len (k : ℕ) : (terms k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [terms, ih]
  have stable (i k : ℕ) (lt : i < k) : (terms k).getD i 0 = a i := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases e : i = k
      · subst i
        rfl
      have hi : i < k := by omega
      rw [terms, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa [len] using hi)]
      exact ih hi
  have sep (i k : ℕ) (lt : i < k) : a i ≠ a k := by
    obtain ⟨f, hf, hp, hk⟩ := Nat.sInf_mem (h k)
    have last : a k = f k := by
      rw [a, terms, List.getD_eq_getElem?_getD, List.getElem?_append_right (len k).le,
        len, Nat.sub_self, ← hk]
      rfl
    intro e
    exact lt.ne (hf.1 ((hp i lt).trans ((stable i k lt).trans (e.trans last))))
  intro i k e
  rcases lt_trichotomy i k with lt | eq | gt
  · exact (sep i k lt e).elim
  · exact eq
  · exact (sep k i gt e.symm).elim
