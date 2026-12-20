import OMAReductions.R_oeis_a365642_R1

-- Credit: @AvPrince26

open OMA.S_oeis_a365642

namespace RadicalHistory

/-- All positive powers of the last sum have exactly the required prime support.
Choosing a sufficiently large exponent puts the candidate beyond the entire list. -/
private theorem extend (l : List ℕ) (hl : 2 ≤ l.length)
    (pos : ∀ t ∈ l, 0 < t) :
    ∃ z, step l = z :: l ∧ 0 < z ∧ z ∉ l := by
  match l with
  | [] => simp at hl
  | [x] => simp at hl
  | x :: y :: xs =>
    let L := x :: y :: xs
    let C := {k : ℕ | 0 < k ∧ k.primeFactors ⊆ (x + y).primeFactors ∧ k ∉ L}
    have hx := pos x (by simp)
    have hy := pos y (by simp)
    have big : L.sum < (x + y) ^ (L.sum + 1) :=
      lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (by omega))
    have ne : C.Nonempty := by
      refine ⟨(x + y) ^ (L.sum + 1), Nat.lt_of_le_of_lt (Nat.zero_le _) big, ?_, ?_⟩
      · rw [Nat.primeFactors_pow_succ]
      · intro h
        exact (not_le_of_gt big) (List.le_sum_of_mem h)
    have hz : sInf C ∈ C := Nat.sInf_mem ne
    exact ⟨sInf C, rfl, hz.1, hz.2.2⟩

private theorem history (n : ℕ) :
    (lst n).length = n + 2 ∧ (∀ t ∈ lst n, 0 < t) ∧ (lst n).Nodup := by
  induction n with
  | zero => simp [lst]
  | succ n ih =>
    obtain ⟨z, he, hz, fresh⟩ := extend (lst n) (by omega) ih.2.1
    rw [lst, he]
    refine ⟨by rw [List.length_cons, ih.1], ?_, List.nodup_cons.mpr ⟨fresh, ih.2.2⟩⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h
    · exact hz
    · exact ih.2.1 t h

/-- Reversing makes each update append exactly one new entry. -/
private theorem stable (i n : ℕ) (hi : i ≤ n) :
    (lst n).reverse.getD (i - 1) 0 = a i := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨len, pos, _⟩ := history n
    obtain ⟨z, he, _⟩ := extend (lst n) (by omega) pos
    rw [lst, he, List.reverse_cons, List.getD_append, ih]
    rw [List.length_reverse, len]
    omega

end RadicalHistory

theorem OMA.solution : OMA.R_oeis_a365642_R1.H2 := by
  intro i hi j hj eq
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  let n := i + j
  obtain ⟨len, _, nd⟩ := RadicalHistory.history n
  have li : i - 1 < (lst n).reverse.length := by rw [List.length_reverse, len]; omega
  have lj : j - 1 < (lst n).reverse.length := by rw [List.length_reverse, len]; omega
  rw [← RadicalHistory.stable i n (by omega), ← RadicalHistory.stable j n (by omega),
    List.getD_eq_getElem _ _ li, List.getD_eq_getElem _ _ lj] at eq
  have e := (List.nodup_reverse.mpr nd).getElem_inj_iff.mp eq
  omega
