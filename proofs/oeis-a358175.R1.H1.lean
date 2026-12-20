import OMAReductions.R_oeis_a358175_R1

-- Credit: @qwe75983

/-!
# Positivity of the aliquot-sum walk A358175

The aliquot sum starts at 2 and never decreases. A multiple of this sum
larger than every previous term ensures that the defining set is nonempty.
-/

open OMA.S_oeis_a358175

namespace A358175

private theorem grows (n : ℕ) : 1 < ((terms n).map aliquot).sum := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [terms, List.map_cons, List.sum_cons]
    omega

private theorem valid (n : ℕ) :
    0 < OMA.S_oeis_a358175.next (terms n) ∧ OMA.S_oeis_a358175.next (terms n) ∉ terms n := by
  let l := terms n
  let s := (l.map aliquot).sum
  have hs : 1 < s := grows n
  have hbig : l.sum < s * (l.sum + 1) :=
    Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ (by omega : 0 < s))
  have h : {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m s}.Nonempty := by
    refine ⟨s * (l.sum + 1), by omega, fun hm => ?_, ?_⟩
    · exact (Nat.not_le_of_lt hbig) (List.le_sum_of_mem hm)
    · rwa [Nat.gcd_eq_right (dvd_mul_right s _)]
  exact ⟨(Nat.sInf_mem h).1, (Nat.sInf_mem h).2.1⟩

private theorem len (n : ℕ) : (terms n).reverse.length = n + 3 := by
  rw [List.length_reverse]
  induction n with
  | zero => rfl
  | succ n ih => rw [terms, List.length_cons, ih]

private theorem pos (n m : ℕ) (hm : m ∈ terms n) : 0 < m := by
  induction n with
  | zero => simp [terms] at hm; omega
  | succ n ih =>
    rw [terms, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact (valid n).1
    · exact ih hm

end A358175

theorem OMA.solution : OMA.R_oeis_a358175_R1.H1 := by
  intro n _
  change 0 < (terms (n - 1)).reverse.getD (n - 1) 0
  have bound : n - 1 < (terms (n - 1)).reverse.length := by rw [A358175.len]; omega
  rw [List.getD_eq_getElem _ 0 bound]
  exact A358175.pos _ _ (List.mem_reverse.mp (List.getElem_mem bound))
