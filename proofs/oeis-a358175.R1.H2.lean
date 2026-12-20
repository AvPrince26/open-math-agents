import OMAReductions.R_oeis_a358175_R1

-- Credit: @qwe75983

/-!
# Distinctness of the aliquot-sum walk A358175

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

private theorem unique (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => simp [terms]
  | succ n ih => rw [terms, List.nodup_cons]; exact ⟨(valid n).2, ih⟩

-- Read any earlier entry from a common longer prefix.
private theorem stable {i n : ℕ} (h : i ≤ n) :
    (terms n).reverse.getD i 0 = (terms i).reverse.getD i 0 := by
  induction h with
  | refl => rfl
  | @step n hn ih =>
    have bound : i < (terms n).reverse.length := by rw [len]; exact Nat.lt_of_le_of_lt hn (by omega)
    rw [terms, List.reverse_cons, List.getD_append _ _ _ _ bound]
    exact ih

end A358175

theorem OMA.solution : OMA.R_oeis_a358175_R1.H2 := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  let k := i + j
  have hi' : i - 1 ≤ k := by unfold k; omega
  have hj' : j - 1 ≤ k := by unfold k; omega
  have bi : i - 1 < (terms k).reverse.length := by rw [A358175.len]; omega
  have bj : j - 1 < (terms k).reverse.length := by rw [A358175.len]; omega
  rw [a, a, ← A358175.stable hi', ← A358175.stable hj',
    List.getD_eq_getElem _ 0 bi, List.getD_eq_getElem _ 0 bj] at he
  have := (List.nodup_reverse.mpr (A358175.unique k)).getElem_inj_iff.mp he
  omega
