import OMAReductions.R_oeis_a357614_R1

-- Credit: @qwe75983

/-!
# Positivity of A357614

A large multiple of the shifted head is an admissible choice, so the
minimum used in the recursion is itself a positive integer.
-/

open OMA.S_oeis_a357614

private theorem next_pos (l : List ℕ) (j : ℕ) (hj : 1 < j) :
    0 < OMA.S_oeis_a357614.next l j := by
  have hbig : l.sum + j < j * (l.sum + 2) := by
    rw [Nat.mul_add]
    have := Nat.le_mul_of_pos_left l.sum (show 0 < j by omega)
    omega
  have h : {k : ℕ | 0 < k ∧ k ∉ l ∧ k ≠ j ∧ 1 < Nat.gcd k j}.Nonempty := by
    refine ⟨j * (l.sum + 2), by omega, fun hm => ?_, by omega, ?_⟩
    · exact (by omega : l.sum < j * (l.sum + 2)).not_ge (List.le_sum_of_mem hm)
    · rwa [Nat.gcd_eq_right (dvd_mul_right j _)]
  exact (Nat.sInf_mem h).1

theorem OMA.solution : OMA.R_oeis_a357614_R1.H1 := by
  intro n hn
  change 1 ≤ n at hn
  change 1 ≤ a n
  rw [a, if_neg (by omega)]
  cases n - 1 with
  | zero => exact le_rfl
  | succ k =>
    rw [terms, List.headD_cons]
    have hp : 1 < Nat.nth Nat.Prime k :=
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).one_lt
    exact next_pos _ _ (by omega)
