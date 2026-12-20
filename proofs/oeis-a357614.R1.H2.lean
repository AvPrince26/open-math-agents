import OMAReductions.R_oeis_a357614_R1

-- Credit: @qwe75983

/-!
# The prime-shifted gcd walk has no repetitions

The admissible set is nonempty at every step. This matters because the
infimum of the empty set in ℕ would return the same default repeatedly.
-/

open OMA.S_oeis_a357614

namespace A357614

private theorem fresh (l : List ℕ) (j : ℕ) (hj : 1 < j) :
    OMA.S_oeis_a357614.next l j ∉ l := by
  have h : {k : ℕ | 0 < k ∧ k ∉ l ∧ k ≠ j ∧ 1 < Nat.gcd k j}.Nonempty := by
    -- A sufficiently large multiple of j is admissible and unused.
    have hbig : l.sum + j < j * (l.sum + 2) := by
      rw [Nat.mul_add]
      have := Nat.le_mul_of_pos_left l.sum (show 0 < j by omega)
      omega
    refine ⟨j * (l.sum + 2), by omega, fun hm => ?_, by omega, ?_⟩
    · have := List.le_sum_of_mem hm
      omega
    · rwa [Nat.gcd_eq_right (dvd_mul_right j _)]
  exact (Nat.sInf_mem h).2.1

private theorem earlier {i n : ℕ} (h : i ≤ n) :
    (terms i).headD 0 ∈ terms n := by
  induction h with
  | refl => cases i <;> simp [terms]
  | step _ ih => rw [terms]; exact List.mem_cons_of_mem _ ih

private theorem distinct {i n : ℕ} (h : i < n) :
    (terms i).headD 0 ≠ (terms n).headD 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have hp : 1 < Nat.nth Nat.Prime n := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n).one_lt
    have hn := fresh (terms n) ((terms n).headD 0 + Nat.nth Nat.Prime n) (by omega)
    intro e
    rw [terms, List.headD_cons] at e
    exact hn (e ▸ earlier (Nat.le_of_lt_succ h))

end A357614

theorem OMA.solution : OMA.R_oeis_a357614_R1.H2 := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  rw [a, a, if_neg (by omega), if_neg (by omega)] at he
  rcases lt_trichotomy i j with h | h | h
  · exact (A357614.distinct (i := i - 1) (n := j - 1) (by omega) he).elim
  · exact h
  · exact (A357614.distinct (i := j - 1) (n := i - 1) (by omega) he.symm).elim
