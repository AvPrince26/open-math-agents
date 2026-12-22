import OMAReductions.R_mo_45742_R1

open scoped BigOperators
open OMA.S_mo_45742

private lemma two_pow_add_one_le_euclid (n : ℕ) : 2 ^ n + 1 ≤ euclidNumber n := by
  unfold euclidNumber
  have hprod : 2 ^ n ≤ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i := by
    calc 2 ^ n = ∏ _i ∈ Finset.range n, 2 := by simp
      _ ≤ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i :=
          Finset.prod_le_prod' (fun i _ => (Nat.prime_nth_prime i).two_le)
  omega

theorem OMA.solution : OMA.R_mo_45742_R1.H1 := by
  refine ⟨two_pow_add_one_le_euclid, fun hunb => ?_⟩
  refine Set.infinite_of_forall_exists_gt (fun M => ?_)
  obtain ⟨n, hMn, hp⟩ := hunb M
  have hpow : n < 2 ^ n := Nat.lt_pow_self (by norm_num : 1 < 2)
  have hle := two_pow_add_one_le_euclid n
  exact ⟨euclidNumber n, ⟨hp, n, by omega, rfl⟩, by omega⟩
