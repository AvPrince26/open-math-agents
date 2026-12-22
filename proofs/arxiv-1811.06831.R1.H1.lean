import OMAReductions.R_arxiv_1811_06831_R1

open scoped BigOperators
open OMA.S_arxiv_1811_06831

private lemma latticeHeight_nonneg {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime)
    (a : Fin n → ZMod q) : 0 ≤ latticeHeight a := by
  unfold latticeHeight
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  let S : Set ℝ := {L | ∃ B : Fin n → Fin n → ℤ, IsLatticeBasis a B ∧ L = basisLength B}
  change 0 ≤ Real.log (sInf S) / Real.log (q : ℝ)
  by_cases hSne : S.Nonempty
  · have h1le : ∀ L ∈ S, (1 : ℝ) ≤ L := by
      rintro L ⟨B, hB, rfl⟩
      let v : Fin n → ℤ := fun _ => (q : ℤ)
      have hv : InLattice a v := by
        unfold InLattice
        simp [v]
      obtain ⟨c, hc, _⟩ := hB.2 v hv
      let i₀ : Fin n := ⟨0, by omega⟩
      have hne0 : ∃ j₀ : Fin n, B j₀ i₀ ≠ 0 := by
        by_contra hall
        push_neg at hall
        have hci := hc i₀
        simp [v, hall] at hci
        exact hq.ne_zero hci
      obtain ⟨j₀, hj₀⟩ := hne0
      have hsq1 : (1 : ℝ) ≤ (B j₀ i₀ : ℝ) ^ 2 := by
        have hz : (1 : ℤ) ≤ (B j₀ i₀) ^ 2 := by
          have : B j₀ i₀ ≤ -1 ∨ 1 ≤ B j₀ i₀ := by omega
          rcases this with h | h <;> nlinarith
        exact_mod_cast hz
      have hsum1 : (1 : ℝ) ≤ ∑ i : Fin n, (B j₀ i : ℝ) ^ 2 :=
        hsq1.trans (Finset.single_le_sum (fun i _ => sq_nonneg (B j₀ i : ℝ)) (Finset.mem_univ i₀))
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (∑ i : Fin n, (B j₀ i : ℝ) ^ 2) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (∑ i : Fin n, (B j₀ i : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum1
      exact hsqrt1.trans (le_csSup (Set.finite_range _).bddAbove ⟨j₀, rfl⟩)
    have hinf : (1 : ℝ) ≤ sInf S := le_csInf hSne h1le
    exact div_nonneg (Real.log_nonneg hinf) hlogq.le
  · rw [Set.not_nonempty_iff_eq_empty.mp hSne, Real.sInf_empty, Real.log_zero, zero_div]

theorem OMA.solution : OMA.R_arxiv_1811_06831_R1.H1 := by
  intro n hn C hC q hq p _ hp2 hplog a ⟨j₀, hj₀, hrest⟩
  refine ⟨?_, ?_⟩
  · rcases hj₀ with h1 | hm1
    · refine ⟨fun x => Sum.casesOn x (fun i => if i = j₀ then 1 else 0) (fun _ => 0), ?_, ?_, ?_⟩
      · simp [Fintype.sum_sum_type]
      · intro i
        by_cases hi : i = j₀
        · subst hi; simp [h1]
        · simp [hi, hrest i hi]
      · intro i; simp
    · refine ⟨fun x => Sum.casesOn x (fun i => if i = j₀ then -1 else 0) (fun _ => 0), ?_, ?_, ?_⟩
      · simp [Fintype.sum_sum_type]
      · intro i
        by_cases hi : i = j₀
        · subst hi; simp [hm1]
        · simp [hi, hrest i hi]
      · intro i; simp
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have : 3 ≤ p := by omega
      exact_mod_cast this
    have hlogq_gt1 : (1 : ℝ) < Real.log (q : ℝ) := by linarith
    have hloglog_pos : 0 < Real.log (Real.log (q : ℝ)) := Real.log_pos hlogq_gt1
    have hlogq_pos : 0 < Real.log (q : ℝ) := by linarith
    have hlh : 0 ≤ latticeHeight a := latticeHeight_nonneg hn hq a
    have h0 : ((n : ℝ) / ((n : ℝ) + 1) * (((0 : ℕ) : ℝ) * Real.log (p : ℝ) / Real.log (q : ℝ))) = 0 := by
      simp
    rw [h0]
    positivity
