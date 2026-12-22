import OMAReductions.R_oeis_a234572_R1

open OMA.S_oeis_a234572

private lemma pt1_eq : pt 1 = 1 := by decide

private def pTwo : Nat.Partition 2 := ⟨{2}, by simp, by simp⟩
private def pOnes : Nat.Partition 2 := ⟨{1, 1}, by simp, by simp⟩

private lemma pTwo_ne_pOnes : pTwo ≠ pOnes := by
  intro h
  have hmem : (2 : ℕ) ∈ pTwo.parts := by simp [pTwo]
  rw [h] at hmem
  simp [pOnes] at hmem

private lemma part2_cases (p : Nat.Partition 2) : p = pTwo ∨ p = pOnes := by
  have hne : p.parts ≠ 0 := by
    intro h0
    have hs := p.parts_sum
    rw [h0] at hs
    simp at hs
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have hapos : 0 < a := p.parts_pos ha
  set s := p.parts.erase a
  have hcons : a ::ₘ s = p.parts := Multiset.cons_erase ha
  have hsum1 : a + s.sum = 2 := by
    have hs := p.parts_sum
    rw [← hcons, Multiset.sum_cons] at hs
    exact hs
  have hs_pos : ∀ x ∈ s, 0 < x := fun x hx => p.parts_pos (Multiset.mem_of_mem_erase hx)
  have hac : a = 1 ∨ a = 2 := by omega
  rcases hac with rfl | rfl
  · have hs_sum : s.sum = 1 := by omega
    have hs_ne : s ≠ 0 := by
      intro h0; rw [h0] at hs_sum; simp at hs_sum
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hs_ne
    have hbpos : 0 < b := hs_pos b hb
    set t := s.erase b
    have hcons2 : b ::ₘ t = s := Multiset.cons_erase hb
    have hsum2 : b + t.sum = 1 := by
      rw [← hcons2, Multiset.sum_cons] at hs_sum
      exact hs_sum
    have hb1 : b = 1 := by omega
    subst hb1
    have ht_sum : t.sum = 0 := by omega
    have ht0 : t = 0 := Multiset.eq_zero_of_forall_notMem (fun x hx => by
      have hxpos : 0 < x := hs_pos x (Multiset.mem_of_mem_erase hx)
      have hxle : x ≤ t.sum := Multiset.le_sum_of_mem hx
      omega)
    right
    ext1
    rw [← hcons, ← hcons2, ht0]
    rfl
  · have hs_sum : s.sum = 0 := by omega
    have hs0 : s = 0 := Multiset.eq_zero_of_forall_notMem (fun x hx => by
      have hxpos : 0 < x := hs_pos x hx
      have hxle : x ≤ s.sum := Multiset.le_sum_of_mem hx
      omega)
    left
    ext1
    rw [← hcons, hs0]
    rfl

private lemma pt2_eq : pt 2 = 2 := by
  unfold pt
  rw [← Finset.card_univ]
  have huniv : (Finset.univ : Finset (Nat.Partition 2)) = {pTwo, pOnes} := by
    ext p
    simp [part2_cases p]
  rw [huniv]
  exact Finset.card_pair pTwo_ne_pOnes

theorem OMA.solution : OMA.R_oeis_a234572_R1.H1 := by
  refine ⟨?_, ?_, fun hunb => ?_⟩
  · change ¬ (pt 1).Prime
    rw [pt1_eq]
    exact Nat.not_prime_one
  · exact ⟨by norm_num, 3, by norm_num, pt2_eq.symm⟩
  · refine Set.infinite_of_forall_exists_gt (fun k => ?_)
    obtain ⟨r, _, _, hrp, hgt, hptp⟩ := hunb (max k 3) (by omega)
    exact ⟨pt (r - 1), ⟨hptp, r, hrp, rfl⟩, by omega⟩
