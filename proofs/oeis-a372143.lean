import OMAStatements.S_oeis_a372143

/-!
An even-valued first child forces its odd successor to occur by the time
the second child has been chosen. This gives unbounded odd values directly.
-/

namespace SiblingBits

open OMA.S_oeis_a372143

noncomputable def mask (n : ℕ) : ℕ :=
  if n % 2 = 0 then a (n / 2) else a (n / 2) &&& a (n - 1)

lemma greedy {n : ℕ} (h : 2 ≤ n) :
    a n = sInf {x : ℕ | (∀ i : Fin n, a i ≠ x) ∧ x &&& mask n ≠ 0} := by
  rw [a, dif_neg (by omega)]
  split <;> rename_i e <;> simp only [mask, e, ↓reduceIte, Nat.and_assoc]

lemma prior {i n : ℕ} (hi : i < n) : a i ≤ (Finset.range n).sup a :=
  Finset.le_sup (Finset.mem_range.mpr hi)

lemma valid (n : ℕ) (hn : 0 < n) :
    a n ≠ 0 ∧ (∀ i : Fin n, a i ≠ a n) ∧ (2 ≤ n → a n &&& mask n ≠ 0) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : 2 ≤ n
    · have hm : mask n ≠ 0 := by
        unfold mask
        split
        · exact (ih (n / 2) (by omega) (by omega)).1
        · have hs := (ih (n - 1) (by omega) (by omega)).2.2 (by omega)
          rw [mask, if_pos (by omega), show (n - 1) / 2 = n / 2 by omega, Nat.and_comm] at hs
          exact hs
      have mem : (∀ i : Fin n, a i ≠ a n) ∧ a n &&& mask n ≠ 0 := by
        rw [greedy h]
        apply Nat.sInf_mem (s := {x : ℕ | (∀ i : Fin n, a i ≠ x) ∧ x &&& mask n ≠ 0})
        refine ⟨mask n ||| ((Finset.range n).sup a + 1), fun i => ?_, ?_⟩
        · exact ((Nat.lt_succ_of_le (prior i.isLt)).trans_le Nat.right_le_or).ne
        · rw [Nat.and_or_distrib_right, Nat.and_self]
          exact fun e => hm (Nat.or_eq_zero_iff.mp e).1
      exact ⟨fun e => mem.2 (by rw [e, Nat.zero_and]), mem.1, fun _ => mem.2⟩
    · obtain rfl : n = 1 := by omega
      have h1 : a 1 = 1 := by rw [a, dif_pos (by decide)]
      refine ⟨by omega, fun i => ?_, by omega⟩
      rw [show i.val = 0 by omega, h1, a, dif_pos (by decide)]
      decide

lemma least {n x : ℕ} (hn : 2 ≤ n) (fresh : ∀ i : Fin n, a i ≠ x)
    (hit : x &&& mask n ≠ 0) : a n ≤ x := by
  rw [greedy hn]
  exact Nat.sInf_le ⟨fresh, hit⟩

lemma distinct : Function.Injective a := by
  have h : ∀ i j, i < j → a i ≠ a j :=
    fun i j e => (valid j (by omega)).2.1 ⟨i, e⟩
  intro i j e
  exact le_antisymm (le_of_not_gt fun l => h j i l e.symm) (le_of_not_gt fun l => h i j l e)

lemma escape (m : ℕ) : ∃ N, ∀ n, N < n → m < a n := by
  obtain ⟨N, hN⟩ := ((Set.finite_Iic m).preimage distinct.injOn).bddAbove
  exact ⟨N, fun _ hn => lt_of_not_ge fun h => hn.not_ge (hN h)⟩

lemma firstMask (k : ℕ) : mask (2*k) = a k := by
  rw [mask, if_pos (by omega), show 2*k / 2 = k by omega]

lemma secondMask (k : ℕ) : mask (2*k+1) = a k &&& a (2*k) := by
  rw [mask, if_neg (by omega), show (2*k+1) / 2 = k by omega, Nat.add_sub_cancel]

/-- Setting the units bit of the first child's value gives a term by the second child. -/
lemma roundUp (k : ℕ) (hk : 0 < k) : ∃ i ≤ 2*k+1, a i = a (2*k) ||| 1 := by
  by_contra! h
  have hs := (valid (2*k+1) (by omega)).2.2 (by omega)
  rw [secondMask, ← Nat.and_assoc] at hs
  -- Every eligible second child was eligible when the first child was chosen.
  have lo := least (n := 2*k) (x := a (2*k+1)) (by omega)
    (fun i => (valid (2*k+1) (by omega)).2.1 ⟨i, by omega⟩)
    (by rw [firstMask]; exact fun e => hs (by rw [e, Nat.zero_and]))
  -- Setting bit zero keeps every common bit and increases the value by at most one.
  have hi : a (2*k+1) ≤ a (2*k) ||| 1 := by
    apply least (by omega) (fun i => h i (by omega))
    have he := (valid (2*k) (by omega)).2.2 (by omega)
    rw [firstMask] at he
    rw [secondMask, Nat.and_comm (a k), ← Nat.and_assoc, Nat.and_or_distrib_right,
      Nat.and_self, Nat.and_or_distrib_right]
    exact fun e => he (Nat.or_eq_zero_iff.mp e).1
  have div : (a (2*k) ||| 1) / 2 = a (2*k) / 2 := by rw [Nat.or_div_two, Nat.or_zero]
  have ne : a (2*k) ≠ a (2*k+1) := distinct.ne (by omega)
  exact h (2*k+1) le_rfl (by omega)

/-- Arbitrarily large parents eligible for m force m to occur. -/
lemma force (m : ℕ) (frequent : ∀ B, ∃ k, B < a k ∧ m &&& a k ≠ 0) :
    ∃ n, a n = m := by
  by_contra! h
  obtain ⟨N, hn⟩ := escape m
  obtain ⟨k, hk, hit⟩ := frequent ((Finset.range (N+1)).sup a)
  have big : N < k := lt_of_not_ge fun e => hk.not_ge (prior (Nat.lt_succ_of_le e))
  exact (hn (2*k) (by omega)).not_ge
    (least (by omega) (fun i => h i) (by rw [firstMask]; exact hit))

lemma allOdd (m : ℕ) (hm : m % 2 = 1) : ∃ n, a n = m := by
  apply force
  intro B
  obtain ⟨N, hn⟩ := escape B
  obtain ⟨i, _, hi⟩ := roundUp (N+1) (by omega)
  refine ⟨i, ?_⟩
  rw [hi]
  refine ⟨(hn _ (by omega : N < 2*(N+1))).trans_le Nat.left_le_or, ?_⟩
  rw [Nat.and_or_distrib_left, Nat.and_comm m 1, Nat.one_and_eq_mod_two, hm]
  simp [Nat.or_eq_zero_iff]

theorem covers (m : ℕ) : ∃ n, a n = m := by
  by_cases hm : m = 0
  · exact ⟨0, by rw [a, dif_pos (by decide), hm]⟩
  apply force
  intro B
  obtain ⟨i, hi⟩ := allOdd (m ||| (B+1) ||| 1) (Nat.or_mod_two_eq_one.mpr (.inr rfl))
  refine ⟨i, ?_⟩
  rw [hi]
  refine ⟨((Nat.lt_succ_self B).trans_le Nat.right_le_or).trans_le Nat.left_le_or, ?_⟩
  rw [Nat.and_or_distrib_left, Nat.and_or_distrib_left, Nat.and_self]
  simp [Nat.or_eq_zero_iff, hm]

end SiblingBits

theorem OMA.solution : type_of% @OMA.S_oeis_a372143.main :=
  ⟨SiblingBits.covers, SiblingBits.distinct⟩
