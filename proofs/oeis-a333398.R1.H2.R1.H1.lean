import OMAReductions.R_oeis_a333398_R1_H2_R1

-- Step oeis-a333398.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a333398.R1.H2.R1
-- H1: if y never occurs among a (n + 1) and every n ∈ S offers y as a legal greedy
-- candidate whose cheaper legal competitors all land in T, then S.card ≤ T.card.
-- Proof: since y is never taken, every n ∈ S must take some cheaper legal candidate
-- into T, so the injective map n ↦ a (n + 1) embeds S into T.

namespace OMA.P_oeis_a333398_R1_H2_R1_H1

open OMA.S_oeis_a333398

private def listBound : List ℤ → ℕ
  | [] => 0
  | x :: xs => max x.natAbs (listBound xs)

private lemma le_listBound {L : List ℤ} {x : ℤ} (hx : x ∈ L) : x.natAbs ≤ listBound L := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [listBound]
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private lemma e_two_mul {m : ℕ} (hm : 0 < m) : e (2 * m) = (m : ℤ) := by
  unfold e
  rw [if_neg (by omega), if_neg (by omega)]
  omega

private lemma terms_length (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private lemma a400_succ (n : ℕ) : a400 (n + 1) = nextTerm (terms n) := by
  unfold a400
  rw [Nat.add_sub_cancel, terms, List.getD_append_right _ _ _ _ (by rw [terms_length])]
  rw [terms_length, Nat.sub_self]
  rfl

private lemma a_eq_sum (n : ℕ) : a n = (terms n).sum := by
  induction n with
  | zero => simp [a, terms]
  | succ n ih =>
    rw [a, Finset.sum_range_succ, ← a, ih, a400_succ, terms, List.sum_append, List.sum_singleton]

lemma a_succ_eq (n : ℕ) : a (n + 1) = a n + nextTerm (terms n) := by
  rw [a, Finset.sum_range_succ, ← a, a400_succ]

private lemma terms_take {i n : ℕ} (h : i ≤ n) : (terms n).take i = terms i := by
  induction n, h using Nat.le_induction with
  | base =>
    simpa only [terms_length] using (List.take_length : (terms i).take (terms i).length = terms i)
  | succ m hm ih =>
    rw [terms, List.take_append_of_le_length (by rw [terms_length]; exact hm), ih]

lemma mem_psums_terms {n : ℕ} {z : ℤ} :
    z ∈ psums (terms n) ↔ ∃ i < n, a (i + 1) = z := by
  unfold psums
  rw [terms_length, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < n := List.mem_range.mp hi
    exact ⟨i, hi', by rw [terms_take (Nat.succ_le_of_lt hi'), a_eq_sum]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_range.mpr hi, by rw [terms_take (Nat.succ_le_of_lt hi), a_eq_sum]⟩

private lemma exists_admissible (L : List ℤ) :
    ∃ k : ℕ, e k ∉ L ∧ L.sum + e k ∉ psums L := by
  let M : ℕ := max (listBound L) (listBound (psums L) + L.sum.natAbs) + 1
  refine ⟨2 * M, ?_, ?_⟩
  · rw [e_two_mul (Nat.succ_pos _)]
    intro hmem
    have hb : M ≤ listBound L := by
      simpa only [Int.natAbs_natCast] using le_listBound hmem
    have hM : listBound L + 1 ≤ M := Nat.succ_le_succ (le_max_left _ _)
    omega
  · rw [e_two_mul (Nat.succ_pos _)]
    intro hmem
    have hb : (L.sum + (M : ℤ)).natAbs ≤ listBound (psums L) := le_listBound hmem
    have h1 : L.sum + (M : ℤ) ≤ ((L.sum + (M : ℤ)).natAbs : ℤ) := Int.le_natAbs
    have h2 : -(L.sum.natAbs : ℤ) ≤ L.sum := by omega
    have hM : listBound (psums L) + L.sum.natAbs + 1 ≤ M :=
      Nat.succ_le_succ (le_max_right _ _)
    omega

lemma nextTerm_spec (n : ℕ) :
    ∃ r : ℕ, nextTerm (terms n) = e r ∧ e r ∉ terms n ∧ a n + e r ∉ psums (terms n) ∧
      ∀ k : ℕ, e k ∉ terms n → a n + e k ∉ psums (terms n) → r ≤ k := by
  let P : Set ℕ := {k : ℕ | e k ∉ terms n ∧ (terms n).sum + e k ∉ psums (terms n)}
  have hP : P.Nonempty := exists_admissible (terms n)
  let r : ℕ := sInf P
  have hr : r ∈ P := Nat.sInf_mem hP
  refine ⟨r, rfl, hr.1, ?_, ?_⟩
  · rw [a_eq_sum]
    exact hr.2
  · intro k hk1 hk2
    refine Nat.sInf_le ⟨hk1, ?_⟩
    rwa [← a_eq_sum]

lemma a_succ_injective : Function.Injective (fun n : ℕ => a (n + 1)) := by
  have hne : ∀ {i j : ℕ}, i < j → a (i + 1) ≠ a (j + 1) := by
    intro i j hij heq
    obtain ⟨r, hr_eq, _, hr_new, _⟩ := nextTerm_spec j
    have hmem : a (i + 1) ∈ psums (terms j) := mem_psums_terms.mpr ⟨i, hij, rfl⟩
    rw [heq, a_succ_eq, hr_eq] at hmem
    exact hr_new hmem
  intro i j heq
  rcases lt_trichotomy i j with h | h | h
  · exact (hne h heq).elim
  · exact h
  · exact (hne h heq.symm).elim

end OMA.P_oeis_a333398_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a333398_R1_H2_R1.H1 := by
  intro y T S _hyT hmiss hS
  have hmaps : ∀ n ∈ S, OMA.S_oeis_a333398.a (n + 1) ∈ T := by
    intro n hn
    obtain ⟨j, hj_eq, hj_fresh, hj_min⟩ := hS n hn
    obtain ⟨r, hr_eq, hr_fresh, hr_new, hr_le⟩ :=
      OMA.P_oeis_a333398_R1_H2_R1_H1.nextTerm_spec n
    have hy_new : OMA.S_oeis_a333398.a n + OMA.S_oeis_a333398.e j ∉
        OMA.S_oeis_a333398.psums (OMA.S_oeis_a333398.terms n) := by
      intro hmem
      obtain ⟨i, _, hi⟩ := OMA.P_oeis_a333398_R1_H2_R1_H1.mem_psums_terms.mp hmem
      exact hmiss i (hi.trans hj_eq)
    have hrj_le : r ≤ j := hr_le j hj_fresh hy_new
    have hrj_ne : r ≠ j := by
      intro heq
      apply hmiss n
      rw [OMA.P_oeis_a333398_R1_H2_R1_H1.a_succ_eq, hr_eq, heq, hj_eq]
    have hrj_lt : r < j := lt_of_le_of_ne hrj_le hrj_ne
    rw [OMA.P_oeis_a333398_R1_H2_R1_H1.a_succ_eq, hr_eq]
    exact hj_min r hrj_lt hr_fresh hr_new
  have hsub : S.image (fun n => OMA.S_oeis_a333398.a (n + 1)) ⊆ T := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
    exact hmaps n hn
  calc
    S.card = (S.image (fun n => OMA.S_oeis_a333398.a (n + 1))).card :=
      (Finset.card_image_of_injective S OMA.P_oeis_a333398_R1_H2_R1_H1.a_succ_injective).symm
    _ ≤ T.card := Finset.card_le_card hsub
