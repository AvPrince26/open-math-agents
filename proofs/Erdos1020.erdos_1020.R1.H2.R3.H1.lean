import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R3

open Finset Erdos1020

theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R1_H2_R3.H1 := by
  classical
  intro n r k F hu hm hs
  push Not at hs
  obtain ⟨e, he, i, j, hij, hi, hj, hmiss⟩ := hs
  let T (a : Finset (Fin n)) := univ.filter fun x => Equiv.swap i j x ∈ a
  have mt (x : Fin n) (a : Finset (Fin n)) : x ∈ T a ↔ Equiv.swap i j x ∈ a := by
    simp [T]
  have inv : Function.Involutive T := by
    intro a
    ext x
    simp [mt]
  have shift (a : Finset (Fin n)) (ai : i ∉ a) (aj : j ∈ a) :
      T a = insert i (a.erase j) := by
    ext x
    by_cases xi : x = i
    · simp [mt, xi, aj]
    by_cases xj : x = j
    · simp [mt, xj, ai, hij.ne']
    simp [mt, Equiv.swap_apply_of_ne_of_ne xi xj, xi, xj]
  let P (a : Finset (Fin n)) := i ∉ a ∧ j ∈ a ∧ T a ∉ F
  let f (a : Finset (Fin n)) := if P a then T a else a
  have inj : Set.InjOn f ↑F := by
    intro a ha b hb hab
    unfold f at hab
    split_ifs at hab with pa pb pb
    · exact inv.injective hab
    · exact (pa.2.2 (hab.symm ▸ (show b ∈ F from hb))).elim
    · exact (pb.2.2 (hab ▸ (show a ∈ F from ha))).elim
    · exact hab
  refine ⟨F.image f, ?_, ?_, card_image_iff.mpr inj, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    by_cases p : P a
    · rw [show f a = T a from if_pos p, shift a p.1 p.2.1,
        card_insert_of_notMem (fun h => p.1 (mem_erase.mp h).2),
        card_erase_add_one p.2.1]
      exact hu a ha
    · rw [show f a = a from if_neg p]
      exact hu a ha
  · rintro ⟨M, sub, hc, hd⟩
    by_cases h : M ⊆ F
    · exact hm ⟨M, h, hc, hd⟩
    obtain ⟨b, bm, bf⟩ := not_subset.mp h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (sub bm)
    have pa : P a := by
      by_contra p
      exact bf (by rwa [show f a = a from if_neg p])
    have ia : i ∈ f a := by
      rw [show f a = T a from if_pos pa, mt, Equiv.swap_apply_left]
      exact pa.2.1
    -- Swap the two vertices throughout the matching.
    apply hm
    refine ⟨M.image T, ?_, (card_image_of_injective _ inv.injective).trans hc, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨c, hF, rfl⟩ := mem_image.mp (sub hx)
      by_cases pc : P c
      · rwa [show f c = T c from if_pos pc, inv c]
      have eq : f c = c := if_neg pc
      rw [eq] at hx ⊢
      have ci : i ∉ c := by
        have ne : c ≠ f a := fun h' => bf (h' ▸ hF)
        exact fun h' => disjoint_left.mp (hd hx bm ne) h' ia
      by_cases cj : j ∈ c
      · exact by_contra fun h' => pc ⟨ci, cj, h'⟩
      have fixed : T c = c := by
        ext x
        by_cases xi : x = i
        · simp [mt, xi, ci, cj]
        by_cases xj : x = j
        · simp [mt, xj, ci, cj]
        simp [mt, Equiv.swap_apply_of_ne_of_ne xi xj]
      rwa [fixed]
    · intro x hx y hy ne
      obtain ⟨a', ha', rfl⟩ := mem_image.mp hx
      obtain ⟨b', hb', rfl⟩ := mem_image.mp hy
      exact disjoint_left.mpr fun z hz hz' =>
        disjoint_left.mp (hd ha' hb' (fun h => ne (congrArg T h)))
          ((mt z a').mp hz) ((mt z b').mp hz')
  · rw [sum_image inj]
    have drop (a : Finset (Fin n)) (p : P a) :
        (∑ x ∈ f a, x.val) < ∑ x ∈ a, x.val := by
      rw [show f a = T a from if_pos p, shift a p.1 p.2.1,
        sum_insert (fun h => p.1 (mem_erase.mp h).2),
        ← add_sum_erase a (fun x => x.val) p.2.1]
      exact Nat.add_lt_add_right hij _
    refine sum_lt_sum (fun a _ => ?_) ⟨e, he, drop e ⟨hi, hj, ?_⟩⟩
    · by_cases p : P a
      · exact (drop a p).le
      · rw [show f a = a from if_neg p]
    · rwa [shift e hi hj]
