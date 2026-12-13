import OMAReductions.R_Erdos628_erdos_628_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos628_erdos_628_R2_H2_R1.H1 := by
  classical
  intro V _ _ G W Q _ c hc lower i hi
  by_contra fail
  let S := ((W \ Q).image c).erase i
  let J := G.induce (W : Set V)
  -- Each left colour belongs to a vertex of Q and its assigned non-neighbours.
  have assign (x : (W : Set V)) : ∃ t : Q ⊕ S,
      (∃ q : Q, t = Sum.inl q ∧ (x.val = q.val ∨
        (x.val ∈ W \ Q ∧ c x.val = i ∧ ¬ G.Adj x.val q.val))) ∨
      (∃ j : S, t = Sum.inr j ∧ x.val ∈ W \ Q ∧ c x.val = j.val) := by
    by_cases h : x.val ∈ Q
    · exact ⟨_, Or.inl ⟨⟨x.val, h⟩, rfl, Or.inl rfl⟩⟩
    have hx := Finset.mem_sdiff.mpr (show x.val ∈ W ∧ x.val ∉ Q from ⟨x.property, h⟩)
    by_cases e : c x.val = i
    · have miss : ¬ ∀ q ∈ Q, G.Adj x.val q := fun a => fail ⟨x.val, hx, e, a⟩
      push_neg at miss
      obtain ⟨q, hq, hn⟩ := miss
      exact ⟨_, Or.inl ⟨⟨q, hq⟩, rfl, Or.inr ⟨hx, e, hn⟩⟩⟩
    · have mem : c x.val ∈ S := Finset.mem_erase.mpr ⟨e, Finset.mem_image_of_mem c hx⟩
      exact ⟨_, Or.inr ⟨⟨_, mem⟩, rfl, hx, rfl⟩⟩
  choose f spec using assign
  have valid {x y : (W : Set V)} (a : J.Adj x y) : f x ≠ f y := by
    change G.Adj x.val y.val at a
    intro eq
    rcases spec x with ⟨q, hq, hx⟩ | ⟨j, hj, hx, ex⟩ <;>
      rcases spec y with ⟨r, hr, hy⟩ | ⟨k, hk, hy, ey⟩ <;>
      first | rw [hq, hr] at eq | rw [hq, hk] at eq | rw [hj, hr] at eq | rw [hj, hk] at eq
    all_goals cases eq
    · rcases hx with hx | ⟨mx, ex, nx⟩ <;> rcases hy with hy | ⟨my, ey, ny⟩
      · exact a.ne (hx.trans hy.symm)
      · exact ny (hx ▸ a.symm)
      · exact nx (hy ▸ a)
      · exact hc _ mx _ my a (ex.trans ey.symm)
    · exact hc _ hx _ hy a (ex.trans ey.symm)
  let C : J.Coloring (Q ⊕ S) := SimpleGraph.Coloring.mk f valid
  have bound := ENat.toNat_le_of_le_natCast C.colorable.chromaticNumber_le
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at bound
  have lt : S.card < ((W \ Q).image c).card := Finset.card_erase_lt_of_mem hi
  exact (Nat.add_lt_add_left lt Q.card).not_ge (lower.trans bound)
