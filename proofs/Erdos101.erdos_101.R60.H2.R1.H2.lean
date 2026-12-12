import OMAReductions.R_Erdos101_erdos_101_R60_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R60_H2_R1.H2 := by
  intro V I inst S F block d hd valid dense
  induction S using Finset.strongInductionOn generalizing F with
  | _ S ih =>
    have hF : F.Nonempty := Finset.card_pos.mp (by
      have hp : (0 : ℝ) < F.card := lt_of_le_of_lt (by positivity) dense
      exact_mod_cast hp)
    obtain ⟨i, hi⟩ := hF
    have hS := (valid i hi).1.mono (valid i hi).2
    by_cases high : ∀ p ∈ S, d < ((F.filter fun j => p ∈ block j).card : ℝ)
    · exact ⟨S, F, Finset.Subset.refl _, hS, Finset.Subset.refl _,
        fun j hj => (valid j hj).2, high⟩
    push Not at high
    obtain ⟨p, hp, low⟩ := high
    let G := F.filter fun j => p ∉ block j
    have sub : G ⊆ F := Finset.filter_subset _ _
    have ok : ∀ j ∈ G, (block j).Nonempty ∧ block j ⊆ S.erase p := by
      intro j hj
      obtain ⟨hf, hn⟩ := Finset.mem_filter.mp hj
      refine ⟨(valid j hf).1, fun q hq => Finset.mem_erase.mpr ⟨?_, (valid j hf).2 hq⟩⟩
      exact fun e => hn (e ▸ hq)
    have budget : d * (S.erase p).card < (G.card : ℝ) := by
      have split : ((F.filter fun j => p ∈ block j).card : ℝ) + G.card = F.card := by
        exact_mod_cast Finset.card_filter_add_card_filter_not (fun j => p ∈ block j)
      have size : ((S.erase p).card : ℝ) + 1 = S.card := by
        exact_mod_cast Finset.card_erase_add_one hp
      rw [← size, mul_add, mul_one] at dense
      linarith
    obtain ⟨T, D, ts, ne, dg, inside, high⟩ :=
      ih (S.erase p) (Finset.erase_ssubset hp) G ok budget
    exact ⟨T, D, ts.trans (Finset.erase_subset _ _), ne, dg.trans sub, inside, high⟩
