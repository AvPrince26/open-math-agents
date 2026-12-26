import OMAReductions.R_watson_binary_rank_kronecker_cube_R1

/-!
Proof of `watson-binary-rank-kronecker-cube.R1.H1`:
take a minimum-cardinality nonempty set `S ⊆ X` whose incident family
`J = {i | (S ∩ R i).Nonempty}` satisfies `|J| < |S|`. Deleting any element of `S`
gives `|J| + 1 = |S|`; removing `K.biUnion R` for any nonempty `K ⊆ J` would leave
a strictly smaller deficient set if `|S ∩ K.biUnion R| ≤ |K|`.
-/

theorem OMA.solution : OMA.R_watson_binary_rank_kronecker_cube_R1.H1 := by
  intro X _ _ n R hn
  let N : Finset X → Finset (Fin n) := fun S => Finset.univ.filter fun i => (S ∩ R i).Nonempty
  have hex : ∃ m : ℕ, ∃ S : Finset X, S.card = m ∧ (N S).card < S.card := by
    refine ⟨Fintype.card X, Finset.univ, Finset.card_univ, ?_⟩
    have hle : (N Finset.univ).card ≤ n := by
      simpa [Fintype.card_fin] using (Finset.card_le_univ (N Finset.univ))
    simpa [Finset.card_univ] using lt_of_le_of_lt hle hn
  classical
  obtain ⟨S, hScard, hSdef⟩ := Nat.find_spec hex
  have hSmin : ∀ T : Finset X, (N T).card < T.card → S.card ≤ T.card := by
    intro T hT
    rw [hScard]
    exact Nat.find_min' hex ⟨T, rfl, hT⟩
  refine ⟨S, N S, ?_, ?_, ?_⟩
  · intro i
    simp [N]
  · have hSne : S.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hSdef)
    obtain ⟨x, hx⟩ := hSne
    have hsub : N (S.erase x) ⊆ N S := by
      intro i hi
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.mono (Finset.inter_subset_inter_right (Finset.erase_subset x S))
    have hnot : ¬ (N (S.erase x)).card < (S.erase x).card := by
      intro hlt
      have hmin := hSmin (S.erase x) hlt
      have her := Finset.card_erase_of_mem hx
      omega
    have hle1 : (S.erase x).card ≤ (N (S.erase x)).card := le_of_not_gt hnot
    have hle2 : (N (S.erase x)).card ≤ (N S).card := Finset.card_le_card hsub
    have her := Finset.card_erase_of_mem hx
    omega
  · intro K hKJ hKne
    by_contra hle
    push Not at hle
    let T : Finset X := S \ K.biUnion R
    have hNTsub : N T ⊆ N S \ K := by
      intro i hi
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨y, hy⟩ := hi
      have hyT : y ∈ T := (Finset.mem_inter.mp hy).1
      have hyR : y ∈ R i := (Finset.mem_inter.mp hy).2
      have hyS : y ∈ S := (Finset.mem_sdiff.mp hyT).1
      have hynot : y ∉ K.biUnion R := (Finset.mem_sdiff.mp hyT).2
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨y, Finset.mem_inter.mpr ⟨hyS, hyR⟩⟩
      · intro hiK
        exact hynot (Finset.mem_biUnion.mpr ⟨i, hiK, hyR⟩)
    have hTcard : T.card + (S ∩ K.biUnion R).card = S.card :=
      Finset.card_sdiff_add_card_inter S (K.biUnion R)
    have hNTcard : (N T).card ≤ (N S).card - K.card := by
      calc (N T).card ≤ (N S \ K).card := Finset.card_le_card hNTsub
        _ = (N S).card - K.card := Finset.card_sdiff_of_subset hKJ
    have hKcard : K.card ≤ (N S).card := Finset.card_le_card hKJ
    have hTdef : (N T).card < T.card := by omega
    obtain ⟨i₀, hi₀K⟩ := hKne
    have hi₀J : i₀ ∈ N S := hKJ hi₀K
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀J
    obtain ⟨y₀, hy₀⟩ := hi₀J
    have hpos : 0 < (S ∩ K.biUnion R).card :=
      Finset.card_pos.mpr ⟨y₀, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hy₀).1, Finset.mem_biUnion.mpr ⟨i₀, hi₀K, (Finset.mem_inter.mp hy₀).2⟩⟩⟩
    have hmin := hSmin T hTdef
    omega
