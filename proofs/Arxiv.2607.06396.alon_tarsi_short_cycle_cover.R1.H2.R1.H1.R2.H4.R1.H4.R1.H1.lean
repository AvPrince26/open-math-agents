import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1

-- Step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R2.H4.R1.H4.R1.H1
-- Credit: @benfavre

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1.H1 := by
  intro V _ _ G _ hdata
  obtain ⟨S, hsub, hev, hcov, hbud⟩ := hdata
  obtain ⟨C0, hC0, hl0⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover G (S 0) (hsub 0) (hev 0)
  obtain ⟨C1, hC1, hl1⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover G (S 1) (hsub 1) (hev 1)
  obtain ⟨C2, hC2, hl2⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover G (S 2) (hsub 2) (hev 2)
  obtain ⟨C3, hC3, hl3⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover G (S 3) (hsub 3) (hev 3)
  obtain ⟨C4, hC4, hl4⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover G (S 4) (hsub 4) (hev 4)
  refine ⟨C0 + C1 + C2 + C3 + C4, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi⟩ := hcov e he
    fin_cases i
    · obtain ⟨c, hc, hce⟩ := hC0 e hi
      exact ⟨c, Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hc))))))), hce⟩
    · obtain ⟨c, hc, hce⟩ := hC1 e hi
      exact ⟨c, Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hc))))))), hce⟩
    · obtain ⟨c, hc, hce⟩ := hC2 e hi
      exact ⟨c, Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hc))))), hce⟩
    · obtain ⟨c, hc, hce⟩ := hC3 e hi
      exact ⟨c, Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hc))), hce⟩
    · obtain ⟨c, hc, hce⟩ := hC4 e hi
      exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hce⟩
  · have htot : totalLength (C0 + C1 + C2 + C3 + C4) =
        totalLength C0 + totalLength C1 + totalLength C2 + totalLength C3 + totalLength C4 := by
      simp only [totalLength_add]
    have hsum : (∑ i : Fin 5, (S i).card) =
        (S 0).card + (S 1).card + (S 2).card + (S 3).card + (S 4).card := by
      simp only [Fin.sum_univ_five]
    have hnat : 5 * totalLength (C0 + C1 + C2 + C3 + C4) ≤ 7 * G.edgeFinset.card := by
      rw [htot]
      rw [hsum] at hbud
      omega
    have hq : (5 : ℚ) * (totalLength (C0 + C1 + C2 + C3 + C4) : ℚ) ≤ 7 * (G.edgeFinset.card : ℚ) := by
      exact_mod_cast hnat
    linarith
