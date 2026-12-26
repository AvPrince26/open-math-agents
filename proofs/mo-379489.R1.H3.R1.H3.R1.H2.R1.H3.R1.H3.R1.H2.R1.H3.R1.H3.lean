import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
  classical
  intro α R hrefl hsym _ T D hD
  induction T using Finset.strongInductionOn
  rename_i T ih
  intro hbound
  rcases T.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨∅, by simp⟩
  let N := T.filter (R p)
  let U := T \ N
  have hNT : N ⊆ T := Finset.filter_subset _ _
  have hpN : p ∈ N := Finset.mem_filter.mpr ⟨hp, hrefl p⟩
  have hpU : p ∉ U := fun h => (Finset.mem_sdiff.mp h).2 hpN
  have hUT : U ⊆ T := Finset.sdiff_subset
  have hlt : U ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hUT, fun h => hpU (h.symm ▸ hp)⟩
  obtain ⟨S, hS, hsize, hind⟩ := ih U hlt (by
    intro q hq
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (hbound q (hUT hq))
    intro x hx
    obtain ⟨hx, hr⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hUT hx, hr⟩)
  have hpS : p ∉ S := fun h => hpU (hS h)
  refine ⟨insert p S, Finset.insert_subset_iff.mpr ⟨hp, hS.trans hUT⟩, ?_, ?_⟩
  · have heq : (U.card : ℝ) + (N.card : ℝ) = (T.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hNT
    rw [Finset.card_insert_of_notMem hpS, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith [hbound p hp]
  · have hnot : ∀ q ∈ S, ¬ R p q := by
      intro q hq hr
      have hqU := hS hq
      exact (Finset.mem_sdiff.mp hqU).2 (Finset.mem_filter.mpr ⟨hUT hqU, hr⟩)
    intro q hq r hr hne
    rcases Finset.mem_insert.mp hq with heq | hqS
    · subst q
      rcases Finset.mem_insert.mp hr with heq | hrS
      · exact (hne heq.symm).elim
      · exact hnot r hrS
    · rcases Finset.mem_insert.mp hr with heq | hrS
      · subst r
        exact fun h => hnot q hqS (hsym h)
      · exact hind q hqS r hrS hne
