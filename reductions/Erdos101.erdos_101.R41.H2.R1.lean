import OMAReductions.R_Erdos101_erdos_101_R41

namespace OMA.R_Erdos101_erdos_101_R41_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Four-partite extraction. Independent uniform colors make each four-point
trace rainbow with probability 4! / 4^4 = 3 / 32. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, (S.filter fun p => p ∈ L).card = 4) →
    ∃ (c : ℝ² → Fin 4) (C : Finset (AffineSubspace ℝ ℝ²)),
      C ⊆ B ∧ 3 * B.card ≤ 32 * C.card ∧
      ∀ L ∈ C, Set.InjOn c ((L : Set ℝ²) ∩ S)

/-- Local geometric problem. In any rainbow subfamily find one point of
small degree among the active vertices T. S fixes the scale throughout. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (S : Finset ℝ²), N ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (c : ℝ² → Fin 4) (T : Finset ℝ²) (C : Finset (AffineSubspace ℝ ℝ²)),
      T ⊆ S → T.Nonempty →
      (∀ L ∈ C, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        Set.InjOn c ((L : Set ℝ²) ∩ S) ∧ ∀ p ∈ S, p ∈ L → p ∈ T) →
      ∃ p ∈ T, ((C.filter fun L => p ∈ L).card : ℝ) ≤ δ * S.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R41.H2 := by
  intro extract sparse ε he _
  let δ := 3 * ε / 32
  obtain ⟨N, hN⟩ := sparse δ (by unfold δ; positivity)
  refine ⟨N, ?_⟩
  intro S B _ _ _ hn cap hb _ dense _ _ _ _ _ _ _
  obtain ⟨c, C, sub, size, rainbow⟩ := extract S B fun L hL =>
    OMA.R_Erdos101_erdos_101_R41.four_points ((hb L).mp hL)
  have peel (T : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²))
      (ht : T ⊆ S) (hd : D ⊆ C) (cover : ∀ L ∈ D, ∀ p ∈ S, p ∈ L → p ∈ T) :
      (D.card : ℝ) ≤ δ * S.card * T.card := by
    induction T using Finset.strongInductionOn generalizing D with
    | _ T ih =>
      by_cases ne : T.Nonempty
      · obtain ⟨p, hp, low⟩ := hN S hn cap c T D ht ne fun L hL =>
          ⟨(hb L).mp (sub (hd hL)), rainbow L (hd hL), cover L hL⟩
        have rest := ih (T.erase p) (Finset.erase_ssubset hp)
          (D.filter fun L => p ∉ L) ((Finset.erase_subset _ _).trans ht)
          ((Finset.filter_subset _ _).trans hd) (by
            intro L hL q hq hqL
            obtain ⟨hm, hmiss⟩ := Finset.mem_filter.mp hL
            exact Finset.mem_erase.mpr ⟨fun e => hmiss (e ▸ hqL), cover L hm q hq hqL⟩)
        have split : ((D.filter fun L => p ∈ L).card : ℝ) +
            (D.filter fun L => p ∉ L).card = D.card := by
          exact_mod_cast Finset.card_filter_add_card_filter_not (s := D) (fun L => p ∈ L)
        have count : ((T.erase p).card : ℝ) + 1 = T.card := by
          exact_mod_cast Finset.card_erase_add_one hp
        rw [← split, ← count, mul_add, mul_one]
        exact (add_le_add low rest).trans_eq (add_comm _ _)
      · have empty : D = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro L hL
          obtain ⟨⟨p, hp, q, _, _, eq⟩, _⟩ := (hb L).mp (sub (hd hL))
          exact ne ⟨p, cover L hL p hp (by rw [← eq]; exact left_mem_affineSpan_pair _ _ _)⟩
        rw [empty, Finset.not_nonempty_iff_eq_empty.mp ne]
        simp
  have upper := peel S C (by exact Finset.Subset.refl _) (by exact Finset.Subset.refl _)
    (fun _ _ _ hp _ => hp)
  have lower : 3 * (B.card : ℝ) ≤ 32 * C.card := by exact_mod_cast size
  unfold δ at upper
  linarith

end OMA.R_Erdos101_erdos_101_R41_H2_R1
