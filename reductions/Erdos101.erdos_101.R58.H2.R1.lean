import OMAReductions.R_Erdos101_erdos_101_R58

namespace OMA.R_Erdos101_erdos_101_R58_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Random four-colouring retains a 4! / 4^4 fraction of any indexed family
of four-element sets in expectation. -/
def H1 : Prop :=
  ∀ (α β : Type) (I : Finset β) (E : β → Finset α),
    (∀ i ∈ I, (E i).card = 4) →
    ∃ (c : α → Fin 4) (J : Finset β), J ⊆ I ∧
      (∀ i ∈ J, Set.InjOn c (E i : Set α)) ∧
      3 * I.card ≤ 32 * J.card

/-- In a sufficiently large five-free ambient configuration, every nonempty
subset has a point on few rainbow lines supported entirely in that subset.
The threshold is measured against the ambient size, even for tiny subsets. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ (S : Finset ℝ²), N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (c : ℝ² → Fin 4) (T : Finset ℝ²), T ⊆ S → T.Nonempty →
    ∀ F : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (S.filter fun p => p ∈ L) ⊆ T ∧ Set.InjOn c {p | p ∈ S ∧ p ∈ L}) →
      ∃ p ∈ T, ((F.filter fun L => p ∈ L).card : ℝ) ≤ δ * S.card

/-- Charge each surviving line to the first point removed from it. -/
lemma peel (S : Finset ℝ²) (d : ℝ) (B : Finset (AffineSubspace ℝ ℝ²))
    (four : ∀ L ∈ B, (S.filter fun p => p ∈ L).card = 4)
    (low : ∀ T : Finset ℝ², T ⊆ S → T.Nonempty →
      ∀ F : Finset (AffineSubspace ℝ ℝ²), F ⊆ B →
        (∀ L ∈ F, (S.filter fun p => p ∈ L) ⊆ T) →
        ∃ p ∈ T, ((F.filter fun L => p ∈ L).card : ℝ) ≤ d)
    (T : Finset ℝ²) (sub : T ⊆ S)
    (F : Finset (AffineSubspace ℝ ℝ²)) (fb : F ⊆ B)
    (supp : ∀ L ∈ F, (S.filter fun p => p ∈ L) ⊆ T) :
    (F.card : ℝ) ≤ d * T.card := by
  induction T using Finset.strongInductionOn generalizing F with
  | _ T ih =>
    by_cases ht : T.Nonempty
    · obtain ⟨p, hp, deg⟩ := low T sub ht F fb supp
      have rest := ih (T.erase p) (Finset.erase_ssubset hp)
        ((Finset.erase_subset p T).trans sub) (F.filter fun L => p ∉ L)
        ((Finset.filter_subset _ _).trans fb) (by
          intro L hL q hq
          obtain ⟨h, hn⟩ := Finset.mem_filter.mp hL
          exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ (Finset.mem_filter.mp hq).2),
            supp L h hq⟩)
      have split : ((F.filter fun L => p ∈ L).card : ℝ) +
          (F.filter fun L => p ∉ L).card = F.card := by
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := F) (fun L => p ∈ L)
      have size : ((T.erase p).card : ℝ) + 1 = T.card := by
        exact_mod_cast Finset.card_erase_add_one hp
      rw [← split, ← size, mul_add, mul_one, add_comm]
      exact add_le_add rest deg
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht] at supp ⊢
      have empty : F = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro L hL
        have h := Finset.card_le_card (supp L hL)
        rw [four L (fb hL), Finset.card_empty] at h
        omega
      simp [empty]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R58.H2 := by
  intro color sparse ε pos _
  obtain ⟨N, bound⟩ := sparse (3 * ε / 32) (by positivity)
  refine ⟨N, ?_⟩
  intro S B large cap lines _ dense _
  have mem := fun L (h : L ∈ B) => (lines L).mp h
  have four := fun L (h : L ∈ B) => R_Erdos101_erdos_101_R58.four_points (mem L h)
  obtain ⟨c, J, sub, rainbow, count⟩ := color ℝ² (AffineSubspace ℝ ℝ²) B
    (fun L => S.filter fun p => p ∈ L) four
  have upper := peel S (3 * ε / 32 * S.card) J (fun L h => four L (sub h))
    (by
      intro T ts ht F fj supp
      apply bound S large cap c T ts ht F
      intro L h
      refine ⟨mem L (sub (fj h)), supp L h, ?_⟩
      simpa only [Finset.coe_filter] using rainbow L (fj h))
    S (Finset.Subset.refl _) J (Finset.Subset.refl _) (fun _ _ => Finset.filter_subset _ _)
  have lower : 3 * (B.card : ℝ) ≤ 32 * J.card := by exact_mod_cast count
  linarith

end OMA.R_Erdos101_erdos_101_R58_H2_R1
