import OMAReductions.R_Erdos104_erdos_104_R3_H3_R1

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R3_H3_R1.H2 := by
  intro V E T sizes pairs
  suffices ∀ S ⊆ E, ∃ F ⊆ S, S.card ≤ 4 * F.card ∧
      ∀ e ∈ F, ∀ d ∈ F, e ≠ d → (T e ∩ T d).card ≤ 1 from
    this E (Subset.refl _)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro sub
    obtain h | ⟨e, he⟩ := S.eq_empty_or_nonempty
    · subst S
      exact ⟨∅, by simp⟩
    obtain ⟨inside, size⟩ := sizes e (sub he)
    obtain ⟨a,b,c,hab,hac,hbc,ht⟩ := card_eq_three.mp size
    let B := fun p q => (E.filter fun d => p ∈ T d ∧ q ∈ T d).erase e
    have bound (p) (hp : p ∈ T e) (q) (hq : q ∈ T e) (hne : p ≠ q) :
        (B p q).card ≤ 1 := by
      have hm : e ∈ E.filter (fun d => p ∈ T d ∧ q ∈ T d) :=
        mem_filter.mpr ⟨sub he,hp,hq⟩
      dsimp [B]
      rw [card_erase_of_mem hm]
      have := pairs p (inside hp) q (inside hq) hne
      omega
    have ha : a ∈ T e := by simp [ht]
    have hb : b ∈ T e := by simp [ht]
    have hc : c ∈ T e := by simp [ht]
    let D := insert e (B a b ∪ B a c ∪ B b c)
    have cost : D.card ≤ 4 := by
      dsimp only [D]
      have := bound a ha b hb hab
      have := bound a ha c hc hac
      have := bound b hb c hc hbc
      have := card_union_le (B a b) (B a c)
      have := card_union_le (B a b ∪ B a c) (B b c)
      exact (card_insert_le _ _).trans (by omega)
    have ed : e ∈ D := mem_insert_self _ _
    have strict : S \ D ⊂ S :=
      ⟨sdiff_subset, fun h => (mem_sdiff.mp (h he)).2 ed⟩
    obtain ⟨F,hF,count,lin⟩ := ih _ strict (Subset.trans strict.1 sub)
    have fresh : e ∉ F := fun h => (mem_sdiff.mp (hF h)).2 ed
    have good (d) (hd : d ∈ F) : (T e ∩ T d).card ≤ 1 := by
      obtain ⟨hs,out⟩ := mem_sdiff.mp (hF hd)
      have hdE := sub hs
      by_contra! bad
      obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp bad
      simp only [ht, mem_inter, mem_insert, mem_singleton] at hp hq
      simp only [D, B, mem_insert, mem_union, mem_erase, mem_filter] at out
      grind
    refine ⟨insert e F, insert_subset he (Subset.trans hF strict.1), ?_, ?_⟩
    · rw [card_insert_of_notMem fresh]
      have hle : S.card ≤ (S \ D).card + D.card := card_le_card_sdiff_add_card
      omega
    · simp only [mem_insert]
      rintro x (rfl|hx) y (rfl|hy) hne
      · exact (hne rfl).elim
      · exact good y hy
      · rw [inter_comm]
        exact good x hx
      · exact lin x hx y hy hne
