import OMAReductions.R_Erdos1020_erdos_1020_R1

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R3

open Finset Erdos1020

/-- One descent step, as supplied by simultaneous ij-compression of all
edges whose replacements are absent. -/
def H1 : Prop :=
  ∀ n r k : ℕ, ∀ F : Finset (Finset (Fin n)), F.IsUniform r →
    ¬ F.HasHypergraphMatching k → ¬ (∀ e ∈ F, ∀ i j : Fin n, i < j → i ∉ e → j ∈ e → insert i (e.erase j) ∈ F) →
    ∃ G : Finset (Finset (Fin n)), G.IsUniform r ∧ ¬ G.HasHypergraphMatching k ∧
      G.card = F.card ∧ (∑ e ∈ G, ∑ i ∈ e, i.val) < ∑ e ∈ F, ∑ i ∈ e, i.val

def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ n k : ℕ, 2 ≤ k → r * k ≤ n →
    ∀ F : Finset (Finset (Fin n)), F.IsUniform r → ¬ F.HasHypergraphMatching k →
      (∀ e ∈ F, ∀ i j : Fin n, i < j → i ∉ e → j ∈ e → insert i (e.erase j) ∈ F) →
      (∀ e : Finset (Fin n), e.card = r → e ∉ F →
        (F.filter fun a => Disjoint a e).HasHypergraphMatching (k - 1)) →
      F.card ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)

section Proof

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1.H2 := by
  classical
  intro descend bound r hr n k hk hn
  let A := @Finset.filter _ (fun F : Finset (Finset (Fin n)) => ¬ F.HasHypergraphMatching k)
    (fun F => Classical.propDecidable (¬ F.HasHypergraphMatching k))
    ((univ : Finset (Fin n)).powersetCard r).powerset
  have memA (F : Finset (Finset (Fin n))) :
      F ∈ A ↔ F.IsUniform r ∧ ¬ F.HasHypergraphMatching k := by
    simp [A, Finset.subset_iff, Finset.IsUniform]
  change A.sup Finset.card ≤ _
  apply Finset.sup_le
  intro X hX
  obtain ⟨Y, hY, hmax⟩ := exists_max_image A Finset.card ⟨X, hX⟩
  obtain ⟨F, hF, hmin⟩ := exists_min_image (A.filter fun G => G.card = Y.card)
    (fun G => ∑ e ∈ G, ∑ i ∈ e, i.val) ⟨Y, mem_filter.mpr ⟨hY, rfl⟩⟩
  obtain ⟨hFA, heq⟩ := mem_filter.mp hF
  obtain ⟨hu, hm⟩ := (memA F).mp hFA
  have hs : (∀ e ∈ F, ∀ i j : Fin n, i < j → i ∉ e → j ∈ e → insert i (e.erase j) ∈ F) := by
    by_contra h
    obtain ⟨G, hg, hgm, hc, hw⟩ := descend n r k F hu hm h
    exact hw.not_ge (hmin G (mem_filter.mpr ⟨(memA G).mpr ⟨hg, hgm⟩, hc.trans heq⟩))
  refine (show X.card ≤ F.card by rw [heq]; exact hmax X hX).trans
    (bound r hr n k hk hn F hu hm hs ?_)
  intro e he hmiss
  have hmatch : (insert e F).HasHypergraphMatching k := by
    by_contra h
    have hi : (insert e F).IsUniform r := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact he
      · exact hu a ha
    have hle := hmax _ ((memA _).mpr ⟨hi, h⟩)
    rw [card_insert_of_notMem hmiss, heq] at hle
    omega
  obtain ⟨M, hM, hc, hd⟩ := hmatch
  have hem : e ∈ M := by
    by_contra h
    exact hm ⟨M, fun a ha => (mem_insert.mp (hM ha)).resolve_left
      (fun h' => h (h' ▸ ha)), hc, hd⟩
  refine ⟨M.erase e, ?_, (card_erase_of_mem hem).trans (by rw [hc]), ?_⟩
  · intro a ha
    obtain ⟨hne, ham⟩ := mem_erase.mp ha
    exact mem_filter.mpr ⟨(mem_insert.mp (hM ham)).resolve_left hne, hd ham hem hne⟩
  · exact hd.mono (by intro a ha; exact (mem_erase.mp ha).2)

end Proof

end OMA.R_Erdos1020_erdos_1020_R1_H2_R3
