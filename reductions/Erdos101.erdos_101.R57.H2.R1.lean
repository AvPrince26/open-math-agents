import OMAReductions.R_Erdos101_erdos_101_R57

/-!
A random four-colouring retains a 4!/4^4 fraction of the blocks in expectation.
Each retained block supplies an edge-disjoint K₄ in the graph joining pairs
in retained blocks. Thus K₄ removal gives H1. H2 concerns the six sides
of a labelled quadrangle, each completed to all four colours on its line.
-/

namespace OMA.R_Erdos101_erdos_101_R57_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Partite supersaturation for a linear family of four-element blocks. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ (V I : Type) (S : Finset V) (B : Finset I) (F : I → Finset V),
      M ≤ S.card →
      (∀ i ∈ B, F i ⊆ S ∧ (F i).card = 4) →
      (∀ i ∈ B, ∀ j ∈ B, ∀ x ∈ F i, ∀ y ∈ F i,
        x ∈ F j → y ∈ F j → x ≠ y → i = j) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      ∃ (c : V → Fin 4) (Q : Finset (Fin 4 → V)),
        δ * (S.card : ℝ) ^ 4 < (Q.card : ℝ) ∧
        ∀ q ∈ Q, (∀ a, q a ∈ S ∧ c (q a) = a) ∧
          ∀ a b : Fin 4, a ≠ b → ∃ i ∈ B,
            q a ∈ F i ∧ q b ∈ F i ∧ ∀ k, ∃ x ∈ F i, c x = k

/-- Uniform sparsity of quadrangles with rainbow completions on every side. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (c : ℝ² → Fin 4) (Q : Finset (Fin 4 → ℝ²)),
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (∀ q ∈ Q, (∀ a, q a ∈ S ∧ c (q a) = a) ∧
        ∀ a b : Fin 4, a ≠ b → ∀ k : Fin 4,
          ∃ x ∈ S, x ∈ line[ℝ, q a, q b] ∧ c x = k) →
      (Q.card : ℝ) ≤ δ * (S.card : ℝ) ^ 4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R57.H2 := by
  intro hcomb hgeom ε hε _
  obtain ⟨δ, hd, M, hm⟩ := hcomb ε hε
  obtain ⟨N, hn⟩ := hgeom δ hd
  refine ⟨max M N, ?_⟩
  intro S B hs hfree hb _ hdense _
  have hL := fun L h => (hb L).mp h
  let F := fun L : AffineSubspace ℝ ℝ² => S.filter (fun x => x ∈ L)
  have hsize : ∀ L ∈ B, F L ⊆ S ∧ (F L).card = 4 := by
    intro L hl
    exact ⟨Finset.filter_subset _ _, R_Erdos101_erdos_101_R57.four_points (hL L hl)⟩
  have hpair : ∀ L ∈ B, ∀ x ∈ F L, ∀ y ∈ F L, x ≠ y → line[ℝ, x, y] = L := by
    intro L hl x hx y hy hxy
    exact R_Erdos101_erdos_101_R57.line_through (hL L hl)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
  obtain ⟨c, Q, hlarge, hQ⟩ := hm _ _ S B F (le_trans (le_max_left _ _) hs) hsize
    (fun i hi j hj x hx y hy hx' hy' hxy =>
      (hpair i hi x hx y hy hxy).symm.trans (hpair j hj x hx' y hy' hxy)) hdense
  apply (not_le_of_gt hlarge)
  apply hn S c Q (le_trans (le_max_right _ _) hs) hfree
  intro q hq
  obtain ⟨hc, he⟩ := hQ q hq
  refine ⟨hc, ?_⟩
  intro a b hab k
  obtain ⟨L, hl, ha, hb', hr⟩ := he a b hab
  obtain ⟨x, hx, hk⟩ := hr k
  have hne : q a ≠ q b := fun e =>
    hab ((hc a).2.symm.trans ((congrArg c e).trans (hc b).2))
  rw [hpair L hl _ ha _ hb' hne]
  exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2, hk⟩

end OMA.R_Erdos101_erdos_101_R57_H2_R1
