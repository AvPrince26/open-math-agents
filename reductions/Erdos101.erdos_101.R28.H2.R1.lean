import OMAReductions.R_Erdos101_erdos_101_R28

namespace OMA.R_Erdos101_erdos_101_R28_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Ordered linear hypergraph extraction. Partition the order into O(1/ε) equal
blocks. Edges repeating a block consume distinct within-block pairs, and the
remaining edges can be pigeonholed by their four block indices. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (α β : Type) (S : Finset α) (B : Finset β) (f : α → ℝ) (E : β → α → Prop),
      N ≤ S.card → Set.InjOn f (S : Set α) →
      (∀ e ∈ B, (S.filter (E e)).card = 4) →
      (∀ e ∈ B, ∀ g ∈ B, ∀ x y, E e x → E e y → E g x → E g y → x ≠ y → e = g) →
      ε * (S.card : ℝ)^2 < B.card →
      ∃ (a b d : ℝ) (C : Finset β), C ⊆ B ∧
        (∀ e ∈ C, (
          (∃ x ∈ S, E e x ∧ f x < a) ∧
          (∃ x ∈ S, E e x ∧ a ≤ f x ∧ f x < b) ∧
          (∃ x ∈ S, E e x ∧ b ≤ f x ∧ f x < d) ∧
          (∃ x ∈ S, E e x ∧ d ≤ f x))) ∧ δ * (S.card : ℝ)^2 < C.card

/-- Geometric obstruction to a four-strip core. Even allowing arbitrary
subfamilies of transversal lines, some vertex has small degree. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
    ∀ (T : Finset ℝ²) (C : Finset (AffineSubspace ℝ ℝ²)) (c a b d : ℝ),
      T.card ≤ n → T.Nonempty → NonCollinearFor 5 (T : Set ℝ²) →
      (∀ L ∈ C, (
        (∃ x ∈ T, x ∈ L ∧ (x 0 + c * x 1) < a) ∧
        (∃ x ∈ T, x ∈ L ∧ a ≤ (x 0 + c * x 1) ∧ (x 0 + c * x 1) < b) ∧
        (∃ x ∈ T, x ∈ L ∧ b ≤ (x 0 + c * x 1) ∧ (x 0 + c * x 1) < d) ∧
        (∃ x ∈ T, x ∈ L ∧ d ≤ (x 0 + c * x 1)))) →
      ∃ p ∈ T, ((C.filter (fun L => p ∈ L)).card : ℝ) ≤ δ * n

lemma survives {α : Type} [DecidableEq α] {T : Finset α} {f : α → ℝ} {a b d : ℝ}
    {E : α → Prop} {p : α} (h : (
      (∃ x ∈ T, E x ∧ f x < a) ∧
      (∃ x ∈ T, E x ∧ a ≤ f x ∧ f x < b) ∧
      (∃ x ∈ T, E x ∧ b ≤ f x ∧ f x < d) ∧
      (∃ x ∈ T, E x ∧ d ≤ f x))) (hp : ¬ E p) :
    (
      (∃ x ∈ (T.erase p), E x ∧ f x < a) ∧
      (∃ x ∈ (T.erase p), E x ∧ a ≤ f x ∧ f x < b) ∧
      (∃ x ∈ (T.erase p), E x ∧ b ≤ f x ∧ f x < d) ∧
      (∃ x ∈ (T.erase p), E x ∧ d ≤ f x)) := by
  have keep : ∀ x ∈ T, E x → x ∈ T.erase p := by
    intro x hx he
    exact Finset.mem_erase.mpr ⟨fun e => hp (e ▸ he), hx⟩
  obtain ⟨⟨x,hx,ex,ux⟩,⟨y,hy,ey,uy⟩,⟨z,hz,ez,uz⟩,⟨w,hw,ew,uw⟩⟩ := h
  exact ⟨⟨x,keep x hx ex,ex,ux⟩,⟨y,keep y hy ey,ey,uy⟩,
    ⟨z,keep z hz ez,ez,uz⟩,⟨w,keep w hw ew,ew,uw⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R28.H2 := by
  intro extract sparse ε hε _
  obtain ⟨δ,hδ,M,he⟩ := extract ε hε
  obtain ⟨N,hn⟩ := sparse δ hδ
  refine ⟨max M N, ?_⟩
  intro S B c _ _ _ _ hs hnc hb _ hd hi _ _
  have lines := fun L (h : L ∈ B) => (hb L).mp h
  obtain ⟨a,b,d,C,_,hc,large⟩ := he _ _ S B (fun p => p 0 + c * p 1)
    (fun L p => p ∈ L) (le_trans (le_max_left _ _) hs) hi
    (fun L h => R_Erdos101_erdos_101_R28.four_points (lines L h))
    (fun L h K k _ _ u v w t ne =>
      (R_Erdos101_erdos_101_R28.line_through (lines L h) u v ne).symm.trans
        (R_Erdos101_erdos_101_R28.line_through (lines K k) w t ne)) hd
  have low := hn S.card (le_trans (le_max_right _ _) hs)
  have bound : ∀ T : Finset ℝ², T ⊆ S →
      ∀ D : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ D, (
        (∃ x ∈ T, x ∈ L ∧ (x 0 + c * x 1) < a) ∧
        (∃ x ∈ T, x ∈ L ∧ a ≤ (x 0 + c * x 1) ∧ (x 0 + c * x 1) < b) ∧
        (∃ x ∈ T, x ∈ L ∧ b ≤ (x 0 + c * x 1) ∧ (x 0 + c * x 1) < d) ∧
        (∃ x ∈ T, x ∈ L ∧ d ≤ (x 0 + c * x 1)))) →
      (D.card : ℝ) ≤ δ * S.card * T.card := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro sub D hD
      rcases T.eq_empty_or_nonempty with h | h
      · subst T
        have empty : D = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro L hl
          obtain ⟨x,hx,_⟩ := (hD L hl).1
          exact Finset.notMem_empty x hx
        simp [empty]
      obtain ⟨p,hp,deg⟩ := low T D c a b d (Finset.card_le_card sub) h
        (hnc.subset (Finset.coe_subset.mpr sub)) hD
      have rest := ih (T.erase p) (Finset.erase_ssubset hp)
        ((Finset.erase_subset p T).trans sub) (D.filter (fun L => p ∉ L))
        (fun L hl => survives (hD L (Finset.mem_filter.mp hl).1) (Finset.mem_filter.mp hl).2)
      have partition := D.card_filter_add_card_filter_not (fun L => p ∈ L)
      have size : (T.erase p).card + 1 = T.card := Finset.card_erase_add_one hp
      rw [← partition, Nat.cast_add, ← size, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]
      exact add_le_add rest deg
  rw [pow_two, ← mul_assoc] at large
  exact large.not_ge (bound S (by exact fun _ h => h) C hc)

end OMA.R_Erdos101_erdos_101_R28_H2_R1
