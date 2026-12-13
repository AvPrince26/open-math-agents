import OMAReductions.R_Erdos917_erdos_917_parts_ii_R1

namespace OMA.R_Erdos917_erdos_917_parts_ii_R1_H2_R1

open Finset
open scoped Classical

-- A hereditary degree bound with an additive error measured in the ambient order.
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
    (¬ ∃ f : Fin n → Fin 5, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) →
    (∃ f : Fin n → Fin 6, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) →
    (∀ u v : Fin n, G.Adj u v →
      ∃ f : Fin n → Fin 5, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y) →
    ∀ S : Finset (Fin n), S.Nonempty → ∃ v ∈ S,
      2 * m * (S.filter fun w => G.Adj v w).card ≤ m * S.card + n

-- Balanced bicliques with bounded deficit, allowing a parity correction.
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ G : SimpleGraph (Fin n),
    (∀ v : Fin n, ∃ w : Fin n, G.Adj v w) ∧
    (¬ ∃ f : Fin n → Fin 5, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
    (∃ f : Fin n → Fin 6, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
    (∀ u v : Fin n, G.Adj u v →
      ∃ f : Fin n → Fin 5, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y) ∧
    ∃ A B : Finset (Fin n), A.card = B.card ∧ n ≤ 2 * A.card + 8 ∧
      ∀ x ∈ A, ∀ y ∈ B, G.Adj x y

theorem main : H1 → H2 → OMA.R_Erdos917_erdos_917_parts_ii_R1.H2 := by
  intro h₁ h₂
  constructor
  · intro m hm
    obtain ⟨N, hN⟩ := h₁ m hm
    refine ⟨max N m, ?_⟩
    intro n hn G h5 h6 he
    obtain ⟨hnN, hnm⟩ := max_le_iff.mp hn
    have low := hN n hnN G h5 h6 he
    let E := fun S : Finset (Fin n) => (S ×ˢ S).filter fun p => G.Adj p.1 p.2
    have bound (S : Finset (Fin n)) :
        2 * m * (E S).card ≤ m * S.card ^ 2 + 4 * n * S.card := by
      induction S using Finset.strongInductionOn with
      | _ S ih =>
        rcases S.eq_empty_or_nonempty with hs | hs
        · simp [hs, E]
        obtain ⟨v, hv, hd⟩ := low S hs
        let T := S.erase v
        let D := S.filter fun w => G.Adj v w
        have ht := ih T (erase_ssubset hv)
        have hc : T.card + 1 = S.card := card_erase_add_one hv
        have cover : E S ⊆ E T ∪ ({v} ×ˢ D) ∪ (D ×ˢ {v}) := by
          rintro ⟨x,y⟩ hp
          simp only [E, mem_filter, mem_product] at hp
          obtain ⟨⟨hx, hy⟩, ha⟩ := hp
          by_cases h : x = v
          · subst x
            exact mem_union_left _ (mem_union_right _ (mem_product.mpr
              ⟨mem_singleton_self _, mem_filter.mpr ⟨hy, ha⟩⟩))
          by_cases k : y = v
          · subst y
            exact mem_union_right _ (mem_product.mpr
              ⟨mem_filter.mpr ⟨hx, ha.symm⟩, mem_singleton_self _⟩)
          exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
            ⟨mem_product.mpr ⟨mem_erase.mpr ⟨h,hx⟩, mem_erase.mpr ⟨k,hy⟩⟩, ha⟩))
        have count := (card_le_card cover).trans ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _))
        simp only [card_product, card_singleton, one_mul, mul_one] at count
        change 2 * m * D.card ≤ _ at hd
        rw [← hc] at hd ⊢
        nlinarith only [ht, hd, Nat.mul_le_mul_left (2*m) count, hnm]
    simpa [E, ← univ_product_univ, add_mul, pow_two, mul_assoc] using bound univ
  · obtain ⟨N, hN⟩ := h₂
    intro m hm
    refine ⟨max N (4*m), ?_⟩
    intro n hn
    obtain ⟨hnN, hmn⟩ := max_le_iff.mp hn
    obtain ⟨G, hi, h5, h6, he, A, B, hab, hsize, hadj⟩ := hN n hnN
    refine ⟨G, hi, h5, h6, he, ?_⟩
    have dis : Disjoint (A ×ˢ B) (B ×ˢ A) := by
      apply disjoint_left.mpr
      intro p hp hq
      exact (hadj _ (mem_product.mp hp).1 _ (mem_product.mp hq).1).ne rfl
    have sub : (A ×ˢ B) ∪ (B ×ˢ A) ⊆
        univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2) := by
      intro p hp
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hp with h | h
      · exact hadj _ (mem_product.mp h).1 _ (mem_product.mp h).2
      · exact (hadj _ (mem_product.mp h).2 _ (mem_product.mp h).1).symm
    have count := card_le_card sub
    rw [card_union_of_disjoint dis, card_product, card_product, ← hab] at count
    have sq : n^2 ≤ 4*A.card^2 + 16*n := by
      by_cases h : n ≤ 2*A.card
      · nlinarith [Nat.mul_self_le_mul_self h]
      · nlinarith [Nat.mul_le_mul_right (2*A.card) hsize, Nat.mul_le_mul_right n hsize]
    nlinarith only [Nat.mul_le_mul_left m sq, Nat.mul_le_mul_left (2*m) count,
      Nat.mul_le_mul_right n hmn]

end OMA.R_Erdos917_erdos_917_parts_ii_R1_H2_R1
