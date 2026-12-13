import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R1

namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1

open Filter SimpleGraph
open scoped Classical

/-- For a nontrivial tree the vertices of degree at most one are precisely leaves. -/
def H1 : Prop := ∀ (k : ℕ) (G : SimpleGraph (Fin k)), G.IsTree →
  (k ≤ 12 * (Finset.univ.filter fun v => G.degree v ≤ 1).card) ∨ (3 * k ≤ 4 * (Finset.univ.filter fun v => G.degree v = 2).card)

theorem degree_dichotomy : H1 := by
  intro k G ht
  have h := Finset.sum_le_sum (s := Finset.univ)
    (f := fun _ : Fin k => 3)
    (g := fun v => G.degree v + 3 * (if G.degree v ≤ 1 then 1 else 0) +
      (if G.degree v = 2 then 1 else 0)) (by
        intro v _
        split_ifs <;> omega)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    G.sum_degrees_eq_twice_card_edges] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.sum_filter, mul_one] at h
  have he := ht.card_edgeFinset
  rw [Fintype.card_fin] at he
  omega

/-- Packing with a linear supply of medium trees with many pendant edges. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
      (∀ k ∈ S, 1 ≤ k ∧ k ≤ n ∧ (T k).IsTree) →
      (∀ k ∈ S, ((T k).maxDegree : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ)) →
      (∑ k ∈ S, (T k).edgeFinset.card) ≤
        (⊤ : SimpleGraph (Fin n)).edgeFinset.card →
      5 * n ≤ 16 * ((S.filter (fun k => n ≤ 8 * k ∧ 8 * k ≤ 7 * n)).filter
        (fun k => 
          k ≤ 12 * (Finset.univ.filter fun v => (T k).degree v ≤ 1).card)).card →
        Erdos743.IsPacking n (S : Set ℕ) T

/-- Packing with a linear supply of medium trees dominated by degree-two vertices. -/
def H3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
      (∀ k ∈ S, 1 ≤ k ∧ k ≤ n ∧ (T k).IsTree) →
      (∀ k ∈ S, ((T k).maxDegree : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ)) →
      (∑ k ∈ S, (T k).edgeFinset.card) ≤
        (⊤ : SimpleGraph (Fin n)).edgeFinset.card →
      5 * n ≤ 16 * ((S.filter (fun k => n ≤ 8 * k ∧ 8 * k ≤ 7 * n)).filter
        (fun k => 
          3 * k ≤ 4 * (Finset.univ.filter fun v => (T k).degree v = 2).card)).card →
        Erdos743.IsPacking n (S : Set ℕ) T

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1.H1 := by
  rintro hd ⟨a, ha, pa⟩ ⟨b, hb, pb⟩
  refine ⟨min a b, lt_min ha hb, ?_⟩
  filter_upwards [pa, pb, eventually_ge_atTop 1] with n hpa hpb hn
  intro S T ht hdeg he hm
  have weaken (c : ℝ) (hc : min a b ≤ c) (k : ℕ) (hk : k ∈ S) :
      ((T k).maxDegree : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ) :=
    (hdeg k hk).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (by positivity))
      (Real.log_nonneg (by exact_mod_cast hn)))
  let M := S.filter (fun k => n ≤ 8 * k ∧ 8 * k ≤ 7 * n)
  let A := M.filter (fun k => k ≤ 12 * (Finset.univ.filter fun v => (T k).degree v ≤ 1).card)
  let B := M.filter (fun k => 3 * k ≤ 4 * (Finset.univ.filter fun v => (T k).degree v = 2).card)
  have cover : M ⊆ A ∪ B := by
    intro k hk
    rcases hd k (T k) (ht k (Finset.mem_filter.mp hk).1).2.2 with h | h
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hk, h⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hk, h⟩))
  have hc := (Finset.card_le_card cover).trans (Finset.card_union_le A B)
  change 5 * n ≤ 8 * M.card at hm
  by_cases h : 5 * n ≤ 16 * A.card
  · exact hpa S T ht (weaken a (min_le_left _ _)) he h
  · have h' : 5 * n ≤ 16 * B.card := by omega
    exact hpb S T ht (weaken b (min_le_right _ _)) he h'

end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1
