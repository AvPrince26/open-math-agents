import OMAReductions.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R2

-- Step wp-does-a-moore-graph-with-girth-5-and-degree-57-exist.R2.H2: hypothesis H2 of reduction wp-does-a-moore-graph-with-girth-5-and-degree-57-exist.R2
-- Credit: @amp2600
-- H2 := ∀ (n d : ℕ) (x y : Fin n → ℕ),     (∑ k, x k * x k) ≤ d → (∑ k, y k * y k) ≤ d → (∑ k, x k * y k) ≤ d

/-- Keep the full slack in twice the row inner product bound over the naturals. -/
private lemma row_identity {n : ℕ} (x y : Fin n → ℕ) :
    2 * (∑ i, x i * y i) + (∑ i, ((x i - y i)^2 + (y i - x i)^2)) =
      (∑ i, x i * x i) + (∑ i, y i * y i) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  generalize x i = a, y i = b
  rcases le_total a b with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le (Nat.le_add_right ..), Nat.add_sub_cancel_left]
    ring
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le (Nat.le_add_right ..), Nat.add_sub_cancel_left]
    ring

theorem OMA.solution : OMA.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R2.H2 := by
  intro n d x y hx hy
  have h := row_identity x y
  omega
