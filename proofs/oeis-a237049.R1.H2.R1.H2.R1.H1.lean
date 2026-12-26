import OMAReductions.R_oeis_a237049_R1_H2_R1_H2_R1
open Finset

theorem oma_leaf_oeis_a237049_R1_H2_R1_H2_R1_H1 : ∀ (I : Finset ℕ) (f g : ℕ → ℕ),
    I.card * (∑ x ∈ I, f x ^ 2) < 2 * (∑ x ∈ I, f x)^2 →
    I.card * (∑ x ∈ I, g x ^ 2) < 2 * (∑ x ∈ I, g x)^2 →
    ∃ x ∈ I, 0 < f x ∧ 0 < g x := by
  have half : ∀ (I : Finset ℕ) (f : ℕ → ℕ),
      I.card * (∑ x ∈ I, f x ^ 2) < 2 * (∑ x ∈ I, f x)^2 →
      I.card < 2 * (I.filter (fun x => 0 < f x)).card := by
    intro I f h
    have e1 : ∑ x ∈ I, f x = ∑ x ∈ I.filter (fun x => 0 < f x), f x := by
      rw [sum_filter]; refine sum_congr rfl fun x _ => ?_
      split_ifs with hx <;> omega
    have e2 : ∑ x ∈ I, f x ^ 2 = ∑ x ∈ I.filter (fun x => 0 < f x), f x ^ 2 := by
      rw [sum_filter]; refine sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · rfl
      · simp [show f x = 0 by omega]
    have cs := sq_sum_le_card_mul_sum_sq (s := I.filter (fun x => 0 < f x)) (f := f)
    rw [← e1, ← e2] at cs
    have : I.card * (∑ x ∈ I, f x ^ 2) < (2 * (I.filter (fun x => 0 < f x)).card) *
        (∑ x ∈ I, f x ^ 2) := by
      calc _ < 2 * (∑ x ∈ I, f x)^2 := h
        _ ≤ 2 * ((I.filter (fun x => 0 < f x)).card * ∑ x ∈ I, f x ^ 2) :=
          Nat.mul_le_mul_left 2 cs
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right this
  intro I f g hf hg
  have a := half I f hf
  have b := half I g hg
  by_contra hne
  push Not at hne
  have hd : Disjoint (I.filter (fun x => 0 < f x)) (I.filter (fun x => 0 < g x)) := by
    rw [disjoint_filter]; intro x hx h1 h2; exact absurd (hne x hx h1) (by omega)
  have hu := card_union_of_disjoint hd
  have hs : (I.filter (fun x => 0 < f x)) ∪ (I.filter (fun x => 0 < g x)) ⊆ I := by
    intro x hx; rw [mem_union, mem_filter, mem_filter] at hx; rcases hx with h | h <;> exact h.1
  have := card_le_card hs
  omega
theorem OMA.solution : OMA.R_oeis_a237049_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a237049_R1_H2_R1_H2_R1.H1
  exact oma_leaf_oeis_a237049_R1_H2_R1_H2_R1_H1
