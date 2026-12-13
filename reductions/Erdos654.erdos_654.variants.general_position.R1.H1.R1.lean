import OMAReductions.R_Erdos654_erdos_654_variants_general_position_R1

namespace OMA.R_Erdos654_erdos_654_variants_general_position_R1_H1_R1

open Filter Finset EuclideanGeometry

/-- Elementary geometry. Two different unordered bases reflected across the same
line form an isosceles trapezoid (or four collinear points). -/
def H1 : Prop :=
  ∀ A : Finset ℝ², InGeneralPosition (A : Set ℝ²) →
    ∀ q ∈ A.offDiag, #(A.offDiag.filter fun p =>
        dist q.1 p.1 = dist q.1 p.2 ∧ dist q.2 p.1 = dist q.2 p.2) ≤ 2

/-- Open case. Almost every segment serves both as a base and as an axis.
Show that at some center linearly many occupied circles fail to be triples. -/
def H2 : Prop :=
  ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n →
    InGeneralPosition (A : Set ℝ²) →
    (#(A.offDiag.filter fun p => #(A.filter fun x => dist x p.1 = dist x p.2) ≤ 1) : ℝ) < ε * (n : ℝ)^2 →
    (#(A.offDiag.filter fun q => #(A.offDiag.filter fun p =>
        dist q.1 p.1 = dist q.1 p.2 ∧ dist q.2 p.1 = dist q.2 p.2) = 0) : ℝ) < ε * (n : ℝ)^2 →
    ∃ x ∈ A, ε * (n : ℝ) ≤ (#(((A.erase x).image fun y => dist y x).filter fun r =>
         #((A.erase x).filter fun y => dist y x = r) ≤ 2) : ℝ)

lemma reverse_count (A : Finset ℝ²)
    (h : ∀ q ∈ A.offDiag, #(A.offDiag.filter fun p =>
        dist q.1 p.1 = dist q.1 p.2 ∧ dist q.2 p.1 = dist q.2 p.2) ≤ 2) :
    #(A.offDiag.filter fun q => #(A.offDiag.filter fun p =>
        dist q.1 p.1 = dist q.1 p.2 ∧ dist q.2 p.1 = dist q.2 p.2) = 0) ≤
      #(A.offDiag.filter fun p => #(A.filter fun x => dist x p.1 = dist x p.2) ≤ 1) := by
  classical
  let B := fun p : ℝ² × ℝ² => A.filter fun x => dist x p.1 = dist x p.2
  have swap : ∑ q ∈ A.offDiag, #(A.offDiag.filter fun p =>
        dist q.1 p.1 = dist q.1 p.2 ∧ dist q.2 p.1 = dist q.2 p.2) =
      ∑ p ∈ A.offDiag, #((B p).offDiag) := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    have e : A.offDiag.filter (fun q => dist q.1 p.1 = dist q.1 p.2 ∧ dist q.2 p.1 = dist q.2 p.2) = (B p).offDiag := by
      ext q
      simp only [mem_filter, mem_offDiag, B]
      tauto
    rw [← e, card_filter]
  have lo : ∑ _p ∈ A.offDiag, 2 ≤
      (∑ p ∈ A.offDiag, #((B p).offDiag)) +
      2 * #(A.offDiag.filter fun p => #(A.filter fun x => dist x p.1 = dist x p.2) ≤ 1) := by
    rw [card_filter, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro p _
    rw [offDiag_card]
    change 2 ≤ #(B p) * #(B p) - #(B p) + 2 * (if #(B p) ≤ 1 then 1 else 0)
    split_ifs with hp
    · omega
    · have hm := Nat.mul_le_mul_right #(B p) (show 2 ≤ #(B p) by omega)
      omega
  have hi : (∑ q ∈ A.offDiag, #(A.offDiag.filter fun p =>
        dist q.1 p.1 = dist q.1 p.2 ∧ dist q.2 p.1 = dist q.2 p.2)) +
      2 * #(A.offDiag.filter fun q => #(A.offDiag.filter fun p =>
        dist q.1 p.1 = dist q.1 p.2 ∧ dist q.2 p.1 = dist q.2 p.2) = 0) ≤
      ∑ _q ∈ A.offDiag, 2 := by
    rw [card_filter, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    have := h q hq
    split_ifs <;> omega
  rw [swap] at hi
  omega

lemma shell_count (A : Finset ℝ²) (hg : InGeneralPosition (A : Set ℝ²))
    (x : ℝ²) (hx : x ∈ A) :
    #A - 1 + #(((A.erase x).image fun y => dist y x).filter fun r =>
         #((A.erase x).filter fun y => dist y x = r) ≤ 2) ≤ 3 * distinctDistancesFrom A x := by
  have hf : ∀ r : ℝ, #((A.erase x).filter fun y => dist y x = r) ≤ 3 := by
    intro r
    by_contra! h4
    obtain ⟨T, hT, ht⟩ := exists_subset_card_eq h4
    refine hg.2 (T : Set ℝ²) (fun y hy => ?_) (by rw [Set.ncard_coe_finset, ht])
      ⟨x, r, fun y hy => (mem_filter.1 (hT (mem_coe.1 hy))).2⟩
    exact mem_of_mem_erase (mem_filter.1 (hT (mem_coe.1 hy))).1
  have he : #A - 1 = ∑ r ∈ ((A.erase x).image fun y => dist y x), #((A.erase x).filter fun y => dist y x = r) := by
    rw [← card_erase_of_mem hx]
    exact card_eq_sum_card_image _ _
  have ed : distinctDistancesFrom A x = #((A.erase x).image fun y => dist y x) := by
    unfold distinctDistancesFrom
    congr 1
    ext r
    simp
  rw [ed, he, card_filter, ← sum_add_distrib]
  calc
    _ ≤ ∑ _r ∈ ((A.erase x).image fun y => dist y x), 3 := by
      apply sum_le_sum
      intro r _
      have := hf r
      split_ifs <;> omega
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

theorem main : H1 → H2 → OMA.R_Erdos654_erdos_654_variants_general_position_R1.H1 := by
  intro h₁ h₂
  obtain ⟨ε, hε, hev⟩ := h₂
  refine ⟨ε, hε, ε / 6, by positivity, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  filter_upwards [hev, eventually_gt_atTop N] with n hn hnN A ha hg hd
  have hu := reverse_count A (h₁ A hg)
  obtain ⟨x, hx, hs⟩ := hn A ha hg hd (lt_of_le_of_lt (Nat.cast_le.mpr hu) hd)
  refine ⟨x, hx, ?_⟩
  have ht := shell_count A hg x hx
  rw [ha] at ht
  have hn1 : 1 ≤ n := by omega
  have hr := (Nat.cast_le (α := ℝ)).mpr ht
  push_cast [Nat.cast_sub hn1] at hr
  have hl : 2 / ε < (n : ℝ) := hN.trans (by exact_mod_cast hnN)
  rw [div_lt_iff₀ hε] at hl
  linarith

end OMA.R_Erdos654_erdos_654_variants_general_position_R1_H1_R1
