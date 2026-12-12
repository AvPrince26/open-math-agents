import OMAReductions.R_Erdos101_erdos_101_R32

namespace OMA.R_Erdos101_erdos_101_R32_H2_R1

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R32
open scoped Classical

/-- Heredity of exact four-point traces under restriction. -/
def H1 : Prop :=
  ∀ (S T : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)), T ⊆ S →
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ L ∈ (B.filter fun L => ∀ p ∈ S, p ∈ L → p ∈ T), L ∈ linesWithPointsFor 4 (T : Set ℝ²)

theorem heredity : H1 := by
  intro S T B hT hB L hL
  obtain ⟨hb, ht⟩ := Finset.mem_filter.mp hL
  obtain ⟨⟨p, hp, q, hq, hn, rfl⟩, hc⟩ := hB L hb
  refine ⟨⟨p, ht p hp (left_mem_affineSpan_pair ℝ p q), q,
    ht q hq (right_mem_affineSpan_pair ℝ p q), hn, rfl⟩, ?_⟩
  rw [← hc]
  apply congrArg Set.ncard
  exact Set.Subset.antisymm (fun _ h => ⟨h.1, hT h.2⟩)
    (fun x h => ⟨h.1, ht x h.2 h.1⟩)

/-- Balanced separator problem. The two internal counts omit exactly the lines
meeting both sides. Only one cut with both sides at least a third is needed. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ (T : Finset ℝ²)
    (C : Finset (AffineSubspace ℝ ℝ²)), M ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    (∀ L ∈ C, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    ∃ A D : Finset ℝ², A ⊆ T ∧ D ⊆ T ∧ Disjoint A D ∧
      A.card + D.card = T.card ∧ T.card ≤ 3 * A.card ∧ T.card ≤ 3 * D.card ∧
      (C.card : ℝ) ≤ (((C.filter fun L => ∀ p ∈ T, p ∈ L → p ∈ A)).card : ℝ) + ((C.filter fun L => ∀ p ∈ T, p ∈ L → p ∈ D)).card +
        δ * (T.card : ℝ) ^ 2

lemma nested (S T A : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) :
    ((B.filter fun L => ∀ p ∈ S, p ∈ L → p ∈ T).filter fun L => ∀ p ∈ T, p ∈ L → p ∈ A) ⊆ (B.filter fun L => ∀ p ∈ S, p ∈ L → p ∈ A) := by
  intro L h
  obtain ⟨hL, ha⟩ := Finset.mem_filter.mp h
  obtain ⟨hb, ht⟩ := Finset.mem_filter.mp hL
  exact Finset.mem_filter.mpr ⟨hb, fun p hp hl => ha p (ht p hp hl) hl⟩

/-- Maximize the per-point excess over a quadratic cost plus a linear cost. The latter
forces a large optimizer and cancels under cuts. The former charges every
balanced cut a fixed positive fraction of the squared optimizer size. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R32.H2 := by
  intro hrest hsep ε he _
  obtain ⟨M, hm⟩ := hsep (ε / 10) (by positivity)
  obtain ⟨N, hn⟩ := exists_nat_gt (2 * (M : ℝ) / ε)
  refine ⟨N, ?_⟩
  intro S I B E J hs hnc hb _ hd _ _ _ _ _ _ _
  have hB := fun L (h : L ∈ B) => (hb L).mp h
  let cost (x : ℝ) := ε / 2 * x ^ 2 + ε / 2 * S.card * x
  let f (U : Finset ℝ²) := (((B.filter fun L => ∀ p ∈ S, p ∈ L → p ∈ U)).card : ℝ) - cost U.card
  obtain ⟨T, ht, hmax⟩ := Finset.exists_max_image S.powerset (fun U => f U / U.card)
    ⟨S, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  have hT := Finset.mem_powerset.mp ht
  have pos : 0 < f T := by
    have hspos : 0 < (S.card : ℝ) := by
      have : (N : ℝ) ≤ S.card := by exact_mod_cast hs
      exact lt_of_le_of_lt (by positivity) (hn.trans_le this)
    have hratio : 0 < f T / T.card := by
      apply lt_of_lt_of_le _ (hmax S (Finset.mem_powerset.mpr (Finset.Subset.refl _)))
      apply div_pos _ hspos
      have eq : (B.filter fun L => ∀ p ∈ S, p ∈ L → p ∈ S) = B := by
        exact Finset.filter_true_of_mem fun L _ p hp _ => hp
      unfold f cost
      rw [eq]
      nlinarith
    exact (div_pos_iff.mp hratio).elim And.left (fun h => False.elim
      ((not_lt_of_ge (Nat.cast_nonneg _)) h.2))
  have tpos : 0 < (T.card : ℝ) := by
    by_contra! h
    have z : T.card = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
    have bound := pair_bound (hrest S T B hT hB)
    rw [z] at bound
    have zero : (B.filter fun L => ∀ p ∈ S, p ∈ L → p ∈ T).card = 0 := by omega
    simp [f, cost, z, zero] at pos
  let C := (B.filter fun L => ∀ p ∈ S, p ∈ L → p ∈ T)
  have hC : ∀ L ∈ C, L ∈ linesWithPointsFor 4 (T : Set ℝ²) := hrest S T B hT hB
  have big : M ≤ T.card := by
    have bound : (C.card : ℝ) ≤ (T.card : ℝ) ^ 2 := by
      have aux : C.card ≤ T.card ^ 2 := by
        rw [sq]
        exact le_trans (by omega : C.card ≤ 12 * C.card)
          ((pair_bound hC).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      exact_mod_cast aux
    have scale : 2 * (M : ℝ) < (S.card : ℝ) * ε :=
      (div_lt_iff₀ he).mp (hn.trans_le (by exact_mod_cast hs))
    change 0 < (C.card : ℝ) - cost T.card at pos
    unfold cost at pos
    by_contra! small
    have sm : (T.card : ℝ) < M := by exact_mod_cast small
    nlinarith [mul_le_mul_of_nonneg_right ((show 2 * (T.card : ℝ) ≤ S.card * ε by
      linarith)) (Nat.cast_nonneg (α := ℝ) T.card), mul_nonneg he.le (sq_nonneg (T.card : ℝ))]
  obtain ⟨A, D, ha, hd', _, hadd, h1, h2, cut⟩ :=
    hm T C big (NonCollinearFor.subset (Finset.coe_subset.mpr hT) hnc) hC
  have side (U : Finset ℝ²) (hu : U ⊆ T) (large : T.card ≤ 3 * U.card) :
      (((C.filter fun L => ∀ p ∈ T, p ∈ L → p ∈ U)).card : ℝ) ≤ f T / T.card * U.card + cost U.card := by
    have le : (((C.filter fun L => ∀ p ∈ T, p ∈ L → p ∈ U)).card : ℝ) ≤ ((B.filter fun L => ∀ p ∈ S, p ∈ L → p ∈ U)).card := by
      exact_mod_cast Finset.card_le_card (nested S T U B)
    have opt := hmax U (Finset.mem_powerset.mpr (hu.trans hT))
    have up : 0 < (U.card : ℝ) := by
      have : (T.card : ℝ) ≤ 3 * U.card := by exact_mod_cast large
      linarith
    have opt' : f U ≤ f T / T.card * U.card := (div_le_iff₀ up).mp opt
    unfold f at opt' ⊢
    linarith only [opt', le]
  have sum : (A.card : ℝ) + D.card = T.card := by exact_mod_cast hadd
  have a : (T.card : ℝ) ≤ 3 * A.card := by exact_mod_cast h1
  have d : (T.card : ℝ) ≤ 3 * D.card := by exact_mod_cast h2
  have gap : cost A.card + cost D.card + ε / 10 * (T.card : ℝ)^2 < cost T.card := by
    have prod := mul_le_mul a d (Nat.cast_nonneg _) (by positivity)
    unfold cost
    rw [← sum] at prod ⊢
    rw [← sum] at tpos
    nlinarith only [mul_le_mul_of_nonneg_left prod he.le,
      mul_pos he (sq_pos_of_pos tpos)]
  have identity : f T = (C.card : ℝ) - cost T.card := rfl
  have split : f T / T.card * A.card + f T / T.card * D.card = f T := by
    rw [← mul_add, sum, div_mul_cancel₀ _ tpos.ne']
  linarith only [side A ha h1, side D hd' h2, split, gap, identity, cut]

end OMA.R_Erdos101_erdos_101_R32_H2_R1
