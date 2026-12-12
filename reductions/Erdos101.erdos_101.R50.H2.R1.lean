import OMAReductions.R_Erdos101_erdos_101_R50

namespace OMA.R_Erdos101_erdos_101_R50_H2_R1

open EuclideanGeometry
open scoped Classical

/-- A pencil of four-point lines uses three distinct other points per line. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ p ∈ S, 3 * (B.filter (fun L => p ∈ L)).card ≤ S.card - 1

/-- Local sparsity. Only one point with a small pencil is needed in each large set. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ S : Finset ℝ²,
    M ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∃ p ∈ S, ∀ B : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ δ * S.card

lemma survives (S : Finset ℝ²) (p : ℝ²) (L : AffineSubspace ℝ ℝ²)
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hp : p ∉ L) :
    L ∈ linesWithPointsFor 4 (S.erase p : Set ℝ²) := by
  obtain ⟨⟨a, ha, b, hb, hab, e⟩, hc⟩ := h
  have haL : a ∈ L := e ▸ left_mem_affineSpan_pair ℝ a b
  have hbL : b ∈ L := e ▸ right_mem_affineSpan_pair ℝ a b
  have ne : ∀ x ∈ L, x ≠ p := fun x hx he => hp (he ▸ hx)
  refine ⟨⟨a, Finset.mem_erase.mpr ⟨ne a haL, ha⟩, b,
    Finset.mem_erase.mpr ⟨ne b hbL, hb⟩, hab, e⟩, ?_⟩
  have eq : (L : Set ℝ²) ∩ (S.erase p : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext x
    exact ⟨fun h => ⟨h.1, (Finset.mem_erase.mp h.2).2⟩,
      fun h => ⟨h.1, Finset.mem_erase.mpr ⟨ne x h.1, h.2⟩⟩⟩
  rw [eq]
  exact hc

/-- Charge each line to the first of its four points deleted. The final
small sets cost at most M per deletion. -/
lemma peel (h1 : H1) (δ : ℝ) (hd : 0 < δ) (M : ℕ)
    (weak : ∀ S : Finset ℝ², M ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ∃ p ∈ S, ∀ B : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ δ * S.card)
    (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (cap : NonCollinearFor 5 (S : Set ℝ²))
    (valid : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (B.card : ℝ) ≤ (δ * S.card + M) * S.card := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨p, hp, cost⟩ : ∃ p ∈ S,
          ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ δ * S.card + M := by
        by_cases hm : M ≤ S.card
        · obtain ⟨p, hp, hw⟩ := weak S hm cap
          exact ⟨p, hp, (hw B valid).trans (le_add_of_nonneg_right (by positivity))⟩
        · obtain ⟨p, hp⟩ := hs
          have hb := h1 S B valid p hp
          refine ⟨p, hp, le_trans ?_ (le_add_of_nonneg_left (by positivity))⟩
          exact_mod_cast (show (B.filter (fun L => p ∈ L)).card ≤ M by omega)
      have sub : (S.erase p : Set ℝ²) ⊆ S := Finset.erase_subset p S
      have recB := ih (S.erase p) (Finset.erase_ssubset hp)
        (B.filter (fun L => p ∉ L)) (NonCollinearFor.subset sub cap)
        (fun L h => survives S p L (valid L (Finset.mem_filter.mp h).1)
          (Finset.mem_filter.mp h).2)
      have le : ((S.erase p).card : ℝ) ≤ S.card :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset p S))
      have eq : ((S.erase p).card : ℝ) + 1 = S.card := by
        exact_mod_cast Finset.card_erase_add_one hp
      have split := Finset.card_filter_add_card_filter_not (s := B) (fun L => p ∈ L)
      calc
        (B.card : ℝ) = _ := congrArg (fun n : ℕ => (n : ℝ)) split.symm
        _ ≤ (δ * S.card + M) + (δ * S.card + M) * (S.erase p).card := by
          rw [Nat.cast_add]
          exact add_le_add cost (recB.trans (mul_le_mul_of_nonneg_right
            (add_le_add_left (mul_le_mul_of_nonneg_left le hd.le) _) (by positivity)))
        _ = _ := by rw [← eq]; ring
    · have hb := R_Erdos101_erdos_101_R50.pair_bound valid
      rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty] at hb
      rw [show B.card = 0 by omega, Nat.cast_zero]
      positivity

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R50.H2 := by
  intro h1 h2 ε he _
  have hd := half_pos he
  obtain ⟨M, hw⟩ := h2 (ε / 2) hd
  obtain ⟨N, hn⟩ := exists_nat_gt ((M : ℝ) / (ε / 2))
  refine ⟨N, ?_⟩
  intro S B large cap hB _ dense _
  have hm : (M : ℝ) ≤ (S.card : ℝ) * (ε / 2) :=
    (div_le_iff₀ hd).mp (hn.le.trans (Nat.cast_le.mpr large))
  apply dense.not_ge
  exact (peel h1 _ hd M hw S B cap (fun L h => (hB L).mp h)).trans (by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end OMA.R_Erdos101_erdos_101_R50_H2_R1
