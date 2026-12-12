import OMAReductions.R_Erdos101_erdos_101_R53

namespace OMA.R_Erdos101_erdos_101_R53_H2_R1

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R53
open scoped Classical

/-- Deleting p destroys exactly its pencil. The five-point exclusion
prevents any new four-point line from appearing. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², NonCollinearFor 5 (T : Set ℝ²) →
    ∀ p ∈ T, ((four_lines_finite (T.erase p)).toFinset).card + (((four_lines_finite T).toFinset.filter fun L => p ∈ L).card) = ((four_lines_finite T).toFinset).card

/-- A local sparsity problem. Only one point needs a small pencil. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∀ T : Finset ℝ², m ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    ∃ p ∈ T, ((((four_lines_finite T).toFinset.filter fun L => p ∈ L).card) : ℝ) < δ * T.card

/-- Maximizing a linear penalty forces every surviving point to have
degree at least ε times the original size. Pair counting then forces
the surviving set itself to be large. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R53.H2 := by
  let blocks := fun U : Finset ℝ² => (four_lines_finite U).toFinset
  let degree := fun (U : Finset ℝ²) (x : ℝ²) => ((blocks U).filter fun L => x ∈ L).card
  intro del sparse ε he _
  obtain ⟨m, hm⟩ := sparse ε he
  obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ) / ε)
  refine ⟨N, ?_⟩
  intro S B large cap spec _ dense _
  have eq : B = blocks S := by
    ext L
    exact (spec L).trans (four_lines_finite S).mem_toFinset.symm
  rw [eq] at dense
  let f : Finset ℝ² → ℝ := fun U => ((blocks U).card : ℝ) - ε * S.card * U.card
  have hs : S ∈ S.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  obtain ⟨T, ht, best⟩ := Finset.exists_max_image S.powerset f ⟨S, hs⟩
  have sub := Finset.mem_powerset.mp ht
  have tc : NonCollinearFor 5 (T : Set ℝ²) :=
    NonCollinearFor.subset (Finset.coe_subset.mpr sub) cap
  have positive : ε * S.card * T.card < ((blocks T).card : ℝ) := by
    have h := best S hs
    dsimp [f] at h
    nlinarith
  have bound := pair_bound (S := T) (B := blocks T)
    (fun _ h => (four_lines_finite T).mem_toFinset.mp h)
  have weak : (blocks T).card ≤ T.card * T.card :=
    le_trans (by omega : (blocks T).card ≤ T.card * (T.card - 1))
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have wr : ((blocks T).card : ℝ) ≤ (T.card : ℝ) * T.card := by exact_mod_cast weak
  have big : ε * S.card < (T.card : ℝ) :=
    lt_of_mul_lt_mul_right (positive.trans_le wr) (by positivity)
  have mt : m ≤ T.card := by
    have ns : (N : ℝ) ≤ S.card := by exact_mod_cast large
    have h := (div_lt_iff₀ he).mp (hN.trans_le ns)
    rw [mul_comm] at h
    exact_mod_cast (h.trans big).le
  obtain ⟨p, hp, low⟩ := hm T mt tc
  have h := best (T.erase p) (Finset.mem_powerset.mpr
    (Finset.Subset.trans (Finset.erase_subset _ _) sub))
  have loss : ((blocks (T.erase p)).card : ℝ) + degree T p = (blocks T).card := by
    exact_mod_cast del T tc p hp
  have size : ((T.erase p).card : ℝ) + 1 = T.card := by
    exact_mod_cast Finset.card_erase_add_one hp
  have ts : (T.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card sub
  dsimp [f] at h
  linarith [mul_le_mul_of_nonneg_left ts he.le, congrArg (fun x : ℝ => ε * S.card * x) size]

end OMA.R_Erdos101_erdos_101_R53_H2_R1
