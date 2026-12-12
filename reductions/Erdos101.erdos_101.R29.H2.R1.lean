import OMAReductions.R_Erdos101_erdos_101_R29

namespace OMA.R_Erdos101_erdos_101_R29_H2_R1

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R29
open scoped Classical Finset BigOperators

/-- The three other points of each line in a pencil are disjoint across lines. -/
def H1 : Prop :=
  ∀ (S T : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ p : ℝ², 3 * ((((B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ T)).filter fun L => p ∈ L)).card ≤ T.card

theorem pencil_bound : H1 := by
  intro S T B hB p
  let C := (((B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ T)).filter fun L => p ∈ L)
  let F := fun L : AffineSubspace ℝ ℝ² => (S.filter fun x => x ∈ L).erase p
  have mem : ∀ L ∈ C, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ p ∈ L := by
    intro L h
    exact ⟨hB L (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,
      (Finset.mem_filter.mp h).2⟩
  have dis : (C : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
    intro L hL M hM ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hn, hx'⟩ := Finset.mem_erase.mp hx
    have a := line_through (mem L hL).1 (Finset.mem_filter.mp hx').2 (mem L hL).2 hn
    have b := line_through (mem M hM).1
      (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2 (mem M hM).2 hn
    exact ne (a.symm.trans b)
  have sub : C.biUnion F ⊆ T := by
    intro x hx
    obtain ⟨L, hL, h⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hs, hl⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp h).2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2 x hs hl
  calc
    3 * C.card = ∑ _L ∈ C, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ L ∈ C, (F L).card := by
      apply Finset.sum_le_sum
      intro L hL
      dsimp [F]
      apply le_trans _ Finset.pred_card_le_card_erase
      rw [four_points (mem L hL).1]
    _ = (C.biUnion F).card := (Finset.card_biUnion dis).symm
    _ ≤ T.card := Finset.card_le_card sub

/-- In a strictly balanced induced subsystem (every proper nonempty subsystem
has fewer lines per point), find one point with a small pencil. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m : ℕ,
    ∀ (S T : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      T ⊆ S → m ≤ T.card → T.Nonempty →
      (∀ U : Finset ℝ², U ⊂ T → U.Nonempty →
        ((B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ U)).card * T.card < ((B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ T)).card * U.card) →
      ∃ p ∈ T, (((((B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ T)).filter fun L => p ∈ L)).card : ℝ) ≤ δ * T.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R29.H2 := by
  intro pack sparse ε ep _
  obtain ⟨m, hm⟩ := sparse ε ep
  obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ) / ε)
  refine ⟨N, ?_⟩
  intro S B large cap lines _ dense _
  have hb := fun L (h : L ∈ B) => (lines L).mp h
  let k := ε * (S.card : ℝ)
  have mk : (m : ℝ) < k := by
    dsimp [k]
    rw [mul_comm]
    exact (div_lt_iff₀ ep).mp (hN.trans_le (by exact_mod_cast large))
  let good := fun U : Finset ℝ² => k * U.card < (((B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ U)).card : ℝ)
  have gs : good S := by
    have eq : (B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ S) = B := Finset.filter_true_of_mem fun _ _ _ hp _ => hp
    unfold good k
    rw [eq, mul_assoc, ← sq]
    exact dense
  obtain ⟨T, ht, minT⟩ := Finset.exists_min_image (S.powerset.filter good) Finset.card
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), gs⟩⟩
  obtain ⟨ts, gt⟩ := Finset.mem_filter.mp ht
  have sub := Finset.mem_powerset.mp ts
  change k * T.card < (((B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ T)).card : ℝ) at gt
  have small : ∀ U : Finset ℝ², U ⊂ T → (((B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ U)).card : ℝ) ≤ k * U.card := by
    intro U hu
    exact le_of_not_gt fun h => (Finset.card_lt_card hu).not_ge
      (minT U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hu.1.trans sub), h⟩))
  have ne : T.Nonempty := by
    have pos : 0 < ((B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ T)).card := by
      exact_mod_cast (lt_of_le_of_lt (show (0 : ℝ) ≤ k * T.card by unfold k; positivity) gt)
    obtain ⟨L, hl⟩ := Finset.card_pos.mp pos
    obtain ⟨lb, lt⟩ := Finset.mem_filter.mp hl
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (S.filter fun x => x ∈ L).card by
      rw [four_points (hb L lb)]; decide)
    exact ⟨x, lt x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2⟩
  have high : ∀ p ∈ T, k < (((((B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ T)).filter fun L => p ∈ L)).card : ℝ) := by
    intro p hp
    have a := small _ (Finset.erase_ssubset hp)
    have eq : (B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ (T.erase p)) = ((B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ T)).filter fun L => p ∉ L := by
      ext L
      simp only [Finset.mem_filter, Finset.mem_erase]
      have ps := sub hp
      grind
    rw [eq] at a
    have c : ((T.erase p).card : ℝ) + 1 = T.card := by
      exact_mod_cast Finset.card_erase_add_one hp
    have b : (((((B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ T)).filter fun L => p ∈ L)).card : ℝ) +
        ((((B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ T)).filter fun L => p ∉ L).card : ℝ) = ((B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ T)).card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := (B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ T)) (fun L => p ∈ L)
    rw [← c, mul_add, mul_one, ← b] at gt
    linarith
  obtain ⟨q, hq⟩ := (show ∃ q, q ∈ T from id ne)
  have mq : m < ((((B.filter fun L => ∀ x ∈ S, x ∈ L → x ∈ T)).filter fun L => q ∈ L)).card := by exact_mod_cast mk.trans (high q hq)
  have mt : m ≤ T.card := by have := pack S T B hb q; omega
  obtain ⟨p, hp, low⟩ := hm S T B cap hb sub mt ne (by
    intro U hu un
    have a := mul_le_mul_of_nonneg_right (small U hu) (Nat.cast_nonneg (α := ℝ) T.card)
    have b := mul_lt_mul_of_pos_right gt (show (0 : ℝ) < U.card by exact_mod_cast Finset.card_pos.mpr un)
    rw [mul_right_comm k] at a
    exact_mod_cast a.trans_lt b)
  exact (high p hp).not_ge (low.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Finset.card_le_card sub) ep.le))

end OMA.R_Erdos101_erdos_101_R29_H2_R1
