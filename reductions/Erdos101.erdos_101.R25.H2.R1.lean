import OMAReductions.R_Erdos101_erdos_101_R25

namespace OMA.R_Erdos101_erdos_101_R25_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Triangle removal in the shadow graph. The blocks give edge-disjoint triangles,
so removing all triangles costs at least one edge per block. Of the resulting
cubic number of ordered triangles only O(n²) lie within a single block.
The ambient size n allows isolated vertices. -/
def H1 : Prop :=
  ∀ d : ℝ, 0 < d → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (V I : Type) (U : Finset V) (F : Finset I) (E : I → Finset V) (n : ℕ),
      N ≤ n → U.card ≤ n → d * (n : ℝ)^2 ≤ (F.card : ℝ) →
      (∀ i ∈ F, E i ⊆ U ∧ (E i).card = 3) →
      (∀ i ∈ F, ∀ j ∈ F, ∀ x ∈ E i, ∀ y ∈ E i, x ≠ y → x ∈ E j → y ∈ E j → i = j) →
      c * (n : ℝ)^3 ≤ (((U ×ˢ (U ×ˢ U)).filter fun t =>
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
        ∃ i ∈ F, ∃ j ∈ F, ∃ k ∈ F, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
          t.1 ∈ E i ∧ t.2.1 ∈ E i ∧ t.2.1 ∈ E j ∧ t.2.2 ∈ E j ∧ t.2.2 ∈ E k ∧ t.1 ∈ E k).card : ℝ)

/-- Geometric subproblem: ordered triangles with two extra points on each
extended side (nine distinct points in total) have vanishing cubic density. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    (((S ×ˢ (S ×ˢ S)).filter fun t =>
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
      (line[ℝ, t.1, t.2.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∀ p : ℝ², p ∈ line[ℝ, t.1, t.2.1] → p ∈ line[ℝ, t.2.1, t.2.2] → p = t.2.1) ∧
      (line[ℝ, t.2.1, t.2.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∀ p : ℝ², p ∈ line[ℝ, t.2.1, t.2.2] → p ∈ line[ℝ, t.2.2, t.1] → p = t.2.2) ∧
      (line[ℝ, t.2.2, t.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∀ p : ℝ², p ∈ line[ℝ, t.2.2, t.1] → p ∈ line[ℝ, t.1, t.2.1] → p = t.1)).card : ℝ) < c * (S.card : ℝ)^3

open OMA.R_Erdos101_erdos_101_R25 in
lemma meet_of_sides {S : Finset ℝ²} {L M : AffineSubspace ℝ ℝ²}
    {x y z : ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hM : M ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hne : L ≠ M)
    (hxy : x ≠ y) (hyz : y ≠ z) (hx : x ∈ L) (hy : y ∈ L)
    (hy' : y ∈ M) (hz : z ∈ M) : (line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∀ p : ℝ², p ∈ line[ℝ, x, y] → p ∈ line[ℝ, y, z] → p = y) := by
  rw [line_through hL hx hy hxy, line_through hM hy' hz hyz]
  refine ⟨hL, ?_⟩
  intro p hp hq
  by_contra h
  exact hne ((line_through hL hp hy h).symm.trans (line_through hM hq hy' h))

lemma unpack {α : Type} {P : α → Prop} {d : DecidablePred P} {U : Finset α} {x : α}
    (h : x ∈ @Finset.filter α P d U) : x ∈ U ∧ P x := by
  letI := d
  exact Finset.mem_filter.mp h

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R25.H2 := by
  intro removal sparse ε hε _
  obtain ⟨c, hc, N, many⟩ := removal (ε / 8) (by positivity)
  obtain ⟨M, few⟩ := sparse c hc
  refine ⟨max N M, ?_⟩
  intro S SA SB B F hn hfive hB _ _ _ hsub _ hF hd _ _ _ _ hblocks _ _ _
  let E := fun L : AffineSubspace ℝ ℝ² => SB.filter (fun p => p ∈ L)
  have rich : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L h => (hB L).mp (hF h)
  have lower := many ℝ² (AffineSubspace ℝ ℝ²) SB F E S.card
    (le_trans (le_max_left _ _) hn) (Finset.card_le_card hsub) hd
    (fun L h => ⟨Finset.filter_subset _ _, (hblocks L h).2⟩) (by
      intro i hi j hj x hx y hy hxy hx' hy'
      exact (R_Erdos101_erdos_101_R25.line_through (rich i hi)
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy).symm.trans
        (R_Erdos101_erdos_101_R25.line_through (rich j hj)
          (Finset.mem_filter.mp hx').2 (Finset.mem_filter.mp hy').2 hxy))
  apply (not_lt_of_ge lower)
  refine lt_of_le_of_lt ?_ (few S (le_trans (le_max_right _ _) hn) hfive)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  rintro ⟨x,y,z⟩ ht
  obtain ⟨hm, hxy, hyz, hzx, i, hi, j, hj, k, hk, hij, hjk, hki,
    xi, yi, yj, zj, zk, xk⟩ := unpack ht
  have side : ∀ {p : ℝ²} {L : AffineSubspace ℝ ℝ²}, p ∈ E L → p ∈ L :=
    fun h => (Finset.mem_filter.mp h).2
  refine Finset.mem_filter.mpr ⟨?_, hxy, hyz, hzx,
    meet_of_sides (rich i hi) (rich j hj) hij hxy hyz (side xi) (side yi) (side yj) (side zj),
    meet_of_sides (rich j hj) (rich k hk) hjk hyz hzx (side yj) (side zj) (side zk) (side xk),
    meet_of_sides (rich k hk) (rich i hi) hki hzx hxy (side zk) (side xk) (side xi) (side yi)⟩
  exact Finset.product_subset_product hsub (Finset.product_subset_product hsub hsub) hm

end OMA.R_Erdos101_erdos_101_R25_H2_R1
