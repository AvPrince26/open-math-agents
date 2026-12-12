import OMAReductions.R_Erdos101_erdos_101_R27

namespace OMA.R_Erdos101_erdos_101_R27_H2_R1

open EuclideanGeometry SimpleGraph OMA.R_Erdos101_erdos_101_R27
open scoped Classical

/-- Elementary counting task. Each supporting line contributes at most
four triples, and the supporting lines have disjoint sets of pairs. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ G : SimpleGraph ↥S,
    (∀ x y : ↥S, G.Adj x y ↔ x ≠ y ∧ ∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²), x.val ∈ L ∧ y.val ∈ L) →
    ((G.cliqueFinset 3).filter (fun t => ∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²), ∀ x ∈ t, x.val ∈ L)).card ≤ S.card ^ 2

/-- Geometric task. Count genuine triangles with two extra points on
each of their three side lines, without assuming any density or partition. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    ∀ G : SimpleGraph ↥S,
    (∀ x y : ↥S, G.Adj x y ↔ x ≠ y ∧ ∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²), x.val ∈ L ∧ y.val ∈ L) →
    (((G.cliqueFinset 3).filter (fun t => ¬ (∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²), ∀ x ∈ t, x.val ∈ L))).card : ℝ) ≤
      δ * (S.card : ℝ) ^ 3

lemma packing (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (hb : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (ε : ℝ) (hd : ε * (S.card : ℝ) ^ 2 < (B.card : ℝ))
    (G : SimpleGraph ↥S)
    (hg : ∀ x y : ↥S, G.Adj x y ↔ x ≠ y ∧ ∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²), x.val ∈ L ∧ y.val ∈ L) :
    G.FarFromTriangleFree ε := by
  have ex : ∀ L ∈ B, ∃ t : Finset ↥S, t.card = 3 ∧ ∀ x ∈ t, x.val ∈ L := by
    intro L hl
    let u := S.filter (fun p => p ∈ L)
    have hu : (u.subtype (· ∈ S)).card = 4 := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem (fun _ h => (Finset.mem_filter.mp h).1)]
      exact four_points (hb L hl)
    obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq (show 3 ≤ _ from (show 3 ≤ 4 by decide).trans hu.ge)
    exact ⟨t, hc, fun x hx => (Finset.mem_filter.mp (Finset.mem_subtype.mp (ht hx))).2⟩
  choose! f hf hm using ex
  have uniq : ∀ L ∈ B, ∀ M ∈ B, ∀ x ∈ f L, x ∈ f M →
      ∀ y ∈ f L, y ∈ f M → x ≠ y → L = M := by
    intro L hl M hM x hx hx' y hy hy' hne
    have ne : x.val ≠ y.val := fun e => hne (Subtype.ext e)
    exact (line_through (hb L hl) (hm L hl x hx) (hm L hl y hy) ne).symm.trans
      (line_through (hb M hM) (hm M hM x hx') (hm M hM y hy') ne)
  apply farFromTriangleFree_of_disjoint_triangles (B.image f)
  · intro t ht
    obtain ⟨L, hl, rfl⟩ := Finset.mem_image.mp ht
    refine mem_cliqueFinset_iff.mpr ⟨?_, hf L hl⟩
    intro x hx y hy ne
    exact (hg x y).mpr ⟨ne, L, hb L hl, hm L hl x hx, hm L hl y hy⟩
  · intro t ht u hu ne
    obtain ⟨L, hl, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hu
    intro x hx y hy
    by_contra h
    exact ne (congrArg f (uniq L hl M hM x hx.1 hx.2 y hy.1 hy.2 h))
  · have inj : Set.InjOn f (B : Set (AffineSubspace ℝ ℝ²)) := by
      intro L hl M hM e
      obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp
        (show 1 < (f L).card by rw [hf L hl]; decide)
      exact uniq L hl M hM x hx (e ▸ hx) y hy (e ▸ hy) ne
    rw [Finset.card_image_of_injOn inj, Fintype.card_coe, Nat.cast_pow]
    exact hd.le

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R27.H2 := by
  intro h1 h2 ε he _
  let d := triangleRemovalBound ε
  have hp : 0 < d / 2 := half_pos (triangleRemovalBound_pos he)
  obtain ⟨N, hn⟩ := h2 (d / 2) hp
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (d / 2))
  refine ⟨max N m, ?_⟩
  intro S PL PR C B B' hs cap hb _ hd
  have large : 1 / (d / 2) < (S.card : ℝ) :=
    hm.trans_le (Nat.cast_le.mpr (le_of_max_le_right hs))
  have pos : 0 < (S.card : ℝ) := lt_trans (by positivity) large
  have small : (S.card : ℝ) ^ 2 < d / 2 * (S.card : ℝ) ^ 3 := by
    have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp large) (pow_pos pos 2)
    linarith only [h]
  let G : SimpleGraph ↥S := {
    Adj x y := x ≠ y ∧ ∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²), x.val ∈ L ∧ y.val ∈ L
    symm := by
      constructor
      rintro x y ⟨h, L, hl, hx, hy⟩
      exact ⟨h.symm, L, hl, hy, hx⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hg : ∀ x y : ↥S, G.Adj x y ↔ x ≠ y ∧ ∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²), x.val ∈ L ∧ y.val ∈ L :=
    fun _ _ => Iff.rfl
  clear_value G
  let flat := fun t : Finset ↥S => ∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²), ∀ x ∈ t, x.val ∈ L
  have low := (packing S B (fun L hl => (hb L).mp hl) ε hd G hg).le_card_cliqueFinset
  rw [Fintype.card_coe] at low
  have a : (((G.cliqueFinset 3).filter flat).card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    exact_mod_cast h1 S G hg
  have b := hn S (le_of_max_le_left hs) cap G hg
  have eq := Finset.card_filter_add_card_filter_not (s := G.cliqueFinset 3) flat
  have er := congrArg (Nat.cast : ℕ → ℝ) eq
  rw [Nat.cast_add] at er
  exfalso
  change d * (S.card : ℝ) ^ 3 ≤ _ at low
  linarith only [a, b, er, low, small]

end OMA.R_Erdos101_erdos_101_R27_H2_R1
