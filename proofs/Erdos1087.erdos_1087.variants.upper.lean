import FormalConjectures.ErdosProblems.«1087»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/207e1eb6174a4c7633d7edc0d12cc6368f8322f0/proofs/Erdos1087.erdos_1087.variants.upper.lean
/-!
Keep the previous proof's circle intersection and Kővári–Sós–Turán
lemmas. Use one incidence estimate for both patterns of equal distances.
For an ordered pair (z,w), allow the circle around x to have any radius
r(x,z,w). Count points y on it. Setting r to dist z x or dist z w counts
the two types, and each degenerate set produces at least two records.
This gives D² ≤ n³(D + 2n⁴) for the number D of degenerate sets.
Thus D ≤ n³(1 + √(1 + 8n))/2 ≤ 2n^(7/2).
-/

open Filter Asymptotics Finset Erdos1087
open scoped EuclideanGeometry

namespace OMA.E1087

private lemma two_circles (P : Finset ℝ²) {c₁ c₂ : ℝ²} (hc : c₁ ≠ c₂) (r₁ r₂ : ℝ) :
    #(P.filter fun p => dist p c₁ = r₁ ∧ dist p c₂ = r₂) ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := two_lt_card.1 h
  simp only [mem_filter] at ha hb hc'
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
    hc hab ha.2.1 hb.2.1 hc'.2.1 ha.2.2 hb.2.2 hc'.2.2 with h1 | h1
  · exact hac h1.symm
  · exact hbc h1.symm

private lemma card_fp {α β : Type*} (Y : Finset β) (X : Finset α) (q : β → α → Prop)
    [∀ b a, Decidable (q b a)] :
    #((Y ×ˢ X).filter fun p => q p.1 p.2) = ∑ y ∈ Y, #(X.filter fun x => q y x) := by
  rw [card_filter, sum_product]; exact sum_congr rfl fun _ _ => (card_filter _ _).symm

private lemma kst {α β : Type*} [DecidableEq α] (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] (k : ℕ)
    (h : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → #(Y.filter fun y => R x y ∧ R x' y) ≤ k) :
    (∑ y ∈ Y, #(X.filter fun x => R x y)) ^ 2 ≤
      #Y * (∑ y ∈ Y, #(X.filter fun x => R x y) + #X * #X * k) := by
  refine sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left _ ?_)
  have key : ∑ y ∈ Y, #(X.filter fun x => R x y) ^ 2 =
      ∑ x ∈ X, ∑ x' ∈ X, #(Y.filter fun y => R x y ∧ R x' y) := by
    simp only [card_filter, sq, sum_mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_; rw [sum_comm]
    exact sum_congr rfl fun x' _ => sum_congr rfl fun y _ => by
      by_cases h1 : R x y <;> by_cases h2 : R x' y <;> simp [h1, h2]
  have hswap : ∑ y ∈ Y, #(X.filter fun x => R x y) = ∑ x ∈ X, #(Y.filter fun y => R x y) := by
    simp only [card_filter]; rw [sum_comm]
  rw [key, hswap]
  calc _ ≤ ∑ x ∈ X, (#(Y.filter fun y => R x y) + #X * k) := sum_le_sum fun x hx => by
        rw [← add_sum_erase X _ hx]
        refine Nat.add_le_add (le_of_eq (by simp)) ?_
        calc _ ≤ ∑ _ ∈ X.erase x, k := sum_le_sum fun x' hx' => h x hx x' (mem_of_mem_erase hx') (ne_of_mem_erase hx').symm
          _ ≤ #X * k := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ card_erase_le
    _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_assoc]

private noncomputable def records (P : Finset ℝ²) (r : ℝ² → ℝ² × ℝ² → ℝ) :=
  ((((P ×ˢ P) ×ˢ P) ×ˢ P).filter fun t => dist t.1.2 t.2 = r t.2 t.1.1)

/-- A uniform estimate for radii indexed by a center and an arbitrary pair. -/
private lemma records_bound (P : Finset ℝ²) (r : ℝ² → ℝ² × ℝ² → ℝ) :
    #(records P r) ^ 2 ≤ #P ^ 3 * (#(records P r) + 2 * #P ^ 4) := by
  classical
  let Y := (P ×ˢ P) ×ˢ P
  let R (x : ℝ²) (t : (ℝ² × ℝ²) × ℝ²) := dist t.2 x = r x t.1
  have H := kst P Y R (2 * #P ^ 2) fun x _ y _ h => by
    rw [show #(Y.filter fun t => R x t ∧ R y t) =
        ∑ z ∈ P ×ˢ P, #(P.filter fun u => dist u x = r x z ∧ dist u y = r y z) from
      card_fp (P ×ˢ P) P fun z u => dist u x = r x z ∧ dist u y = r y z]
    refine (sum_le_sum fun _ _ => two_circles P h _ _).trans ?_
    rw [sum_const, smul_eq_mul, card_product]
    exact le_of_eq (by ring)
  have E : #(records P r) = ∑ t ∈ Y, #(P.filter fun x => R x t) :=
    card_fp Y P fun t x => R x t
  rw [← E, show #Y = #P ^ 3 by simp [Y]; ring] at H
  exact H.trans_eq (by ring)

private lemma eq_insert4 {S : Finset ℝ²} (hS : #S = 4) {x y z w : ℝ²} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (hw : w ∈ S) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z)
    (hyw : y ≠ w) (hzw : z ≠ w) : ({x, y, z, w} : Finset ℝ²) = S := by
  classical
  refine eq_of_subset_of_card_le (fun p hp => by
    simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) ?_
  rw [hS, card_insert_of_notMem (by simp [hxy, hxz, hxw]), card_insert_of_notMem (by simp [hyz, hyw]), card_pair hzw]

/-- A finite quadratic bound, retaining the linear term in the incidence estimate. -/
lemma degenerate_quadratic (P : Finset ℝ²) :
    degenerateCount P ^ 2 ≤ #P ^ 3 * (degenerateCount P + 2 * #P ^ 4) := by
  classical
  let A := records P (fun x z => dist z.1 x)
  let B := records P (fun _ z => dist z.1 z.2)
  let G : ((ℝ² × ℝ²) × ℝ²) × ℝ² → Finset ℝ² := fun t =>
    {t.2, t.1.2, t.1.1.1, t.1.1.2}
  have H : degenerateCount P * 2 ≤ #(A ∪ B) * 1 := by
    refine card_mul_le_card_mul (fun S t => G t = S) ?_ fun t _ =>
      card_le_one_iff.2 fun hx hy => (mem_filter.1 hx).2.symm.trans (mem_filter.1 hy).2
    intro S hS
    obtain ⟨h1, hrep⟩ := mem_filter.1 hS
    obtain ⟨hSP, hS4⟩ := mem_powersetCard.1 h1
    -- A collision on unordered pairs witnesses the repeated distance.
    let D : Sym2 ℝ² → ℝ := Sym2.lift ⟨dist, dist_comm⟩
    have small : #((S.offDiag.image Sym2.mk.uncurry).image D) <
        #(S.offDiag.image Sym2.mk.uncurry) := by
      rw [image_image, Sym2.card_image_offDiag]
      exact hrep
    obtain ⟨u, hu, v, hv, hne, hdist⟩ := exists_ne_map_eq_of_card_image_lt small
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 hu
    obtain ⟨⟨c, d⟩, hcd, rfl⟩ := mem_image.1 hv
    obtain ⟨ha, hb, hab⟩ := mem_offDiag.1 hab
    obtain ⟨hc, hd, hcd⟩ := mem_offDiag.1 hcd
    change s(a, b) ≠ s(c, d) at hne
    change dist a b = dist c d at hdist
    -- Equal edges sharing x allow the other two endpoints to swap.
    have hiso (x y z : ℝ²) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
        (hyz : y ≠ z) (hxyz : dist x y = dist x z) :
        2 ≤ #((A ∪ B).bipartiteAbove (fun S t => G t = S) S) := by
      have hxy : x ≠ y := fun h => by subst h; rw [dist_self] at hxyz; exact hyz (dist_eq_zero.1 hxyz.symm)
      have hxz : x ≠ z := fun h => by subst h; rw [dist_self] at hxyz; exact hyz (dist_eq_zero.1 hxyz).symm
      obtain ⟨w, hwS, hw⟩ := exists_mem_notMem_of_card_lt_card (show #({x, y, z} : Finset ℝ²) < #S by
        rw [hS4]; exact card_le_three.trans_lt (by norm_num))
      simp only [mem_insert, mem_singleton, not_or] at hw
      have h4 := eq_insert4 hS4 hx hy hz hwS hxy hxz (Ne.symm hw.1)
        hyz (Ne.symm hw.2.1) (Ne.symm hw.2.2)
      have h : dist y x = dist z x := by rw [dist_comm y, dist_comm z, hxyz]
      refine one_lt_card.2 ⟨(((z,w),y),x), ?_, (((y,w),z),x), ?_, by simp [hyz.symm]⟩
      · simp [bipartiteAbove, A, records, G, hSP hx, hSP hy, hSP hz, hSP hwS, h, h4]
      · rw [insert_comm y z] at h4
        simp [bipartiteAbove, A, records, G, hSP hx, hSP hy, hSP hz, hSP hwS, h, h4]
    by_cases hac : a = c
    · subst hac; exact hiso a b d ha hb hd (fun h => by subst h; exact hne rfl) hdist
    by_cases had : a = d
    · subst had; exact hiso a b c ha hb hc (fun h => by subst h; exact hne Sym2.eq_swap) (by rw [hdist, dist_comm])
    by_cases hbc : b = c
    · subst hbc; exact hiso b a d hb ha hd had (by rw [dist_comm, hdist])
    by_cases hbd : b = d
    · subst hbd; exact hiso b a c hb ha hc hac (by rw [dist_comm, hdist, dist_comm])
    -- For disjoint edges, swap the two endpoints defining the radius.
    have h4 := eq_insert4 hS4 ha hb hc hd hab hac had hbc hbd hcd
    refine one_lt_card.2 ⟨(((c,d),b),a), ?_, (((d,c),b),a), ?_, by simp [hcd]⟩
    · simp [bipartiteAbove, B, records, G, hSP ha, hSP hb, hSP hc, hSP hd,
        dist_comm b a, hdist, h4]
    · rw [show ({c,d} : Finset ℝ²) = {d,c} from pair_comm c d] at h4
      simp [bipartiteAbove, B, records, G, hSP ha, hSP hb, hSP hc, hSP hd,
        dist_comm b a, dist_comm d c, hdist, h4]
  have U := card_union_le A B
  -- One of the two radius rules supplies at least D records.
  obtain ⟨r, hr⟩ : ∃ r, degenerateCount P ≤ #(records P r) := by
    rcases le_total #A #B with h | h
    · exact ⟨fun _ z => dist z.1 z.2, show degenerateCount P ≤ #B by omega⟩
    · exact ⟨fun x z => dist z.1 x, show degenerateCount P ≤ #A by omega⟩
  have h := records_bound P r
  rcases le_total (degenerateCount P) (#P ^ 3) with h' | h'
  · rw [sq]
    exact Nat.mul_le_mul h' (Nat.le_add_right ..)
  nlinarith

private lemma degenerate_sq (P : Finset ℝ²) : degenerateCount P ^ 2 ≤ 4 * #P ^ 7 := by
  have H := degenerate_quadratic P
  by_contra! h
  have u : 2 * #P ^ 3 < degenerateCount P := by
    refine lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (lt_of_le_of_lt ?_ h)
    rcases Nat.eq_zero_or_pos #P with z | z
    · simp [z]
    nlinarith [Nat.pow_le_pow_right z (show 6 ≤ 7 by decide)]
  nlinarith [Nat.mul_le_mul_right (degenerateCount P) u.le]

end OMA.E1087

open OMA.E1087 in
theorem OMA.solution : type_of% @Erdos1087.erdos_1087.variants.upper := by
  refine IsBigO.of_bound 2 (Eventually.of_forall fun n => ?_)
  have hfs : f n ≤ Nat.sqrt (4 * n ^ 7) := csSup_le' <| by
    rintro m ⟨P, hP, rfl⟩; exact Nat.le_sqrt'.2 (hP ▸ degenerate_sq P)
  have hf : f n ^ 2 ≤ 4 * n ^ 7 := (Nat.pow_le_pow_left hfs 2).trans (Nat.sqrt_le' _)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : ((n : ℝ) ^ (7 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 7 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn]; norm_num
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn _)]
  refine (pow_le_pow_iff_left₀ (n := 2) (Nat.cast_nonneg _) (by positivity) (by norm_num)).1 ?_
  rw [mul_pow, hpow]; exact_mod_cast (by norm_num [hf] : f n ^ 2 ≤ 4 * n ^ 7)
