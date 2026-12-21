import OMAReductions.R_Green75_green_75_R1_H2_R1_H2_R1

-- Credit: @AvPrince26
-- Step Green75.green_75.R1.H2.R1.H2.R1.H1 of the merged reduction.

/-!
# A line of discrepancy at most one for points on two lines

Assign their possible intersection to the first line. If that first line
does not work, the points off it have a strict majority of more than one
on the same side. Choose a middle point on the first line. The two middle
ranks among the remaining points both lie on the majority side, so joining
either one to the chosen point gives the same signed count on the first
line. The two signed counts on the remaining points are opposites.
Choose the rank that cancels any excess.

The argument also gives discrepancy at most k+1 with k points outside
the two lines. No restriction on parallelism or the parity of the sizes
of the two parts is needed.
-/

namespace TwoLineMedian
open Green75 Finset

/-- Count the positive and negative values with opposite signs. -/
private noncomputable def gap (S : Finset (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) : ℤ :=
  ((S.filter fun x => 0 < g x).card : ℤ) - (S.filter fun x => g x < 0).card

private lemma split_gap (S : Finset (ℝ × ℝ)) (g : ℝ × ℝ → ℝ)
    (P : ℝ × ℝ → Prop) [DecidablePred P] :
    gap S g = gap (S.filter P) g + gap (S.filter fun x => ¬ P x) g := by
  have aux (Q : ℝ × ℝ → Prop) [DecidablePred Q] :
      ((S.filter P).filter Q).card + ((S.filter fun x => ¬ P x).filter Q).card =
      (S.filter Q).card := by
    simpa only [Finset.filter_filter, and_comm] using (S.filter Q).card_filter_add_card_filter_not P
  unfold gap
  have l := aux (fun x => 0 < g x)
  have r := aux (fun x => g x < 0)
  omega

/-- Label each point by the number of smaller coordinates. The labels
are distinct natural numbers below the cardinality, so none is missing. -/
private lemma rank_realized (S : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (inj : Set.InjOn f S) (k : ℕ) (hk : k < S.card) :
    ∃ v ∈ S, gap S (fun x => f v - f x) = 2 * (k : ℤ) + 1 - S.card := by
  classical
  let L (y : ℝ × ℝ) := S.filter fun x => f x < f y
  let rank (y : ℝ × ℝ) := (L y).card
  have strict {x y} (hx : x ∈ S) (h : f x < f y) : rank x < rank y := by
    apply Finset.card_lt_card
    refine ⟨?_,fun back => ?_⟩
    · intro z hz
      obtain ⟨hz,lt⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hz,lt.trans h⟩
    · have hxx := back (show x ∈ L y from Finset.mem_filter.mpr ⟨hx,h⟩)
      exact (lt_irrefl _) (Finset.mem_filter.mp hxx).2
  have ir : Set.InjOn rank S := by
    intro x hx y hy he
    rcases lt_trichotomy (f x) (f y) with l|e|g
    · exact ((strict hx l).ne he).elim
    · exact inj hx hy e
    · exact ((strict hy g).ne he.symm).elim
  have full : S.image rank = Finset.range S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
      apply Finset.mem_range.mpr
      apply Finset.card_lt_card
      exact ⟨Finset.filter_subset _ _,fun h => (lt_irrefl _) (Finset.mem_filter.mp (h hx)).2⟩
    rw [Finset.card_range, Finset.card_image_iff.mpr ir]
  obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp (full.symm ▸ Finset.mem_range.mpr hk : k ∈ S.image rank)
  have rest : S.filter (fun x => ¬ f x < f v) =
      insert v (S.filter fun x => f v < f x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, not_lt]
    constructor
    · rintro ⟨hx,lt⟩
      rcases lt.eq_or_lt with he|le
      · exact .inl (inj hx hv he.symm)
      exact .inr ⟨hx,le⟩
    rintro (rfl|⟨hx,lt⟩)
    · exact ⟨hv,le_rfl⟩
    exact ⟨hx,lt.le⟩
  have both := S.card_filter_add_card_filter_not (fun x => f x < f v)
  rw [rest,Finset.card_insert_of_notMem (by simp)] at both
  change (S.filter fun x => f x < f v).card = k at eq
  refine ⟨v,hv,?_⟩
  simp only [gap,sub_pos,sub_neg]
  omega

/-- The two middle ranks may coincide. They give opposite discrepancies. -/
private lemma middles (S : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (inj : Set.InjOn f S) (non : S.Nonempty) :
    ∃ u ∈ S, ∃ v ∈ S,
      -1 ≤ gap S (fun x => f u - f x) ∧ gap S (fun x => f u - f x) ≤ 0 ∧
      gap S (fun x => f v - f x) = -gap S (fun x => f u - f x) := by
  have pos := Finset.card_pos.mpr non
  obtain ⟨u,hu,lo⟩ := rank_realized S f inj ((S.card-1)/2) (by omega)
  obtain ⟨v,hv,hi⟩ := rank_realized S f inj (S.card/2) (by omega)
  exact ⟨u,hu,v,hv,by omega,by omega,by omega⟩

/-- Multiplication by a common scalar either preserves the signed count,
reverses it, or puts the whole set on the dividing line. -/
private lemma scale_gap {S : Finset (ℝ × ℝ)} {g f : ℝ × ℝ → ℝ} {c : ℝ}
    (h : ∀ x ∈ S, g x = c * f x) :
    gap S g = if 0 < c then gap S f else if c < 0 then -gap S f else 0 := by
  rcases lt_trichotomy 0 c with pos|e|neg
  · rw [if_pos pos]
    have l : S.filter (fun x => 0 < g x) = S.filter (fun x => 0 < f x) := by
      apply Finset.filter_congr
      intro x hx
      rw [h x hx, mul_pos_iff_of_pos_left pos]
    have r : S.filter (fun x => g x < 0) = S.filter (fun x => f x < 0) := by
      apply Finset.filter_congr
      intro x hx
      simp only [h x hx, mul_neg_iff, pos, pos.not_gt, true_and, false_and, or_false]
    unfold gap
    rw [l,r]
  · subst c
    have l : S.filter (fun x => 0 < g x) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx
      simp [h x hx]
    have r : S.filter (fun x => g x < 0) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx
      simp [h x hx]
    simp [gap,l,r]
  · rw [if_neg neg.not_gt, if_pos neg]
    have l : S.filter (fun x => 0 < g x) = S.filter (fun x => f x < 0) := by
      apply Finset.filter_congr
      intro x hx
      simp only [h x hx, mul_pos_iff, neg, neg.not_gt, true_and, false_and, false_or]
    have r : S.filter (fun x => g x < 0) = S.filter (fun x => 0 < f x) := by
      apply Finset.filter_congr
      intro x hx
      simp only [h x hx, mul_neg_iff, neg, neg.not_gt, true_and, false_and, false_or]
    unfold gap
    rw [l,r]
    omega

private lemma gap_mono {S : Finset (ℝ × ℝ)} {g f : ℝ × ℝ → ℝ}
    (h : ∀ x ∈ S, g x ≤ f x) : gap S g ≤ gap S f := by
  have l : S.filter (fun x => 0 < g x) ⊆ S.filter (fun x => 0 < f x) := by
    intro x hx
    obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx,lt_of_lt_of_le hp (h x hx)⟩
  have r : S.filter (fun x => f x < 0) ⊆ S.filter (fun x => g x < 0) := by
    intro x hx
    obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx,lt_of_le_of_lt (h x hx) hp⟩
  have h₁ := Finset.card_le_card l
  have h₂ := Finset.card_le_card r
  unfold gap
  omega

/-- An affine function with a strict majority of more than one has the
same strict sign at every middle rank. Subtract its value at the middle
rank and the signed count has absolute value at most one. -/
private lemma middle_sign {S : Finset (ℝ × ℝ)} {g f : ℝ × ℝ → ℝ}
    {s t : ℝ} (aff : ∀ x ∈ S, g x = s + t * f x)
    {v : ℝ × ℝ} (hv : v ∈ S)
    (lo : -1 ≤ gap S (fun x => f v - f x)) (hi : gap S (fun x => f v - f x) ≤ 1) :
    (1 < gap S g → 0 < g v) ∧ (gap S g < -1 → g v < 0) := by
  let d := fun x => g x - g v
  have bd : -1 ≤ gap S d ∧ gap S d ≤ 1 := by
    rw [scale_gap (S := S) (g := d) (c := -t) (f := fun x => f v - f x)
      (by intro x hx; dsimp [d]; rw [aff _ hx, aff _ hv]; ring)]
    split_ifs <;> omega
  constructor
  · intro h
    by_contra! e
    have := gap_mono (S := S) (g := g) (f := d)
      (fun x _ => by dsimp [d]; linarith)
    omega
  intro h
  by_contra! e
  have := gap_mono (S := S) (g := d) (f := g)
    (fun x _ => by dsimp [d]; linarith)
  omega

private noncomputable def along (a b : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

private lemma coordinates {a b : ℝ × ℝ} (ne : a ≠ b) {S : Finset (ℝ × ℝ)}
    (line : ∀ x ∈ S, cross a b x = 0) :
    ∃ f : ℝ × ℝ → ℝ, Set.InjOn f S ∧ ∀ x ∈ S, x = along a b (f x) := by
  have pick : ∃ f : ℝ × ℝ → ℝ, ∀ x ∈ S, x = along a b (f x) := by
    by_cases h : b.1 - a.1 = 0
    · have h' : b.2 - a.2 ≠ 0 :=
        fun e => ne (Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp e)).symm
      refine ⟨fun x => (x.2-a.2)/(b.2-a.2),?_⟩
      intro x hx
      have z := line x hx
      have he : x.1 = a.1 := by
        unfold cross at z
        rw [h,zero_mul,zero_sub,neg_eq_zero] at z
        exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left h')
      apply Prod.ext
      · simp [along,h,he]
      · simp [along,div_mul_cancel₀ _ h']
    refine ⟨fun x => (x.1-a.1)/(b.1-a.1),?_⟩
    intro x hx
    have z := line x hx
    unfold cross at z
    apply Prod.ext
    · simp [along,div_mul_cancel₀ _ h]
    · change x.2 = a.2 + (x.1-a.1)/(b.1-a.1)*(b.2-a.2)
      rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff h]
      linarith
  obtain ⟨f,h⟩ := pick
  refine ⟨f,?_,h⟩
  intro x hx y hy e
  exact (h x hx).trans ((congrArg (along a b) e).trans (h y hy).symm)

/-- On a supporting line the signed area is a multiple of the
difference between the two parameters. -/
private lemma through {a b u : ℝ × ℝ} {S : Finset (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (line : ∀ x ∈ S, x = along a b (f x)) (hu : u ∈ S) (v : ℝ × ℝ) :
    ∀ x ∈ S, cross u v x = cross a b v * (f u - f x) := by
  intro x hx
  calc
    _ = cross (along a b (f u)) v (along a b (f x)) := by rw [← line u hu, ← line x hx]
    _ = _ := by simp only [cross,along]; ring

private lemma swap (u v x : ℝ × ℝ) : cross u v x = -cross v u x := by
  unfold cross
  ring

private lemma affine_cross {p q : ℝ × ℝ} {T : Finset (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (line : ∀ x ∈ T, x = along p q (f x)) (a b : ℝ × ℝ) :
    ∀ x ∈ T, cross a b x = cross a b p + (cross a b q - cross a b p) * f x := by
  intro x hx
  calc
    _ = cross a b (along p q (f x)) := by rw [← line x hx]
    _ = _ := by simp only [cross,along]; ring

private lemma gap_zero {S : Finset (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (h : ∀ x ∈ S, g x = 0) : gap S g = 0 := by
  simpa using (scale_gap (S := S) (g := g) (f := g) (c := 0)
    (fun x hx => (h x hx).trans (zero_mul _).symm))

private lemma combine {s t : ℤ} (hs : -1 ≤ s ∧ s ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1) :
    |s+t| ≤ 1 ∨ |s + -t| ≤ 1 := by
  simp only [abs_le]
  omega

/-- Two supporting lines suffice for discrepancy at most one. Only the
first line must be determined by points of X. The other may carry just
one point. Assign their possible common point to the first line. -/
theorem two_lines {X : Finset (ℝ × ℝ)} {a b p q : ℝ × ℝ}
    (ha : a ∈ X) (hb : b ∈ X) (ab : a ≠ b) (pq : p ≠ q)
    (cover : ∀ x ∈ X, cross a b x = 0 ∨ cross p q x = 0) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ imbalance X u v ≤ 1 := by
  let S := X.filter (fun x => cross a b x = 0)
  let T := X.filter (fun x => ¬ cross a b x = 0)
  have onS (x) (hx : x ∈ S) : cross a b x = 0 := (Finset.mem_filter.mp hx).2
  have onT (x) (hx : x ∈ T) : cross p q x = 0 :=
    (cover x (Finset.mem_filter.mp hx).1).resolve_left (Finset.mem_filter.mp hx).2
  have off (x) (hx : x ∈ T) : cross a b x ≠ 0 := (Finset.mem_filter.mp hx).2
  have splitX (g) : gap X g = gap S g + gap T g :=
    split_gap X g (fun x => cross a b x = 0)
  by_cases near : |gap X (cross a b)| ≤ 1
  · exact ⟨a,ha,b,hb,ab,near⟩
  rw [splitX, gap_zero onS, zero_add, abs_le] at near
  have nonT : T.Nonempty := by
    by_contra e
    have z := gap_zero (S := T) (g := cross a b) (fun x hx => (e ⟨x,hx⟩).elim)
    omega
  have nonS : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,by simp [cross]⟩⟩
  obtain ⟨f,fi,fs⟩ := coordinates ab onS
  obtain ⟨g,gi,gt⟩ := coordinates pq onT
  obtain ⟨u,hu,_,_,ul,ur,_⟩ := middles S f fi nonS
  obtain ⟨v,hv,w,hw,vl,vr,opp⟩ := middles T g gi nonT
  -- For both middle choices on T, the contribution from S is identical.
  let s := if 1 < gap T (cross a b) then gap S (fun x => f u - f x)
    else -gap S (fun x => f u - f x)
  have hs : -1 ≤ s ∧ s ≤ 1 := by unfold s; split <;> omega
  have fixed (y) (hy : y ∈ T) (lo : -1 ≤ gap T (fun x => g y - g x))
      (hi : gap T (fun x => g y - g x) ≤ 1) : gap S (cross u y) = s := by
    have signs := middle_sign (affine_cross gt a b) hy lo hi
    rw [scale_gap (through fs hu y)]
    unfold s
    by_cases h : 1 < gap T (cross a b)
    · rw [if_pos (signs.1 h), if_pos h]
    have neg := signs.2 (by omega)
    rw [if_neg neg.not_gt, if_pos neg, if_neg h]
  -- Swapping the middle ranks reverses the second contribution.
  have flip (y) (hy : y ∈ T) :
      gap T (cross u y) =
        if 0 < -cross p q u then gap T (fun x => g y - g x)
        else if -cross p q u < 0 then -gap T (fun x => g y - g x) else 0 := by
    apply scale_gap
    intro x hx
    rw [swap,through gt hy u x hx, neg_mul]
  have ht : -1 ≤ gap T (cross u v) ∧ gap T (cross u v) ≤ 1 := by
    rw [flip v hv]
    split_ifs <;> omega
  have rev : gap T (cross u w) = -gap T (cross u v) := by
    rw [flip w hw,flip v hv,opp]
    split_ifs <;> omega
  have good (y) (hy : y ∈ T) (h : |gap X (cross u y)| ≤ 1) :
      ∃ i ∈ X, ∃ j ∈ X, i ≠ j ∧ imbalance X i j ≤ 1 :=
    ⟨u,(Finset.mem_filter.mp hu).1,y,(Finset.mem_filter.mp hy).1,
      fun e => off y hy (e ▸ onS u hu),h⟩
  rcases combine hs ht with l|r
  · apply good v hv
    rw [splitX,fixed v hv vl (by omega)]
    exact l
  apply good w hw
  rw [splitX,fixed w hw (by omega) (by omega),rev]
  exact r

/-- Each point outside the two supporting lines costs at most one unit
of discrepancy. In particular 99 such exceptions are allowed for Green 75. -/
theorem with_exceptions {X : Finset (ℝ × ℝ)} {a b p q : ℝ × ℝ}
    (ha : a ∈ X) (hb : b ∈ X) (ab : a ≠ b) (pq : p ≠ q) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧
      imbalance X u v ≤ 1 + ((X.filter (fun x =>
        ¬ (cross a b x = 0 ∨ cross p q x = 0))).card : ℤ) := by
  classical
  let P (x) := cross a b x = 0 ∨ cross p q x = 0
  let Y := X.filter P
  let E := X.filter fun x => ¬ P x
  have h₁ : a ∈ Y := Finset.mem_filter.mpr ⟨ha,Or.inl (by simp [cross])⟩
  have h₂ : b ∈ Y := Finset.mem_filter.mpr ⟨hb,Or.inl (by unfold cross; ring)⟩
  have inside (x) (hx : x ∈ Y) : cross a b x = 0 ∨ cross p q x = 0 :=
    (Finset.mem_filter.mp hx).2
  obtain ⟨u,hu,v,hv,ne,h⟩ := two_lines h₁ h₂ ab pq inside
  refine ⟨u,(Finset.mem_filter.mp hu).1,v,(Finset.mem_filter.mp hv).1,ne,?_⟩
  have err : |gap E (cross u v)| ≤ (E.card : ℤ) := by
    have l := Finset.card_filter_le E (fun x => 0 < cross u v x)
    have r := Finset.card_filter_le E (fun x => cross u v x < 0)
    rw [abs_le]
    unfold gap
    omega
  change |gap X (cross u v)| ≤ 1 + (E.card : ℤ)
  rw [split_gap X _ P]
  exact (abs_add_le _ _).trans (add_le_add h err)

end TwoLineMedian

open Green75

theorem OMA.solution : OMA.R_Green75_green_75_R1_H2_R1_H2_R1.H1 := by
  intro X _ a ha b hb ab p _ q _ pq cover
  obtain ⟨u,hu,v,hv,uv,h⟩ :=
    TwoLineMedian.with_exceptions ha hb ab (p := p) (q := q) pq
  have empty : X.filter (fun x => ¬ (cross a b x = 0 ∨ cross p q x = 0)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    exact fun x hx h => h (cover x hx)
  rw [empty,Finset.card_empty] at h
  exact ⟨u,hu,v,hv,uv,by omega⟩
