import OMAStatements.S_arxiv_2008_00573

-- Reduction arxiv-2008.00573.R2 of On the degree sequences of dual graphs on surfaces
-- Credit: @SirMacke
-- Source: the lemmas from cancel_pair to assemble are copied from reductions/arxiv-2008.00573.R3.lean
-- (credit there: @Cameron-Lyons).

/-!
# Reduction to the flat case and to vertex degrees at most six

Strengthen the conjecture by prescribing one corner: an entry a of d and an entry b of t,
both at least two, should be the degrees of a vertex and a face that meet. Below the flat
case n + m = e the corner (3,3) is left out.

H1 is this statement in the flat case. H2 is this statement below the flat case when all
vertex degrees are at most six. The rest is proved here by induction on e. By duality both
lists have an entry of size at least seven. Glue a small map to a smaller one at a corner,
identifying one vertex and one face. Incidence data as in R3 (rectangles with labels, local
and global connectivity) survive such a corner sum, and so does an odd closed walk.

Pieces, written (gain of the common vertex, gain of the common face; new vertex; new face):
* (2,2; none; none), a twisted loop at the corner, for a, b at least 4,
* (2,2; 2; 2), a digon, for the corner (2,2),
* (2,4; 2; none) and (1,4; 3; none), for a = 2 or a = 3 and b at least 6,
* (6-a,6-b; a; b) for (a,b) = (2,3), (2,4), (2,5), (3,4), (3,5),
* (3,3; 5; 5) for the corner (5,5) when n + m + 2 is at most e.
Each piece is given by explicit involutions on at most 16 flags and checked by decide.
-/

namespace OMA.R_arxiv_2008_00573_R2

open OMA.S_arxiv_2008_00573 Finset

/-- The flat case (Klein bottle), with one prescribed corner: any two entries of size
at least two occur as the degrees of a vertex and a face that meet. -/
def H1 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m = e →
      ∀ (i : Fin n) (j : Fin m), 2 ≤ d i → 2 ≤ t j →
        ∃ M : FlagMap e, HasDegrees M d t ∧ ¬ IsOrientable M ∧
          ∃ x : Flag e, {y | SameOrbit M.move {1, 2} x y}.ncard = 2 * d i ∧
            {y | SameOrbit M.move {0, 1} x y}.ncard = 2 * t j

/-- Negative Euler characteristic with all vertex degrees at most six, again with one
prescribed corner, which is not of type (3,3). -/
def H2 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m < e → (∀ i, d i ≤ 6) →
      ∀ (i : Fin n) (j : Fin m), 2 ≤ d i → 2 ≤ t j → ¬ (d i = 3 ∧ t j = 3) →
        ∃ M : FlagMap e, HasDegrees M d t ∧ ¬ IsOrientable M ∧
          ∃ x : Flag e, {y | SameOrbit M.move {1, 2} x y}.ncard = 2 * d i ∧
            {y | SameOrbit M.move {0, 1} x y}.ncard = 2 * t j


section

/-!
## Repairing two alternating cycles at once

We use Boolean tests constant along the two matchings to detect distinct
cycles. The cancellation argument works in characteristic two for these
tests and over the integers for a putative two-coloring.
-/

variable {X : Type} [Fintype X] {p b : X → X} {a : X}

/-- A sum that cancels along one matching and all but one pair of the other
must also cancel on the last pair. -/
theorem cancel_pair {G : Type} [AddCommGroup G] (w : X → G)
    (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (hw : ∀ x, w x + w (p x) = 0)
    (h : ∀ x, x ≠ a → x ≠ b a → w x + w (b x) = 0) :
    w a + w (b a) = 0 := by
  classical
  have hz : ∑ x, w x = 0 :=
    sum_involution (fun x _ => p x) (fun x _ => hw x) (fun x _ _ => hpf x)
      (fun _ _ => mem_univ _) (fun x _ => hp x)
  have hh : ∑ x ∈ univ.filter (fun x => ¬ (x = a ∨ x = b a)), w x = 0 := by
    refine sum_involution (fun x _ => b x) ?_ (fun x _ _ => hbf x) ?_ (fun x _ => hb x)
    · intro x hx
      simp only [mem_filter, not_or] at hx
      exact h x hx.2.1 hx.2.2
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, not_or] at hx ⊢
      exact ⟨fun e => hx.2 (by rw [← e, hb x]), fun e => hx.1 (hb.injective e)⟩
  have hu : univ.filter (fun x => x = a ∨ x = b a) = {a,b a} := by
    ext; simp
  have hsum := sum_filter_add_sum_filter_not univ (fun x => x = a ∨ x = b a) w
  rw [hu, sum_pair (hbf a).symm, hh, hz, add_zero] at hsum
  exact hsum

/-- A test propagated along every edge except a single pair also agrees there. -/
theorem local_equal (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (f : X → Bool) (hfp : ∀ x, f (p x) = f x) (hfb : ∀ x, f (b x) = f x)
    (u : X → Bool) (hup : ∀ x, u (p x) = u x)
    (hub : ∀ x, f x = f a → x ≠ a → x ≠ b a → u (b x) = u x) :
    u (b a) = u a := by
  by_contra hne
  let w := fun x => if f x = f a ∧ u x = u a then (1 : ZMod 2) else 0
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  have hw : w a + w (b a) = 0 := by
    apply cancel_pair w hp hpf hb hbf
    · intro x
      simp only [w, hfp, hup]
      split <;> simp [htwo]
    · intro x hx hy
      by_cases h : f x = f a
      · simp only [w, hfb, hub x h hx hy]
        split <;> simp [htwo]
      · simp [w, hfb, h]
  simp [w, hne] at hw

/-- The analogous conclusion for alternating signs on the edges. -/
theorem local_opposite (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (f : X → Bool) (hfp : ∀ x, f (p x) = f x) (hfb : ∀ x, f (b x) = f x)
    (u : X → Bool) (hup : ∀ x, u (p x) ≠ u x)
    (hub : ∀ x, f x = f a → x ≠ a → x ≠ b a → u (b x) ≠ u x) :
    u (b a) ≠ u a := by
  intro he
  let s := fun v : Bool => if v then (1 : ℤ) else -1
  have hs : ∀ i j, j ≠ i → s i + s j = 0 := by decide
  let w := fun x => if f x = f a then s (u x) else 0
  have hw : w a + w (b a) = 0 := by
    apply cancel_pair w hp hpf hb hbf
    · intro x
      simp only [w, hfp]
      split
      · exact hs _ _ (hup x)
      · simp
    · intro x hx hy
      simp only [w, hfb]
      split
      · next h => exact hs _ _ (hub x h hx hy)
      · simp
  simp only [w, hfb, he, if_true] at hw
  cases h : u a <;> simp [h, s] at hw

end

section

variable {X : Type} {b c : X → X} {a z : X}

/-- Reconnect two pairs by conjugating with the transposition of two flags. -/
theorem re_pair (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (haz : a ≠ z) (_hbz : b a ≠ z) :
    ∃ c : X → X, Function.Involutive c ∧ (∀ x, c x ≠ x) ∧
      c a = z ∧ c (b a) = b z ∧
      ∀ x, x ≠ a → x ≠ b a → x ≠ z → x ≠ b z → c x = b x := by
  classical
  let s := Equiv.swap (b a) z
  have hi : Function.Involutive s := Equiv.swap_apply_self _ _
  have hsa : s a = a := Equiv.swap_apply_of_ne_of_ne (hbf a).symm haz
  have hsb : s (b z) = b z :=
    Equiv.swap_apply_of_ne_of_ne (fun e => haz (hb.injective e.symm)) (hbf z)
  refine ⟨fun x => s (b (s x)), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [hi _, hb _]
  · intro x he
    apply hbf (s x)
    simpa only [hi _] using congrArg s he
  · simp only [hsa]; exact Equiv.swap_apply_left _ _
  · simp only [show s (b a) = z from Equiv.swap_apply_left _ _]
    exact hsb
  · intro x h1 h2 h3 h4
    simp only [show s x = x from Equiv.swap_apply_of_ne_of_ne h2 h3]
    exact Equiv.swap_apply_of_ne_of_ne (fun e => h1 (hb.injective e))
      (fun h => h4 (by rw [← h, hb x]))

theorem close_pair (hb : Function.Involutive b)
    (hca : c a = z) (hcb : c (b a) = b z)
    (hoff : ∀ x, x ≠ a → x ≠ b a → x ≠ z → x ≠ b z → c x = b x)
    (u : X → Bool) (hc : ∀ x, u (c x) = u x)
    (ha : u (b a) = u a) : ∀ x, u (b x) = u x := by
  have hz : u z = u a := by rw [← hca, hc]
  have hw : u (b z) = u a := by rw [← hcb, hc, ha]
  intro x
  by_cases h1 : x = a
  · exact h1.symm ▸ ha
  by_cases h2 : x = b a
  · rw [h2, hb a, ha]
  by_cases h3 : x = z
  · rw [h3, hw, hz]
  by_cases h4 : x = b z
  · rw [h4, hb z, hz, hw]
  rw [← hoff x h1 h2 h3 h4, hc]

/-- If the labels of a and z coincide, the change respects those labels. -/
theorem re_pair_label {Y : Type} (hc : Function.Involutive c)
    (hca : c a = z) (hcb : c (b a) = b z)
    (hoff : ∀ x, x ≠ a → x ≠ b a → x ≠ z → x ≠ b z → c x = b x)
    (v : X → Y) (hv : ∀ x, v (b x) = v x)
    (haz : v a = v z) : ∀ x, v (c x) = v x := by
  intro x
  by_cases h1 : x = a
  · rw [h1, hca, haz]
  by_cases h2 : x = b a
  · rw [h2, hcb, hv, hv, haz]
  by_cases h3 : x = z
  · rw [h3, ← hca, hc a, hca, haz]
  by_cases h4 : x = b z
  · rw [h4, ← hcb, hc (b a), hcb, hv, hv, haz]
  rw [hoff x h1 h2 h3 h4, hv]

variable [Fintype X] {p q : X → X}

/-- The two old pairs are in separate p-cycles, so either reconnection
preserves every p-cycle and cannot restore a lost two-coloring. -/
theorem keep_first (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (hca : c a = z) (hcb : c (b a) = b z)
    (hoff : ∀ x, x ≠ a → x ≠ b a → x ≠ z → x ≠ b z → c x = b x)
    (f : X → Bool) (hfp : ∀ x, f (p x) = f x) (hfb : ∀ x, f (b x) = f x)
    (hsep : f a ≠ f z) :
    (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x, u (b x) = u x) ∧
    (∀ u : X → Bool, (∀ x, u (p x) ≠ u x) → (∀ x, u (c x) ≠ u x) →
      ∀ x, u (b x) ≠ u x) := by
  have away : ∀ x, f x = f a → x ≠ a → x ≠ b a → c x = b x := by
    intro x h h1 h2
    apply hoff x h1 h2
    · intro E; exact hsep (h.symm.trans (congrArg f E))
    · intro E; exact hsep (by rw [← h, E, hfb])
  constructor
  · intro u hup huc
    apply close_pair hb hca hcb hoff u huc
    apply local_equal hp hpf hb hbf f hfp hfb u hup
    intro x h h1 h2
    rw [← away x h h1 h2, huc]
  · intro u hup huc
    have ha : u (b a) ≠ u a := by
      apply local_opposite hp hpf hb hbf f hfp hfb u hup
      intro x h h1 h2
      rw [← away x h h1 h2]
      exact huc x
    have hz : u (b z) ≠ u z := by
      apply local_opposite hp hpf hb hbf f hfp hfb u hup
      intro x h h1 h2
      have e : c x = b x := by
        apply hoff x _ _ h1 h2
        · intro E; exact hsep (by rw [← E,h])
        · intro E; exact hsep (by rw [← h, E, hfb])
      rw [← e]; exact huc x
    intro x
    by_cases h1 : x = a
    · rw [h1]; exact ha
    by_cases h2 : x = b a
    · rw [h2, hb a]; exact ha.symm
    by_cases h3 : x = z
    · rw [h3]; exact hz
    by_cases h4 : x = b z
    · rw [h4, hb z]; exact hz.symm
    rw [← hoff x h1 h2 h3 h4]
    exact huc x

end

section

variable {X : Type} [Fintype X] {p q b : X → X} {a z : X}

/-- If one reconnection cuts a q-cycle, the other leaves it whole. -/
theorem choose_join (hq : Function.Involutive q) (hqf : ∀ x, q x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (haz : a ≠ z) (hbz : b a ≠ z) :
    ∃ (y : X) (c : X → X), (y = z ∨ y = b z) ∧
      Function.Involutive c ∧ (∀ x, c x ≠ x) ∧
      c a = y ∧ c (b a) = b y ∧
      (∀ x, x ≠ a → x ≠ b a → x ≠ y → x ≠ b y → c x = b x) ∧
      (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
        ∀ x, u (b x) = u x) := by
  classical
  obtain ⟨c, hc, hcf, hca, hcb, hoff⟩ := re_pair hb hbf haz hbz
  by_cases h : ∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
      u (b a) = u a
  · refine ⟨z,c,Or.inl rfl,hc,hcf,hca,hcb,hoff,?_⟩
    intro u hu hv
    exact close_pair hb hca hcb hoff u hv (h u hu hv)
  push Not at h
  obtain ⟨f,hfq,hfc,hne⟩ := h
  obtain ⟨d,hd,hdf,hda,hdb,hdout⟩ := re_pair hb hbf
    (show a ≠ b z from fun e => hbz (by rw [e, hb z]))
    (show b a ≠ b z from fun e => haz (hb.injective e))
  refine ⟨b z,d,Or.inr rfl,hd,hdf,hda,hdb,hdout,?_⟩
  intro u hu hv
  apply close_pair hb hda hdb hdout u hv
  have eq : u (c a) = u a := by
    apply local_equal hq hqf hc hcf f hfq hfc u hu
    intro x hfx hxa hxc
    have h1 : x ≠ b a := fun e => hne (e ▸ hfx)
    have h2 : x ≠ z := hca ▸ hxc
    have h3 : x ≠ b z := by
      intro e
      apply hne
      rw [← hfx, e, ← hcb, hfc]
    rw [hoff x hxa h1 h2 h3, ← hdout x hxa h1 h3 (by rw [hb z]; exact h2), hv]
  rw [hca] at eq
  rw [← hv (b a), hdb, hb z, eq]

/-- In the successful change the space of Boolean tests invariant on p-links
strictly decreases, that on q-links does not grow, and every new alternating
sign assignment is an old one. -/
theorem improve_join {Y : Type} (L : X → Y)
    (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hq : Function.Involutive q) (hqf : ∀ x, q x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x) (hL : ∀ x, L (b x) = L x)
    (f : X → Bool) (hfp : ∀ x, f (p x) = f x) (hfb : ∀ x, f (b x) = f x)
    (haz : L a = L z) (hsep : f a ≠ f z) :
    ∃ c : X → X, Function.Involutive c ∧ (∀ x, c x ≠ x) ∧ (∀ x, L (c x) = L x) ∧
      (¬ ∀ x, f (c x) = f x) ∧
      (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x, u (c x) = u x) →
        ∀ x, u (b x) = u x) ∧
      (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
        ∀ x, u (b x) = u x) ∧
      (∀ u : X → Bool, (∀ x, u (p x) ≠ u x) → (∀ x, u (c x) ≠ u x) →
        ∀ x, u (b x) ≠ u x) := by
  obtain ⟨y,c,hy,hc,hcf,hca,hcb,hoff,hqkeep⟩ := choose_join hq hqf hb hbf
    (show a ≠ z from fun e => hsep (congrArg f e))
    (show b a ≠ z from fun e => hsep (by rw [← e,hfb]))
  have hLy : L a = L y := by rcases hy with rfl|rfl <;> simp [hL,haz]
  have hfy : f a ≠ f y := by rcases hy with rfl|rfl <;> simpa only [hfb] using hsep
  obtain ⟨hkeep,hsign⟩ := keep_first hp hpf hb hbf hca hcb hoff f hfp hfb hfy
  refine ⟨c,hc,hcf,re_pair_label hc hca hcb hoff L hL hLy,?_,hkeep,hqkeep,hsign⟩
  intro h
  exact hfy (by rw [← hca,h])

end

section

variable {X Y : Type} [Fintype X] {p q b : X → X}

/-- At a minimum, every Boolean test constant on a link is constant on
each incidence class. -/
theorem at_minimum (L : X → Y)
    (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hq : Function.Involutive q) (hqf : ∀ x, q x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x) (hL : ∀ x, L (b x) = L x)
    (B : Finset (X → X))
    (hgood : ∀ c : X → X, Function.Involutive c → (∀ x, c x ≠ x) → (∀ x, L (c x) = L x) →
      (∀ u : X → Bool, (∀ x, u (p x) ≠ u x) → (∀ x, u (q x) ≠ u x) →
        (∀ x, u (c x) ≠ u x) → ∀ x, u (b x) ≠ u x) → c ∈ B)
    (T : (X → X) → (X → X) → Finset (X → Bool))
    (hT : ∀ r c u, u ∈ T r c ↔ (∀ x, u (r x) = u x) ∧ (∀ x, u (c x) = u x))
    (hmin : ∀ c ∈ B, (T p b).card + (T q b).card ≤ (T p c).card + (T q c).card)
    (f : X → Bool) (hfp : ∀ x, f (p x) = f x) (hfb : ∀ x, f (b x) = f x)
    (a z : X) (haz : L a = L z) : f a = f z := by
  by_contra hsep
  obtain ⟨c,hc,hcf,hLc,hnot,hp',hq',hsg⟩ :=
    improve_join L hp hpf hq hqf hb hbf hL f hfp hfb haz hsep
  have hB := hgood c hc hcf hLc (fun u hup _ => hsg u hup)
  have ltp : (T p c).card < (T p b).card := by
    apply card_lt_card
    constructor
    · intro u hu
      rw [hT] at hu ⊢
      exact ⟨hu.1,hp' u hu.1 hu.2⟩
    · intro h
      exact hnot (((hT _ _ _).1 (h ((hT _ _ _).2 ⟨hfp,hfb⟩))).2)
  have leq : (T q c).card ≤ (T q b).card := by
    apply card_le_card
    intro u hu
    rw [hT] at hu ⊢
    exact ⟨hu.1,hq' u hu.1 hu.2⟩
  exact (Nat.not_le_of_lt (Nat.add_lt_add_of_lt_of_le ltp leq)) (hmin c hB)

/-- Optimize over matchings that introduce no new two-colorings. -/
theorem join_links (L : X → Y)
    (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hq : Function.Involutive q) (hqf : ∀ x, q x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x) (hL : ∀ x, L (b x) = L x) :
    ∃ c : X → X, Function.Involutive c ∧ (∀ x, c x ≠ x) ∧ (∀ x, L (c x) = L x) ∧
      (∀ u : X → Bool, (∀ x, u (p x) ≠ u x) → (∀ x, u (q x) ≠ u x) →
        (∀ x, u (c x) ≠ u x) → ∀ x, u (b x) ≠ u x) ∧
      (∀ f : X → Bool, (∀ x, f (p x) = f x) → (∀ x, f (c x) = f x) →
        ∀ a z, L a = L z → f a = f z) ∧
      (∀ f : X → Bool, (∀ x, f (q x) = f x) → (∀ x, f (c x) = f x) →
        ∀ a z, L a = L z → f a = f z) := by
  classical
  let B := univ.filter fun c : X → X =>
    Function.Involutive c ∧ (∀ x, c x ≠ x) ∧ (∀ x, L (c x) = L x) ∧
      (∀ u : X → Bool, (∀ x, u (p x) ≠ u x) → (∀ x, u (q x) ≠ u x) →
        (∀ x, u (c x) ≠ u x) → ∀ x, u (b x) ≠ u x)
  let T := fun r c : X → X => univ.filter fun u : X → Bool =>
    (∀ x, u (r x) = u x) ∧ (∀ x, u (c x) = u x)
  have hT : ∀ r c u, u ∈ T r c ↔ (∀ x, u (r x) = u x) ∧ (∀ x, u (c x) = u x) := by
    intros; simp [T]
  have hne : B.Nonempty :=
    ⟨b, mem_filter.mpr ⟨mem_univ _,hb,hbf,hL,fun _ _ _ h => h⟩⟩
  obtain ⟨c,hc,hmin⟩ := exists_min_image B (fun c => (T p c).card + (T q c).card) hne
  obtain ⟨hi,hf,hl,hs⟩ := (mem_filter.mp hc).2
  refine ⟨c,hi,hf,hl,hs,?_,?_⟩
  · refine at_minimum L hp hpf hq hqf hi hf hl B ?_ T hT hmin
    intro d hd hdf hld hsd
    exact mem_filter.mpr ⟨mem_univ _,hd,hdf,hld,fun u h1 h2 h3 => hs u h1 h2 (hsd u h1 h2 h3)⟩
  · refine at_minimum L hq hqf hp hpf hi hf hl B ?_ T hT ?_
    · intro d hd hdf hld hsd
      exact mem_filter.mpr ⟨mem_univ _,hd,hdf,hld,fun u h1 h2 h3 => hs u h1 h2 (hsd u h2 h1 h3)⟩
    · intro d hd
      rw [Nat.add_comm, Nat.add_comm (T q d).card]
      exact hmin d hd

end

section

variable {X Y : Type} [Fintype X] [DecidableEq Y]

/-- A matching on all but one point cannot exist on an even fiber. -/
theorem other_fixed {b : X → X} (L : X → Y) (hb : Function.Involutive b)
    (hL : ∀ x, L (b x) = L x) (a : X) (ha : b a = a)
    (he : Even (univ.filter fun x => L x = L a).card) :
    ∃ z, z ≠ a ∧ L z = L a ∧ b z = z := by
  classical
  by_contra! h
  let U := univ.filter fun x => L x = L a
  have hua : a ∈ U := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hz : ∑ _x ∈ U.erase a, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun x _ => b x) (fun _ _ => by decide) ?_ ?_ (fun x _ => hb x)
    · intro x hx _
      obtain ⟨h1,h2⟩ := mem_erase.mp hx
      exact h x h1 (mem_filter.mp h2).2
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨fun e => h1 (hb.injective (e.trans ha.symm)),
        mem_filter.mpr ⟨mem_univ _,(hL x).trans (mem_filter.mp h2).2⟩⟩
  have hm : ∑ _x ∈ U, (1 : ZMod 2) = 0 := by
    obtain ⟨k,hk⟩ := he
    change U.card = k + k at hk
    rw [sum_const, hk, add_smul, ← smul_add]
    rw [show (1 : ZMod 2) + 1 = 0 from by decide,smul_zero]
  have ht := add_sum_erase U (fun _ => (1 : ZMod 2)) hua
  rw [hm,hz, add_zero] at ht
  exact one_ne_zero ht

/-- Complete a partial pairing while keeping every prescribed pair. -/
theorem complete_pairs (L : X → Y) (he : ∀ a, Even (univ.filter fun x => L x = L a).card)
    (b : X → X) (hb : Function.Involutive b) (hL : ∀ x, L (b x) = L x) :
    ∃ c : X → X, Function.Involutive c ∧ (∀ x, c x ≠ x) ∧ (∀ x, L (c x) = L x) ∧
      ∀ x, b x ≠ x → c x = b x := by
  classical
  let B := univ.filter fun c : X → X =>
    Function.Involutive c ∧ (∀ x, L (c x) = L x) ∧ ∀ x, b x ≠ x → c x = b x
  let F := fun c : X → X => univ.filter fun x => c x = x
  have hne : B.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,hb,hL,fun _ _ => rfl⟩⟩
  obtain ⟨c,hc,hmin⟩ := exists_min_image B (fun c => (F c).card) hne
  obtain ⟨hi,hl,hext⟩ := (mem_filter.mp hc).2
  refine ⟨c,hi,?_,hl,hext⟩
  intro a ha
  obtain ⟨z,hza,hzl,hz⟩ := other_fixed L hi hl a ha (he a)
  let d := fun x => if x = a then z else if x = z then a else c x
  have hda : d a = z := by simp [d]
  have hdz : d z = a := by simp [d,hza]
  have hdo : ∀ x, c x ≠ x → d x = c x := by
    intro x hx
    have h1 : x ≠ a := fun e => hx (e.symm ▸ ha)
    have h2 : x ≠ z := fun e => hx (e.symm ▸ hz)
    simp [d,h1,h2]
  have hsub : d ∈ B := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_,?_⟩
    · intro x
      by_cases h1 : x = a
      · rw [h1,hda,hdz]
      by_cases h2 : x = z
      · rw [h2,hdz,hda]
      have h3 : c x ≠ a := fun e => h1 (hi.injective (e.trans ha.symm))
      have h4 : c x ≠ z := fun e => h2 (hi.injective (e.trans hz.symm))
      simp [d,h1,h2,h3,h4,hi x]
    · intro x
      by_cases h1 : x = a
      · rw [h1,hda,hzl]
      by_cases h2 : x = z
      · rw [h2,hdz,hzl]
      simp [d,h1,h2,hl]
    · intro x hx
      rw [hdo x (by rw [hext x hx]; exact hx), hext x hx]
  apply (Nat.not_lt_of_le (hmin d hsub))
  apply card_lt_card
  constructor
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨h1,?_⟩
    by_contra h
    exact h ((hdo x h).symm.trans h2)
  · intro h
    exact hza (hda.symm.trans (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ a,ha⟩))).2)

end

section

open Equiv Equiv.Perm

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The fixed points count as cycles of length one. -/
theorem sign_labeled (σ : Perm X) (L : X → Y) (hl : Function.Surjective L)
    (h : ∀ x y, L x = L y ↔ σ.SameCycle x y) :
    Perm.sign σ = (-1 : ℤˣ) ^ (Fintype.card X + Fintype.card Y) := by
  classical
  have hs : ∀ s : Finset Y, ∃ τ : Perm X,
      (∀ x, τ x = if L x ∈ s then σ x else x) ∧
      Perm.sign τ = (-1 : ℤˣ) ^ ((univ.filter fun x => L x ∈ s).card + s.card) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨τ,hτ,ht⟩ := ih
      obtain ⟨a,ha⟩ := hl i
      let D := univ.filter fun x => L x = i
      have hD : ∀ x, x ∈ D ↔ σ.SameCycle a x := by
        intro x
        simp only [D,mem_filter,mem_univ,true_and,← h,ha]
        exact eq_comm
      have sc : Perm.sign (σ.cycleOf a) = (-1 : ℤˣ) ^ (D.card + 1) := by
        by_cases hx : σ a = a
        · have hd : D = {a} := by
            ext x
            rw [hD,mem_singleton]
            exact ⟨fun t => (t.eq_of_left hx).symm,fun e => e ▸ SameCycle.refl _ _⟩
          rw [(cycleOf_eq_one_iff σ).mpr hx,hd]
          simp
        · have hd : (σ.cycleOf a).support = D := by
            ext x
            rw [mem_support,hD]
            constructor
            · intro h1
              by_contra h2
              exact h1 (cycleOf_apply_of_not_sameCycle h2)
            · intro h1
              rw [h1.cycleOf_apply]
              exact fun e => hx (h1.apply_eq_self_iff.mpr e)
          rw [(isCycle_cycleOf σ hx).sign,hd,pow_succ, mul_neg_one]
      refine ⟨τ * σ.cycleOf a,?_,?_⟩
      · intro x
        rw [mul_apply,hτ]
        by_cases e : L x = i
        · have hc := (h a x).1 (ha.trans e.symm)
          have hle : L (σ x) = L x := ((h x (σ x)).2 (SameCycle.refl σ x).apply_right).symm
          rw [hc.cycleOf_apply,hle,e,if_neg hi, if_pos (mem_insert_self ..)]
        · have hn : ¬ σ.SameCycle a x := fun he => e (((h a x).2 he).symm.trans ha)
          rw [cycleOf_apply_of_not_sameCycle hn]
          simp [e]
      · have huv : (univ.filter fun x => L x ∈ insert i s) =
            D ∪ (univ.filter fun x => L x ∈ s) := by
          ext; simp [D]
        have hd : Disjoint D (univ.filter fun x => L x ∈ s) := by
          rw [disjoint_left]
          intro x hx hy
          exact hi (((mem_filter.mp hx).2) ▸ (mem_filter.mp hy).2)
        rw [map_mul,ht,sc,← pow_add,huv,card_union_of_disjoint hd,card_insert_of_notMem hi]
        congr 1
        omega
  obtain ⟨τ,hτ,ht⟩ := hs univ
  have h' : τ = σ := by ext x; simp [hτ]
  simpa [h'] using ht

end

section

open Equiv Equiv.Perm

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {p q : X → X} {s : X → Bool}

/-- Walking two steps in a bicolored component gives a permutation of
the positive flags, with one cycle for each label. -/
theorem sign_links (hp : Function.Involutive p) (hq : Function.Involutive q)
    (hsp : ∀ x, s (p x) ≠ s x) (hsq : ∀ x, s (q x) ≠ s x)
    (L : X → Y) (hl : Function.Surjective L)
    (hlp : ∀ x, L (p x) = L x) (hlq : ∀ x, L (q x) = L x)
    (ht : ∀ f : X → Bool, (∀ x, f (p x) = f x) → (∀ x, f (q x) = f x) →
      ∀ x y, L x = L y → f x = f y) :
    ∃ σ : Perm {x // s x = true}, (∀ x, (σ x).val = p (q x.val)) ∧
      Perm.sign σ = (-1 : ℤˣ) ^ (Fintype.card {x // s x = true} + Fintype.card Y) := by
  classical
  let Z := {x // s x = true}
  have hneg : ∀ a b : Bool, a ≠ b → a = !b := by decide
  have sp : ∀ x, s (p x) = !(s x) := fun x => hneg _ _ (hsp x)
  have sq : ∀ x, s (q x) = !(s x) := fun x => hneg _ _ (hsq x)
  let σ : Perm Z :=
    { toFun := fun x => ⟨p (q x.val),by simp [sp,sq,x.property]⟩
      invFun := fun x => ⟨q (p x.val),by simp [sp,sq,x.property]⟩
      left_inv := fun x => Subtype.ext (by simp [hp _,hq _])
      right_inv := fun x => Subtype.ext (by simp [hq _,hp _]) }
  refine ⟨σ,fun _ => rfl,?_⟩
  let lift : X → Z := fun x =>
    if h : s x = true then ⟨x,h⟩ else ⟨q x,by simp [sq,h]⟩
  have back (x : Z) : lift x.val = x := by simp [lift,x.property]
  have eqq (x : X) : lift (q x) = lift x := by
    apply Subtype.ext
    cases h : s x <;> simp [lift,sq,h,hq x]
  have ep (x : X) : σ.SameCycle (lift x) (lift (p x)) := by
    cases h : s x with
    | false =>
      have he : σ (lift x) = lift (p x) := by
        apply Subtype.ext
        change p (q (lift x).val) = _
        simp [lift,h,sp,hq x]
      exact ⟨1, by simpa using he⟩
    | true =>
      have he : σ (lift (p x)) = lift x := by
        apply Subtype.ext
        change p (q (lift (p x)).val) = _
        simp [lift,h,sp,hq _,hp _]
      exact SameCycle.symm ⟨1, by simpa using he⟩
  let V := fun x : Z => L x.val
  have hV (x : Z) : V (σ x) = V x := (hlp (q x.val)).trans (hlq _)
  apply sign_labeled σ V
  · intro y
    obtain ⟨x,rfl⟩ := hl y
    refine ⟨lift x,?_⟩
    by_cases h : s x = true <;> simp [V,lift,h,hlq]
  · intro x y
    constructor
    · intro he
      let f := fun r => decide (σ.SameCycle x (lift r))
      have hfp : ∀ r, f (p r) = f r := by
        intro r
        have hiff : σ.SameCycle x (lift (p r)) ↔ σ.SameCycle x (lift r) :=
          ⟨fun v => v.trans (ep r).symm,fun v => v.trans (ep r)⟩
        simp only [f,hiff]
      have hfq : ∀ r, f (q r) = f r := fun r => by simp [f,eqq]
      have hxy := ht f hfp hfq x.val y.val he
      simpa [f,back,SameCycle.refl] using hxy
    · intro h
      obtain ⟨j,hj⟩ := h.exists_nat_pow_eq
      rw [← hj]
      clear hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ',mul_apply,hV]
        exact ih

omit [DecidableEq X] in
theorem half_positive (hp : Function.Involutive p) (hsp : ∀ x, s (p x) ≠ s x) :
    Fintype.card X = 2 * Fintype.card {x // s x = true} := by
  let e : {x // s x = true} ≃ {x // ¬ s x = true} :=
    { toFun := fun x => ⟨p x.val,fun h => hsp x.val (h.trans x.property.symm)⟩
      invFun := fun x => ⟨p x.val,by
        have h := hsp x.val
        have h' := x.property
        cases h1 : s x.val <;> cases h2 : s (p x.val) <;> simp_all⟩
      left_inv := fun x => Subtype.ext (hp x.val)
      right_inv := fun x => Subtype.ext (hp x.val) }
  have h := Fintype.card_subtype_compl (fun x => s x = true)
  have h' := Fintype.card_congr e
  have hle := Fintype.card_subtype_le (fun x => s x = true)
  omega

end

section

open Equiv Equiv.Perm

variable {e n m : ℕ}

/-- A two-coloring forces the Euler characteristic to be even. -/
theorem orientable_even (p q c : Flag e → Flag e)
    (hp : Function.Involutive p) (hq : Function.Involutive q) (hc : Function.Involutive c)
    (hcomm : ∀ x, p (q x) = q (p x)) (hfree : ∀ x, p (q x) ≠ x)
    (v : Flag e → Fin n) (f : Flag e → Fin m)
    (hv : Function.Surjective v) (hf : Function.Surjective f)
    (hvp : ∀ x, v (p x) = v x) (hvc : ∀ x, v (c x) = v x)
    (hfq : ∀ x, f (q x) = f x) (hfc : ∀ x, f (c x) = f x)
    (hV : ∀ u : Flag e → Bool, (∀ x, u (p x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, v x = v y → u x = u y)
    (hF : ∀ u : Flag e → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, f x = f y → u x = u y)
    (s : Flag e → Bool) (sp : ∀ x, s (p x) ≠ s x) (hsq : ∀ x, s (q x) ≠ s x)
    (sc : ∀ x, s (c x) ≠ s x) :
    Even (n + m + e) := by
  classical
  have hsz : Fintype.card {x // s x = true} = 2*e := by
    have h := half_positive hp sp
    rw [show Fintype.card (Flag e) = 4*e from Fintype.card_fin _] at h
    omega
  obtain ⟨σ,hσ,hs⟩ := sign_links hp hc sp sc v hv hvp hvc hV
  obtain ⟨τ,hτ,ht⟩ := sign_links hc hq sc hsq f hf hfc hfq (fun u hu hv => hF u hv hu)
  have hvv (x) : ((σ * τ) x).val = p (q x.val) := by
    rw [mul_apply,hσ,hτ,hc]
  have hsquare : (σ * τ) ^ 2 = 1 := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rw [sq, mul_apply]
    change ((σ * τ) ((σ * τ) x)).val = x.val
    rw [hvv,hvv,hcomm (p (q x)),hp,hq]
  have he : IsEmpty (Function.fixedPoints (σ * τ)) := by
    constructor
    rintro ⟨x,hx⟩
    apply hfree x.val
    rw [← hvv]
    exact congrArg Subtype.val hx
  have hsg := sign_of_pow_two_eq_one hsquare
  rw [Fintype.card_eq_zero_iff.mpr he,hsz,Nat.sub_zero,Nat.mul_div_cancel_left _ (by decide),
    map_mul,hs,ht,hsz,Fintype.card_fin,Fintype.card_fin,← pow_add] at hsg
  have hunit : (-1 : ℤˣ) ^ (2 * e + n + (2 * e + m) + e) = 1 := by
    rw [pow_add,hsg,← pow_add]
    exact (show Even (e + e) from ⟨e,rfl⟩).neg_one_pow
  rcases Nat.even_or_odd (n + m + e) with h|h
  · exact h
  obtain ⟨r,hr⟩ := h
  have ho : Odd (2 * e + n + (2 * e + m) + e) := ⟨2*e+r,by omega⟩
  rw [ho.neg_one_pow] at hunit
  exact absurd hunit (by decide)

end

section

variable {e n m : ℕ}

/-- Reachability from a fixed flag is a Boolean test for the generators. -/
theorem reachable_by_tests (mv : Fin 3 → Flag e → Flag e)
    (hi : ∀ i, Function.Involutive (mv i))
    (I : Finset (Fin 3)) (x y : Flag e)
    (ht : ∀ u : Flag e → Bool, (∀ i ∈ I, ∀ z, u (mv i z) = u z) → u x = u y) :
    SameOrbit mv I x y := by
  classical
  let u := fun z => decide (SameOrbit mv I x z)
  have hu : ∀ i ∈ I, ∀ z, u (mv i z) = u z := by
    intro i hI z
    have hiff : SameOrbit mv I x (mv i z) ↔ SameOrbit mv I x z := by
      constructor
      · intro H
        exact Relation.ReflTransGen.tail H ⟨i,hI,hi i z⟩
      · intro H
        exact Relation.ReflTransGen.tail H ⟨i,hI,rfl⟩
    simp only [u,hiff]
  have he : u y = true := (ht u hu).symm.trans (decide_eq_true (show SameOrbit mv I x x from
    Relation.ReflTransGen.refl))
  exact of_decide_eq_true he

theorem orbit_label {Y : Type} {mv : Fin 3 → Flag e → Flag e}
    (L : Flag e → Y) (I : Finset (Fin 3))
    (hL : ∀ i ∈ I, ∀ z, L (mv i z) = L z) {x y} (h : SameOrbit mv I x y) :
    L x = L y := by
  induction h with
  | refl => rfl
  | tail _ t ih =>
    obtain ⟨i,hi,rfl⟩ := t
    exact ih.trans (hL i hi _).symm

theorem positive_labels {Y : Type} (L : Flag e → Y) (d : Y → ℕ)
    (hd : ∀ i, 0 < d i) (hv : ∀ i, {x | L x = i}.ncard = 2 * d i) :
    Function.Surjective L := by
  intro i
  have h : 0 < {x | L x = i}.ncard := by rw [hv i]; exact Nat.mul_pos (by decide) (hd i)
  exact (Set.ncard_pos (Set.toFinite _)).mp h

/-- Assemble a flag map from the two connected link systems. -/
theorem realize_connected (d : Fin n → ℕ) (t : Fin m → ℕ)
    (p q c : Flag e → Flag e)
    (hp : Function.Involutive p) (hq : Function.Involutive q) (hc : Function.Involutive c)
    (hpf : ∀ x, p x ≠ x) (hqf : ∀ x, q x ≠ x) (hcf : ∀ x, c x ≠ x)
    (hcomm : ∀ x, p (q x) = q (p x)) (hfree : ∀ x, p (q x) ≠ x)
    (v : Flag e → Fin n) (f : Flag e → Fin m)
    (hd : ∀ i, {x | v x = i}.ncard = 2 * d i)
    (ht : ∀ j, {x | f x = j}.ncard = 2 * t j)
    (hvp : ∀ x, v (p x) = v x) (hvc : ∀ x, v (c x) = v x)
    (hfq : ∀ x, f (q x) = f x) (hfc : ∀ x, f (c x) = f x)
    (hV : ∀ u : Flag e → Bool, (∀ x, u (p x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, v x = v y → u x = u y)
    (hF : ∀ u : Flag e → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, f x = f y → u x = u y)
    (hG : ∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
      (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y)
    (hodd : ∀ s : Flag e → Bool, (∀ x, s (p x) ≠ s x) → (∀ x, s (q x) ≠ s x) →
      (∀ x, s (c x) ≠ s x) → False) :
    ∃ M : FlagMap e, HasDegrees M d t ∧ ¬ IsOrientable M := by
  let mv : Fin 3 → Flag e → Flag e := ![q,c,p]
  have hminv : ∀ i, Function.Involutive (mv i) := by
    intro i
    fin_cases i
    · exact hq
    · exact hc
    · exact hp
  have hnf : ∀ i x, mv i x ≠ x := by
    intro i
    fin_cases i
    · exact hqf
    · exact hcf
    · exact hpf
  have hcon : ∀ x y, SameOrbit mv univ x y := by
    intro x y
    apply reachable_by_tests mv hminv
    intro u hu
    exact hG u (hV u (hu 2 (mem_univ _)) (hu 1 (mem_univ _)))
      (hF u (hu 0 (mem_univ _)) (hu 1 (mem_univ _))) x y
  let M : FlagMap e := ⟨mv,hminv,hnf,fun x => (hcomm x).symm,
    fun x => fun h => hfree x ((hcomm x).trans h),hcon⟩
  refine ⟨M,⟨v,f,?_,?_,hd,ht⟩,?_⟩
  · intro x y
    constructor
    · intro he
      apply reachable_by_tests mv hminv
      intro u hu
      exact hV u (hu 2 (by decide)) (hu 1 (by decide)) x y he
    · exact orbit_label v {1,2} (by
        intro i h
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl
        · exact hvc
        · exact hvp)
  · intro x y
    constructor
    · intro he
      apply reachable_by_tests mv hminv
      intro u hu
      exact hF u (hu 0 (by decide)) (hu 1 (by decide)) x y he
    · exact orbit_label f {0,1} (by
        intro i h
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl
        · exact hfq
        · exact hfc)
  · rintro ⟨s,hs⟩
    exact hodd s (hs 2) (hs 0) (hs 1)

end

section

/-- A form of Edmonds' local criterion that also forces nonorientability.
For even Euler characteristic it is enough to have an odd circuit using
just a partial matching within the incidence classes. -/
theorem assemble {e n m : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    (hpos : ∀ i, 0 < d i) (hpos' : ∀ j, 0 < t j)
    (data : ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
        Function.Involutive p ∧ Function.Involutive q ∧
        (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧
        (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
        (∀ x, v (p x) = v x) ∧ (∀ x, f (q x) = f x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧
        (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (∀ a, Even (univ.filter fun x => (v x,f x) = (v a,f a)).card) ∧
        (∀ u : Flag e → Bool, (∀ x, u (p x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x, u (q x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
          (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y) ∧
        (Even (n + m + e) → ∃ b : Flag e → Flag e, Function.Involutive b ∧
          (∀ x, (v (b x),f (b x)) = (v x,f x)) ∧
          ¬ ∃ s : Flag e → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧
            ∀ x, b x ≠ x → s (b x) ≠ s x)) :
    ∃ M : FlagMap e, HasDegrees M d t ∧ ¬ IsOrientable M := by
  obtain ⟨p,q,v,f,hp,hq,hpf,hqf,hcomm,hfree,hvp,hfq,hd,ht,he,hV,hF,hG,hodd⟩ := data
  let L := fun x => (v x, f x)
  have hbase : ∃ r : Flag e → Flag e, Function.Involutive r ∧
      (∀ x, L (r x) = L x) ∧
      (Even (n + m + e) →
        ¬ ∃ s : Flag e → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧
          ∀ x, r x ≠ x → s (r x) ≠ s x) := by
    by_cases hev : Even (n + m + e)
    · obtain ⟨r,hi,hl,hs⟩ := hodd hev
      exact ⟨r,hi,hl,fun _ => hs⟩
    · exact ⟨id,fun _ => rfl,fun _ => rfl,fun h => (hev h).elim⟩
  obtain ⟨r,hr,hL,hs⟩ := hbase
  obtain ⟨b,hb,hbf,hLb,hext⟩ := complete_pairs L he r hr hL
  obtain ⟨c,hc,hcf,hLc,hcol,hvp',hfq'⟩ := join_links L hp hpf hq hqf hb hbf hLb
  have hvc (x) : v (c x) = v x := congrArg Prod.fst (hLc x)
  have hfc (x) : f (c x) = f x := congrArg Prod.snd (hLc x)
  have hV' : ∀ u : Flag e → Bool, (∀ x, u (p x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, v x = v y → u x = u y :=
    fun u hu hv => hV u hu (hvp' u hu hv)
  have hF' : ∀ u : Flag e → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, f x = f y → u x = u y :=
    fun u hu hv => hF u hu (hfq' u hu hv)
  apply realize_connected d t p q c hp hq hc hpf hqf hcf hcomm hfree v f hd ht
    hvp hvc hfq hfc hV' hF' hG
  intro s sp sq sc
  have hov := orientable_even p q c hp hq hc hcomm hfree v f (positive_labels v d hpos hd)
    (positive_labels f t hpos' ht) hvp hvc hfq hfc hV' hF' s sp sq sc
  apply hs hov
  refine ⟨s,sp,sq,?_⟩
  intro x hx
  rw [← hext x hx]
  exact hcol s sp sq sc x

end


section gluing

variable {X V F X' V' F' : Type}

/-- Local connectivity of a corner sum. The curried label hypothesis makes this
usable for vertices and for faces. -/
theorem glue_test {p : X → X} {v : X → V} {f : X → F} {p' : X' → X'}
    {v' : X' → Option V'} {f' : X' → Option F'} {x0 : X} {y0 : X'}
    (hv0 : v' y0 = none) (hf0 : f' y0 = none)
    {vv : X ⊕ X' → V ⊕ V'} {ff : X ⊕ X' → F ⊕ F'}
    (vl : ∀ x, vv (.inl x) = .inl (v x))
    (vr : ∀ y, vv (.inr y) = (v' y).elim (.inl (v x0)) .inr)
    (fl : ∀ x, ff (.inl x) = .inl (f x))
    (fr : ∀ y, ff (.inr y) = (f' y).elim (.inl (f x0)) .inr)
    (A : ∀ u : X → Bool, (∀ x, u (p x) = u x) →
      (∀ x y, v x = v y → f x = f y → u x = u y) → ∀ x y, v x = v y → u x = u y)
    (B : ∀ u : X' → Bool, (∀ x, u (p' x) = u x) →
      (∀ x y, v' x = v' y → f' x = f' y → u x = u y) → ∀ x y, v' x = v' y → u x = u y) :
    ∀ u : X ⊕ X' → Bool, (∀ x, u (Sum.map p p' x) = u x) →
      (∀ x y, vv x = vv y → ff x = ff y → u x = u y) → ∀ x y, vv x = vv y → u x = u y := by
  intro u hp hl
  have a := A (fun x => u (.inl x)) (fun x => hp (.inl x))
    (fun x y h1 h2 => hl _ _ (by rw [vl, vl, h1]) (by rw [fl, fl, h2]))
  have b := B (fun x => u (.inr x)) (fun x => hp (.inr x))
    (fun x y h1 h2 => hl _ _ (by rw [vr, vr, h1]) (by rw [fr, fr, h2]))
  have c : u (.inl x0) = u (.inr y0) :=
    hl _ _ (by rw [vl, vr, hv0]; rfl) (by rw [fl, fr, hf0]; rfl)
  have mix : ∀ x y, vv (.inl x) = vv (.inr y) → u (.inl x) = u (.inr y) := by
    intro x y h
    rw [vl, vr] at h
    cases hy : v' y with
    | none =>
      rw [hy] at h
      exact (a x x0 (Sum.inl.inj h)).trans (c.trans (b y0 y (by rw [hv0, hy])))
    | some i => rw [hy] at h; exact absurd h (by simp)
  rintro (x|x) (y|y) h
  · rw [vl, vl] at h; exact a x y (Sum.inl.inj h)
  · exact mix x y h
  · exact (mix y x h.symm).symm
  · rw [vr, vr] at h
    apply b x y
    cases h1 : v' x <;> cases h2 : v' y <;> simp_all

theorem glue_global {v : X → V} {f : X → F}
    {v' : X' → Option V'} {f' : X' → Option F'} {x0 : X} {y0 : X'}
    (hv0 : v' y0 = none)
    {vv : X ⊕ X' → V ⊕ V'} {ff : X ⊕ X' → F ⊕ F'}
    (vl : ∀ x, vv (.inl x) = .inl (v x))
    (vr : ∀ y, vv (.inr y) = (v' y).elim (.inl (v x0)) .inr)
    (fl : ∀ x, ff (.inl x) = .inl (f x))
    (fr : ∀ y, ff (.inr y) = (f' y).elim (.inl (f x0)) .inr)
    (A : ∀ u : X → Bool, (∀ x y, v x = v y → u x = u y) →
      (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y)
    (B : ∀ u : X' → Bool, (∀ x y, v' x = v' y → u x = u y) →
      (∀ x y, f' x = f' y → u x = u y) → ∀ x y, u x = u y) :
    ∀ u : X ⊕ X' → Bool, (∀ x y, vv x = vv y → u x = u y) →
      (∀ x y, ff x = ff y → u x = u y) → ∀ x y, u x = u y := by
  intro u h1 h2
  have a := A (fun x => u (.inl x)) (fun x y h => h1 _ _ (by rw [vl, vl, h]))
    (fun x y h => h2 _ _ (by rw [fl, fl, h]))
  have b := B (fun x => u (.inr x)) (fun x y h => h1 _ _ (by rw [vr, vr, h]))
    (fun x y h => h2 _ _ (by rw [fr, fr, h]))
  have c : u (.inl x0) = u (.inr y0) := h1 _ _ (by rw [vl, vr, hv0]; rfl)
  rintro (x|x) (y|y)
  · exact a x y
  · exact (a x x0).trans (c.trans (b y0 y))
  · exact ((a y x0).trans (c.trans (b y0 x))).symm
  · exact b x y

theorem ncard_sum [Finite X] [Finite X'] (P : X ⊕ X' → Prop) :
    {z | P z}.ncard = {x | P (.inl x)}.ncard + {y | P (.inr y)}.ncard := by
  have h : {z | P z} = Sum.inl '' {x | P (.inl x)} ∪ Sum.inr '' {y | P (.inr y)} := by
    ext z
    rcases z with z|z <;> simp
  rw [h, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  rw [Set.disjoint_left]
  rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩
  exact absurd h (by simp)

/-- Degrees of a corner sum: the hub gains the hub degree of the piece. -/
theorem glue_degree [Finite X] [Finite X'] {v : X → V} {v' : X' → Option V'} {x0 : X}
    {vv : X ⊕ X' → V ⊕ V'} (vl : ∀ x, vv (.inl x) = .inl (v x))
    (vr : ∀ y, vv (.inr y) = (v' y).elim (.inl (v x0)) .inr)
    {d : V → ℕ} {d' : Option V' → ℕ} {D : V ⊕ V' → ℕ}
    (h0 : D (.inl (v x0)) = d (v x0) + d' none)
    (h1 : ∀ i, i ≠ v x0 → D (.inl i) = d i) (h2 : ∀ r, D (.inr r) = d' (some r))
    (hd : ∀ i, {x | v x = i}.ncard = 2 * d i)
    (hd' : ∀ i, {x | v' x = i}.ncard = 2 * d' i) :
    ∀ i, {x | vv x = i}.ncard = 2 * D i := by
  intro i
  rw [ncard_sum (fun z => vv z = i)]
  simp only [vl, vr]
  rcases i with i|r
  · have e1 : {x | (Sum.inl (v x) : V ⊕ V') = .inl i} = {x | v x = i} := by ext; simp
    rw [e1, hd]
    by_cases hi : i = v x0
    · subst hi
      have e2 : {y | (v' y).elim (Sum.inl (v x0) : V ⊕ V') .inr = .inl (v x0)} =
          {y | v' y = none} := by
        ext y; cases h : v' y <;> simp [h]
      rw [e2, hd', h0]; ring
    · have e2 : {y | (v' y).elim (Sum.inl (v x0) : V ⊕ V') .inr = .inl i} = ∅ := by
        ext y; cases h : v' y <;> simp [h, Ne.symm hi]
      rw [e2, h1 i hi]; simp
  · have e1 : {x | (Sum.inl (v x) : V ⊕ V') = .inr r} = ∅ := by ext; simp
    have e2 : {y | (v' y).elim (Sum.inl (v x0) : V ⊕ V') .inr = .inr r} =
        {y | v' y = some r} := by
      ext y; cases h : v' y <;> simp [h]
    rw [e1, e2, hd', h2]; simp

theorem glue_list [Fintype V] [Fintype V'] {d : V → ℕ} {d' : Option V' → ℕ} {D : V ⊕ V' → ℕ}
    {i0 : V} (h0 : D (.inl i0) = d i0 + d' none)
    (h1 : ∀ i, i ≠ i0 → D (.inl i) = d i) (h2 : ∀ r, D (.inr r) = d' (some r))
    {L : Multiset ℕ} (hL : (univ : Finset V).val.map d = d i0 ::ₘ L) :
    (univ : Finset (V ⊕ V')).val.map D =
      (d i0 + d' none) ::ₘ (L + (univ : Finset V').val.map (fun r => d' (some r))) := by
  classical
  have hs : (univ : Finset V).val = i0 ::ₘ (univ : Finset V).val.erase i0 :=
    (Multiset.cons_erase (mem_univ i0)).symm
  have hn : i0 ∉ (univ : Finset V).val.erase i0 := by
    have := (univ : Finset V).nodup
    rw [hs, Multiset.nodup_cons] at this
    exact this.1
  have hL' : ((univ : Finset V).val.erase i0).map d = L := by
    rw [hs, Multiset.map_cons] at hL
    exact (Multiset.cons_inj_right _).mp hL
  have hu : (univ : Finset (V ⊕ V')).val =
      (univ : Finset V).val.map .inl + (univ : Finset V').val.map .inr := rfl
  rw [hu, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  have e2 : (univ : Finset V').val.map (D ∘ .inr) =
      (univ : Finset V').val.map (fun r => d' (some r)) :=
    Multiset.map_congr rfl (fun r _ => h2 r)
  have e1 : (univ : Finset V).val.map (D ∘ .inl) = (d i0 + d' none) ::ₘ L := by
    rw [hs, Multiset.map_cons, ← hL']
    congr 1
    · apply Multiset.map_congr rfl
      intro i hi
      exact h1 i (fun h => hn (h ▸ hi))
  rw [e1, e2, Multiset.cons_add]

/-- A finite certificate for a connectivity test: a parent function whose
iterates reach a representative depending only on the label. -/
theorem cert_test {p : X → X} {v : X → V} {f : X → F} (par : X → X) (rep : V → X) (k : ℕ)
    (h : ∀ x, par x = p x ∨ (v (par x) = v x ∧ f (par x) = f x))
    (hk : ∀ x, par^[k] x = rep (v x)) :
    ∀ u : X → Bool, (∀ x, u (p x) = u x) →
      (∀ x y, v x = v y → f x = f y → u x = u y) → ∀ x y, v x = v y → u x = u y := by
  intro u hp hl
  have h1 : ∀ x, u (par x) = u x := by
    intro x
    rcases h x with e|e
    · rw [e, hp]
    · exact hl _ _ e.1 e.2
  have h2 : ∀ (j : ℕ) x, u (par^[j] x) = u x := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih => intro x; rw [Function.iterate_succ_apply, ih, h1]
  intro x y e
  rw [← h2 k x, ← h2 k y, hk, hk, e]

theorem cert_global {v : X → V} {f : X → F} (par : X → X) (root : X) (k : ℕ)
    (h : ∀ x, v (par x) = v x ∨ f (par x) = f x)
    (hk : ∀ x, par^[k] x = root) :
    ∀ u : X → Bool, (∀ x y, v x = v y → u x = u y) →
      (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y := by
  intro u hv hf
  have h1 : ∀ x, u (par x) = u x := fun x => (h x).elim (hv _ _) (hf _ _)
  have h2 : ∀ (j : ℕ) x, u (par^[j] x) = u x := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih => intro x; rw [Function.iterate_succ_apply, ih, h1]
  intro x y
  rw [← h2 k x, ← h2 k y, hk, hk]

/-- Two functions with the same multiset of values differ by a bijection. -/
theorem exists_match [Fintype V] [Fintype V'] {d : V → ℕ} {d' : V' → ℕ}
    (h : (univ : Finset V).val.map d = (univ : Finset V').val.map d') :
    ∃ σ : V ≃ V', ∀ i, d' (σ i) = d i := by
  classical
  have hc : ∀ k, Fintype.card {i // d i = k} = Fintype.card {i // d' i = k} := by
    intro k
    have := congrArg (Multiset.count k) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, Finset.filter, eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv (fun k => Fintype.equivOfCardEq (hc k)),
    fun i => Equiv.ofFiberEquiv_map _ i⟩

end gluing

section transfer

/-- Gluing a finite piece at a corner, on the level of degree lists. -/
theorem step (R : Multiset ℕ → Multiset ℕ → ℕ → ℕ → Prop)
    (hR : ∀ D T α β, R D T α β ↔
      ∃ (X V F : Type) (_ : Fintype X) (_ : Fintype V) (_ : Fintype F)
        (p q b : X → X) (v : X → V) (f : X → F) (d : V → ℕ) (t : F → ℕ) (x0 : X),
        ((∀ x, p (p x) = x) ∧ (∀ x, q (q x) = x) ∧ (∀ x, b (b x) = x) ∧
          (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧ (∀ x, b x ≠ x) ∧
          (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x) ∧ (∀ x, v (b x) = v x) ∧ (∀ x, f (q x) = f x) ∧ (∀ x, f (b x) = f x)) ∧
        (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x y, v x = v y → f x = f y → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x y, f x = f y → v x = v y → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x y, v x = v y → u x = u y) → (∀ x y, f x = f y → u x = u y) →
          ∀ x y, u x = u y) ∧
        (¬ ∃ s : X → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧ ∀ x, s (b x) ≠ s x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧ (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (univ : Finset V).val.map d = D ∧ (univ : Finset F).val.map t = T ∧
        d (v x0) = α ∧ t (f x0) = β)
    {X' V' F' : Type} [Fintype X'] [Fintype V'] [Fintype F']
    (p' q' b' : X' → X') (v' : X' → Option V') (f' : X' → Option F')
    (d' : Option V' → ℕ) (t' : Option F' → ℕ) (y0 z : X')
    (hc' : (∀ x, p' (p' x) = x) ∧ (∀ x, q' (q' x) = x) ∧ (∀ x, b' (b' x) = x) ∧
      (∀ x, p' x ≠ x) ∧ (∀ x, q' x ≠ x) ∧ (∀ x, b' x ≠ x) ∧
      (∀ x, p' (q' x) = q' (p' x)) ∧ (∀ x, p' (q' x) ≠ x) ∧
      (∀ x, v' (p' x) = v' x) ∧ (∀ x, v' (b' x) = v' x) ∧
      (∀ x, f' (q' x) = f' x) ∧ (∀ x, f' (b' x) = f' x))
    (hV' : ∀ u : X' → Bool, (∀ x, u (p' x) = u x) →
      (∀ x y, v' x = v' y → f' x = f' y → u x = u y) → ∀ x y, v' x = v' y → u x = u y)
    (hF' : ∀ u : X' → Bool, (∀ x, u (q' x) = u x) →
      (∀ x y, f' x = f' y → v' x = v' y → u x = u y) → ∀ x y, f' x = f' y → u x = u y)
    (hG' : ∀ u : X' → Bool, (∀ x y, v' x = v' y → u x = u y) →
      (∀ x y, f' x = f' y → u x = u y) → ∀ x y, u x = u y)
    (hd' : ∀ i, {x | v' x = i}.ncard = 2 * d' i) (ht' : ∀ j, {x | f' x = j}.ncard = 2 * t' j)
    (hv0 : v' y0 = none) (hf0 : f' y0 = none)
    {D T : Multiset ℕ} {α β : ℕ} (h : R (α ::ₘ D) (β ::ₘ T) α β) :
    R ((α + d' none) ::ₘ (D + (univ : Finset V').val.map (fun r => d' (some r))))
      ((β + t' none) ::ₘ (T + (univ : Finset F').val.map (fun r => t' (some r))))
      ((v' z).elim (α + d' none) (fun r => d' (some r)))
      ((f' z).elim (β + t' none) (fun r => t' (some r))) := by
  classical
  rw [hR] at h ⊢
  obtain ⟨X, V, F, _, _, _, p, q, b, v, f, d, t, x0, hc, hV, hF, hG, hN, hd, ht, hD, hT, rfl, rfl⟩ := h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hc
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12⟩ := hc'
  refine ⟨X ⊕ X', V ⊕ V', F ⊕ F', inferInstance, inferInstance, inferInstance,
    Sum.map p p', Sum.map q q', Sum.map b b',
    Sum.elim (fun x => .inl (v x)) (fun y => (v' y).elim (.inl (v x0)) .inr),
    Sum.elim (fun x => .inl (f x)) (fun y => (f' y).elim (.inl (f x0)) .inr),
    Sum.elim (fun i => d i + if i = v x0 then d' none else 0) (fun r => d' (some r)),
    Sum.elim (fun i => t i + if i = f x0 then t' none else 0) (fun r => t' (some r)),
    .inr z, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (x|x) <;> simp [c1, k1]
  · rintro (x|x) <;> simp [c2, k2]
  · rintro (x|x) <;> simp [c3, k3]
  · rintro (x|x) <;> simp [c4, k4]
  · rintro (x|x) <;> simp [c5, k5]
  · rintro (x|x) <;> simp [c6, k6]
  · rintro (x|x) <;> simp [c7, k7]
  · rintro (x|x)
    · simpa using c8 x
    · simpa using k8 x
  · rintro (x|x) <;> simp [c9, k9]
  · rintro (x|x) <;> simp [c10, k10]
  · rintro (x|x) <;> simp [c11, k11]
  · rintro (x|x) <;> simp [c12, k12]
  · exact glue_test hv0 hf0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hV hV'
  · exact glue_test hf0 hv0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hF hF'
  · exact glue_global (x0 := x0) hv0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hG hG'
  · rintro ⟨s, s1, s2, s3⟩
    exact hN ⟨fun x => s (.inl x), fun x => s1 (.inl x), fun x => s2 (.inl x), fun x => s3 (.inl x)⟩
  · exact glue_degree (v := v) (v' := v') (x0 := x0) (d := d) (d' := d') (fun _ => rfl) (fun _ => rfl) (by simp)
      (fun i hi => by simp [hi]) (fun _ => rfl) hd hd'
  · exact glue_degree (v := f) (v' := f') (x0 := x0) (d := t) (d' := t') (fun _ => rfl) (fun _ => rfl) (by simp)
      (fun i hi => by simp [hi]) (fun _ => rfl) ht ht'
  · exact glue_list (d := d) (d' := d') (i0 := v x0) (by simp) (fun i hi => by simp [hi])
      (fun _ => rfl) hD
  · exact glue_list (d := t) (d' := t') (i0 := f x0) (by simp) (fun i hi => by simp [hi])
      (fun _ => rfl) hT
  · cases h : v' z <;> simp [h]
  · cases h : f' z <;> simp [h]

theorem fin_degree {N k : ℕ} (v : Fin N → Option (Fin k)) (d : Option (Fin k) → ℕ)
    (h : ∀ i, (univ.filter (fun x => v x = i)).card = 2 * d i) :
    ∀ i, {x | v x = i}.ncard = 2 * d i := by
  intro i
  rw [← h i, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

theorem dual_step (R : Multiset ℕ → Multiset ℕ → ℕ → ℕ → Prop)
    (hR : ∀ D T α β, R D T α β ↔
      ∃ (X V F : Type) (_ : Fintype X) (_ : Fintype V) (_ : Fintype F)
        (p q b : X → X) (v : X → V) (f : X → F) (d : V → ℕ) (t : F → ℕ) (x0 : X),
        ((∀ x, p (p x) = x) ∧ (∀ x, q (q x) = x) ∧ (∀ x, b (b x) = x) ∧
          (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧ (∀ x, b x ≠ x) ∧
          (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x) ∧ (∀ x, v (b x) = v x) ∧ (∀ x, f (q x) = f x) ∧ (∀ x, f (b x) = f x)) ∧
        (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x y, v x = v y → f x = f y → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x y, f x = f y → v x = v y → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x y, v x = v y → u x = u y) → (∀ x y, f x = f y → u x = u y) →
          ∀ x y, u x = u y) ∧
        (¬ ∃ s : X → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧ ∀ x, s (b x) ≠ s x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧ (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (univ : Finset V).val.map d = D ∧ (univ : Finset F).val.map t = T ∧
        d (v x0) = α ∧ t (f x0) = β)
    {D T : Multiset ℕ} {α β : ℕ} (h : R D T α β) : R T D β α := by
  rw [hR] at h ⊢
  obtain ⟨X, V, F, i1, i2, i3, p, q, b, v, f, d, t, x0, hc, hV, hF, hG, hN, hd, ht, hD, hT, ha, hb⟩ := h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hc
  refine ⟨X, F, V, i1, i3, i2, q, p, b, f, v, t, d, x0,
    ⟨c2, c1, c3, c5, c4, c6, fun x => (c7 x).symm, fun x => c7 x ▸ c8 x, c11, c12, c9, c10⟩,
    hF, hV, fun u h1 h2 => hG u h2 h1, ?_, ht, hd, hT, hD, hb, ha⟩
  rintro ⟨s, s1, s2, s3⟩
  exact hN ⟨s, s2, s1, s3⟩

/-- A nonorientable flag map gives incidence data. -/
theorem of_map (R : Multiset ℕ → Multiset ℕ → ℕ → ℕ → Prop)
    (hR : ∀ D T α β, R D T α β ↔
      ∃ (X V F : Type) (_ : Fintype X) (_ : Fintype V) (_ : Fintype F)
        (p q b : X → X) (v : X → V) (f : X → F) (d : V → ℕ) (t : F → ℕ) (x0 : X),
        ((∀ x, p (p x) = x) ∧ (∀ x, q (q x) = x) ∧ (∀ x, b (b x) = x) ∧
          (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧ (∀ x, b x ≠ x) ∧
          (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x) ∧ (∀ x, v (b x) = v x) ∧ (∀ x, f (q x) = f x) ∧ (∀ x, f (b x) = f x)) ∧
        (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x y, v x = v y → f x = f y → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x y, f x = f y → v x = v y → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x y, v x = v y → u x = u y) → (∀ x y, f x = f y → u x = u y) →
          ∀ x y, u x = u y) ∧
        (¬ ∃ s : X → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧ ∀ x, s (b x) ≠ s x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧ (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (univ : Finset V).val.map d = D ∧ (univ : Finset F).val.map t = T ∧
        d (v x0) = α ∧ t (f x0) = β)
    {e n m : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ} (M : FlagMap e) (hM : HasDegrees M d t)
    (hN : ¬ IsOrientable M) (x0 : Flag e) (α β : ℕ)
    (hα : {y | SameOrbit M.move {1, 2} x0 y}.ncard = 2 * α)
    (hβ : {y | SameOrbit M.move {0, 1} x0 y}.ncard = 2 * β) :
    R ((univ : Finset (Fin n)).val.map d) ((univ : Finset (Fin m)).val.map t) α β := by
  obtain ⟨v, f, hv, hf, hd, ht⟩ := hM
  have one : ∀ (I : Finset (Fin 3)) (i : Fin 3), i ∈ I → ∀ x, SameOrbit M.move I x (M.move i x) :=
    fun I i hi x => Relation.ReflTransGen.single ⟨i, hi, rfl⟩
  have run : ∀ (I : Finset (Fin 3)) (u : Flag e → Bool), (∀ i ∈ I, ∀ x, u (M.move i x) = u x) →
      ∀ x y, SameOrbit M.move I x y → u x = u y := by
    intro I u hu x y h
    induction h with
    | refl => rfl
    | tail _ h2 ih =>
      obtain ⟨i, hi, rfl⟩ := h2
      rw [ih, hu i hi]
  have v1 : ∀ x, v (M.move 1 x) = v x := fun x => ((hv _ _).mpr (one _ 1 (by decide) x)).symm
  have v2 : ∀ x, v (M.move 2 x) = v x := fun x => ((hv _ _).mpr (one _ 2 (by decide) x)).symm
  have f0 : ∀ x, f (M.move 0 x) = f x := fun x => ((hf _ _).mpr (one _ 0 (by decide) x)).symm
  have f1 : ∀ x, f (M.move 1 x) = f x := fun x => ((hf _ _).mpr (one _ 1 (by decide) x)).symm
  rw [hR]
  refine ⟨Flag e, Fin n, Fin m, inferInstance, inferInstance, inferInstance,
    M.move 2, M.move 0, M.move 1, v, f, d, t, x0,
    ⟨M.involutive 2, M.involutive 0, M.involutive 1, M.noFixedPoint 2, M.noFixedPoint 0,
      M.noFixedPoint 1, fun x => (M.commute x).symm,
      fun x h => M.edgeOrbitSizeFour x ((M.commute x).trans h), v2, v1, f0, f1⟩,
    ?_, ?_, ?_, ?_, hd, ht, rfl, rfl, ?_, ?_⟩
  · intro u hu hl x y h
    refine run {1, 2} u ?_ x y ((hv x y).mp h)
    intro i hi z
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact hl _ _ (v1 z) (f1 z)
    · exact hu z
  · intro u hu hl x y h
    refine run {0, 1} u ?_ x y ((hf x y).mp h)
    intro i hi z
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact hu z
    · exact hl _ _ (f1 z) (v1 z)
  · intro u h1 h2 x y
    refine run univ u ?_ x y (M.connected x y)
    intro i _ z
    fin_cases i
    · exact h2 _ _ (f0 z)
    · exact h1 _ _ (v1 z)
    · exact h1 _ _ (v2 z)
  · rintro ⟨s, s1, s2, s3⟩
    refine hN ⟨s, ?_⟩
    intro i
    fin_cases i
    · exact s2
    · exact s3
    · exact s1
  · have h : {y | v y = v x0} = {y | SameOrbit M.move {1, 2} x0 y} := by
      ext y
      exact eq_comm.trans (hv x0 y)
    have := hd (v x0)
    rw [h, hα] at this
    omega
  · have h : {y | f y = f x0} = {y | SameOrbit M.move {0, 1} x0 y} := by
      ext y
      exact eq_comm.trans (hf x0 y)
    have := ht (f x0)
    rw [h, hβ] at this
    omega

/-- Incidence data with a full matching give a nonorientable flag map. -/
theorem to_map (R : Multiset ℕ → Multiset ℕ → ℕ → ℕ → Prop)
    (hR : ∀ D T α β, R D T α β ↔
      ∃ (X V F : Type) (_ : Fintype X) (_ : Fintype V) (_ : Fintype F)
        (p q b : X → X) (v : X → V) (f : X → F) (d : V → ℕ) (t : F → ℕ) (x0 : X),
        ((∀ x, p (p x) = x) ∧ (∀ x, q (q x) = x) ∧ (∀ x, b (b x) = x) ∧
          (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧ (∀ x, b x ≠ x) ∧
          (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x) ∧ (∀ x, v (b x) = v x) ∧ (∀ x, f (q x) = f x) ∧ (∀ x, f (b x) = f x)) ∧
        (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x y, v x = v y → f x = f y → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x y, f x = f y → v x = v y → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x y, v x = v y → u x = u y) → (∀ x y, f x = f y → u x = u y) →
          ∀ x y, u x = u y) ∧
        (¬ ∃ s : X → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧ ∀ x, s (b x) ≠ s x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧ (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (univ : Finset V).val.map d = D ∧ (univ : Finset F).val.map t = T ∧
        d (v x0) = α ∧ t (f x0) = β)
    {e n m : ℕ} {d0 : Fin n → ℕ} {t0 : Fin m → ℕ}
    (hd0 : ∀ i, 0 < d0 i) (ht0 : ∀ j, 0 < t0 j) (hs : ∑ i, d0 i = 2 * e) {α β : ℕ}
    (h : R ((univ : Finset (Fin n)).val.map d0) ((univ : Finset (Fin m)).val.map t0) α β) :
    ∃ M : FlagMap e, HasDegrees M d0 t0 ∧ ¬ IsOrientable M := by
  classical
  rw [hR] at h
  obtain ⟨X, V, F, _, _, _, p, q, b, v, f, d, t, x0, hc, hV, hF, hG, hN, hd, ht, hD, hT, -, -⟩ := h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hc
  obtain ⟨σ, hσ⟩ := exists_match hD
  obtain ⟨τ, hτ⟩ := exists_match hT
  have hcard : Fintype.card X = 4 * e := by
    have h1 : Fintype.card X = ∑ i, {x | v x = i}.ncard := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := v) (t := univ) (by simp)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp
    have h2 : ∑ i, d i = ∑ i, d0 i := by
      rw [← Equiv.sum_comp σ d0]
      exact Finset.sum_congr rfl (fun i _ => (hσ i).symm)
    rw [h1, Finset.sum_congr rfl (fun i _ => hd i), ← Finset.mul_sum, h2, hs]
    ring
  let ρ : X ≃ Flag e := Fintype.equivFinOfCardEq hcard
  have tr : ∀ {Y : Type} (g : X → Y) (y : Y),
      {x : Flag e | g (ρ.symm x) = y}.ncard = {x | g x = y}.ncard := by
    intro Y g y
    have : {x : Flag e | g (ρ.symm x) = y} = ρ '' {x | g x = y} := by
      ext x
      simp
    rw [this, Set.ncard_image_of_injective _ ρ.injective]
  apply assemble hd0 ht0
  refine ⟨fun x => ρ (p (ρ.symm x)), fun x => ρ (q (ρ.symm x)), fun x => σ (v (ρ.symm x)),
    fun x => τ (f (ρ.symm x)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [c1]
  · intro x; simp [c2]
  · intro x h; exact c4 (ρ.symm x) (by simpa using congrArg ρ.symm h)
  · intro x h; exact c5 (ρ.symm x) (by simpa using congrArg ρ.symm h)
  · intro x; simp [c7]
  · intro x h
    exact c8 (ρ.symm x) (by simpa using congrArg ρ.symm h)
  · intro x; simp [c9]
  · intro x; simp [c11]
  · intro i
    have h1 : {x : Flag e | σ (v (ρ.symm x)) = i} = {x | v (ρ.symm x) = σ.symm i} := by
      ext x; simp [Equiv.eq_symm_apply]
    rw [h1, tr v, hd, ← hσ]; simp
  · intro i
    have h1 : {x : Flag e | τ (f (ρ.symm x)) = i} = {x | f (ρ.symm x) = τ.symm i} := by
      ext x; simp [Equiv.eq_symm_apply]
    rw [h1, tr f, ht, ← hτ]; simp
  · intro a
    have h0 : ((univ.filter fun x : Flag e => (σ (v (ρ.symm x)), τ (f (ρ.symm x))) =
        (σ (v (ρ.symm a)), τ (f (ρ.symm a)))).card : ZMod 2) = 0 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_involution (fun x _ => ρ (b (ρ.symm x))) ?_ ?_ ?_ ?_
      · intro x _; exact (by decide : ((1 : ℕ) : ZMod 2) + ((1 : ℕ) : ZMod 2) = 0)
      · intro x _ _ h; exact c6 (ρ.symm x) (by simpa using congrArg ρ.symm h)
      · intro x hx; simpa [c10, c12] using hx
      · intro x _; simp [c3]
    exact (ZMod.natCast_eq_zero_iff_even).mp h0
  · intro u h1 h2 x y h
    have := hV (fun z => u (ρ z)) (fun z => by simpa using h1 (ρ z))
      (fun z w h3 h4 => h2 _ _ (by simp [h3, h4])) (ρ.symm x) (ρ.symm y) (σ.injective h)
    simpa using this
  · intro u h1 h2 x y h
    have := hF (fun z => u (ρ z)) (fun z => by simpa using h1 (ρ z))
      (fun z w h3 h4 => h2 _ _ (by simp [h3, h4])) (ρ.symm x) (ρ.symm y) (τ.injective h)
    simpa using this
  · intro u h1 h2 x y
    have := hG (fun z => u (ρ z)) (fun z w h3 => h1 _ _ (by simp [h3]))
      (fun z w h3 => h2 _ _ (by simp [h3])) (ρ.symm x) (ρ.symm y)
    simpa using this
  · intro _
    refine ⟨fun x => ρ (b (ρ.symm x)), fun x => by simp [c3], fun x => by simp [c10, c12], ?_⟩
    rintro ⟨s, s1, s2, s3⟩
    refine hN ⟨fun z => s (ρ z), fun z => by simpa using s1 (ρ z), fun z => by simpa using s2 (ρ z),
      fun z => ?_⟩
    have := s3 (ρ z) (by simpa using c6 z)
    simpa using this

end transfer

section pieces

theorem add_single (D : Multiset ℕ) (r : ℕ) : D + {r} = r ::ₘ D := by
  rw [add_comm, Multiset.singleton_add]

theorem piece_loop (R : Multiset ℕ → Multiset ℕ → ℕ → ℕ → Prop)
    (hR : ∀ D T α β, R D T α β ↔
      ∃ (X V F : Type) (_ : Fintype X) (_ : Fintype V) (_ : Fintype F)
        (p q b : X → X) (v : X → V) (f : X → F) (d : V → ℕ) (t : F → ℕ) (x0 : X),
        ((∀ x, p (p x) = x) ∧ (∀ x, q (q x) = x) ∧ (∀ x, b (b x) = x) ∧
          (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧ (∀ x, b x ≠ x) ∧
          (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x) ∧ (∀ x, v (b x) = v x) ∧ (∀ x, f (q x) = f x) ∧ (∀ x, f (b x) = f x)) ∧
        (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x y, v x = v y → f x = f y → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x y, f x = f y → v x = v y → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x y, v x = v y → u x = u y) → (∀ x y, f x = f y → u x = u y) →
          ∀ x y, u x = u y) ∧
        (¬ ∃ s : X → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧ ∀ x, s (b x) ≠ s x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧ (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (univ : Finset V).val.map d = D ∧ (univ : Finset F).val.map t = T ∧
        d (v x0) = α ∧ t (f x0) = β)
    (D T : Multiset ℕ) (x y : ℕ) (h : R (x ::ₘ D) (y ::ₘ T) x y) :
    R ((x + 2) ::ₘ D) ((y + 2) ::ₘ T) (x + 2) (y + 2) := by
  have := step R hR (X' := Fin 4) (V' := Fin 0) (F' := Fin 0)
    ![1, 0, 3, 2] ![2, 3, 0, 1]
    ![3, 2, 1, 0]
    ![none, none, none, none]
    ![none, none, none, none]
    (fun o => o.elim 2 (fun _ => 0)) (fun o => o.elim 2 (fun _ => 0)) 0 0
    (by decide)
    (cert_test ![0, 0, 0, 0] (fun o => o.elim 0 (fun _ => 0)) 6 (by decide) (by decide))
    (cert_test ![0, 0, 0, 0] (fun o => o.elim 0 (fun _ => 0)) 6 (by decide) (by decide))
    (cert_global ![0, 0, 0, 0] 0 6 (by decide) (by decide))
    (fin_degree _ _ (by decide)) (fin_degree _ _ (by decide)) (by decide) (by decide) h
  simpa [add_single] using this

theorem piece_digon (R : Multiset ℕ → Multiset ℕ → ℕ → ℕ → Prop)
    (hR : ∀ D T α β, R D T α β ↔
      ∃ (X V F : Type) (_ : Fintype X) (_ : Fintype V) (_ : Fintype F)
        (p q b : X → X) (v : X → V) (f : X → F) (d : V → ℕ) (t : F → ℕ) (x0 : X),
        ((∀ x, p (p x) = x) ∧ (∀ x, q (q x) = x) ∧ (∀ x, b (b x) = x) ∧
          (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧ (∀ x, b x ≠ x) ∧
          (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x) ∧ (∀ x, v (b x) = v x) ∧ (∀ x, f (q x) = f x) ∧ (∀ x, f (b x) = f x)) ∧
        (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x y, v x = v y → f x = f y → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x y, f x = f y → v x = v y → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x y, v x = v y → u x = u y) → (∀ x y, f x = f y → u x = u y) →
          ∀ x y, u x = u y) ∧
        (¬ ∃ s : X → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧ ∀ x, s (b x) ≠ s x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧ (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (univ : Finset V).val.map d = D ∧ (univ : Finset F).val.map t = T ∧
        d (v x0) = α ∧ t (f x0) = β)
    (D T : Multiset ℕ) (x y : ℕ) (h : R (x ::ₘ D) (y ::ₘ T) x y) :
    R ((x + 2) ::ₘ 2 ::ₘ D) ((y + 2) ::ₘ 2 ::ₘ T) 2 2 := by
  have := step R hR (X' := Fin 8) (V' := Fin 1) (F' := Fin 1)
    ![1, 0, 3, 2, 5, 4, 7, 6] ![2, 3, 0, 1, 6, 7, 4, 5]
    ![6, 7, 4, 5, 2, 3, 0, 1]
    ![none, none, some 0, some 0, some 0, some 0, none, none]
    ![some 0, none, some 0, none, some 0, none, some 0, none]
    (fun o => o.elim 2 (fun _ => 2)) (fun o => o.elim 2 (fun _ => 2)) 1 2
    (by decide)
    (cert_test ![0, 0, 2, 2, 2, 3, 0, 1] (fun o => o.elim 0 (fun _ => 2)) 6 (by decide) (by decide))
    (cert_test ![0, 1, 0, 1, 2, 3, 0, 1] (fun o => o.elim 1 (fun _ => 0)) 6 (by decide) (by decide))
    (cert_global ![0, 0, 0, 1, 0, 1, 0, 0] 0 6 (by decide) (by decide))
    (fin_degree _ _ (by decide)) (fin_degree _ _ (by decide)) (by decide) (by decide) h
  simpa [add_single] using this

theorem piece_p2 (R : Multiset ℕ → Multiset ℕ → ℕ → ℕ → Prop)
    (hR : ∀ D T α β, R D T α β ↔
      ∃ (X V F : Type) (_ : Fintype X) (_ : Fintype V) (_ : Fintype F)
        (p q b : X → X) (v : X → V) (f : X → F) (d : V → ℕ) (t : F → ℕ) (x0 : X),
        ((∀ x, p (p x) = x) ∧ (∀ x, q (q x) = x) ∧ (∀ x, b (b x) = x) ∧
          (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧ (∀ x, b x ≠ x) ∧
          (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x) ∧ (∀ x, v (b x) = v x) ∧ (∀ x, f (q x) = f x) ∧ (∀ x, f (b x) = f x)) ∧
        (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x y, v x = v y → f x = f y → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x y, f x = f y → v x = v y → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x y, v x = v y → u x = u y) → (∀ x y, f x = f y → u x = u y) →
          ∀ x y, u x = u y) ∧
        (¬ ∃ s : X → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧ ∀ x, s (b x) ≠ s x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧ (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (univ : Finset V).val.map d = D ∧ (univ : Finset F).val.map t = T ∧
        d (v x0) = α ∧ t (f x0) = β)
    (D T : Multiset ℕ) (x y : ℕ) (h : R (x ::ₘ D) (y ::ₘ T) x y) :
    R ((x + 2) ::ₘ 2 ::ₘ D) ((y + 4) ::ₘ T) 2 (y + 4) := by
  have := step R hR (X' := Fin 8) (V' := Fin 1) (F' := Fin 0)
    ![1, 0, 3, 2, 5, 4, 7, 6] ![2, 3, 0, 1, 6, 7, 4, 5]
    ![4, 5, 7, 6, 0, 1, 3, 2]
    ![some 0, some 0, none, none, some 0, some 0, none, none]
    ![none, none, none, none, none, none, none, none]
    (fun o => o.elim 2 (fun _ => 2)) (fun o => o.elim 4 (fun _ => 0)) 2 0
    (by decide)
    (cert_test ![0, 0, 2, 2, 0, 0, 2, 2] (fun o => o.elim 2 (fun _ => 0)) 6 (by decide) (by decide))
    (cert_test ![0, 0, 0, 2, 0, 0, 2, 2] (fun o => o.elim 0 (fun _ => 0)) 6 (by decide) (by decide))
    (cert_global ![0, 0, 0, 0, 0, 0, 0, 0] 0 6 (by decide) (by decide))
    (fin_degree _ _ (by decide)) (fin_degree _ _ (by decide)) (by decide) (by decide) h
  simpa [add_single] using this

theorem piece_p3 (R : Multiset ℕ → Multiset ℕ → ℕ → ℕ → Prop)
    (hR : ∀ D T α β, R D T α β ↔
      ∃ (X V F : Type) (_ : Fintype X) (_ : Fintype V) (_ : Fintype F)
        (p q b : X → X) (v : X → V) (f : X → F) (d : V → ℕ) (t : F → ℕ) (x0 : X),
        ((∀ x, p (p x) = x) ∧ (∀ x, q (q x) = x) ∧ (∀ x, b (b x) = x) ∧
          (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧ (∀ x, b x ≠ x) ∧
          (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x) ∧ (∀ x, v (b x) = v x) ∧ (∀ x, f (q x) = f x) ∧ (∀ x, f (b x) = f x)) ∧
        (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x y, v x = v y → f x = f y → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x y, f x = f y → v x = v y → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x y, v x = v y → u x = u y) → (∀ x y, f x = f y → u x = u y) →
          ∀ x y, u x = u y) ∧
        (¬ ∃ s : X → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧ ∀ x, s (b x) ≠ s x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧ (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (univ : Finset V).val.map d = D ∧ (univ : Finset F).val.map t = T ∧
        d (v x0) = α ∧ t (f x0) = β)
    (D T : Multiset ℕ) (x y : ℕ) (h : R (x ::ₘ D) (y ::ₘ T) x y) :
    R ((x + 1) ::ₘ 3 ::ₘ D) ((y + 4) ::ₘ T) 3 (y + 4) := by
  have := step R hR (X' := Fin 8) (V' := Fin 1) (F' := Fin 0)
    ![1, 0, 3, 2, 5, 4, 7, 6] ![2, 3, 0, 1, 6, 7, 4, 5]
    ![6, 5, 3, 2, 7, 1, 0, 4]
    ![some 0, some 0, none, none, some 0, some 0, some 0, some 0]
    ![none, none, none, none, none, none, none, none]
    (fun o => o.elim 1 (fun _ => 3)) (fun o => o.elim 4 (fun _ => 0)) 2 0
    (by decide)
    (cert_test ![0, 0, 2, 2, 0, 0, 0, 0] (fun o => o.elim 2 (fun _ => 0)) 6 (by decide) (by decide))
    (cert_test ![0, 0, 0, 2, 0, 0, 0, 0] (fun o => o.elim 0 (fun _ => 0)) 6 (by decide) (by decide))
    (cert_global ![0, 0, 0, 0, 0, 0, 0, 0] 0 6 (by decide) (by decide))
    (fin_degree _ _ (by decide)) (fin_degree _ _ (by decide)) (by decide) (by decide) h
  simpa [add_single] using this

theorem piece_p23 (R : Multiset ℕ → Multiset ℕ → ℕ → ℕ → Prop)
    (hR : ∀ D T α β, R D T α β ↔
      ∃ (X V F : Type) (_ : Fintype X) (_ : Fintype V) (_ : Fintype F)
        (p q b : X → X) (v : X → V) (f : X → F) (d : V → ℕ) (t : F → ℕ) (x0 : X),
        ((∀ x, p (p x) = x) ∧ (∀ x, q (q x) = x) ∧ (∀ x, b (b x) = x) ∧
          (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧ (∀ x, b x ≠ x) ∧
          (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x) ∧ (∀ x, v (b x) = v x) ∧ (∀ x, f (q x) = f x) ∧ (∀ x, f (b x) = f x)) ∧
        (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x y, v x = v y → f x = f y → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x y, f x = f y → v x = v y → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x y, v x = v y → u x = u y) → (∀ x y, f x = f y → u x = u y) →
          ∀ x y, u x = u y) ∧
        (¬ ∃ s : X → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧ ∀ x, s (b x) ≠ s x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧ (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (univ : Finset V).val.map d = D ∧ (univ : Finset F).val.map t = T ∧
        d (v x0) = α ∧ t (f x0) = β)
    (D T : Multiset ℕ) (x y : ℕ) (h : R (x ::ₘ D) (y ::ₘ T) x y) :
    R ((x + 4) ::ₘ 2 ::ₘ D) ((y + 3) ::ₘ 3 ::ₘ T) 2 3 := by
  have := step R hR (X' := Fin 12) (V' := Fin 1) (F' := Fin 1)
    ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10] ![2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9]
    ![10, 11, 7, 4, 3, 8, 9, 2, 5, 6, 0, 1]
    ![some 0, some 0, none, none, none, none, none, none, none, none, some 0, some 0]
    ![none, some 0, none, some 0, some 0, none, some 0, none, none, some 0, none, some 0]
    (fun o => o.elim 4 (fun _ => 2)) (fun o => o.elim 3 (fun _ => 3)) 2 1
    (by decide)
    (cert_test ![0, 0, 2, 2, 3, 2, 3, 2, 2, 3, 0, 1] (fun o => o.elim 2 (fun _ => 0)) 6 (by decide) (by decide))
    (cert_test ![0, 1, 0, 1, 3, 2, 3, 2, 2, 3, 0, 1] (fun o => o.elim 0 (fun _ => 1)) 6 (by decide) (by decide))
    (cert_global ![0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0] 0 6 (by decide) (by decide))
    (fin_degree _ _ (by decide)) (fin_degree _ _ (by decide)) (by decide) (by decide) h
  simpa [add_single] using this

theorem piece_p24 (R : Multiset ℕ → Multiset ℕ → ℕ → ℕ → Prop)
    (hR : ∀ D T α β, R D T α β ↔
      ∃ (X V F : Type) (_ : Fintype X) (_ : Fintype V) (_ : Fintype F)
        (p q b : X → X) (v : X → V) (f : X → F) (d : V → ℕ) (t : F → ℕ) (x0 : X),
        ((∀ x, p (p x) = x) ∧ (∀ x, q (q x) = x) ∧ (∀ x, b (b x) = x) ∧
          (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧ (∀ x, b x ≠ x) ∧
          (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x) ∧ (∀ x, v (b x) = v x) ∧ (∀ x, f (q x) = f x) ∧ (∀ x, f (b x) = f x)) ∧
        (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x y, v x = v y → f x = f y → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x y, f x = f y → v x = v y → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x y, v x = v y → u x = u y) → (∀ x y, f x = f y → u x = u y) →
          ∀ x y, u x = u y) ∧
        (¬ ∃ s : X → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧ ∀ x, s (b x) ≠ s x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧ (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (univ : Finset V).val.map d = D ∧ (univ : Finset F).val.map t = T ∧
        d (v x0) = α ∧ t (f x0) = β)
    (D T : Multiset ℕ) (x y : ℕ) (h : R (x ::ₘ D) (y ::ₘ T) x y) :
    R ((x + 4) ::ₘ 2 ::ₘ D) ((y + 2) ::ₘ 4 ::ₘ T) 2 4 := by
  have := step R hR (X' := Fin 12) (V' := Fin 1) (F' := Fin 1)
    ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10] ![2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9]
    ![3, 9, 6, 0, 11, 10, 2, 8, 7, 1, 5, 4]
    ![none, none, none, none, some 0, some 0, none, none, none, none, some 0, some 0]
    ![some 0, some 0, some 0, some 0, some 0, none, some 0, none, none, some 0, none, some 0]
    (fun o => o.elim 4 (fun _ => 2)) (fun o => o.elim 2 (fun _ => 4)) 7 4
    (by decide)
    (cert_test ![0, 0, 0, 0, 4, 4, 0, 6, 9, 0, 5, 4] (fun o => o.elim 0 (fun _ => 4)) 6 (by decide) (by decide))
    (cert_test ![0, 0, 0, 0, 6, 5, 0, 5, 7, 0, 5, 9] (fun o => o.elim 5 (fun _ => 0)) 6 (by decide) (by decide))
    (cert_global ![0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0] 0 6 (by decide) (by decide))
    (fin_degree _ _ (by decide)) (fin_degree _ _ (by decide)) (by decide) (by decide) h
  simpa [add_single] using this

theorem piece_p25 (R : Multiset ℕ → Multiset ℕ → ℕ → ℕ → Prop)
    (hR : ∀ D T α β, R D T α β ↔
      ∃ (X V F : Type) (_ : Fintype X) (_ : Fintype V) (_ : Fintype F)
        (p q b : X → X) (v : X → V) (f : X → F) (d : V → ℕ) (t : F → ℕ) (x0 : X),
        ((∀ x, p (p x) = x) ∧ (∀ x, q (q x) = x) ∧ (∀ x, b (b x) = x) ∧
          (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧ (∀ x, b x ≠ x) ∧
          (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x) ∧ (∀ x, v (b x) = v x) ∧ (∀ x, f (q x) = f x) ∧ (∀ x, f (b x) = f x)) ∧
        (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x y, v x = v y → f x = f y → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x y, f x = f y → v x = v y → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x y, v x = v y → u x = u y) → (∀ x y, f x = f y → u x = u y) →
          ∀ x y, u x = u y) ∧
        (¬ ∃ s : X → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧ ∀ x, s (b x) ≠ s x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧ (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (univ : Finset V).val.map d = D ∧ (univ : Finset F).val.map t = T ∧
        d (v x0) = α ∧ t (f x0) = β)
    (D T : Multiset ℕ) (x y : ℕ) (h : R (x ::ₘ D) (y ::ₘ T) x y) :
    R ((x + 4) ::ₘ 2 ::ₘ D) ((y + 1) ::ₘ 5 ::ₘ T) 2 5 := by
  have := step R hR (X' := Fin 12) (V' := Fin 1) (F' := Fin 1)
    ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10] ![2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9]
    ![2, 8, 0, 6, 11, 10, 3, 9, 1, 7, 5, 4]
    ![none, none, none, none, some 0, some 0, none, none, none, none, some 0, some 0]
    ![none, some 0, none, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0]
    (fun o => o.elim 4 (fun _ => 2)) (fun o => o.elim 1 (fun _ => 5)) 0 4
    (by decide)
    (cert_test ![0, 0, 0, 1, 4, 4, 1, 1, 1, 1, 4, 4] (fun o => o.elim 0 (fun _ => 4)) 6 (by decide) (by decide))
    (cert_test ![0, 1, 0, 1, 6, 7, 1, 1, 1, 1, 8, 9] (fun o => o.elim 0 (fun _ => 1)) 6 (by decide) (by decide))
    (cert_global ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1] 0 6 (by decide) (by decide))
    (fin_degree _ _ (by decide)) (fin_degree _ _ (by decide)) (by decide) (by decide) h
  simpa [add_single] using this

theorem piece_p34 (R : Multiset ℕ → Multiset ℕ → ℕ → ℕ → Prop)
    (hR : ∀ D T α β, R D T α β ↔
      ∃ (X V F : Type) (_ : Fintype X) (_ : Fintype V) (_ : Fintype F)
        (p q b : X → X) (v : X → V) (f : X → F) (d : V → ℕ) (t : F → ℕ) (x0 : X),
        ((∀ x, p (p x) = x) ∧ (∀ x, q (q x) = x) ∧ (∀ x, b (b x) = x) ∧
          (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧ (∀ x, b x ≠ x) ∧
          (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x) ∧ (∀ x, v (b x) = v x) ∧ (∀ x, f (q x) = f x) ∧ (∀ x, f (b x) = f x)) ∧
        (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x y, v x = v y → f x = f y → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x y, f x = f y → v x = v y → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x y, v x = v y → u x = u y) → (∀ x y, f x = f y → u x = u y) →
          ∀ x y, u x = u y) ∧
        (¬ ∃ s : X → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧ ∀ x, s (b x) ≠ s x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧ (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (univ : Finset V).val.map d = D ∧ (univ : Finset F).val.map t = T ∧
        d (v x0) = α ∧ t (f x0) = β)
    (D T : Multiset ℕ) (x y : ℕ) (h : R (x ::ₘ D) (y ::ₘ T) x y) :
    R ((x + 3) ::ₘ 3 ::ₘ D) ((y + 2) ::ₘ 4 ::ₘ T) 3 4 := by
  have := step R hR (X' := Fin 12) (V' := Fin 1) (F' := Fin 1)
    ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10] ![2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9]
    ![6, 8, 5, 10, 11, 2, 0, 9, 1, 7, 3, 4]
    ![none, none, some 0, some 0, some 0, some 0, none, none, none, none, some 0, some 0]
    ![some 0, none, some 0, none, some 0, some 0, some 0, some 0, none, some 0, none, some 0]
    (fun o => o.elim 3 (fun _ => 3)) (fun o => o.elim 2 (fun _ => 4)) 1 2
    (by decide)
    (cert_test ![0, 0, 2, 2, 2, 2, 0, 0, 1, 0, 3, 2] (fun o => o.elim 0 (fun _ => 2)) 6 (by decide) (by decide))
    (cert_test ![0, 1, 0, 1, 2, 2, 0, 0, 1, 0, 3, 2] (fun o => o.elim 1 (fun _ => 0)) 6 (by decide) (by decide))
    (cert_global ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 0 6 (by decide) (by decide))
    (fin_degree _ _ (by decide)) (fin_degree _ _ (by decide)) (by decide) (by decide) h
  simpa [add_single] using this

theorem piece_p35 (R : Multiset ℕ → Multiset ℕ → ℕ → ℕ → Prop)
    (hR : ∀ D T α β, R D T α β ↔
      ∃ (X V F : Type) (_ : Fintype X) (_ : Fintype V) (_ : Fintype F)
        (p q b : X → X) (v : X → V) (f : X → F) (d : V → ℕ) (t : F → ℕ) (x0 : X),
        ((∀ x, p (p x) = x) ∧ (∀ x, q (q x) = x) ∧ (∀ x, b (b x) = x) ∧
          (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧ (∀ x, b x ≠ x) ∧
          (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x) ∧ (∀ x, v (b x) = v x) ∧ (∀ x, f (q x) = f x) ∧ (∀ x, f (b x) = f x)) ∧
        (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x y, v x = v y → f x = f y → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x y, f x = f y → v x = v y → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x y, v x = v y → u x = u y) → (∀ x y, f x = f y → u x = u y) →
          ∀ x y, u x = u y) ∧
        (¬ ∃ s : X → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧ ∀ x, s (b x) ≠ s x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧ (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (univ : Finset V).val.map d = D ∧ (univ : Finset F).val.map t = T ∧
        d (v x0) = α ∧ t (f x0) = β)
    (D T : Multiset ℕ) (x y : ℕ) (h : R (x ::ₘ D) (y ::ₘ T) x y) :
    R ((x + 3) ::ₘ 3 ::ₘ D) ((y + 1) ::ₘ 5 ::ₘ T) 3 5 := by
  have := step R hR (X' := Fin 12) (V' := Fin 1) (F' := Fin 1)
    ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10] ![2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9]
    ![2, 9, 0, 8, 10, 6, 5, 11, 3, 1, 4, 7]
    ![none, none, none, none, some 0, some 0, some 0, some 0, none, none, some 0, some 0]
    ![none, some 0, none, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0]
    (fun o => o.elim 3 (fun _ => 3)) (fun o => o.elim 1 (fun _ => 5)) 0 4
    (by decide)
    (cert_test ![0, 0, 0, 1, 4, 4, 4, 4, 1, 1, 4, 4] (fun o => o.elim 0 (fun _ => 4)) 6 (by decide) (by decide))
    (cert_test ![0, 1, 0, 1, 10, 10, 10, 10, 1, 1, 8, 9] (fun o => o.elim 0 (fun _ => 1)) 6 (by decide) (by decide))
    (cert_global ![0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1] 0 6 (by decide) (by decide))
    (fin_degree _ _ (by decide)) (fin_degree _ _ (by decide)) (by decide) (by decide) h
  simpa [add_single] using this

theorem piece_k55 (R : Multiset ℕ → Multiset ℕ → ℕ → ℕ → Prop)
    (hR : ∀ D T α β, R D T α β ↔
      ∃ (X V F : Type) (_ : Fintype X) (_ : Fintype V) (_ : Fintype F)
        (p q b : X → X) (v : X → V) (f : X → F) (d : V → ℕ) (t : F → ℕ) (x0 : X),
        ((∀ x, p (p x) = x) ∧ (∀ x, q (q x) = x) ∧ (∀ x, b (b x) = x) ∧
          (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧ (∀ x, b x ≠ x) ∧
          (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x) ∧ (∀ x, v (b x) = v x) ∧ (∀ x, f (q x) = f x) ∧ (∀ x, f (b x) = f x)) ∧
        (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x y, v x = v y → f x = f y → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x y, f x = f y → v x = v y → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x y, v x = v y → u x = u y) → (∀ x y, f x = f y → u x = u y) →
          ∀ x y, u x = u y) ∧
        (¬ ∃ s : X → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧ ∀ x, s (b x) ≠ s x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧ (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (univ : Finset V).val.map d = D ∧ (univ : Finset F).val.map t = T ∧
        d (v x0) = α ∧ t (f x0) = β)
    (D T : Multiset ℕ) (x y : ℕ) (h : R (x ::ₘ D) (y ::ₘ T) x y) :
    R ((x + 3) ::ₘ 5 ::ₘ D) ((y + 3) ::ₘ 5 ::ₘ T) 5 5 := by
  have := step R hR (X' := Fin 16) (V' := Fin 1) (F' := Fin 1)
    ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14] ![2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13]
    ![9, 14, 13, 4, 3, 12, 8, 10, 6, 0, 7, 15, 5, 2, 1, 11]
    ![some 0, some 0, none, none, none, none, some 0, some 0, some 0, some 0, some 0, some 0, none, none, some 0, some 0]
    ![none, some 0, none, some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, none, some 0, none, some 0, none]
    (fun o => o.elim 3 (fun _ => 5)) (fun o => o.elim 3 (fun _ => 5)) 2 1
    (by decide)
    (cert_test ![0, 0, 2, 2, 3, 3, 1, 1, 1, 0, 1, 0, 3, 2, 1, 0] (fun o => o.elim 2 (fun _ => 0)) 6 (by decide) (by decide))
    (cert_test ![0, 1, 0, 1, 3, 3, 1, 1, 1, 0, 1, 0, 3, 2, 1, 0] (fun o => o.elim 0 (fun _ => 1)) 6 (by decide) (by decide))
    (cert_global ![0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] 0 6 (by decide) (by decide))
    (fin_degree _ _ (by decide)) (fin_degree _ _ (by decide)) (by decide) (by decide) h
  simpa [add_single] using this

end pieces

/-- The induction. `R D T a b` stands for: there is a nonorientable map with vertex
degrees `D` and face degrees `T` where a vertex of degree `a` meets a face of degree `b`.
Below the flat case and away from small vertex degrees every pair comes from a smaller one. -/
theorem induct (R : Multiset ℕ → Multiset ℕ → ℕ → ℕ → Prop)
    (dual : ∀ D T a b, R D T a b → R T D b a)
    (flat : ∀ (e : ℕ) (D T : Multiset ℕ) (a b : ℕ), (∀ i ∈ D, 0 < i) → (∀ i ∈ T, 0 < i) →
      D.sum = 2 * e → T.sum = 2 * e → D.card + T.card = e → a ∈ D → b ∈ T →
      2 ≤ a → 2 ≤ b → R D T a b)
    (low : ∀ (e : ℕ) (D T : Multiset ℕ) (a b : ℕ), (∀ i ∈ D, 0 < i) → (∀ i ∈ T, 0 < i) →
      D.sum = 2 * e → T.sum = 2 * e → D.card + T.card < e → a ∈ D → b ∈ T →
      2 ≤ a → 2 ≤ b → ¬ (a = 3 ∧ b = 3) → (∀ i ∈ D, i ≤ 6) → R D T a b)
    (loop : ∀ D T a b, R (a ::ₘ D) (b ::ₘ T) a b →
      R ((a + 2) ::ₘ D) ((b + 2) ::ₘ T) (a + 2) (b + 2))
    (p2 : ∀ D T x b, R (x ::ₘ D) (b ::ₘ T) x b →
      R ((x + 2) ::ₘ 2 ::ₘ D) ((b + 4) ::ₘ T) 2 (b + 4))
    (p3 : ∀ D T x b, R (x ::ₘ D) (b ::ₘ T) x b →
      R ((x + 1) ::ₘ 3 ::ₘ D) ((b + 4) ::ₘ T) 3 (b + 4))
    (pc : ∀ a b r s, (a, b, r, s) ∈ ([(2,2,2,2), (2,3,4,3), (2,4,4,2), (2,5,4,1), (3,4,3,2),
        (3,5,3,1), (5,5,3,3)] : List (ℕ × ℕ × ℕ × ℕ)) →
      ∀ D T x y, R (x ::ₘ D) (y ::ₘ T) x y →
        R ((x + r) ::ₘ a ::ₘ D) ((y + s) ::ₘ b ::ₘ T) a b) :
    ∀ (e : ℕ) (D T : Multiset ℕ) (a b : ℕ), (∀ i ∈ D, 0 < i) → (∀ i ∈ T, 0 < i) →
      D.sum = 2 * e → T.sum = 2 * e → D.card + T.card ≤ e → a ∈ D → b ∈ T →
      2 ≤ a → 2 ≤ b → (D.card + T.card = e ∨ ¬ (a = 3 ∧ b = 3)) → R D T a b := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  -- gluing a piece that contains the whole vertex `a` and the whole face `b`
  have both : ∀ a b r s, (a, b, r, s) ∈ ([(2,2,2,2), (2,3,4,3), (2,4,4,2), (2,5,4,1), (3,4,3,2),
        (3,5,3,1), (5,5,3,3)] : List (ℕ × ℕ × ℕ × ℕ)) → ∀ (D T : Multiset ℕ) (x y k : ℕ),
      (∀ i ∈ D, 0 < i) → (∀ i ∈ T, 0 < i) → D.sum = 2 * e → T.sum = 2 * e →
      a ∈ D → b ∈ T → x ∈ D → y ∈ T → 7 ≤ x → 7 ≤ y → a + r = 2 * k → b + s = 2 * k →
      D.card + T.card + k ≤ e + 2 → R D T a b := by
    intro a b r s hm D T x y k hD hT sD sT ha hb hx hy x7 y7 hr hs hk
    have hsmall : a ≤ 5 ∧ b ≤ 5 ∧ r ≤ 4 ∧ s ≤ 3 ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧ 1 ≤ s := by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      omega
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hsmall
    obtain ⟨D1, rfl⟩ := Multiset.exists_cons_of_mem hx
    obtain ⟨T1, rfl⟩ := Multiset.exists_cons_of_mem hy
    have ha' : a ∈ D1 := (Multiset.mem_cons.mp ha).resolve_left (by omega)
    have hb' : b ∈ T1 := (Multiset.mem_cons.mp hb).resolve_left (by omega)
    obtain ⟨D2, rfl⟩ := Multiset.exists_cons_of_mem ha'
    obtain ⟨T2, rfl⟩ := Multiset.exists_cons_of_mem hb'
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + r := ⟨x - r, by omega⟩
    obtain ⟨y', rfl⟩ : ∃ y', y = y' + s := ⟨y - s, by omega⟩
    apply pc a b r s hm
    simp only [Multiset.sum_cons, Multiset.card_cons] at sD sT hk
    refine ih (e - k) (by omega) _ _ _ _ ?_ ?_ ?_ ?_ ?_ (Multiset.mem_cons_self _ _)
      (Multiset.mem_cons_self _ _) (by omega) (by omega) (Or.inr (by omega))
    · intro i hi
      rcases Multiset.mem_cons.mp hi with rfl|hi
      · omega
      · exact hD i (by simp [hi])
    · intro i hi
      rcases Multiset.mem_cons.mp hi with rfl|hi
      · omega
      · exact hT i (by simp [hi])
    · simp only [Multiset.sum_cons]; omega
    · simp only [Multiset.sum_cons]; omega
    · simp only [Multiset.card_cons]; omega
  -- gluing a piece that contains the whole vertex `a` only
  have one : ∀ a r, (a = 2 ∧ r = 2 ∨ a = 3 ∧ r = 1) → ∀ (D T : Multiset ℕ) (x b : ℕ),
      (∀ i ∈ D, 0 < i) → (∀ i ∈ T, 0 < i) → D.sum = 2 * e → T.sum = 2 * e →
      a ∈ D → b ∈ T → x ∈ D → 7 ≤ x → 6 ≤ b → D.card + T.card < e → R D T a b := by
    intro a r har D T x b hD hT sD sT ha hb hx x7 b6 hk
    obtain ⟨D1, rfl⟩ := Multiset.exists_cons_of_mem hx
    obtain ⟨T1, rfl⟩ := Multiset.exists_cons_of_mem hb
    have ha' : a ∈ D1 := (Multiset.mem_cons.mp ha).resolve_left (by omega)
    obtain ⟨D2, rfl⟩ := Multiset.exists_cons_of_mem ha'
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + r := ⟨x - r, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 4 := ⟨b - 4, by omega⟩
    simp only [Multiset.sum_cons, Multiset.card_cons] at sD sT hk
    have hR : R (x' ::ₘ D2) (b' ::ₘ T1) x' b' := by
      refine ih (e - 2) (by omega) _ _ _ _ ?_ ?_ ?_ ?_ ?_ (Multiset.mem_cons_self _ _)
        (Multiset.mem_cons_self _ _) (by omega) (by omega) (Or.inr (by omega))
      · intro i hi
        rcases Multiset.mem_cons.mp hi with rfl|hi
        · omega
        · exact hD i (by simp [hi])
      · intro i hi
        rcases Multiset.mem_cons.mp hi with rfl|hi
        · omega
        · exact hT i (by simp [hi])
      · simp only [Multiset.sum_cons]; omega
      · simp only [Multiset.sum_cons]; omega
      · simp only [Multiset.card_cons]; omega
    rcases har with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
    · exact p2 _ _ _ _ hR
    · exact p3 _ _ _ _ hR
  -- a twisted loop at the corner itself
  have lp : ∀ (D T : Multiset ℕ) (a b : ℕ),
      (∀ i ∈ D, 0 < i) → (∀ i ∈ T, 0 < i) → D.sum = 2 * e → T.sum = 2 * e →
      a ∈ D → b ∈ T → 4 ≤ a → 4 ≤ b → D.card + T.card < e →
      (D.card + T.card + 1 = e ∨ ¬ (a = 5 ∧ b = 5)) → R D T a b := by
    intro D T a b hD hT sD sT ha hb a4 b4 hk h5
    obtain ⟨D1, rfl⟩ := Multiset.exists_cons_of_mem ha
    obtain ⟨T1, rfl⟩ := Multiset.exists_cons_of_mem hb
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    apply loop
    simp only [Multiset.sum_cons, Multiset.card_cons] at sD sT hk h5
    refine ih (e - 1) (by omega) _ _ _ _ ?_ ?_ ?_ ?_ ?_ (Multiset.mem_cons_self _ _)
      (Multiset.mem_cons_self _ _) (by omega) (by omega) ?_
    · intro i hi
      rcases Multiset.mem_cons.mp hi with rfl|hi
      · omega
      · exact hD i (by simp [hi])
    · intro i hi
      rcases Multiset.mem_cons.mp hi with rfl|hi
      · omega
      · exact hT i (by simp [hi])
    · simp only [Multiset.sum_cons]; omega
    · simp only [Multiset.sum_cons]; omega
    · simp only [Multiset.card_cons]; omega
    · simp only [Multiset.card_cons]; omega
  -- up to duality the corner is of one of the kinds above
  have side : ∀ (D T : Multiset ℕ) (a b x y : ℕ),
      (∀ i ∈ D, 0 < i) → (∀ i ∈ T, 0 < i) → D.sum = 2 * e → T.sum = 2 * e →
      a ∈ D → b ∈ T → x ∈ D → y ∈ T → 7 ≤ x → 7 ≤ y → D.card + T.card < e →
      2 ≤ a → 2 ≤ b → ¬ (a = 3 ∧ b = 3) → (a = 2 ∨ a = 3 ∧ b ≠ 2 ∨ 4 ≤ a ∧ 4 ≤ b) →
      R D T a b := by
    intro D T a b x y hD hT sD sT ha hb hx hy x7 y7 hk a2 b2 h3 hc
    rcases hc with rfl|⟨rfl, hb2⟩|⟨a4, b4⟩
    · by_cases b6 : 6 ≤ b
      · exact one 2 2 (by omega) D T x b hD hT sD sT ha hb hx x7 b6 hk
      · have : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
        rcases this with rfl|rfl|rfl|rfl
        · exact both 2 2 2 2 (by simp) D T x y 2 hD hT sD sT ha hb hx hy x7 y7 rfl rfl (by omega)
        · exact both 2 3 4 3 (by simp) D T x y 3 hD hT sD sT ha hb hx hy x7 y7 rfl rfl (by omega)
        · exact both 2 4 4 2 (by simp) D T x y 3 hD hT sD sT ha hb hx hy x7 y7 rfl rfl (by omega)
        · exact both 2 5 4 1 (by simp) D T x y 3 hD hT sD sT ha hb hx hy x7 y7 rfl rfl (by omega)
    · by_cases b6 : 6 ≤ b
      · exact one 3 1 (by omega) D T x b hD hT sD sT ha hb hx x7 b6 hk
      · have : b = 4 ∨ b = 5 := by omega
        rcases this with rfl|rfl
        · exact both 3 4 3 2 (by simp) D T x y 3 hD hT sD sT ha hb hx hy x7 y7 rfl rfl (by omega)
        · exact both 3 5 3 1 (by simp) D T x y 3 hD hT sD sT ha hb hx hy x7 y7 rfl rfl (by omega)
    · by_cases h5 : D.card + T.card + 1 = e ∨ ¬ (a = 5 ∧ b = 5)
      · exact lp D T a b hD hT sD sT ha hb a4 b4 hk h5
      · obtain ⟨rfl, rfl⟩ : a = 5 ∧ b = 5 := by omega
        exact both 5 5 3 3 (by simp) D T x y 4 hD hT sD sT ha hb hx hy x7 y7 rfl rfl (by omega)
  intro D T a b hD hT sD sT hle ha hb a2 b2 h3
  rcases Nat.lt_or_eq_of_le hle with hlt|heq
  · have h3' : ¬ (a = 3 ∧ b = 3) := h3.resolve_left (by omega)
    by_cases lD : ∀ i ∈ D, i ≤ 6
    · exact low e D T a b hD hT sD sT hlt ha hb a2 b2 h3' lD
    by_cases lT : ∀ i ∈ T, i ≤ 6
    · exact dual _ _ _ _ (low e T D b a hT hD sT sD (by omega) hb ha b2 a2 (by omega) lT)
    push Not at lD lT
    obtain ⟨x, hx, x7⟩ := lD
    obtain ⟨y, hy, y7⟩ := lT
    by_cases hc : a = 2 ∨ a = 3 ∧ b ≠ 2 ∨ 4 ≤ a ∧ 4 ≤ b
    · exact side D T a b x y hD hT sD sT ha hb hx hy x7 y7 hlt a2 b2 h3' hc
    · exact dual _ _ _ _ (side T D b a y x hT hD sT sD hb ha hy hx y7 x7 (by omega) b2 a2
        (by omega) (by omega))
  · exact flat e D T a b hD hT sD sT heq ha hb a2 b2

theorem exists_list (D : Multiset ℕ) :
    ∃ d : Fin D.card → ℕ, (univ : Finset (Fin D.card)).val.map d = D := by
  refine Quotient.inductionOn D (fun l => ⟨l.get, ?_⟩)
  have h : (univ : Finset (Fin l.length)).val.map l.get = (l : Multiset ℕ) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  exact h

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2008_00573.main := by
  intro h1 h2 e n m hn hm d t hd ht sd st hle
  obtain ⟨R, hR⟩ : ∃ R : Multiset ℕ → Multiset ℕ → ℕ → ℕ → Prop, ∀ D T α β, R D T α β ↔
      ∃ (X V F : Type) (_ : Fintype X) (_ : Fintype V) (_ : Fintype F)
        (p q b : X → X) (v : X → V) (f : X → F) (d : V → ℕ) (t : F → ℕ) (x0 : X),
        ((∀ x, p (p x) = x) ∧ (∀ x, q (q x) = x) ∧ (∀ x, b (b x) = x) ∧
          (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧ (∀ x, b x ≠ x) ∧
          (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x) ∧ (∀ x, v (b x) = v x) ∧ (∀ x, f (q x) = f x) ∧ (∀ x, f (b x) = f x)) ∧
        (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x y, v x = v y → f x = f y → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x y, f x = f y → v x = v y → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : X → Bool, (∀ x y, v x = v y → u x = u y) → (∀ x y, f x = f y → u x = u y) →
          ∀ x y, u x = u y) ∧
        (¬ ∃ s : X → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧ ∀ x, s (b x) ≠ s x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧ (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (univ : Finset V).val.map d = D ∧ (univ : Finset F).val.map t = T ∧
        d (v x0) = α ∧ t (f x0) = β :=
    ⟨fun D T α β => _, fun _ _ _ _ => Iff.rfl⟩
  have key := induct R (fun D T a b h => dual_step R hR h)
    (by
      intro e D T a b hD hT sD sT hc ha hb a2 b2
      obtain ⟨d, hd⟩ := exists_list D
      obtain ⟨t, ht⟩ := exists_list T
      have ha' := ha
      have hb' := hb
      rw [← hd] at ha'
      rw [← ht] at hb'
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp ha'
      obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hb'
      obtain ⟨M, hM, hN, x, hx, hy⟩ := h1 e D.card T.card (Multiset.card_pos_iff_exists_mem.mpr ⟨a, ha⟩)
        (Multiset.card_pos_iff_exists_mem.mpr ⟨b, hb⟩) d t
        (fun i => hD _ (by
          have : d i ∈ (univ : Finset (Fin D.card)).val.map d := Multiset.mem_map_of_mem d (mem_univ i)
          rwa [hd] at this))
        (fun i => hT _ (by
          have : t i ∈ (univ : Finset (Fin T.card)).val.map t := Multiset.mem_map_of_mem t (mem_univ i)
          rwa [ht] at this))
        ((congrArg Multiset.sum hd).trans sD) ((congrArg Multiset.sum ht).trans sT) hc i j
        (by omega) (by omega)
      have := of_map R hR M hM hN x (d i) (t j) hx hy
      rwa [hd, ht, hi, hj] at this)
    (by
      intro e D T a b hD hT sD sT hc ha hb a2 b2 h3 h6
      obtain ⟨d, hd⟩ := exists_list D
      obtain ⟨t, ht⟩ := exists_list T
      have ha' := ha
      have hb' := hb
      rw [← hd] at ha'
      rw [← ht] at hb'
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp ha'
      obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hb'
      have memd : ∀ i, d i ∈ D := fun i => by
        have : d i ∈ (univ : Finset (Fin D.card)).val.map d := Multiset.mem_map_of_mem d (mem_univ i)
        rwa [hd] at this
      have memt : ∀ i, t i ∈ T := fun i => by
        have : t i ∈ (univ : Finset (Fin T.card)).val.map t := Multiset.mem_map_of_mem t (mem_univ i)
        rwa [ht] at this
      obtain ⟨M, hM, hN, x, hx, hy⟩ := h2 e D.card T.card (Multiset.card_pos_iff_exists_mem.mpr ⟨a, ha⟩)
        (Multiset.card_pos_iff_exists_mem.mpr ⟨b, hb⟩) d t
        (fun i => hD _ (memd i)) (fun i => hT _ (memt i))
        ((congrArg Multiset.sum hd).trans sD) ((congrArg Multiset.sum ht).trans sT) hc
        (fun i => h6 _ (memd i)) i j (by omega) (by omega) (by omega)
      have := of_map R hR M hM hN x (d i) (t j) hx hy
      rwa [hd, ht, hi, hj] at this)
    (fun D T a b h => piece_loop R hR D T a b h)
    (fun D T x b h => piece_p2 R hR D T x b h)
    (fun D T x b h => piece_p3 R hR D T x b h)
    (by
      intro a b r s hm D T x y h
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|
        ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩
      · exact piece_digon R hR D T x y h
      · exact piece_p23 R hR D T x y h
      · exact piece_p24 R hR D T x y h
      · exact piece_p25 R hR D T x y h
      · exact piece_p34 R hR D T x y h
      · exact piece_p35 R hR D T x y h
      · exact piece_k55 R hR D T x y h)
  -- a starting corner: both lists have average above two, and not all entries are three
  have big : ∀ {k : ℕ} (g : Fin k → ℕ) (c s : ℕ), ∑ i, g i = s → k * c < s → ∃ i, c < g i := by
    intro k g c s hs h
    by_contra hcon
    push Not at hcon
    have := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin k))) => hcon i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  obtain ⟨i, j, hi, hj, hij⟩ : ∃ i j, 2 < d i ∧ 2 < t j ∧ ¬ (d i = 3 ∧ t j = 3) := by
    obtain ⟨i, hi⟩ := big d 2 _ sd (by omega)
    obtain ⟨j, hj⟩ := big t 2 _ st (by omega)
    by_cases h : d i = 3 ∧ t j = 3
    · by_cases h4 : n * 3 < 2 * e
      · obtain ⟨i', hi'⟩ := big d 3 _ sd h4
        exact ⟨i', j, by omega, hj, by omega⟩
      · obtain ⟨j', hj'⟩ := big t 3 _ st (by omega)
        exact ⟨i, j', hi, by omega, by omega⟩
    · exact ⟨i, j, hi, hj, h⟩
  exact to_map R hR hd ht sd (key e _ _ (d i) (t j)
    (by intro k hk; obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hk; exact hd i)
    (by intro k hk; obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hk; exact ht i)
    sd st (by simpa using hle) (Multiset.mem_map_of_mem d (mem_univ i))
    (Multiset.mem_map_of_mem t (mem_univ j)) (by omega) (by omega) (Or.inr hij))

end OMA.R_arxiv_2008_00573_R2
