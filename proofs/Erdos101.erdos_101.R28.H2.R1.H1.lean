import OMAReductions.R_Erdos101_erdos_101_R28_H2_R1

/-! Extraction by partitioning ordered vertices into consecutive blocks. -/

open Finset
open scoped Classical

namespace StripExtraction

lemma ranks {α : Type} (S : Finset α) (f : α → ℝ) (hi : Set.InjOn f ↑S) :
    ∃ r : α → ℕ, (∀ x ∈ S, r x < S.card) ∧ Set.InjOn r ↑S ∧
      ∀ x ∈ S, ∀ y ∈ S, f x ≤ f y → r x ≤ r y := by
  let A := fun x => S.filter fun z => f z < f x
  have sub : ∀ x y, f x ≤ f y → A x ⊆ A y := by
    intro x y h z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_of_lt_of_le (mem_filter.mp hz).2 h⟩
  have strict : ∀ x ∈ S, ∀ y, f x < f y → (A x).card < (A y).card := by
    intro x hx y h
    exact card_lt_card ⟨sub x y h.le, fun t =>
      (lt_irrefl (f x)) (mem_filter.mp (t (show x ∈ A y from mem_filter.mpr ⟨hx,h⟩))).2⟩
  refine ⟨fun x => (A x).card, ?_, ?_, fun x _ y _ h => card_le_card (sub x y h)⟩
  · intro x hx
    exact card_lt_card ⟨filter_subset _ _, fun t => lt_irrefl (f x) (mem_filter.mp (t hx)).2⟩
  · intro x hx y hy h
    exact hi hx hy (le_antisymm (le_of_not_gt fun t => (strict y hy x t).ne h.symm)
      (le_of_not_gt fun t => (strict x hx y t).ne h))

lemma collisions {α β : Type} (S : Finset α) (D : Finset β) (E : β → α → Prop)
    (r : α → ℕ) (w : ℕ) (hw : 0 < w) (hi : Set.InjOn r ↑S)
    (lin : ∀ e ∈ D, ∀ g ∈ D, ∀ x y, E e x → E e y → E g x → E g y → x ≠ y → e = g)
    (bad : ∀ e ∈ D, ¬ Set.InjOn (fun x => r x / w) ↑(S.filter (E e))) :
    D.card ≤ S.card * w := by
  have pairs : ∀ e ∈ D, ∃ x y, x ∈ S ∧ y ∈ S ∧ E e x ∧ E e y ∧
      r x / w = r y / w ∧ x ≠ y := by
    intro e he
    by_contra h
    apply bad e he
    intro x hx y hy eq
    exact Classical.byContradiction fun ne => h ⟨x,y,(mem_filter.mp hx).1,(mem_filter.mp hy).1,
      (mem_filter.mp hx).2,(mem_filter.mp hy).2,eq,ne⟩
  by_cases h : D.Nonempty
  · obtain ⟨e,he⟩ := h
    obtain ⟨a,_⟩ := pairs e he
    let : Nonempty α := ⟨a⟩
    choose! x y p using pairs
    rw [← card_range w, ← card_product]
    apply card_le_card_of_injOn (fun i => (x i, r (y i) % w))
    · intro i hi'
      exact mem_product.mpr ⟨(p i hi').1, mem_range.mpr (Nat.mod_lt _ hw)⟩
    intro i hI j hJ eq
    obtain ⟨_,yi,xi',yi',di,ne⟩ := p i hI
    obtain ⟨_,yj,xj',yj',dj,_⟩ := p j hJ
    have ex : x i = x j := congrArg Prod.fst eq
    have em : r (y i) % w = r (y j) % w := congrArg Prod.snd eq
    have ey : y i = y j := by
      apply hi yi yj
      calc
        _ = w * (r (y i) / w) + r (y i) % w := (Nat.div_add_mod _ _).symm
        _ = r (y j) := by rw [← di, ex, dj, em, Nat.div_add_mod]
    exact lin i hI j hJ _ _ xi' yi' (ex.symm ▸ xj') (ey.symm ▸ yj') ne
  · simp [not_nonempty_iff_eq_empty.mp h]

end StripExtraction

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R28_H2_R1.H1 := by
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (4 / ε)
  have hk : 0 < (K : ℝ) := lt_trans (by positivity) hK
  have kp : 0 < K := by exact_mod_cast hk
  have big := (div_lt_iff₀ hε).mp hK
  let T := (range K).powerset
  have tp : 0 < (T.card : ℝ) := by simp [T] <;> positivity
  let δ := ε / 2 / T.card
  have dp : 0 < δ := by unfold δ; positivity
  refine ⟨δ,dp,K,?_⟩
  intro α β S B f E hn hf four lin dense
  obtain ⟨r,hr,hi,hm⟩ := StripExtraction.ranks S f hf
  let w := S.card / K + 1
  have hw : 0 < w := Nat.succ_pos _
  let q := fun x => r x / w
  have bound : ∀ x ∈ S, q x < K := by
    intro x hx
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    apply lt_trans (hr x hx)
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self _)
  have mono : ∀ x ∈ S, ∀ y ∈ S, f x ≤ f y → q x ≤ q y :=
    fun x hx y hy h => Nat.div_le_div_right (hm x hx y hy h)
  let P := fun e => Set.InjOn q ↑(S.filter (E e))
  let G := B.filter P
  let D := B.filter fun e => ¬ P e
  have small := StripExtraction.collisions S D E r w hw hi
    (fun e he g hg => lin e (mem_filter.mp he).1 g (mem_filter.mp hg).1)
    (fun e he => (mem_filter.mp he).2)
  have size : (D.card : ℝ) ≤ ε / 2 * (S.card : ℝ)^2 := by
    have ww : w * K ≤ 2 * S.card := by
      unfold w
      rw [add_mul, one_mul, two_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) hn
    have wr : (w : ℝ) * K ≤ 2 * S.card := by exact_mod_cast ww
    have dr : (D.card : ℝ) ≤ S.card * (w : ℝ) := by exact_mod_cast small
    apply le_trans dr
    apply le_of_mul_le_mul_right _ hk
    nlinarith only [mul_le_mul_of_nonneg_left wr (Nat.cast_nonneg (α := ℝ) S.card),
      mul_le_mul_of_nonneg_right big.le (sq_nonneg (S.card : ℝ))]
  have part : (G.card : ℝ) + D.card = B.card := by
    exact_mod_cast B.card_filter_add_card_filter_not P
  have many : ε / 2 * (S.card : ℝ)^2 < G.card := by linarith
  let color := fun e => (S.filter (E e)).image q
  have maps : ∀ e ∈ G, color e ∈ T := by
    intro e _
    apply mem_powerset.mpr
    intro i hi'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
    exact mem_range.mpr (bound x (mem_filter.mp hx).1)
  let u := δ * (S.card : ℝ)^2
  have up : 0 ≤ u := by unfold u; positivity
  have enough : T.card * ⌊u⌋₊ < G.card := by
    suffices (T.card : ℝ) * (⌊u⌋₊ : ℝ) < G.card by exact_mod_cast this
    apply lt_of_le_of_lt _ many
    calc
      _ ≤ (T.card : ℝ) * u := mul_le_mul_of_nonneg_left (Nat.floor_le up) tp.le
      _ = _ := by unfold u δ; field_simp
  obtain ⟨A,_,large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps enough
  let C := G.filter fun e => color e = A
  have cl : u < C.card := (Nat.floor_lt up).mp large
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < C.card by exact_mod_cast (lt_of_le_of_lt up cl))
  have get : ∀ g ∈ C, g ∈ B ∧ P g ∧ color g = A := by
    intro g hg
    obtain ⟨hg',ha⟩ := mem_filter.mp hg
    exact ⟨(mem_filter.mp hg').1,(mem_filter.mp hg').2,ha⟩
  obtain ⟨eb,ep,ea⟩ := get e he
  have ac : A.card = 4 := by
    rw [← ea]
    exact (card_image_iff.mpr ep).trans (four e eb)
  let t := A.orderEmbOfFin ac
  have hit : ∀ g ∈ C, ∀ i : Fin 4, ∃ x ∈ S, E g x ∧ q x = t i := by
    intro g hg i
    have h : t i ∈ color g := by
      rw [(get g hg).2.2]
      exact A.orderEmbOfFin_mem ac i
    obtain ⟨x,hx,eq⟩ := mem_image.mp h
    exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,eq⟩
  have cut : ∀ i : Fin 4, ∃ a : ℝ, ∀ x ∈ S, (q x < t i → f x < a) ∧
      (t i ≤ q x → a ≤ f x) := by
    intro i
    obtain ⟨x,hx,_,eq⟩ := hit e he i
    obtain ⟨y,hy,minimal⟩ := (S.filter fun z => t i ≤ q z).exists_min_image f
      ⟨x,mem_filter.mpr ⟨hx,eq.ge⟩⟩
    obtain ⟨ys,yi⟩ := mem_filter.mp hy
    refine ⟨f y, fun z hz => ⟨fun h => lt_of_not_ge fun h' => ?_,
      fun h => minimal z (mem_filter.mpr ⟨hz,h⟩)⟩⟩
    exact h.not_ge (yi.trans (mono y ys z hz h'))
  obtain ⟨a,ha⟩ := cut 1
  obtain ⟨b,hb⟩ := cut 2
  obtain ⟨d,hd⟩ := cut 3
  refine ⟨a,b,d,C,fun g hg => (get g hg).1,?_,cl⟩
  intro g hg
  obtain ⟨x,hx,ex,rx⟩ := hit g hg 0
  obtain ⟨y,hy,ey,ry⟩ := hit g hg 1
  obtain ⟨z,hz,ez,rz⟩ := hit g hg 2
  obtain ⟨v,hv,ev,rv⟩ := hit g hg 3
  exact ⟨⟨x,hx,ex,(ha x hx).1 (rx.trans_lt (t.strictMono (by decide)))⟩,
    ⟨y,hy,ey,(ha y hy).2 ry.ge,(hb y hy).1 (ry.trans_lt (t.strictMono (by decide)))⟩,
    ⟨z,hz,ez,(hb z hz).2 rz.ge,(hd z hz).1 (rz.trans_lt (t.strictMono (by decide)))⟩,
    ⟨v,hv,ev,(hd v hv).2 rv.ge⟩⟩
