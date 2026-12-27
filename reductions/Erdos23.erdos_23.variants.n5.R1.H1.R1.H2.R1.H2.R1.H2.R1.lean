import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step Erdos23.erdos_23.variants.n5.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381822

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1

/- A has size ten. Use an edge fee with a correction from the gains
   of independent sets to exclude the upper edge count 99, without
   assuming saturation. The remaining graph is saturated. Delete A
   and the k vertices with neighborhood A. This leaves 13-k rows C,
   all nonisolated. Each column in A sees a maximal independent set
   of rows. Bound the independence number of the row graph by taking
   a heaviest maximum independent set B. The last two inequalities
   express cuts of C minus an independent set and arbitrary cuts
   of C after orienting the ten columns optimally.
   The four cases have k = 0, 1, 2, 3 respectively. -/
def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
      (A C B : Finset (Fin 23)) (q k d : ℕ),
    let s (x : Fin 23) := (F.neighborFinset x ∩ A).card
    let t (x : Fin 23) := (F.neighborFinset x ∩ C).card
    let ind (U : Finset (Fin 23)) := ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y
    F.CliqueFree 3 → Disjoint A C → A.card = 10 → C.card + k = 13 →
    d = (if k = 0 then 9 else 10) →
    20 ≤ q → 4*q ≤ C.card*C.card → 88+q ≤ C.card*d + 10*k →
    (∑ x ∈ C, t x) = 2*q → 88 ≤ q + 10*k + (∑ a ∈ A, t a) →
    (∀ x ∈ C, 1 ≤ s x ∧ 1 ≤ t x ∧ s x + t x ≤ d) →
    (∀ a ∈ A, t a + k ≤ 8 ∧
      ∀ x ∈ C, ¬ F.Adj a x → ∃ y ∈ C, F.Adj a y ∧ F.Adj x y) →
    B ⊆ C → ind B →
    (∀ U ⊆ C, ind U →
      U.card ≤ B.card ∧
      (U.card = B.card → (∑ x ∈ U, t x) ≤ ∑ x ∈ B, t x) ∧
      (∑ x ∈ U, (t x - s x)) ≤ q-20 ∧
      ∀ T ⊆ C \ U,
        40 + 2*(∑ x ∈ T, (F.neighborFinset x ∩ ((C \ U) \ T)).card) ≤
          (C \ U).card*d) →
    (∀ T ⊆ C,
      20 + (∑ x ∈ T, (F.neighborFinset x ∩ (C \ T)).card) ≤
        q + ∑ p ∈ A, min (F.neighborFinset p ∩ T).card
          (k + (F.neighborFinset p ∩ (C \ T)).card)) →
    k = 0 → 7 ≤ B.card → B.card ≤ 8 → False

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
      (A C B : Finset (Fin 23)) (q k d : ℕ),
    let s (x : Fin 23) := (F.neighborFinset x ∩ A).card
    let t (x : Fin 23) := (F.neighborFinset x ∩ C).card
    let ind (U : Finset (Fin 23)) := ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y
    F.CliqueFree 3 → Disjoint A C → A.card = 10 → C.card + k = 13 →
    d = (if k = 0 then 9 else 10) →
    20 ≤ q → 4*q ≤ C.card*C.card → 88+q ≤ C.card*d + 10*k →
    (∑ x ∈ C, t x) = 2*q → 88 ≤ q + 10*k + (∑ a ∈ A, t a) →
    (∀ x ∈ C, 1 ≤ s x ∧ 1 ≤ t x ∧ s x + t x ≤ d) →
    (∀ a ∈ A, t a + k ≤ 8 ∧
      ∀ x ∈ C, ¬ F.Adj a x → ∃ y ∈ C, F.Adj a y ∧ F.Adj x y) →
    B ⊆ C → ind B →
    (∀ U ⊆ C, ind U →
      U.card ≤ B.card ∧
      (U.card = B.card → (∑ x ∈ U, t x) ≤ ∑ x ∈ B, t x) ∧
      (∑ x ∈ U, (t x - s x)) ≤ q-20 ∧
      ∀ T ⊆ C \ U,
        40 + 2*(∑ x ∈ T, (F.neighborFinset x ∩ ((C \ U) \ T)).card) ≤
          (C \ U).card*d) →
    (∀ T ⊆ C,
      20 + (∑ x ∈ T, (F.neighborFinset x ∩ (C \ T)).card) ≤
        q + ∑ p ∈ A, min (F.neighborFinset p ∩ T).card
          (k + (F.neighborFinset p ∩ (C \ T)).card)) →
    k = 1 → 5 ≤ B.card → B.card ≤ 8 → False

def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
      (A C B : Finset (Fin 23)) (q k d : ℕ),
    let s (x : Fin 23) := (F.neighborFinset x ∩ A).card
    let t (x : Fin 23) := (F.neighborFinset x ∩ C).card
    let ind (U : Finset (Fin 23)) := ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y
    F.CliqueFree 3 → Disjoint A C → A.card = 10 → C.card + k = 13 →
    d = (if k = 0 then 9 else 10) →
    20 ≤ q → 4*q ≤ C.card*C.card → 88+q ≤ C.card*d + 10*k →
    (∑ x ∈ C, t x) = 2*q → 88 ≤ q + 10*k + (∑ a ∈ A, t a) →
    (∀ x ∈ C, 1 ≤ s x ∧ 1 ≤ t x ∧ s x + t x ≤ d) →
    (∀ a ∈ A, t a + k ≤ 8 ∧
      ∀ x ∈ C, ¬ F.Adj a x → ∃ y ∈ C, F.Adj a y ∧ F.Adj x y) →
    B ⊆ C → ind B →
    (∀ U ⊆ C, ind U →
      U.card ≤ B.card ∧
      (U.card = B.card → (∑ x ∈ U, t x) ≤ ∑ x ∈ B, t x) ∧
      (∑ x ∈ U, (t x - s x)) ≤ q-20 ∧
      ∀ T ⊆ C \ U,
        40 + 2*(∑ x ∈ T, (F.neighborFinset x ∩ ((C \ U) \ T)).card) ≤
          (C \ U).card*d) →
    (∀ T ⊆ C,
      20 + (∑ x ∈ T, (F.neighborFinset x ∩ (C \ T)).card) ≤
        q + ∑ p ∈ A, min (F.neighborFinset p ∩ T).card
          (k + (F.neighborFinset p ∩ (C \ T)).card)) →
    k = 2 → 5 ≤ B.card → B.card ≤ 7 → False

def H4 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
      (A C B : Finset (Fin 23)) (q k d : ℕ),
    let s (x : Fin 23) := (F.neighborFinset x ∩ A).card
    let t (x : Fin 23) := (F.neighborFinset x ∩ C).card
    let ind (U : Finset (Fin 23)) := ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y
    F.CliqueFree 3 → Disjoint A C → A.card = 10 → C.card + k = 13 →
    d = (if k = 0 then 9 else 10) →
    20 ≤ q → 4*q ≤ C.card*C.card → 88+q ≤ C.card*d + 10*k →
    (∑ x ∈ C, t x) = 2*q → 88 ≤ q + 10*k + (∑ a ∈ A, t a) →
    (∀ x ∈ C, 1 ≤ s x ∧ 1 ≤ t x ∧ s x + t x ≤ d) →
    (∀ a ∈ A, t a + k ≤ 8 ∧
      ∀ x ∈ C, ¬ F.Adj a x → ∃ y ∈ C, F.Adj a y ∧ F.Adj x y) →
    B ⊆ C → ind B →
    (∀ U ⊆ C, ind U →
      U.card ≤ B.card ∧
      (U.card = B.card → (∑ x ∈ U, t x) ≤ ∑ x ∈ B, t x) ∧
      (∑ x ∈ U, (t x - s x)) ≤ q-20 ∧
      ∀ T ⊆ C \ U,
        40 + 2*(∑ x ∈ T, (F.neighborFinset x ∩ ((C \ U) \ T)).card) ≤
          (C \ U).card*d) →
    (∀ T ⊆ C,
      20 + (∑ x ∈ T, (F.neighborFinset x ∩ (C \ T)).card) ≤
        q + ∑ p ∈ A, min (F.neighborFinset p ∩ T).card
          (k + (F.neighborFinset p ∩ (C \ T)).card)) →
    k = 3 → 4 ≤ B.card → B.card ≤ 6 → False

/- Moving the positive-gain part of any independent set across the cut of A
   gives a budget of g. Sum this over all internal neighborhoods. -/
lemma move_ind (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (g : ℕ) (balance : (∑ p ∈ A, F.degree p) + (20+g) = F.edgeFinset.card)
    (J : Finset (Fin 23)) (sub : J ⊆ Aᶜ)
    (ind : ∀ x ∈ J, ∀ y ∈ J, ¬ F.Adj x y) :
    (∑ x ∈ J, (2 * (F.neighborFinset x ∩ Aᶜ).card - F.degree x)) ≤ g := by
  let t (x : Fin 23) := (F.neighborFinset x ∩ Aᶜ).card
  let V := J.filter (fun x => F.degree x ≤ 2 * t x)
  have vj : V ⊆ J := filter_subset _ _
  have dis : Disjoint A V :=
    disjoint_left.mpr fun _ h h' => mem_compl.mp (sub (vj h')) h
  have move := move_bound F A ai bad ∅ V (empty_subset _) dis
  have zero : ∀ x ∈ V, F.neighborFinset x ∩ V = ∅ := by
    refine fun x hx => disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr ?_)
    exact fun y hy h => ind x (vj hx) y (vj h) ((F.mem_neighborFinset x y).mp hy)
  have count : (∑ x ∈ V, (F.neighborFinset x ∩ V).card) = 0 :=
    sum_eq_zero fun x hx => by rw [zero x hx,card_empty]
  simp only [inter_empty,card_empty,Nat.mul_zero,Nat.add_zero,sum_empty,
    sum_add_distrib,count,← mul_sum] at move
  have eq : (∑ x ∈ J, (2*t x - F.degree x)) = ∑ x ∈ V, (2*t x - F.degree x) :=
    (sum_subset vj fun x hx hn => Nat.sub_eq_zero_of_le
      (le_of_not_ge fun le => hn (mem_filter.mpr ⟨hx,le⟩))).symm
  have ds : (∑ x ∈ V, F.degree x) =
      (∑ x ∈ V, (F.neighborFinset x ∩ A).card) + (∑ x ∈ V, t x) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    dsimp only [t]
    rw [← sdiff_eq_inter_compl,card_inter_add_card_sdiff,card_neighborFinset_eq_degree]
  have add : (∑ x ∈ V, (2*t x - F.degree x)) + (∑ x ∈ V, F.degree x) = 2*∑ x ∈ V, t x := by
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun _ hx => Nat.sub_add_cancel (mem_filter.mp hx).2
  change (∑ x ∈ J, (2*t x - F.degree x)) ≤ g
  omega

lemma sum_profits (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (g : ℕ) (balance : (∑ p ∈ A, F.degree p) + (20+g) = F.edgeFinset.card) :
    let t := fun x => (F.neighborFinset x ∩ Aᶜ).card
    (∑ x ∈ Aᶜ, t x * (2*t x - F.degree x)) ≤ (Aᶜ).card * g := by
  intro t
  let p := fun x => 2*t x - F.degree x
  have loc : ∀ x ∈ Aᶜ, (∑ y ∈ F.neighborFinset x ∩ Aᶜ, p y) ≤ g := by
    intro x _
    exact move_ind F A ai bad g balance _ inter_subset_right fun u hu v hv =>
      independent_neighbors F tf x u (mem_inter.mp hu).1 v (mem_inter.mp hv).1
  have total := sum_le_sum loc
  have swap : (∑ x ∈ Aᶜ, ∑ y ∈ F.neighborFinset x ∩ Aᶜ, p y) =
      ∑ x ∈ Aᶜ, ∑ _y ∈ F.neighborFinset x ∩ Aᶜ, p x := by
    simp_rw [inter_comm (F.neighborFinset _), ← filter_mem_eq_inter, sum_filter,
      mem_neighborFinset]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [adj_comm]
  rw [swap] at total
  simp only [sum_const, smul_eq_mul] at total
  exact total

/- The coefficient of the degree deficit is 40, 50, or 5(9+g).
   The edge fee incorporates the surplus beyond the two endpoint bounds.
   Check the resulting one-vertex inequality on its full domain. -/
set_option maxHeartbeats 1300000 in
lemma local_price (g d t : ℕ) (hg : g ≤ 11) (hd : d ≤ 10) (ht : t ≤ d)
    (gain : 2*t ≤ d+g) :
    10*(t*(20-d-(d-2-g-2*t))) + (20-10*g)*(if t = 0 then 0 else 4-t) ≤
      100*t + (if g ≤ 2 then 40 else if g = 3 then 50 else 5*(9+g))*(10-d) +
        (2-(g-2))*(t*(2*t-d)) := by
  have book : ∀ g ∈ List.range 12, ∀ d ∈ List.range 11, ∀ t ∈ List.range 11,
      t ≤ d → 2*t ≤ d+g →
      10*(t*(20-d-(d-2-g-2*t))) + (20-10*g)*(if t = 0 then 0 else 4-t) ≤
        100*t + (if g ≤ 2 then 40 else if g = 3 then 50 else 5*(9+g))*(10-d) +
          (2-(g-2))*(t*(2*t-d)) := by
    decide +kernel
  exact book g (List.mem_range.mpr (by omega)) d (List.mem_range.mpr (by omega))
    t (List.mem_range.mpr (by omega)) ht gain

lemma price_total (g r : ℕ) (hg : g ≤ 11)
    (h : 110*(2*(20+g)) + (20-10*g)*r ≤
      100*(2*(20+g)) + (if g ≤ 2 then 40 else if g = 3 then 50 else 5*(9+g))*(11-g) +
        (2-(g-2))*(13*g)) :
    (g = 0 ∧ r ≤ 2) ∨ (g = 1 ∧ r = 0) := by
  have d : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨
      g = 8 ∨ g = 9 ∨ g = 10 ∨ g = 11 := by omega
  rcases d with h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0 <;>
    subst g <;> norm_num at h <;> omega

lemma surplus_pair (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (pair : ∀ x y, F.Adj x y → F.degree x + F.degree y ≤ 18)
    (A : Finset (Fin 23)) (sz : A.card = 10)
    (g : ℕ) (gain : ∀ x ∈ Aᶜ,
      2 * (F.neighborFinset x ∩ Aᶜ).card ≤ F.degree x + g)
    (x) (hx : x ∈ Aᶜ) (y) (hy : y ∈ Aᶜ) (xy : F.Adj x y) :
    let t := fun v => (F.neighborFinset v ∩ Aᶜ).card
    22 ≤ (20-F.degree x-(F.degree x-2-g-2*t x)) +
      (20-F.degree y-(F.degree y-2-g-2*t y)) := by
  intro t
  have ax := gain x hx
  have ay := gain y hy
  have row (v) : (F.neighborFinset v ∩ A).card + t v = F.degree v := by
    dsimp only [t]
    rw [← sdiff_eq_inter_compl,card_inter_add_card_sdiff,card_neighborFinset_eq_degree]
  have sep := (disj_edge F tf xy).mono
    (show F.neighborFinset x ∩ A ⊆ _ from inter_subset_left)
    (show F.neighborFinset y ∩ A ⊆ _ from inter_subset_left)
  have size := card_le_card (show (F.neighborFinset x ∩ A) ∪
      (F.neighborFinset y ∩ A) ⊆ A from union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint sep,sz] at size
  have ex := row x
  have ey := row y
  have cap := pair x y xy
  change 2*t x ≤ _ at ax
  change 2*t y ≤ _ at ay
  omega

set_option maxHeartbeats 800000 in
lemma cap_case (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (top : ∀ x, F.degree x ≤ 10)
    (pair : ∀ x y, F.Adj x y → F.degree x + F.degree y ≤ 18)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) (sz : A.card = 10)
    (g : ℕ) (balance : (∑ p ∈ A, F.degree p) + (20+g) = F.edgeFinset.card)
    (full : F.edgeFinset.card = 99) :
    let t := fun v => (F.neighborFinset v ∩ Aᶜ).card
    let r := ∑ x ∈ Aᶜ, (if t x = 0 then 0 else 4-t x)
    (g = 0 ∧ r ≤ 2) ∨ (g = 1 ∧ r = 0) := by
  intro t r
  let d := fun x => F.degree x
  let p := fun x => 20-d x-(d x-2-g-2*t x)
  have size : (Aᶜ).card = 13 := by rw [card_compl,Fintype.card_fin,sz]
  have defic : (∑ x ∈ Aᶜ, (10-d x)) + ∑ x ∈ Aᶜ, d x = 130 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ Aᶜ, 10 := sum_congr rfl fun x _ => Nat.sub_add_cancel (top x)
      _ = 130 := by rw [sum_const,smul_eq_mul,size]
  have hand := sum_add_sum_compl A d
  change _ = ∑ x, F.degree x at hand
  rw [F.sum_degrees_eq_twice_card_edges] at hand
  have bal : (∑ x ∈ A, d x) + (20+g) = F.edgeFinset.card := balance
  have hg : g ≤ 11 := by omega
  have eqd : (∑ x ∈ Aᶜ, (10-d x)) = 11-g := by omega
  have eqt : (∑ x ∈ Aᶜ, t x) = 2*(20+g) := by
    have e := inside_count F A ai
    dsimp only [t]
    omega
  have gain (x) (hx : x ∈ Aᶜ) : 2*t x ≤ F.degree x+g := by
    have h := inside_one F bad A ai x hx
    dsimp only [t]
    omega
  have total : 22*(∑ x ∈ Aᶜ, t x) ≤ 2*∑ x ∈ Aᶜ, t x*p x :=
    fee_sum F Aᶜ p 22 (surplus_pair F tf pair A sz g gain)
  let u := if g ≤ 2 then 40 else if g = 3 then 50 else 5*(9+g)
  let v := 2-(g-2)
  have eq : (∑ x ∈ Aᶜ, (10*(t x*p x) + (20-10*g)*(if t x = 0 then 0 else 4-t x))) ≤
      ∑ x ∈ Aᶜ, (100*t x + u*(10-d x) + v*(t x*(2*t x-d x))) := by
    refine sum_le_sum fun x hx => local_price g (d x) (t x) hg (top x) ?_ (gain x hx)
    exact (card_le_card inter_subset_left).trans_eq (F.card_neighborFinset_eq_degree x)
  have prof : (∑ x ∈ Aᶜ, t x*(2*t x-d x)) ≤ 13*g := by
    rw [← size]
    exact sum_profits F tf A ai bad g balance
  have more := Nat.mul_le_mul_left v prof
  simp only [sum_add_distrib,← mul_sum,eqd,eqt] at eq
  rw [eqt] at total
  refine price_total g r hg ?_
  change 110*(2*(20+g)) + (20-10*g)*r ≤ 100*(2*(20+g)) + u*(11-g) + v*(13*g)
  dsimp only [r]
  omega

/- For any cut of the rows put every point of A on its cheaper side. -/
lemma arbitrary_cost (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (q : ℕ) (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card)
    (X : Finset (Fin 23)) (sub : X ⊆ Aᶜ) :
    20 + (∑ x ∈ X, (F.neighborFinset x ∩ Aᶜ).card) ≤
      q + (∑ x ∈ X, (F.neighborFinset x ∩ X).card) + ∑ p ∈ A, min (F.neighborFinset p ∩ X).card
        (F.degree p - (F.neighborFinset p ∩ X).card) := by
  let l (p : Fin 23) := (F.neighborFinset p ∩ X).card
  let U := A.filter fun p => F.degree p < 2*l p
  have ua : U ⊆ A := filter_subset _ _
  have dis := disjoint_left.mpr (show ∀ x ∈ A, x ∈ X → False from
    fun _ hx hx' => mem_compl.mp (sub hx') hx)
  have pay := move_bound F A ai bad U X ua dis
  have short : (∑ p ∈ A, min (l p) (F.degree p-l p)) + 2*(∑ p ∈ U, l p) =
      (∑ p ∈ A, l p) + ∑ p ∈ U, F.degree p := by
    simp only [U,sum_filter,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    have le : l p ≤ F.degree p :=
      (card_le_card inter_subset_left).trans_eq (F.card_neighborFinset_eq_degree p)
    split <;> omega
  have ds : (∑ x ∈ X, F.degree x) = (∑ p ∈ A, l p) +
      (∑ x ∈ X, (F.neighborFinset x ∩ Aᶜ).card) := by
    dsimp only [l]
    rw [sum_flip F A X,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sdiff_eq_inter_compl,card_inter_add_card_sdiff,card_neighborFinset_eq_degree]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_flip F X U,sum_flip F X A] at pay
  dsimp only [l] at short ds
  omega

/- Put a chosen independent set X opposite the other rows. Each point of A
   can be put on its cheaper side. We use both choices for the isolated rows. -/
lemma choose_cost (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (q : ℕ) (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card)
    (X : Finset (Fin 23)) (sub : X ⊆ Aᶜ)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y) :
    20 + (∑ x ∈ X, (F.neighborFinset x ∩ Aᶜ).card) ≤
      q + ∑ p ∈ A, min (F.neighborFinset p ∩ X).card
        (F.degree p - (F.neighborFinset p ∩ X).card) := by
  have h := arbitrary_cost F A ai bad q balance X sub
  rwa [inside_zero F X xi,add_zero] at h

lemma two_choices (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (q : ℕ) (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card)
    (P X : Finset (Fin 23)) (sub : P ⊆ Aᶜ) (xp : X ⊆ P)
    (hits : ∀ x ∈ Aᶜ, F.neighborFinset x ∩ Aᶜ ⊆ P)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y) :
    let l := fun p => (F.neighborFinset p ∩ X).card
    let r := fun p => (F.neighborFinset p ∩ (P \ X)).card
    40 + 2*(∑ x ∈ X, (F.neighborFinset x ∩ Aᶜ).card) ≤
      2*q + ∑ p ∈ A, (min (l p) (F.degree p-l p) + min (r p) (F.degree p-r p)) := by
  intro l r
  let Y := P \ X
  let Z := Aᶜ \ Y
  have zb : Z ⊆ Aᶜ := sdiff_subset
  have xz : X ⊆ Z := fun _ h => mem_sdiff.mpr ⟨sub (xp h),fun k => (mem_sdiff.mp k).2 h⟩
  have zi : ∀ x ∈ Z, ∀ y ∈ Z, ¬ F.Adj x y := by
    intro x hx y hy e
    have py := hits x (zb hx) (mem_inter.mpr ⟨(F.mem_neighborFinset x y).mpr e,zb hy⟩)
    have px := hits y (zb hy) (mem_inter.mpr ⟨(F.mem_neighborFinset y x).mpr e.symm,zb hx⟩)
    exact xi x (Classical.byContradiction fun h => (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨px,h⟩))
      y (Classical.byContradiction fun h => (mem_sdiff.mp hy).2 (mem_sdiff.mpr ⟨py,h⟩)) e
  have le : (∑ x ∈ X, (F.neighborFinset x ∩ Aᶜ).card) ≤
      ∑ x ∈ Z, (F.neighborFinset x ∩ Aᶜ).card :=
    sum_le_sum_of_subset_of_nonneg xz fun _ _ _ => Nat.zero_le _
  have costs : (∑ p ∈ A, min (F.neighborFinset p ∩ Z).card
        (F.degree p - (F.neighborFinset p ∩ Z).card)) =
      ∑ p ∈ A, min (r p) (F.degree p-r p) := by
    refine sum_congr rfl fun p hp => ?_
    have comp : F.neighborFinset p ∩ Z = F.neighborFinset p \ Y := by
      ext z
      exact ⟨fun h => mem_sdiff.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).2⟩,
        fun h => mem_inter.mpr ⟨(mem_sdiff.mp h).1,mem_sdiff.mpr
          ⟨all_outside F A ai p hp (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩⟩⟩
    have c := card_inter_add_card_sdiff (F.neighborFinset p) Y
    rw [card_neighborFinset_eq_degree] at c
    change r p + _ = _ at c
    rw [comp]
    omega
  have a := choose_cost F A ai bad q balance X (xp.trans sub) xi
  have b := choose_cost F A ai bad q balance Z zb zi
  rw [costs] at b
  rw [sum_add_distrib]
  dsimp only [l]
  omega

/- The nonisolated part outside A has at least ten vertices. Equality in the
   nine-vertex Mantel bound would force a complete bipartite graph. -/
lemma support_ten (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (hi : F.edgeFinset.card ≤ 99)
    (q : ℕ) (hq : 20 ≤ q) (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card)
    (P : Finset (Fin 23)) (sub : P ⊆ Aᶜ)
    (hits : ∀ x ∈ Aᶜ, F.neighborFinset x ∩ Aᶜ ⊆ P)
    (count : (∑ x ∈ P, (F.neighborFinset x ∩ Aᶜ).card) = 2*q) :
    10 ≤ P.card := by
  by_contra! h
  let t (x : Fin 23) := (F.neighborFinset x ∩ Aᶜ).card
  change (∑ x ∈ P, t x) = 2*q at count
  have np : P.Nonempty := by
    by_contra n
    rw [not_nonempty_iff_eq_empty.mp n,sum_empty] at count
    omega
  obtain ⟨v,hv,mx⟩ := P.exists_max_image t np
  let X := F.neighborFinset v ∩ Aᶜ
  let Y := P \ X
  have xp : X ⊆ P := hits v (sub hv)
  have size : X.card + Y.card = P.card := by
    dsimp only [Y]
    rw [card_sdiff_of_subset xp]
    have := card_le_card xp
    omega
  have ind (x) (hx : x ∈ X) (y) (hy : y ∈ X) : ¬ F.Adj x y :=
    independent_neighbors F tf v x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  have step (x) (hx : x ∈ X) : F.neighborFinset x ∩ Aᶜ ⊆ Y := by
    refine fun y hy => mem_sdiff.mpr ⟨hits x (sub (xp hx)) hy,fun h => ?_⟩
    exact ind x hx y h ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1)
  have low : (∑ x ∈ X, t x) ≤ ∑ _x ∈ X, Y.card :=
    sum_le_sum fun x hx => card_le_card (step x hx)
  have other : (∑ x ∈ Y, t x) ≤ ∑ _x ∈ Y, X.card :=
    sum_le_sum fun x hx => mx x (mem_sdiff.mp hx).1
  have side : (∑ x ∈ Y, t x) + (∑ x ∈ X, t x) = 2*q :=
    (sum_sdiff xp).trans count
  rw [sum_const,smul_eq_mul] at low other
  rw [mul_comm Y.card X.card] at other
  have prod : X.card * Y.card ≤ 20 := by
    have lim : (X.card+Y.card)^2 ≤ 81 :=
      Nat.pow_le_pow_left (show X.card + Y.card ≤ 9 by omega) 2
    nlinarith [sq_nonneg ((X.card:ℤ)-Y.card)]
  have full (x) (hx : x ∈ X) : F.neighborFinset x ∩ Aᶜ = Y := by
    refine eq_of_subset_of_card_le (step x hx) ?_
    by_contra! no
    have lt : (∑ u ∈ X, t u) < ∑ _u ∈ X, Y.card :=
      sum_lt_sum (fun u hu => card_le_card (step u hu)) ⟨x,hx,no⟩
    rw [sum_const,smul_eq_mul] at lt
    omega
  let l := fun p => (F.neighborFinset p ∩ X).card
  let r := fun p => (F.neighborFinset p ∩ Y).card
  have bill := two_choices F A ai bad q balance P X sub xp hits ind
  have cheap : (∑ p ∈ A, 2*(min (l p) (F.degree p-l p) +
      min (r p) (F.degree p-r p))) ≤ ∑ p ∈ A, F.degree p := by
    refine sum_le_sum fun p _ => ?_
    by_cases zero : l p = 0
    · omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (F.neighborFinset p ∩ X).card from
      Nat.pos_of_ne_zero zero)
    have miss : r p = 0 := by
      refine card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr ?_))
      intro y hy yy
      rw [← full x (mem_inter.mp hx).2] at yy
      exact independent_neighbors F tf p x (mem_inter.mp hx).1 y hy
        ((F.mem_neighborFinset x y).mp (mem_inter.mp yy).1)
    omega
  rw [← mul_sum] at cheap
  change 40 + 2*(∑ x ∈ X, t x) ≤ 2*q +
    ∑ p ∈ A, (min (l p) (F.degree p-l p) + min (r p) (F.degree p-r p)) at bill
  omega

lemma strip_rows (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (hi : F.edgeFinset.card ≤ 99)
    (q : ℕ) (hq : 20 ≤ q) (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card) :
    let P := (Aᶜ).filter fun x => 0 < (F.neighborFinset x ∩ Aᶜ).card
    P ⊆ Aᶜ ∧
    (∀ x ∈ Aᶜ, F.neighborFinset x ∩ Aᶜ ⊆ P) ∧
    (∑ x ∈ P, (F.neighborFinset x ∩ Aᶜ).card) = 2*q ∧ 10 ≤ P.card := by
  intro P
  have sub : P ⊆ Aᶜ := filter_subset _ _
  have hits (x) (hx : x ∈ Aᶜ) : F.neighborFinset x ∩ Aᶜ ⊆ P := by
    intro y hy
    obtain ⟨e,yy⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨yy,card_pos.mpr
      ⟨x,mem_inter.mpr ⟨(F.mem_neighborFinset y x).mpr ((F.mem_neighborFinset x y).mp e).symm,hx⟩⟩⟩
  have count : (∑ x ∈ P, (F.neighborFinset x ∩ Aᶜ).card) = 2*q := by
    have e := inside_count F A ai
    have eq : (∑ x ∈ P, (F.neighborFinset x ∩ Aᶜ).card) =
        ∑ x ∈ Aᶜ, (F.neighborFinset x ∩ Aᶜ).card := by
      refine sum_subset sub fun x hx hn => Nat.eq_zero_of_not_pos ?_
      exact fun h => hn (mem_filter.mpr ⟨hx,h⟩)
    omega
  exact ⟨sub,hits,count,support_ten F tf A ai bad hi q hq balance P sub hits count⟩

lemma tight_rows (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (top : ∀ x, F.degree x ≤ 10)
    (pair : ∀ x y, F.Adj x y → F.degree x + F.degree y ≤ 18)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) (sz : A.card = 10)
    (g : ℕ) (balance : (∑ p ∈ A, F.degree p) + (20+g) = F.edgeFinset.card)
    (full : F.edgeFinset.card = 99) :
    let P := (Aᶜ).filter fun x => 0 < (F.neighborFinset x ∩ Aᶜ).card
    let t := fun v => (F.neighborFinset v ∩ Aᶜ).card
    P.card = 10 ∧ g ≤ 1 ∧
    (∀ U ⊆ P, 4*U.card + 2*g ≤ (∑ x ∈ U, t x) + 2) := by
  intro P t
  obtain ⟨sub,_,ct,lo⟩ := strip_rows F tf A ai bad full.le (20+g) (by omega) balance
  let f x := if t x = 0 then 0 else 4-t x
  have h : (g = 0 ∧ (∑ x ∈ Aᶜ, f x) ≤ 2) ∨ (g = 1 ∧ (∑ x ∈ Aᶜ, f x) = 0) :=
    cap_case F tf top pair bad A ai sz g balance full
  have bound (U : Finset (Fin 23)) (us : U ⊆ P) :
      4*U.card + 2*g ≤ (∑ x ∈ U, t x) + 2 := by
    have est : (∑ _x ∈ U, 4) ≤ ∑ x ∈ U, (t x + f x) := by
      refine sum_le_sum fun x hx => ?_
      have pos : 0 < t x := (mem_filter.mp (us hx)).2
      dsimp only [f]
      split <;> omega
    rw [sum_const,smul_eq_mul,sum_add_distrib] at est
    have small : (∑ x ∈ U, f x) ≤ ∑ x ∈ Aᶜ, f x :=
      sum_le_sum_of_subset_of_nonneg (us.trans sub) fun _ _ _ => Nat.zero_le _
    omega
  change (∑ x ∈ P, t x) = 2*(20+g) at ct
  change 10 ≤ P.card at lo
  have := bound P (Subset.refl _)
  exact ⟨by omega,by omega,bound⟩

lemma two_indep (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Z : Finset (Fin 23)) (xc : X ⊆ C) (zc : Z ⊆ C)
    (dis : Disjoint X Z)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (zi : ∀ x ∈ Z, ∀ y ∈ Z, ¬ F.Adj x y)
    (q : ℕ) (count : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*q) :
    (∑ x ∈ X, (F.neighborFinset x ∩ C).card) + (∑ x ∈ Z, (F.neighborFinset x ∩ C).card) ≤
      q + ∑ z ∈ Z, (F.neighborFinset z ∩ X).card := by
  let I := Z ∪ X
  have ic : I ⊆ C := union_subset zc xc
  have sep : Disjoint I (C \ I) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have cover : I ∪ (C \ I) = C := by
    ext x
    simp only [mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (@ic x) And.left,
      fun h => (em (x ∈ I)).elim Or.inl (fun n => Or.inr ⟨h,n⟩)⟩
  have eq := inside_join F I (C \ I) sep
  rw [cover,count] at eq
  have left : (∑ z ∈ Z, (F.neighborFinset z ∩ C).card) +
      (∑ x ∈ X, (F.neighborFinset x ∩ C).card) =
      (∑ v ∈ I, (F.neighborFinset v ∩ I).card) + ∑ v ∈ I, (F.neighborFinset v ∩ (C \ I)).card := by
    rw [← sum_union dis.symm,← cross_join F I I (C \ I) sep,cover]
  have cost : (∑ v ∈ I, (F.neighborFinset v ∩ I).card) =
      2 * ∑ z ∈ Z, (F.neighborFinset z ∩ X).card := by
    dsimp only [I]
    rw [inside_join F Z X dis.symm,inside_zero F Z zi,inside_zero F X xi,zero_add,zero_add]
  omega

lemma subset_hits (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A P : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) (sub : P ⊆ Aᶜ)
    (sz : A.card = 10) (sp : P.card = 10)
    (p) (hp : p ∈ A) :
    F.degree p ≤ (F.neighborFinset p ∩ P).card + 3 := by
  have left := all_outside F A ai p hp
  have b : F.neighborFinset p \ P ⊆ Aᶜ \ P :=
    fun _ h => mem_sdiff.mpr ⟨left (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have lim := card_le_card b
  rw [card_sdiff_of_subset sub,card_compl,Fintype.card_fin,sz,sp] at lim
  have eq := card_inter_add_card_sdiff (F.neighborFinset p) P
  rw [card_neighborFinset_eq_degree] at eq
  omega

lemma take_five (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (A P : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) (sub : P ⊆ Aᶜ)
    (sz : A.card = 10) (sp : P.card = 10)
    (heavy : 78 ≤ ∑ p ∈ A, F.degree p) :
    ∃ X : Finset (Fin 23), X ⊆ P ∧ X.card = 5 ∧ (∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y) := by
  have big : ∃ p ∈ A, 5 ≤ (F.neighborFinset p ∩ P).card := by
    by_contra! h
    have low : (∑ p ∈ A, F.degree p) ≤ ∑ _p ∈ A, 7 :=
      sum_le_sum fun p hp => by
        have := h p hp
        have := subset_hits F A P ai sub sz sp p hp
        omega
    rw [sum_const,smul_eq_mul,sz] at low
    omega
  obtain ⟨p,_,le⟩ := big
  obtain ⟨X,xp,c⟩ := exists_subset_card_eq le
  exact ⟨X,xp.trans inter_subset_right,c,fun x hx y hy => independent_neighbors F tf p
    x (mem_inter.mp (xp hx)).1 y (mem_inter.mp (xp hy)).1⟩

/- Two hits in the same column cannot be adjacent. For a column meeting
   X in l points and its complement in r points, the two inequalities
   below measure how much degree is lost through these forbidden edges. -/
lemma miss_bound (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (p : Fin 23) (X : Finset (Fin 23)) (z) (hz : z ∈ F.neighborFinset p) :
    (F.neighborFinset z ∩ X).card ≤ X.card - (F.neighborFinset p ∩ X).card := by
  have sep := disj_edge F tf ((F.mem_neighborFinset p z).mp hz)
  have incl : F.neighborFinset z ∩ X ⊆ X \ (F.neighborFinset p ∩ X) := by
    refine fun _ h => mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun e => ?_⟩
    exact disjoint_left.mp sep (mem_inter.mp e).1 (mem_inter.mp h).1
  simpa only [card_sdiff_of_subset (show F.neighborFinset p ∩ X ⊆ X from inter_subset_right)]
    using card_le_card incl

lemma five_arith (g l r d : ℕ) (hg : g ≤ 1) (hl : l ≤ 5) (hr : r ≤ 5)
    (miss : 4*l + 2*g ≤ l*(5-r)+2)
    (pair : 4*r + g ≤ r*(5-l)+2)
    (extra : d ≤ l+r+3) :
    min l (d-l) + min r (d-r) + (4-2*g)*(l+r) ≤ 3+(4-2*g)*5 := by
  have a : 2*min l r + (4-2*g)*(l+r) ≤ (4-2*g)*5 := by
    have chk : ∀ g ∈ List.range 2, ∀ l ∈ List.range 6, ∀ r ∈ List.range 6,
        4*l + 2*g ≤ l*(5-r)+2 → 4*r + g ≤ r*(5-l)+2 →
        2*min l r + (4-2*g)*(l+r) ≤ (4-2*g)*5 := by decide +kernel
    exact chk g (List.mem_range.mpr (by omega)) l (List.mem_range.mpr (by omega))
      r (List.mem_range.mpr (by omega)) miss pair
  omega

lemma five_column (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (A P X : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) (sub : P ⊆ Aᶜ)
    (sz : A.card = 10) (sp : P.card = 10)
    (hits : ∀ x ∈ Aᶜ, F.neighborFinset x ∩ Aᶜ ⊆ P)
    (xp : X ⊆ P) (xs : X.card = 5)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (g : ℕ) (hg : g ≤ 1)
    (count : (∑ x ∈ Aᶜ, (F.neighborFinset x ∩ Aᶜ).card) = 2*(20+g))
    (bound : ∀ U ⊆ P, 4*U.card + 2*g ≤ (∑ x ∈ U, (F.neighborFinset x ∩ Aᶜ).card) + 2)
    (p) (hp : p ∈ A) :
    let l := (F.neighborFinset p ∩ X).card
    let r := (F.neighborFinset p ∩ (P \ X)).card
    min l (F.degree p-l) + min r (F.degree p-r) + (4-2*g)*(F.degree p) ≤
      3 + (4-2*g)*8 := by
  intro l r
  let Y := P \ X
  let B := F.neighborFinset p ∩ X
  let Z := F.neighborFinset p ∩ Y
  let t (x : Fin 23) := (F.neighborFinset x ∩ Aᶜ).card
  have ys : Y.card = 5 := by dsimp only [Y]; rw [card_sdiff_of_subset xp,sp,xs]
  have byX : B ⊆ X := inter_subset_right
  have zy : Z ⊆ Y := inter_subset_right
  have zp : Z ⊆ P := zy.trans sdiff_subset
  have dis : Disjoint X Z :=
    disjoint_left.mpr fun _ hx hz => (mem_sdiff.mp (zy hz)).2 hx
  have li : l ≤ 5 := (card_le_card byX).trans_eq xs
  have ri : r ≤ 5 := (card_le_card zy).trans_eq ys
  have miss : 4*l + 2*g ≤ l*(5-r)+2 := by
    have low := bound B (byX.trans xp)
    have lim : (∑ x ∈ B, t x) ≤ ∑ _x ∈ B, (5-r) := by
      refine sum_le_sum fun x hx => ?_
      have incl : F.neighborFinset x ∩ Aᶜ ⊆ F.neighborFinset x ∩ Y := by
        intro y hy
        refine mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_sdiff.mpr
          ⟨hits x (sub (xp (byX hx))) hy,fun h => ?_⟩⟩
        exact xi x (byX hx) y h ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1)
      refine le_trans (card_le_card incl) ?_
      rw [← ys]
      exact miss_bound F tf p Y x (mem_inter.mp hx).1
    rw [sum_const,smul_eq_mul] at lim
    exact low.trans (Nat.add_le_add_right lim _)
  have both : 4*r + g ≤ r*(5-l)+2 := by
    have iz (x) (hx : x ∈ Z) (y) (hy : y ∈ Z) :=
      independent_neighbors F tf p x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
    have cross := two_indep F Aᶜ X Z (xp.trans sub) (zp.trans sub) dis xi iz (20+g) count
    have low := bound (X ∪ Z) (union_subset xp zp)
    rw [card_union_of_disjoint dis,xs,sum_union dis] at low
    have upper : (∑ z ∈ Z, (F.neighborFinset z ∩ X).card) ≤ ∑ _z ∈ Z, (5-l) := by
      refine sum_le_sum fun z hz => ?_
      rw [← xs]
      exact miss_bound F tf p X z (mem_inter.mp hz).1
    rw [sum_const,smul_eq_mul] at upper
    change 4*Z.card + g ≤ Z.card*(5-l)+2
    omega
  have extra : F.degree p ≤ l+r+3 := by
    have eq : X ∪ Y = P := by
      ext z
      simp only [Y,mem_union,mem_sdiff]
      exact ⟨fun h => h.elim (@xp z) And.left,
        fun h => (em (z ∈ X)).elim Or.inl (fun n => Or.inr ⟨h,n⟩)⟩
    have sep : Disjoint X Y := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    have tot : (F.neighborFinset p ∩ P).card = l+r := by
      rw [← eq,inter_union_distrib_left,card_union_of_disjoint
        (sep.mono inter_subset_right inter_subset_right)]
    exact (subset_hits F A P ai sub sz sp p hp).trans_eq (congrArg (· + 3) tot)
  have small := five_arith g l r _ hg li ri miss both extra
  have more := Nat.mul_le_mul_left (4-2*g) extra
  rw [Nat.mul_add] at more
  omega

/- The top edge count is impossible even without saturation. -/
set_option maxHeartbeats 600000 in
lemma no_full (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (top : ∀ x, F.degree x ≤ 10)
    (pair : ∀ x y, F.Adj x y → F.degree x + F.degree y ≤ 18)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) (sz : A.card = 10)
    (full : F.edgeFinset.card = 99) : False := by
  let g := F.edgeFinset.card - ((∑ p ∈ A, F.degree p)+20)
  let t (x : Fin 23) := (F.neighborFinset x ∩ Aᶜ).card
  let P := (Aᶜ).filter fun x => 0 < t x
  have bal : (∑ p ∈ A, F.degree p) + (20+g) = F.edgeFinset.card := by
    have := independent_cap F bad A ai
    dsimp only [g]
    omega
  obtain ⟨sub,hits,_,_⟩ := strip_rows F tf A ai bad full.le (20+g) (by omega) bal
  obtain ⟨sp,hg,bound⟩ := tight_rows F tf top pair bad A ai sz g bal full
  obtain ⟨X,xp,xs,xi⟩ := take_five F tf A P ai sub sz sp (by omega)
  have pay := two_choices F A ai bad (20+g) bal P X sub xp hits xi
  have ct : (∑ x ∈ Aᶜ, (F.neighborFinset x ∩ Aᶜ).card) = 2*(20+g) := by
    have := inside_count F A ai
    omega
  have limit := sum_le_sum (five_column F tf A P X ai sub sz sp hits xp xs xi g hg ct bound)
  have low := bound X xp
  rw [xs] at low
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,sz] at limit
  dsimp only at pay low
  rcases show g = 0 ∨ g = 1 by omega with hz | hz <;>
    rw [hz] at bal low pay limit <;> norm_num at limit <;> omega

/- Suppose no vertex has degree ten and the ten columns all have
   degree at most six. There is only one unit of degree deficit. -/
lemma deficit_one (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) (sz : A.card = 10)
    (lo : 88 ≤ F.edgeFinset.card)
    (small : ∀ a ∈ A, F.degree a ≤ 6) (top : ∀ x, F.degree x ≤ 9) :
    F.edgeFinset.card = 88 ∧ ∃ D : Fin 23 → ℕ, (∑ x, D x) = 1 ∧
      ∀ x, D x + F.degree x = 6 + (if x ∈ Aᶜ then 3 else 0) := by
  let D := fun x => 6 + (if x ∈ Aᶜ then 3 else 0) - F.degree x
  have eq (x) : D x + F.degree x = 6 + (if x ∈ Aᶜ then 3 else 0) := by
    refine Nat.sub_add_cancel ?_
    by_cases h : x ∈ A
    · rw [if_neg (show x ∉ Aᶜ from fun h' => mem_compl.mp h' h)]
      exact small x h
    · rw [if_pos (mem_compl.mpr h)]
      exact top x
  have ct : (∑ x, (D x + F.degree x)) = ∑ x, (6 + (if x ∈ Aᶜ then 3 else 0)) :=
    sum_congr rfl fun x _ => eq x
  rw [sum_add_distrib,sum_add_distrib,F.sum_degrees_eq_twice_card_edges,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,card_univ,card_compl,Fintype.card_fin,sz] at ct
  exact ⟨by omega,D,by omega,eq⟩

lemma defect_weight (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (A : Finset (Fin 23)) (m : F.edgeFinset.card = 88)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (D : Fin 23 → ℕ) (one : (∑ x, D x) = 1)
    (valD : ∀ x, D x + F.degree x = 6 + (if x ∈ Aᶜ then 3 else 0))
    (v) (hv : v ∈ Aᶜ) :
    let t := (F.neighborFinset v ∩ Aᶜ).card
    let j := ∑ y ∈ F.neighborFinset v, D y
    D v + j ≤ 1 ∧ t ≤ 5 + D v ∧ t ≤ 4 + 2 * D v + j := by
  intro t j
  have upper := independent_cap F bad _ (independent_neighbors F tf v)
  have both : D v + j ≤ 1 := by
    have le : (∑ z ∈ insert v (F.neighborFinset v), D z) ≤ ∑ z, D z :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    rwa [sum_insert (F.notMem_neighborFinset_self v),one] at le
  have dd := valD v
  rw [if_pos hv] at dd
  have ct : j + (∑ x ∈ F.neighborFinset v, F.degree x) = F.degree v * 6 + t * 3 := by
    dsimp only [j,t]
    rw [← sum_add_distrib]
    refine (sum_congr rfl fun x _ => valD x).trans ?_
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,card_neighborFinset_eq_degree]
  omega

lemma fifth_neighbor (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (A : Finset (Fin 23)) (sz : A.card = 10)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (D : Fin 23 → ℕ) (one : (∑ x, D x) = 1)
    (valD : ∀ x, D x + F.degree x = 6 + (if x ∈ Aᶜ then 3 else 0))
    (m : F.edgeFinset.card = 88)
    (ct : 56 ≤ ∑ v ∈ Aᶜ, (F.neighborFinset v ∩ Aᶜ).card) :
    ∃ x ∈ Aᶜ, F.degree x = 9 ∧ (F.neighborFinset x ∩ Aᶜ).card = 5 ∧
      (∑ y ∈ F.neighborFinset x, D y) = 1 := by
  by_contra! h
  have bound : (∑ v ∈ Aᶜ, (F.neighborFinset v ∩ Aᶜ).card) ≤
      ∑ v ∈ Aᶜ, (4 + 2*D v) := by
    refine sum_le_sum fun v hv => ?_
    have w := defect_weight F tf A m bad D one valD v hv
    have d := valD v
    rw [if_pos hv] at d
    dsimp only at w
    by_cases zero : D v = 0
    · have a := h v hv (by omega)
      by_contra! hn
      exact a (by omega) (by omega)
    · omega
  have total : (∑ v ∈ Aᶜ, D v) ≤ ∑ v, D v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_compl,Fintype.card_fin,sz] at bound
  omega

lemma outside_defect (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (D : Fin 23 → ℕ) (one : (∑ x, D x) = 1)
    (x : Fin 23) (seen : (∑ y ∈ F.neighborFinset x, D y) = 1)
    (U : Finset (Fin 23)) (sep : Disjoint (F.neighborFinset x) U) :
    (∑ v ∈ U, D v) = 0 := by
  have le : (∑ z ∈ F.neighborFinset x ∪ U, D z) ≤ ∑ z, D z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  rw [sum_union sep,seen,one] at le
  omega

lemma far_weight (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (D : Fin 23 → ℕ) (one : (∑ x, D x) = 1)
    (valD : ∀ x, D x + F.degree x = 6 + (if x ∈ Aᶜ then 3 else 0))
    (q : ℕ) (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card)
    (m : F.edgeFinset.card = 88)
    (x : Fin 23) (fifth : (F.neighborFinset x ∩ Aᶜ).card = 5)
    (seen : (∑ y ∈ F.neighborFinset x, D y) = 1) :
    let V := Aᶜ \ F.neighborFinset x
    (∀ y ∈ V, F.degree y = 9 ∧ (F.neighborFinset y ∩ Aᶜ).card ≤ 5) ∧
    2*q ≤ 22 + ∑ y ∈ V, (F.neighborFinset y ∩ Aᶜ).card := by
  intro V
  let B := F.neighborFinset x ∩ Aᶜ
  let t (y) := (F.neighborFinset y ∩ Aᶜ).card
  have sep (y) (hy : y ∈ V) : D y = 0 := by
    have r := outside_defect F D one x seen {y}
      (disjoint_singleton_right.mpr (mem_sdiff.mp hy).2)
    rwa [sum_singleton] at r
  constructor
  · intro y hy
    have hb := (mem_sdiff.mp hy).1
    have d := valD y
    rw [if_pos hb,sep y hy] at d
    have w := (defect_weight F tf A m bad D one valD y hb).2.1
    rw [sep y hy] at w
    exact ⟨by omega,w⟩
  have lim : (∑ y ∈ B, t y) ≤ ∑ y ∈ B, (4+2*D y) := by
    refine sum_le_sum fun y hy => ?_
    have zero := outside_defect F D one x seen (F.neighborFinset y)
      (disj_edge F tf ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1))
    have w := (defect_weight F tf A m bad D one valD y (mem_inter.mp hy).2).2.2
    rwa [zero,add_zero] at w
  have cap : (∑ v ∈ B, D v) ≤ ∑ v, D v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  have parts : (∑ v ∈ V, t v) + (∑ v ∈ B, t v) = ∑ v ∈ Aᶜ, t v := by
    have b : B ⊆ Aᶜ := inter_subset_right
    have eq : V = Aᶜ \ B := by ext v; simp [V,B]
    rw [eq,sum_sdiff b]
  have total : (∑ v ∈ Aᶜ, t v) = 2*q := by
    have := inside_count F A ai
    dsimp only [t]
    omega
  have bs : B.card = 5 := fifth
  rw [sum_add_distrib,sum_const,smul_eq_mul,bs,← mul_sum] at lim
  change 2*q ≤ 22 + ∑ y ∈ V, t y
  omega

lemma hits_swap (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (S V : Finset (Fin 23)) (cover : ∀ a ∈ S, F.neighborFinset a ⊆ V)
    (f : Fin 23 → ℕ) :
    (∑ a ∈ S, ∑ y ∈ F.neighborFinset a, f y) =
      ∑ y ∈ V, (F.neighborFinset y ∩ S).card * f y := by
  calc
    _ = ∑ a ∈ S, ∑ y ∈ V, if F.Adj y a then f y else 0 := by
      refine sum_congr rfl fun a ha => ?_
      rw [← sum_filter]
      have eq : V.filter (fun y => F.Adj y a) = F.neighborFinset a := by
        ext y
        rw [mem_filter,adj_comm,← mem_neighborFinset]
        exact ⟨And.right,fun h => ⟨cover a ha h,h⟩⟩
      rw [eq]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_filter,sum_const,smul_eq_mul]
      have eq : S.filter (F.Adj y) = F.neighborFinset y ∩ S := by
        ext a
        simp [and_comm]
      rw [eq]

/- For each of the four columns in the support of x, move all its neighbors
   across the cut together. Each y is counted i(y) times. -/
lemma four_columns (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (q : ℕ) (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card)
    (S V : Finset (Fin 23)) (sa : S ⊆ A) (sz : S.card = 4)
    (cover : ∀ a ∈ S, F.neighborFinset a ⊆ V) :
    let i := fun y => (F.neighborFinset y ∩ S).card
    let s := fun y => (F.neighborFinset y ∩ A).card
    (∑ y ∈ V, i y) = (∑ a ∈ S, F.degree a) ∧
    80 + (∑ y ∈ V, i y*(F.degree y + 2*i y)) ≤
      4*(q + (∑ a ∈ S, F.degree a)) + ∑ y ∈ V, i y*(2*s y) := by
  intro i s
  constructor
  · have eq := hits_swap F S V cover (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one,card_neighborFinset_eq_degree] at eq
    exact eq.symm
  have one (a) (ha : a ∈ S) :
      20 + (∑ y ∈ F.neighborFinset a, (F.degree y + 2*i y)) ≤
        (q + (∑ p ∈ S, F.degree p)) + ∑ y ∈ F.neighborFinset a, 2*s y := by
    have d : Disjoint A (F.neighborFinset a) :=
      disjoint_left.mpr fun _ h h' => mem_compl.mp (all_outside F A ai a (sa ha) h') h
    have w := move_bound F A ai bad S (F.neighborFinset a) sa d
    rw [sum_add_distrib (f := fun y => 2 * (F.neighborFinset y ∩ A).card),
      inside_zero F _ (independent_neighbors F tf a)] at w
    dsimp only [s,i]
    omega
  have pay := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    sz,hits_swap F S V cover,hits_swap F S V cover] at pay
  exact pay

lemma four_lower (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A S V : Finset (Fin 23)) (sz : S.card = 4) (vs : V.card = 8)
    (x : Fin 23) (xv : x ∈ V) (incl : S ⊆ F.neighborFinset x)
    (fifth : (F.neighborFinset x ∩ Aᶜ).card = 5)
    (normal : ∀ y ∈ V, F.degree y = 9 ∧ (F.neighborFinset y ∩ Aᶜ).card ≤ 5)
    (pos : ∀ y ∈ V, 1 ≤ (F.neighborFinset y ∩ Aᶜ).card) :
    let i := fun y => (F.neighborFinset y ∩ S).card
    let s := fun y => (F.neighborFinset y ∩ A).card
    11*(∑ y ∈ V, i y) + 7*(∑ y ∈ V, (F.neighborFinset y ∩ Aᶜ).card) +
        (∑ y ∈ V, i y*(2*s y)) + 4 ≤
      (∑ y ∈ V, i y*(F.degree y + 2*i y)) + 376 := by
  intro i s
  let t (y) := (F.neighborFinset y ∩ Aᶜ).card
  have one (y) (hy : y ∈ V) :
      11*i y + 7*t y + i y*(2*s y) + (if y = x then 4 else 0) ≤
        i y*(F.degree y + 2*i y) + 47 := by
    obtain ⟨de,hi⟩ := normal y hy
    have low : 1 ≤ t y := pos y hy
    change t y ≤ 5 at hi
    have eq : s y + t y = 9 := by
      dsimp only [s,t]
      rw [← sdiff_eq_inter_compl,card_inter_add_card_sdiff,card_neighborFinset_eq_degree,de]
    have ia : i y ≤ 4 := (card_le_card inter_subset_right).trans_eq sz
    rw [de]
    by_cases ne : y = x
    · subst y
      have self : i x = 4 := by dsimp only [i]; rw [inter_eq_right.mpr incl,sz]
      have ht : t x = 5 := fifth
      rw [if_pos rfl,self,ht,show s x = 4 by omega]
    · rw [if_neg ne]
      rcases show i y = 0 ∨ i y = 1 ∨ i y = 2 ∨ i y = 3 ∨ i y = 4 by omega with
        h|h|h|h|h <;> rw [h] <;> omega
  have h := sum_le_sum one
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',if_pos xv,sum_const,
    smul_eq_mul,vs] at h
  exact h

lemma narrow_column (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) (sz : A.card = 10)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (D : Fin 23 → ℕ) (one : (∑ x, D x) = 1)
    (valD : ∀ x, D x + F.degree x = 6 + (if x ∈ Aᶜ then 3 else 0))
    (q : ℕ) (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card)
    (m : F.edgeFinset.card = 88)
    (small : ∀ a ∈ A, F.degree a ≤ 6)
    (pos : ∀ v ∈ Aᶜ, 1 ≤ (F.neighborFinset v ∩ Aᶜ).card) :
    False := by
  have cap : (∑ p ∈ A, F.degree p) ≤ ∑ _p ∈ A, 6 := sum_le_sum small
  rw [sum_const,smul_eq_mul,sz] at cap
  have count := inside_count F A ai
  obtain ⟨x,hx,deg,fifth,seen⟩ := fifth_neighbor F tf A sz bad D one valD m (by omega)
  let S := F.neighborFinset x ∩ A
  let V := Aᶜ \ F.neighborFinset x
  have ss : S.card = 4 := by
    have eq := card_inter_add_card_sdiff (F.neighborFinset x) A
    rw [sdiff_eq_inter_compl,card_neighborFinset_eq_degree] at eq
    dsimp only [S]
    omega
  have vs : V.card = 8 := by
    have eq := card_inter_add_card_sdiff Aᶜ (F.neighborFinset x)
    rw [inter_comm,card_compl,Fintype.card_fin,sz] at eq
    dsimp only [V]
    omega
  have xv : x ∈ V := mem_sdiff.mpr ⟨hx,F.notMem_neighborFinset_self x⟩
  have sa : S ⊆ A := inter_subset_right
  have cover (a) (ha : a ∈ S) : F.neighborFinset a ⊆ V := by
    have sep := disj_edge F tf ((F.mem_neighborFinset x a).mp (mem_inter.mp ha).1)
    exact fun _ h => mem_sdiff.mpr ⟨all_outside F A ai a (sa ha) h,disjoint_left.mp sep.symm h⟩
  have rest : (∑ a ∈ A \ S, F.degree a) ≤ ∑ _a ∈ A \ S, 6 :=
    sum_le_sum fun a ha => small a (mem_sdiff.mp ha).1
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sa,sz,ss] at rest
  have join : (∑ a ∈ A \ S, F.degree a) + (∑ a ∈ S, F.degree a) = ∑ a ∈ A, F.degree a :=
    sum_sdiff sa
  obtain ⟨ok,high⟩ := far_weight F tf A ai bad D one valD q balance m x fifth seen
  obtain ⟨equal,upper⟩ := four_columns F tf A ai bad q balance S V sa ss cover
  have lower := four_lower F A S V ss vs x xv inter_subset_left fifth ok
    (fun y hy => pos y (mem_sdiff.mp hy).1)
  change 2*q ≤ 22 + ∑ y ∈ V, (F.neighborFinset y ∩ Aᶜ).card at high
  dsimp only at equal upper lower
  omega

/- Saturation implies that the deleted isolated vertices all have
   neighborhood A, and each column has a maximal independent
   neighborhood in the remaining rows. -/
lemma centers (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    (x) (hx : x ∈ Aᶜ) :
    (F.neighborFinset x ∩ Aᶜ).card = 0 ↔ F.neighborFinset x = A := by
  constructor
  · intro zero
    have incl : F.neighborFinset x ⊆ A := by
      intro y hy
      by_contra no
      have := card_pos.mpr (show (F.neighborFinset x ∩ Aᶜ).Nonempty from
        ⟨y,mem_inter.mpr ⟨hy,mem_compl.mpr no⟩⟩)
      omega
    refine Subset.antisymm incl fun p hp => ?_
    rw [mem_neighborFinset]
    by_contra no
    obtain ⟨z,xz,pz⟩ := sat x p (fun e => mem_compl.mp hx (e ▸ hp)) no
    exact ai p hp z (incl ((F.mem_neighborFinset x z).mpr xz)) pz
  · intro full
    simp [full]

lemma column_maximal (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A C : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) (sub : C ⊆ Aᶜ)
    (hits : ∀ x ∈ Aᶜ, F.neighborFinset x ∩ Aᶜ ⊆ C)
    (sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    (a) (ha : a ∈ A) (x) (hx : x ∈ C) (miss : ¬ F.Adj a x) :
    ∃ y ∈ C, F.Adj a y ∧ F.Adj x y := by
  obtain ⟨y,ay,xy⟩ := sat a x (fun e => mem_compl.mp (sub hx) (e ▸ ha)) miss
  have far := all_outside F A ai a ha ((F.mem_neighborFinset a y).mpr ay)
  exact ⟨y,hits x (sub hx) (mem_inter.mpr ⟨(F.mem_neighborFinset x y).mpr xy,far⟩),ay,xy⟩

lemma column_degree (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A C : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (center : ∀ v ∈ Aᶜ \ C, F.neighborFinset v = A)
    (p) (hp : p ∈ A) :
    F.degree p = (Aᶜ \ C).card + (F.neighborFinset p ∩ C).card := by
  have e : F.neighborFinset p \ C = Aᶜ \ C := by
    refine Subset.antisymm (fun _ h => mem_sdiff.mpr
      ⟨all_outside F A ai p hp (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩) ?_
    intro v hv
    have a : F.Adj v p := (F.mem_neighborFinset v p).mp (by rwa [center v hv])
    exact mem_sdiff.mpr ⟨(F.mem_neighborFinset p v).mpr a.symm,(mem_sdiff.mp hv).2⟩
  have z := card_sdiff_add_card_inter (F.neighborFinset p) C
  rw [e,card_neighborFinset_eq_degree] at z
  exact z.symm

lemma row_restriction (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A C : Finset (Fin 23)) (sub : C ⊆ Aᶜ)
    (hits : ∀ x ∈ Aᶜ, F.neighborFinset x ∩ Aᶜ ⊆ C)
    (x) (hx : x ∈ C) :
    F.neighborFinset x ∩ C = F.neighborFinset x ∩ Aᶜ :=
  Subset.antisymm (fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,sub (mem_inter.mp h).2⟩)
    (fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,hits x (sub hx) h⟩)

lemma row_equality (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A C : Finset (Fin 23)) (sub : C ⊆ Aᶜ)
    (hits : ∀ x ∈ Aᶜ, F.neighborFinset x ∩ Aᶜ ⊆ C)
    (x) (hx : x ∈ C) :
    (F.neighborFinset x ∩ A).card + (F.neighborFinset x ∩ C).card = F.degree x := by
  rw [row_restriction F A C sub hits x hx,← sdiff_eq_inter_compl,
    card_inter_add_card_sdiff,card_neighborFinset_eq_degree]

lemma optimized_cost (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A C : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) (sub : C ⊆ Aᶜ)
    (hits : ∀ x ∈ Aᶜ, F.neighborFinset x ∩ Aᶜ ⊆ C)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (q k : ℕ) (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card)
    (degree : ∀ p ∈ A, F.degree p = k + (F.neighborFinset p ∩ C).card)
    (T : Finset (Fin 23)) (tc : T ⊆ C) :
    20 + (∑ x ∈ T, (F.neighborFinset x ∩ (C \ T)).card) ≤
      q + ∑ p ∈ A, min (F.neighborFinset p ∩ T).card
        (k + (F.neighborFinset p ∩ (C \ T)).card) := by
  have move := arbitrary_cost F A ai bad q balance T (tc.trans sub)
  have parts (x) : (F.neighborFinset x ∩ (C \ T)).card +
      (F.neighborFinset x ∩ T).card = (F.neighborFinset x ∩ C).card := by
    have same : F.neighborFinset x ∩ (C \ T) = (F.neighborFinset x ∩ C) \ T :=
      by ext; simp [and_assoc]
    have eq : F.neighborFinset x ∩ T = (F.neighborFinset x ∩ C) ∩ T :=
      by rw [inter_assoc,inter_eq_right.mpr tc]
    rw [same,eq,card_sdiff_add_card_inter]
  have left : (∑ x ∈ T, (F.neighborFinset x ∩ (C \ T)).card) +
      (∑ x ∈ T, (F.neighborFinset x ∩ T).card) = ∑ x ∈ T, (F.neighborFinset x ∩ Aᶜ).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [parts,row_restriction F A C sub hits x (tc hx)]
  have right : (∑ p ∈ A, min (F.neighborFinset p ∩ T).card
        (F.degree p - (F.neighborFinset p ∩ T).card)) =
      ∑ p ∈ A, min (F.neighborFinset p ∩ T).card
        (k + (F.neighborFinset p ∩ (C \ T)).card) := by
    refine sum_congr rfl fun p hp => ?_
    rw [degree p hp,← parts,← add_assoc,Nat.add_sub_cancel]
  omega

/- The two cuts X ∪ S and Y ∪ S count every crossing of the
   residual cut twice, besides the degrees of X and Y. -/
lemma exterior_price (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 20 ≤ G.edgeFinset.card)
    (X Y : Finset (Fin 23)) (dis : Disjoint X Y)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y)
    (S : Finset (Fin 23)) (h : S ⊆ (X ∪ Y)ᶜ) :
    40 + 2 * (∑ x ∈ S, (G.neighborFinset x ∩ ((X ∪ Y)ᶜ \ S)).card) ≤
      ∑ x ∈ (X ∪ Y)ᶜ, G.degree x := by
  have xs : Disjoint X S := disjoint_left.mpr fun _ hx hs =>
    mem_compl.mp (h hs) (mem_union_left Y hx)
  have ys : Disjoint Y S := disjoint_left.mpr fun _ hy hs =>
    mem_compl.mp (h hs) (mem_union_right X hy)
  have a := move_bound G X xi bad ∅ S (empty_subset _) xs
  have b := move_bound G Y yi bad ∅ S (empty_subset _) ys
  simp only [inter_empty,card_empty,sum_empty,mul_zero,Nat.add_zero,
    sum_add_distrib,← mul_sum] at a b
  have total := sum_add_sum_compl (X ∪ Y) (fun x => G.degree x)
  rw [sum_union dis,sum_degrees_eq_twice_card_edges] at total
  have eq : (∑ x ∈ S, (G.neighborFinset x ∩ ((X ∪ Y)ᶜ \ S)).card) +
      (∑ x ∈ S, (G.neighborFinset x ∩ S).card) +
      ((∑ x ∈ S, (G.neighborFinset x ∩ X).card) +
       (∑ x ∈ S, (G.neighborFinset x ∩ Y).card)) = ∑ x ∈ S, G.degree x := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have split : G.neighborFinset x ∩ ((X ∪ Y)ᶜ \ S) =
        (G.neighborFinset x ∩ (X ∪ Y)ᶜ) \ S := by ext; simp [and_assoc]
    have same : G.neighborFinset x ∩ S = (G.neighborFinset x ∩ (X ∪ Y)ᶜ) ∩ S := by
      rw [inter_assoc, inter_eq_right.mpr h]
    rw [split,same,card_sdiff_add_card_inter,← card_union_of_disjoint
      (dis.mono inter_subset_right inter_subset_right),← inter_union_distrib_left,
      ← Finset.sdiff_eq_inter_compl,card_sdiff_add_card_inter,card_neighborFinset_eq_degree]
  omega

lemma center_extension (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A C : Finset (Fin 23)) (sub : C ⊆ Aᶜ)
    (center : ∀ v ∈ Aᶜ \ C, F.neighborFinset v = A)
    (B : Finset (Fin 23)) (bc : B ⊆ C)
    (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ F.Adj x y) :
    let Y := B ∪ (Aᶜ \ C)
    Disjoint A Y ∧ (∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y) ∧ (A ∪ Y)ᶜ = C \ B := by
  intro Y
  have far : Y ⊆ Aᶜ := union_subset (bc.trans sub) sdiff_subset
  have no (x) (hx : x ∈ Aᶜ \ C) (y) (hy : y ∈ Y) (e : F.Adj x y) : False := by
    have := (F.mem_neighborFinset x y).mpr e
    rw [center x hx] at this
    exact mem_compl.mp (far hy) this
  refine ⟨disjoint_left.mpr fun _ h h' => mem_compl.mp (far h') h,?_,?_⟩
  · intro x hx y hy e
    rcases mem_union.mp hx with a | a
    · rcases mem_union.mp hy with b | b
      · exact bi x a y b e
      · exact no y b x hx e.symm
    · exact no x a y hy e
  · ext z
    have one : z ∈ C → z ∉ A := fun h => mem_compl.mp (sub h)
    simp only [Y,mem_compl,mem_union,mem_sdiff]
    tauto

lemma remainder_bound (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A C : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) (sub : C ⊆ Aᶜ)
    (center : ∀ v ∈ Aᶜ \ C, F.neighborFinset v = A)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (d : ℕ) (top : ∀ x, F.degree x ≤ d)
    (B : Finset (Fin 23)) (bc : B ⊆ C)
    (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ F.Adj x y)
    (T : Finset (Fin 23)) (tc : T ⊆ C \ B) :
    40 + 2 * (∑ x ∈ T, (F.neighborFinset x ∩ ((C \ B) \ T)).card) ≤
      (C \ B).card*d := by
  obtain ⟨dis,ind,comp⟩ := center_extension F A C sub center B bc bi
  have w := exterior_price F bad A _ dis ai ind T (by rwa [comp])
  rw [comp] at w
  refine w.trans ?_
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun x _ => top x

lemma gain_on_rows (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A C : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) (sub : C ⊆ Aᶜ)
    (hits : ∀ x ∈ Aᶜ, F.neighborFinset x ∩ Aᶜ ⊆ C)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (q : ℕ) (hq : 20 ≤ q) (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card)
    (U : Finset (Fin 23)) (uc : U ⊆ C)
    (ui : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y) :
    (∑ x ∈ U, ((F.neighborFinset x ∩ C).card - (F.neighborFinset x ∩ A).card)) ≤ q-20 := by
  have w := move_ind F A ai bad (q-20) (by omega) U (uc.trans sub) ui
  refine le_trans (sum_le_sum ?_) w
  intro x hx
  have deg := row_equality F A C sub hits x (uc hx)
  rw [← row_restriction F A C sub hits x (uc hx)]
  omega

lemma heaviest (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C : Finset (Fin 23)) :
    let t := fun v => (F.neighborFinset v ∩ C).card
    ∃ B : Finset (Fin 23), B ⊆ C ∧ (∀ x ∈ B, ∀ y ∈ B, ¬ F.Adj x y) ∧
      ∀ U ⊆ C, (∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y) →
        U.card ≤ B.card ∧
        (U.card = B.card → (∑ x ∈ U, t x) ≤ ∑ x ∈ B, t x) := by
  intro t
  let I := C.powerset.filter fun U => ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y
  have inside (U) : U ∈ I ↔ U ⊆ C ∧ (∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y) := by
    simp only [I,mem_filter,mem_powerset]
  have present : I.Nonempty :=
    ⟨∅,(inside _).mpr ⟨empty_subset _,by simp⟩⟩
  obtain ⟨M,hm,high⟩ := I.exists_max_image Finset.card present
  let J := I.filter fun U => U.card = M.card
  have someJ : J.Nonempty := ⟨M,mem_filter.mpr ⟨hm,rfl⟩⟩
  obtain ⟨B,hb,best⟩ := J.exists_max_image (fun U => ∑ x ∈ U, t x) someJ
  obtain ⟨b,eq⟩ := mem_filter.mp hb
  obtain ⟨bc,ind⟩ := (inside B).mp b
  refine ⟨B,bc,ind,fun U uc ui => ?_⟩
  have h := (inside U).mpr ⟨uc,ui⟩
  exact ⟨(high U h).trans_eq eq.symm,fun e => best U (mem_filter.mpr ⟨h,e.trans eq⟩)⟩

lemma row_width (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (b : ℕ)
    (wide : ∀ U ⊆ C, (∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y) → U.card ≤ b)
    (x : Fin 23) : (F.neighborFinset x ∩ C).card ≤ b :=
  wide _ inter_subset_right fun u hu v hv =>
    independent_neighbors F tf x u (mem_inter.mp hu).1 v (mem_inter.mp hv).1

lemma count_rows (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A C : Finset (Fin 23)) (sz : A.card = 10)
    (sub : C ⊆ Aᶜ)
    (center : ∀ v ∈ Aᶜ \ C, F.neighborFinset v = A)
    (q k d : ℕ) (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card)
    (nk : (Aᶜ \ C).card = k)
    (top : ∀ x, F.degree x ≤ d) :
    F.edgeFinset.card + q ≤ C.card*d + 10*k := by
  have allv := sum_add_sum_compl A (fun x => F.degree x)
  rw [F.sum_degrees_eq_twice_card_edges] at allv
  have parts : (∑ x ∈ Aᶜ \ C, F.degree x) + (∑ x ∈ C, F.degree x) =
      ∑ x ∈ Aᶜ, F.degree x := sum_sdiff sub
  have eq : (∑ x ∈ Aᶜ \ C, F.degree x) = 10*k := by
    calc
      _ = ∑ _x ∈ Aᶜ \ C, 10 := by
        refine sum_congr rfl fun x hx => ?_
        rw [← card_neighborFinset_eq_degree,center x hx,sz]
      _ = _ := by rw [sum_const,smul_eq_mul,nk,mul_comm]
  have le : (∑ x ∈ C, F.degree x) ≤ ∑ _x ∈ C, d := sum_le_sum fun x _ => top x
  rw [sum_const,smul_eq_mul] at le
  omega

lemma parameter_ranges (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (A C B : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) (sz : A.card = 10)
    (lo : 88 ≤ F.edgeFinset.card)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (sub : C ⊆ Aᶜ)
    (hits : ∀ x ∈ Aᶜ, F.neighborFinset x ∩ Aᶜ ⊆ C)
    (pos : ∀ x ∈ C, 1 ≤ (F.neighborFinset x ∩ C).card)
    (center : ∀ v ∈ Aᶜ \ C, F.neighborFinset v = A)
    (q k d : ℕ) (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card)
    (nk : (Aᶜ \ C).card = k)
    (nd : d = if k = 0 then 9 else 10)
    (top : ∀ x, F.degree x ≤ d)
    (nc : C.card + k = 13) (nk3 : k ≤ 3)
    (ct : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*q)
    (bc : B ⊆ C) (ind : ∀ x ∈ B, ∀ y ∈ B, ¬ F.Adj x y)
    (wide : ∀ U ⊆ C, (∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y) → U.card ≤ B.card) :
    (k = 0 ∧ 7 ≤ B.card ∧ B.card ≤ 8) ∨ (k = 1 ∧ 5 ≤ B.card ∧ B.card ≤ 8) ∨
    (k = 2 ∧ 5 ≤ B.card ∧ B.card ≤ 7) ∨ (k = 3 ∧ 4 ≤ B.card ∧ B.card ≤ 6) := by
  have nb := card_le_card bc
  have low := remainder_bound F A C ai sub center bad d top B bc ind ∅ (empty_subset _)
  rw [card_sdiff_of_subset bc,sum_empty] at low
  have width := row_width F tf C _ wide
  have w (p) (hp : p ∈ A) : F.degree p ≤ k + B.card := by
    rw [column_degree F A C ai center p hp,nk]
    exact Nat.add_le_add_left (width p) _
  have weight := sum_le_sum w
  rw [sum_const,smul_eq_mul,sz] at weight
  have allv : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) ≤ ∑ _x ∈ C, B.card :=
    sum_le_sum fun x _ => width x
  rw [sum_const,smul_eq_mul,ct] at allv
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with hk|hk|hk|hk
  · have ne : 7 ≤ B.card := by
      by_contra! no
      have zero : Aᶜ \ C = ∅ := card_eq_zero.mp (nk.trans hk)
      have small (p) (hp : p ∈ A) : F.degree p ≤ 6 := by have := w p hp; omega
      have td : ∀ x, F.degree x ≤ 9 := by rw [hk] at nd; exact fun x => (top x).trans_eq nd
      obtain ⟨eq,D,one,valD⟩ := deficit_one F A sz lo small td
      refine narrow_column F tf A ai sz bad D one valD q balance eq small ?_
      intro v hv
      have vc : v ∈ C := by
        by_contra out
        have h : v ∈ Aᶜ \ C := mem_sdiff.mpr ⟨hv,out⟩
        rw [zero] at h
        exact notMem_empty v h
      rw [← row_restriction F A C sub hits v vc]
      exact pos v vc
    rw [hk] at nd
    rw [nd,if_pos rfl] at low
    omega
  · rw [hk] at nd
    have := show C.card = 12 by omega
    rw [nd,if_neg (by decide)] at low
    rw [this] at allv
    omega
  · rw [hk] at nd
    have := show C.card = 11 by omega
    rw [nd,if_neg (by decide)] at low
    rw [this] at allv
    omega
  · rw [hk] at nd
    have := show C.card = 10 by omega
    rw [nd,if_neg (by decide)] at low
    rw [this] at allv
    omega

lemma finish_range (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (A C : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) (sz : A.card = 10)
    (lo : 88 ≤ F.edgeFinset.card)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (pair : ∀ x y, F.Adj x y → F.degree x + F.degree y ≤ 18)
    (sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    (sub : C ⊆ Aᶜ)
    (hits : ∀ x ∈ Aᶜ, F.neighborFinset x ∩ Aᶜ ⊆ C)
    (meets : ∀ x ∈ C, 1 ≤ (F.neighborFinset x ∩ A).card)
    (pos : ∀ x ∈ C, 1 ≤ (F.neighborFinset x ∩ C).card)
    (center : ∀ v ∈ Aᶜ \ C, F.neighborFinset v = A)
    (q k d : ℕ) (hq : 20 ≤ q)
    (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card)
    (nk : (Aᶜ \ C).card = k)
    (nd : d = if k = 0 then 9 else 10)
    (top : ∀ x, F.degree x ≤ d)
    (nc : C.card + k = 13) (nk3 : k ≤ 3)
    (ct : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*q)
    (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) : False := by
  obtain ⟨B,bc,ind,best⟩ := heaviest F C
  have wide (U) (uc : U ⊆ C) (ui) := (best U uc ui).1
  have choices := parameter_ranges F tf A C B ai sz lo bad sub hits pos center q k d
    balance nk nd top nc nk3 ct bc ind wide
  have dis := disjoint_left.mpr (show ∀ x ∈ A, x ∈ C → False from
    fun _ h h' => mem_compl.mp (sub h') h)
  have mantel : 4*q ≤ C.card*C.card := by
    have := double_mantel F tf C
    omega
  have maxcount : 88+q ≤ C.card*d + 10*k :=
    le_trans (Nat.add_le_add_right lo _) (count_rows F A C sz sub center q k d balance nk top)
  have deg (p) (hp : p ∈ A) : F.degree p = k + (F.neighborFinset p ∩ C).card := by
    rw [column_degree F A C ai center p hp,nk]
  have minweight : 88 ≤ q + 10*k + (∑ a ∈ A, (F.neighborFinset a ∩ C).card) := by
    have eq := sum_congr rfl deg
    rw [sum_add_distrib,sum_const,smul_eq_mul,sz] at eq
    omega
  have rows (x) (hx : x ∈ C) := And.intro (meets x hx) (And.intro (pos x hx)
    ((row_equality F A C sub hits x hx).trans_le (top x)))
  have cols (p) (hp : p ∈ A) : (F.neighborFinset p ∩ C).card + k ≤ 8 ∧
      ∀ x ∈ C, ¬ F.Adj p x → ∃ y ∈ C, F.Adj p y ∧ F.Adj x y := by
    refine ⟨?_,column_maximal F A C ai sub hits sat p hp⟩
    by_cases zero : k = 0
    · have := row_width F tf C _ wide p
      omega
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (Aᶜ \ C).card by omega)
    have full := center v hv
    have hi : F.degree v = 10 := by rw [← card_neighborFinset_eq_degree,full,sz]
    have := pair v p ((F.mem_neighborFinset v p).mp (by rwa [full]))
    rw [deg p hp] at this
    omega
  have allU (U) (uc : U ⊆ C) (ui) :=
    And.intro (wide U uc ui) (And.intro (best U uc ui).2
      (And.intro (gain_on_rows F A C ai sub hits bad q hq balance U uc ui)
        (remainder_bound F A C ai sub center bad d top U uc ui)))
  have cuts := optimized_cost F A C ai sub hits bad q k balance deg
  rcases choices with ⟨hk,bl,bh⟩ | ⟨hk,bl,bh⟩ | ⟨hk,bl,bh⟩ | ⟨hk,bl,bh⟩
  · exact h1 F A C B q k d tf dis sz nc nd hq mantel maxcount ct minweight rows cols bc ind
      allU cuts hk bl bh
  · exact h2 F A C B q k d tf dis sz nc nd hq mantel maxcount ct minweight rows cols bc ind
      allU cuts hk bl bh
  · exact h3 F A C B q k d tf dis sz nc nd hq mantel maxcount ct minweight rows cols bc ind
      allU cuts hk bl bh
  · exact h4 F A C B q k d tf dis sz nc nd hq mantel maxcount ct minweight rows cols bc ind
      allU cuts hk bl bh

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 F df tf lo hi cases top pair _cap bad _pin A ai sz choose meet
  have sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z := by
    rcases cases with eq | ⟨sat,_⟩
    · exact False.elim (no_full F tf top pair bad A ai sz eq)
    · exact sat
  let C := (Aᶜ).filter fun x => 0 < (F.neighborFinset x ∩ Aᶜ).card
  let k := (Aᶜ \ C).card
  let d := if k = 0 then 9 else 10
  let q := F.edgeFinset.card - (∑ p ∈ A, F.degree p)
  have w := independent_cap F bad A ai
  have hq : 20 ≤ q := by dsimp only [q]; omega
  have balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card := by dsimp only [q]; omega
  obtain ⟨sub,hits,ct,ten⟩ := strip_rows F tf A ai bad hi q hq balance
  have center (v) (hv : v ∈ Aᶜ \ C) : F.neighborFinset v = A := by
    obtain ⟨va,no⟩ := mem_sdiff.mp hv
    refine (centers F A ai sat v va).mp (Nat.eq_zero_of_not_pos ?_)
    exact fun h => no (mem_filter.mpr ⟨va,h⟩)
  have maxd (x) : F.degree x ≤ d := by
    dsimp only [d]
    split
    next zero =>
      rcases choose with h | ⟨v,hv⟩
      · exact Nat.le_of_lt_succ (h x)
      have va : v ∈ Aᶜ := mem_compl.mpr (by rw [hv]; exact F.notMem_neighborFinset_self v)
      have none := (centers F A ai sat v va).mpr hv.symm
      have far : v ∈ Aᶜ \ C :=
        mem_sdiff.mpr ⟨va,fun h => (Nat.ne_of_gt (mem_filter.mp h).2) none⟩
      have : 0 < k := card_pos.mpr ⟨v,far⟩
      omega
    next => exact top x
  have nc : C.card + k = 13 := by
    have le : C.card ≤ (Aᶜ).card := card_le_card sub
    dsimp only [k]
    rw [card_sdiff_of_subset sub,Nat.add_sub_of_le le,card_compl,Fintype.card_fin,sz]
  change 10 ≤ C.card at ten
  refine finish_range F tf A C ai sz lo bad pair sat sub hits
    (fun x hx => meet x (sub hx)) ?_ center q k d hq balance rfl rfl maxd nc
    (by omega) ?_ h1 h2 h3 h4
  · intro x hx
    rw [row_restriction F A C sub hits x hx]
    exact (mem_filter.mp hx).2
  · refine (sum_congr rfl fun x hx => congrArg card
      (row_restriction F A C sub hits x hx)).trans ct

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H2_R1
