import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1.H3.R1 of step Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1.H3
-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378724
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379720

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1

open SimpleGraph Finset
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1

/- First separate the independent 10-sets. They have no degree-nine
   vertex and the number of edges left in the complement is at most 29.
   Otherwise all degree-nine neighborhoods have maximum cardinality.
   Apply the common-neighbor inequality to all such neighborhoods
   and bound the weight of the heaviest neighborhood. In the last
   two cases the common-neighbor inequality holds for every subfamily. -/
open scoped Classical in
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 9) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 10 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8) →
    (∀ x, (G.degree x = 9 → (∑ y ∈ G.neighborFinset x, G.degree y) + 31 ≤ G.edgeFinset.card) ∧
      (G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) + 33 ≤ G.edgeFinset.card)) →
    let H := univ.filter fun z => G.degree z = 9
    4 ≤ H.card → H.card ≤ 6 →
    ∀ B : Finset (Fin 25), B.card = 10 →
    (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
    (∀ x ∈ B, G.degree x ≤ 8) →
    (∀ x ∈ Bᶜ, ∃ y ∈ B, G.Adj x y) →
    ∀ q : ℕ, (∑ x ∈ B, G.degree x) + q = G.edgeFinset.card →
    26 ≤ q → q ≤ 29 →
    (∑ x ∈ Bᶜ, (8-G.degree x)) + G.edgeFinset.card + q = 120 + H.card →
    False

open scoped Classical in
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 9) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 9 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8) →
    (∀ x, (G.degree x = 9 → (∑ y ∈ G.neighborFinset x, G.degree y) + 31 ≤ G.edgeFinset.card) ∧
      (G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) + 33 ≤ G.edgeFinset.card)) →
    let H := univ.filter fun z => G.degree z = 9
    4 ≤ H.card → H.card ≤ 6 →
    let U := univ.filter fun z => ∃ y ∈ H, G.Adj y z
    let K := univ.filter fun z => ∀ y ∈ H, G.Adj y z
    ((H ∪ U)ᶜ).card + H.card ≤ K.card + 7 →
    ∀ v, v ∈ H →
    let A := G.neighborFinset v
    let C := (Aᶜ).erase v
    (∑ a ∈ A, G.degree a) + 31 = G.edgeFinset.card →
    (∑ y ∈ C, (8-G.degree y)) + G.edgeFinset.card = 97 + H.card →
    False

open scoped Classical in
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 9) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 9 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8) →
    (∀ x, (G.degree x = 9 → (∑ y ∈ G.neighborFinset x, G.degree y) + 32 ≤ G.edgeFinset.card) ∧
      (G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) + 33 ≤ G.edgeFinset.card)) →
    let H := univ.filter fun z => G.degree z = 9
    H.card = 6 →
    let U := univ.filter fun z => ∃ y ∈ H, G.Adj y z
    let K := univ.filter fun z => ∀ y ∈ H, G.Adj y z
    ((H ∪ U)ᶜ).card + H.card ≤ K.card + 7 →
    (∀ J L : Finset (Fin 25), J.Nonempty → J ⊆ L → L ⊆ H →
      (univ.filter fun z => ∀ y ∈ J, G.Adj y z).card +
        (univ.filter fun z => ∃ y ∈ J, G.Adj y z).card ≤
      (univ.filter fun z => ∀ y ∈ L, G.Adj y z).card +
        (univ.filter fun z => ∃ y ∈ L, G.Adj y z).card) →
    False

open scoped Classical in
def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 9) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 9 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8) →
    (∀ x, (G.degree x = 9 → (∑ y ∈ G.neighborFinset x, G.degree y) + 32 ≤ G.edgeFinset.card) ∧
      (G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) + 33 ≤ G.edgeFinset.card)) →
    let H := univ.filter fun z => G.degree z = 9
    4 ≤ H.card → H.card ≤ 5 →
    let U := univ.filter fun z => ∃ y ∈ H, G.Adj y z
    let K := univ.filter fun z => ∀ y ∈ H, G.Adj y z
    ((H ∪ U)ᶜ).card + H.card ≤ K.card + 7 →
    (∀ J L : Finset (Fin 25), J.Nonempty → J ⊆ L → L ⊆ H →
      (univ.filter fun z => ∀ y ∈ J, G.Adj y z).card +
        (univ.filter fun z => ∃ y ∈ J, G.Adj y z).card ≤
      (univ.filter fun z => ∀ y ∈ L, G.Adj y z).card +
        (univ.filter fun z => ∃ y ∈ L, G.Adj y z).card) →
    ∀ v, v ∈ H →
    (∀ z ∈ H, (∑ y ∈ G.neighborFinset z, G.degree y) ≤ ∑ y ∈ G.neighborFinset v, G.degree y) →
    let A := G.neighborFinset v
    let C := (Aᶜ).erase v
    (∑ y ∈ C, (8-G.degree y)) + 2*G.edgeFinset.card + 1 =
      129 + (∑ a ∈ A, G.degree a) + H.card →
    (∑ y ∈ C, (8-G.degree y)) + G.edgeFinset.card ≤ 96 + H.card →
    False

/- Both sides of a pinned cut can be taken independent. If the
   10-set contained a vertex of degree nine, the six unassigned
   vertices could account for at most 24 uncut edges. -/
lemma pinned_ten (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (deg : ∀ x, G.degree x ≤ 9)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (B : Finset (Fin 25)) (ind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (ten : B.card = 10) (x) (hx : x ∈ B) : G.degree x ≤ 8 := by
  have dis : Disjoint B (G.neighborFinset x) :=
    disjoint_left.mpr fun y hy hz => ind x hx y hy ((G.mem_neighborFinset x y).mp hz)
  have low := pinned G bad B _ dis
  rw [inside_zero G B ind,inside_zero G _ (independent_neighbors G tf x)] at low
  let R := (B ∪ G.neighborFinset x)ᶜ
  have upper : (∑ z ∈ R, G.degree z / 2) ≤ ∑ _z ∈ R, 4 := by
    refine sum_le_sum fun z _ => ?_
    have := deg z
    omega
  change 26 ≤ 0 / 2 + 0 / 2 + ∑ z ∈ R, G.degree z / 2 at low
  have cr : R.card = 25 - (10 + G.degree x) := by
    dsimp only [R]
    rw [Finset.card_compl,Fintype.card_fin,
        card_union_of_disjoint dis,ten,card_neighborFinset_eq_degree]
  rw [sum_const,smul_eq_mul,cr] at upper
  omega

lemma maximal_ten (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (alpha : ∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 10)
    (B : Finset (Fin 25)) (ind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (ten : B.card = 10) (x) (hx : x ∈ Bᶜ) : ∃ y ∈ B, G.Adj x y := by
  by_contra! h
  have cap := alpha (insert x B) (by
    intro y hy z hz e
    rcases mem_insert.mp hy with ey | yB <;> rcases mem_insert.mp hz with ez | zB
    · exact e.ne (ey.trans ez.symm)
    · exact h z zB (ey ▸ e)
    · exact h y yB (ez ▸ e.symm)
    · exact ind _ yB _ zB e)
  rw [card_insert_of_notMem (mem_compl.mp hx),ten] at cap
  omega

lemma ten_deficit (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x ≤ 9)
    (B : Finset (Fin 25)) (ten : B.card = 10)
    (low : ∀ x ∈ B, G.degree x ≤ 8)
    (q : ℕ) (weight : (∑ x ∈ B, G.degree x) + q = G.edgeFinset.card) :
    (∑ x ∈ Bᶜ, (8-G.degree x)) + G.edgeFinset.card + q =
      120 + (univ.filter fun z => G.degree z = 9).card := by
  have cr : Bᶜ.card = 15 := by rw [Finset.card_compl,Fintype.card_fin,ten]
  have equal : (Bᶜ.filter fun z => G.degree z = 9) =
      (univ.filter fun z => G.degree z = 9) := by
    ext x
    simp only [mem_filter,mem_compl,mem_univ,true_and]
    exact ⟨And.right,fun e => ⟨fun h => by have := low x h; omega,e⟩⟩
  have sum : (∑ x ∈ Bᶜ, (8-G.degree x + G.degree x)) =
      ∑ x ∈ Bᶜ, (8 + if G.degree x = 9 then 1 else 0) := by
    refine sum_congr rfl fun x _ => ?_
    have := deg x
    split <;> omega
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, cr,
      ← card_filter,equal] at sum
  have total := sum_add_sum_compl B (fun x => G.degree x)
  rw [sum_degrees_eq_twice_card_edges] at total
  omega

/- The intersection and union of maximum independent sets gain
   at least as many elements in the union as they lose in the core. -/
lemma grow_column (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (alpha : ∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 9)
    (J : Finset (Fin 25)) (ne : J.Nonempty)
    (x : Fin 25) (dx : G.degree x = 9) :
    let K := univ.filter fun z => ∀ y ∈ J, G.Adj y z
    let U := univ.filter fun z => ∃ y ∈ J, G.Adj y z
    K.card + U.card ≤ (K ∩ G.neighborFinset x).card + (U ∪ G.neighborFinset x).card := by
  intro K U
  let A := G.neighborFinset x
  have cross (u) (hu : u ∈ K) (v) (hv : v ∈ U) : ¬ G.Adj u v := by
    obtain ⟨y,hy,e⟩ := (mem_filter.mp hv).2
    exact independent_neighbors G tf y u ((G.mem_neighborFinset y u).mpr
      ((mem_filter.mp hu).2 y hy)) v ((G.mem_neighborFinset y v).mpr e)
  have incl : K ⊆ U := by
    obtain ⟨a,ha⟩ := ne
    exact fun u hu => mem_filter.mpr ⟨mem_univ _,a,ha,(mem_filter.mp hu).2 a ha⟩
  have bound := alpha ((U ∩ A) ∪ (K \ A)) (by
    intro u hu v hv edge
    rcases mem_union.mp hu with left | right <;> rcases mem_union.mp hv with first | second
    · exact independent_neighbors G tf x u (mem_inter.mp left).2 v (mem_inter.mp first).2 edge
    · exact cross v (mem_sdiff.mp second).1 u (mem_inter.mp left).1 edge.symm
    · exact cross u (mem_sdiff.mp right).1 v (mem_inter.mp first).1 edge
    · exact cross u (mem_sdiff.mp right).1 v (incl (mem_sdiff.mp second).1) edge)
  have dis : Disjoint (U ∩ A) (K \ A) := disjoint_left.mpr fun _ l r =>
    (mem_sdiff.mp r).2 (mem_inter.mp l).2
  rw [card_union_of_disjoint dis] at bound
  have count := card_sdiff_add_card_inter K A
  have eq := card_union_add_card_inter U A
  have size : A.card = 9 := (G.card_neighborFinset_eq_degree x).trans dx
  change K.card + U.card ≤ (K ∩ A).card + (U ∪ A).card
  omega

lemma many_neighbors (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (alpha : ∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 9)
    (J : Finset (Fin 25)) (ne : J.Nonempty) (nine : ∀ y ∈ J, G.degree y = 9) :
    18 ≤ (univ.filter fun z => ∀ y ∈ J, G.Adj y z).card +
      (univ.filter fun z => ∃ y ∈ J, G.Adj y z).card := by
  induction J using Finset.induction_on with
  | empty => simp at ne
  | @insert x J out ih =>
    have dx := nine x (mem_insert_self _ _)
    by_cases h : J.Nonempty
    · have step := grow_column G tf alpha J h x dx
      have low := ih h fun y hy => nine y (mem_insert_of_mem hy)
      refine le_trans low (le_trans step ?_)
      apply le_of_eq
      congr 2
      · ext y
        simp [and_comm]
      · ext y
        simp [or_comm]
    · have empty := not_nonempty_iff_eq_empty.mp h
      subst J
      have eq : (univ.filter fun z => G.Adj x z) = G.neighborFinset x := by ext; simp
      simp only [mem_insert,notMem_empty,or_false,forall_eq,exists_eq_left,eq,
        card_neighborFinset_eq_degree,dx,le_refl]

lemma missed_bound (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (alpha : ∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 9)
    (sep : ∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8)
    (H : Finset (Fin 25)) (ne : H.Nonempty) (nine : ∀ y ∈ H, G.degree y = 9) :
    let U := univ.filter fun z => ∃ y ∈ H, G.Adj y z
    let K := univ.filter fun z => ∀ y ∈ H, G.Adj y z
    ((H ∪ U)ᶜ).card + H.card ≤ K.card + 7 := by
  intro U K
  have dis : Disjoint H U := by
    refine disjoint_left.mpr fun x hx hu => ?_
    obtain ⟨y,hy,e⟩ := (mem_filter.mp hu).2
    have := sep y x e (nine y hy)
    have := nine x hx
    omega
  have bound : 18 ≤ K.card + U.card := many_neighbors G tf alpha H ne nine
  rw [Finset.card_compl,Fintype.card_fin,card_union_of_disjoint dis]
  have size := card_le_univ (H ∪ U)
  rw [Fintype.card_fin,card_union_of_disjoint dis] at size
  omega

lemma nested_columns (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (alpha : ∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 9)
    (H : Finset (Fin 25)) (nine : ∀ y ∈ H, G.degree y = 9)
    (J L : Finset (Fin 25)) (ne : J.Nonempty) (sub : J ⊆ L) (lh : L ⊆ H) :
    (univ.filter fun z => ∀ y ∈ J, G.Adj y z).card +
      (univ.filter fun z => ∃ y ∈ J, G.Adj y z).card ≤
    (univ.filter fun z => ∀ y ∈ L, G.Adj y z).card +
      (univ.filter fun z => ∃ y ∈ L, G.Adj y z).card := by
  have aux (T : Finset (Fin 25)) (th : T ⊆ H) :
      (univ.filter fun z => ∀ y ∈ J, G.Adj y z).card +
        (univ.filter fun z => ∃ y ∈ J, G.Adj y z).card ≤
      (univ.filter fun z => ∀ y ∈ T ∪ J, G.Adj y z).card +
        (univ.filter fun z => ∃ y ∈ T ∪ J, G.Adj y z).card := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      have step := grow_column G tf alpha (T ∪ J) (ne.mono subset_union_right)
        x (nine x (th (mem_insert_self _ _)))
      have low := ih fun y hy => th (mem_insert_of_mem hy)
      rw [insert_union]
      refine le_trans low (le_trans step ?_)
      apply le_of_eq
      congr 2
      · ext y
        simp [and_comm]
      · ext y
        simp [or_comm]
  simpa only [union_eq_left.mpr sub] using aux L lh

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro large first second rest G _ tf sat lo hi deg alpha bad sep cap
  dsimp only
  intro bot top v hv best deficit
  let H := univ.filter fun z => G.degree z = 9
  change 4 ≤ H.card at bot
  change H.card ≤ 6 at top
  have upper (x) := (deg x).2
  have small : ∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 9 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card := by
    intro I ind
    obtain ⟨size,fund⟩ := alpha I ind
    refine ⟨?_,fund⟩
    by_contra! h
    have ten : I.card = 10 := by omega
    let q := G.edgeFinset.card - (∑ x ∈ I, G.degree x)
    have wt : (∑ x ∈ I, G.degree x) + q = G.edgeFinset.card := by dsimp [q]; omega
    have cols := pinned_ten G tf upper bad I ind ten
    have loss := ten_deficit G upper I ten cols q wt
    change (∑ x ∈ Iᶜ, (8-G.degree x)) + G.edgeFinset.card + q = 120 + H.card at loss
    exact large G tf sat lo hi deg alpha bad sep cap bot top I ten ind cols
      (maximal_ten G (fun A ha => (alpha A ha).1) I ind ten) q wt (by omega) (by omega) loss
  let U := univ.filter fun z => ∃ y ∈ H, G.Adj y z
  let K := univ.filter fun z => ∀ y ∈ H, G.Adj y z
  have z : ((H ∪ U)ᶜ).card + H.card ≤ K.card + 7 :=
    missed_bound G tf (fun I hi => (small I hi).1) sep H ⟨v,hv⟩ fun y hy => (mem_filter.mp hy).2
  have dv : G.degree v = 9 := (mem_filter.mp hv).2
  have vlim := (cap v).1 dv
  change (∑ y ∈ ((G.neighborFinset v)ᶜ).erase v, (8-G.degree y)) + 2*G.edgeFinset.card + 1 =
    129 + (∑ a ∈ G.neighborFinset v, G.degree a) + (univ.filter fun z => G.degree z = 9).card at deficit
  by_cases p : (∑ a ∈ G.neighborFinset v, G.degree a) + 31 = G.edgeFinset.card
  · exact first G tf sat lo hi deg small bad sep cap bot top z v hv p (by omega)
  have improve (k : ℕ) (hk : (∑ a ∈ G.neighborFinset v, G.degree a) + k ≤ G.edgeFinset.card)
      (x : Fin 25) : (G.degree x = 9 → (∑ a ∈ G.neighborFinset x, G.degree a) + k ≤ G.edgeFinset.card) ∧
        (G.degree x = 8 → (∑ a ∈ G.neighborFinset x, G.degree a) + 33 ≤ G.edgeFinset.card) := by
    refine ⟨?_,(cap x).2⟩
    intro dx
    have := best x (mem_filter.mpr ⟨mem_univ _,dx⟩)
    omega
  have sharp := improve 32 (by omega)
  have nest := nested_columns G tf (fun I hi => (small I hi).1) H fun y hy => (mem_filter.mp hy).2
  by_cases r : H.card = 6
  · exact second G tf sat lo hi deg small bad sep sharp r z nest
  exact rest G tf sat lo hi deg small bad sep sharp bot (by change H.card ≤ 5; omega) z nest
    v hv best deficit (by omega)

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
