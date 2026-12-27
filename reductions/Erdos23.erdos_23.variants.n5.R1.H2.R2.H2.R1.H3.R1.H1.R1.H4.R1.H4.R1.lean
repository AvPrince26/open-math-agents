import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1.H4.R1 of step Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1.H4
-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378724
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379720

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1

open SimpleGraph Finset
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1

/- For an independent 10-set there are at most 30 remaining edges,
   and equality forces all exterior degrees to be eight or nine.
   Otherwise the seven neighborhoods are maximum independent sets.
   The common-neighbor inequality and saturation at vertices of
   degree three force these seven sets to cover all 18 other vertices. -/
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
    H.card = 7 →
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
      I.card ≤ 10 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8) →
    (∀ x, (G.degree x = 9 → (∑ y ∈ G.neighborFinset x, G.degree y) + 31 ≤ G.edgeFinset.card) ∧
      (G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) + 33 ≤ G.edgeFinset.card)) →
    let H := univ.filter fun z => G.degree z = 9
    H.card = 7 →
    ∀ B : Finset (Fin 25), B.card = 10 →
    (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
    (∀ x ∈ B, G.degree x ≤ 8) →
    (∀ x ∈ Bᶜ, ∃ y ∈ B, G.Adj x y) →
    G.edgeFinset.card = 97 →
    (∑ x ∈ B, G.degree x) = 67 →
    (∀ y ∈ Bᶜ, 8 ≤ G.degree y) →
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
    (∀ x, (G.degree x = 9 → (∑ y ∈ G.neighborFinset x, G.degree y) + 31 ≤ G.edgeFinset.card) ∧
      (G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) + 33 ≤ G.edgeFinset.card)) →
    let H := univ.filter fun z => G.degree z = 9
    H.card = 7 →
    (∀ z, z ∉ H → ∃ y ∈ H, G.Adj y z) →
    (∀ J L : Finset (Fin 25), J.Nonempty → J ⊆ L → L ⊆ H →
      (univ.filter fun z => ∀ y ∈ J, G.Adj y z).card +
        (univ.filter fun z => ∃ y ∈ J, G.Adj y z).card ≤
      (univ.filter fun z => ∀ y ∈ L, G.Adj y z).card +
        (univ.filter fun z => ∃ y ∈ L, G.Adj y z).card) →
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

/- The lower bound on neighborhood weight is tight at a vertex of
   degree three missed by all seven high vertices. Each non-neighbor
   then sees exactly one of its three neighbors. -/
lemma unique_second (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (x : Fin 25) (dx : G.degree x = 3)
    (small : ∀ a ∈ G.neighborFinset x, G.degree a ≤ 8) :
    (∀ a ∈ G.neighborFinset x, G.degree a = 8) ∧
    ∀ y, x ≠ y → ¬ G.Adj x y → (G.neighborFinset y ∩ G.neighborFinset x).card = 1 := by
  let A := G.neighborFinset x
  let R := (Aᶜ).erase x
  have xa : x ∈ Aᶜ := mem_compl.mpr (G.notMem_neighborFinset_self x)
  have size : R.card + A.card = 24 := by
    dsimp only [R]
    rw [card_erase_of_mem xa, Finset.card_compl, Fintype.card_fin]
    have h : A.card = 3 := (G.card_neighborFinset_eq_degree x).trans dx
    omega
  have each (y) (hy : y ∈ R) : 1 ≤ (G.neighborFinset y ∩ A).card := by
    have hn : ¬ G.Adj x y := fun e => mem_compl.mp (mem_erase.mp hy).2
      ((G.mem_neighborFinset x y).mpr e)
    obtain ⟨z, hxz, hyz⟩ := sat x y (mem_erase.mp hy).1.symm hn
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hyz,
      (G.mem_neighborFinset x z).mpr hxz⟩⟩
  have cover : (∑ _y ∈ R, 1) ≤ ∑ y ∈ R, (G.neighborFinset y ∩ A).card := sum_le_sum each
  rw [sum_const, smul_eq_mul, mul_one, sum_flip] at cover
  have cap : (∑ a ∈ A, ((G.neighborFinset a ∩ R).card + 1)) ≤
      ∑ a ∈ A, G.degree a := by
    refine sum_le_sum fun a ha => ?_
    have h : x ∈ G.neighborFinset a :=
      (G.mem_neighborFinset a x).mpr ((G.mem_neighborFinset x a).mp ha).symm
    rw [← card_neighborFinset_eq_degree, ← card_erase_add_one h]
    exact Nat.add_le_add_right (card_le_card fun z hz => mem_erase.mpr
      ⟨(mem_erase.mp (mem_inter.mp hz).2).1,(mem_inter.mp hz).1⟩) 1
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at cap
  have high : (∑ a ∈ A, G.degree a) ≤ ∑ _a ∈ A, 8 := sum_le_sum small
  rw [sum_const, smul_eq_mul] at high
  have count : A.card = 3 := (G.card_neighborFinset_eq_degree x).trans dx
  constructor
  · intro a ha
    by_contra! h
    have strict : (∑ b ∈ A, G.degree b) < ∑ _b ∈ A, 8 :=
      sum_lt_sum small ⟨a,ha,lt_of_le_of_ne (small a ha) h⟩
    rw [sum_const,smul_eq_mul] at strict
    omega
  · intro y ne miss
    have hy : y ∈ R := mem_erase.mpr ⟨ne.symm,mem_compl.mpr
      fun ha => miss ((G.mem_neighborFinset x y).mp ha)⟩
    by_contra! h
    have strict : (∑ _y ∈ R, 1) < ∑ y ∈ R, (G.neighborFinset y ∩ A).card :=
      sum_lt_sum each ⟨y,hy,lt_of_le_of_ne (each y hy) (Ne.symm h)⟩
    rw [sum_const,smul_eq_mul,mul_one,sum_flip] at strict
    omega

lemma full_neighbor (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (lo : ∀ x, 3 ≤ G.degree x)
    (sep : ∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8)
    (cap : ∀ x, G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) ≤ 66)
    (H : Finset (Fin 25)) (seven : H.card = 7) (nine : ∀ y, y ∈ H ↔ G.degree y = 9)
    (z) (outside : z ∉ H) (miss : ∀ y ∈ H, ¬ G.Adj y z)
    (x) (full : ∀ y ∈ H, G.Adj y x) :
    ∃ a, G.Adj x a ∧ G.degree a = 3 ∧ a ∉ H ∧ ∀ y ∈ H, ¬ G.Adj y a := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < H.card by omega)
  have dx := sep y x (full y hy) ((nine y).mp hy)
  have sub : H ⊆ G.neighborFinset x :=
    fun r hr => (G.mem_neighborFinset x r).mpr (full r hr).symm
  have extra : ∃ a ∈ G.neighborFinset x, a ∉ H := by
    by_cases e : G.Adj x z
    · exact ⟨z,(G.mem_neighborFinset x z).mpr e,outside⟩
    have ne : x ≠ z := fun eq => miss y hy (eq ▸ full y hy)
    obtain ⟨a,ha,za⟩ := sat x z ne e
    exact ⟨a,(G.mem_neighborFinset x a).mpr ha,fun h => miss a h za.symm⟩
  obtain ⟨a,ha,na⟩ := extra
  have incl := insert_subset ha sub
  have size := card_le_card incl
  rw [card_insert_of_notMem na,seven,card_neighborFinset_eq_degree] at size
  have all : G.neighborFinset x = insert a H := by
    symm
    apply eq_of_subset_of_card_le incl
    rw [card_insert_of_notMem na,seven,card_neighborFinset_eq_degree]
    omega
  have eq : (∑ b ∈ H, G.degree b) = ∑ _b ∈ H, 9 :=
    sum_congr rfl fun b hb => (nine b).mp hb
  have w := cap x (by omega)
  rw [all,sum_insert na,eq,sum_const,smul_eq_mul,seven] at w
  have da := lo a
  refine ⟨a,(G.mem_neighborFinset x a).mp ha,by omega,na,fun b hb e => ?_⟩
  exact independent_neighbors G tf x b (sub hb) a ha e

set_option maxHeartbeats 600000 in
lemma no_missed (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (deg : ∀ x, 3 ≤ G.degree x ∧ G.degree x ≤ 9)
    (alpha : ∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 9)
    (sep : ∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8)
    (cap : ∀ x, G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) ≤ 66)
    (H : Finset (Fin 25)) (seven : H.card = 7) (nine : ∀ y, y ∈ H ↔ G.degree y = 9)
    (z) (outside : z ∉ H) : ∃ y ∈ H, G.Adj y z := by
  by_contra! miss
  let U := univ.filter fun z => ∃ y ∈ H, G.Adj y z
  let K := univ.filter fun z => ∀ y ∈ H, G.Adj y z
  let Z := (H ∪ U)ᶜ
  let T := Z.filter fun z => G.degree z = 3
  have ne := card_pos.mp (show 0 < H.card by omega)
  have size : Z.card + H.card ≤ K.card + 7 :=
    missed_bound G tf alpha sep H ne fun y h => (nine y).mp h
  have ends (x) (hx : x ∈ K) : ∃ a ∈ T, G.Adj x a := by
    obtain ⟨a,ha,da,na,no⟩ := full_neighbor G tf sat (fun x => (deg x).1) sep cap
      H seven nine z outside miss x (mem_filter.mp hx).2
    refine ⟨a,mem_filter.mpr ⟨mem_compl.mpr ?_,da⟩,ha⟩
    intro hy
    rcases mem_union.mp hy with ah | au
    · exact na ah
    · obtain ⟨b,hb,e⟩ := (mem_filter.mp au).2
      exact no b hb e
  have details (a) (ha : a ∈ T) :
      (∀ b ∈ G.neighborFinset a, G.degree b = 8) ∧
      ∀ y ∈ H, (G.neighborFinset y ∩ G.neighborFinset a).card = 1 := by
    obtain ⟨az,da⟩ := mem_filter.mp ha
    have low (b) (hb : b ∈ G.neighborFinset a) : G.degree b ≤ 8 := by
      have nb : G.degree b ≠ 9 := fun db => mem_compl.mp az
        (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,b,(nine b).mpr db,
          ((G.mem_neighborFinset a b).mp hb).symm⟩))
      have := (deg b).2
      omega
    obtain ⟨regular,unique⟩ := unique_second G sat a da low
    refine ⟨regular,fun y hy => unique y ?_ ?_⟩
    · exact fun eq => mem_compl.mp az (mem_union_left _ (eq.symm ▸ hy))
    · exact fun e => mem_compl.mp az
        (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,y,hy,e.symm⟩))
  have small : (∑ _x ∈ K, 1) ≤ ∑ x ∈ K, (G.neighborFinset x ∩ T).card := by
    refine sum_le_sum fun x hx => ?_
    obtain ⟨a,ha,e⟩ := ends x hx
    exact card_pos.mpr ⟨a,mem_inter.mpr ⟨(G.mem_neighborFinset x a).mpr e,ha⟩⟩
  have large : (∑ a ∈ T, (G.neighborFinset a ∩ K).card) ≤ ∑ _a ∈ T, 1 := by
    obtain ⟨y,hy⟩ := ne
    refine sum_le_sum fun a ha => ?_
    rw [← (details a ha).2 y hy]
    exact card_le_card fun x hx => mem_inter.mpr
      ⟨(G.mem_neighborFinset y x).mpr ((mem_filter.mp (mem_inter.mp hx).2).2 y hy),
        (mem_inter.mp hx).1⟩
  rw [sum_const,smul_eq_mul,mul_one,sum_flip] at small
  rw [sum_const,smul_eq_mul,mul_one] at large
  have equal : T = Z := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have zk : z ∈ Z := by
    apply mem_compl.mpr
    intro h
    rcases mem_union.mp h with h | h
    · exact outside h
    · obtain ⟨y,hy,e⟩ := (mem_filter.mp h).2
      exact miss y hy e
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < K.card by have := card_pos.mpr ⟨z,zk⟩; omega)
  obtain ⟨a,ha,xa⟩ := ends x hx
  have narrow : G.neighborFinset a ⊆ {x} := by
    intro b hb
    have db := (details a ha).1 b hb
    have bu : b ∈ U := by
      by_contra h
      have bh : b ∉ H := fun m => by have := (nine b).mp m; omega
      have bz : b ∈ Z := mem_compl.mpr fun w => (mem_union.mp w).elim bh h
      have bt : b ∈ T := equal.symm ▸ bz
      have := (mem_filter.mp bt).2
      omega
    obtain ⟨y,hy,yb⟩ := (mem_filter.mp bu).2
    have one := card_le_one.mp (le_of_eq ((details a ha).2 y hy))
    exact mem_singleton.mpr (one b (mem_inter.mpr ⟨(G.mem_neighborFinset y b).mpr yb,hb⟩)
      x (mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr ((mem_filter.mp hx).2 y hy),
        (G.mem_neighborFinset a x).mpr xa.symm⟩))
  have high := card_le_card narrow
  rw [card_neighborFinset_eq_degree,card_singleton] at high
  have := (deg a).1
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
theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro low thirty short G _ tf sat lo hi deg alpha bad sep cap
  dsimp only
  intro seven
  let H := univ.filter fun z => G.degree z = 9
  change H.card = 7 at seven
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
    have maximal := maximal_ten G (fun A ha => (alpha A ha).1) I ind ten
    by_cases qlo : q ≤ 29
    · exact low G tf sat lo hi deg alpha bad sep cap seven I ten ind cols maximal
        q wt (by omega) qlo loss
    have big (y) (hy : y ∈ Iᶜ) : 8 ≤ G.degree y := by
      have hy' : 8-G.degree y ≤ ∑ x ∈ Iᶜ, (8-G.degree x) :=
        single_le_sum (f := fun x => 8-G.degree x) (fun _ _ => Nat.zero_le _) hy
      omega
    exact thirty G tf sat lo hi deg alpha bad sep cap seven I ten ind cols maximal
      (by omega) (by omega) big
  have bound := fun I a => (small I a).1
  have nine (y) : y ∈ H ↔ G.degree y = 9 := by simp [H]
  have weights (x) (dx : G.degree x = 8) :
      (∑ y ∈ G.neighborFinset x, G.degree y) ≤ 66 := by
    have := (cap x).2 dx
    omega
  exact short G tf sat lo hi deg small bad sep cap seven
    (no_missed G tf sat deg bound sep weights H seven nine)
    (nested_columns G tf bound H fun y hy => (nine y).mp hy)

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
