import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386054
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383816
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385956
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381822

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386957

/- Five neighbors on each exclusive side. Project a putative
   counterexample onto its seven residual vertices. Each common
   column gives a maximal independent set. The four columns fix a
   first demand on the sum of deficits. Matchings then give
   additive lower bounds, proved by testing individual rows and
   compatible pairs. For each sorted list of row types that
   remains, search the possible splits between the exclusive
   sides and apply the exchange and threshold inequalities.
   All finite checks are closed kernel computations. -/
open Finset
namespace FiveApart

open SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1
variable {F : SimpleGraph (Fin 23)} [DecidableRel F.Adj] {A C B H S T U V X Y R P Q D W I J Z E N : Finset (Fin 23)} {k b p K g h m n s t e q r a c l : ℕ} {u v x y z i j : Fin 23}

abbrev hits (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (T : Finset (Fin 23)) := (F.neighborFinset x ∩ T).card

abbrev mass (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (S T : Finset (Fin 23)) := ∑ x ∈ S, hits F x T

abbrev indep (F : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) :=
  ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y

abbrev traceOn (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (T : Finset (Fin 23)) := F.neighborFinset x ∩ T

abbrev loss (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U : Finset (Fin 23)) := ∑ x ∈ U, (8 - F.degree x)

abbrev degrees (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (S : Finset (Fin 23)) := ∑ x ∈ S, F.degree x

abbrev gain (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A T : Finset (Fin 23)) := ∑ x ∈ T, (F.degree x - 2 * hits F x A)

abbrev price (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (Y : Finset (Fin 23)) (x : Fin 23) := 4 - hits F x Y

abbrev miss (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (Y : Finset (Fin 23)) (x : Fin 23) := 5 - hits F x Y

abbrev toll (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y : Finset (Fin 23)) := ∑ x ∈ X, price F Y x

abbrev absent (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y : Finset (Fin 23)) := ∑ x ∈ X, miss F Y x

lemma sym_mass (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (S T : Finset (Fin 23)) : mass F S T = mass F T S := sum_flip F S T

lemma hits_le (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (B : Finset (Fin 23)) : hits F x B ≤ B.card :=
  card_le_card inter_subset_right

lemma mass_le (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A B : Finset (Fin 23)) : mass F A B ≤ A.card * B.card := by
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun x _ => hits_le F x B

lemma intersect_add (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (sub : S ⊆ C) :
    hits F x S + hits F x (C \ S) = hits F x C := by
  let T := C \ S
  have dis : Disjoint S T := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have all : S ∪ T = C := union_sdiff_of_subset sub
  have dsp : Disjoint (F.neighborFinset x ∩ S) (F.neighborFinset x ∩ T) :=
    dis.mono inter_subset_right inter_subset_right
  unfold hits
  rw [← card_union_of_disjoint dsp,
    ← inter_union_distrib_left,all]

lemma cap_sum {I : Finset (Fin 23)} {f : Fin 23 → ℕ} {u : ℕ}
    (hi : ∀ x ∈ I, f x ≤ u) : (∑ x ∈ I, f x) ≤ I.card*u := by
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum hi

lemma floor_sum {I : Finset (Fin 23)} {f : Fin 23 → ℕ} {u : ℕ}
    (lo : ∀ x ∈ I, u ≤ f x) : I.card*u ≤ ∑ x ∈ I, f x := by
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum lo

lemma hit_mono (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] {x : Fin 23}
    (sub : S ⊆ T) : hits F x S ≤ hits F x T :=
  card_le_card (inter_subset_inter (Subset.refl _) sub)

lemma zero_iff (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (T : Finset (Fin 23)) :
    hits F x T = 0 ↔ ∀ y ∈ T, ¬ F.Adj x y := by
  constructor
  · intro no y hy e
    have pos : 0 < hits F x T :=
      card_pos.mpr ⟨y,mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr e,hy⟩⟩
    omega
  intro hi
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
  exact hi y (mem_inter.mp hy).2 ((F.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)

lemma hit_edge (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    {x : Fin 23} (pos : 0 < hits F x S) :
    ∃ z ∈ S, z ∈ F.neighborFinset x := by
  obtain ⟨z,hz⟩ := card_pos.mp pos
  exact ⟨z,(mem_inter.mp hz).2,(mem_inter.mp hz).1⟩

lemma indep_hits (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    {T : Finset (Fin 23)} (hi : indep F T) {x} (hx : x ∈ T) : hits F x T = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
  exact hi x hx y (mem_inter.mp hy).2 ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1)

lemma indep_cross (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (sub : S ⊆ C) (hi : indep F S) : mass F S (C \ S) = mass F S C := by
  refine sum_congr rfl fun x hx => ?_
  simpa only [indep_hits F hi hx, zero_add] using intersect_add F x sub

lemma hit_join (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (d : Disjoint U V) :
    hits F x (U ∪ V) = hits F x U + hits F x V := by
  unfold hits
  rw [inter_union_distrib_left,card_union_of_disjoint
    (d.mono inter_subset_right inter_subset_right)]

lemma msplit (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (T : Finset (Fin 23)) (sub : S ⊆ H) :
    mass F (H \ S) T + mass F S T = mass F H T := sum_sdiff sub

lemma msplit' (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (T : Finset (Fin 23)) (sub : S ⊆ H) :
    mass F T (H \ S) + mass F T S = mass F T H := by
  rw [show mass F T (H \ S) = mass F (H \ S) T from sum_flip F _ _,
    show mass F T S = mass F S T from sum_flip F _ _,
    show mass F T H = mass F H T from sum_flip F _ _]
  exact msplit F T sub

lemma sum_sub_le {I J : Finset (Fin 23)} {f : Fin 23 → ℕ} (sub : I ⊆ J) :
    (∑ i ∈ I, f i) ≤ ∑ i ∈ J, f i :=
  sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _

lemma term_le_sum {I : Finset (Fin 23)} {f : Fin 23 → ℕ} {i} (hi : i ∈ I) :
    f i ≤ ∑ x ∈ I, f x := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hi

lemma pair_sum_le {I : Finset (Fin 23)} {f : Fin 23 → ℕ} {i j}
    (hi : i ∈ I) (hj : j ∈ I) (ne : j ≠ i) : f i + f j ≤ ∑ k ∈ I, f k := by
  rw [← add_sum_erase _ _ hi]
  exact Nat.add_le_add_left (term_le_sum (mem_erase.mpr ⟨ne,hj⟩)) _

lemma ind_account (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (sub : U ⊆ C) (ind : indep F U) :
    mass F (C \ U) (C \ U) + 2 * mass F U C = mass F C C := by
  have dis : Disjoint U (C \ U) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  have eq := inside_join F U (C \ U) dis
  rw [union_sdiff_of_subset sub,inside_zero F U ind,zero_add] at eq
  change mass F C C = mass F (C \ U) (C \ U) + 2 * mass F U (C \ U) at eq
  rw [indep_cross F sub ind] at eq
  exact eq.symm

lemma sum_top {I : Finset (Fin 23)} {P : Fin 23 → Prop} [DecidablePred P] :
    (∑ i ∈ I, if P i then 1 else 0) = (I.filter P).card := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]

lemma mass_join (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (d : Disjoint X Y) (T : Finset (Fin 23)) :
    mass F (X ∪ Y) T = mass F X T + mass F Y T := sum_union d

lemma mass_join' (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (T : Finset (Fin 23)) (d : Disjoint X Y) :
    mass F T (X ∪ Y) = mass F T X + mass F T Y := by
  rw [sym_mass F T,mass_join F d,sym_mass F X,sym_mass F Y]

lemma mass_zero (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (ui : indep F U) : mass F U U = 0 := inside_zero F U ui

lemma join_free {F : SimpleGraph (Fin 23)} (xi : indep F X) (yi : indep F Y)
    (d : ∀ i ∈ X, ∀ j ∈ Y, ¬ F.Adj i j) : indep F (X ∪ Y) := by
  intro i hi j hj
  rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
  · exact xi i a j b
  · exact d i a j b
  · exact fun e => d j b i a e.symm
  exact yi i a j b

lemma mem_trace : y ∈ traceOn F x T ↔ F.Adj x y ∧ y ∈ T := by
  rw [traceOn,mem_inter,mem_neighborFinset]

lemma traces_disjoint (tf : F.CliqueFree 3) (e : F.Adj x y) (S : Finset (Fin 23)) :
    Disjoint (traceOn F x S) (traceOn F y S) :=
  (disj_edge F tf e).mono inter_subset_left inter_subset_left

lemma common_free (tf : F.CliqueFree 3) (ex : F.Adj z x) (ey : F.Adj z y) :
    ¬ F.Adj x y := independent_neighbors F tf z x ((F.mem_neighborFinset _ _).mpr ex)
      y ((F.mem_neighborFinset _ _).mpr ey)

lemma trace_ind (tf : F.CliqueFree 3) (x : Fin 23) (S : Finset (Fin 23)) :
    indep F (traceOn F x S) :=
  fun _ hy _ hz => common_free tf (mem_trace.mp hy).1 (mem_trace.mp hz).1

lemma full_hits {S : Finset (Fin 23)} :
    hits F x S = S.card ↔ ∀ z ∈ S, F.Adj x z := by
  constructor
  · intro h z hz
    have eq : traceOn F x S = S := eq_of_subset_of_card_le inter_subset_right h.ge
    exact (mem_trace.mp (show z ∈ traceOn F x S from eq.symm ▸ hz)).1
  intro h
  have eq : traceOn F x S = S := inter_eq_right.mpr (fun z hz =>
    (F.mem_neighborFinset _ _).mpr (h z hz))
  exact congrArg Finset.card eq

lemma trace_sum {h : Fin 23 → ℕ} {u : ℕ} (e : ∀ i ∈ S, h i = u) :
    (∑ i ∈ S, h i) = S.card * u := by
  rw [← smul_eq_mul,← sum_const]
  exact sum_congr rfl e

lemma exact_mass {n : ℕ} (e : ∀ i ∈ S, hits F i T = n) :
    mass F S T = S.card * n := trace_sum e

lemma no_mass (none : ∀ i ∈ S, ∀ j ∈ T, ¬ F.Adj i j) :
    mass F S T = 0 := sum_eq_zero fun x hx => (zero_iff F x T).mpr (none x hx)

omit [DecidableRel F.Adj] in
lemma free_part (h : indep F S) (sub : T ⊆ S) : indep F T :=
  fun x hx y hy => h x (sub hx) y (sub hy)

lemma disjoint_complement (A S : Finset (Fin 23)) :
    Disjoint S (A \ S) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a

lemma card_split (sub : U ⊆ S) : (S \ U).card + U.card = S.card := by
  rw [card_sdiff_of_subset sub]
  exact Nat.sub_add_cancel (card_le_card sub)

lemma edge_split (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (d : Disjoint U V) :
    mass F (U ∪ V) (U ∪ V) = mass F U U + mass F V V + 2 * mass F U V :=
  inside_join F U V d

/- Extract only the data that the row argument uses. There are seven
   rows Z, four common columns C and two sets X,Y of five columns. -/
structure Side (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (b K g : ℕ) : Prop where
  budget : degrees F (C ∪ Y) + 20 + (g+1) = F.edgeFinset.card
  width : b + mass F Z X = 16 + g
  cost : K = g + 1 + loss F X
  link : ∀ x ∈ X, F.degree x ≤ 8 ∧ 1 ≤ hits F x Y ∧
    hits F x Z + hits F x Y + 1 = F.degree x
  charge : 2 * toll F X Y ≤ K
  high : ∀ i ∈ Z, F.degree i = 9 → hits F i Z + hits F i X ≤ 5
  pack : ∀ T ⊆ Z, indep F T → gain F (C ∪ Y) T ≤ g
  star : ∀ i, 2 * (hits F i X * (4 + hits F i Y - 5)) +
    gain F (C ∪ Y) (traceOn F i Z) ≤ K
  move : ∀ T ⊆ Z, degrees F T + (∑ x ∈ C, (2 * hits F x T - hits F x Z)) + 10 ≤
    g+1 + 9 + 2 * mass F T (C ∪ Y) + mass F T T
  sep : Disjoint C X
  away : Disjoint X Z
  big : X.card = 5
  free : indep F (C ∪ X)

structure Board (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (b p K g h : ℕ) : Prop where
  tf : F.CliqueFree 3
  low : 88 ≤ F.edgeFinset.card
  deg : ∀ i, 3 ≤ F.degree i ∧ F.degree i ≤ 9
  cut : ∀ S : Finset (Fin 23), mass F S Sᶜ + 20 ≤ F.edgeFinset.card
  high : indep F (Z.filter fun i => F.degree i = 9)
  cz : Disjoint C Z
  xy : Disjoint X Y
  nc : C.card = 4
  nz : Z.card = 7
  small : ∀ T ⊆ Z, indep F T → T.card ≤ 6
  row : ∀ i ∈ Z, hits F i Z + hits F i C + hits F i X + hits F i Y = F.degree i ∧
    hits F i X + hits F i Y ≤ 5
  column : ∀ x ∈ C, hits F x Z + 2 = F.degree x ∧
    ∀ i ∈ Z, ¬ F.Adj i x → ∃ j ∈ Z, F.Adj i j ∧ F.Adj x j
  inside : mass F Z Z = 2 * b
  total : F.edgeFinset.card + b = 18 + mass F X Y + degrees F Z
  gap : mass F X Y + p = 25
  ten : p ≤ 10
  fee : K + 20 + mass F X Y = b + 40
  twice : K + 40 ≤ 2*b + 40
  left : Side F C X Y Z b K g
  right : Side F C Y X Z b K h

lemma Board.rev (w : Board F C X Y Z b p K g h) : Board F C Y X Z b p K h g := by
  refine ⟨w.tf,w.low,w.deg,w.cut,w.high,w.cz,w.xy.symm,w.nc,w.nz,w.small,?_,w.column,
    w.inside,?_,?_,w.ten,?_,w.twice,w.right,w.left⟩
  · intro i hi
    have := w.row i hi
    omega
  · rw [sym_mass]; exact w.total
  · rw [sym_mass]; exact w.gap
  rw [sym_mass]; exact w.fee

lemma Side.base (w : Side F C X Y Z b K g) : g + 1 ≤ K := by
  have := w.cost
  omega

lemma Side.near (w : Side F C X Y Z b K g) (hx : x ∈ X) :
    hits F x C = 0 ∧ hits F x (C ∪ Y) = hits F x Y := by
  have n : hits F x C = 0 := (zero_iff F x C).mpr
    (fun _ hc => w.free _ (mem_union_right _ hx) _ (mem_union_left _ hc))
  refine ⟨n,?_⟩
  have q : ∀ y, y ∈ traceOn F x (C ∪ Y) ↔ y ∈ traceOn F x Y := by
    intro y
    rw [mem_trace,mem_trace,mem_union]
    exact ⟨fun h => ⟨h.1,h.2.resolve_left (fun c => (zero_iff F x C).mp n y c h.1)⟩,
      fun h => ⟨h.1,Or.inr h.2⟩⟩
  exact congrArg card (Finset.ext q)

lemma Side.plus (w : Side F C X Y Z b K g) (hi : i ∈ Z) :
    F.degree i - 2*hits F i (C ∪ Y) ≤ g := by
  have a := w.pack {i} (singleton_subset_iff.mpr hi) (by simp [indep])
  simpa only [gain,sum_singleton] using a

lemma Board.missing (w : Board F C X Y Z b p K g h) : absent F X Y = p := by
  have f : ∀ x ∈ X, miss F Y x + hits F x Y = 5 := by
    intro x _
    have := hits_le F x Y
    rw [w.right.big] at this
    exact Nat.sub_add_cancel this
  have a := trace_sum f
  rw [sum_add_distrib,w.left.big] at a
  change absent F X Y + mass F X Y = _ at a
  have := w.gap
  omega

lemma join_difference (I J : Finset (Fin 23)) : I = I ∩ J ∪ (I \ J) := by
  ext i
  simp only [mem_sdiff,mem_union,mem_inter]
  tauto

lemma width_arith {B M g : ℕ} (a : B + M + 5 = 20 + (g+1)) : B + M = 16 + g := by omega

lemma size_arith {a b : ℕ} (t : a + 5 = b) : a = b - 5 := by omega

lemma reduce
    (close : ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
      (C X Y Z : Finset (Fin 23)) (b p K g h : ℕ),
      Board F C X Y Z b p K g h → h ≤ g → False) :
    OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro F inst H C X Y Z u v b p K g h k N d m ind t D L η side
    tf lo _ deg cut _ high ih _ _ _ _ _ _ _ _ hc hx hy hz
    cc cx cy cz small row cols inside total gap ten _ fee twice order lhs rhs
  have n : N u = C ∪ X := by rw [hc,hx]; exact join_difference _ _
  have v0 : N v = C ∪ Y := by rw [hc,inter_comm,hy]; exact join_difference _ _
  have sep : Disjoint C X := by
    rw [hc,hx]
    exact (disjoint_complement (N u) (N v)).mono_left inter_subset_right
  have sep' : Disjoint C Y := by
    rw [hc,hy]
    exact (disjoint_complement (N v) (N u)).mono_left inter_subset_left
  have both : Disjoint (C ∪ X ∪ (C ∪ Y)) Z := by
    rw [← n,← v0,hz]
    apply disjoint_compl_right.mono_left
    exact (subset_insert _ _).trans (subset_insert _ _)
  have xc : Disjoint X Z := (both.mono_left subset_union_left).mono_left subset_union_right
  have yc : Disjoint Y Z := (both.mono_left subset_union_right).mono_left subset_union_right
  have cn : Disjoint C Z := (both.mono_left subset_union_left).mono_left subset_union_left
  have xy : Disjoint X Y := by
    rw [hx,hy]
    exact (disjoint_complement (N v) (N u)).mono_left sdiff_subset
  have fi : indep F (C ∪ X) := by rw [← n]; exact independent_neighbors F tf _
  have fj : indep F (C ∪ Y) := by rw [← v0]; exact independent_neighbors F tf _
  have free : indep F (Z.filter fun i => F.degree i = 9) :=
    free_part ih (fun i a => (high i).mpr (mem_filter.mp a).2)
  have mass0 : L u v = mass F X Y := by rw [hx,hy]
  rw [mass0] at total gap fee
  have a : Side F C X Y Z b K g := by
    obtain ⟨a,b,c,e,f,l,o,j,w⟩ := lhs
    rw [v0] at a o j w
    exact ⟨a,width_arith b,c,e,f,l,o,j,w,sep,xc,cx,fi⟩
  have q : Side F C Y X Z b K h := by
    obtain ⟨a,b,c,e,f,l,o,j,w⟩ := rhs
    rw [n] at a o j w
    exact ⟨a,width_arith b,c,e,f,l,o,j,w,sep',yc,cy,fj⟩
  change C.card + 5 = 9 at cc
  change Z.card + 5 = 12 at cz
  exact close F C X Y Z b p K g h ⟨tf,lo,deg,cut,free,cn,xy,size_arith cc,size_arith cz,small,row,cols,
    inside,total,gap,ten,fee,twice,a,q⟩ order

abbrev deficit (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S : Finset (Fin 23)) :=
  ∑ i ∈ S, (9 - F.degree i)

lemma Board.numbers (w : Board F C X Y Z b p K g h) :
    degrees F Z + deficit F Z = 63 ∧
    K + F.edgeFinset.card + deficit F Z = 101 ∧
    K + 5 = b + p ∧ K ≤ 2*b ∧ K + deficit F Z ≤ 13 ∧
    g + h + mass F Z C + deficit F Z = 31 := by
  have total : degrees F Z + deficit F Z = 63 := by
    have q := trace_sum (S := Z) (h := fun i => F.degree i + (9 - F.degree i))
      (fun i _ => Nat.add_sub_of_le (w.deg i).2)
    rw [sum_add_distrib,w.nz] at q
    exact q
  have r : mass F Z Z + mass F Z C + mass F Z X + mass F Z Y = degrees F Z := by
    unfold mass
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i hi => (w.row i hi).1
  have := w.left.width
  have := w.right.width
  have := w.low
  have := w.inside
  have := w.total
  have := w.fee
  have := w.gap
  have := w.twice
  omega

lemma Board.nine_free (w : Board F C X Y Z b p K g h) (s : I ⊆ Z)
    (all : ∀ i ∈ I, F.degree i = 9) : indep F I :=
  free_part w.high (fun i a => mem_filter.mpr ⟨s a,all i a⟩)

lemma Board.upper (w : Board F C X Y Z b p K g h) : K ≤ 12 := by
  by_cases z : deficit F Z = 0
  · have f := w.nine_free (Subset.refl Z) (by
      intro i hi
      have n : 9 - F.degree i ≤ deficit F Z := term_le_sum (f := fun j => 9 - F.degree j) hi
      have := w.deg i
      omega)
    have := mass_zero F f
    have := w.inside
    have := w.twice
    omega
  have := w.numbers
  omega

lemma Board.bound (w : Board F C X Y Z b p K g h) (s : I ⊆ Z) (f : indep F I) :
    mass F I Z ≤ b ∧ ∀ i ∈ I, hits F i Z + I.card ≤ 7 := by
  have a := ind_account F s f
  have := w.inside
  refine ⟨by omega,?_⟩
  intro i hi
  have u := intersect_add F i s
  rw [indep_hits F f hi] at u
  have t := hits_le F i (Z \ I)
  have := card_split s
  have := w.nz
  omega

lemma Board.edge (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) (hj : j ∈ Z)
    (a : F.Adj i j) :
    1 ≤ hits F i Z ∧ hits F i Z + hits F j Z ≤
      (Z.filter fun z => 0 < hits F z Z).card ∧ F.degree i + F.degree j ≤ 17 := by
  let S := Z.filter fun z => 0 < hits F z Z
  have sub (x) (hx : x ∈ Z) : traceOn F x Z ⊆ S := by
    intro z hz
    obtain ⟨e,q⟩ := mem_trace.mp hz
    exact mem_filter.mpr ⟨q,card_pos.mpr ⟨x,mem_trace.mpr ⟨e.symm,hx⟩⟩⟩
  have t := card_le_card (union_subset (sub i hi) (sub j hj))
  rw [card_union_of_disjoint (traces_disjoint w.tf a Z)] at t
  refine ⟨card_pos.mpr ⟨j,mem_trace.mpr ⟨a,hj⟩⟩,t,?_⟩
  have u := w.deg i
  have v := w.deg j
  by_contra! no
  exact w.high i (mem_filter.mpr ⟨hi,by omega⟩) j (mem_filter.mpr ⟨hj,by omega⟩) a

lemma Board.contacts (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    4 ≤ hits F i C + mass F (traceOn F i Z) C := by
  have q : ∀ c ∈ C, 1 ≤ hits F c {i} + hits F c (traceOn F i Z) := by
    intro c hc
    by_cases a : F.Adj i c
    · have h : 0 < hits F c {i} := card_pos.mpr
        ⟨i,mem_trace.mpr ⟨a.symm,mem_singleton_self i⟩⟩
      omega
    obtain ⟨j,hj,e,v⟩ := (w.column c hc).2 i hi a
    have h : 0 < hits F c (traceOn F i Z) := card_pos.mpr
      ⟨j,mem_trace.mpr ⟨v,mem_trace.mpr ⟨e,hj⟩⟩⟩
    omega
  have t := floor_sum q
  rw [sum_add_distrib,w.nc] at t
  change _ ≤ mass F C {i} + mass F C (traceOn F i Z) at t
  rw [sym_mass F C {i},sym_mass F C (traceOn F i Z),
    show mass F {i} C = hits F i C from sum_singleton _ _] at t
  exact t

/- The integer s is any upper bound on the independence number of Z. -/
abbrev rankBound (F : SimpleGraph (Fin 23)) (Z : Finset (Fin 23)) (s : ℕ) :=
  ∀ T ⊆ Z, indep F T → T.card ≤ s

lemma support (tf : F.CliqueFree 3) (rank : rankBound F Z s) (x : Fin 23) :
    hits F x Z ≤ s := rank _ inter_subset_right (trace_ind tf x Z)

lemma Board.capacity (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s) :
    mass F Z C ≤ 4*s ∧ 16 + g ≤ b + 5*s := by
  have f : mass F C Z ≤ C.card * s := cap_sum (fun x _ => support w.tf rank x)
  have f' : mass F X Z ≤ X.card * s := cap_sum (fun x _ => support w.tf rank x)
  rw [sym_mass,w.nc] at f
  rw [sym_mass,w.left.big] at f'
  have := w.left.width
  omega

lemma Board.isolated (w : Board F C X Y Z b p K g h) (hi : i ∈ Z)
    (z : hits F i Z = 0) : hits F i C = 4 := by
  have a : traceOn F i Z = ∅ := card_eq_zero.mp z
  have t := w.contacts hi
  rw [a,show mass F ∅ C = 0 from sum_empty] at t
  have := hits_le F i C
  have := w.nc
  omega

lemma Board.pendant (w : Board F C X Y Z b p K g h) (hi : i ∈ Z)
    (hj : j ∈ Z) (a : F.Adj i j) (one : hits F i Z = 1) :
    hits F i C + hits F j C = 4 := by
  have eq : traceOn F i Z = {j} := by
    refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_trace.mpr ⟨a,hj⟩)) ?_).symm
    rw [card_singleton]
    exact one.le
  have t := w.contacts hi
  rw [eq,show mass F {j} C = hits F j C from sum_singleton _ _] at t
  have u : hits F i C + hits F j C ≤ C.card := meet_bound F w.tf C a
  rw [w.nc] at u
  omega

lemma Board.limit (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    hits F i Z ≤ 6 := by
  have f : indep F {i} := by simp [indep]
  have b := (w.bound (singleton_subset_iff.mpr hi) f).2 i (mem_singleton_self _)
  rw [card_singleton] at b
  omega

lemma Board.avoid (w : Board F C X Y Z b p K g h) (e : F.Adj i x) :
    hits F x Z ≤ 7 - hits F i Z := by
  have t : hits F i Z + hits F x Z ≤ Z.card := meet_bound F w.tf Z e
  have := w.nz
  omega

lemma Board.losses (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    (i : Fin 23) :
    hits F i X * (2 + hits F i Y - min s (7 - hits F i Z)) + g + 1 ≤ K := by
  have point (x) (hx : x ∈ traceOn F i X) :
      2 + hits F i Y - min s (7 - hits F i Z) ≤ 8 - F.degree x := by
    obtain ⟨a,l⟩ := mem_trace.mp hx
    have := w.left.link x l
    have m : hits F i Y + hits F x Y ≤ Y.card := meet_bound F w.tf Y a
    have := w.right.big
    have := support w.tf rank x
    have := w.avoid a
    omega
  have f : hits F i X * (2 + hits F i Y - min s (7 - hits F i Z)) ≤ loss F X :=
    (floor_sum point).trans (sum_sub_le inter_subset_right)
  have := w.left.cost
  omega

lemma Board.star (w : Board F C X Y Z b p K g h) (i : Fin 23) :
    2 * (hits F i X * (hits F i Y - 1)) +
      gain F (C ∪ Y) (traceOn F i Z) ≤ K := by
  have t := w.left.star i
  rw [show 4 + hits F i Y - 5 = hits F i Y - 1 by omega] at t
  exact t

lemma Board.neighbor (w : Board F C X Y Z b p K g h) (hj : j ∈ Z) (a : F.Adj i j) :
    2 * (hits F i X * (hits F i Y - 1)) + (F.degree j - 2*hits F j (C ∪ Y)) ≤ K := by
  have f : F.degree j - 2*hits F j (C ∪ Y) ≤ gain F (C ∪ Y) (traceOn F i Z) :=
    term_le_sum (f := fun z => F.degree z - 2*hits F z (C ∪ Y)) (mem_trace.mpr ⟨a,hj⟩)
  have := w.star i
  omega

/- The isolated rows can move together with every neighborhood.
   We can instead move that whole neighborhood and change the
   common columns not seen by its center. -/
abbrev emptyRows (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (Z : Finset (Fin 23)) :=
  Z.filter fun i => hits F i Z = 0

lemma Board.plus_empty (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    gain F (C ∪ Y) (emptyRows F Z) + gain F (C ∪ Y) (traceOn F i Z) ≤ g := by
  let O := emptyRows F Z
  let I := traceOn F i Z
  have none : ∀ x ∈ O, ∀ y ∈ Z, ¬ F.Adj x y :=
    fun x hx => (zero_iff F x Z).mp (mem_filter.mp hx).2
  have sub : O ⊆ Z := filter_subset _ _
  have s : I ⊆ Z := inter_subset_right
  have d : Disjoint O I := disjoint_left.mpr
    (fun j hj e => none j hj i hi (mem_trace.mp e).1.symm)
  have f : indep F O := fun x hx y hy => none x hx y (sub hy)
  have a := w.left.pack (O ∪ I) (union_subset sub s)
    (join_free f (trace_ind w.tf i Z) (fun x hx y hy => none x hx y (s hy)))
  rw [gain,sum_union d] at a
  exact a

lemma Board.off_center (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    (i : Fin 23) :
    2 * mass F (traceOn F i Z) C ≤
      (∑ x ∈ C, (2 * hits F x (traceOn F i Z) - hits F x Z)) +
      (4 - hits F i C) * s := by
  let I := traceOn F i Z
  let M := traceOn F i C
  have sub : M ⊆ C := inter_subset_right
  have none : mass F M I = 0 :=
    no_mass fun _ a _ b => common_free w.tf (mem_trace.mp a).1 (mem_trace.mp b).1
  have size : (C \ M).card = 4 - hits F i C := by rw [card_sdiff_of_subset sub,w.nc]
  have e := msplit F I sub
  rw [none,add_zero,sym_mass F C I] at e
  have t : ∀ x ∈ C \ M, 2 * hits F x I ≤ (2 * hits F x I - hits F x Z) + s := by
    intro x _
    have := support w.tf rank x
    omega
  have a := sum_le_sum t
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,size] at a
  change 2 * mass F (C \ M) I ≤ _ at a
  rw [e] at a
  exact a.trans (Nat.add_le_add_right (sum_sub_le sdiff_subset) _)

lemma Board.switch (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    (i : Fin 23) :
    degrees F (traceOn F i Z) ≤ g + (4 - hits F i C)*s + 2 * mass F (traceOn F i Z) Y := by
  have a := w.left.move (traceOn F i Z) inter_subset_right
  rw [mass_zero F (trace_ind w.tf i Z),mass_join' F _ w.right.sep] at a
  have := w.off_center rank i
  omega

lemma Board.profits (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    hits F i Z + hits F i X ≤ hits F i Y + hits F i C +
    (F.degree i - 2*hits F i (C ∪ Y)) := by
  have := w.row i hi
  rw [hit_join F i w.right.sep]
  omega

lemma Board.blank (w : Board F C X Y Z b p K g h) (e : F.Adj i x) :
    hits F i Y ≤ miss F Y x ∧ hits F i Y - 1 ≤ price F Y x := by
  have d : hits F i Y + hits F x Y ≤ Y.card := meet_bound F w.tf Y e
  rw [w.right.big] at d
  unfold miss price
  omega

lemma sum_pair_region {f : Fin 23 → ℕ} (a : U ⊆ X) (d : V ⊆ X) (c : Disjoint U V)
    (one : ∀ i ∈ U, m ≤ f i) (two : ∀ i ∈ V, n ≤ f i) :
    U.card * m + V.card * n ≤ ∑ i ∈ X, f i := by
  have q := sum_sub_le (f := f) (union_subset a d)
  rw [sum_union c] at q
  exact (Nat.add_le_add (floor_sum one) (floor_sum two)).trans q

lemma Board.unshared (w : Board F C X Y Z b p K g h)
    (d : Disjoint (traceOn F i X) (traceOn F j X)) :
    hits F i X * hits F i Y + hits F j X * hits F j Y ≤ p ∧
    2 * (hits F i X * (hits F i Y - 1) + hits F j X * (hits F j Y - 1)) ≤ K := by
  constructor
  · rw [← w.missing]
    exact sum_pair_region (U := traceOn F i X) (V := traceOn F j X)
      inter_subset_right inter_subset_right d
      (fun _ s => (w.blank (mem_trace.mp s).1).1) (fun _ s => (w.blank (mem_trace.mp s).1).1)
  have f : hits F i X * (hits F i Y - 1) + hits F j X * (hits F j Y - 1) ≤ toll F X Y :=
    sum_pair_region (U := traceOn F i X) (V := traceOn F j X)
      inter_subset_right inter_subset_right d
      (fun _ s => (w.blank (mem_trace.mp s).1).2) (fun _ s => (w.blank (mem_trace.mp s).1).2)
  exact (Nat.mul_le_mul_left 2 f).trans w.left.charge

/- Thresholds for missing neighbors, with simultaneous contributions
   from the two ends of an edge. -/
abbrev heavy (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y : Finset (Fin 23)) (t : ℕ) := X.filter fun x => t ≤ miss F Y x

def need (t x y : ℕ) := if t ≤ y then x else 0

lemma Board.thresh (w : Board F C X Y Z b p K g h) (i : Fin 23) (t : ℕ) :
    need t (hits F i X) (hits F i Y) ≤ hits F i (heavy F X Y t) := by
  unfold need
  split
  next v =>
    refine card_le_card ?_
    intro x hx
    obtain ⟨e,q⟩ := mem_trace.mp hx
    exact mem_trace.mpr ⟨e,mem_filter.mpr ⟨q,v.trans (w.blank e).1⟩⟩
  omega

lemma Board.demands (w : Board F C X Y Z b p K g h) (i : Fin 23) (t : ℕ) :
    need t (hits F i X) (hits F i Y) ≤ (heavy F X Y t).card ∧
    ∀ j, F.Adj i j → need t (hits F i X) (hits F i Y) +
      need t (hits F j X) (hits F j Y) ≤ (heavy F X Y t).card :=
  ⟨(w.thresh i t).trans (hits_le _ _ _),
    fun j a => (Nat.add_le_add (w.thresh i t) (w.thresh j t)).trans
      (meet_bound F w.tf _ a)⟩

lemma Board.totals (w : Board F C X Y Z b p K g h) :
    (heavy F X Y 1).card + (heavy F X Y 2).card + (heavy F X Y 3).card +
      (heavy F X Y 4).card ≤ p ∧
    2 * ((heavy F X Y 2).card + (heavy F X Y 3).card + (heavy F X Y 4).card) ≤ K := by
  let f (t : ℕ) (x : Fin 23) := if t ≤ miss F Y x then 1 else 0
  have point (x) (_ : x ∈ X) :
      f 1 x + f 2 x + f 3 x + f 4 x ≤ miss F Y x := by
    unfold f
    split_ifs <;> omega
  have top (x) (_ : x ∈ X) : f 2 x + f 3 x + f 4 x ≤ price F Y x := by
    unfold f price miss
    split_ifs <;> omega
  have a := sum_le_sum point
  have d := sum_le_sum top
  have c (t) : (∑ x ∈ X, f t x) = (heavy F X Y t).card := sum_top
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,c,c,c,c] at a
  rw [sum_add_distrib,sum_add_distrib,c,c,c] at d
  rw [← w.missing]
  exact ⟨a,(Nat.mul_le_mul_left 2 d).trans w.left.charge⟩

/- Lists preserve multiplicities of identical rows. Deleting one
   occurrence keeps exactly the rows for the other six vertices. -/
def tally {α : Type} (R : List α) (f : α → ℕ) := (R.map f).sum

def copies {α : Type} (R : List α) (p : α → Bool) :=
  tally R (fun x => if p x then 1 else 0)

def largest {α : Type} (R : List α) (f : α → ℕ) : ℕ :=
  (R.map f).foldr max 0

def Shows {α : Type} (Z : Finset (Fin 23)) (f : Fin 23 → α) (R : List α) : Prop :=
  R.Perm (Z.toList.map f)

lemma tally_nil {α : Type} (f : α → ℕ) : tally [] f = 0 := rfl

lemma tally_cons {α : Type} (x : α) (R : List α) (f : α → ℕ) :
    tally (x :: R) f = f x + tally R f := by simp [tally]

lemma largest_top {α : Type} {R : List α} {f : α → ℕ}
    (a : ∀ x ∈ R, f x ≤ n) : largest R f ≤ n := by
  induction R with
  | nil => exact Nat.zero_le _
  | cons x R ih =>
    change max (f x) (largest R f) ≤ n
    exact max_le (a x (by simp)) (ih (fun y hy => a y (List.mem_cons_of_mem _ hy)))

lemma below_largest {α : Type} {R : List α} {x : α} (f : α → ℕ) (a : x ∈ R) :
    f x ≤ largest R f := by
  induction R with
  | nil => simp at a
  | cons y R ih =>
    change _ ≤ max (f y) (largest R f)
    rcases List.mem_cons.mp a with e|m
    · exact e.symm ▸ le_max_left _ _
    exact (ih m).trans (le_max_right _ _)

lemma Shows.size {α : Type} {f : Fin 23 → α} {R : List α} (u : Shows Z f R) :
    R.length = Z.card := by
  have a : R.length = (Z.toList.map f).length := List.Perm.length_eq u
  simpa only [List.length_map,length_toList] using a

lemma Shows.mem {α : Type} {f : Fin 23 → α} {R : List α} (u : Shows Z f R) {x : α} :
    x ∈ R ↔ ∃ i ∈ Z, f i = x := by
  unfold Shows at u
  rw [u.mem_iff,List.mem_map]
  simp only [mem_toList]

lemma Shows.here {α : Type} {f : Fin 23 → α} {R : List α} (u : Shows Z f R)
    (hi : i ∈ Z) : f i ∈ R := u.mem.mpr ⟨i,hi,rfl⟩

lemma Shows.total {α : Type} {f : Fin 23 → α} {R : List α} (u : Shows Z f R)
    (v : α → ℕ) : tally R v = ∑ i ∈ Z, v (f i) := by
  unfold Shows at u
  rw [tally,(u.map v).sum_eq,List.map_map,← List.sum_toFinset _ (nodup_toList Z),
    toList_toFinset]
  rfl

lemma Shows.count {α : Type} {f : Fin 23 → α} {R : List α} (u : Shows Z f R)
    (v : α → Bool) : copies R v = (Z.filter fun i => v (f i) = true).card := by
  rw [copies,u.total]
  exact sum_top

lemma Shows.record {α β : Type} {f : Fin 23 → α} {R : List α} (u : Shows Z f R)
    (v : α → β) : Shows Z (fun i => v (f i)) (R.map v) := by
  unfold Shows at *
  have a := u.map v
  rw [List.map_map] at a
  exact a

lemma Shows.drop {α : Type} [DecidableEq α] {f : Fin 23 → α} {R : List α}
    (u : Shows Z f R) (hi : i ∈ Z) : Shows (Z.erase i) f (R.erase (f i)) := by
  have x := List.perm_cons_erase (u.here hi)
  have a := toList_insert (notMem_erase i Z)
  rw [insert_erase hi] at a
  unfold Shows at *
  exact List.Perm.cons_inv (x.symm.trans (u.trans (a.map f)))

structure Base where
  l : ℕ
  a : ℕ
deriving DecidableEq

structure Row where
  key : Base
  x : ℕ
  y : ℕ
deriving DecidableEq

def Row.zdeg (r : Row) := r.key.l
def Row.cdeg (r : Row) := r.key.a
def Row.d (r : Row) := r.zdeg + r.cdeg + r.x + r.y
def Row.px (r : Row) := r.d - 2*(r.cdeg + r.y)
def Row.py (r : Row) := r.d - 2*(r.cdeg + r.x)
def Row.tx (r : Row) := r.x*(r.y-1)
def Row.ty (r : Row) := r.y*(r.x-1)
def Row.rest (r : Row) := r.d - 2*r.cdeg
def Row.op (r : Row) : Row := ⟨r.key,r.y,r.x⟩

abbrev stamp (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C Z : Finset (Fin 23)) (i : Fin 23) : Base := ⟨hits F i Z,hits F i C⟩

abbrev entry (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (i : Fin 23) : Row :=
  ⟨stamp F C Z i,hits F i X,hits F i Y⟩

lemma Board.d_row (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    (entry F C X Y Z i).d = F.degree i := (w.row i hi).1

lemma Board.p_row (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    (entry F C X Y Z i).px = F.degree i - 2*hits F i (C ∪ Y) := by
  rw [Row.px,w.d_row hi,hit_join F i w.right.sep]
  rfl

lemma Board.q_row (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    (entry F C X Y Z i).py = F.degree i - 2*hits F i (C ∪ X) := by
  rw [Row.py,w.d_row hi,hit_join F i w.left.sep]
  rfl

lemma Board.rest_row (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    (entry F C X Y Z i).rest = F.degree i - 2*hits F i C := by
  rw [Row.rest,w.d_row hi]
  rfl

def possible (ls : List ℕ) (b r : ℕ) : Bool :=
  decide (r ≤ copies ls fun l => decide (l+r ≤ 7)) &&
  (List.range 7).all fun t => decide (r*t ≤ b + tally ls fun l => t-l)

def rank (ls : List ℕ) (b : ℕ) :=
  largest (List.range 7) fun r => if possible ls b r then r else 0

lemma Board.rank_test (w : Board F C X Y Z b p K g h)
    {ls : List ℕ} (u : Shows S (fun i => hits F i Z) ls)
    (s : S ⊆ Z) (a : I ⊆ S) (f : indep F I) : I.card ≤ rank ls b := by
  have t := a.trans s
  obtain ⟨m,e⟩ := w.bound t f
  have size := w.small I t f
  have test : possible ls b I.card = true := by
    rw [possible,Bool.and_eq_true,decide_eq_true_eq,u.count,List.all_eq_true]
    constructor
    · exact card_le_card (fun i hi => mem_filter.mpr ⟨a hi,decide_eq_true (e i hi)⟩)
    intro r _
    rw [decide_eq_true_eq,u.total]
    have q : ∀ i ∈ I, r ≤ hits F i Z + (r-hits F i Z) := fun i _ => by omega
    have x := floor_sum q
    rw [sum_add_distrib] at x
    exact x.trans (Nat.add_le_add m (sum_sub_le a))
  have p := below_largest (fun r => if possible ls b r then r else 0)
    (List.mem_range.mpr (show I.card < 7 by omega))
  rw [if_pos test] at p
  exact p

lemma Board.rank_le (w : Board F C X Y Z b p K g h)
    {ls : List ℕ} (u : Shows Z (fun i => hits F i Z) ls) : rankBound F Z (rank ls b) :=
  fun _ a f => w.rank_test u (Subset.refl _) a f

lemma Shows.select {α : Type} {f : Fin 23 → α} {R : List α} (u : Shows Z f R)
    (v : α → Bool) : Shows (Z.filter fun i => v (f i) = true) f (R.filter v) := by
  let S := Z.filter fun i => v (f i) = true
  have t : (Z.toList.filter (v ∘ f)).Perm S.toList := by
    refine (List.perm_ext_iff_of_nodup ((nodup_toList Z).filter _) (nodup_toList S)).mpr ?_
    intro i
    simp only [S,List.mem_filter,mem_toList,mem_filter,Function.comp_apply]
  have a := List.Perm.filter v u
  rw [List.filter_map] at a
  exact a.trans (t.map f)

def eligible (r : Base) : Bool := decide (4 ≤ r.l + r.a ∧ r.l ≤ r.a + 1)

def highCap (B : List Base) (b : ℕ) := rank ((B.filter eligible).map Base.l) b

def lowest (v : Base) := 3 - (v.l + v.a)

def allowance (B : List Base) (b e : ℕ) := e + highCap B b - 7

lemma Board.nineCount (w : Board F C X Y Z b p K g h) {ls : List Base}
    (l : Shows Z (stamp F C Z) ls) :
    (Z.filter fun i => F.degree i = 9).card ≤ highCap ls b := by
  apply w.rank_test ((l.select eligible).record Base.l) (filter_subset _ _) _ w.high
  intro i hi
  obtain ⟨z,d⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨z,?_⟩
  have := w.left.high i z d
  have := w.right.high i z d
  have := w.row i z
  change decide (4 ≤ hits F i Z + hits F i C ∧ hits F i Z ≤ hits F i C + 1) = true
  rw [decide_eq_true_eq]
  omega

lemma Board.allow (w : Board F C X Y Z b p K g h) {ls : List Base}
    (l : Shows Z (stamp F C Z) ls) :
    7 + tally ls lowest ≤ deficit F Z + highCap ls b ∧
    ∀ i ∈ Z, 8 - F.degree i ≤ allowance ls b (deficit F Z) := by
  have point (i) (hi : i ∈ Z) : (9 - F.degree i) + (if F.degree i = 9 then 1 else 0) =
      1 + (8 - F.degree i) := by
    have := w.deg i
    split <;> omega
  have e := sum_congr (s₁ := Z) rfl point
  rw [sum_add_distrib,sum_top,sum_add_distrib,sum_const,smul_eq_mul,w.nz] at e
  change deficit F Z + _ = 7 * 1 + loss F Z at e
  have d := w.nineCount l
  have t : tally ls lowest ≤ loss F Z := by
    rw [l.total]
    apply sum_le_sum
    intro i hi
    have := w.row i hi
    change 3 - (hits F i Z + hits F i C) ≤ 8 - F.degree i
    omega
  refine ⟨by omega,?_⟩
  intro i hi
  have q : 8 - F.degree i ≤ loss F Z := term_le_sum (f := fun z => 8 - F.degree z) hi
  unfold allowance
  omega

def upperK (b e : ℕ) := min (2*b) (13-e)
def upperP (b e : ℕ) := min 10 (upperK b e + 5 - b)

lemma Board.caps (w : Board F C X Y Z b p K g h) :
    K ≤ upperK b (deficit F Z) ∧ p ≤ upperP b (deficit F Z) ∧
    deficit F Z ≤ 12 ∧ upperK b (deficit F Z) ≤ 12 := by
  have := w.numbers
  have := w.left.base
  have edge : deficit F Z = 0 → b = 0 := by
    intro z
    have f := w.nine_free (Subset.refl Z) (by
      intro i hi
      have n : 9 - F.degree i ≤ deficit F Z := term_le_sum (f := fun j => 9 - F.degree j) hi
      have := w.deg i
      omega)
    have := mass_zero F f
    have := w.inside
    omega
  have := w.ten
  unfold upperP upperK
  omega

/- A symmetric test can keep extra pairs. Every row still needs its
   actual number of neighbors, and when there is no slack every
   listed neighbor is forced. -/
def allows {α : Type} (F : SimpleGraph (Fin 23))
    (Z : Finset (Fin 23)) (f : Fin 23 → α) (test : α → α → Bool) : Prop :=
  ∀ i ∈ Z, ∀ j ∈ Z, F.Adj i j → test (f i) (f j) = true

def options {α : Type} [DecidableEq α] (ls : List α) (test : α → α → Bool) (x : α) :=
  (ls.erase x).filter (test x)

def fits {α : Type} [DecidableEq α] (ls : List α) (test : α → α → Bool)
    (degree common : α → ℕ) :=
  ls.all fun x =>
    let ns := options ls test x
    decide (degree x ≤ ns.length) &&
    decide (4 ≤ common x + tally ns common) &&
    decide (copies ns (fun y => decide ((options ls test y).length = degree y)) ≤ degree x)

lemma Shows.options_set {α : Type} [DecidableEq α] {ls : List α} {f : Fin 23 → α}
    {test : α → α → Bool} (u : Shows Z f ls) (a : allows F Z f test) (hi : i ∈ Z) :
    ∃ U ⊆ Z, traceOn F i Z ⊆ U ∧ Shows U f (options ls test (f i)) ∧
      ∀ j ∈ U, j ≠ i ∧ test (f i) (f j) = true := by
  let U := (Z.erase i).filter fun j => test (f i) (f j) = true
  refine ⟨U,(filter_subset _ _).trans (erase_subset _ _),?_,(u.drop hi).select _,?_⟩
  · intro j hj
    obtain ⟨e,z⟩ := mem_trace.mp hj
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨e.ne.symm,z⟩,a i hi j z e⟩
  intro j hj
  obtain ⟨q,r⟩ := mem_filter.mp hj
  exact ⟨(mem_erase.mp q).1,r⟩

lemma Shows.size_test {α : Type} [DecidableEq α] {ls : List α} {f : Fin 23 → α}
    {test : α → α → Bool} (u : Shows Z f ls) (a : allows F Z f test) (hi : i ∈ Z) :
    hits F i Z ≤ (options ls test (f i)).length := by
  obtain ⟨_,_,sub,m,_⟩ := u.options_set a hi
  rw [m.size]
  exact card_le_card sub

lemma Shows.forced {α : Type} [DecidableEq α] {ls : List α} {f : Fin 23 → α}
    {test : α → α → Bool} (u : Shows Z f ls) (a : allows F Z f test)
    (hi : i ∈ Z) (hj : j ∈ Z) (ne : j ≠ i) (t : test (f j) (f i) = true)
    (e : (options ls test (f j)).length = hits F j Z) : F.Adj i j := by
  let V := (Z.erase j).filter fun k => test (f j) (f k) = true
  have v : Shows V f (options ls test (f j)) := (u.drop hj).select _
  have sub : traceOn F j Z ⊆ V := by
    intro k hk
    obtain ⟨d,z⟩ := mem_trace.mp hk
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨d.ne.symm,z⟩,a j hj k z d⟩
  have m : i ∈ V := mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,hi⟩,t⟩
  have eq := eq_of_subset_of_card_le sub (v.size.symm.trans e).le
  rw [← eq] at m
  exact (mem_trace.mp m).1.symm

lemma Board.fitting (w : Board F C X Y Z b p K g h) {α : Type} [DecidableEq α]
    {ls : List α} {f : Fin 23 → α} {test : α → α → Bool}
    (u : Shows Z f ls) (a : allows F Z f test)
    (sym : ∀ i j, test i j = true → test j i = true)
    (degree common : α → ℕ) (d : ∀ i, degree (f i) = hits F i Z)
    (l : ∀ i, common (f i) = hits F i C) : fits ls test degree common = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i,hi,rfl⟩ := u.mem.mp hx
  obtain ⟨U,s,sub,v,t⟩ := u.options_set a hi
  simp only [Bool.and_eq_true,decide_eq_true_eq,d,l]
  refine ⟨⟨u.size_test a hi,?_⟩,?_⟩
  · rw [v.total]
    exact (w.contacts hi).trans (Nat.add_le_add_left
      ((sum_sub_le (f := fun z => hits F z C) sub).trans
        (le_of_eq (sum_congr rfl fun j _ => (l j).symm))) _)
  rw [v.count]
  refine card_le_card ?_
  intro j hj
  obtain ⟨q,m⟩ := mem_filter.mp hj
  obtain ⟨ne,e⟩ := t j q
  exact mem_trace.mpr ⟨u.forced a hi (s q) ne (sym _ _ e) ((of_decide_eq_true m).trans (d j)),s q⟩

def stepEdge (n a b : ℕ) : Bool :=
  decide (0 < a) && decide (0 < b) && decide (a+b ≤ n)

def nearEdge (n : ℕ) (u v : Base) : Bool :=
  stepEdge n u.l v.l && decide (u.a+v.a ≤ 4) &&
    (decide (u.a+v.a = 4) || (decide (1 < u.l) && decide (1 < v.l)))

def joins (n K p : ℕ) (u v : Row) : Bool :=
  nearEdge n u.key v.key &&
  decide (u.x+v.x ≤ 5) && decide (u.y+v.y ≤ 5) &&
  decide (u.d+v.d ≤ 17) && decide (u.x*u.y + v.x*v.y ≤ p) &&
  decide (2*(u.tx + v.tx) ≤ K) && decide (2*(u.ty + v.ty) ≤ K) &&
  decide (2*u.tx + v.px ≤ K) && decide (2*u.ty + v.py ≤ K) &&
  decide (2*v.tx + u.px ≤ K) && decide (2*v.ty + u.py ≤ K)

def cohabit (n K p g h : ℕ) (u v : Row) : Bool :=
  (decide (u.px+v.px ≤ g) && decide (u.py+v.py ≤ h)) || joins n K p u v

lemma near_sym (n : ℕ) (u v : Base) (a : nearEdge n u v = true) : nearEdge n v u = true := by
  simp only [nearEdge,stepEdge,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at *
  omega

lemma joins_sym (n K p : ℕ) (u v : Row) (a : joins n K p u v = true) : joins n K p v u = true := by
  simp only [joins,Bool.and_eq_true,decide_eq_true_eq] at *
  have t : nearEdge n v.key u.key = true := near_sym n _ _ a.1.1.1.1.1.1.1.1.1.1
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨t,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩,
    by omega⟩,by omega⟩,by omega⟩,by omega⟩

abbrev alive (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (Z : Finset (Fin 23)) :=
  (Z.filter fun z => 0 < hits F z Z).card

lemma Board.coarse (w : Board F C X Y Z b p K g h) :
    allows F Z (fun i => hits F i Z) (stepEdge (alive F Z)) := by
  intro i hi j hj a
  obtain ⟨l,r,_⟩ := w.edge hi hj a
  simp only [stepEdge,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨l,(w.edge hj hi a.symm).1⟩,r⟩

lemma Board.nearby (w : Board F C X Y Z b p K g h) :
    allows F Z (stamp F C Z) (nearEdge (alive F Z)) := by
  intro i hi j hj a
  have t : hits F i C + hits F j C ≤ C.card := meet_bound F w.tf C a
  rw [w.nc] at t
  simp only [nearEdge,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨⟨w.coarse i hi j hj a,t⟩,?_⟩
  have m := w.pendant hi hj a
  have n := w.pendant hj hi a.symm
  have := (w.edge hi hj a).1
  have := (w.edge hj hi a.symm).1
  change hits F i C + hits F j C = 4 ∨ 1 < hits F i Z ∧ 1 < hits F j Z
  omega

lemma Board.linked (w : Board F C X Y Z b p K g h) (e : K ≤ m) (d : p ≤ t) :
    allows F Z (entry F C X Y Z) (joins (alive F Z) m t) := by
  intro i hi j hj a
  have tx : hits F i X + hits F j X ≤ 5 := (meet_bound F w.tf X a).trans w.left.big.le
  have ty : hits F i Y + hits F j Y ≤ 5 := (meet_bound F w.tf Y a).trans w.right.big.le
  have u := w.unshared (traces_disjoint w.tf a X)
  have v := w.rev.unshared (traces_disjoint w.tf a Y)
  simp only [joins,Bool.and_eq_true,decide_eq_true_eq,w.d_row hi,w.d_row hj,
    w.p_row hi,w.p_row hj,w.q_row hi,w.q_row hj]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w.nearby i hi j hj a,tx⟩,ty⟩,(w.edge hi hj a).2.2⟩,u.1.trans d⟩,
    u.2.trans e⟩,v.2.trans e⟩,(w.neighbor hj a).trans e⟩,(w.rev.neighbor hj a).trans e⟩,
    (w.neighbor hi a.symm).trans e⟩,(w.rev.neighbor hi a.symm).trans e⟩

lemma Board.share (w : Board F C X Y Z b p K g h) (e : K ≤ m) (d : p ≤ t)
    (hi : i ∈ Z) (hj : j ∈ Z) (ne : i ≠ j) :
    cohabit (alive F Z) m t g h (entry F C X Y Z i) (entry F C X Y Z j) = true := by
  rw [cohabit,Bool.or_eq_true]
  by_cases a : F.Adj i j
  · exact Or.inr (w.linked e d i hi j hj a)
  have s : {i,j} ⊆ Z := insert_subset hi (singleton_subset_iff.mpr hj)
  have f : indep F {i,j} := by
    intro x hx y hy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact F.loopless.irrefl _
    · exact a
    · exact fun q => a q.symm
    exact F.loopless.irrefl _
  have x := w.left.pack _ s f
  have y := w.right.pack _ s f
  rw [gain,sum_pair ne] at x y
  left
  simp only [Bool.and_eq_true,decide_eq_true_eq,w.p_row hi,w.p_row hj,w.q_row hi,w.q_row hj]
  exact ⟨x,y⟩

/- To use a bound on a sum it suffices to find one admissible
   neighbor whose contribution is no larger than the average. -/
def below {α : Type} (ls : List α) (n L R : ℕ) (f g : α → ℕ) :=
  if n = 0 then decide (L ≤ R)
  else ls.any fun x => decide (L + n*f x ≤ R + n*g x)

lemma below_sum {α : Type} {v : Fin 23 → α} {ls : List α} (u : Shows U v ls)
    (s : I ⊆ U) {L R : ℕ} (f g : α → ℕ)
    (bound : L + (∑ j ∈ I, f (v j)) ≤ R + ∑ j ∈ I, g (v j)) :
    below ls I.card L R f g = true := by
  rw [below]
  split
  next z =>
    rw [card_eq_zero.mp z,sum_empty,sum_empty] at bound
    exact decide_eq_true (by omega)
  next pos =>
    rw [List.any_eq_true]
    by_contra! no
    have t : ∀ j ∈ I, R + I.card*g (v j) < L + I.card*f (v j) := by
      intro j hj
      have n := no (v j) (u.here (s hj))
      exact lt_of_not_ge (fun y => n (decide_eq_true y))
    have lt := sum_lt_sum_of_nonempty (card_pos.mp (Nat.pos_of_ne_zero pos)) t
    rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← Nat.left_distrib,
      sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← Nat.left_distrib] at lt
    exact (not_lt_of_ge (Nat.mul_le_mul_left I.card bound)) lt

lemma Shows.below_all {α : Type} [DecidableEq α] {v : Fin 23 → α} {ls : List α}
    {test : α → α → Bool} (u : Shows Z v ls) (a : allows F Z v test) (hi : i ∈ Z)
    {L R : ℕ} (f g : α → ℕ)
    (bound : L + (∑ j ∈ traceOn F i Z, f (v j)) ≤ R + ∑ j ∈ traceOn F i Z, g (v j)) :
    below (options ls test (v i)) (hits F i Z) L R f g = true := by
  obtain ⟨_,_,s,l,_⟩ := u.options_set a hi
  exact below_sum l s f g bound

def coarseTest (ls : List Base) (n s G : ℕ) : Bool :=
  ls.all fun x =>
    let ys := options ls (nearEdge n) x
    decide (2*x.l ≤ G + 2*x.a) &&
    below ys x.l 0 G (fun y => 2*y.l) (fun y => 2*y.a) &&
    below ys x.l 0 (G + 2*((4-x.a)*s)) (fun y => 2*(y.l+y.a)) (fun _ => 0)

lemma Board.reduce_row (w : Board F C X Y Z b p K g h) (s : I ⊆ Z) :
    degrees F I = mass F I Z + mass F I C + mass F I X + mass F I Y := by
  unfold mass
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i hi => (w.row i (s hi)).1.symm

lemma Board.nice (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    (i : Fin 23) :
    2 * mass F (traceOn F i Z) Z ≤ g+h + 2 * mass F (traceOn F i Z) C ∧
    2 * (mass F (traceOn F i Z) Z + mass F (traceOn F i Z) C) ≤
      g+h + 2*((4-hits F i C)*s) := by
  let I := traceOn F i Z
  have sub : I ⊆ Z := inter_subset_right
  have f := trace_ind w.tf i Z
  have one (A B g h) (v : Board F C A B Z b p K g h) :
      mass F I Z + mass F I A ≤ mass F I B + mass F I C + g := by
    have t := sum_le_sum (s := I) (fun j hj => v.profits (sub hj))
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib] at t
    exact t.trans (Nat.add_le_add_left (v.left.pack _ sub f) _)
  have := one _ _ _ _ w
  have := one _ _ _ _ w.rev
  have l := w.switch rank i
  have r := w.rev.switch rank i
  change degrees F I ≤ g + (4-hits F i C)*s + 2 * mass F I Y at l
  change degrees F I ≤ h + (4-hits F i C)*s + 2 * mass F I X at r
  rw [w.reduce_row sub] at l r
  change 2 * mass F I Z ≤ g+h + 2 * mass F I C ∧
      2 * (mass F I Z + mass F I C) ≤ g+h + 2*((4-hits F i C)*s)
  omega

lemma Board.coarse_pass (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    {ls : List Base} (u : Shows Z (stamp F C Z) ls) :
    coarseTest ls (alive F Z) s (g+h) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i,hi,rfl⟩ := u.mem.mp hx
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨?_,?_⟩,?_⟩
  · have := w.profits hi
    have := w.rev.profits hi
    have := w.left.plus hi
    have := w.right.plus hi
    change 2 * hits F i Z ≤ g + h + 2 * hits F i C
    omega
  · apply u.below_all w.nearby hi
    change 0 + (∑ j ∈ traceOn F i Z, 2 * hits F j Z) ≤ g+h + ∑ j ∈ traceOn F i Z, 2 * hits F j C
    rw [zero_add,← mul_sum,← mul_sum]
    exact (w.nice rank i).1
  apply u.below_all w.nearby hi
  change 0 + (∑ j ∈ traceOn F i Z, 2 * (hits F j Z + hits F j C)) ≤
    g+h + 2*((4-hits F i C)*s) + ∑ _j ∈ traceOn F i Z, 0
  rw [zero_add,← mul_sum,sum_add_distrib,sum_const_zero,add_zero]
  exact (w.nice rank i).2

/- The l-th smallest value among possible neighbors is no larger
   than some value among the l actual neighbors. -/
def cutoff (xs : List Row) (l : ℕ) (f : Row → ℕ) :=
  largest xs fun x =>
    if copies xs (fun y => decide (f y < f x)) < l then f x else 0

def required (t : ℕ) (x : Row) := need t x.x x.y

def peak (rs : List Row) (test : Row → Row → Bool) (t : ℕ) :=
  largest rs fun x => required t x +
    cutoff (options rs test x) x.zdeg (required t)

def timetable (rs : List Row) (n K p : ℕ) :=
  let v := peak rs (joins n K p)
  let c := v 2 + v 3 + v 4
  decide (2*c ≤ K) && decide (v 1 + c ≤ p)

lemma Board.peak_le (w : Board F C X Y Z b p K g h) {rs : List Row}
    (j : Shows Z (entry F C X Y Z) rs) {test : Row → Row → Bool}
    (a : allows F Z (entry F C X Y Z) test) (t : ℕ) :
    peak rs test t ≤ (heavy F X Y t).card := by
  apply largest_top
  intro x hx
  obtain ⟨i,hi,rfl⟩ := j.mem.mp hx
  obtain ⟨U,_,sub,u,_⟩ := j.options_set a hi
  let v := (heavy F X Y t).card
  let m := need t (hits F i X) (hits F i Y)
  have f : m ≤ v := (w.demands i t).1
  have b : cutoff (options rs test (entry F C X Y Z i)) (hits F i Z) (required t) ≤ v-m := by
    apply largest_top
    intro x _
    split
    next small =>
      by_contra! no
      rw [u.count] at small
      apply (not_le_of_gt small)
      refine card_le_card ?_
      intro y hy
      have n : m + need t (hits F y X) (hits F y Y) ≤ v :=
        (w.demands i t).2 y (mem_trace.mp hy).1
      refine mem_filter.mpr ⟨sub hy,decide_eq_true ?_⟩
      change need t (hits F y X) (hits F y Y) < required t x
      omega
    exact Nat.zero_le _
  change m + cutoff _ (hits F i Z) (required t) ≤ v
  exact (Nat.add_le_add_left b m).trans (Nat.add_sub_of_le f).le

lemma Board.time_pass (w : Board F C X Y Z b p K g h) {rs : List Row}
    (u : Shows Z (entry F C X Y Z) rs) (e : K ≤ m) (d : p ≤ t) :
    timetable rs (alive F Z) m t = true := by
  have x := w.peak_le u (w.linked e d)
  have := w.totals
  have := x 1
  have := x 2
  have := x 3
  have := x 4
  simp only [timetable,Bool.and_eq_true,decide_eq_true_eq]
  omega

/- The lower bound uses the l-th smallest value as a pivot.
   Subtracting the shortfall on all possible neighbors can only
   decrease the lower bound on the actual neighbors. -/
def cheapest (xs : List Row) (l : ℕ) (f : Row → ℕ) : ℕ :=
  let v := cutoff xs l f
  l * v - tally xs (fun x => v-f x)

lemma Shows.cheapest_le {xs : List Row} {f : Fin 23 → Row}
    (j : Shows S f xs) (sub : T ⊆ S) (v : Row → ℕ) :
    cheapest xs T.card v ≤ ∑ i ∈ T, v (f i) := by
  let r := cutoff xs T.card v
  have t := floor_sum (I := T) (f := fun i => v (f i) + (r-v (f i))) (fun i _ => show r ≤ v (f i) + (r-v (f i)) by omega)
  rw [sum_add_distrib] at t
  rw [cheapest,j.total,Nat.sub_le_iff_le_add]
  exact t.trans (Nat.add_le_add_left (sum_sub_le sub) _)

lemma Shows.cutoff_le {xs : List Row} {f : Fin 23 → Row}
    (j : Shows S f xs) (sub : T ⊆ S) (v : Row → ℕ)
    (bound : ∀ i ∈ T, v (f i) ≤ a) :
    cutoff xs T.card v ≤ a := by
  apply largest_top
  intro r _
  split
  next small =>
    by_contra! h
    rw [j.count] at small
    apply (not_le_of_gt small)
    refine card_le_card ?_
    intro x hx
    exact mem_filter.mpr ⟨sub hx, decide_eq_true ((bound x hx).trans_lt h)⟩
  exact Nat.zero_le _

lemma Shows.cutoff_add {xs : List Row} {f : Fin 23 → Row}
    (j : Shows S f xs) (sub : T ⊆ S) (v : Row → ℕ)
    (bound : ∀ i ∈ T, v (f i) + a ≤ c) (low : a ≤ c) :
    cutoff xs T.card v + a ≤ c := by
  have := j.cutoff_le sub v (a := c-a) (by intro i hi;have := bound i hi; omega)
  omega

/- The common columns missing a row i have a joint capacity.
   A neighbor j uses only these columns. Its columns all avoid
   every vertex adjacent to j, giving the second bound below. -/
abbrev spare (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C Z : Finset (Fin 23)) (i : Fin 23) (s : ℕ) :=
  hits F i C * (s - (7 - hits F i Z))

lemma Board.leftover (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    (i : Fin 23) :
    mass F (C \ traceOn F i C) Z ≤ (4 - hits F i C)*s := by
  have t := cap_sum (I := C \ traceOn F i C) (fun x _ => support w.tf rank x)
  rw [card_sdiff_of_subset (show traceOn F i C ⊆ C from inter_subset_right),w.nc] at t
  exact t

lemma Board.leftover_adj (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    (e : F.Adj i j) :
    spare F C Z j s + mass F (C \ traceOn F i C) Z ≤ (4 - hits F i C)*s := by
  let T := C \ traceOn F i C
  let M := traceOn F j C
  have sub : M ⊆ T := subset_sdiff.mpr ⟨inter_subset_right,traces_disjoint w.tf e.symm C⟩
  have q : mass F M Z ≤ M.card * min s (7 - hits F j Z) := by
    refine cap_sum ?_
    intro z hz
    exact le_min (support w.tf rank z) (w.avoid (mem_trace.mp hz).1)
  have f : mass F (T \ M) Z ≤ (T \ M).card * s := cap_sum (fun z _ => support w.tf rank z)
  have z : M.card * min s (7 - hits F j Z) + spare F C Z j s = M.card * s := by
    change M.card * _ + M.card * (s - (7-hits F j Z)) = _
    rw [← Nat.mul_add,show min s (7-hits F j Z) + (s-(7-hits F j Z)) = s by omega]
  have c : T.card = 4 - hits F i C := by
    rw [show T = C \ traceOn F i C from rfl,card_sdiff_of_subset inter_subset_right,w.nc]
  have eq := congrArg (· * s) (card_split sub)
  rw [Nat.add_mul,c] at eq
  have := msplit F Z sub
  change _ + mass F T Z ≤ _
  omega

lemma Board.change_columns (w : Board F C X Y Z b p K g h) {M : Finset (Fin 23)}
    (a : T ⊆ Z)
    (fr : indep F T) (small : M ⊆ C) :
    gain F (M ∪ Y) T ≤ g + mass F (C \ M) Z := by
  let S := M ∪ Y
  let L := T.filter fun x => 2 * hits F x S ≤ F.degree x
  have sub : L ⊆ T := filter_subset _ _
  have f := free_part fr sub
  have eq : gain F S L = gain F S T := by
    refine sum_subset sub ?_
    intro x hx n
    exact Nat.sub_eq_zero_of_le (by
      have m : ¬ 2 * hits F x S ≤ F.degree x := fun v => n (mem_filter.mpr ⟨hx,v⟩)
      omega)
  have e : gain F S L + 2 * mass F L S = degrees F L := by
    unfold gain mass degrees
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ q => Nat.sub_add_cancel (mem_filter.mp q).2
  have z : 2 * mass F (C \ M) L ≤
      (∑ x ∈ C, (2 * hits F x L - hits F x Z)) + mass F (C \ M) Z := by
    have d : 2 * mass F (C \ M) L ≤
        (∑ x ∈ C \ M, (2 * hits F x L - hits F x Z)) + mass F (C \ M) Z := by
      unfold mass
      rw [mul_sum,← sum_add_distrib]
      exact sum_le_sum (fun x _ => by omega)
    exact d.trans (Nat.add_le_add_right (sum_sub_le sdiff_subset) _)
  have t := w.left.move L (sub.trans a)
  rw [mass_zero F f,mass_join' F _ w.right.sep] at t
  rw [eq,show S = M ∪ Y from rfl, mass_join' F _ (w.right.sep.mono_left small)] at e
  have q := msplit' F L small
  rw [sym_mass F (C \ M) L] at z
  change gain F S T ≤ _
  change gain F S T + 2*(mass F L M+mass F L Y) = degrees F L at e
  omega

lemma Board.exchange (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    (∑ j ∈ emptyRows F Z, (F.degree j - 2*(hits F i C + hits F j Y))) +
      gain F Y (traceOn F i Z) ≤ g + mass F (C \ traceOn F i C) Z := by
  let O := emptyRows F Z
  let I := traceOn F i Z
  let M := traceOn F i C
  have none : ∀ x ∈ O, ∀ y ∈ Z, ¬ F.Adj x y :=
    fun x hx => (zero_iff F x Z).mp (mem_filter.mp hx).2
  have sub : O ⊆ Z := filter_subset _ _
  have s : I ⊆ Z := inter_subset_right
  have d : Disjoint O I := disjoint_left.mpr
    (fun j hj e => none j hj i hi (mem_trace.mp e).1.symm)
  have f : indep F O := fun x hx y hy => none x hx y (sub hy)
  have m : M ⊆ C := inter_subset_right
  have a := w.change_columns (union_subset sub s)
    (join_free f (trace_ind w.tf i Z) (fun x hx y hy => none x hx y (s hy))) m
  rw [gain,sum_union d] at a
  refine le_trans (Nat.add_le_add ?_ ?_) a
  · apply sum_le_sum
    intro j _
    rw [hit_join F j (w.right.sep.mono_left m)]
    have t : hits F j M ≤ hits F i C := hits_le F j M
    omega
  · apply sum_le_sum
    intro j hj
    have t : hits F j M = 0 := (zero_iff F j M).mpr fun x hx =>
      common_free w.tf (mem_trace.mp hj).1 (mem_trace.mp hx).1
    rw [hit_join F j (w.right.sep.mono_left m),t,zero_add]

def bare (rs : List Row) := tally (rs.filter fun r => decide (r.zdeg = 0)) Row.px

lemma Board.bare_value (w : Board F C X Y Z b p K g h) {rs : List Row}
    (u : Shows Z (entry F C X Y Z) rs) :
    bare rs = gain F (C ∪ Y) (emptyRows F Z) := by
  unfold bare
  rw [(u.select _).total]
  simp only [decide_eq_true_eq]
  exact sum_congr rfl fun _ hj => w.p_row (mem_filter.mp hj).1

def largeRows (rs : List Row) := rs.filter fun v => decide (3 ≤ v.x)

abbrev largeSet (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (X Z : Finset (Fin 23)) :=
  Z.filter fun i => 3 ≤ hits F i X

lemma Board.large_free (w : Board F C X Y Z b p K g h) :
    indep F (largeSet F X Z) := by
  intro i hi j hj e
  have t : hits F i X + hits F j X ≤ X.card := meet_bound F w.tf X e
  have := w.left.big
  have := (mem_filter.mp hi).2
  have := (mem_filter.mp hj).2
  omega

lemma Board.large_rows (_w : Board F C X Y Z b p K g h) {rs : List Row}
    (j : Shows Z (entry F C X Y Z) rs) :
    Shows (largeSet F X Z) (entry F C X Y Z) (largeRows rs) := by
  unfold largeRows
  have t := j.select fun v => decide (3 ≤ v.x)
  simp only [decide_eq_true_eq] at t
  exact t

lemma Board.big_gain (w : Board F C X Y Z b p K g h) {rs : List Row}
    (j : Shows Z (entry F C X Y Z) rs) :
    tally (largeRows rs) Row.px ≤ g := by
  rw [(w.large_rows j).total]
  refine le_trans (le_of_eq ?_) (w.left.pack _ (filter_subset _ _) w.large_free)
  exact sum_congr rfl fun _ hj => w.p_row (mem_filter.mp hj).1

def Row.extra (x : Row) (s : ℕ) := x.cdeg * (s - (7-x.zdeg))
def Row.localProfit (x : Row) := x.d - 2*x.y

def late (rs : List Row) (a : ℕ) :=
  tally (rs.filter fun r => decide (r.zdeg = 0)) (fun v => v.d - 2*(a + v.y))

lemma Board.late_value (w : Board F C X Y Z b p K g h) {rs : List Row}
    (u : Shows Z (entry F C X Y Z) rs) (a : ℕ) :
    late rs a = ∑ j ∈ emptyRows F Z, (F.degree j - 2*(a + hits F j Y)) := by
  unfold late
  rw [(u.select _).total]
  simp only [decide_eq_true_eq]
  refine sum_congr rfl ?_
  intro j hj
  rw [w.d_row (mem_filter.mp hj).1]

def chargeTest (rs : List Row) (n s K p g : ℕ) :=
  decide (tally (largeRows rs) Row.px ≤ g) &&
  rs.all fun r =>
    let ns := options rs (joins n K p) r
    let l := r.zdeg
    let v := cheapest ns l Row.px
    decide (bare rs + v ≤ g) &&
    decide (2*r.tx + v ≤ K) &&
    decide (cheapest ns l Row.localProfit + late rs r.cdeg +
     cutoff ns l (fun x => x.extra s) ≤ g + (4-r.cdeg)*s)

lemma Board.charge_pass (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    {rs : List Row} (u : Shows Z (entry F C X Y Z) rs) (e : K ≤ m) (d : p ≤ t) :
    chargeTest rs (alive F Z) s m t g = true := by
  unfold chargeTest
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true (w.big_gain u),?_⟩
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨i,hi,rfl⟩ := u.mem.mp hr
  let I := traceOn F i Z
  let ns := options rs (joins (alive F Z) m t) (entry F C X Y Z i)
  obtain ⟨U,_,sub,q,_⟩ := u.options_set (w.linked e d) hi
  have f : cheapest ns I.card Row.px ≤ gain F (C ∪ Y) I := by
    refine le_trans (q.cheapest_le sub Row.px) (le_of_eq ?_)
    exact sum_congr rfl fun _ hj => w.p_row (mem_inter.mp hj).2
  have a : cheapest ns I.card Row.localProfit ≤ gain F Y I := by
    refine le_trans (q.cheapest_le sub Row.localProfit) (le_of_eq ?_)
    refine sum_congr rfl ?_
    intro j hj
    rw [Row.localProfit,w.d_row (mem_inter.mp hj).2]
  have cost : cutoff ns I.card (fun x => x.extra s) + mass F (C \ traceOn F i C) Z ≤
      (4-hits F i C)*s := by
    exact q.cutoff_add sub _ (fun j hj => w.leftover_adj rank (mem_trace.mp hj).1)
      (w.leftover rank i)
  simp only [Bool.and_eq_true,decide_eq_true_eq,w.bare_value u,w.late_value u]
  refine ⟨⟨(Nat.add_le_add_left f _).trans (w.plus_empty hi),?_⟩,?_⟩
  · exact (Nat.add_le_add_left f _).trans ((w.star i).trans e)
  have ex := w.exchange hi
  change cheapest ns I.card Row.localProfit +
    (∑ j ∈ emptyRows F Z, (F.degree j - 2*(hits F i C + hits F j Y))) +
    cutoff ns I.card (fun x => x.extra s) ≤ g + (4-hits F i C)*s
  unfold I at *
  omega

/- The threshold test starts from C ∪ Y. Add S ⊆ X and
   then any profitable subset of an independent set in Z. -/
lemma degree_join (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (d : Disjoint U V) :
    degrees F (U ∪ V) = degrees F U + degrees F V := sum_union d

lemma Board.cut_move (w : Board F C X Y Z b p K g h) (d : Disjoint (C ∪ Y) T) :
    degrees F T ≤ g + 1 + 2 * mass F T (C ∪ Y) + mass F T T := by
  have m := move_bound F (C ∪ Y) w.right.free w.cut ∅ T (empty_subset _) d
  change degrees F (C ∪ Y) + 20 + (∑ x ∈ T, (F.degree x + 2 * hits F x ∅)) ≤
    F.edgeFinset.card + degrees F ∅ + (∑ x ∈ T, (2 * hits F x (C ∪ Y) + hits F x T)) at m
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at m
  change degrees F (C ∪ Y) + 20 + (degrees F T + 2 * mass F T ∅) ≤
    F.edgeFinset.card + degrees F ∅ + (2 * mass F T (C ∪ Y) + mass F T T) at m
  rw [show degrees F ∅ = 0 from sum_empty] at m
  have := w.left.budget
  omega

lemma Board.column_cost (w : Board F C X Y Z b p K g h) (sub : S ⊆ X) :
    degrees F S + 4*S.card = mass F S Z + absent F S Y + 2*mass F S (C ∪ Y) := by
  have t (x) (hx : x ∈ S) :
      F.degree x + 4 = hits F x Z + miss F Y x + 2*hits F x (C ∪ Y) := by
    have := w.left.link x (sub hx)
    have := hits_le F x Y
    have := w.right.big
    rw [(w.left.near (sub hx)).2, miss]
    omega
  have e := sum_congr (s₁ := S) rfl t
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,
    Nat.mul_comm S.card 4] at e
  exact e

lemma Board.divide (w : Board F C X Y Z b p K g h) (a : S ⊆ X) (r : ∀ i ∈ T,
    2 * hits F i (C ∪ Y ∪ S) ≤ F.degree i) (sub : T ⊆ Z) (f : indep F T) :
    mass F Z S + absent F S Y + gain F (C ∪ Y ∪ S) T ≤ g + 1 + 4*S.card := by
  have d : Disjoint (C ∪ Y) S :=
    disjoint_union_left.mpr ⟨w.left.sep.mono_right a,w.xy.symm.mono_right a⟩
  have z : Disjoint (C ∪ Y) T :=
    disjoint_union_left.mpr ⟨w.cz.mono_right sub,w.right.away.mono_right sub⟩
  have ds : Disjoint S T := w.left.away.mono a sub
  have sf : indep F S := free_part w.left.free (a.trans subset_union_right)
  have l := w.cut_move (disjoint_union_right.mpr ⟨d,z⟩)
  rw [degree_join F ds,mass_join F ds,edge_split F ds,mass_zero F sf,mass_zero F f,
    sym_mass F S T] at l
  have e : gain F (C ∪ Y ∪ S) T + 2 * mass F T (C ∪ Y ∪ S) = degrees F T := by
    unfold gain mass degrees
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ q => Nat.sub_add_cancel (r _ q)
  rw [mass_join' F _ d] at e
  rw [sym_mass F Z S]
  have := w.column_cost a
  omega

lemma Board.trade (w : Board F C X Y Z b p K g h) (a : S ⊆ X)
    (sub : T ⊆ Z) (f : indep F T) :
    mass F Z S + absent F S Y + gain F (C ∪ Y ∪ S) T ≤ g + 1 + 4*S.card := by
  let R := C ∪ Y ∪ S
  let L := T.filter fun x => 2 * hits F x R ≤ F.degree x
  have small : L ⊆ T := filter_subset _ _
  have eq : gain F R L = gain F R T := by
    refine sum_subset small ?_
    intro x hx n
    exact Nat.sub_eq_zero_of_le (by
      have m : ¬ 2 * hits F x R ≤ F.degree x := fun v => n (mem_filter.mpr ⟨hx,v⟩)
      omega)
  rw [← eq]
  exact w.divide a (fun x hx => (mem_filter.mp hx).2) (small.trans sub) (free_part f small)

/- The columns above threshold t pay for the higher thresholds too. -/
def more (f : ℕ → ℕ) (t : ℕ) :=
  (if t < 3 then f 3 else 0) + (if t < 4 then f 4 else 0)

lemma more_mono {f r : ℕ → ℕ} (a : ∀ i, f i ≤ r i) (t : ℕ) : more f t ≤ more r t := by
  have := a 3
  have := a 4
  unfold more
  split_ifs <;> omega

lemma above_sum (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y : Finset (Fin 23)) (t x : ℕ) :
    (∑ z ∈ heavy F X Y t, (if t < x ∧ x ≤ miss F Y z then 1 else 0)) =
    if t < x then (heavy F X Y x).card else 0 := by
  rw [sum_top]
  split
  next b =>
    congr 1
    ext z
    simp only [heavy,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2.2⟩
    exact fun h => ⟨⟨h.1,b.le.trans h.2⟩,b,h.2⟩
  next b => simp [b]

lemma Board.price_at (w : Board F C X Y Z b p K g h) (lo : 2 ≤ t) (hi : t ≤ 4) :
    let S := heavy F X Y t
    let B := more (fun a => (heavy F X Y a).card) t
    t*S.card + B ≤ absent F S Y ∧
    2*((t-1)*S.card + B) ≤ K := by
  let S := heavy F X Y t
  let ad (x z : ℕ) := if t < x ∧ x ≤ z then 1 else 0
  have v (x) (hx : x ∈ S) :
      t + (ad 3 (miss F Y x) + ad 4 (miss F Y x)) ≤ miss F Y x := by
    have := (mem_filter.mp hx).2
    unfold ad
    split_ifs <;> omega
  have e := sum_le_sum v
  unfold ad S at e
  rw [sum_add_distrib,sum_add_distrib,above_sum,above_sum,sum_const,smul_eq_mul,
    Nat.mul_comm _ t] at e
  refine ⟨e,?_⟩
  have f : ∀ z ∈ S, miss F Y z ≤ price F Y z + 1 := by
    intro z _
    unfold miss price
    omega
  have u := sum_le_sum f
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at u
  have r : 2 * (∑ x ∈ S, price F Y x) ≤ K :=
    (Nat.mul_le_mul_left 2 (sum_sub_le (filter_subset _ _))).trans w.left.charge
  have d : t * S.card = (t-1)*S.card + S.card := by
    rw [show t = t-1+1 from (Nat.sub_add_cancel (by omega : 1 ≤ t)).symm,
      Nat.add_mul,one_mul,Nat.add_sub_cancel]
  dsimp only [more]
  unfold S at *
  omega

def Row.minimum (i : Row) (t w : ℕ) := max (required t i) (i.x+w-5)
def totalFloor (rs : List Row) (t w : ℕ) := tally rs fun i => i.minimum t w
def upperGain (rs : List Row) (t w : ℕ) :=
  tally (largeRows rs) fun i => i.px - 2*i.minimum t w

lemma Board.floor_at (w : Board F C X Y Z b p K g h) (t : ℕ) (i : Fin 23) :
    let S := heavy F X Y t
    (entry F C X Y Z i).minimum t S.card ≤ hits F i S := by
  let S := heavy F X Y t
  have sub : S ⊆ X := filter_subset _ _
  have f := intersect_add F i sub
  have := hits_le F i (X \ S)
  have := card_split sub
  have := w.left.big
  exact max_le (w.thresh i t) (show hits F i X + S.card - 5 ≤ hits F i S by omega)

lemma Board.global_floor (w : Board F C X Y Z b p K g h) (t : ℕ)
    {rs : List Row} (u : Shows Z (entry F C X Y Z) rs) :
    let S := heavy F X Y t
    totalFloor rs t S.card ≤ mass F Z S := by
  dsimp only [totalFloor]
  rw [u.total]
  exact sum_le_sum fun i _ => w.floor_at t i

lemma Board.true_profit (w : Board F C X Y Z b p K g h) (sub : S ⊆ X)
    (hi : i ∈ Z) : (entry F C X Y Z i).px - 2*hits F i S =
      F.degree i - 2*hits F i (C ∪ Y ∪ S) := by
  have d : Disjoint (C ∪ Y) S :=
    disjoint_union_left.mpr ⟨w.left.sep.mono_right sub,w.xy.symm.mono_right sub⟩
  rw [w.p_row hi,hit_join F i d]
  omega

lemma Board.large_slack (w : Board F C X Y Z b p K g h) (t : ℕ)
    {rs : List Row} (u : Shows Z (entry F C X Y Z) rs) :
    let S := heavy F X Y t
    2*totalFloor rs t S.card + upperGain rs t S.card ≤
      gain F (C ∪ Y ∪ S) (largeSet F X Z) + 2*mass F Z S := by
  let S := heavy F X Y t
  let M := largeSet F X Z
  let cnt := fun i => (entry F C X Y Z i).minimum t S.card
  let gap := fun i => hits F i S - cnt i
  have one (i) (hi : i ∈ M) : (entry F C X Y Z i).px - 2*cnt i ≤
      F.degree i - 2*hits F i (C ∪ Y ∪ S) + 2*gap i := by
    have := w.true_profit (show S ⊆ X from filter_subset _ _) (mem_filter.mp hi).1
    unfold gap
    omega
  have q := sum_le_sum one
  rw [sum_add_distrib,← mul_sum] at q
  have e : (∑ i ∈ Z, cnt i) + (∑ i ∈ Z, gap i) = mass F Z S := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => Nat.add_sub_of_le (w.floor_at t i)
  have f : (∑ i ∈ M, gap i) ≤ (∑ i ∈ Z, gap i) := sum_sub_le (filter_subset _ _)
  have z : totalFloor rs t S.card = ∑ i ∈ Z, cnt i := u.total _
  have y : upperGain rs t S.card = ∑ i ∈ M, ((entry F C X Y Z i).px - 2*cnt i) :=
    (w.large_rows u).total _
  change 2*totalFloor rs t S.card + upperGain rs t S.card ≤
    gain F (C ∪ Y ∪ S) M + 2*mass F Z S
  unfold gain
  omega

def spread (rs : List Row) (test : Row → Row → Bool) (t w : ℕ) :=
  largest rs fun i =>
    cheapest (options rs test i) i.zdeg (fun j => j.px - 2*(w-required t i))

lemma Board.spread_bound (w : Board F C X Y Z b p K g h) (t : ℕ)
    {rs : List Row} (u : Shows Z (entry F C X Y Z) rs)
    {test : Row → Row → Bool} (allow : allows F Z (entry F C X Y Z) test) :
    let S := heavy F X Y t
    mass F Z S + absent F S Y + spread rs test t S.card ≤ g + 1 + 4*S.card := by
  let S := heavy F X Y t
  have sub : S ⊆ X := filter_subset _ _
  have tx := w.trade sub (T := ∅) (empty_subset _) (by simp [indep])
  change mass F Z S + absent F S Y + spread rs test t S.card ≤ g + 1 + 4*S.card
  have bound : spread rs test t S.card ≤ g + 1 + 4*S.card - (mass F Z S + absent F S Y) := by
    apply largest_top
    intro x hx
    obtain ⟨i,hi,rfl⟩ := u.mem.mp hx
    obtain ⟨U,_,part,q,_⟩ := u.options_set allow hi
    let r := required t (entry F C X Y Z i)
    have a : r ≤ hits F i S := w.thresh i t
    refine le_trans (q.cheapest_le part _) (le_trans ?_ (show
        gain F (C ∪ Y ∪ S) (traceOn F i Z) ≤ _ by
          have := w.trade sub (show traceOn F i Z ⊆ Z from inter_subset_right) (trace_ind w.tf i Z)
          omega))
    apply sum_le_sum
    intro j hj
    have d : hits F i S + hits F j S ≤ S.card := meet_bound F w.tf S (mem_trace.mp hj).1
    rw [← w.true_profit sub (mem_trace.mp hj).2]
    change (entry F C X Y Z j).px - 2*(S.card-r) ≤ _
    omega
  omega

lemma Board.combined (w : Board F C X Y Z b p K g h) (t : ℕ)
    {rs : List Row} (u : Shows Z (entry F C X Y Z) rs)
    {test : Row → Row → Bool} (allow : allows F Z (entry F C X Y Z) test) :
    let S := heavy F X Y t
    let B := spread rs test t S.card
    2*(totalFloor rs t S.card + absent F S Y) + B + max B (upperGain rs t S.card) ≤
      2*(g+1+4*S.card) := by
  have a := w.spread_bound t u allow
  have d := w.large_slack t u
  have e := w.global_floor t u
  have y := w.trade (show heavy F X Y t ⊆ X from filter_subset _ _) (T := largeSet F X Z)
    (filter_subset _ _) w.large_free
  dsimp only at a d e ⊢
  omega

def threshold (rs : List Row) (n K p g t : ℕ) :=
  let test := joins n K p
  let f := peak rs test
  let B := more f t
  (List.range 6).any fun w =>
    decide (f t ≤ w) && decide (t*w+B ≤ p) && decide (2*((t-1)*w+B) ≤ K) &&
    let J := spread rs test t w
    decide (2*(totalFloor rs t w + (t*w+B)) + J + max J (upperGain rs t w) ≤ 2*(g+1+4*w))

lemma Board.test_level (w : Board F C X Y Z b p K g h) {rs : List Row}
    (u : Shows Z (entry F C X Y Z) rs) (e : K ≤ m) (d : p ≤ r) (lo : 2 ≤ t) (hi : t ≤ 4) :
    threshold rs (alive F Z) m r g t = true := by
  let S := heavy F X Y t
  have sub : S ⊆ X := filter_subset _ _
  have size := card_le_card sub
  rw [w.left.big] at size
  have test := w.linked e d
  have bb := more_mono (w.peak_le u test) t
  have f := w.price_at lo hi
  have top : absent F S Y ≤ r := by
    rw [← w.missing] at d
    exact (sum_sub_le sub).trans d
  have a := w.combined t u test
  apply List.any_eq_true.mpr
  refine ⟨S.card,List.mem_range.mpr (by omega),?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  dsimp only at f a
  unfold S at *
  refine ⟨⟨⟨w.peak_le u test t,?_⟩,?_⟩,?_⟩ <;> omega

def admissible (s K p g h e : ℕ) (r : Row) : Bool :=
  decide (3 ≤ r.d) && decide (r.d ≤ 9) && decide (8-r.d ≤ e) &&
  decide (r.d = 9 → r.zdeg + max r.x r.y ≤ 5) &&
  decide (r.px ≤ g) && decide (r.py ≤ h) && decide (r.x*r.y ≤ p) &&
  decide (2*r.tx ≤ K) && decide (2*r.ty ≤ K) &&
  decide (r.x * (2+r.y-min s (7-r.zdeg)) + g + 1 ≤ K) &&
  decide (r.y * (2+r.x-min s (7-r.zdeg)) + h + 1 ≤ K)

def choices (s K p g h e : ℕ) (a : Base) :=
  ((List.range 6).flatMap fun x => (List.range (6-x)).map (fun y => Row.mk a x y)).filter
    (admissible s K p g h e)

lemma Board.prod_le (w : Board F C X Y Z b p K g h) (i : Fin 23) :
    hits F i X * hits F i Y ≤ p := by
  rw [← w.missing]
  apply le_trans _ (sum_sub_le (show traceOn F i X ⊆ X from inter_subset_right))
  exact floor_sum fun _ hj => (w.blank (mem_trace.mp hj).1).1

lemma Board.is_choice (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    (hi : i ∈ Z) (q : K ≤ n) (r : p ≤ t) (loss : 8 - F.degree i ≤ e) :
    entry F C X Y Z i ∈ choices s n t g h e (stamp F C Z i) := by
  have v := (w.row i hi).2
  rw [choices,List.mem_filter]
  constructor
  · apply List.mem_flatMap.mpr
    refine ⟨hits F i X,List.mem_range.mpr (by omega),?_⟩
    exact List.mem_map.mpr ⟨hits F i Y,List.mem_range.mpr (by omega),rfl⟩
  simp only [admissible,w.d_row hi,w.p_row hi,w.q_row hi,Bool.and_eq_true,decide_eq_true_eq]
  have a := (w.deg i)
  have f : F.degree i = 9 → hits F i Z + max (hits F i X) (hits F i Y) ≤ 5 := by
    intro u
    have := w.left.high i hi u
    have := w.right.high i hi u
    omega
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a.1,a.2⟩,loss⟩,f⟩,w.left.plus hi⟩,w.right.plus hi⟩,
    (w.prod_le i).trans r⟩,?_⟩,?_⟩,(w.losses rank i).trans q⟩,(w.rev.losses rank i).trans q⟩
  · exact (Nat.le_add_right _ _).trans ((w.star i).trans q)
  exact (Nat.le_add_right _ _).trans ((w.rev.star i).trans q)

def Base.serial (r : Base) := (6-r.l)*5+r.a
def Row.serial (r : Row) := r.key.serial*10+r.d
def Row.code (r : Row) := r.serial*7 + r.x

lemma sortedRows (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (C X Y Z : Finset (Fin 23)) :
    ∃ rs, Shows Z (entry F C X Y Z) rs ∧
      rs.Pairwise (fun i j => i.code ≤ j.code) := by
  let f (i j : Row) := decide (i.code ≤ j.code)
  let ls := Z.toList.map (entry F C X Y Z)
  refine ⟨ls.mergeSort f,List.mergeSort_perm ls f,?_⟩
  have a : ∀ i j k, f i j = true → f j k = true → f i k = true := by
    simp only [f,decide_eq_true_eq]
    exact fun _ _ _ a b => a.trans b
  have b : ∀ i j, (f i j || f j i) = true := by
    simp only [f,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  simpa only [f,decide_eq_true_eq] using List.pairwise_mergeSort a b ls

lemma Shows.paired {α : Type} [DecidableEq α] {f : Fin 23 → α} {rs : List α}
    (u : Shows Z f rs) {P : α → α → Prop}
    (h : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → P (f i) (f j)) : rs.Pairwise P := by
  induction rs generalizing Z with
  | nil => exact List.Pairwise.nil
  | cons r rs ih =>
    obtain ⟨i,hi,rfl⟩ := u.mem.mp List.mem_cons_self
    have d := u.drop hi
    rw [List.erase_cons_head] at d
    apply List.pairwise_cons.mpr
    constructor
    · intro t ht
      obtain ⟨j,hj,rfl⟩ := d.mem.mp ht
      exact h i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
    exact ih d fun x hx y hy => h x (mem_erase.mp hx).2 y (mem_erase.mp hy).2

def unpack (i : ℕ) : Base := ⟨6 - i / 50, i / 10 % 5⟩

def narrow (s K p g h i : ℕ) :=
  let a := unpack i
  let m := i%10 - a.l - a.a
  ((List.range (m+1)).map fun x => Row.mk a x (m-x)).filter (admissible s K p g h 8)

def smallest (ls : List Row) (f : Row → ℕ) := (ls.map f).foldr min 13

lemma smallest_le (f : Row → ℕ) {r : Row} {ls : List Row} (a : r ∈ ls) :
    smallest ls f ≤ f r := by
  induction ls with
  | nil => simp at a
  | cons y ls ih =>
    change min (f y) (smallest ls f) ≤ _
    rcases List.mem_cons.mp a with e|m
    · exact e.symm ▸ min_le_left _ _
    exact (min_le_right _ _).trans (ih m)

abbrev picks (rs : List Row) (slots : List (List Row)) :=
  List.Forall₂ (fun r ys => r ∈ ys) rs slots

def window (slots : List (List Row)) (f : Row → ℕ) (x : ℕ) :=
  decide (tally slots (fun v => smallest v f) ≤ x) &&
  decide (x ≤ tally slots (fun v => largest v f))

lemma in_window {rs : List Row} {slots : List (List Row)} (u : picks rs slots)
    (f : Row → ℕ) : window slots f (tally rs f) = true := by
  simp only [window,Bool.and_eq_true,decide_eq_true_eq]
  induction u with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons a _ ih =>
    simp only [tally_cons]
    exact ⟨Nat.add_le_add (smallest_le f a) ih.1,Nat.add_le_add (below_largest f a) ih.2⟩

def feasible (slots : List (List Row)) (x y : ℕ) :=
  window slots (fun r => r.x+r.y) (x+y) &&
  window slots Row.x x && window slots Row.y y

lemma attainable {rs : List Row} {slots : List (List Row)} (u : picks rs slots) :
    feasible slots (tally rs Row.x) (tally rs Row.y) = true := by
  have a : tally rs (fun r => r.x+r.y) = tally rs Row.x + tally rs Row.y := by
    clear u
    induction rs with
    | nil => rfl
    | cons r rs ih => rw [tally_cons,tally_cons,tally_cons,ih]; omega
  rw [feasible,← a,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨in_window u _,in_window u _⟩,in_window u _⟩

lemma reaches {rs : List Row} {slots : List (List Row)} (u : picks rs slots)
    (f : Row → Bool) : (rs.filter f).length ≤ (slots.filter fun ys => ys.any f).length := by
  induction u with
  | nil => exact le_rfl
  | @cons r ys rs slots hr _ ih =>
    by_cases q : f r = true
    · have a := List.any_eq_true.mpr (show ∃ r ∈ ys, f r = true from ⟨r,hr,q⟩)
      rw [List.filter_cons_of_pos q,List.filter_cons_of_pos (p := fun v : List Row => v.any f) a,
        List.length_cons,List.length_cons]
      exact Nat.succ_le_succ ih
    rw [List.filter_cons,if_neg q,List.filter_cons]
    split
    · exact ih.trans (Nat.le_succ _)
    exact ih

lemma Shows.available {rs as bs : List Row} {slots : List (List Row)}
    {v : Fin 23 → Row} {r : Row} {test : Row → Row → Bool}
    (u : Shows Z v rs) (a : allows F Z v test) (degree : ∀ i, (v i).zdeg = hits F i Z)
    (eq : rs = as ++ r::bs) (p : picks bs slots) :
    r.zdeg ≤ (as.filter (test r)).length +
      (slots.filter fun ys => ys.any (test r)).length := by
  subst rs
  have mem : r ∈ as ++ r::bs := List.mem_append.mpr (Or.inr List.mem_cons_self)
  obtain ⟨i,hi,hir⟩ := u.mem.mp mem
  have d := u.size_test a hi
  rw [← degree i,hir,options] at d
  have perm : ((as ++ r::bs).erase r).Perm (as ++ bs) :=
    ((List.perm_cons_erase mem).symm.trans List.perm_middle).cons_inv
  rw [(perm.filter _).length_eq,List.filter_append,List.length_append] at d
  exact d.trans (Nat.add_le_add_left (reaches p (test r)) _)

def follow (n K p g h : ℕ) (u v : Row) : Bool :=
  decide (u.code ≤ v.code) && cohabit n K p g h u v

/- The nonisolated rows usually precede the isolated ones in the
   canonical order. Compute four bounds on the edge deficits of
   X and Y before choosing the last rows. -/
structure Heights where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def tall (rs : List Row) (test : Row → Row → Bool) : Heights :=
  let v := peak rs test
  ⟨v 1,v 2,v 3,v 4⟩

def Heights.bump (u : Heights) (r : Row) : Heights :=
  ⟨max u.a (required 1 r),max u.b (required 2 r),
    max u.c (required 3 r),max u.d (required 4 r)⟩

def Heights.check (u : Heights) (K p : ℕ) :=
  let v := u.b+u.c+u.d
  decide (2*v ≤ K) && decide (u.a+v ≤ p)

def Heights.bounded (v : Heights) (F : SimpleGraph (Fin 23))
    [DecidableRel F.Adj] (X Y : Finset (Fin 23)) :=
  v.a ≤ (heavy F X Y 1).card ∧ v.b ≤ (heavy F X Y 2).card ∧
  v.c ≤ (heavy F X Y 3).card ∧ v.d ≤ (heavy F X Y 4).card

lemma Board.bump_at (w : Board F C X Y Z b p K g h) {v : Heights} (hv : v.bounded F X Y)
    (i : Fin 23) : (v.bump (entry F C X Y Z i)).bounded F X Y := by
  exact ⟨max_le hv.1 (w.demands i 1).1,max_le hv.2.1 (w.demands i 2).1,
    max_le hv.2.2.1 (w.demands i 3).1,max_le hv.2.2.2 (w.demands i 4).1⟩

lemma Board.heights_ok (w : Board F C X Y Z b p K g h) {v : Heights} (hv : v.bounded F X Y)
    (e : K ≤ m) (d : p ≤ t) : v.check m t = true := by
  have := w.totals
  unfold Heights.bounded at hv
  simp only [Heights.check,Bool.and_eq_true,decide_eq_true_eq]
  omega

lemma noChange {as bs : List Row} {r : Row} (hr : r ∈ as) (hc : ∀ z ∈ bs, z.zdeg = 0) :
    options (as++bs) (joins n m t) r = options as (joins n m t) r := by
  have q : bs.filter (joins n m t r) = [] := by
    refine List.filter_eq_nil_iff.mpr fun i hi e => ?_
    have a := hc i hi
    simp only [joins,nearEdge,stepEdge,Bool.and_eq_true,decide_eq_true_eq] at e
    have d : 0 < i.key.l := e.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    exact (Nat.ne_of_gt d) a
  rw [options,List.erase_append_left _ hr,List.filter_append,q,List.append_nil]
  rfl

lemma Board.init_tall (w : Board F C X Y Z b p K g h) {rs as bs : List Row}
    (j : Shows Z (entry F C X Y Z) rs) (e : K ≤ m) (d : p ≤ t)
    (eq : rs = as ++ bs) (hc : ∀ z ∈ bs, z.zdeg = 0) :
    (tall as (joins (alive F Z) m t)).bounded F X Y := by
  let test := joins (alive F Z) m t
  have high (u : ℕ) : peak as test u ≤ (heavy F X Y u).card := by
    apply le_trans _ (w.peak_le j (w.linked e d) u)
    rw [eq]
    apply largest_top
    intro r hr
    rw [← noChange (n := alive F Z) (m := m) (t := t) hr hc]
    exact below_largest (fun r => required u r + cutoff (options (as++bs) test r) r.zdeg
      (required u)) (List.mem_append.mpr (Or.inl hr))
  exact ⟨high 1,high 2,high 3,high 4⟩

def smallTest (rs : List Row) (n s K p g h : ℕ) :=
  let other := rs.map Row.op
  chargeTest rs n s K p g && chargeTest other n s K p h &&
  threshold rs n K p g 2 && threshold other n K p h 2 &&
  threshold rs n K p g 3 && threshold other n K p h 3 &&
  threshold rs n K p g 4 && threshold other n K p h 4

lemma Board.finish_simple (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    {rs : List Row} (u : Shows Z (entry F C X Y Z) rs) (e : K ≤ m) (d : p ≤ t) :
    smallTest rs (alive F Z) s m t g h = true := by
  have v : Shows Z (entry F C Y X Z) (rs.map Row.op) := u.record Row.op
  simp only [smallTest,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨w.charge_pass rank u e d,w.rev.charge_pass rank v e d⟩,
    w.test_level u e d (by decide) (by decide)⟩,
    w.rev.test_level v e d (by decide) (by decide)⟩,
    w.test_level u e d (by decide) (by decide)⟩,
    w.rev.test_level v e d (by decide) (by decide)⟩,
    w.test_level u e d (by decide) (by decide)⟩,
    w.rev.test_level v e d (by decide) (by decide)⟩

def backFast (n s K p g h : ℕ) :
    List (List Row) → List Row → ℕ → ℕ → Heights → Heights → Bool
  | [], as, x, y, _, _ => decide (x = 0) && decide (y = 0) && smallTest as n s K p g h
  | ys :: slots, as, x, y, u, v =>
    ys.any fun r =>
      decide (r.x ≤ x) && decide (r.y ≤ y) &&
      window slots Row.x (x-r.x) &&
      (as.getLast?.all fun j => decide (j.code ≤ r.code)) &&
      (decide (r.px + r.py = 0) || as.all (fun j => cohabit n K p g h j r)) &&
      let z := u.bump r
      let w := v.bump r.op
      z.check K p && w.check K p &&
      backFast n s K p g h slots (as ++ [r]) (x-r.x) (y-r.y) z w

lemma Board.back_pass (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    {rs : List Row} (u : Shows Z (entry F C X Y Z) rs)
    (e : K ≤ m) (d : p ≤ t)
    (so : rs.Pairwise fun i j => follow (alive F Z) m t g h i j = true)
    {as bs : List Row} {slots : List (List Row)}
    (eq : rs = as ++ bs) (ok : picks bs slots)
    {v k : Heights} (hv : v.bounded F X Y) (hk : k.bounded F Y X) :
    backFast (alive F Z) s m t g h slots as (tally bs Row.x) (tally bs Row.y) v k = true := by
  induction ok generalizing as v k with
  | nil =>
    rw [List.append_nil] at eq
    subst as
    exact w.finish_simple rank u e d
  | @cons r ys bs slots a ok ih =>
    have f : ∀ j ∈ as, follow (alive F Z) m t g h j r = true := by
      have c := so
      rw [eq,List.pairwise_append] at c
      exact fun _ hj => c.2.2 _ hj r List.mem_cons_self
    have order : as.getLast?.all (fun j => decide (j.code ≤ r.code)) = true := by
      cases hl : as.getLast? with
      | none => rfl
      | some j =>
        have m := f j (List.mem_of_getLast? hl)
        rw [follow,Bool.and_eq_true] at m
        exact m.1
    have cf : ∀ j ∈ as, cohabit (alive F Z) m t g h j r = true := by
      intro j hj
      have m := f j hj
      rw [follow,Bool.and_eq_true] at m
      exact m.2
    have next : rs = (as ++ [r]) ++ bs := by rw [List.append_assoc]; exact eq
    have mem : r ∈ rs := by rw [eq]; exact List.mem_append.mpr (Or.inr List.mem_cons_self)
    obtain ⟨i,_,rfl⟩ := u.mem.mp mem
    have lh := w.bump_at hv i
    have rh := w.rev.bump_at hk i
    rw [backFast,tally_cons,tally_cons,List.any_eq_true]
    refine ⟨_,a,?_⟩
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Nat.add_sub_cancel_left]
    exact ⟨⟨⟨⟨⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩,in_window ok Row.x⟩,order⟩,
      Or.inr (List.all_eq_true.mpr cf)⟩,⟨⟨w.heights_ok lh e d,w.rev.heights_ok rh e d⟩,ih next lh rh⟩⟩

def finishFast (n s K p g h : ℕ) (slots : List (List Row)) (as : List Row) (x y : ℕ) :=
  let test := joins n K p
  let z := tall as test
  let w := tall (as.map Row.op) test
  as.all (fun r => decide (r.zdeg ≤ (options as test r).length)) &&
  z.check K p && w.check K p &&
  backFast n s K p g h slots as x y z w

lemma Board.fore_pass (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    {rs : List Row} (u : Shows Z (entry F C X Y Z) rs)
    (e : K ≤ m) (d : p ≤ t)
    (so : rs.Pairwise fun i j => follow (alive F Z) m t g h i j = true)
    {as bs : List Row} {slots : List (List Row)}
    (eq : rs = as ++ bs) (ok : picks bs slots)
    (hc : ∀ z ∈ bs, z.zdeg = 0) :
    finishFast (alive F Z) s m t g h slots as (tally bs Row.x) (tally bs Row.y) = true := by
  have v : Shows Z (entry F C Y X Z) (rs.map Row.op) := u.record Row.op
  have eqb : rs.map Row.op = as.map Row.op ++ bs.map Row.op := by rw [eq,List.map_append]
  have eh : ∀ z ∈ bs.map Row.op, z.zdeg = 0 := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact hc i hi
  have l := w.init_tall u e d eq hc
  have r := w.rev.init_tall v e d eqb eh
  simp only [finishFast,Bool.and_eq_true]
  refine ⟨⟨⟨List.all_eq_true.mpr ?_,w.heights_ok l e d⟩,w.rev.heights_ok r e d⟩,
    w.back_pass rank u e d so eq ok l r⟩
  intro x hx
  rw [decide_eq_true_eq,← noChange hx hc,← eq]
  have mx : x ∈ rs := eq.symm ▸ (List.mem_append.mpr (Or.inl hx))
  obtain ⟨i,hi,rfl⟩ := u.mem.mp mx
  exact u.size_test (w.linked e d) hi

def tailOnly (slots : List (List Row)) :=
  slots.all fun ys => ys.all fun r => decide (r.zdeg = 0)

lemma only_rows {rs : List Row} {slots : List (List Row)} (ok : picks rs slots)
    (test : tailOnly slots = true) : ∀ z ∈ rs, z.zdeg = 0 := by
  induction ok with
  | nil => simp
  | cons a _ ih =>
    rw [tailOnly,List.all_cons,Bool.and_eq_true] at test
    intro z hz
    rcases List.mem_cons.mp hz with rfl|u
    · exact of_decide_eq_true (List.all_eq_true.mp test.1 _ a)
    exact ih test.2 z u

def sweep (n s K p g h : ℕ) : List (List Row) → List Row → ℕ → ℕ → Bool
  | [], as, x, y => finishFast n s K p g h [] as x y
  | ys :: slots, as, x, y =>
    if as.length = n ∧ tailOnly (ys :: slots) = true then finishFast n s K p g h (ys :: slots) as x y else
    ys.any fun r =>
      decide (r.x ≤ x) && decide (r.y ≤ y) &&
      window slots Row.x (x-r.x) &&
      as.all (fun j => follow n K p g h j r) &&
      (decide (r.zdeg = 0) || decide (r.zdeg ≤ (as.filter (joins n K p r)).length +
        (slots.filter fun v => v.any (joins n K p r)).length)) &&
      sweep n s K p g h slots (as ++ [r]) (x-r.x) (y-r.y)

lemma Board.sweep_pass (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    {rs : List Row} (u : Shows Z (entry F C X Y Z) rs)
    (e : K ≤ m) (d : p ≤ t)
    (so : rs.Pairwise fun i j => follow (alive F Z) m t g h i j = true)
    {as bs : List Row} {slots : List (List Row)}
    (eq : rs = as ++ bs) (ok : picks bs slots) :
    sweep (alive F Z) s m t g h slots as (tally bs Row.x) (tally bs Row.y) = true := by
  induction ok generalizing as with
  | nil =>
    exact w.fore_pass rank u e d so eq List.Forall₂.nil (by simp)
  | @cons r ys bs slots a ok ih =>
    have f : ∀ j ∈ as, follow (alive F Z) m t g h j r = true := by
      have c := so
      rw [eq,List.pairwise_append] at c
      exact fun _ hj => c.2.2 _ hj r List.mem_cons_self
    have q := u.available (w.linked e d) (fun _ => rfl) eq ok
    have next : rs = (as ++ [r]) ++ bs := by rw [List.append_assoc]; exact eq
    rw [sweep]
    split
    next c =>
      exact w.fore_pass rank u e d so eq (List.Forall₂.cons a ok)
        (only_rows (List.Forall₂.cons a ok) c.2)
    rw [tally_cons,tally_cons,List.any_eq_true]
    refine ⟨r,a,?_⟩
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Nat.add_sub_cancel_left]
    exact ⟨⟨⟨⟨⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩,in_window ok Row.x⟩,
      List.all_eq_true.mpr f⟩,Or.inr q⟩,ih next⟩

def tryPart (n s K p g h x y : ℕ) (slots : List (List Row)) :=
  slots.all (fun v => !v.isEmpty) && window slots Row.x x &&
  sweep n s K p g h slots [] x y

lemma Board.fill_rows (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    {rs : List Row} (u : Shows Z (entry F C X Y Z) rs)
    (e : K ≤ m) (d : p ≤ t) (so : rs.Pairwise fun i j => i.code ≤ j.code)
    {slots : List (List Row)} (ok : picks rs slots) :
    tryPart (alive F Z) s m t g h (16+g-b) (16+h-b) slots = true := by
  have x : 16+g-b = tally rs Row.x := by
    rw [u.total,← w.left.width,Nat.add_sub_cancel_left]
  have y : 16+h-b = tally rs Row.y := by
    rw [u.total,← w.right.width,Nat.add_sub_cancel_left]
  have order : rs.Pairwise (fun i j => follow (alive F Z) m t g h i j = true) := by
    have a : rs.Pairwise (fun i j => cohabit (alive F Z) m t g h i j = true) :=
      u.paired fun _ hi _ hj => w.share e d hi hj
    simpa only [follow,Bool.and_eq_true,decide_eq_true_eq] using so.and a
  rw [tryPart,x,y,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨?_,in_window ok _⟩,w.sweep_pass rank u e d order rfl ok⟩
  clear x y order so u
  induction ok with
  | nil => rfl
  | @cons r ys bs slots a _ ih =>
    rw [List.all_cons,Bool.and_eq_true]
    refine ⟨?_,ih⟩
    cases ys with
    | nil => simp at a
    | cons => rfl

def solveNames (s : ℕ) (ns : List ℕ) :=
  let ls := ns.map unpack
  let b := tally ls Base.l / 2
  let n := copies ls (fun j => decide (0 < j.l))
  let e := tally ns (fun i => 9-i%10)
  let K := upperK b e
  let p := upperP b e
  let G := 31 - tally ls Base.a - e
  (List.range 12).any fun g =>
    let h := G-g
    decide (g ≤ G) && decide (h ≤ g) && decide (g+1 ≤ K) && decide (16+g ≤ b+5*s) &&
    tryPart n s K p g h (16+g-b) (16+h-b) (ns.map (narrow s K p g h))

lemma Board.name_data (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    unpack (entry F C X Y Z i).serial = stamp F C Z i ∧
    (entry F C X Y Z i).serial % 10 = F.degree i := by
  have e := (w.deg i).2
  have y := w.limit hi
  have z : hits F i C ≤ 4 := (hits_le _ _ _).trans w.nc.le
  rw [Row.serial,w.d_row hi]
  change unpack (((6-hits F i Z)*5+hits F i C)*10+F.degree i) = stamp F C Z i ∧ _
  constructor
  · simp only [unpack,stamp,Base.mk.injEq]
    constructor <;> omega
  omega

lemma Board.narrow_mem (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    (hi : i ∈ Z) (q : K ≤ n) (r : p ≤ t) :
    entry F C X Y Z i ∈ narrow s n t g h (entry F C X Y Z i).serial := by
  obtain ⟨z,l⟩ := w.name_data hi
  have a := (List.mem_filter.mp (w.is_choice rank hi q r (Nat.sub_le 8 _))).2
  have f : F.degree i - (stamp F C Z i).l - (stamp F C Z i).a = hits F i X + hits F i Y := by
    change F.degree i - hits F i Z - hits F i C = _
    have := (w.row i hi).1
    omega
  simp only [narrow,z,l,f,List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨hits F i X,List.mem_range.mpr (by omega),?_⟩,a⟩
  rw [Nat.add_sub_cancel_left]

lemma select_narrow {rs : List Row} {f : ℕ → List Row}
    (a : ∀ i ∈ rs, i ∈ f i.serial) : picks rs ((rs.map Row.serial).map f) := by
  induction rs with
  | nil => exact List.Forall₂.nil
  | cons i rs ih =>
    exact List.Forall₂.cons (a i List.mem_cons_self)
      (ih fun _ m => a _ (List.mem_cons_of_mem _ m))

lemma Board.by_name (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    {rs : List Row} (u : Shows Z (entry F C X Y Z) rs)
    (so : rs.Pairwise fun i j => i.code ≤ j.code) (order : h ≤ g) :
    solveNames s (rs.map Row.serial) = true := by
  let ns := rs.map Row.serial
  let ls := ns.map unpack
  have v := u.record Row.serial
  have l : Shows Z (stamp F C Z) ls := by
    have d := v.record unpack
    unfold Shows at d ⊢
    convert d using 1
    exact (List.map_congr_left fun i hi => (w.name_data (mem_toList.mp hi)).1.symm)
  have a : tally ls Base.a = mass F Z C := l.total Base.a
  have z : copies ls (fun j => decide (0 < j.l)) = alive F Z := by
    rw [l.count]
    simp only [decide_eq_true_eq,alive]
  have sb : tally ls Base.l / 2 = b := by
    have d : tally ls Base.l = mass F Z Z := l.total Base.l
    rw [d,w.inside]
    omega
  have se : tally ns (fun i => 9-i%10) = deficit F Z := by
    rw [v.total]
    exact sum_congr rfl fun i hi => congrArg (9-·) (w.name_data hi).2
  have d := w.numbers
  obtain ⟨le,lt,_,ub⟩ := w.caps
  have lg := w.left.base
  have j : 31-mass F Z C-deficit F Z = g+h := by omega
  change solveNames s ns = true
  unfold ls at sb z a
  simp only [solveNames,sb,z,se,a,j,List.any_eq_true]
  refine ⟨g,List.mem_range.mpr (by omega),?_⟩
  simp only [Nat.add_sub_cancel_left,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨Nat.le_add_right _ _,order⟩,w.left.base.trans le⟩,(w.capacity rank).2⟩,
    w.fill_rows rank u le lt so ?_⟩
  apply select_narrow
  intro r hr
  obtain ⟨i,hi,rfl⟩ := u.mem.mp hr
  exact w.narrow_mem rank hi le lt

def sortIds (ls : List ℕ) := ls.insertionSort (· ≤ ·)

lemma Board.sorted_test (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    (order : h ≤ g) {ids : List ℕ} (u : Shows Z (fun i => (entry F C X Y Z i).serial) ids) :
    solveNames s (sortIds ids) = true := by
  obtain ⟨rs,v,so⟩ := sortedRows F C X Y Z
  have ps : (rs.map Row.serial).Pairwise (· ≤ ·) := by
    apply List.pairwise_map.mpr
    apply so.imp_of_mem
    intro x y _ hy e
    have d : y.x ≤ 5 := by
      obtain ⟨i,hi,rfl⟩ := v.mem.mp hy
      exact (Nat.le_add_right _ _).trans (w.row i hi).2
    unfold Row.code at e
    omega
  have qt : (sortIds ids).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have pr : (sortIds ids).Perm (rs.map Row.serial) :=
    (List.perm_insertionSort _ _).trans (u.trans (v.record Row.serial).symm)
  rw [pr.eq_of_pairwise' qt ps]
  exact w.by_name rank v so order

/- The seven-vertex encoding is adapted from #385956 and the distance-six proof. A set of vertices
   is a seven-bit mask, with vertex zero in the low bit. -/
namespace Seven

def bit (m i : ℕ) : ℕ := (m >>> i) &&& 1

def pop (m : ℕ) := bit m 0 + bit m 1 + bit m 2 + bit m 3 + bit m 4 + bit m 5 + bit m 6

def dot (m : ℕ) (u : ℕ → ℕ) : ℕ :=
  bit m 0 * u 0 + bit m 1 * u 1 + bit m 2 * u 2 +
  bit m 3 * u 3 + bit m 4 * u 4 + bit m 5 * u 5 + bit m 6 * u 6

def triplet (w i : ℕ) := (w >>> (3*i)) &&& 7

def sevenOr (u : ℕ → ℕ) : ℕ :=
  u 0 ||| u 1 ||| u 2 ||| u 3 ||| u 4 ||| u 5 ||| u 6

structure Diagram where
  word : ℕ
  alpha : ℕ
  tag : ℕ
  edges : ℕ

def Diagram.row (G : Diagram) (i : ℕ) := (G.word >>> (7*i)) &&& 127

def Diagram.around (G : Diagram) (s : ℕ) : ℕ :=
  sevenOr fun i => bit s i * G.row i

def Diagram.free (G : Diagram) (s : ℕ) : Bool := (G.around s &&& s) == 0

def Diagram.sets (G : Diagram) : List ℕ := (List.range 128).filter G.free

def Diagram.far (G : Diagram) (s : ℕ) := 127 - (s ||| G.around s)

def Diagram.weight (G : Diagram) (s : ℕ) := dot s (fun i => pop (G.row i))

end Seven

namespace Seven

variable {f : Fin 7 → Fin 23} {G : Diagram}

lemma bit_one (m i : ℕ) : bit m i = 1 ↔ m.testBit i = true := by
  rw [bit,Nat.and_one_is_mod,Nat.mod_two_eq_one_iff_testBit_zero,
    Nat.testBit_shiftRight,add_zero]

lemma bit_low (m i : ℕ) : bit m i ≤ 1 := Nat.and_le_right

lemma maskOr (ha : a < 128) (hb : b < 128) : a ||| b < 128 :=
  Nat.or_lt_two_pow (n := 7) ha hb

lemma maskAnd (ha : a < 128) (b : ℕ) : a &&& b < 128 :=
  lt_of_le_of_lt Nat.and_le_left ha

lemma off_bit (ha : a < 128) (j : Fin 7) :
    bit (127-a) j.val = 1 ↔ bit a j.val ≠ 1 := by
  have t := Nat.testBit_two_pow_sub_succ (n := 7) ha j.val
  have z : 2^7 - (a+1) = 127-a := by omega
  rw [z] at t
  simp [bit_one,t,j.isLt]

lemma bits_eq (ha : a < 128) (hb : b < 128)
    (h : ∀ i : Fin 7, bit a i.val = 1 ↔ bit b i.val = 1) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · have s := h ⟨i,hi⟩
    rw [bit_one,bit_one] at s
    exact Bool.eq_iff_iff.mpr s
  have t : 128 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha t),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb t)]

def sel (f : Fin 7 → Fin 23) (a : ℕ) : Finset (Fin 23) :=
  (univ.filter fun i : Fin 7 => bit a i.val = 1).image f

structure Label (f : Fin 7 → Fin 23) (V : Finset (Fin 23)) : Prop where
  inj : Function.Injective f
  onto : univ.image f = V

lemma Label.mem (l : Label f V) (i : Fin 7) : f i ∈ V := by
  rw [← l.onto]; exact mem_image_of_mem f (mem_univ i)

lemma Label.each (l : Label f V) (hx : x ∈ V) : ∃ i, f i = x := by
  rw [← l.onto] at hx
  simpa using mem_image.mp hx

lemma Label.atBit (l : Label f V) (a : ℕ) (i : Fin 7) :
    f i ∈ sel f a ↔ bit a i.val = 1 := by
  simp [sel,l.inj.eq_iff]

lemma Label.sub (l : Label f V) (a : ℕ) : sel f a ⊆ V := by
  rw [← l.onto]
  exact image_mono f (filter_subset _ _)

lemma Label.equal (l : Label f V) (s : S ⊆ V) (t : T ⊆ V)
    (h : ∀ i, f i ∈ S ↔ f i ∈ T) : S = T := by
  ext x
  by_cases hx : x ∈ V
  · obtain ⟨i,rfl⟩ := l.each hx
    exact h i
  exact iff_of_false (fun u => hx (s u)) (fun u => hx (t u))

lemma Label.cover (l : Label f V) (sub : T ⊆ V) : ∃ a < 128, sel f a = T := by
  let z := fun a : Fin 128 => sel f a.val
  have inj : Function.Injective z := by
    intro i j h
    apply Fin.ext
    apply bits_eq i.isLt j.isLt
    intro k
    rw [← l.atBit,← l.atBit,show sel f i.val = sel f j.val from h]
  have size : V.card = 7 := by
    rw [← l.onto,card_image_of_injective _ l.inj,card_univ,Fintype.card_fin]
  have e : univ.image z = V.powerset := by
    apply eq_of_subset_of_card_le
    · intro s hs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      exact mem_powerset.mpr (l.sub _)
    rw [card_powerset,size,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    decide
  have m := mem_powerset.mpr sub
  rw [← e] at m
  obtain ⟨i,_,hi⟩ := mem_image.mp m
  exact ⟨i.val,i.isLt,hi⟩

lemma Label.empty (_l : Label f V) : sel f 0 = ∅ := by
  simp [sel,bit_one]

lemma Label.full (l : Label f V) : sel f 127 = V := by
  apply l.equal (l.sub _) (Subset.refl _)
  intro i
  have : ∀ j : Fin 7, bit 127 j.val = 1 := by decide +kernel
  simp [l.atBit,this,l.mem]

lemma Label.uni (l : Label f V) (a b : ℕ) : sel f (a ||| b) = sel f a ∪ sel f b := by
  apply l.equal (l.sub _) (union_subset (l.sub _) (l.sub _))
  intro i
  simp only [mem_union,l.atBit,bit_one,Nat.testBit_or,Bool.or_eq_true]

lemma Label.inter (l : Label f V) (a b : ℕ) : sel f (a &&& b) = sel f a ∩ sel f b := by
  apply l.equal (l.sub _) (Subset.trans inter_subset_left (l.sub a))
  intro i
  simp only [mem_inter,l.atBit,bit_one,Nat.testBit_and,Bool.and_eq_true]

lemma Label.comp (l : Label f V) (ha : a < 128) : sel f (127-a) = V \ sel f a := by
  apply l.equal (l.sub _) sdiff_subset
  intro i
  simp [l.atBit,l.mem,off_bit ha]

lemma Label.diff (l : Label f V) (a : ℕ) (hb : b < 128) :
    sel f (a &&& (127-b)) = sel f a \ sel f b := by
  apply l.equal (l.sub _) (Subset.trans sdiff_subset (l.sub a))
  intro i
  rw [l.inter]
  simp [l.atBit,off_bit hb]

lemma Label.isZero (l : Label f V) (ha : a < 128) :
    a = 0 ↔ sel f a = ∅ := by
  constructor
  · rintro rfl; exact l.empty
  intro h
  apply bits_eq ha (by decide : 0 < 128)
  intro i
  rw [← l.atBit,← l.atBit,h,l.empty]

end Seven

namespace Seven

variable {f : Fin 7 → Fin 23} {G : Diagram}

lemma dot_sum (a : ℕ) (w : ℕ → ℕ) :
    dot a w = ∑ i : Fin 7, bit a i.val * w i.val := by
  rw [show (univ : Finset (Fin 7)) = {0,1,2,3,4,5,6} by decide +kernel]
  simp [dot,add_assoc]

lemma Label.sum (l : Label f V) (a : ℕ) (w : Fin 23 → ℕ) (z : ℕ → ℕ)
    (h : ∀ i, w (f i) = z i.val) : dot a z = ∑ x ∈ sel f a, w x := by
  rw [dot_sum,sel,sum_image (l.inj.injOn),sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [h i]
  split
  next b => rw [b,one_mul]
  next b =>
    have := bit_low a i.val
    rw [show bit a i.val = 0 by omega,zero_mul]

lemma Label.count (l : Label f V) (a : ℕ) : pop a = (sel f a).card := by
  simpa [dot,pop] using l.sum a (fun _ => 1) (fun _ => 1) fun _ => rfl

lemma sevenOr_bit (z : ℕ → ℕ) (i : ℕ) :
    bit (sevenOr z) i = 1 ↔ ∃ j : Fin 7, bit (z j.val) i = 1 := by
  rw [bit_one]
  simp only [sevenOr,Nat.testBit_or,Bool.or_eq_true,bit_one]
  simp [Fin.exists_fin_succ,or_assoc]

lemma Diagram.row_lt (G : Diagram) (i : ℕ) : G.row i < 128 :=
  lt_of_le_of_lt Nat.and_le_right (by decide : 127 < 128)

lemma Diagram.around_lt (G : Diagram) (s : ℕ) : G.around s < 128 := by
  have h (i : ℕ) : bit s i * G.row i < 128 := by
    apply lt_of_le_of_lt _ (G.row_lt i)
    simpa only [one_mul] using Nat.mul_le_mul_right (G.row i) (bit_low s i)
  exact maskOr (maskOr (maskOr (maskOr (maskOr (maskOr (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)) (h 6)

structure Draw (F : SimpleGraph (Fin 23)) (f : Fin 7 → Fin 23) (V : Finset (Fin 23))
    (G : Diagram) : Prop extends Label f V where
  adj : ∀ i j, F.Adj (f i) (f j) ↔ bit (G.row i.val) j.val = 1

lemma Draw.nb (l : Draw F f V G) (i : Fin 7) :
    sel f (G.row i.val) = traceOn F (f i) V := by
  apply l.equal (l.sub _) inter_subset_right
  intro j
  simp only [l.atBit, mem_trace,l.mem,and_true,l.adj]

lemma Draw.rel (l : Draw F f V G) (i : Fin 7) (a : ℕ) :
    pop (G.row i.val &&& a) = hits F (f i) (sel f a) := by
  rw [l.count,l.inter,l.nb]
  congr 1
  ext x
  simp only [mem_inter,mem_neighborFinset]
  have h : x ∈ sel f a → x ∈ V := fun t => l.sub a t
  tauto

omit [DecidableRel F.Adj] in
lemma Draw.near (l : Draw F f V G) (x : Fin 23) (a : ℕ) :
    x ∈ sel f (G.around a) ↔ x ∈ V ∧ ∃ y ∈ sel f a, F.Adj x y := by
  by_cases hx : x ∈ V
  · obtain ⟨i,rfl⟩ := l.each hx
    rw [l.atBit,Diagram.around,sevenOr_bit,and_iff_right hx]
    constructor
    · rintro ⟨j,h⟩
      by_cases q : bit a j.val = 1
      · rw [q,one_mul] at h
        exact ⟨f j,(l.atBit a j).mpr q,((l.adj j i).mpr h).symm⟩
      have := bit_low a j.val
      simp only [show bit a j.val = 0 by omega,zero_mul,bit_one,Nat.zero_testBit] at h
      contradiction
    rintro ⟨y,hy,hi⟩
    obtain ⟨j,rfl⟩ := l.each (l.sub a hy)
    exact ⟨j,by rw [(l.atBit a j).mp hy,one_mul]; exact (l.adj j i).mp hi.symm⟩
  exact iff_of_false (fun h => hx (l.sub _ h)) (fun h => hx h.1)

omit [DecidableRel F.Adj] in
lemma Draw.free (l : Draw F f V G) (a : ℕ) :
    G.free a = true ↔ indep F (sel f a) := by
  rw [Diagram.free,beq_iff_eq,l.isZero (maskAnd (G.around_lt a) a),l.inter,
    ← disjoint_iff_inter_eq_empty,Finset.disjoint_left]
  constructor
  · intro h x hx y hy e
    exact h ((l.near x a).mpr ⟨l.sub a hx,y,hy,e⟩) hx
  intro h x hx hy
  obtain ⟨_,i,hi,t⟩ := (l.near x a).mp hx
  exact h x hy i hi t

lemma Draw.far (l : Draw F f V G) (ha : a < 128) :
    x ∈ sel f (G.far a) ↔ x ∈ V ∧ x ∉ sel f a ∧ hits F x (sel f a) = 0 := by
  rw [Diagram.far,l.comp (maskOr ha (G.around_lt a)),l.uni,mem_sdiff,mem_union,
    l.near,zero_iff]
  push Not
  tauto

end Seven

namespace Seven

variable {f : Fin 7 → Fin 23} {G : Diagram}

def pack (b : ℕ) (z : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => z 0 + b * pack b (fun i => z (i+1)) n

lemma pack_digit (positive : 0 < b) (z : ℕ → ℕ) (h : ∀ i < n, z i < b)
    (lt : m < n) : pack b z n / b^m % b = z m := by
  induction n generalizing z m with
  | zero => omega
  | succ n ih =>
    rw [pack]
    have w := h 0 (by omega)
    cases m with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt w]
    | succ k =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ positive,
        Nat.div_eq_of_lt w,zero_add]
      exact ih (fun i => z (i+1)) (fun i hi => h _ (by omega)) (by omega)

lemma pack_lt (z : ℕ → ℕ) (h : ∀ i < n, z i < b) :
    pack b z n < b^n := by
  induction n generalizing z with
  | zero => simp [pack]
  | succ n ih =>
    have t := ih (fun i => z (i+1)) (fun i hi => h _ (by omega))
    have s := Nat.mul_le_mul_left b t
    rw [Nat.mul_succ] at s
    rw [pack,pow_succ']
    have := h 0 (by omega)
    omega

lemma pack_mono {y z : ℕ → ℕ} (h : ∀ i < n, y i ≤ z i) :
    pack b y n ≤ pack b z n := by
  induction n generalizing y z with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pack,pack]
    exact Nat.add_le_add (h 0 (by omega)) (Nat.mul_le_mul_left _
      (ih (y := fun i => y (i+1)) (z := fun i => z (i+1)) (fun i hi => h _ (by omega))))

lemma bit_pack (z : ℕ → ℕ) (h : ∀ i < n, z i ≤ 1) (lt : m < n) :
    bit (pack 2 z n) m = z m := by
  rw [bit,Nat.shiftRight_eq_div_pow,Nat.and_one_is_mod]
  exact pack_digit (by decide : 0 < 2) z (fun i hi => Nat.lt_succ_of_le (h i hi)) lt

def ix (i : ℕ) : Fin 7 := ⟨i%7,Nat.mod_lt _ (by decide)⟩

lemma ix_val (i : Fin 7) : ix i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

def perm (r : ℕ) (i : Fin 7) : Fin 7 := ix (triplet r i.val)

def goodPerm (r : ℕ) : Bool := decide (∀ i j, perm r i = perm r j → i = j)

lemma perm_label (l : Label f V) {r : ℕ} (h : goodPerm r = true) :
    Label (f ∘ perm r) V := by
  have a : Function.Injective (perm r) := by
    intro i j
    exact of_decide_eq_true h i j
  refine ⟨l.inj.comp a,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact l.mem _
  rw [card_image_of_injective _ (l.inj.comp a),← l.onto,card_image_of_injective _ l.inj]

def first (i : ℕ) : Fin 7 := ix (triplet 1484906161847627190 i)
def nextEnd (i : ℕ) : Fin 7 := ix (triplet 18366955370058981 i)

def place (i j : Fin 7) := 20 - (max i.val j.val * (max i.val j.val-1)/2 + min i.val j.val)

lemma positions : ∀ i j : Fin 7, i ≠ j → place i j < 21 ∧
    ((first (place i j) = i ∧ nextEnd (place i j) = j) ∨
     (first (place i j) = j ∧ nextEnd (place i j) = i)) := by decide +kernel

def atEdge (w : ℕ) (i j : Fin 7) : ℕ :=
  if i = j then 0 else bit w (place i j)

def hasEdge (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (f : Fin 7 → Fin 23)
    (i j : Fin 7) := if F.Adj (f i) (f j) then 1 else 0

def tagF (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (f : Fin 7 → Fin 23) :=
  pack 2 (fun n => hasEdge F f (first n) (nextEnd n)) 21

lemma tagF_lt (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (f : Fin 7 → Fin 23) :
    tagF F f < 2097152 :=
  pack_lt (n := 21) (b := 2) _ (by intro i hi; unfold hasEdge; split <;> decide)

lemma atEdge_eq (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (f : Fin 7 → Fin 23)
    (i j : Fin 7) : atEdge (tagF F f) i j = hasEdge F f i j := by
  rw [atEdge]
  split
  next eq => simp [hasEdge,eq]
  next ne =>
    obtain ⟨t,a|a⟩ := positions i j ne
    · rw [tagF,bit_pack _ _ t,a.1,a.2]
      intro n _; unfold hasEdge;split <;> decide
    rw [tagF,bit_pack _ _ t,a.1,a.2]
    · simp only [hasEdge,F.adj_comm (f j) (f i)]
    intro n _;unfold hasEdge;split <;> decide

end Seven

namespace Seven

variable {f : Fin 7 → Fin 23} {G : Diagram}

structure Ranked (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (V : Finset (Fin 23))
    (f : Fin 7 → Fin 23) : Prop extends Label f V where
  lead : ∀ t, Label t V → tagF F t ≤ tagF F f

lemma ranking (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (sz : V.card = 7) :
    ∃ f, Ranked F V f := by
  let f := V.orderEmbOfFin sz
  have lab0 : Label f V := by
    refine ⟨f.injective,eq_of_subset_of_card_le ?_ ?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact V.orderEmbOfFin_mem sz i
    rw [card_image_of_injective _ f.injective,card_univ,Fintype.card_fin,sz]
  let all := (univ : Finset (Fin 7 → Fin 23)).filter fun t => Label t V
  have lab (t : Fin 7 → Fin 23) : t ∈ all ↔ Label t V := by simp [all]
  obtain ⟨w,hw,maxw⟩ := exists_max_image all (tagF F) ⟨f,(lab f).mpr lab0⟩
  exact ⟨w,(lab w).mp hw,fun _ h => maxw _ ((lab _).mpr h)⟩

def mappedTag (n r : ℕ) :=
  pack 2 (fun k => atEdge n (perm r (first k)) (perm r (nextEnd k))) 21

lemma low_bit {a t d : ℕ} (dv : a % 2^d = 0) (lo : a ≤ t) (hi : t < a+2^d)
    (j : ℕ) : bit a j ≤ bit t j := by
  by_cases z : bit a j = 1
  · rw [z]
    apply le_of_eq
    symm
    rw [bit_one] at z ⊢
    have e : 2^d * (a / 2^d) = a := by
      have := Nat.mod_add_div a (2^d)
      omega
    have s : 2^d * (a / 2^d) + (t-a) = t := by omega
    have lt : t-a < 2^d := by omega
    rw [← e,Nat.testBit_two_pow_mul,Bool.and_eq_true,decide_eq_true_eq] at z
    rw [← s,Nat.testBit_two_pow_mul_add _ lt,if_neg (not_lt.mpr z.1)]
    exact z.2
  have := bit_low a j
  omega

def Minor (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (f : Fin 7 → Fin 23)
    (n : ℕ) := ∀ i j, atEdge n i j ≤ hasEdge F f i j

lemma minor_interval (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (f : Fin 7 → Fin 23)
    {d : ℕ} (dv : a % 2^d = 0) (lo : a ≤ tagF F f) (hi : tagF F f < a+2^d) :
    Minor F f a := by
  intro i j
  rw [← atEdge_eq]
  by_cases h : i = j
  · simp [atEdge,h]
  rw [atEdge,atEdge,if_neg h,if_neg h]
  exact low_bit dv lo hi _

lemma Ranked.top (l : Ranked F V f) (m : Minor F f a) {r : ℕ}
    (h : goodPerm r = true) : mappedTag a r ≤ tagF F f := by
  apply le_trans _ (l.lead _ (perm_label l.toLabel h))
  unfold mappedTag tagF
  exact pack_mono fun i _ => m _ _

end Seven

namespace Seven

variable {f : Fin 7 → Fin 23} {G : Diagram}

def tri (n r : ℕ) : Bool :=
  let i := perm r 0
  let j := perm r 1
  let k := perm r 2
  atEdge n i j == 1 && atEdge n i k == 1 && atEdge n j k == 1

lemma Minor.adj (h : Minor F f a) {i j : Fin 7} (e : atEdge a i j = 1) :
    F.Adj (f i) (f j) := by
  have t := h i j
  by_contra no
  simp [hasEdge,no,e] at t

lemma Minor.noTri (h : Minor F f a) (tf : F.CliqueFree 3) (y : tri a b = true) : False := by
  simp only [tri,Bool.and_eq_true,beq_iff_eq] at y
  exact common_free tf (h.adj y.1.1) (h.adj y.1.2) (h.adj y.2)

/- Cover the full interval [0,2^21) by aligned binary intervals.
   The possible reasons for stopping at an interval are a surviving
   singleton, a triangle, or a better labelling. -/
def stopAt (tags : List ℕ) (lo span op r : ℕ) : Bool :=
  if op = 0 then span == 1 && tags.contains lo
  else if op = 1 then tri lo r
  else goodPerm r && lo + span ≤ mappedTag lo r

def atlas (tags : List ℕ) (lo : ℕ) : List ℕ → Bool
  | [] => 2097152 ≤ lo
  | code :: more =>
    let span := 2 ^ (code &&& 31)
    lo % span == 0 && stopAt tags lo span ((code >>> 5) &&& 3) (code >>> 7) &&
      atlas tags (lo+span) more

lemma Ranked.stop (l : Ranked F V f) (tf : F.CliqueFree 3)
    (tags : List ℕ) (lo d op r : ℕ) (dv : lo % 2^d = 0)
    (h : stopAt tags lo (2^d) op r = true)
    (low : lo ≤ tagF F f) (hi : tagF F f < lo+2^d) :
    tagF F f ∈ tags := by
  have m := minor_interval F f dv low hi
  unfold stopAt at h
  split at h
  · simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
    rw [show tagF F f = lo by omega]
    exact h.2
  split at h
  · exact (m.noTri tf h).elim
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact False.elim (not_lt.mpr (h.2.trans (l.top m h.1)) hi)

lemma Ranked.covered (l : Ranked F V f) (tf : F.CliqueFree 3)
    {tags data : List ℕ} (valid : atlas tags a data = true) (low : a ≤ tagF F f) :
    tagF F f ∈ tags := by
  induction data generalizing a with
  | nil =>
    rw [atlas,decide_eq_true_eq] at valid
    exact (not_lt.mpr (valid.trans low) (tagF_lt F f)).elim
  | cons code more ih =>
    rw [atlas] at valid
    simp only [Bool.and_eq_true,beq_iff_eq] at valid
    by_cases h : tagF F f < a + 2^(code &&& 31)
    · exact l.stop tf tags _ _ _ _ valid.1.1 valid.1.2 low h
    exact ih valid.2 (le_of_not_gt h)

end Seven

namespace Seven

variable {f : Fin 7 → Fin 23} {G : Diagram}

def Diagram.valid (G : Diagram) : Bool :=
  G.weight 127 == 2*G.edges &&
  decide (∀ i j : Fin 7, atEdge G.tag i j = bit (G.row i.val) j.val) &&
  G.sets.all fun u => decide (pop u ≤ G.alpha)

def Diagram.tops (G : Diagram) := G.sets.filter fun u => G.far u == 0

lemma Diagram.drawing (good : G.valid = true) (lab : Label f V)
    (tag : tagF F f = G.tag) : Draw F f V G := by
  rw [Diagram.valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at good
  refine ⟨lab,fun i j => ?_⟩
  rw [← good.1.2 i j,← tag,atEdge_eq]
  simp [hasEdge]

lemma Draw.weight (l : Draw F f V G) : G.weight 127 = mass F V V := by
  rw [Diagram.weight,l.sum 127 (fun x => hits F x V) _ (by intro i;rw [l.count,l.nb]),l.full]

lemma Draw.edge_count (l : Draw F f Z G) (w : Board F C X Y Z b p K g h) (good : G.valid = true) :
    G.edges = b := by
  rw [Diagram.valid,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,l.weight,w.inside] at good
  omega

omit [DecidableRel F.Adj] in
lemma Draw.member (l : Draw F f V G) (ha : a < 128) (hf : indep F (sel f a)) :
    a ∈ G.sets := List.mem_filter.mpr ⟨List.mem_range.mpr ha,(l.free a).mpr hf⟩

omit [DecidableRel F.Adj] in
lemma Draw.rank (l : Draw F f Z G) (good : G.valid = true) : rankBound F Z G.alpha := by
  intro T sub free
  obtain ⟨u,hu,rfl⟩ := l.cover sub
  rw [Diagram.valid,Bool.and_eq_true] at good
  rw [← l.count]
  exact of_decide_eq_true (List.all_eq_true.mp good.2 u (l.member hu free))

lemma Draw.top (l : Draw F f Z G) (w : Board F C X Y Z b p K g h) (hi : i ∈ C) :
    ∃ a ∈ G.tops, sel f a = traceOn F i Z := by
  obtain ⟨a,ha,e⟩ := l.cover (show traceOn F i Z ⊆ Z from inter_subset_right)
  have fz : indep F (sel f a) := e.symm ▸ trace_ind w.tf i Z
  refine ⟨a,List.mem_filter.mpr ⟨l.member ha fz,?_⟩,e⟩
  have sm : G.far a < 128 := by unfold Diagram.far; omega
  rw [beq_iff_eq,l.isZero sm,eq_empty_iff_forall_notMem]
  intro j hj
  obtain ⟨m,ne,d⟩ := (l.far ha).mp hj
  rw [e] at ne d
  obtain ⟨x,hx,t,r⟩ := (w.column i hi).2 j m fun q => ne (mem_trace.mpr ⟨q.symm,m⟩)
  exact (zero_iff F j _).mp d x (mem_trace.mpr ⟨r,hx⟩) t

end Seven

namespace Seven

def forms := [0,1048576,1081344,1081408,1572864,1574912,1574913,1575040,1638400,
    1638464,1638466,1642496,1642497,1642624,1642626,1642627,1642688,1644544,
    1644545,1671168,1671232,1671234,1703936,1704000,1704002,1712128,1712129,
    1712192,1712193,1712194,1712384,1712386,1712387,1712388,1712448,1712450,
    1712452,1712454,1712640,1712648,1712650,1716224,1716225,1716288,1716352,
    1716353,1716354,1716355,1716356,1716416,1716420,1716736,1716740,1716741,
    1716744,1716745,1716864,1716872,1716873,1716876,1718272,1718273,1718784,
    1718785,1718792,1718793,1719040,1719044,1719045,1719168,1720320,1720321,
    1720832,1720833,1720840,1720841,1720848,1721088,1721089,1721092,1721093,
    1721094,1721095,1721104,1721108,1721112,1721216,1721217,1721218,1721219,
    1721232,1721234,1721240,1721242,1721244,1721280,1721296,1721304,1721308,
    1721310,1721344,1721360,1721368,1721372,1721374,1721375,1721376]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
lemma examined : atlas forms 0
   [0,220939360,195249249,195249250,195249251,195249252,195249253,224150630,220939367,
    220939368,220939369,220939370,224552043,224150636,224150637,224150638,224602223,224552048,
    224552049,224608498,224602227,0,220939360,195249249,195249250,195249251,195249252,
    195249253,224150630,220939367,220939368,220939369,220939370,224552043,224150636,224150637,
    224150638,0,220939360,195249249,195249250,195249251,195249252,195249253,0,
    220939360,215319649,195249250,195249251,195249252,195249253,220939367,220939368,220939369,
    220939370,224552043,224464236,224150637,224150638,224552048,224552049,224608498,0,
    220939360,195249249,195249250,195249251,195249252,195249253,224150630,220939367,220939368,
    220939369,220939370,0,0,195249249,195249250,195249251,195249252,195249253,
    224150630,0,220939360,210285025,210285026,195249251,195249252,195249253,29350,
    220939368,220939369,220939370,224150636,224150637,224150638,224602223,0,220939360,
    195249249,195249250,195249251,195249252,195249253,0,220939360,0,38688,
    195249250,195249251,195249252,195249253,220939367,220939368,220939369,220939370,224551147,
    0,0,195249249,195249250,195249251,195249252,195249253,224143462,0,
    220881120,0,0,220881122,195249251,195249252,195249253,0,220881120,
    224143457,220881122,195249251,195249252,195249253,224143464,220939369,220939370,0,
    0,195249249,195249250,195249251,195249252,195249253,224143462,224551143,224143464,
    220939369,220939370,224551149,224150638,0,220939360,195249249,195249250,195249251,
    195249252,195249253,0,220939360,0,38688,195249250,195249251,195249252,
    195249253,220939367,220939368,220939369,220939370,224464235,224602220,224551149,224150638,
    0,220939360,195249249,195249250,195249251,195249252,195249253,0,220939360,
    0,38688,195249250,195249251,195249252,195249253,220939367,220939368,220939369,
    220939370,224552043,224602220,0,0,195249249,195249250,195249251,195249252,
    195249253,0,0,0,38688,195249250,195249251,195249252,195249253,
    224552039,0,220932192,0,0,0,220932192,195191905,220932195,
    195249252,195249253,0,220932192,0,38688,0,220932192,0,
    38688,220932195,195249252,195249253,220932199,0,220939360,215318753,224552034,
    0,220939360,0,215318752,158541922,215318756,195249253,12966,220939367,
    220939368,220939370,224552043,0,0,195249249,195249250,195249251,195249252,
    195249253,0,214255200,214255201,195249250,195249251,195249252,195249253,0,
    0,0,0,0,30496,195249249,195249251,195249252,195249253,
    0,214255200,214255201,0,30496,214255201,195249251,195249252,195249253,
    224602216,0,215318752,215318753,0,0,215318753,0,0,
    21281,195242082,215318756,195249253,12966,0,215318752,215318753,220882018,
    0,0,21281,0,30496,21281,215318756,195249253,12966,
    215318760,220939370,0,0,195249249,195249250,195249251,195249252,195249253,
    222512742,224552039,224602216,0,0,222512737,224552034,0,0,
    21281,195242082,111583460,195249253,12966,224552039,0,215318752,215318753,
    0,0,29473,224602211,215318756,195249253,12966,0,220939360,
    210285025,224552034,224602211,215318756,195249253,12966,220939370,0,0,
    195249249,195249250,195249251,195249252,195249253,224150630,224552039,224602216,0,
    0,224150625,224552034,0,0,224150625,195242082,0,14112,
    195249249,195249250,195249251,195249253,224150630,224552039,0,0,224150625,
    0,0,0,0,224602211,0,14112,224150625,0,
    14112,195191905,0,14112,195249249,195249250,195249253,224150630,0,
    0,0,0,224552034,224602211,0,14112,0,14112,
    224552034,0,14112,0,14112,0,14112,195249249,195249253,
    0,203638496,224150625,224552034,224602211,0,14112,224150625,224552034,
    0,14112,224150625,0,14112,0,14112,195249253,0,
    220939360,224150625,224552034,224602211,0,220939360,224150625,224552034,0,
    220939360,224150625,0,220939360,0,0,0,5920,4897,
    3874,2851,1828,4774,3751,2728,1705,3627,2604,
    1581,2479,1456,1330] = true := by decide +kernel

end Seven

namespace Seven

variable {f : Fin 7 → Fin 23} {G : Diagram}

structure Quartet where
  x : ℕ
  y : ℕ
  z : ℕ
  u : ℕ

def quartets (G : Diagram) :=
  G.tops.flatMap fun i => G.tops.flatMap fun j =>
    if i ≤ j then G.tops.flatMap fun k =>
      if j ≤ k then (G.tops.filter fun v => decide (k ≤ v)).map (fun v => Quartet.mk i j k v)
      else []
    else []

def Tracks (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (f : Fin 7 → Fin 23)
    (C Z : Finset (Fin 23)) (T : Quartet) :=
  ∀ r : Finset (Fin 23) → ℕ, r (sel f T.x) + r (sel f T.y) + r (sel f T.z) + r (sel f T.u) =
    ∑ i ∈ C, r (traceOn F i Z)

lemma initialFour {xs : List ℕ} (a : xs.length = 4) : ∃ i j k v, xs = [i,j,k,v] := by
  match xs with
  | [] => contradiction
  | [_] => simp at a
  | [_,_] => simp at a
  | [_,_,_] => simp at a
  | [i,j,k,v] => exact ⟨i,j,k,v,rfl⟩
  | _::_::_::_::_::_ => simp at a

lemma Draw.find_four (l : Draw F f Z G) (w : Board F C X Y Z b p K g h) :
    ∃ t ∈ quartets G, Tracks F f C Z t := by
  choose! m hm hb using fun i hi => l.top w (i := i) hi
  let ns := C.toList.map m
  have su : Shows C m (ns.insertionSort (· ≤ ·)) := List.perm_insertionSort _ _
  have so : (ns.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_insertionSort _ _
  obtain ⟨i,j,k,v,r⟩ := initialFour (su.size.trans w.nc)
  rw [r] at su so
  have mem : ∀ a ∈ [i,j,k,v], a ∈ G.tops := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := su.mem.mp ha
    exact hm z hz
  obtain ⟨mi,mj,mk,mv⟩ : i ∈ G.tops ∧ j ∈ G.tops ∧ k ∈ G.tops ∧ v ∈ G.tops :=
    ⟨mem i (by simp),mem j (by simp),mem k (by simp),mem v (by simp)⟩
  rw [List.pairwise_cons,List.pairwise_cons,List.pairwise_cons] at so
  have ij := so.1 j (by simp)
  have jk := so.2.1 k (by simp)
  have kv := so.2.2.1 v (by simp)
  refine ⟨⟨i,j,k,v⟩,List.mem_flatMap.mpr ⟨i,mi,List.mem_flatMap.mpr ⟨j,mj,?_⟩⟩,?_⟩
  · rw [if_pos ij]
    refine List.mem_flatMap.mpr ⟨k,mk,?_⟩
    rw [if_pos jk]
    exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨mv,decide_eq_true kv⟩,rfl⟩
  intro r'
  have e := su.total fun a => r' (sel f a)
  simp only [tally_cons,tally_nil,add_zero,← add_assoc] at e
  exact e.trans (sum_congr rfl fun x hx => congrArg r' (hb x hx))

end Seven

namespace Seven

variable {f : Fin 7 → Fin 23} {G : Diagram} {D₀ : Quartet}

def Quartet.weight (D : Quartet) := pop D.x + pop D.y + pop D.z + pop D.u
def Quartet.atRow (D : Quartet) (i : ℕ) := bit D.x i + bit D.y i + bit D.z i + bit D.u i
def Quartet.base (D : Quartet) (G : Diagram) (i : ℕ) : Base := ⟨pop (G.row i),D.atRow i⟩
def impact (j u : ℕ) := 2 * pop (j &&& u) - pop j
def Quartet.credit (D : Quartet) (u : ℕ) := impact D.x u + impact D.y u + impact D.z u + impact D.u u

lemma Tracks.weight (q : Tracks F f C Z D₀) (l : Draw F f Z G) :
    D₀.weight = mass F Z C := by
  rw [Quartet.weight,l.count,l.count,l.count,l.count,q card,sym_mass F Z C]

lemma Tracks.atRow (q : Tracks F f C Z D₀) (l : Draw F f Z G) (i : Fin 7) :
    D₀.atRow i.val = hits F (f i) C := by
  let v (S : Finset (Fin 23)) := if f i ∈ S then 1 else 0
  have t (r : ℕ) : v (sel f r) = bit r i.val := by
    unfold v
    split
    · next a => exact ((l.atBit _ _).mp a).symm
    next a =>
      have := mt (l.atBit _ _).mpr a
      have := bit_low r i.val
      omega
  rw [Quartet.atRow,← t,← t,← t,← t,q v]
  have e : (∑ x ∈ C, v (traceOn F x Z)) =
      ∑ x ∈ C, if F.Adj (f i) x then 1 else 0 := by
    refine sum_congr rfl fun x _ => ?_
    simp only [v,mem_trace,l.mem,and_true,F.adj_comm x (f i)]
  rw [e,sum_top]
  apply congrArg card
  ext x
  simp [and_comm]

lemma Tracks.base (q : Tracks F f C Z D₀) (l : Draw F f Z G) (i : Fin 7) :
    D₀.base G i.val = stamp F C Z (f i) := by
  rw [Quartet.base,l.count,l.nb,q.atRow l]

lemma Tracks.credit (q : Tracks F f C Z D₀) (l : Draw F f Z G) (u : ℕ) :
    D₀.credit u = ∑ x ∈ C, (2 * hits F x (sel f u) - hits F x Z) := by
  let v (S : Finset (Fin 23)) := 2 * (S ∩ sel f u).card - S.card
  have t (j : ℕ) : impact j u = v (sel f j) := by
    rw [impact,l.count,l.count,l.inter]
  rw [Quartet.credit,t,t,t,t,q v]
  apply sum_congr rfl
  intro x _
  have sub := l.sub u
  unfold v traceOn
  rw [inter_assoc,show Z ∩ sel f u = sel f u from inf_eq_right.mpr sub]

end Seven

namespace Seven

variable {f : Fin 7 → Fin 23} {G : Diagram} {D₀ : Quartet}

def Quartet.demand (D : Quartet) (G : Diagram) (u : ℕ) :=
  2 * (G.weight u + D.credit u - dot u D.atRow)

def Quartet.required (D : Quartet) (G : Diagram) :=
  largest G.tops (D.demand G)

def Quartet.minimum (D : Quartet) (G : Diagram) := dot 127 fun i => lowest (D.base G i)

def Quartet.ceiling (D : Quartet) (G : Diagram) :=
  largest G.sets fun u => dot u fun i => if eligible (D.base G i) then 1 else 0

lemma Tracks.demand (q : Tracks F f C Z D₀) (l : Draw F f Z G)
    (w : Board F C X Y Z b p K g h) {u' : ℕ} (d : u' ∈ G.sets) :
    D₀.demand G u' ≤ g+h := by
  let I := sel f u'
  have sub : I ⊆ Z := l.sub _
  have free : indep F I := (l.free _).mp (List.mem_filter.mp d).2
  have x := w.left.move _ sub
  have y := w.right.move _ sub
  rw [mass_zero _ free,w.reduce_row sub,mass_join' _ _ w.right.sep] at x
  rw [mass_zero _ free,w.reduce_row sub,mass_join' _ _ w.left.sep] at y
  have a : G.weight u' = mass F I Z :=
    l.sum _ (fun j => hits F j Z) _ (by intro i;rw [l.count,l.nb])
  have z : dot u' D₀.atRow = mass F I C := l.sum _ (fun j => hits F j C) _
    (fun i => (q.atRow l i).symm)
  rw [Quartet.demand,a,z,q.credit l]
  change 2 * (mass F I Z + (∑ j ∈ C, (2 * hits F j I - hits F j Z)) - mass F I C) ≤ g+h
  omega

lemma Tracks.required (q : Tracks F f C Z D₀) (l : Draw F f Z G)
    (w : Board F C X Y Z b p K g h) :
    D₀.required G ≤ g+h := largest_top fun _ hu => q.demand l w (List.mem_filter.mp hu).1

lemma Tracks.ceiling (q : Tracks F f C Z D₀) (l : Draw F f Z G)
    (w : Board F C X Y Z b p K g h) :
    (Z.filter fun i => F.degree i = 9).card ≤ D₀.ceiling G := by
  obtain ⟨u,hu,eq⟩ := l.cover (show (Z.filter fun i => F.degree i = 9) ⊆ Z from filter_subset _ _)
  have fz : indep F (sel f u) := eq.symm ▸ w.high
  apply le_trans _ (below_largest _ (l.member hu fz))
  rw [l.sum u (fun j => if eligible (stamp F C Z j) then 1 else 0) _ (by intro i;rw [q.base l]),
    eq,sum_top]
  apply card_le_card
  intro i hi
  obtain ⟨z,d⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨z,d⟩,?_⟩
  have := w.left.high i z d
  have := w.right.high i z d
  have := w.row i z
  change decide (4 ≤ hits F i Z + hits F i C ∧ hits F i Z ≤ hits F i C + 1) = true
  rw [decide_eq_true_eq]
  omega

lemma Tracks.minimum (q : Tracks F f C Z D₀) (l : Draw F f Z G)
    (w : Board F C X Y Z b p K g h) :
    7 + D₀.minimum G ≤ deficit F Z + D₀.ceiling G := by
  have point (i) (hi : i ∈ Z) : (9 - F.degree i) + (if F.degree i = 9 then 1 else 0) =
      1 + (8 - F.degree i) := by
    have := w.deg i
    split <;> omega
  have e := sum_congr (s₁ := Z) rfl point
  rw [sum_add_distrib,sum_top,sum_add_distrib,sum_const,smul_eq_mul,w.nz] at e
  change deficit F Z + _ = 7 * 1 + loss F Z at e
  have d := q.ceiling l w
  have t : D₀.minimum G ≤ loss F Z := by
    rw [Quartet.minimum,l.sum 127 (fun j => lowest (stamp F C Z j)) _ (by intro i;rw [q.base l]),l.full]
    apply sum_le_sum
    intro i hi
    have := w.row i hi
    change 3 - (hits F i Z + hits F i C) ≤ 8 - F.degree i
    omega
  omega

end Seven

namespace Seven

variable {f : Fin 7 → Fin 23} {G : Diagram} {D₀ : Quartet}

/- The nonnegative variable e is the sum of 9-d over Z.  In
   particular a row of degree nine has cost zero. -/
structure Limits where
  s : ℕ
  p : ℕ
  k : ℕ
  total : ℕ
  top : ℕ

def limits (b s j e : ℕ) : Limits :=
  let k := upperK b e
  ⟨s,upperP b e,k,j,min j (min (k-1) (b+5*s-16))⟩

def tollAt (s x y : ℕ) := x*(2+y-s)

def Limits.keep (v : Limits) (r : Row) :=
  decide (r.d = 9 → r.zdeg + max r.x r.y ≤ 5) &&
  decide (r.px ≤ v.top) && decide (2*r.py ≤ v.total) && decide (r.px+r.py ≤ v.total) &&
  decide (r.x*r.y ≤ v.p) && decide (2*r.tx ≤ v.k) && decide (2*r.ty ≤ v.k) &&
  decide (tollAt (min v.s (7-r.zdeg)) r.x r.y + (v.total+1)/2 + 1 ≤ v.k) &&
  decide (tollAt (min v.s (7-r.zdeg)) r.y r.x + v.total + 1 ≤ v.k + v.top) &&
  decide (tollAt (min v.s (7-r.zdeg)) r.x r.y + tollAt (min v.s (7-r.zdeg)) r.y r.x + v.total + 2 ≤ 2*v.k)

def Limits.level (v : Limits) (r : Base) (t : ℕ) : List Row :=
  let m := 9 - (t + r.l + r.a)
  if t+r.l+r.a ≤ 9 ∧ m ≤ 5 then
    ((List.range (m+1)).map fun x => Row.mk r x (m-x)).filter v.keep
  else []

lemma exposure (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s) (i : Fin 23) :
    tollAt s (hits F i X) (hits F i Y) + g + 1 ≤ K := by
  apply le_trans _ (w.losses rank i)
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (min_le_left _ _) _)

abbrev forecast (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (Z : Finset (Fin 23)) (b s g h : ℕ) :=
  limits b s (g+h) (deficit F Z)

lemma ordered (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s) :
    g ≤ (forecast F Z b s g h).top := by
  have := (w.capacity rank).2
  have := w.left.base.trans w.caps.1
  simp only [forecast,limits]
  omega

lemma keep_row (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s) (ord : h ≤ g)
    (hi : i ∈ Z) : (forecast F Z b s g h).keep (entry F C X Y Z i) = true := by
  let v := forecast F Z b s g h
  have l : K ≤ v.k := w.caps.1
  have f : v.total = g+h := rfl
  have z : g ≤ v.top := ordered w rank
  have a := (List.mem_filter.mp (w.is_choice rank hi w.caps.1 w.caps.2.1 (Nat.sub_le 8 _))).2
  change v.keep (entry F C X Y Z i) = true
  simp only [admissible,Limits.keep,Bool.and_eq_true,decide_eq_true_eq] at a ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,high⟩,px⟩,py⟩,prod⟩,tx⟩,ty⟩,_⟩,_⟩ := a
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨high,px.trans z⟩,by omega⟩,by omega⟩,prod⟩,tx⟩,ty⟩,?_⟩,?_⟩,?_⟩
  all_goals
    have := w.losses rank i
    have := w.rev.losses rank i
    have eq : v.s = s := rfl
    simp only [eq,tollAt,Row.zdeg]
    omega

lemma level_mem (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s) (ord : h ≤ g)
    (hi : i ∈ Z) : entry F C X Y Z i ∈
    (forecast F Z b s g h).level (stamp F C Z i) (9 - F.degree i) := by
  let r := stamp F C Z i
  have u : r.l + r.a + hits F i X + hits F i Y = F.degree i := (w.row i hi).1
  have := (w.deg i).2
  have := (w.row i hi).2
  have p : 9-F.degree i + r.l + r.a ≤ 9 := by omega
  have m : 9-(9-F.degree i + r.l + r.a) = hits F i X + hits F i Y := by omega
  rw [Limits.level]
  dsimp only
  rw [m,if_pos ⟨p,by omega⟩,List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨hits F i X,List.mem_range.mpr (by omega),?_⟩,keep_row w rank ord hi⟩
  rw [Nat.add_sub_cancel_left]

end Seven

namespace Seven

variable {f : Fin 7 → Fin 23} {G : Diagram} {D₀ : Quartet}

def points : List (Fin 7) := [0,1,2,3,4,5,6]

lemma Label.names (l : Label f V) : Shows V id (points.map f) := by
  have n : points.Nodup := by decide +kernel
  have a : ∀ i, i ∈ points := by decide +kernel
  rw [Shows,List.map_id]
  apply (List.perm_ext_iff_of_nodup (n.map l.inj) (nodup_toList V)).mpr
  intro i
  rw [mem_toList,List.mem_map]
  exact ⟨fun ⟨u,_,e⟩ => e ▸ l.mem u,fun hi => by
    obtain ⟨u,rfl⟩ := l.each hi
    exact ⟨u,a u,rfl⟩⟩

lemma monojoin {x y : Row} (a : n ≤ 7) (test : joins n m t x y = true) :
    joins 7 m t x y = true := by
  simp only [joins,Bool.and_eq_true] at test ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d,l⟩,r⟩,u⟩,v⟩,x₁⟩,x₂⟩,x₃⟩,x₄⟩,x₅⟩,x₆⟩ := test
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,l⟩,r⟩,u⟩,v⟩,x₁⟩,x₂⟩,x₃⟩,x₄⟩,x₅⟩,x₆⟩
  simp only [nearEdge,stepEdge,Bool.and_eq_true,decide_eq_true_eq] at d ⊢
  exact ⟨⟨⟨d.1.1.1,d.1.1.2.trans a⟩,d.1.2⟩,d.2⟩

end Seven

namespace Seven

/- The score of a vertex is the deficit 9-d. We first charge each
   vertex a fixed minimum. A matching can force extra payments. -/

def serialKey (r : Base) := 5 * r.l + r.a

def raw (n : ℕ) : Base := ⟨n / 5,n % 5⟩

def due (r : Base) := max (4 - (r.l + r.a)) (if r.a + 1 < r.l then 1 else 0)

def lookup (width key : ℕ) : List ℕ → ℕ
  | [] => 0
  | n :: ns => if n / width = key then n % width else lookup width key ns

structure Card where
  code : ℕ
  fees : List ℕ
  pairs : List ℕ

def getCard (z : ℕ) : List Card → Card
  | [] => ⟨z,[],[]⟩
  | r :: rs => if r.code = z then r else getCard z rs

def Card.fee (c : Card) (r : Base) := max (due r) (lookup 8 (serialKey r) c.fees)

def Card.tip (c : Card) (x y : ℕ) := lookup 2097152 (35*x+y) c.pairs

def added (code t : ℕ) := max (triplet code 0 - t) (triplet code (t+1))

def feeCheck (v : Limits) (z : ℕ) :=
  let r := raw (z / 8)
  (List.range (z%8)).all fun t => decide (t < due r) || (v.level r t).isEmpty

def freePair (v : Limits) (xs ys : List Row) :=
  xs.all fun x => ys.all fun y => !(joins 7 v.k v.p x y)

def pairCheck (v : Limits) (c : Card) (z : ℕ) :=
  let w := z / 2097152
  let code := z % 2097152
  let r := raw (w/35)
  let s := raw (w%35)
  (List.range 7).all fun i =>
    (List.range (added code i)).all fun j =>
       freePair v (v.level r (c.fee r+i)) (v.level s (c.fee s+j))

def cardCheck (b s : ℕ) (c : Card) :=
  let e := c.code % 13
  let v := limits b s (31 - c.code/13 - e) e
  c.fees.all (feeCheck v) && c.pairs.all (pairCheck v c)

def planCheck (b s : ℕ) (cs : List Card) :=
  cs.all (cardCheck b s)

end Seven

namespace Seven

abbrev Pairing := List (ℕ × ℕ)

def supports (G : Diagram) (ls : Pairing) :=
  let vs := ls.flatMap fun ij => [ij.1,ij.2]
  decide vs.Nodup && vs.all (fun i => decide (i < 7)) &&
    ls.all fun ij => bit (G.row ij.1) ij.2 == 1

structure Item where
  position : ℕ
  around : ℕ
  name : ℕ
  amount : ℕ
  cap : ℕ
  number : ℕ
  minimum : ℕ

def itemAt (G : Diagram) (D : Quartet) (c : Card) (i : ℕ) :=
  let r := D.base G i
  let m := c.fee r
  Item.mk i (G.row i) (serialKey r) m (min 6 (9-r.l-r.a)) (r.serial*10+9-m) 0

def bonus (c : Card) (f : ℕ → Item) (ls : Pairing) :=
  tally ls fun ij => triplet (c.tip (f ij.1).name (f ij.2).name) 0

def raiseMin (c : Card) (r : Item) (t : ℕ) (u : Item) :=
  if bit r.around u.position = 1 then
    { u with minimum := max u.minimum (added (c.tip r.name u.name) t) }
  else u

def bill (c : Card) (book : List (List ℕ)) :
    ℕ → List Item → List ℕ → ℕ → Bool
  | 0, _, known, e => decide (e ≠ 0) || book.contains (sortIds known)
  | _+1, [], _, _ => false
  | n+1, r :: zs, known, e =>
    let last := min (r.cap - r.amount) (e - tally zs Item.minimum)
    let first := if n = 0 then max e r.minimum else r.minimum
    (List.range (last + 1 - first)).all fun i =>
      let t := first+i
      let now := zs.map (raiseMin c r t)
      decide (e-t < tally now Item.minimum) ||
        bill c book n now (known ++ [r.number-t]) (e-t)

def rowsCost (G : Diagram) (D : Quartet) (cs : List Card) (ps : List Pairing)
    (book : List (List ℕ)) (e : ℕ) :=
  let c := getCard (D.weight*13+e) cs
  let f := itemAt G D c
  let xs := points.map (fun i => f i.val)
  let m := tally xs Item.amount
  decide (e < m) || ps.any (fun p => decide (e-m < bonus c f p)) ||
    bill c book 7 xs [] (e-m)

def quick (G : Diagram) (D : Quartet) (cs : List Card) (ps : List Pairing)
    (book : List (List ℕ)) (e : ℕ) :=
  let v := limits G.edges G.alpha (31-D.weight-e) e
  decide (D.weight+e > 31) || decide (D.weight < 7+e) ||
  decide (18 < G.edges+e) || decide (v.k < 1) || decide (v.total < D.required G) ||
  decide (2*v.top < v.total) || decide (e+D.ceiling G < 7+D.minimum G) ||
  rowsCost G D cs ps book e

def checkPart (G : Diagram) (cs : List Card) (ps : List Pairing)
    (book : List (List ℕ)) (ds : List Quartet) :=
  ds.all fun D => (List.range 13).all (quick G D cs ps book)

end Seven

namespace Seven

lemma lookup_spec (width key : ℕ) {ls : List ℕ} (P : ℕ → Prop) (zero : P 0)
    (test : ∀ z ∈ ls, z / width = key → P (z % width)) :
    P (lookup width key ls) := by
  induction ls with
  | nil => exact zero
  | cons z zs ih =>
    rw [lookup]
    split
    next t => exact test z List.mem_cons_self t
    exact ih fun n h => test n (List.mem_cons_of_mem _ h)

lemma card_valid (key : ℕ) {cs : List Card} (ok : planCheck b s cs = true) :
    (getCard key cs).code = key ∧ cardCheck b s (getCard key cs) = true := by
  rw [planCheck,List.all_eq_true] at ok
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    rw [getCard]
    split
    next t => exact ⟨t,ok c List.mem_cons_self⟩
    exact ih fun z hz => ok z (List.mem_cons_of_mem _ hz)

lemma raw_serial {r : Base} (le : r.a ≤ 4) : raw (serialKey r) = r := by
  cases r
  simp only [raw,serialKey,Base.mk.injEq] at *
  omega

lemma fee_le {c : Card} {v : Limits} {r : Base} {x : Row}
    (ok : c.fees.all (feeCheck v) = true) (le : r.a ≤ 4) (lo : due r ≤ t)
    (mem : x ∈ v.level r t) : c.fee r ≤ t := by
  apply max_le lo
  apply lookup_spec 8 (serialKey r) (P := fun i => i ≤ t) (Nat.zero_le _)
  intro z hz h
  by_contra! gt
  have a := List.all_eq_true.mp ok _ hz
  simp only [feeCheck,h,raw_serial le,List.all_eq_true] at a
  have b := a t (List.mem_range.mpr gt)
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.isEmpty_iff] at b
  rw [b.resolve_left (not_lt.mpr lo)] at mem
  exact List.not_mem_nil mem

lemma tip_le {c : Card} {v : Limits} {r s : Base} {x y : Row} {i j : ℕ}
    (ok : c.pairs.all (pairCheck v c) = true)
    (lr : r.a ≤ 4) (ls : s.a ≤ 4) (sl : s.l ≤ 6) (hi : i ≤ 6)
    (u : x ∈ v.level r (c.fee r+i)) (w : y ∈ v.level s (c.fee s+j))
    (near : joins 7 v.k v.p x y = true) :
    added (c.tip (serialKey r) (serialKey s)) i ≤ j := by
  have sr : serialKey s < 35 := by unfold serialKey; omega
  apply lookup_spec 2097152 (35*serialKey r + serialKey s) (P := fun k => added k i ≤ j)
  · simp [added,triplet]
  intro z hz h
  by_contra! gt
  have t := List.all_eq_true.mp ok _ hz
  have a : z/2097152/35 = serialKey r := by omega
  have b : z/2097152%35 = serialKey s := by omega
  simp only [pairCheck,a,b,raw_serial lr,raw_serial ls,List.all_eq_true] at t
  have m := t i (List.mem_range.mpr (Nat.lt_succ_of_le hi)) j (List.mem_range.mpr gt)
  rw [freePair,List.all_eq_true] at m
  have l := List.all_eq_true.mp (m x u) y w
  simp [near] at l

lemma add_base (t x : ℕ) : triplet x 0 ≤ t + added x t := by
  unfold added
  omega

end Seven

namespace Seven

lemma sub_total {α : Type} {xs ys : List α} (d : xs.Nodup) (a : xs ⊆ ys) (p : α → ℕ) :
    tally xs p ≤ tally ys p := by
  obtain ⟨ls,pm,sl⟩ := d.subperm a
  unfold tally
  rw [← (pm.map p).sum_eq]
  exact (sl.map p).sum_le_sum fun _ _ => Nat.zero_le _

lemma pairs_total {c : Card} {f : ℕ → Item} {d : ℕ → ℕ} {ls : Pairing}
    (h : ∀ a ∈ ls, triplet (c.tip (f a.1).name (f a.2).name) 0 ≤ d a.1 + d a.2) :
    bonus c f ls ≤ tally (ls.flatMap fun ij => [ij.1,ij.2]) d := by
  induction ls with
  | nil => exact le_rfl
  | cons a ls ih =>
    have t := ih fun _ hi => h _ (List.mem_cons_of_mem _ hi)
    have u := h a List.mem_cons_self
    rw [bonus,tally_cons,List.flatMap_cons]
    simp only [List.cons_append,List.nil_append,tally_cons,← add_assoc]
    exact Nat.add_le_add u t

lemma bonus_le {c : Card} {G : Diagram} {f : ℕ → Item} {d : ℕ → ℕ} {ls : Pairing}
    (ok : supports G ls = true)
    (bound : ∀ i < 7, ∀ j < 7, bit (G.row i) j = 1 →
      added (c.tip (f i).name (f j).name) (d i) ≤ d j) :
    bonus c f ls ≤ tally (points.map Fin.val) d := by
  let vs := ls.flatMap fun ij => [ij.1,ij.2]
  simp only [supports,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at ok
  have sub : vs ⊆ points.map Fin.val := by
    intro i hi
    have mem : ∀ i : Fin 7, i ∈ points := by decide +kernel
    exact List.mem_map.mpr ⟨⟨i,ok.1.2 i hi⟩,mem _,rfl⟩
  apply le_trans _ (sub_total ok.1.1 sub d)
  apply pairs_total
  intro a ha
  have l : a.1 ∈ vs := List.mem_flatMap.mpr ⟨a,ha,by simp⟩
  have r : a.2 ∈ vs := List.mem_flatMap.mpr ⟨a,ha,by simp⟩
  exact (add_base _ _).trans (Nat.add_le_add_left
    (bound _ (ok.1.2 _ l) _ (ok.1.2 _ r) (ok.2 a ha)) _)

end Seven

namespace Seven

def residue (d : ℕ → ℕ) (u : Item) := d u.position
def finishId (d : ℕ → ℕ) (u : Item) := u.number - residue d u

structure Promises (c : Card) (d : ℕ → ℕ) (xs : List Item) : Prop where
  low : ∀ i ∈ xs, i.minimum ≤ residue d i
  high : ∀ i ∈ xs, i.amount + residue d i ≤ i.cap
  link : ∀ i ∈ xs, ∀ j ∈ xs, bit i.around j.position = 1 →
    added (c.tip i.name j.name) (residue d i) ≤ residue d j

variable {c : Card} {d : ℕ → ℕ} {u : Item} {xs : List Item}

lemma Promises.total (p : Promises c d xs) :
    tally xs Item.minimum ≤ tally xs (residue d) := by
  induction xs with
  | nil => exact le_rfl
  | cons r ys ih =>
    rw [tally_cons,tally_cons]
    refine Nat.add_le_add (p.low r List.mem_cons_self) (ih ?_)
    exact ⟨fun _ h => p.low _ (List.mem_cons_of_mem _ h),
      fun _ h => p.high _ (List.mem_cons_of_mem _ h),
      fun _ h _ a => p.link _ (List.mem_cons_of_mem _ h) _ (List.mem_cons_of_mem _ a)⟩

lemma Promises.advance (p : Promises c d (u :: xs)) :
    Promises c d (xs.map (raiseMin c u (residue d u))) := by
  constructor
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have a := p.low _ (List.mem_cons_of_mem u hi)
    have b := p.link u List.mem_cons_self i (List.mem_cons_of_mem u hi)
    rw [raiseMin]
    split
    next t => exact max_le a (b t)
    exact a
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    rw [raiseMin]
    split <;> exact p.high i (List.mem_cons_of_mem u hi)
  intro j hj k hk
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hk
  have b := p.link _ (List.mem_cons_of_mem u hi) _ (List.mem_cons_of_mem u hl)
  unfold raiseMin
  split <;> split <;> exact b

lemma equal_data (xs : List Item) (c : Card) (d : ℕ → ℕ) (u : Item) :
    let zs := xs.map (raiseMin c u (residue d u))
    tally zs (residue d) = tally xs (residue d) ∧ zs.map (finishId d) = xs.map (finishId d) := by
  simp only [tally,List.map_map]
  constructor
  · apply congrArg List.sum
    refine List.map_congr_left fun i _ => ?_
    rw [Function.comp_apply,raiseMin]
    split <;> rfl
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply,raiseMin]
  split <;> rfl

end Seven

namespace Seven

lemma billed {c : Card} {d : ℕ → ℕ} {xs : List Item} {book : List (List ℕ)} {known : List ℕ}
    (p : Promises c d xs)
    (test : bill c book xs.length xs known (tally xs (residue d)) = true) :
    sortIds (known ++ xs.map (finishId d)) ∈ book := by
  generalize len : xs.length = n at test
  induction n generalizing known xs with
  | zero =>
    have z := List.length_eq_zero_iff.mp len
    subst xs
    simp only [List.map_nil,List.append_nil]
    simpa [bill,tally_nil,List.contains_iff_mem] using test
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons u xs =>
    rw [List.length_cons,Nat.succ.injEq] at len
    subst n
    have a := p.low u List.mem_cons_self
    have b := p.high u List.mem_cons_self
    let e := residue d u + tally xs (residue d)
    let first := if xs.length = 0 then max e u.minimum else u.minimum
    let last := min (u.cap-u.amount) (e - tally xs Item.minimum)
    have ub : tally xs Item.minimum ≤ tally xs (residue d) := by
      exact Promises.total (c := c) ⟨fun _ h => p.low _ (List.mem_cons_of_mem _ h),
        fun _ h => p.high _ (List.mem_cons_of_mem _ h),
        fun _ h _ k => p.link _ (List.mem_cons_of_mem _ h) _ (List.mem_cons_of_mem _ k)⟩
    have l : first ≤ residue d u := by
      unfold first
      split
      next h =>
        have z : xs = [] := List.length_eq_zero_iff.mp h
        simp only [e,z,tally_nil,add_zero]
        exact max_le le_rfl a
      exact a
    have r : residue d u ≤ last := by unfold last e; omega
    rw [bill,tally_cons] at test
    dsimp only at test
    have q := List.all_eq_true.mp test (residue d u - first)
      (List.mem_range.mpr (show residue d u - first < last + 1 - first by omega))
    let ys := xs.map (raiseMin c u (residue d u))
    have z : first + (residue d u - first) = residue d u := by omega
    change (decide (e-(first+(residue d u-first)) < _) || _) = true at q
    rw [z] at q
    have y : e - residue d u = tally ys (residue d) := by
      rw [(equal_data xs c d u).1]
      exact Nat.add_sub_cancel_left _ _
    rw [y,Bool.or_eq_true,decide_eq_true_eq] at q
    have next := q.resolve_left (not_lt.mpr p.advance.total)
    have size : xs.length = ys.length := (List.length_map _).symm
    have tail := ih p.advance size.symm next
    rw [(equal_data xs c d u).2,List.append_assoc] at tail
    exact tail

end Seven

namespace Seven

lemma rows_pass {G : Diagram} {D : Quartet} {cs : List Card} {ps : List Pairing}
    {book : List (List ℕ)} {c : Card} {d : ℕ → ℕ}
    (eq : c = getCard (D.weight*13+e) cs)
    (test : rowsCost G D cs ps book e = true)
    (ok : ps.all (supports G) = true)
    (bound : ∀ i < 7, ∀ j < 7, bit (G.row i) j = 1 →
      added (c.tip (itemAt G D c i).name (itemAt G D c j).name) (d i) ≤ d j)
    (cap : ∀ i : Fin 7, (itemAt G D c i.val).amount + d i.val ≤ (itemAt G D c i.val).cap)
    (paid : tally points (fun i => (itemAt G D c i.val).amount + d i.val) = e) :
    sortIds ((points.map fun i => itemAt G D c i.val).map (finishId d)) ∈ book := by
  let f := itemAt G D c
  let xs := points.map (fun i => f i.val)
  have size : xs.length = 7 := by unfold xs;rw [List.length_map];rfl
  have roof : tally xs Item.amount + tally xs (residue d) = e := by
    rw [tally,List.sum_map_add] at paid
    rw [tally,tally,List.map_map,List.map_map]
    exact paid
  have h : e - tally xs Item.amount = tally (points.map Fin.val) d := by
    rw [← roof,Nat.add_sub_cancel_left,tally,tally,List.map_map,List.map_map]
    rfl
  have p : Promises c d xs := by
    constructor
    · intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact Nat.zero_le _
    · intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact cap j
    intro i hi j hj
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hj
    exact bound k.val k.isLt l.val l.isLt
  have cost : ¬ e < tally xs Item.amount := by omega
  have no : ¬ ps.any (fun ls => decide (e - tally xs Item.amount < bonus c f ls)) = true := by
    rw [List.any_eq_true]
    rintro ⟨ls,hl,lt⟩
    rw [decide_eq_true_eq,h] at lt
    exact not_lt.mpr (bonus_le (List.all_eq_true.mp ok _ hl) bound) lt
  rw [rowsCost,←eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq] at test
  have yes := test.resolve_left (not_or.mpr ⟨cost,no⟩)
  apply billed (known := []) p
  rw [size]
  have z : tally xs (residue d) = e - tally xs Item.amount := by omega
  rw [z]
  exact yes

end Seven

namespace Seven

variable {f : Fin 7 → Fin 23} {G : Diagram} {D₀ : Quartet}

lemma due_le (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    due (stamp F C Z i) ≤ 9 - F.degree i := by
  change max (4 - (hits F i Z + hits F i C)) (if hits F i C + 1 < hits F i Z then 1 else 0)
    ≤ 9 - F.degree i
  have := w.row i hi
  by_cases hn : F.degree i = 9
  · have := w.left.high i hi hn
    have := w.right.high i hi hn
    split <;> omega
  have := (w.deg i).2
  split <;> omega

lemma fee_amount (q : Tracks F f C Z D₀) (l : Draw F f Z G) (good : G.valid = true)
    (w : Board F C X Y Z b p K g h) (ord : h ≤ g) {c : Card}
    (ok : c.fees.all (feeCheck (forecast F Z b G.alpha g h)) = true) (i : Fin 7) :
    c.fee (D₀.base G i.val) ≤ 9 - F.degree (f i) := by
  rw [q.base l]
  exact fee_le ok ((hits_le F (f i) C).trans w.nc.le) (due_le w (l.mem i))
    (level_mem w (l.rank good) ord (l.mem i))

def still (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (f : Fin 7 → Fin 23)
    (G : Diagram) (D : Quartet) (c : Card) (i : ℕ) :=
  if hi : i < 7 then 9 - F.degree (f ⟨i,hi⟩) - c.fee (D.base G i) else 0

lemma pay (q : Tracks F f C Z D₀) (l : Draw F f Z G) (good : G.valid = true)
    (w : Board F C X Y Z b p K g h) (ord : h ≤ g) {c : Card}
    (ok : c.fees.all (feeCheck (forecast F Z b G.alpha g h)) = true) (i : Fin 7) :
    c.fee (D₀.base G i.val) + still F f G D₀ c i.val = 9 - F.degree (f i) := by
  rw [still,dif_pos i.isLt]
  exact Nat.add_sub_of_le (fee_amount q l good w ord ok i)

lemma pay_total (q : Tracks F f C Z D₀) (l : Draw F f Z G) (good : G.valid = true)
    (w : Board F C X Y Z b p K g h) (ord : h ≤ g) {c : Card}
    (ok : c.fees.all (feeCheck (forecast F Z b G.alpha g h)) = true) :
    tally points (fun i => (itemAt G D₀ c i.val).amount + still F f G D₀ c i.val) = deficit F Z := by
  have a := l.names.total fun j => 9 - F.degree j
  rw [tally,List.map_map] at a
  exact (congrArg List.sum (List.map_congr_left (fun i _ => pay q l good w ord ok i))).trans a

lemma pay_cap (q : Tracks F f C Z D₀) (l : Draw F f Z G) (good : G.valid = true)
    (w : Board F C X Y Z b p K g h) (ord : h ≤ g) {c : Card}
    (ok : c.fees.all (feeCheck (forecast F Z b G.alpha g h)) = true) (i : Fin 7) :
    (itemAt G D₀ c i.val).amount + still F f G D₀ c i.val ≤ (itemAt G D₀ c i.val).cap := by
  change c.fee (D₀.base G i.val) + _ ≤ min 6 (9-(D₀.base G i.val).l-(D₀.base G i.val).a)
  rw [pay q l good w ord ok i,q.base l]
  have := w.row _ (l.mem i)
  have := w.deg (f i)
  change 9-F.degree (f i) ≤ min 6 (9-hits F (f i) Z-hits F (f i) C)
  omega

end Seven

namespace Seven

variable {f : Fin 7 → Fin 23} {G : Diagram} {D₀ : Quartet}

lemma paid_pair (q : Tracks F f C Z D₀) (l : Draw F f Z G) (good : G.valid = true)
    (w : Board F C X Y Z b p K g h) (ord : h ≤ g) {c : Card}
    (ok : c.fees.all (feeCheck (forecast F Z b G.alpha g h)) = true)
    (nk : c.pairs.all (pairCheck (forecast F Z b G.alpha g h) c) = true)
    (i j : Fin 7) (edge : bit (G.row i.val) j.val = 1) :
    added (c.tip (itemAt G D₀ c i.val).name (itemAt G D₀ c j.val).name)
      (still F f G D₀ c i.val) ≤ still F f G D₀ c j.val := by
  let v := forecast F Z b G.alpha g h
  have link : F.Adj (f i) (f j) := (l.adj i j).mpr edge
  have y : alive F Z ≤ 7 := (card_filter_le _ _).trans w.nz.le
  have join : joins 7 v.k v.p (entry F C X Y Z (f i)) (entry F C X Y Z (f j)) = true :=
    monojoin y (w.linked w.caps.1 w.caps.2.1 _ (l.mem i) _ (l.mem j) link)
  have both (k : Fin 7) : entry F C X Y Z (f k) ∈
      v.level (D₀.base G k.val) (c.fee (D₀.base G k.val) + still F f G D₀ c k.val) := by
    rw [pay q l good w ord ok k,q.base l]
    exact level_mem w (l.rank good) ord (l.mem k)
  have ac (k : Fin 7) : (D₀.base G k.val).a ≤ 4 := by
    rw [q.base l]
    exact (hits_le F (f k) C).trans w.nc.le
  have lim : (D₀.base G j.val).l ≤ 6 := by
    rw [q.base l]
    exact w.limit (l.mem j)
  have m := pay q l good w ord ok i
  have := w.deg (f i)
  exact tip_le nk (ac _) (ac _) lim (by omega) (both i) (both j) join

lemma paid_ids (q : Tracks F f C Z D₀) (l : Draw F f Z G) (good : G.valid = true)
    (w : Board F C X Y Z b p K g h) (ord : h ≤ g) {c : Card}
    (ok : c.fees.all (feeCheck (forecast F Z b G.alpha g h)) = true) :
    Shows Z (fun i => (entry F C X Y Z i).serial)
      ((points.map fun i => itemAt G D₀ c i.val).map (finishId (still F f G D₀ c))) := by
  have e (i : Fin 7) : finishId (still F f G D₀ c) (itemAt G D₀ c i.val) =
      (entry F C X Y Z (f i)).serial := by
    change (D₀.base G i.val).serial * 10 + 9 - c.fee (D₀.base G i.val) -
      still F f G D₀ c i.val = _
    rw [Nat.sub_sub,pay q l good w ord ok i,q.base l,Row.serial,w.d_row (l.mem i)]
    have := (w.deg (f i)).2
    change (stamp F C Z (f i)).serial * 10 + 9 - (9-F.degree (f i)) =
      (stamp F C Z (f i)).serial * 10 + F.degree (f i)
    omega
  have a := l.names.record fun i => (entry F C X Y Z i).serial
  rw [List.map_map] at a ⊢
  rw [show (finishId (still F f G D₀ c) ∘ fun i : Fin 7 => itemAt G D₀ c i.val) =
    ((fun i => (entry F C X Y Z i).serial) ∘ f) from funext e]
  exact a

end Seven

namespace Seven

variable {f : Fin 7 → Fin 23} {G : Diagram} {D₀ : Quartet}

lemma shortlist (q : Tracks F f C Z D₀) (l : Draw F f Z G) (good : G.valid = true)
    (w : Board F C X Y Z b p K g h) (ord : h ≤ g) {cs : List Card} {ps : List Pairing}
    {book : List (List ℕ)} (cards : planCheck G.edges G.alpha cs = true)
    (pairs : ps.all (supports G) = true) (z : quick G D₀ cs ps book (deficit F Z) = true) :
    ∃ ns ∈ book, solveNames G.alpha ns = true := by
  let v := forecast F Z b G.alpha g h
  have a := w.numbers
  have eq : 31-mass F Z C-deficit F Z = g+h := by omega
  have le : D₀.weight+deficit F Z ≤ 31 := by rw [q.weight l]; omega
  have big : v.total ≤ 2*v.top := by
    have := ordered w (l.rank good)
    change g+h ≤ 2*(forecast F Z b G.alpha g h).top
    omega
  have e : limits G.edges G.alpha (31-D₀.weight-deficit F Z) (deficit F Z) = v := by
    rw [q.weight l,eq,l.edge_count w good]
  have k : 1 ≤ v.k := (Nat.le_add_left _ _).trans (w.left.base.trans w.caps.1)
  have low : 7 + deficit F Z ≤ D₀.weight := by
    rw [q.weight l]
    have := w.left.base
    have := w.right.base
    omega
  have up : G.edges + deficit F Z ≤ 18 := by rw [l.edge_count w good]; omega
  have req : D₀.required G ≤ v.total := q.required l w
  simp only [quick,e,Bool.or_eq_true,decide_eq_true_eq,not_lt.mpr le,not_lt.mpr req,
    not_lt.mpr low,not_lt.mpr up,not_lt.mpr k,not_lt.mpr big,not_lt.mpr (q.minimum l w),false_or] at z
  let c := getCard (D₀.weight*13 + deficit F Z) cs
  have t := card_valid (D₀.weight*13 + deficit F Z) cards
  change c.code = _ ∧ cardCheck G.edges G.alpha c = true at t
  have eqC : c.code / 13 = D₀.weight ∧ c.code % 13 = deficit F Z := by
    have := w.caps.2.2.1
    omega
  have ok := t.2
  simp only [cardCheck,eqC.1,eqC.2,e,Bool.and_eq_true] at ok
  have proof := rows_pass (c := c) (d := still F f G D₀ c) rfl z pairs
    (fun i hi j hj => paid_pair q l good w ord ok.1 ok.2 ⟨i,hi⟩ ⟨j,hj⟩)
    (pay_cap q l good w ord ok.1) (pay_total q l good w ord ok.1)
  exact ⟨_,proof,w.sorted_test (l.rank good) ord (paid_ids q l good w ord ok.1)⟩

end Seven

namespace Seven

variable {f : Fin 7 → Fin 23} {G : Diagram} {D₀ : Quartet}

def eliminated (n : ℕ) :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (C X Y Z : Finset (Fin 23))
    (b p K g h : ℕ), Board F C X Y Z b p K g h → h ≤ g →
    ∀ f, Label f Z → tagF F f = n → False

def closed (s : ℕ) (book : List (List ℕ)) :=
  book.all fun ns => !(solveNames s ns)

lemma append_closed {ls rs : List (List ℕ)}
    (l : closed s ls = true) (r : closed s rs = true) : closed s (ls++rs) = true := by
  rw [closed,List.all_append,Bool.and_eq_true]
  exact ⟨l,r⟩

lemma partition_book (s : ℕ) (xs : List (List ℕ)) (n : ℕ)
    (l : closed s (xs.take n) = true)
    (r : closed s (xs.drop n) = true) :
    closed s xs = true := by
  have a := append_closed l r
  rwa [List.take_append_drop] at a

end Seven

namespace Seven

variable {f : Fin 7 → Fin 23} {G : Diagram} {D₀ : Quartet}

lemma eliminateCard {cs : List Card} {ps : List Pairing} {book : List (List ℕ)}
    (cards : planCheck G.edges G.alpha cs = true)
    (good : (G.valid && ps.all (supports G)) = true)
    (checked : checkPart G cs ps book (quartets G) = true)
    (b : closed G.alpha book = true) : eliminated G.tag := by
  intro F df C X Y Z edges p K g h w ord f lab tag
  rw [Bool.and_eq_true] at good
  rw [checkPart,List.all_eq_true] at checked
  have l := Diagram.drawing good.1 lab tag
  obtain ⟨D,m,q⟩ := l.find_four w
  have z := List.all_eq_true.mp (checked D m) (deficit F Z)
    (List.mem_range.mpr (Nat.lt_succ_of_le w.caps.2.2.1))
  obtain ⟨ns,mem,t⟩ := shortlist q l good.1 w ord cards good.2 z
  have := List.all_eq_true.mp b ns mem
  simp [t] at this

lemma partition_quartets (G : Diagram) (cs : List Card) (ps : List Pairing)
    (book : List (List ℕ)) (ds : List Quartet) (n : ℕ)
    (l : checkPart G cs ps book (ds.take n) = true)
    (r : checkPart G cs ps book (ds.drop n) = true) :
    checkPart G cs ps book ds = true := by
  have a : checkPart G cs ps book (ds.take n ++ ds.drop n) = true := by
    rw [checkPart,List.all_append,Bool.and_eq_true]
    exact ⟨l,r⟩
  rwa [List.take_append_drop] at a

end Seven

namespace Seven

def cards306 : List Card :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe306 : planCheck 6 3 cards306 = true := by decide +kernel

def cards307 : List Card :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe307 : planCheck 7 3 cards307 = true := by decide +kernel

def cards308 : List Card :=
  [⟨161,[65,97,105,122,137,145],[]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe308 : planCheck 8 3 cards308 = true := by decide +kernel

def cards309 : List Card :=
  [⟨147,[97,105,137,145],[]⟩,
   ⟨160,[97,105,137],[1132462081,1138753537,1344274433,1352663041]⟩,
   ⟨161,[97,105,122,137,145],[]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe309 : planCheck 9 3 cards309 = true := by decide +kernel

def cards310 : List Card :=
  [⟨147,[97,105,137,145],[]⟩,
   ⟨160,[137],[]⟩,
   ⟨161,[122,137],[]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe310 : planCheck 10 3 cards310 = true := by decide +kernel

def cards403 : List Card :=
  [⟨214,[65],[]⟩,
   ⟨215,[],[385875969,457179201,599785489,671088641]⟩,
   ⟨216,[44,51,65],[528482305]⟩,
   ⟨217,[44,51,58,65],[]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe403 : planCheck 3 4 cards403 = true := by decide +kernel

def cards404 : List Card :=
  [⟨188,[65,97],[]⟩,
   ⟨189,[44,65,97],[]⟩,
   ⟨200,[],[824180737]⟩,
   ⟨201,[],[457179137,599785473,824180801]⟩,
   ⟨202,[44,65,90],[]⟩,
   ⟨203,[44,51,65,90],[824180737]⟩,
   ⟨212,[],[824180737,895483905]⟩,
   ⟨213,[],[824180737,895483905]⟩,
   ⟨214,[97],[457179137,599785473,754974721,757071874,759169025,761266177,824181313,828375042,830472272,834666504,901775361,975175681,977272840]⟩,
   ⟨215,[97],[385875969,457179201,599785489,671088641,752877569,759169026,824181250,832569360,901775362,903872584,966787073]⟩,
   ⟨216,[44,51,65,83,90,97],[528482305,824180737,895483905,966787073]⟩,
   ⟨217,[44,51,58,65,83,90,97],[]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe404 : planCheck 4 4 cards404 = true := by decide +kernel

def cards405 : List Card :=
  [⟨174,[65,97],[]⟩,
   ⟨175,[65,97],[]⟩,
   ⟨186,[],[824180737,832569345,895483905]⟩,
   ⟨187,[],[824180737,832569345,895483905,905969666,1270874113]⟩,
   ⟨188,[65,83,97],[830472193,834666497,1270874113,1272971265]⟩,
   ⟨189,[44,65,83,90,97],[1262485520,1268776961,1270874113,1272971265]⟩,
   ⟨198,[],[832569345,895483905,903872513]⟩,
   ⟨199,[],[759169025,824180737,832569345,895483905,903872513,905969666,1191182337,1199570945]⟩,
   ⟨200,[],[457179137,599785473,761266177,824180737,830472193,832569345,895483905,903872513,905969666,975175681,1191182337,1195376641,1197473793,1199570945]⟩,
   ⟨201,[97],[457179137,599785473,754974722,757071874,759169025,761266177,824181313,828375042,830472200,834666497,901775361,975175681,977272833,1191182913,
  1195376642,1197473800,1201668097]⟩,
   ⟨202,[44,65,83,90,97],[834666497,1199570945,1201668097]⟩,
   ⟨203,[44,51,65,83,90,97],[752877569,759169025,824180737,830472193,832569361,834666497,903872577,977272833,1195376641,1197473793,1199570946,1201668097]⟩,
   ⟨211,[],[832569345,895483905,903872513,905969665,1126170625,1199570945,1270874113]⟩,
   ⟨212,[],[757071873,759169025,824180737,828375041,830472193,832569345,895483905,901775361,903872513,905969666,1121976321,1124073473,1126170625,1128267777,
  1195376641,1197473793,1199570945,1268776961,1270874113,1272971265]⟩,
   ⟨213,[],[457179144,599785480,757071937,759169025,761266177,824180801,828375057,830472193,832574017,895483905,901775361,903872544,905970202,975175681,
  1121976322,1124073474,1126170626,1128267777,1191182337,1195376641,1262485505,1268776961]⟩,
   ⟨214,[97],[457179137,599785473,754974721,757071875,759169025,761266177,824181313,828375043,830472194,834666497,901775361,975175697,977272833,1121976323,
  1124073475,1126170626,1128267778,1191182920,1195376642,1197473872,1201668104,1262485520,1268776962,1270874128,1272971272]⟩,
   ⟨215,[97,122],[385875969,457179201,599785497,671088641,752877569,754974722,757071875,759169026,761266178,763363329,824181250,828375043,830472195,832569361,
  834666561,901775362,903872577,966787073,975175682,977272849,1048576001,1121976322,1124073986,1126170625,1128267777,1191187009,1195377154,1197478480,
  1199570952,1201668104,1262485521,1268777498,1270874704,1272971272,1333788673,1342177281]⟩,
   ⟨216,[44,51,65,83,90,97,122],[528482305,757071874,759169026,761266178,824180737,828375042,830472194,832569345,834666497,895483905,901775362,903872513,905969665,975175682,
  977272833,1121976322,1124073474,1126170626,1128267778,1195376642,1197473794,1199570946,1201668098,1262485506,1268776962,1270874114,1272971266]⟩,
   ⟨217,[44,51,58,65,83,90,97,122],[752877569,757071874,759169026,761266178,824180737,828375042,830472194,832569346,834666498,895483905,901775362,903872514,905969666,966787073,
  975175682,977272834,1121976322,1124073474,1126170626,1128267778,1130364929,1195376642,1197473794,1199570946,1201668098,1268776962,1270874114,1272971266,
  1342177281,1344274433]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe405 : planCheck 5 4 cards405 = true := by decide +kernel

def cards406 : List Card :=
  [⟨160,[65,97],[]⟩,
   ⟨161,[65,97,122],[]⟩,
   ⟨172,[],[832569345,903872513]⟩,
   ⟨173,[],[824180737,832569345,895483905,903872513,905969666,1199570945,1262485505,1270874113]⟩,
   ⟨174,[65,97,122],[1270874113]⟩,
   ⟨175,[65,83,97,122],[834666497,977272833,1124073473,1262485505,1270874113,1333788673,1344274433]⟩,
   ⟨185,[],[832569345,903872513,905969665,1126170625,1199570945,1270874113]⟩,
   ⟨186,[],[824180737,832569345,895483905,903872513,905969666,1126170625,1191182337,1199570945,1262485505,1268776961,1270874113,1272971265]⟩,
   ⟨187,[],[761266177,824180737,832569345,895483921,901775361,903872513,905969666,975175681,1121976321,1124073473,1126170626,1128267777,1191182337,1199571009,
  1262485505,1268776961,1270874113,1272971265]⟩,
   ⟨188,[65,83,97,122],[761266177,830472193,834666497,975175681,977272833,1124073473,1126170625,1128267777,1197473793,1201668097,1262485521,1268776961,1270874129,1272971265]⟩,
   ⟨189,[44,65,83,90,97,122],[834666497,977272833,1121976321,1124073473,1126170625,1128267777,1195376641,1197473793,1199570945,1201668097,1262485521,1268776962,1270874113,1272971281]⟩,
   ⟨198,[],[832569345,895483905,903872513,905969665,1126170625,1199570945,1270874113]⟩,
   ⟨199,[],[824180737,832569345,895483905,903872513,905969666,1121976321,1126170625,1128267777,1191182337,1199570945,1268776961,1270874113,1272971265,1558183937]⟩,
   ⟨200,[],[457179137,599785473,761266177,824180801,828375041,830472200,832574017,895483905,903872545,905970202,975175681,1121976322,1124073986,1126171138,
  1128267777,1191182401,1195376641,1197473793,1199571521,1262485505,1268776961,1270874120,1272971848,1558183937]⟩,
   ⟨201,[97],[457179137,599785473,761266177,824181313,828375042,830472200,834666497,901775361,966787073,975175681,977272833,1121976323,1124073475,1126170626,
  1128267778,1134559234,1191182913,1195376642,1197473800,1201668097,1207959560,1262485520,1268776962,1270874128,1272971272,1281359880,1558188609,1562378824,
  1564475400]⟩,
   ⟨202,[44,65,83,90,97,122],[761266177,834666497,966787073,975175681,977272833,1126170625,1128267777,1197473793,1199570945,1201668097,1262485520,1268776961,1270874113,1272971280,
  1281359888]⟩,
   ⟨203,[44,51,65,83,90,97,122,170],[761266178,824180737,832569345,834666498,903872513,975175682,977272834,1121976321,1124073473,1126170626,1128267778,1191182337,1195376641,1197473793,
  1199570970,1201668098,1262485528,1268776962,1270874114,1272971288,1281360472]⟩,
   ⟨211,[],[832569345,895483905,903872513,905969665,1126170689,1132462081,1199570945,1270874113,1272971265]⟩,
   ⟨212,[],[757071873,824180737,830472193,832569345,895483905,905969666,1121976321,1124073537,1128267777,1132462082,1191182337,1195376641,1197473793,1199571016,
  1262485505,1268776961,1270874113,1272971265]⟩,
   ⟨213,[],[457179137,599785473,754974721,757071937,759169089,761266177,824180801,828375041,830472200,832569416,895483905,901775361,903872544,905970202,
  1121976322,1124073986,1126208002,1128267777,1132462083,1134559248,1136656456,1191182401,1195376648,1197473800,1199575624,1205862472,1262485505,1268776968,
  1270874120,1273004616,1279262736,1488977921,1491075656,1493172808]⟩,
   ⟨214,[97],[757071875,759169032,824180801,828375043,830472194,834666497,966787073,977272833,1121976323,1124073475,1126170626,1128267778,1132462083,1134559320,
  1136656976,1138753544,1191182913,1195377154,1197473794,1201668097,1205862914,1207959560,1210056712,1262485520,1268776962,1270874128,1272971265,1279262808,
  1281359880,1283457032,1352663048,1488977922,1491079682,1493172225]⟩,
   ⟨215,[97,122,162],[752877569,759169026,824181274,832569360,834666498,901775362,966787089,977272834,1038090241,1048576001,1121976322,1124078082,1126170625,1128267777,
  1132462081,1134559240,1136661064,1191219784,1195377232,1197511248,1199570952,1201668097,1205862408,1207959560,1210060872,1262485520,1268777560,1270907480,
  1272971280,1279262752,1281359888,1283457104,1333788673,1344274433,1488977922,1491075664,1495269448]⟩,
   ⟨216,[51,65,83,90,97,122,167],[834666498,895483905,905969665,977272834,1119879169,1124073474,1126170626,1128267778,1195376642,1197473794,1199570946,1201668098,1262485506,1270874114,
  1272971266]⟩,
   ⟨217,[52,58,65,84,91,98,105,124,130,137,167],[]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe406 : planCheck 6 4 cards406 = true := by decide +kernel

def cards407 : List Card :=
  [⟨147,[65,97],[]⟩,
   ⟨159,[],[1199570945]⟩,
   ⟨160,[65,97],[1128267777]⟩,
   ⟨161,[65,97,122],[834666497,1270874113,1272971265]⟩,
   ⟨172,[],[905969666,1199570945]⟩,
   ⟨173,[],[824180737,832569345,843055105,895483905,903872513,905969666,914358273,916455425,1126170625,1128267777,1132462081,1191182337,1199570945,1262485505,
  1270874113,1272971265]⟩,
   ⟨174,[65,97,122,162],[834666497,843055105,845152257,977272833,1128267777,1201668097,1262485505,1270874113,1272971265,1344274433]⟩,
   ⟨175,[65,83,97,122,163],[834666561,838860801,843055169,845152257,916455425,977272833,1119879169,1124073473,1126170625,1128267777,1201668161,1262485505,1270874137,1272971265,
  1344274433]⟩,
   ⟨185,[],[832569345,895483905,903872513,905969666,912261121,914358273,916455425,1126170625,1199570945,1262485505,1270874113,1272971265]⟩,
   ⟨186,[],[457179137,599785473,759169025,824180737,832569345,895483905,901775361,903872513,905969666,912261145,914358273,916455441,1126171201,1128267777,
  1132462082,1191182337,1199570945,1262485505,1270874113,1272971329,1493172225,1558183937,1566572545]⟩,
   ⟨187,[],[759169025,761266177,824180737,832569345,834666497,895483905,901775361,903872513,905969666,912261122,914358273,916455426,966787073,975175681,
  977272833,1126170626,1128267777,1132462083,1134559248,1191182401,1199571009,1262485505,1268776961,1270874113,1272971266,1493172225,1558183937,1566572545,
  1639972865]⟩,
   ⟨188,[65,83,97,122,162],[830472193,834666497,912261121,916455425,977272833,1126170625,1128267777,1197473793,1201668097,1207959553,1262485505,1270874129,1272971265]⟩,
   ⟨189,[44,65,83,90,97,122,163,170],[834666497,912261121,914358273,916455489,977272833,987758593,1119879169,1126170625,1128267777,1191182337,1197473793,1199570945,1201668097,1262485505,
  1268776961,1270874113,1272971281]⟩,
   ⟨198,[],[832569345,895483905,903872513,905969666,1132462081,1199570945,1262485505,1272971265]⟩,
   ⟨199,[],[457179137,599785473,824180737,832569416,895483905,905969666,985661441,1128267777,1132462082,1191182337,1199571016,1262485505,1270874113,1272971265,
  1279262721,1488977921,1493172296,1558183937]⟩,
   ⟨200,[],[457179208,599785488,761266184,824180801,832569928,834666497,895483905,905969666,975175681,977272833,985661457,1124073986,1126175312,1128267841,
  1132462083,1134559234,1191182401,1195376641,1197473800,1199575617,1205862402,1210056705,1262485505,1272971266,1281359873,1495269377,1558188097,1562378248,
  1564475400,1566577224,1572868168]⟩,
   ⟨201,[97],[457179137,599785473,761266178,824180801,834666497,966787073,975175682,977272849,985661442,987758593,1124073475,1126170626,1128267778,1132462083,
  1134559320,1191182913,1195376642,1197473800,1201668097,1207959560,1210056776,1262485505,1270874136,1272971272,1281359888,1488977922,1491075664,1493172232,
  1495269377,1558188609,1562378824,1564475400,1572868680,1577058824]⟩,
   ⟨202,[65,83,90,97,122,162],[834666497,977272833,985661457,987758609,1126170641,1128267841,1132462082,1134559234,1197473794,1199570961,1201668161,1205862402,1207959554,1495269377]⟩,
   ⟨203,[65,84,91,97,105,123,130,163,170],[]⟩,
   ⟨211,[],[895483905,905969666,916455425,1132462081,1136656392,1262485505,1272971265,1279262728,1499463681]⟩,
   ⟨212,[],[824180737,830472200,832569352,895483905,905970202,916455440,1121976321,1124073537,1126171208,1128267777,1132462082,1134559240,1136656392,1191182337,
  1197473800,1205862408,1262485505,1270874120,1272971336,1279262728,1283457025,1488977921,1491075137,1493172808,1499463745,1503657992]⟩,
   ⟨213,[],[824180800,830472200,832569352,834666497,905970202,916455450,977272833,1121976322,1124073986,1126171138,1128267777,1132462083,1134559312,1136656456,
  1191182401,1195376648,1197473800,1199571528,1205862402,1210056712,1262485521,1270874128,1273004546,1279262736,1281359880,1488977922,1491075074,1493209672,
  1495269377,1499463682,1501560840,1503662152]⟩,
   ⟨214,[97],[916455432,977272848,987758600,1124073475,1126170626,1128267778,1134559320,1136656976,1191182920,1195377232,1197473872,1201668104,1205862992,1207959560,
  1210056776,1272971272,1279262808,1281359888,1491079682,1493172225,1495269377,1501560840,1503662664]⟩,
   ⟨215,[97,122,162],[916455432,977272834,1124073475,1126170625,1128267777,1134559312,1136656976,1191187016,1195376643,1197473795,1201668168,1205862402,1207959632,1210061392,
  1270874688,1272971280,1279262816,1281359968,1491079682,1495274049,1499463752,1501565512,1503662664]⟩,
   ⟨216,[65,90,97,123,137,167],[905969665,916455425,987758594,1201668098,1272971265]⟩,
   ⟨217,[58,65,91,98,105,124,130,137,167],[]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe407 : planCheck 7 4 cards407 = true := by decide +kernel

def cards408 : List Card :=
  [⟨146,[97],[]⟩,
   ⟨147,[65,97],[1136656385]⟩,
   ⟨159,[],[905969666,916455425,1493172225]⟩,
   ⟨160,[65,97],[834666497,1128267777,1132462081,1136656385,1495269377]⟩,
   ⟨161,[65,97,122,162],[834666497,843055105,916455425,1210056705,1270874113,1272971265,1344274433,1495269377]⟩,
   ⟨172,[],[903872513,905969666,912261121,914358273,916455425,1199570945,1272971265,1279262721,1566572545]⟩,
   ⟨173,[],[824180737,834666497,843055105,895483905,903872513,905969666,912261121,914358273,916455426,977272833,1126170625,1128267777,1191182337,1199570945,
  1210056705,1262485505,1270874113,1272971266,1279262721,1281359873,1493172225,1495269377,1499463681,1558183937,1566572545]⟩,
   ⟨174,[65,97,122,162],[834666497,845152257,977272833,987758593,1128267777,1201668097,1210056705,1262485505,1272971265,1279262721,1281359873,1344274433]⟩,
   ⟨175,[65,83,97,122,163],[834666497,843055105,845152257,916455425,966787073,977272833,985661441,987758593,1119879169,1124073473,1126170625,1128267777,1134559233,1201668097,
  1205862401,1210056705,1212153857,1262485505,1270874113,1272971265,1279262722,1281359873,1333788673,1344274433,1354760193,1495269377,1568669697]⟩,
   ⟨185,[],[824180737,832569345,895483905,903872513,905969666,912261121,914358273,916455425,1126170625,1136656385,1199570945,1262485505,1270874113,1272971329,
  1279262721,1283457025,1493172225,1566572545]⟩,
   ⟨186,[],[824180737,834666497,895483905,905969666,912261121,914358273,916455426,977272833,985661441,1126170625,1128267777,1136656385,1191182337,1199570945,
  1210056705,1270874113,1272971266,1279262721,1281359873,1283457025,1493172225,1495269377,1566572545]⟩,
   ⟨187,[97],[824180737,834666497,912261121,916455425,977272833,985661441,987758593,1126170625,1128267777,1136656386,1191182337,1201668097,1210056705,1262485505,
  1268776961,1270874113,1272971265,1279262722,1281359873,1283457025,1495269377,1499463682,1558183937,1572864001]⟩,
   ⟨188,[65,97,122,162],[916455425,977272833,985661441,987758593,1128267777,1201668097,1207959553,1272971265]⟩,
   ⟨189,[65,90,97,105,123,130,137,163,170],[]⟩,
   ⟨198,[],[824180737,905969666,1262485505,1272971336,1499463681]⟩,
   ⟨199,[],[824180808,834666497,905969666,916455426,977272833,985661448,1128267777,1191182337,1210056705,1262485505,1272971266,1281359873,1495269377,1499463682,
  1558183937]⟩,
   ⟨200,[],[987758593,1134559234,1191182337,1201668097,1495269377,1499463682,1558184001,1572864072]⟩,
   ⟨201,[],[987758593,1134559235,1191182408,1201668104,1207959560,1495269448,1499463683,1501560912,1558188609,1572868688,1574961160]⟩,
   ⟨202,[65],[1201668168,1574961160]⟩,
   ⟨203,[65,105,130,170],[]⟩,
   ⟨211,[],[824180737,895483905,1262485505,1272971336,1283457032,1499463681]⟩,
   ⟨212,[],[1191182344,1205862408,1272971266,1501560840]⟩,
   ⟨213,[97],[1191182408,1201668104,1205862480,1272971272,1501560840,1503658056]⟩,
   ⟨214,[97],[1201668168,1501560912,1503662672]⟩,
   ⟨215,[97,137,162],[1201668160,1501565512]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe408 : planCheck 8 4 cards408 = true := by decide +kernel

def cards409 : List Card :=
  [⟨147,[65,97],[987758593,1352663041]⟩,
   ⟨159,[],[905969666,914358273,916455426,922746881,924844033,1128267777,1199570945,1272971266,1493172225,1566572545]⟩,
   ⟨160,[65,97],[843055105,845152257,985661441,987758593,1128267777,1136656385,1201668097,1262485505,1272971265,1281359873,1495269377,1499463681]⟩,
   ⟨161,[65,97,122,162],[843055105,845152257,987758593,1128267777,1136656385,1201668097,1272971265,1281359873,1495269377,1568669697]⟩,
   ⟨172,[],[914358273,916455426,1210056705,1503657985,1566572545]⟩,
   ⟨173,[97],[834666497,845152257,916455425,985661441,987758593,1201668097,1210056705,1344274433,1495269377,1503657985]⟩,
   ⟨174,[97,122,162],[916455425,1201668097,1344274433,1495269377]⟩,
   ⟨175,[97,105,123,137,163],[1354760193]⟩,
   ⟨185,[],[834666497,905969666,916455426,977272833,1272971266,1283457025]⟩,
   ⟨186,[],[987758593,1495269377]⟩,
   ⟨187,[],[987758593,1495269377]⟩,
   ⟨211,[],[1191182337]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe409 : planCheck 9 4 cards409 = true := by decide +kernel

def cards410 : List Card :=
  [⟨159,[97],[1503657985]⟩,
   ⟨160,[65],[998244353,1499463681]⟩,
   ⟨161,[65,105,122,162],[]⟩,
   ⟨173,[],[1201668097]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe410 : planCheck 10 4 cards410 = true := by decide +kernel

def cards411 : List Card :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe411 : planCheck 11 4 cards411 = true := by decide +kernel

def cards412 : List Card :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe412 : planCheck 12 4 cards412 = true := by decide +kernel

def cards502 : List Card :=
  [⟨265,[44,51,58,65],[]⟩,
   ⟨266,[44,51,58,65],[]⟩,
   ⟨267,[44,51,58,65],[]⟩,
   ⟨268,[44,51,58,65],[385875969,457179137,528482305,599785473,671088641]⟩,
   ⟨269,[44,51,58,65],[385875969,457179137,528482305,599785473,671088641]⟩,
   ⟨270,[47,52,59,66],[]⟩,
   ⟨271,[33,47,53,59,66,73],[]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe502 : planCheck 2 5 cards502 = true := by decide +kernel

def cards503 : List Card :=
  [⟨216,[44,51,65],[]⟩,
   ⟨217,[44,51,58,65],[]⟩,
   ⟨227,[],[966787073]⟩,
   ⟨228,[],[457179137,528482305,599785473,966787073]⟩,
   ⟨229,[44,51,65],[966787073]⟩,
   ⟨230,[44,51,58,65],[]⟩,
   ⟨231,[45,52,59,65,105],[]⟩,
   ⟨238,[97],[]⟩,
   ⟨239,[97],[457179137,599785473]⟩,
   ⟨240,[97],[457179137,528482305,599785473,895483905]⟩,
   ⟨241,[97],[385875969,457179208,528482312,599785496,671088641,895483905]⟩,
   ⟨242,[44,51,65,97],[528482306,895483906]⟩,
   ⟨243,[44,51,58,65,97],[895483905]⟩,
   ⟨244,[45,52,59,65,98],[]⟩,
   ⟨245,[46,52,59,66,98],[]⟩,
   ⟨250,[],[824180737]⟩,
   ⟨251,[],[824180738]⟩,
   ⟨252,[],[457179137,528482305,599785473,824180738]⟩,
   ⟨253,[],[385875969,457179144,528482312,599785496,671088641,824185346]⟩,
   ⟨254,[],[385875976,457179208,528482384,599785496,671088648,824185424]⟩,
   ⟨255,[44,51,65,90],[528482306,824180737]⟩,
   ⟨256,[51,58,65,90],[824180738]⟩,
   ⟨257,[52,59,65,91],[824180737]⟩,
   ⟨258,[59,66,95],[]⟩,
   ⟨259,[33,60,67,95],[]⟩,
   ⟨262,[97],[824180737]⟩,
   ⟨263,[97],[824180738]⟩,
   ⟨264,[97],[752877569,824180738,895483905,966787073]⟩,
   ⟨265,[97],[457179137,528482305,599785473,752877569,824180738,895483905,966787073]⟩,
   ⟨266,[97],[457179208,528482306,599785496,752877569,754974723,757076640,759169104,761266256,824185424,828379808,830476960,832569424,834666568,895483976,
  901775440,903872592,966787080,975175760,977272848]⟩,
   ⟨267,[83,97],[457179728,528482384,599785560,754974728,757076560,759169032,761266184,824447568,828375136,830739104,832569424,834666568,895483976,901775368,
  903872592,966787080,975175688,977272848]⟩,
   ⟨268,[51,58,65,87,90,97],[824180808,830472272,832569416,834666568,895483912,903872528,905969672,966787080,977272848]⟩,
   ⟨269,[51,58,65,87,90,97],[824180738,832569936,834667088,895483976,903876696,905969744,966787088,977272920]⟩,
   ⟨270,[59,66,95,98],[905969665]⟩,
   ⟨271,[33,59,66,95,99],[]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe503 : planCheck 3 5 cards503 = true := by decide +kernel

def cards504 : List Card :=
  [⟨201,[97],[]⟩,
   ⟨202,[97],[824180737,966787073]⟩,
   ⟨203,[44,51,65,90,97],[]⟩,
   ⟨212,[],[759169025,895483905]⟩,
   ⟨213,[],[757071873,759169025,761266177,824180737,895483905,1262485505]⟩,
   ⟨214,[97],[457179137,599785473,757071874,759169025,761266177,824180801,1262485521]⟩,
   ⟨215,[97],[385875969,457179208,599785496,671088641,754974721,757071875,759169026,761266178,763363329,824180738,966787073,1262485521]⟩,
   ⟨216,[44,51,65,83,90,97],[528482312,759169026,761266177,895483912,1262485530]⟩,
   ⟨217,[44,51,58,65,83,90,97],[757071873,759169025,761266177]⟩,
   ⟨224,[],[824180737,830472193,832569345,895483905]⟩,
   ⟨225,[],[824180737,830472193,832569345,895483905]⟩,
   ⟨226,[],[824180801,828375041,830472194,832569928,895483921]⟩,
   ⟨227,[97],[824181320,828375042,830472272,834666504]⟩,
   ⟨228,[97],[752877569,824185346,828375043,830472195,832569346,834666568,895483905,966787073,1333788673]⟩,
   ⟨229,[51,65,83,90,97],[824180737,828375041,830472194,832569409,834666497,895483905,966787073]⟩,
   ⟨230,[51,58,65,83,90,97],[752877569,824180737,828375042,830472194,832569346,834666498,895483905,966787073,1333788673]⟩,
   ⟨231,[52,59,65,85,91,98,105],[]⟩,
   ⟨236,[],[824180737,903872513]⟩,
   ⟨237,[],[824180737,895483905,903872513,905969666,1191182337,1262485505]⟩,
   ⟨238,[],[457179137,599785473,824180801,895483905,901775361,903872536,905969666,1191182401,1262485505]⟩,
   ⟨239,[],[457179144,599785480,824180808,895483920,901775384,903872544,905970264,1191182408,1262485512,1268776968,1270874120,1272971848]⟩,
   ⟨240,[97],[457179144,528482312,599785488,824181320,895483905,901775361,903872520,1191182920,1262485506,1268777040,1270874192]⟩,
   ⟨241,[97],[385875976,457179208,528482312,599785496,671088648,752877576,824447568,895483905,901775362,903872592,1191219784,1262485584,1268777560,1270907472,
  1272971272]⟩,
   ⟨242,[51,65,83,90,97],[528482306,824180737,895483906,901775362,903872513,1191182337,1262486104,1268777056,1270874192,1272971344]⟩,
   ⟨243,[51,58,65,83,90,97],[457179137,528482305,599785473,752877569,824180737,895483905,901775362,903872514,905969666,1191182337,1262485506]⟩,
   ⟨244,[59,65,87,91,98,137],[]⟩,
   ⟨245,[59,66,87,92,98,138],[]⟩,
   ⟨249,[],[824180737,1191182337]⟩,
   ⟨250,[],[824180737,895483905,975175681,1191182337]⟩,
   ⟨251,[],[824180801,975175681,1191182408,1195376712,1197473864,1199571528]⟩,
   ⟨252,[],[824180808,975175688,1191182408,1195376712,1197473864,1199575624]⟩,
   ⟨253,[97],[824181320,895483912,975175696,977272840,1191215688,1195377232,1197474384,1199570952,1201668104]⟩,
   ⟨254,[97],[824185424,895483976,966787080,977272848,1191219784,1195414096,1197511248,1199570952,1201668104]⟩,
   ⟨255,[51,65,83,90,97],[824180744,895483984,966787080,977272848,1191182344,1195376720,1197473872,1199571024,1201668176]⟩,
   ⟨256,[58,65,90,97,135],[]⟩,
   ⟨257,[59,65,91,98,135],[]⟩,
   ⟨262,[],[824180737,895483905,905969666]⟩,
   ⟨263,[],[457179137,599785473,905969666,1121976321,1124073474,1126170626,1128267777]⟩,
   ⟨264,[],[457179144,599785480,824180800,905970264,1121976322,1124074064,1126171216,1128267784]⟩,
   ⟨265,[],[457179144,599785480,824180800,905970264,1121976920,1124078160,1126175312,1128267784]⟩,
   ⟨266,[97,127],[834666504,977272840]⟩,
   ⟨267,[97,127],[834666568,977272848]⟩,
   ⟨268,[97],[905969672]⟩,
   ⟨269,[97],[905969744]⟩,
   ⟨270,[98],[905969672]⟩,
   ⟨271,[33,99],[]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe504 : planCheck 4 5 cards504 = true := by decide +kernel

def cards505 : List Card :=
  [⟨187,[],[1262485505,1268776961]⟩,
   ⟨188,[97],[824180737,1262485505,1268776961]⟩,
   ⟨189,[44,65,83,90,97],[1262485520,1268776961]⟩,
   ⟨199,[],[1262485505,1270874113]⟩,
   ⟨200,[],[824180737,895483905,1191182337,1195376641,1262485505,1270874113]⟩,
   ⟨201,[97],[824180808,830472200,834666497,1191182408,1195376642,1262485521,1270874128]⟩,
   ⟨202,[97],[824181250,966787073,1191182920,1195376642,1262485520,1270874626]⟩,
   ⟨203,[44,51,65,83,90,97],[824180737,832569352,1262485529,1270874114]⟩,
   ⟨211,[],[895483905]⟩,
   ⟨212,[],[824180737,895483905,1191182337,1197473793,1272971265]⟩,
   ⟨213,[],[824180737,832569352,895483921,901775361,905969666,1121976321,1191182401,1195376641,1197473800,1262485505,1268776961,1272971848]⟩,
   ⟨214,[97],[824180808,901775361,1121976322,1191182920,1195376642,1197473872,1262485521,1268776962,1272971272,1283457032,1635778561]⟩,
   ⟨215,[97,122],[752877576,763363329,824181328,901775362,903872584,1121976322,1191187016,1195376642,1197478480,1262485521,1268776962,1272971272,1283457032,1333788680,
  1342177281,1635778632,1637876296]⟩,
   ⟨216,[51,65,83,90,97,122],[824180737,895483905,901775361,905969672,1121976321,1191182337,1195376641,1197473794,1262485530,1268776962,1272971266,1283461200,1629487105]⟩,
   ⟨217,[51,58,65,83,90,97,122],[1121976322,1191182337,1195376642,1197473794,1262485506,1268776962,1272971266]⟩,
   ⟨223,[],[1199570945]⟩,
   ⟨224,[],[895483905,903872528,1124073473,1199570945,1262485505,1270874113]⟩,
   ⟨225,[],[824180744,905969666,1124073537,1191182337,1197473800,1199571528,1262485505,1270874120,1558183937]⟩,
   ⟨226,[],[457179144,599785480,824180808,905969728,1124073986,1191182408,1197473864,1199575624,1262485512,1270874120,1558184008]⟩,
   ⟨227,[97],[824180808,834666497,1124073475,1138753544,1191215688,1197473872,1210056712,1262485520,1270874128,1281359880,1352663048,1558188616]⟩,
   ⟨228,[97,122],[457179144,599785496,824181328,834666568,895483912,903872592,966787073,1124078082,1191219784,1197511248,1199570952,1210060872,1262485584,1270907472,
  1281359888,1333788680,1344274440,1558188616]⟩,
   ⟨229,[51,65,90,97,122],[834666561,895483905,1119879169,1124073474,1191182337,1197473794,1199570946,1210061392,1262485592,1270874192,1281359968]⟩,
   ⟨230,[51,58,65,90,127],[834666498,1191182337,1197473794,1262485506,1270874114]⟩,
   ⟨231,[52,59,65,91,105,127,131,137],[]⟩,
   ⟨236,[],[895483905,905969665,1126170625,1199570945]⟩,
   ⟨237,[],[895483905,905969672,1126170689,1199570952,1262485505,1272971272,1566572608]⟩,
   ⟨238,[],[824180744,895483920,905969744,1126175304,1136656392,1191182344,1199571528,1262485512,1272971336,1279262728,1558183944,1562378248,1564475400,1566573128]⟩,
   ⟨239,[],[824180808,895483920,905970264,975175688,1126208080,1136656392,1191182408,1199608392,1262485512,1273004616,1279262728,1558188104,1562378312,1564475464,
  1566577224]⟩,
   ⟨240,[97],[824180800,895483905,1126170626,1136656976,1191215688,1199570952,1207959560,1262485584,1272971272,1279262808,1558188616,1562382920,1564475976]⟩,
   ⟨241,[97,122],[824181312,895483912,1126170632,1136661064,1191219784,1199570952,1207959560,1262485584,1272971272,1279262752,1558188616,1562387016,1564480072]⟩,
   ⟨242,[65,90,97,127,175],[905969672,1191182344,1199571024,1207959632,1262486104,1272971344]⟩,
   ⟨243,[58,65,90,97,127,175],[905969744,1191182352,1199608416,1207964256,1262485592,1273004128]⟩,
   ⟨244,[59,98,137],[1272971265]⟩,
   ⟨245,[59,98,138],[905969665]⟩,
   ⟨251,[],[824180744,1128267784,1134559240,1191182344,1205862408]⟩,
   ⟨252,[],[1134559248,1191182408,1205862472]⟩,
   ⟨253,[],[977272840,1134559320,1191215688,1201668104,1205895760]⟩,
   ⟨262,[],[895483905,1132462081,1491075073]⟩,
   ⟨263,[],[1132462082,1488977921,1491075144,1493172296]⟩,
   ⟨264,[167],[]⟩,
   ⟨265,[167],[]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe505 : planCheck 5 5 cards505 = true := by decide +kernel

def cards506 : List Card :=
  [⟨174,[],[1270874113]⟩,
   ⟨175,[65,97],[1262485505,1270874113]⟩,
   ⟨186,[],[843055105,1262485505,1270874113]⟩,
   ⟨187,[],[838860801,843055105,903872513,1124073473,1191182337,1262485505,1270874113,1272971265,1558183937]⟩,
   ⟨188,[97,122],[761266177,824180737,834666497,838860801,840957960,843055176,1124073473,1191182920,1197473800,1262485520,1270874128,1558183937]⟩,
   ⟨189,[44,65,83,90,97,122,170],[843055105,1197473793,1270874113]⟩,
   ⟨198,[],[832569345]⟩,
   ⟨199,[],[832569345,1191182337,1199570945,1262485505,1272971265,1558183937]⟩,
   ⟨200,[],[832569352,1191182401,1199571528,1262485512,1272971848,1558184008,1562378241,1564475400]⟩,
   ⟨201,[97],[834666504,916455432,1191182920,1262485520,1272971272,1558184520,1562378312,1564475400]⟩,
   ⟨202,[97],[834666498,1191182920,1558188616,1562378824,1564480072,1637875713]⟩,
   ⟨203,[51,65,83,90,97,170],[834666498,1648361544]⟩,
   ⟨210,[],[903872513,1199570945]⟩,
   ⟨211,[],[895483912,903872528,905969672,912261121,914358273,916455425,1126170625,1199570945,1262485505,1272971265,1566572608]⟩,
   ⟨212,[],[824180744,905969666,912261145,914358296,916455440,1126171201,1191182344,1199571528,1262485505,1272971336,1558183937,1564475400,1566573128]⟩,
   ⟨213,[],[824180744,905969666,912261154,914358304,916455448,1126175234,1191182408,1199575624,1262485505,1272971848,1488977921,1558188104,1564475400,1566577224,
  1639972865]⟩,
   ⟨214,[97],[824180744,912261122,916455425,1126170626,1191182920,1262485521,1272971265,1488977922,1558188616,1564475464,1577058824,1646264328]⟩,
   ⟨215,[97,122,162],[824180800,834666560,903872584,912261128,914358280,916455496,1126170632,1191219784,1199570952,1262485520,1272971280,1488977922,1558188616,1564480072,
  1577062984]⟩,
   ⟨216,[65,90,122],[834666498,1629487112,1646264904]⟩,
   ⟨217,[58,65,90,124,170],[1564475394]⟩,
   ⟨223,[],[895483905,905969672]⟩,
   ⟨224,[],[905969672,1491075073,1566572608,1933574216]⟩,
   ⟨225,[],[824180744,905969728,1191182344,1491075137,1558183944,1566577224,1925186056,1929379848,1931477000,1933574728]⟩,
   ⟨226,[],[905969728,1191182408,1491075656,1558188104,1566577224,1925186120,1929379912,1931477064]⟩,
   ⟨227,[97],[966787073,1191182408,1491079682,1558188616,1925186120,1929380424,1931477064]⟩,
   ⟨228,[167],[1191182920,1558188616,1574965248]⟩,
   ⟨229,[65,90,167],[1574961224]⟩,
   ⟨236,[],[905969665,916455432,1272971272,1493172225]⟩,
   ⟨237,[],[895483905,916455432,1262485505,1272971272,1493172801]⟩,
   ⟨238,[],[895483920,905969728,916455440,1262485512,1272971336,1493176904,1558183944,1572864008]⟩,
   ⟨239,[],[895483928,905970240,916455448,1262485512,1273004616,1493209672,1503658056,1558188104,1572868168]⟩,
   ⟨240,[97,167],[916455432,1272971272]⟩,
   ⟨241,[97,167],[916455496,1272971280]⟩,
   ⟨242,[97],[916456016,1272971352]⟩,
   ⟨243,[97,137],[916455432,1272975368]⟩,
   ⟨251,[],[1191182344]⟩,
   ⟨262,[207],[]⟩,
   ⟨263,[207],[]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe506 : planCheck 6 5 cards506 = true := by decide +kernel

def cards507 : List Card :=
  [⟨173,[],[843055105]⟩,
   ⟨174,[],[1262485505,1558183937]⟩,
   ⟨175,[65],[834666497,843055105]⟩,
   ⟨186,[],[1558183937,1639972865]⟩,
   ⟨187,[],[912261122,914358273,1491075089,1558184008,1639972865,1925185537]⟩,
   ⟨188,[97,122,162],[845152257,1491075073,1558184520,1564475400,1925185608,1929379912]⟩,
   ⟨189,[65,83,90,97,122,163,170,210],[912261121]⟩,
   ⟨197,[],[914358273]⟩,
   ⟨198,[],[914358280,916455432,1566572608]⟩,
   ⟨199,[],[1558183944,1566573128,1925185544]⟩,
   ⟨200,[],[1558188104,1566577224,1925186120,1931477000]⟩,
   ⟨201,[97],[1191182344,1558184520,1925186120,1931477000]⟩,
   ⟨210,[],[905969665,916455425,1493172225,1933574145]⟩,
   ⟨211,[],[905969666,916455425,1493172801,1566572608,1933574145]⟩,
   ⟨212,[],[916455440,1262485512,1493176904,1558183944,1566577224,1639973384]⟩,
   ⟨213,[],[916455488,1493209672,1558188104,1566577224,1639973448,1855979521]⟩,
   ⟨224,[],[1858076673]⟩,
   ⟨225,[],[1858076744]⟩,
   ⟨226,[207],[]⟩,
   ⟨227,[207],[]⟩,
   ⟨236,[],[905969665,1860173825]⟩,
   ⟨237,[],[905969666,1860173825]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe507 : planCheck 7 5 cards507 = true := by decide +kernel

def cards508 : List Card :=
  [⟨173,[],[1925185537]⟩,
   ⟨174,[],[845152257,1925185537]⟩,
   ⟨175,[65],[845152257]⟩,
   ⟨185,[],[922746881,924844033,1493172225,1566572545]⟩,
   ⟨186,[],[922746881,926941185,1493172225,1558183944,1566573128,1639972865]⟩,
   ⟨187,[97,202],[845152257,1558183937]⟩,
   ⟨188,[203],[1858076673]⟩,
   ⟨189,[90,204],[]⟩,
   ⟨197,[],[916455425,1933574145]⟩,
   ⟨210,[],[916455425,1860173825]⟩,
   ⟨211,[],[1860174408]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe508 : planCheck 8 5 cards508 = true := by decide +kernel

def cards509 : List Card :=
  [⟨184,[],[1860173825]⟩,
   ⟨185,[],[1860173896]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe509 : planCheck 9 5 cards509 = true := by decide +kernel

def cards510 : List Card :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe510 : planCheck 10 5 cards510 = true := by decide +kernel

def cards601 : List Card :=
  [⟨317,[46,52,59,66],[]⟩,
   ⟨318,[52,59,66],[]⟩,
   ⟨319,[33,53,59,66],[]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe601 : planCheck 1 6 cards601 = true := by decide +kernel

def cards602 : List Card :=
  [⟨266,[44],[]⟩,
   ⟨267,[44],[]⟩,
   ⟨277,[51],[]⟩,
   ⟨278,[51],[]⟩,
   ⟨279,[51],[966787073]⟩,
   ⟨280,[51],[966787088]⟩,
   ⟨281,[51],[966787088]⟩,
   ⟨282,[51],[966787152]⟩,
   ⟨283,[33,53,105],[]⟩,
   ⟨289,[58,97],[]⟩,
   ⟨290,[58,97],[]⟩,
   ⟨291,[58,97],[895483905]⟩,
   ⟨292,[58,97],[895483976]⟩,
   ⟨293,[58,97],[895483976]⟩,
   ⟨294,[58,97],[895483984]⟩,
   ⟨295,[33,58,97],[895483905]⟩,
   ⟨301,[65,90],[]⟩,
   ⟨302,[65,90],[]⟩,
   ⟨303,[65,90],[824180737]⟩,
   ⟨304,[65,90],[824180738]⟩,
   ⟨305,[65,90],[824180816]⟩,
   ⟨314,[83],[]⟩,
   ⟨315,[83],[752877569]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe602 : planCheck 2 6 cards602 = true := by decide +kernel

def cards603 : List Card :=
  [⟨217,[44],[]⟩,
   ⟨240,[],[1333788673]⟩,
   ⟨241,[],[1333788680]⟩,
   ⟨242,[51],[]⟩,
   ⟨243,[51],[1333788673]⟩,
   ⟨244,[52],[]⟩,
   ⟨245,[52],[]⟩,
   ⟨263,[],[1262485505]⟩,
   ⟨264,[],[1262485506]⟩,
   ⟨265,[],[1262485584]⟩,
   ⟨266,[],[1262486096]⟩,
   ⟨267,[],[1262486096]⟩,
   ⟨268,[58],[1262485584]⟩,
   ⟨269,[58],[1262486096]⟩,
   ⟨287,[],[1191182337]⟩,
   ⟨288,[],[1191182408]⟩,
   ⟨289,[],[1191182920]⟩,
   ⟨290,[],[1191187016]⟩,
   ⟨291,[],[1191219784]⟩,
   ⟨313,[122],[]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe603 : planCheck 3 6 cards603 = true := by decide +kernel

def cards604 : List Card :=
  [⟨203,[51],[]⟩,
   ⟨240,[],[1629487112]⟩,
   ⟨241,[],[1629487112]⟩,
   ⟨242,[],[1629487176]⟩,
   ⟨243,[58],[]⟩,
   ⟨274,[],[1558183937]⟩,
   ⟨275,[],[1558184008]⟩,
   ⟨276,[],[1558184008]⟩,
   ⟨277,[],[1558188104]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe604 : planCheck 4 6 cards604 = true := by decide +kernel

def cards605 : List Card :=
  [⟨216,[],[1996488712]⟩,
   ⟨217,[58,218],[]⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe605 : planCheck 5 6 cards605 = true := by decide +kernel

def cards606 : List Card :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe606 : planCheck 6 6 cards606 = true := by decide +kernel

def cards700 : List Card :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma safe700 : planCheck 0 7 cards700 = true := by decide +kernel

def shape0 : Diagram := ⟨0,7,0,0⟩

def moves0 : List Pairing := []

def book0 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok0 : (shape0.valid && moves0.all (supports shape0)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan0 : checkPart shape0 cards700 moves0 book0 (quartets shape0) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear0 : closed 7 book0 = true := by decide +kernel

lemma done0 : eliminated 0 :=
  eliminateCard (G := shape0) (cs := cards700) (ps := moves0) (book := book0)
    safe700 ok0 scan0 clear0

def shape1048576 : Diagram := ⟨130,6,1048576,1⟩

def moves1048576 : List Pairing := []

def book1048576 : List (List ℕ) :=
  [[265,287,349,349,349,349,349],
   [276,276,349,349,349,349,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1048576 : (shape1048576.valid && moves1048576.all (supports shape1048576)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1048576 : checkPart shape1048576 cards601 moves1048576 book1048576 (quartets shape1048576) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1048576 : closed 6 book1048576 = true := by decide +kernel

lemma done1048576 : eliminated 1048576 :=
  eliminateCard (G := shape1048576) (cs := cards601) (ps := moves1048576) (book := book1048576)
    safe601 ok1048576 scan1048576 clear1048576

def shape1081344 : Diagram := ⟨8519810,5,1081344,2⟩

def moves1081344 : List Pairing := [[(0,1),(2,3)]]

def book1081344 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1081344 : (shape1081344.valid && moves1081344.all (supports shape1081344)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1081344 : checkPart shape1081344 cards502 moves1081344 book1081344 (quartets shape1081344) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1081344 : closed 5 book1081344 = true := by decide +kernel

lemma done1081344 : eliminated 1081344 :=
  eliminateCard (G := shape1081344) (cs := cards502) (ps := moves1081344) (book := book1081344)
    safe502 ok1081344 scan1081344 clear1081344

def shape1081408 : Diagram := ⟨558354268290,4,1081408,3⟩

def moves1081408 : List Pairing := [[(0,1),(2,3),(4,5)]]

def book1081408 : List (List ℕ) :=
  [[267,278,278,278,278,288,349],
   [277,278,278,278,278,278,349],
   [278,278,278,278,278,278,348],
   [278,278,278,278,278,278,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1081408 : (shape1081408.valid && moves1081408.all (supports shape1081408)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1081408aa : checkPart shape1081408 cards403 moves1081408 book1081408 (((quartets shape1081408).take 160).take 82) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1081408ab : checkPart shape1081408 cards403 moves1081408 book1081408 (((quartets shape1081408).take 160).drop 82) = true := by decide +kernel

lemma scan1081408a : checkPart shape1081408 cards403 moves1081408 book1081408 ((quartets shape1081408).take 160) = true :=
  partition_quartets shape1081408 cards403 moves1081408 book1081408 ((quartets shape1081408).take 160) 82 scan1081408aa scan1081408ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1081408ba : checkPart shape1081408 cards403 moves1081408 book1081408 (((quartets shape1081408).drop 160).take 75) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1081408bb : checkPart shape1081408 cards403 moves1081408 book1081408 (((quartets shape1081408).drop 160).drop 75) = true := by decide +kernel

lemma scan1081408b : checkPart shape1081408 cards403 moves1081408 book1081408 ((quartets shape1081408).drop 160) = true :=
  partition_quartets shape1081408 cards403 moves1081408 book1081408 ((quartets shape1081408).drop 160) 75 scan1081408ba scan1081408bb

lemma scan1081408 : checkPart shape1081408 cards403 moves1081408 book1081408 (quartets shape1081408) = true :=
  partition_quartets shape1081408 cards403 moves1081408 book1081408 (quartets shape1081408) 160 scan1081408a scan1081408b

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1081408 : closed 4 book1081408 = true := by decide +kernel

lemma done1081408 : eliminated 1081408 :=
  eliminateCard (G := shape1081408) (cs := cards403) (ps := moves1081408) (book := book1081408)
    safe403 ok1081408 scan1081408 clear1081408

def shape1572864 : Diagram := ⟨16518,6,1572864,2⟩

def moves1572864 : List Pairing := [[(0,1)]]

def book1572864 : List (List ℕ) :=
  [[215,288,288,349,349,349,349],
   [225,277,277,349,349,349,349],
   [226,276,277,349,349,349,349],
   [226,277,277,348,349,349,349],
   [226,277,277,349,349,349,349],
   [227,276,276,349,349,349,349],
   [228,276,276,349,349,349,349],
   [236,266,266,349,349,349,349],
   [237,265,266,349,349,349,349],
   [237,266,266,348,349,349,349],
   [237,266,266,349,349,349,349],
   [238,265,265,349,349,349,349],
   [238,265,266,349,349,349,349],
   [238,266,266,348,349,349,349],
   [238,266,266,349,349,349,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1572864 : (shape1572864.valid && moves1572864.all (supports shape1572864)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1572864 : checkPart shape1572864 cards602 moves1572864 book1572864 (quartets shape1572864) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1572864 : closed 6 book1572864 = true := by decide +kernel

lemma done1572864 : eliminated 1572864 :=
  eliminateCard (G := shape1572864) (cs := cards602) (ps := moves1572864) (book := book1572864)
    safe602 ok1572864 scan1572864 clear1572864

def shape1574912 : Diagram := ⟨2181054598,5,1574912,3⟩

def moves1574912 : List Pairing := [[(0,1),(3,4)]]

def book1574912 : List (List ℕ) :=
  [[206,266,288,299,299,349,349],
   [206,267,287,299,299,349,349],
   [206,267,288,299,299,349,349],
   [206,276,278,299,299,349,349],
   [206,277,277,299,299,349,349],
   [217,267,288,288,288,349,349],
   [227,267,278,278,288,349,349],
   [227,277,278,278,278,349,349],
   [228,278,278,278,278,349,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1574912 : (shape1574912.valid && moves1574912.all (supports shape1574912)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1574912 : checkPart shape1574912 cards503 moves1574912 book1574912 (quartets shape1574912) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1574912 : closed 5 book1574912 = true := by decide +kernel

lemma done1574912 : eliminated 1574912 :=
  eliminateCard (G := shape1574912) (cs := cards503) (ps := moves1574912) (book := book1574912)
    safe503 ok1574912 scan1574912 clear1574912

def shape1574913 : Diagram := ⟨142938692665478,4,1574913,4⟩

def moves1574913 : List Pairing := [[(0,1),(3,4),(5,6)]]

def book1574913 : List (List ℕ) :=
  [[206,278,278,278,278,299,299],
   [207,278,278,278,278,299,299],
   [228,278,278,278,278,278,278]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1574913 : (shape1574913.valid && moves1574913.all (supports shape1574913)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1574913aa : checkPart shape1574913 cards404 moves1574913 book1574913 (((quartets shape1574913).take 171).take 101) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1574913ab : checkPart shape1574913 cards404 moves1574913 book1574913 (((quartets shape1574913).take 171).drop 101) = true := by decide +kernel

lemma scan1574913a : checkPart shape1574913 cards404 moves1574913 book1574913 ((quartets shape1574913).take 171) = true :=
  partition_quartets shape1574913 cards404 moves1574913 book1574913 ((quartets shape1574913).take 171) 101 scan1574913aa scan1574913ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1574913ba : checkPart shape1574913 cards404 moves1574913 book1574913 (((quartets shape1574913).drop 171).take 80) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1574913bb : checkPart shape1574913 cards404 moves1574913 book1574913 (((quartets shape1574913).drop 171).drop 80) = true := by decide +kernel

lemma scan1574913b : checkPart shape1574913 cards404 moves1574913 book1574913 ((quartets shape1574913).drop 171) = true :=
  partition_quartets shape1574913 cards404 moves1574913 book1574913 ((quartets shape1574913).drop 171) 80 scan1574913ba scan1574913bb

lemma scan1574913 : checkPart shape1574913 cards404 moves1574913 book1574913 (quartets shape1574913) = true :=
  partition_quartets shape1574913 cards404 moves1574913 book1574913 (quartets shape1574913) 171 scan1574913a scan1574913b

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1574913 : closed 4 book1574913 = true := by decide +kernel

lemma done1574913 : eliminated 1574913 :=
  eliminateCard (G := shape1574913) (cs := cards404) (ps := moves1574913) (book := book1574913)
    safe404 ok1574913 scan1574913 clear1574913

def shape1575040 : Diagram := ⟨277126070406,5,1575040,4⟩

def moves1575040 : List Pairing := [[(0,1),(3,4)]]

def book1575040 : List (List ℕ) :=
  [[206,218,288,288,299,299,349],
   [206,226,278,278,299,299,349],
   [206,227,278,278,299,299,349],
   [207,215,289,289,299,299,349],
   [207,216,289,289,299,299,349],
   [207,217,288,288,299,299,349],
   [207,218,287,288,299,299,349],
   [207,218,288,288,298,299,349],
   [207,218,288,288,299,299,348],
   [207,218,288,288,299,299,349],
   [207,227,278,278,299,299,349],
   [207,228,278,278,299,299,349],
   [207,239,267,267,299,299,349],
   [218,218,288,288,288,288,349],
   [218,228,278,278,288,288,349],
   [227,227,278,278,278,278,349],
   [227,228,278,278,278,278,349],
   [228,228,277,278,278,278,349],
   [228,228,278,278,278,278,348],
   [228,228,278,278,278,278,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1575040 : (shape1575040.valid && moves1575040.all (supports shape1575040)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1575040 : checkPart shape1575040 cards504 moves1575040 book1575040 (quartets shape1575040) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1575040 : closed 5 book1575040 = true := by decide +kernel

lemma done1575040 : eliminated 1575040 :=
  eliminateCard (G := shape1575040) (cs := cards504) (ps := moves1575040) (book := book1575040)
    safe504 ok1575040 scan1575040 clear1575040

def shape1638400 : Diagram := ⟨4211846,5,1638400,3⟩

def moves1638400 : List Pairing := [[(0,2),(1,3)],
   [(0,1)]]

def book1638400 : List (List ℕ) :=
  [[205,206,299,299,349,349,349],
   [205,217,288,299,349,349,349],
   [205,228,277,299,349,349,349],
   [205,238,267,299,349,349,349],
   [205,239,266,299,349,349,349],
   [206,216,288,299,349,349,349],
   [206,226,278,299,349,349,349],
   [206,227,277,299,349,349,349],
   [206,237,267,299,349,349,349],
   [206,238,266,299,349,349,349],
   [206,238,267,298,349,349,349],
   [206,238,267,299,348,349,349],
   [206,238,267,299,349,349,349],
   [215,238,266,288,349,349,349],
   [216,217,288,288,349,349,349],
   [216,228,277,288,349,349,349],
   [216,238,266,287,349,349,349],
   [216,238,267,288,349,349,349],
   [216,239,266,288,349,349,349],
   [217,226,278,288,349,349,349],
   [217,227,277,287,349,349,349],
   [217,227,277,288,349,349,349],
   [217,237,267,288,349,349,349],
   [217,238,266,287,349,349,349],
   [217,238,266,288,349,349,349],
   [217,238,267,287,349,349,349],
   [217,238,267,288,348,349,349],
   [217,238,267,288,349,349,349],
   [218,226,278,287,349,349,349],
   [218,237,267,287,349,349,349],
   [218,238,266,287,349,349,349],
   [218,238,267,286,349,349,349],
   [218,238,267,287,348,349,349],
   [218,238,267,287,349,349,349],
   [226,228,276,277,349,349,349],
   [226,228,277,278,349,349,349],
   [227,227,277,277,349,349,349],
   [227,228,276,277,349,349,349],
   [227,228,277,277,349,349,349],
   [228,228,276,277,349,349,349],
   [228,228,277,277,348,349,349],
   [228,228,277,277,349,349,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1638400 : (shape1638400.valid && moves1638400.all (supports shape1638400)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1638400 : checkPart shape1638400 cards503 moves1638400 book1638400 (quartets shape1638400) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1638400a : closed 5 (book1638400.take 26) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1638400b : closed 5 (book1638400.drop 26) = true := by decide +kernel

lemma clear1638400 : closed 5 book1638400 = true :=
  partition_book 5 book1638400 26 clear1638400a clear1638400b

lemma done1638400 : eliminated 1638400 :=
  eliminateCard (G := shape1638400) (cs := cards503) (ps := moves1638400) (book := book1638400)
    safe503 ok1638400 scan1638400 clear1638400

def shape1638464 : Diagram := ⟨558349960326,4,1638464,4⟩

def moves1638464 : List Pairing := [[(0,2),(1,3),(4,5)],
   [(0,1),(4,5)]]

def book1638464 : List (List ℕ) :=
  [[217,228,278,278,278,288,349],
   [218,228,278,278,278,288,349],
   [227,228,278,278,278,278,349],
   [228,228,267,278,278,288,349],
   [228,228,277,278,278,278,349],
   [228,228,278,278,278,278,348],
   [228,228,278,278,278,278,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1638464 : (shape1638464.valid && moves1638464.all (supports shape1638464)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1638464a : checkPart shape1638464 cards404 moves1638464 book1638464 ((quartets shape1638464).take 59) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1638464b : checkPart shape1638464 cards404 moves1638464 book1638464 ((quartets shape1638464).drop 59) = true := by decide +kernel

lemma scan1638464 : checkPart shape1638464 cards404 moves1638464 book1638464 (quartets shape1638464) = true :=
  partition_quartets shape1638464 cards404 moves1638464 book1638464 (quartets shape1638464) 59 scan1638464a scan1638464b

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1638464 : closed 4 book1638464 = true := by decide +kernel

lemma done1638464 : eliminated 1638464 :=
  eliminateCard (G := shape1638464) (cs := cards404) (ps := moves1638464) (book := book1638464)
    safe404 ok1638464 scan1638464 clear1638464

def shape1638466 : Diagram := ⟨70944274007174,4,1638466,5⟩

def moves1638466 : List Pairing := [[(0,2),(1,3),(4,5)],
   [(0,1),(4,5)]]

def book1638466 : List (List ℕ) :=
  [[206,228,228,278,278,299,299],
   [207,218,228,278,288,299,299],
   [207,228,228,278,278,299,299],
   [218,218,218,289,289,289,289],
   [228,228,228,278,278,278,278]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1638466 : (shape1638466.valid && moves1638466.all (supports shape1638466)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1638466a : checkPart shape1638466 cards405 moves1638466 book1638466 ((quartets shape1638466).take 80) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1638466b : checkPart shape1638466 cards405 moves1638466 book1638466 ((quartets shape1638466).drop 80) = true := by decide +kernel

lemma scan1638466 : checkPart shape1638466 cards405 moves1638466 book1638466 (quartets shape1638466) = true :=
  partition_quartets shape1638466 cards405 moves1638466 book1638466 (quartets shape1638466) 80 scan1638466a scan1638466b

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1638466 : closed 4 book1638466 = true := by decide +kernel

lemma done1638466 : eliminated 1638466 :=
  eliminateCard (G := shape1638466) (cs := cards405) (ps := moves1638466) (book := book1638466)
    safe405 ok1638466 scan1638466 clear1638466

def shape1642496 : Diagram := ⟨1078215814,5,1642496,4⟩

def moves1642496 : List Pairing := [[(0,1),(2,4)],
   [(0,2),(1,3)],
   [(1,3),(2,4)]]

def book1642496 : List (List ℕ) :=
  [[206,218,238,288,299,349,349],
   [206,218,239,288,299,349,349],
   [207,217,238,288,299,349,349],
   [207,218,237,288,299,349,349],
   [207,218,238,287,299,349,349],
   [207,218,238,288,298,349,349],
   [207,218,238,288,299,348,349],
   [207,218,238,288,299,349,349],
   [207,228,228,278,299,349,349],
   [216,218,239,288,289,349,349],
   [217,217,238,288,288,349,349],
   [217,217,239,288,288,349,349],
   [217,218,238,287,288,349,349],
   [217,218,238,288,288,349,349],
   [217,218,239,288,288,349,349],
   [217,227,227,278,278,349,349],
   [217,228,228,278,278,349,349],
   [217,228,239,267,278,349,349],
   [217,239,239,267,267,349,349],
   [218,218,227,288,288,349,349],
   [218,218,228,288,288,349,349],
   [218,218,237,288,288,349,349],
   [218,218,238,287,287,349,349],
   [218,218,238,287,288,349,349],
   [218,218,238,288,288,348,349],
   [218,218,238,288,288,349,349],
   [218,218,239,287,288,349,349],
   [218,218,239,288,288,348,349],
   [218,218,239,288,288,349,349],
   [218,227,228,278,278,349,349],
   [218,228,228,277,278,349,349],
   [218,228,228,278,278,348,349],
   [218,228,228,278,278,349,349],
   [218,228,228,278,288,349,349],
   [218,228,238,267,278,349,349],
   [218,228,239,267,278,349,349],
   [218,238,238,267,267,349,349],
   [218,239,239,267,267,349,349],
   [227,227,228,278,278,349,349],
   [227,228,228,277,278,349,349],
   [228,228,228,277,277,349,349],
   [228,228,228,278,278,349,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1642496 : (shape1642496.valid && moves1642496.all (supports shape1642496)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1642496 : checkPart shape1642496 cards504 moves1642496 book1642496 (quartets shape1642496) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1642496aa : closed 5 ((book1642496.take 34).take 16) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1642496ab : closed 5 ((book1642496.take 34).drop 16) = true := by decide +kernel

lemma clear1642496a : closed 5 (book1642496.take 34) = true :=
  partition_book 5 (book1642496.take 34) 16 clear1642496aa clear1642496ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1642496ba : closed 5 ((book1642496.drop 34).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1642496bb : closed 5 ((book1642496.drop 34).drop 7) = true := by decide +kernel

lemma clear1642496b : closed 5 (book1642496.drop 34) = true :=
  partition_book 5 (book1642496.drop 34) 7 clear1642496ba clear1642496bb

lemma clear1642496 : closed 5 book1642496 = true :=
  partition_book 5 book1642496 34 clear1642496a clear1642496b

lemma done1642496 : eliminated 1642496 :=
  eliminateCard (G := shape1642496) (cs := cards504) (ps := moves1642496) (book := book1642496)
    safe504 ok1642496 scan1642496 clear1642496

def shape1642497 : Diagram := ⟨142937589826694,4,1642497,5⟩

def moves1642497 : List Pairing := [[(1,3),(2,4),(5,6)],
   [(0,1),(2,4),(5,6)],
   [(0,2),(1,3),(5,6)]]

def book1642497 : List (List ℕ) :=
  [[207,207,249,278,278,299,299],
   [228,228,228,278,278,278,278]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1642497 : (shape1642497.valid && moves1642497.all (supports shape1642497)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1642497a : checkPart shape1642497 cards405 moves1642497 book1642497 ((quartets shape1642497).take 180) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1642497b : checkPart shape1642497 cards405 moves1642497 book1642497 ((quartets shape1642497).drop 180) = true := by decide +kernel

lemma scan1642497 : checkPart shape1642497 cards405 moves1642497 book1642497 (quartets shape1642497) = true :=
  partition_quartets shape1642497 cards405 moves1642497 book1642497 (quartets shape1642497) 180 scan1642497a scan1642497b

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1642497 : closed 4 book1642497 = true := by decide +kernel

lemma done1642497 : eliminated 1642497 :=
  eliminateCard (G := shape1642497) (cs := cards405) (ps := moves1642497) (book := book1642497)
    safe405 ok1642497 scan1642497 clear1642497

def shape1642624 : Diagram := ⟨276023231622,4,1642624,5⟩

def moves1642624 : List Pairing := [[(0,2),(1,3)],
   [(0,1),(2,4),(3,5)],
   [(1,3),(2,4)],
   [(0,2),(3,5)]]

def book1642624 : List (List ℕ) :=
  [[207,218,228,238,278,299,349],
   [216,228,228,228,278,278,349],
   [217,228,228,228,278,278,349],
   [217,228,228,228,278,288,349],
   [218,218,218,239,289,289,349],
   [218,218,228,228,278,288,349],
   [218,218,228,228,288,288,349],
   [218,218,228,238,278,288,349],
   [218,218,228,239,278,288,349],
   [218,218,239,239,267,288,349],
   [218,228,228,228,278,278,349],
   [218,228,228,228,278,288,349],
   [227,228,228,228,278,278,349],
   [228,228,228,228,277,278,349],
   [228,228,228,228,278,278,348],
   [228,228,228,228,278,278,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1642624 : (shape1642624.valid && moves1642624.all (supports shape1642624)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1642624a : checkPart shape1642624 cards405 moves1642624 book1642624 ((quartets shape1642624).take 41) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1642624b : checkPart shape1642624 cards405 moves1642624 book1642624 ((quartets shape1642624).drop 41) = true := by decide +kernel

lemma scan1642624 : checkPart shape1642624 cards405 moves1642624 book1642624 (quartets shape1642624) = true :=
  partition_quartets shape1642624 cards405 moves1642624 book1642624 (quartets shape1642624) 41 scan1642624a scan1642624b

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1642624 : closed 4 book1642624 = true := by decide +kernel

lemma done1642624 : eliminated 1642624 :=
  eliminateCard (G := shape1642624) (cs := cards405) (ps := moves1642624) (book := book1642624)
    safe405 ok1642624 scan1642624 clear1642624

def shape1642626 : Diagram := ⟨70661947278470,4,1642626,6⟩

def moves1642626 : List Pairing := [[(0,1),(2,4),(3,5)],
   [(0,2),(1,3),(4,6)],
   [(0,1),(3,5),(4,6)],
   [(0,2),(3,5),(4,6)]]

def book1642626 : List (List ℕ) :=
  [[218,218,218,239,239,289,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1642626 : (shape1642626.valid && moves1642626.all (supports shape1642626)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1642626a : checkPart shape1642626 cards406 moves1642626 book1642626 ((quartets shape1642626).take 115) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1642626b : checkPart shape1642626 cards406 moves1642626 book1642626 ((quartets shape1642626).drop 115) = true := by decide +kernel

lemma scan1642626 : checkPart shape1642626 cards406 moves1642626 book1642626 (quartets shape1642626) = true :=
  partition_quartets shape1642626 cards406 moves1642626 book1642626 (quartets shape1642626) 115 scan1642626a scan1642626b

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1642626 : closed 4 book1642626 = true := by decide +kernel

lemma done1642626 : eliminated 1642626 :=
  eliminateCard (G := shape1642626) (cs := cards406) (ps := moves1642626) (book := book1642626)
    safe406 ok1642626 scan1642626 clear1642626

def shape1642627 : Diagram := ⟨213598458889350,3,1642627,7⟩

def moves1642627 : List Pairing := []

def book1642627 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1642627 : (shape1642627.valid && moves1642627.all (supports shape1642627)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1642627 : checkPart shape1642627 cards307 moves1642627 book1642627 (quartets shape1642627) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1642627 : closed 3 book1642627 = true := by decide +kernel

lemma done1642627 : eliminated 1642627 :=
  eliminateCard (G := shape1642627) (cs := cards307) (ps := moves1642627) (book := book1642627)
    safe307 ok1642627 scan1642627 clear1642627

def shape1642688 : Diagram := ⟨834368980102,4,1642688,6⟩

def moves1642688 : List Pairing := [[(0,1),(2,4),(3,5)]]

def book1642688 : List (List ℕ) :=
  [[216,218,218,239,239,239,349],
   [217,217,218,239,239,239,349],
   [217,218,218,218,239,239,349],
   [217,218,218,238,239,239,349],
   [217,218,218,239,239,239,348],
   [217,218,218,239,239,239,349],
   [218,218,218,218,238,239,349],
   [218,218,218,218,239,239,348],
   [218,218,218,218,239,239,349],
   [218,218,218,228,228,228,349],
   [218,218,218,237,239,239,349],
   [218,218,218,238,238,239,349],
   [218,218,218,238,239,239,348],
   [218,218,218,238,239,239,349],
   [218,218,218,239,239,239,347],
   [218,218,218,239,239,239,348],
   [218,218,218,239,239,239,349],
   [218,218,228,228,228,228,349],
   [218,218,228,228,228,238,349],
   [218,218,228,228,228,239,349],
   [227,228,228,228,228,228,349],
   [228,228,228,228,228,228,348],
   [228,228,228,228,228,228,349],
   [228,228,228,229,229,229,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1642688 : (shape1642688.valid && moves1642688.all (supports shape1642688)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1642688 : checkPart shape1642688 cards406 moves1642688 book1642688 (quartets shape1642688) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1642688aa : closed 4 ((book1642688.take 17).take 10) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1642688ab : closed 4 ((book1642688.take 17).drop 10) = true := by decide +kernel

lemma clear1642688a : closed 4 (book1642688.take 17) = true :=
  partition_book 4 (book1642688.take 17) 10 clear1642688aa clear1642688ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1642688b : closed 4 (book1642688.drop 17) = true := by decide +kernel

lemma clear1642688 : closed 4 book1642688 = true :=
  partition_book 4 book1642688 17 clear1642688a clear1642688b

lemma done1642688 : eliminated 1642688 :=
  eliminateCard (G := shape1642688) (cs := cards406) (ps := moves1642688) (book := book1642688)
    safe406 ok1642688 scan1642688 clear1642688

def shape1644544 : Diagram := ⟨3259253894,4,1644544,5⟩

def moves1644544 : List Pairing := [[(1,3),(2,4)],
   [(0,1),(3,4)],
   [(0,2),(3,4)],
   [(0,1),(2,4)],
   [(0,2),(1,3)]]

def book1644544 : List (List ℕ) :=
  [[217,217,228,228,228,349,349],
   [217,218,218,228,239,349,349],
   [217,218,228,228,228,349,349],
   [218,218,227,228,228,349,349],
   [218,218,228,228,228,348,349],
   [218,218,228,228,228,349,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1644544 : (shape1644544.valid && moves1644544.all (supports shape1644544)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1644544a : checkPart shape1644544 cards405 moves1644544 book1644544 ((quartets shape1644544).take 30) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1644544b : checkPart shape1644544 cards405 moves1644544 book1644544 ((quartets shape1644544).drop 30) = true := by decide +kernel

lemma scan1644544 : checkPart shape1644544 cards405 moves1644544 book1644544 (quartets shape1644544) = true :=
  partition_quartets shape1644544 cards405 moves1644544 book1644544 (quartets shape1644544) 30 scan1644544a scan1644544b

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1644544 : closed 4 book1644544 = true := by decide +kernel

lemma done1644544 : eliminated 1644544 :=
  eliminateCard (G := shape1644544) (cs := cards405) (ps := moves1644544) (book := book1644544)
    safe405 ok1644544 scan1644544 clear1644544

def shape1644545 : Diagram := ⟨142939770864774,3,1644545,6⟩

def moves1644545 : List Pairing := []

def book1644545 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1644545 : (shape1644545.valid && moves1644545.all (supports shape1644545)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1644545aa : checkPart shape1644545 cards306 moves1644545 book1644545 (((quartets shape1644545).take 357).take 178) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1644545ab : checkPart shape1644545 cards306 moves1644545 book1644545 (((quartets shape1644545).take 357).drop 178) = true := by decide +kernel

lemma scan1644545a : checkPart shape1644545 cards306 moves1644545 book1644545 ((quartets shape1644545).take 357) = true :=
  partition_quartets shape1644545 cards306 moves1644545 book1644545 ((quartets shape1644545).take 357) 178 scan1644545aa scan1644545ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1644545ba : checkPart shape1644545 cards306 moves1644545 book1644545 (((quartets shape1644545).drop 357).take 179) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1644545bb : checkPart shape1644545 cards306 moves1644545 book1644545 (((quartets shape1644545).drop 357).drop 179) = true := by decide +kernel

lemma scan1644545b : checkPart shape1644545 cards306 moves1644545 book1644545 ((quartets shape1644545).drop 357) = true :=
  partition_quartets shape1644545 cards306 moves1644545 book1644545 ((quartets shape1644545).drop 357) 179 scan1644545ba scan1644545bb

lemma scan1644545 : checkPart shape1644545 cards306 moves1644545 book1644545 (quartets shape1644545) = true :=
  partition_quartets shape1644545 cards306 moves1644545 book1644545 (quartets shape1644545) 357 scan1644545a scan1644545b

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1644545 : closed 3 book1644545 = true := by decide +kernel

lemma done1644545 : eliminated 1644545 :=
  eliminateCard (G := shape1644545) (cs := cards306) (ps := moves1644545) (book := book1644545)
    safe306 ok1644545 scan1644545 clear1644545

def shape1671168 : Diagram := ⟨12731526,5,1671168,4⟩

def moves1671168 : List Pairing := [[(0,1),(2,3)]]

def book1671168 : List (List ℕ) :=
  [[215,216,239,239,349,349,349],
   [215,217,239,239,349,349,349],
   [215,218,238,238,349,349,349],
   [215,218,239,239,349,349,349],
   [216,216,238,239,349,349,349],
   [216,216,239,239,348,349,349],
   [216,216,239,239,349,349,349],
   [216,217,238,238,349,349,349],
   [216,217,238,239,349,349,349],
   [216,217,239,239,348,349,349],
   [216,217,239,239,349,349,349],
   [216,218,237,238,349,349,349],
   [216,218,238,238,348,349,349],
   [216,218,238,238,349,349,349],
   [216,218,238,239,349,349,349],
   [216,218,239,239,348,349,349],
   [216,218,239,239,349,349,349],
   [217,217,237,238,349,349,349],
   [217,217,237,239,349,349,349],
   [217,217,238,238,348,349,349],
   [217,217,238,238,349,349,349],
   [217,217,238,239,348,349,349],
   [217,217,238,239,349,349,349],
   [217,217,239,239,347,349,349],
   [217,217,239,239,348,348,349],
   [217,217,239,239,348,349,349],
   [217,217,239,239,349,349,349],
   [217,218,236,238,349,349,349],
   [217,218,237,237,349,349,349],
   [217,218,237,238,348,349,349],
   [217,218,237,238,349,349,349],
   [217,218,237,239,349,349,349],
   [217,218,238,238,347,349,349],
   [217,218,238,238,348,348,349],
   [217,218,238,238,348,349,349],
   [217,218,238,238,349,349,349],
   [217,218,238,239,348,349,349],
   [217,218,238,239,349,349,349],
   [217,218,239,239,347,349,349],
   [217,218,239,239,348,348,349],
   [217,218,239,239,348,349,349],
   [217,218,239,239,349,349,349],
   [218,218,235,238,349,349,349],
   [218,218,236,237,349,349,349],
   [218,218,236,238,348,349,349],
   [218,218,236,238,349,349,349],
   [218,218,236,239,349,349,349],
   [218,218,237,237,348,349,349],
   [218,218,237,237,349,349,349],
   [218,218,237,238,347,349,349],
   [218,218,237,238,348,348,349],
   [218,218,237,238,348,349,349],
   [218,218,237,238,349,349,349],
   [218,218,237,239,348,349,349],
   [218,218,237,239,349,349,349],
   [218,218,238,238,346,349,349],
   [218,218,238,238,347,348,349],
   [218,218,238,238,347,349,349],
   [218,218,238,238,348,348,348],
   [218,218,238,238,348,348,349],
   [218,218,238,238,348,349,349],
   [218,218,238,238,349,349,349],
   [218,218,238,239,347,349,349],
   [218,218,238,239,348,348,349],
   [218,218,238,239,348,349,349],
   [218,218,238,239,349,349,349],
   [218,218,239,239,346,349,349],
   [218,218,239,239,347,348,349],
   [218,218,239,239,347,349,349],
   [218,218,239,239,348,348,348],
   [218,218,239,239,348,348,349],
   [218,218,239,239,348,349,349],
   [218,218,239,239,349,349,349],
   [225,226,228,228,349,349,349],
   [225,227,228,228,349,349,349],
   [225,228,228,228,349,349,349],
   [226,226,227,227,349,349,349],
   [226,226,227,228,349,349,349],
   [226,226,228,228,348,349,349],
   [226,226,228,228,349,349,349],
   [226,227,227,227,349,349,349],
   [226,227,227,228,349,349,349],
   [226,227,228,228,348,349,349],
   [226,227,228,228,349,349,349],
   [226,228,228,228,348,349,349],
   [226,228,228,228,349,349,349],
   [227,227,227,227,348,349,349],
   [227,227,227,227,349,349,349],
   [227,227,227,228,348,349,349],
   [227,227,227,228,349,349,349],
   [227,227,228,228,347,349,349],
   [227,227,228,228,348,348,349],
   [227,227,228,228,348,349,349],
   [227,227,228,228,349,349,349],
   [227,228,228,228,347,349,349],
   [227,228,228,228,348,348,349],
   [227,228,228,228,348,349,349],
   [227,228,228,228,349,349,349],
   [228,228,228,228,346,349,349],
   [228,228,228,228,347,348,349],
   [228,228,228,228,347,349,349],
   [228,228,228,228,348,348,348],
   [228,228,228,228,348,348,349],
   [228,228,228,228,348,349,349],
   [228,228,228,228,349,349,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1671168 : (shape1671168.valid && moves1671168.all (supports shape1671168)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1671168a : checkPart shape1671168 cards504 moves1671168 book1671168 ((quartets shape1671168).take 2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1671168ba : checkPart shape1671168 cards504 moves1671168 book1671168 (((quartets shape1671168).drop 2).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1671168bb : checkPart shape1671168 cards504 moves1671168 book1671168 (((quartets shape1671168).drop 2).drop 1) = true := by decide +kernel

lemma scan1671168b : checkPart shape1671168 cards504 moves1671168 book1671168 ((quartets shape1671168).drop 2) = true :=
  partition_quartets shape1671168 cards504 moves1671168 book1671168 ((quartets shape1671168).drop 2) 1 scan1671168ba scan1671168bb

lemma scan1671168 : checkPart shape1671168 cards504 moves1671168 book1671168 (quartets shape1671168) = true :=
  partition_quartets shape1671168 cards504 moves1671168 book1671168 (quartets shape1671168) 2 scan1671168a scan1671168b

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168aaaaa : closed 5 (((((book1671168.take 26).take 11).take 7).take 5).take 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168aaaab : closed 5 (((((book1671168.take 26).take 11).take 7).take 5).drop 4) = true := by decide +kernel

lemma clear1671168aaaa : closed 5 ((((book1671168.take 26).take 11).take 7).take 5) = true :=
  partition_book 5 ((((book1671168.take 26).take 11).take 7).take 5) 4 clear1671168aaaaa clear1671168aaaab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168aaaba : closed 5 (((((book1671168.take 26).take 11).take 7).drop 5).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168aaabb : closed 5 (((((book1671168.take 26).take 11).take 7).drop 5).drop 1) = true := by decide +kernel

lemma clear1671168aaab : closed 5 ((((book1671168.take 26).take 11).take 7).drop 5) = true :=
  partition_book 5 ((((book1671168.take 26).take 11).take 7).drop 5) 1 clear1671168aaaba clear1671168aaabb

lemma clear1671168aaa : closed 5 (((book1671168.take 26).take 11).take 7) = true :=
  partition_book 5 (((book1671168.take 26).take 11).take 7) 5 clear1671168aaaa clear1671168aaab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168aaba : closed 5 ((((book1671168.take 26).take 11).drop 7).take 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168aabb : closed 5 ((((book1671168.take 26).take 11).drop 7).drop 3) = true := by decide +kernel

lemma clear1671168aab : closed 5 (((book1671168.take 26).take 11).drop 7) = true :=
  partition_book 5 (((book1671168.take 26).take 11).drop 7) 3 clear1671168aaba clear1671168aabb

lemma clear1671168aa : closed 5 ((book1671168.take 26).take 11) = true :=
  partition_book 5 ((book1671168.take 26).take 11) 7 clear1671168aaa clear1671168aab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168abaa : closed 5 ((((book1671168.take 26).drop 11).take 12).take 11) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168abab : closed 5 ((((book1671168.take 26).drop 11).take 12).drop 11) = true := by decide +kernel

lemma clear1671168aba : closed 5 (((book1671168.take 26).drop 11).take 12) = true :=
  partition_book 5 (((book1671168.take 26).drop 11).take 12) 11 clear1671168abaa clear1671168abab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168abba : closed 5 ((((book1671168.take 26).drop 11).drop 12).take 2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168abbb : closed 5 ((((book1671168.take 26).drop 11).drop 12).drop 2) = true := by decide +kernel

lemma clear1671168abb : closed 5 (((book1671168.take 26).drop 11).drop 12) = true :=
  partition_book 5 (((book1671168.take 26).drop 11).drop 12) 2 clear1671168abba clear1671168abbb

lemma clear1671168ab : closed 5 ((book1671168.take 26).drop 11) = true :=
  partition_book 5 ((book1671168.take 26).drop 11) 12 clear1671168aba clear1671168abb

lemma clear1671168a : closed 5 (book1671168.take 26) = true :=
  partition_book 5 (book1671168.take 26) 11 clear1671168aa clear1671168ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168baaaa : closed 5 (((((book1671168.drop 26).take 63).take 27).take 10).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168baaab : closed 5 (((((book1671168.drop 26).take 63).take 27).take 10).drop 1) = true := by decide +kernel

lemma clear1671168baaa : closed 5 ((((book1671168.drop 26).take 63).take 27).take 10) = true :=
  partition_book 5 ((((book1671168.drop 26).take 63).take 27).take 10) 1 clear1671168baaaa clear1671168baaab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168baaba : closed 5 (((((book1671168.drop 26).take 63).take 27).drop 10).take 6) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168baabb : closed 5 (((((book1671168.drop 26).take 63).take 27).drop 10).drop 6) = true := by decide +kernel

lemma clear1671168baab : closed 5 ((((book1671168.drop 26).take 63).take 27).drop 10) = true :=
  partition_book 5 ((((book1671168.drop 26).take 63).take 27).drop 10) 6 clear1671168baaba clear1671168baabb

lemma clear1671168baa : closed 5 (((book1671168.drop 26).take 63).take 27) = true :=
  partition_book 5 (((book1671168.drop 26).take 63).take 27) 10 clear1671168baaa clear1671168baab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168babaa : closed 5 (((((book1671168.drop 26).take 63).drop 27).take 20).take 8) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168babab : closed 5 (((((book1671168.drop 26).take 63).drop 27).take 20).drop 8) = true := by decide +kernel

lemma clear1671168baba : closed 5 ((((book1671168.drop 26).take 63).drop 27).take 20) = true :=
  partition_book 5 ((((book1671168.drop 26).take 63).drop 27).take 20) 8 clear1671168babaa clear1671168babab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168babba : closed 5 (((((book1671168.drop 26).take 63).drop 27).drop 20).take 10) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168babbb : closed 5 (((((book1671168.drop 26).take 63).drop 27).drop 20).drop 10) = true := by decide +kernel

lemma clear1671168babb : closed 5 ((((book1671168.drop 26).take 63).drop 27).drop 20) = true :=
  partition_book 5 ((((book1671168.drop 26).take 63).drop 27).drop 20) 10 clear1671168babba clear1671168babbb

lemma clear1671168bab : closed 5 (((book1671168.drop 26).take 63).drop 27) = true :=
  partition_book 5 (((book1671168.drop 26).take 63).drop 27) 20 clear1671168baba clear1671168babb

lemma clear1671168ba : closed 5 ((book1671168.drop 26).take 63) = true :=
  partition_book 5 ((book1671168.drop 26).take 63) 27 clear1671168baa clear1671168bab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168bbaaa : closed 5 (((((book1671168.drop 26).drop 63).take 9).take 8).take 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168bbaab : closed 5 (((((book1671168.drop 26).drop 63).take 9).take 8).drop 4) = true := by decide +kernel

lemma clear1671168bbaa : closed 5 ((((book1671168.drop 26).drop 63).take 9).take 8) = true :=
  partition_book 5 ((((book1671168.drop 26).drop 63).take 9).take 8) 4 clear1671168bbaaa clear1671168bbaab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168bbab : closed 5 ((((book1671168.drop 26).drop 63).take 9).drop 8) = true := by decide +kernel

lemma clear1671168bba : closed 5 (((book1671168.drop 26).drop 63).take 9) = true :=
  partition_book 5 (((book1671168.drop 26).drop 63).take 9) 8 clear1671168bbaa clear1671168bbab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168bbbaa : closed 5 (((((book1671168.drop 26).drop 63).drop 9).take 6).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168bbbab : closed 5 (((((book1671168.drop 26).drop 63).drop 9).take 6).drop 5) = true := by decide +kernel

lemma clear1671168bbba : closed 5 ((((book1671168.drop 26).drop 63).drop 9).take 6) = true :=
  partition_book 5 ((((book1671168.drop 26).drop 63).drop 9).take 6) 5 clear1671168bbbaa clear1671168bbbab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671168bbbb : closed 5 ((((book1671168.drop 26).drop 63).drop 9).drop 6) = true := by decide +kernel

lemma clear1671168bbb : closed 5 (((book1671168.drop 26).drop 63).drop 9) = true :=
  partition_book 5 (((book1671168.drop 26).drop 63).drop 9) 6 clear1671168bbba clear1671168bbbb

lemma clear1671168bb : closed 5 ((book1671168.drop 26).drop 63) = true :=
  partition_book 5 ((book1671168.drop 26).drop 63) 9 clear1671168bba clear1671168bbb

lemma clear1671168b : closed 5 (book1671168.drop 26) = true :=
  partition_book 5 (book1671168.drop 26) 63 clear1671168ba clear1671168bb

lemma clear1671168 : closed 5 book1671168 = true :=
  partition_book 5 book1671168 26 clear1671168a clear1671168b

lemma done1671168 : eliminated 1671168 :=
  eliminateCard (G := shape1671168) (cs := cards504) (ps := moves1671168) (book := book1671168)
    safe504 ok1671168 scan1671168 clear1671168

def shape1671232 : Diagram := ⟨558358480006,4,1671232,5⟩

def moves1671232 : List Pairing := [[(0,1),(2,3),(4,5)]]

def book1671232 : List (List ℕ) :=
  [[207,207,249,249,278,278,349],
   [217,217,239,239,278,278,349],
   [217,218,238,238,278,278,349],
   [217,218,239,239,278,278,349],
   [218,218,237,238,278,278,349],
   [218,218,238,238,267,288,349],
   [218,218,238,238,277,278,349],
   [218,218,238,238,278,278,348],
   [218,218,238,238,278,278,349],
   [218,218,238,239,278,278,349],
   [218,218,239,239,256,299,349],
   [218,218,239,239,266,289,349],
   [218,218,239,239,267,288,349],
   [218,218,239,239,267,289,349],
   [218,218,239,239,277,278,349],
   [218,218,239,239,278,278,348],
   [218,218,239,239,278,278,349],
   [227,228,228,228,278,278,349],
   [228,228,228,228,267,288,349],
   [228,228,228,228,277,278,349],
   [228,228,228,228,278,278,348],
   [228,228,228,228,278,278,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1671232 : (shape1671232.valid && moves1671232.all (supports shape1671232)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1671232a : checkPart shape1671232 cards405 moves1671232 book1671232 ((quartets shape1671232).take 15) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1671232b : checkPart shape1671232 cards405 moves1671232 book1671232 ((quartets shape1671232).drop 15) = true := by decide +kernel

lemma scan1671232 : checkPart shape1671232 cards405 moves1671232 book1671232 (quartets shape1671232) = true :=
  partition_quartets shape1671232 cards405 moves1671232 book1671232 (quartets shape1671232) 15 scan1671232a scan1671232b

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671232 : closed 4 book1671232 = true := by decide +kernel

lemma done1671232 : eliminated 1671232 :=
  eliminateCard (G := shape1671232) (cs := cards405) (ps := moves1671232) (book := book1671232)
    safe405 ok1671232 scan1671232 clear1671232

def shape1671234 : Diagram := ⟨70944282526854,4,1671234,6⟩

def moves1671234 : List Pairing := [[(0,1),(2,3),(4,5)]]

def book1671234 : List (List ℕ) :=
  [[206,218,218,239,239,299,299],
   [206,228,228,228,228,299,299],
   [207,217,217,239,239,299,299],
   [207,217,218,239,239,299,299],
   [207,218,218,238,238,299,299],
   [207,218,218,238,239,299,299],
   [207,218,218,239,239,298,299],
   [207,218,218,239,239,299,299],
   [207,228,228,228,228,299,299],
   [216,218,218,239,239,289,289],
   [217,218,218,239,239,289,289],
   [218,218,218,239,239,288,288],
   [218,218,218,239,239,289,289],
   [218,218,228,239,239,278,278],
   [218,228,228,229,229,289,289],
   [228,228,228,228,228,278,278]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1671234 : (shape1671234.valid && moves1671234.all (supports shape1671234)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1671234 : checkPart shape1671234 cards406 moves1671234 book1671234 (quartets shape1671234) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1671234 : closed 4 book1671234 = true := by decide +kernel

lemma done1671234 : eliminated 1671234 :=
  eliminateCard (G := shape1671234) (cs := cards406) (ps := moves1671234) (book := book1671234)
    safe406 ok1671234 scan1671234 clear1671234

def shape1703936 : Diagram := ⟨2113678,6,1703936,3⟩

def moves1703936 : List Pairing := [[(0,1)]]

def book1703936 : List (List ℕ) :=
  [[167,288,288,288,349,349,349],
   [168,287,288,288,349,349,349],
   [168,288,288,288,348,349,349],
   [168,288,288,288,349,349,349],
   [175,278,278,278,349,349,349],
   [176,277,277,277,349,349,349],
   [176,277,278,278,349,349,349],
   [176,278,278,278,348,349,349],
   [176,278,278,278,349,349,349],
   [177,277,277,277,349,349,349],
   [177,278,278,278,349,349,349],
   [178,277,277,277,349,349,349],
   [188,267,267,267,349,349,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1703936 : (shape1703936.valid && moves1703936.all (supports shape1703936)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1703936 : checkPart shape1703936 cards603 moves1703936 book1703936 (quartets shape1703936) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1703936 : closed 6 book1703936 = true := by decide +kernel

lemma done1703936 : eliminated 1703936 :=
  eliminateCard (G := shape1703936) (cs := cards603) (ps := moves1703936) (book := book1703936)
    safe603 ok1703936 scan1703936 clear1703936

def shape1704000 : Diagram := ⟨558347862158,5,1704000,4⟩

def moves1704000 : List Pairing := [[(0,1),(4,5)]]

def book1704000 : List (List ℕ) :=
  [[156,278,278,299,299,299,349],
   [157,266,289,299,299,299,349],
   [157,267,288,299,299,299,349],
   [157,277,278,299,299,299,349],
   [157,278,278,298,299,299,349],
   [157,278,278,299,299,299,348],
   [157,278,278,299,299,299,349],
   [158,265,289,299,299,299,349],
   [158,266,288,299,299,299,349],
   [158,266,289,298,299,299,349],
   [158,266,289,299,299,299,348],
   [158,266,289,299,299,299,349],
   [158,267,287,299,299,299,349],
   [158,267,288,298,299,299,349],
   [158,267,288,299,299,299,348],
   [158,267,288,299,299,299,349],
   [158,276,278,299,299,299,349],
   [158,277,277,299,299,299,349],
   [158,277,278,298,299,299,349],
   [158,277,278,299,299,299,348],
   [158,277,278,299,299,299,349],
   [158,278,278,297,299,299,349],
   [158,278,278,298,298,299,349],
   [158,278,278,298,299,299,348],
   [158,278,278,298,299,299,349],
   [158,278,278,299,299,299,347],
   [158,278,278,299,299,299,348],
   [158,278,278,299,299,299,349],
   [166,278,278,289,289,289,349],
   [168,267,288,288,288,288,349],
   [168,277,278,288,288,288,349],
   [177,277,278,278,278,278,349],
   [177,278,278,278,278,278,349],
   [178,267,278,278,278,288,349],
   [178,277,278,278,278,278,349],
   [178,278,278,278,278,278,348],
   [178,278,278,278,278,278,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1704000 : (shape1704000.valid && moves1704000.all (supports shape1704000)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1704000 : checkPart shape1704000 cards504 moves1704000 book1704000 (quartets shape1704000) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1704000 : closed 5 book1704000 = true := by decide +kernel

lemma done1704000 : eliminated 1704000 :=
  eliminateCard (G := shape1704000) (cs := cards504) (ps := moves1704000) (book := book1704000)
    safe504 ok1704000 scan1704000 clear1704000

def shape1704002 : Diagram := ⟨70944271909006,5,1704002,5⟩

def moves1704002 : List Pairing := [[(0,1),(4,5)]]

def book1704002 : List (List ℕ) :=
  [[156,227,278,278,299,299,299],
   [157,217,289,289,299,299,299],
   [157,218,289,289,299,299,299],
   [157,226,278,278,299,299,299],
   [157,227,277,278,299,299,299],
   [157,227,278,278,298,299,299],
   [157,227,278,278,299,299,299],
   [157,228,277,277,299,299,299],
   [157,228,278,278,299,299,299],
   [157,238,267,267,299,299,299],
   [157,239,267,267,299,299,299],
   [158,216,289,289,299,299,299],
   [158,217,288,289,299,299,299],
   [158,217,289,289,298,299,299],
   [158,217,289,289,299,299,299],
   [158,218,288,288,299,299,299],
   [158,218,288,289,299,299,299],
   [158,218,289,289,298,299,299],
   [158,218,289,289,299,299,299],
   [158,226,278,278,299,299,299],
   [158,227,277,278,299,299,299],
   [158,227,278,278,298,299,299],
   [158,227,278,278,299,299,299],
   [158,228,277,277,299,299,299],
   [158,228,277,278,299,299,299],
   [158,228,278,278,298,299,299],
   [158,228,278,278,299,299,299],
   [158,238,267,267,299,299,299],
   [158,239,266,267,299,299,299],
   [158,239,267,267,298,299,299],
   [158,239,267,267,299,299,299],
   [166,207,289,289,289,299,299],
   [167,207,289,289,289,299,299],
   [167,217,289,289,289,289,289],
   [167,218,289,289,289,289,289],
   [168,207,289,289,289,299,299],
   [168,217,289,289,289,289,289],
   [168,218,288,289,289,289,289],
   [168,218,289,289,289,289,289],
   [168,228,278,278,288,288,288],
   [177,206,278,278,278,299,299],
   [178,206,278,278,278,299,299],
   [178,207,278,278,278,299,299],
   [178,228,278,278,278,278,278]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1704002 : (shape1704002.valid && moves1704002.all (supports shape1704002)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1704002 : checkPart shape1704002 cards505 moves1704002 book1704002 (quartets shape1704002) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1704002aa : closed 5 ((book1704002.take 34).take 18) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1704002ab : closed 5 ((book1704002.take 34).drop 18) = true := by decide +kernel

lemma clear1704002a : closed 5 (book1704002.take 34) = true :=
  partition_book 5 (book1704002.take 34) 18 clear1704002aa clear1704002ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1704002ba : closed 5 ((book1704002.drop 34).take 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1704002bb : closed 5 ((book1704002.drop 34).drop 3) = true := by decide +kernel

lemma clear1704002b : closed 5 (book1704002.drop 34) = true :=
  partition_book 5 (book1704002.drop 34) 3 clear1704002ba clear1704002bb

lemma clear1704002 : closed 5 book1704002 = true :=
  partition_book 5 book1704002 34 clear1704002a clear1704002b

lemma done1704002 : eliminated 1704002 :=
  eliminateCard (G := shape1704002) (cs := cards505) (ps := moves1704002) (book := book1704002)
    safe505 ok1704002 scan1704002 clear1704002

def shape1712128 : Diagram := ⟨538986638,5,1712128,4⟩

def moves1712128 : List Pairing := [[(0,2),(1,4)],
   [(0,1)]]

def book1712128 : List (List ℕ) :=
  [[156,228,278,299,299,349,349],
   [156,239,267,299,299,349,349],
   [157,206,299,299,299,349,349],
   [157,216,289,299,299,349,349],
   [157,217,288,299,299,349,349],
   [157,227,278,299,299,349,349],
   [157,228,277,299,299,349,349],
   [157,228,278,298,299,349,349],
   [157,228,278,299,299,348,349],
   [157,228,278,299,299,349,349],
   [157,238,267,299,299,349,349],
   [157,239,266,299,299,349,349],
   [157,239,267,298,299,349,349],
   [157,239,267,299,299,348,349],
   [157,239,267,299,299,349,349],
   [158,215,289,299,299,349,349],
   [158,216,288,299,299,349,349],
   [158,216,289,298,299,349,349],
   [158,216,289,299,299,348,349],
   [158,216,289,299,299,349,349],
   [158,226,278,299,299,349,349],
   [158,227,277,299,299,349,349],
   [158,227,278,298,299,349,349],
   [158,227,278,299,299,348,349],
   [158,227,278,299,299,349,349],
   [158,237,267,299,299,349,349],
   [158,238,266,299,299,349,349],
   [158,238,267,298,299,349,349],
   [158,238,267,299,299,348,349],
   [158,238,267,299,299,349,349],
   [165,207,289,289,299,349,349],
   [165,218,288,289,289,349,349],
   [165,239,267,289,289,349,349],
   [166,206,288,288,299,349,349],
   [166,207,289,289,299,349,349],
   [166,218,288,289,289,349,349],
   [166,228,278,289,289,349,349],
   [166,239,267,289,289,349,349],
   [167,205,288,288,299,349,349],
   [167,206,288,288,299,349,349],
   [167,216,288,288,288,349,349],
   [167,217,288,288,288,349,349],
   [167,226,278,288,288,349,349],
   [167,227,277,288,288,349,349],
   [167,228,277,288,288,349,349],
   [167,238,266,288,288,349,349],
   [167,238,267,288,288,349,349],
   [167,239,266,288,288,349,349],
   [167,239,267,288,288,349,349],
   [168,205,288,288,299,349,349],
   [168,216,288,288,288,349,349],
   [168,226,278,288,288,349,349],
   [168,227,277,288,288,349,349],
   [168,227,278,288,288,349,349],
   [168,228,278,288,288,349,349],
   [168,237,267,288,288,349,349],
   [168,238,266,288,288,349,349],
   [168,238,267,287,288,349,349],
   [168,238,267,288,288,348,349],
   [168,238,267,288,288,349,349],
   [168,239,267,288,288,349,349],
   [176,206,278,278,299,349,349],
   [177,206,278,278,299,349,349],
   [177,207,278,278,299,349,349],
   [177,217,278,278,288,349,349],
   [177,218,278,278,288,349,349],
   [177,227,278,278,278,349,349],
   [177,228,277,278,278,349,349],
   [178,207,278,278,299,349,349],
   [178,218,278,278,288,349,349],
   [178,228,278,278,278,349,349],
   [189,207,267,267,299,349,349],
   [189,218,267,267,288,349,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1712128 : (shape1712128.valid && moves1712128.all (supports shape1712128)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712128 : checkPart shape1712128 cards504 moves1712128 book1712128 (quartets shape1712128) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712128aa : closed 5 ((book1712128.take 36).take 11) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712128ab : closed 5 ((book1712128.take 36).drop 11) = true := by decide +kernel

lemma clear1712128a : closed 5 (book1712128.take 36) = true :=
  partition_book 5 (book1712128.take 36) 11 clear1712128aa clear1712128ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712128ba : closed 5 ((book1712128.drop 36).take 22) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712128bb : closed 5 ((book1712128.drop 36).drop 22) = true := by decide +kernel

lemma clear1712128b : closed 5 (book1712128.drop 36) = true :=
  partition_book 5 (book1712128.drop 36) 22 clear1712128ba clear1712128bb

lemma clear1712128 : closed 5 book1712128 = true :=
  partition_book 5 book1712128 36 clear1712128a clear1712128b

lemma done1712128 : eliminated 1712128 :=
  eliminateCard (G := shape1712128) (cs := cards504) (ps := moves1712128) (book := book1712128)
    safe504 ok1712128 scan1712128 clear1712128

def shape1712129 : Diagram := ⟨142937050597518,4,1712129,5⟩

def moves1712129 : List Pairing := [[(0,1),(5,6)],
   [(0,2),(1,4),(5,6)]]

def book1712129 : List (List ℕ) :=
  [[156,228,278,278,278,299,299],
   [157,227,278,278,278,299,299],
   [157,238,267,278,278,299,299],
   [157,249,256,278,278,299,299],
   [158,249,256,278,278,299,299],
   [178,228,278,278,278,278,278]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1712129 : (shape1712129.valid && moves1712129.all (supports shape1712129)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712129a : checkPart shape1712129 cards405 moves1712129 book1712129 ((quartets shape1712129).take 55) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712129b : checkPart shape1712129 cards405 moves1712129 book1712129 ((quartets shape1712129).drop 55) = true := by decide +kernel

lemma scan1712129 : checkPart shape1712129 cards405 moves1712129 book1712129 (quartets shape1712129) = true :=
  partition_quartets shape1712129 cards405 moves1712129 book1712129 (quartets shape1712129) 55 scan1712129a scan1712129b

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712129 : closed 4 book1712129 = true := by decide +kernel

lemma done1712129 : eliminated 1712129 :=
  eliminateCard (G := shape1712129) (cs := cards405) (ps := moves1712129) (book := book1712129)
    safe405 ok1712129 scan1712129 clear1712129

def shape1712192 : Diagram := ⟨558884735118,5,1712192,5⟩

def moves1712192 : List Pairing := [[(0,1),(4,5)],
   [(0,2),(1,4)]]

def book1712192 : List (List ℕ) :=
  [[156,227,228,278,299,299,349],
   [156,228,228,277,299,299,349],
   [157,217,239,289,299,299,349],
   [157,218,239,288,299,299,349],
   [157,218,239,289,299,299,349],
   [157,227,227,278,299,299,349],
   [157,227,228,277,299,299,349],
   [157,228,228,278,299,299,349],
   [158,217,238,289,299,299,349],
   [158,217,239,289,299,299,349],
   [158,218,238,288,299,299,349],
   [158,218,238,289,299,299,349],
   [158,218,239,288,299,299,349],
   [158,218,239,289,298,299,349],
   [158,218,239,289,299,299,348],
   [158,218,239,289,299,299,349],
   [158,227,228,278,299,299,349],
   [158,228,228,278,299,299,349],
   [166,218,239,288,289,289,349],
   [167,207,239,289,289,299,349],
   [167,217,239,289,289,289,349],
   [167,218,239,288,289,289,349],
   [167,218,239,289,289,289,349],
   [168,207,239,289,289,299,349],
   [168,217,239,289,289,289,349],
   [168,218,228,288,288,288,349],
   [168,218,228,289,289,289,349],
   [168,218,238,289,289,289,349],
   [168,218,239,288,288,288,349],
   [168,218,239,288,289,289,349],
   [168,218,239,289,289,289,348],
   [168,218,239,289,289,289,349],
   [168,228,228,278,288,288,349],
   [177,227,228,278,278,278,349],
   [177,228,228,278,278,278,349],
   [178,216,228,278,278,278,349],
   [178,217,228,278,278,278,349],
   [178,217,228,278,278,288,349],
   [178,218,228,278,278,278,349],
   [178,218,228,278,278,288,349],
   [178,227,228,278,278,278,349],
   [178,228,228,277,278,278,349],
   [178,228,228,278,278,278,348],
   [178,228,228,278,278,278,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1712192 : (shape1712192.valid && moves1712192.all (supports shape1712192)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712192 : checkPart shape1712192 cards505 moves1712192 book1712192 (quartets shape1712192) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712192aa : closed 5 ((book1712192.take 22).take 18) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712192aba : closed 5 (((book1712192.take 22).drop 18).take 2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712192abb : closed 5 (((book1712192.take 22).drop 18).drop 2) = true := by decide +kernel

lemma clear1712192ab : closed 5 ((book1712192.take 22).drop 18) = true :=
  partition_book 5 ((book1712192.take 22).drop 18) 2 clear1712192aba clear1712192abb

lemma clear1712192a : closed 5 (book1712192.take 22) = true :=
  partition_book 5 (book1712192.take 22) 18 clear1712192aa clear1712192ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712192baa : closed 5 (((book1712192.drop 22).take 3).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712192bab : closed 5 (((book1712192.drop 22).take 3).drop 1) = true := by decide +kernel

lemma clear1712192ba : closed 5 ((book1712192.drop 22).take 3) = true :=
  partition_book 5 ((book1712192.drop 22).take 3) 1 clear1712192baa clear1712192bab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712192bba : closed 5 (((book1712192.drop 22).drop 3).take 6) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712192bbb : closed 5 (((book1712192.drop 22).drop 3).drop 6) = true := by decide +kernel

lemma clear1712192bb : closed 5 ((book1712192.drop 22).drop 3) = true :=
  partition_book 5 ((book1712192.drop 22).drop 3) 6 clear1712192bba clear1712192bbb

lemma clear1712192b : closed 5 (book1712192.drop 22) = true :=
  partition_book 5 (book1712192.drop 22) 3 clear1712192ba clear1712192bb

lemma clear1712192 : closed 5 book1712192 = true :=
  partition_book 5 book1712192 22 clear1712192a clear1712192b

lemma done1712192 : eliminated 1712192 :=
  eliminateCard (G := shape1712192) (cs := cards505) (ps := moves1712192) (book := book1712192)
    safe505 ok1712192 scan1712192 clear1712192

def shape1712193 : Diagram := ⟨143495396345998,4,1712193,6⟩

def moves1712193 : List Pairing := [[(0,2),(1,4),(5,6)],
   [(0,1),(4,5)],
   [(0,1),(5,6)],
   [(0,2),(4,5)]]

def book1712193 : List (List ℕ) :=
  [[156,228,228,228,278,299,299],
   [157,217,228,238,278,299,299],
   [157,218,228,238,278,299,299],
   [157,218,228,239,278,299,299],
   [157,218,239,239,267,299,299],
   [157,227,228,228,278,299,299],
   [158,206,228,249,278,299,299],
   [158,207,227,249,278,299,299],
   [158,207,228,249,278,299,299],
   [158,218,218,239,289,299,299],
   [158,218,228,237,278,299,299],
   [158,218,228,238,278,299,299],
   [158,218,238,239,267,299,299],
   [168,218,218,239,289,289,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1712193 : (shape1712193.valid && moves1712193.all (supports shape1712193)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712193 : checkPart shape1712193 cards406 moves1712193 book1712193 (quartets shape1712193) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712193 : closed 4 book1712193 = true := by decide +kernel

lemma done1712193 : eliminated 1712193 :=
  eliminateCard (G := shape1712193) (cs := cards406) (ps := moves1712193) (book := book1712193)
    safe406 ok1712193 scan1712193 clear1712193

def shape1712194 : Diagram := ⟨70944808781966,5,1712194,6⟩

def moves1712194 : List Pairing := [[(0,1),(4,5)],
   [(0,2),(1,4)]]

def book1712194 : List (List ℕ) :=
  [[156,178,228,278,278,299,299],
   [157,168,239,289,289,299,299],
   [157,178,227,278,278,299,299],
   [158,167,239,289,289,299,299],
   [158,168,238,289,289,299,299],
   [158,168,239,288,289,299,299],
   [158,168,239,289,289,298,299],
   [158,168,239,289,289,299,299],
   [168,168,228,289,289,289,289],
   [168,168,239,289,289,289,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1712194 : (shape1712194.valid && moves1712194.all (supports shape1712194)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712194 : checkPart shape1712194 cards506 moves1712194 book1712194 (quartets shape1712194) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712194 : closed 5 book1712194 = true := by decide +kernel

lemma done1712194 : eliminated 1712194 :=
  eliminateCard (G := shape1712194) (cs := cards506) (ps := moves1712194) (book := book1712194)
    safe506 ok1712194 scan1712194 clear1712194

def shape1712384 : Diagram := ⟨137978464398,4,1712384,5⟩

def moves1712384 : List Pairing := [[(0,1),(2,5)],
   [(0,3),(1,4),(2,5)],
   [(0,2),(1,4)]]

def book1712384 : List (List ℕ) :=
  [[156,228,228,278,278,299,349],
   [158,218,218,289,289,299,349],
   [167,228,228,278,278,288,349],
   [168,218,218,289,289,289,349],
   [168,228,228,278,278,288,349],
   [177,228,228,278,278,278,349],
   [178,206,228,278,278,299,349],
   [178,217,228,278,278,288,349],
   [178,218,218,278,288,288,349],
   [178,218,228,278,278,288,349],
   [178,227,228,278,278,278,349],
   [178,228,228,277,278,278,349],
   [178,228,228,278,278,278,348],
   [178,228,228,278,278,278,349],
   [189,207,207,267,299,299,349],
   [189,207,218,267,288,299,349],
   [189,218,218,267,288,288,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1712384 : (shape1712384.valid && moves1712384.all (supports shape1712384)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712384a : checkPart shape1712384 cards405 moves1712384 book1712384 ((quartets shape1712384).take 33) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712384b : checkPart shape1712384 cards405 moves1712384 book1712384 ((quartets shape1712384).drop 33) = true := by decide +kernel

lemma scan1712384 : checkPart shape1712384 cards405 moves1712384 book1712384 (quartets shape1712384) = true :=
  partition_quartets shape1712384 cards405 moves1712384 book1712384 (quartets shape1712384) 33 scan1712384a scan1712384b

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712384 : closed 4 book1712384 = true := by decide +kernel

lemma done1712384 : eliminated 1712384 :=
  eliminateCard (G := shape1712384) (cs := cards405) (ps := moves1712384) (book := book1712384)
    safe405 ok1712384 scan1712384 clear1712384

def shape1712386 : Diagram := ⟨70523902511246,4,1712386,6⟩

def moves1712386 : List Pairing := [[(0,1),(2,5),(4,6)],
   [(0,2),(1,4)],
   [(0,3),(2,5),(4,6)],
   [(0,3),(1,4),(2,5)]]

def book1712386 : List (List ℕ) :=
  [[158,218,218,239,289,289,299],
   [168,218,218,239,289,289,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1712386 : (shape1712386.valid && moves1712386.all (supports shape1712386)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712386 : checkPart shape1712386 cards406 moves1712386 book1712386 (quartets shape1712386) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712386 : closed 4 book1712386 = true := by decide +kernel

lemma done1712386 : eliminated 1712386 :=
  eliminateCard (G := shape1712386) (cs := cards406) (ps := moves1712386) (book := book1712386)
    safe406 ok1712386 scan1712386 clear1712386

def shape1712387 : Diagram := ⟨213460414122126,4,1712387,7⟩

def moves1712387 : List Pairing := [[(0,1),(2,5),(4,6)],
   [(0,3),(2,5),(4,6)],
   [(0,2),(1,4),(5,6)]]

def book1712387 : List (List ℕ) :=
  [[157,218,218,239,239,239,299],
   [158,218,218,218,239,239,299],
   [158,218,218,239,239,239,299]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1712387 : (shape1712387.valid && moves1712387.all (supports shape1712387)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712387 : checkPart shape1712387 cards407 moves1712387 book1712387 (quartets shape1712387) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712387 : closed 4 book1712387 = true := by decide +kernel

lemma done1712387 : eliminated 1712387 :=
  eliminateCard (G := shape1712387) (cs := cards407) (ps := moves1712387) (book := book1712387)
    safe407 ok1712387 scan1712387 clear1712387

def shape1712388 : Diagram := ⟨35322484770958,4,1712388,6⟩

def moves1712388 : List Pairing := [[(0,1),(2,5),(3,6)],
   [(1,4),(2,5),(3,6)]]

def book1712388 : List (List ℕ) :=
  [[189,207,207,218,288,299,299],
   [189,207,218,218,288,288,299],
   [189,218,218,218,289,289,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1712388 : (shape1712388.valid && moves1712388.all (supports shape1712388)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712388a : checkPart shape1712388 cards406 moves1712388 book1712388 ((quartets shape1712388).take 184) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712388b : checkPart shape1712388 cards406 moves1712388 book1712388 ((quartets shape1712388).drop 184) = true := by decide +kernel

lemma scan1712388 : checkPart shape1712388 cards406 moves1712388 book1712388 (quartets shape1712388) = true :=
  partition_quartets shape1712388 cards406 moves1712388 book1712388 (quartets shape1712388) 184 scan1712388a scan1712388b

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712388 : closed 4 book1712388 = true := by decide +kernel

lemma done1712388 : eliminated 1712388 :=
  eliminateCard (G := shape1712388) (cs := cards406) (ps := moves1712388) (book := book1712388)
    safe406 ok1712388 scan1712388 clear1712388

def shape1712448 : Diagram := ⟨696324212878,4,1712448,6⟩

def moves1712448 : List Pairing := [[(0,3),(1,4),(2,5)],
   [(0,1),(4,5)],
   [(0,2),(4,5)],
   [(0,1),(2,5)],
   [(0,2),(1,4)]]

def book1712448 : List (List ℕ) :=
  [[156,228,228,228,228,299,349],
   [157,217,218,239,239,299,349],
   [157,218,228,228,239,299,349],
   [158,218,218,239,239,299,349],
   [168,218,228,228,228,288,349],
   [178,218,218,218,239,278,349],
   [178,218,218,228,228,278,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1712448 : (shape1712448.valid && moves1712448.all (supports shape1712448)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712448 : checkPart shape1712448 cards406 moves1712448 book1712448 (quartets shape1712448) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712448 : closed 4 book1712448 = true := by decide +kernel

lemma done1712448 : eliminated 1712448 :=
  eliminateCard (G := shape1712448) (cs := cards406) (ps := moves1712448) (book := book1712448)
    safe406 ok1712448 scan1712448 clear1712448

def shape1712450 : Diagram := ⟨71082248259726,4,1712450,7⟩

def moves1712450 : List Pairing := [[(0,1),(2,5),(4,6)],
   [(0,3),(1,4),(2,5)],
   [(0,3),(2,5),(4,6)]]

def book1712450 : List (List ℕ) :=
  [[158,158,218,239,249,299,299],
   [158,168,218,239,239,289,299]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1712450 : (shape1712450.valid && moves1712450.all (supports shape1712450)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712450 : checkPart shape1712450 cards407 moves1712450 book1712450 (quartets shape1712450) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712450 : closed 4 book1712450 = true := by decide +kernel

lemma done1712450 : eliminated 1712450 :=
  eliminateCard (G := shape1712450) (cs := cards407) (ps := moves1712450) (book := book1712450)
    safe407 ok1712450 scan1712450 clear1712450

def shape1712452 : Diagram := ⟨35880830519438,3,1712452,7⟩

def moves1712452 : List Pairing := []

def book1712452 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1712452 : (shape1712452.valid && moves1712452.all (supports shape1712452)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712452a : checkPart shape1712452 cards307 moves1712452 book1712452 ((quartets shape1712452).take 165) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712452b : checkPart shape1712452 cards307 moves1712452 book1712452 ((quartets shape1712452).drop 165) = true := by decide +kernel

lemma scan1712452 : checkPart shape1712452 cards307 moves1712452 book1712452 (quartets shape1712452) = true :=
  partition_quartets shape1712452 cards307 moves1712452 book1712452 (quartets shape1712452) 165 scan1712452a scan1712452b

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712452 : closed 3 book1712452 = true := by decide +kernel

lemma done1712452 : eliminated 1712452 :=
  eliminateCard (G := shape1712452) (cs := cards307) (ps := moves1712452) (book := book1712452)
    safe307 ok1712452 scan1712452 clear1712452

def shape1712454 : Diagram := ⟨106266754566286,3,1712454,8⟩

def moves1712454 : List Pairing := []

def book1712454 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1712454 : (shape1712454.valid && moves1712454.all (supports shape1712454)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712454 : checkPart shape1712454 cards308 moves1712454 book1712454 (quartets shape1712454) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712454 : closed 3 book1712454 = true := by decide +kernel

lemma done1712454 : eliminated 1712454 :=
  eliminateCard (G := shape1712454) (cs := cards308) (ps := moves1712454) (book := book1712454)
    safe308 ok1712454 scan1712454 clear1712454

def shape1712640 : Diagram := ⟨69258467470,5,1712640,5⟩

def moves1712640 : List Pairing := [[(0,2),(1,4)],
   [(0,1)]]

def book1712640 : List (List ℕ) :=
  [[156,168,288,288,299,299,349],
   [156,177,278,278,299,299,349],
   [157,165,289,289,299,299,349],
   [157,166,289,289,299,299,349],
   [157,167,288,288,299,299,349],
   [157,167,289,289,299,299,349],
   [157,168,288,288,299,299,349],
   [157,168,289,289,299,299,349],
   [157,176,278,278,299,299,349],
   [157,177,277,278,299,299,349],
   [157,177,278,278,298,299,349],
   [157,177,278,278,299,299,348],
   [157,177,278,278,299,299,349],
   [157,178,277,277,299,299,349],
   [157,178,278,278,299,299,349],
   [157,188,267,267,299,299,349],
   [157,189,267,267,299,299,349],
   [158,165,288,289,299,299,349],
   [158,165,289,289,298,299,349],
   [158,165,289,289,299,299,348],
   [158,165,289,289,299,299,349],
   [158,166,288,289,299,299,349],
   [158,166,289,289,298,299,349],
   [158,166,289,289,299,299,348],
   [158,166,289,289,299,299,349],
   [158,167,288,289,299,299,349],
   [158,167,289,289,298,299,349],
   [158,167,289,289,299,299,348],
   [158,167,289,289,299,299,349],
   [158,168,288,289,299,299,349],
   [158,168,289,289,298,299,349],
   [158,168,289,289,299,299,348],
   [158,168,289,289,299,299,349],
   [158,176,278,278,299,299,349],
   [158,177,277,278,299,299,349],
   [158,177,278,278,298,299,349],
   [158,177,278,278,299,299,348],
   [158,177,278,278,299,299,349],
   [158,178,277,278,299,299,349],
   [158,178,278,278,298,299,349],
   [158,178,278,278,299,299,348],
   [158,178,278,278,299,299,349],
   [158,188,267,267,299,299,349],
   [158,189,267,267,299,299,349],
   [166,167,288,288,288,288,349],
   [167,167,287,288,288,288,349],
   [167,167,288,288,288,288,348],
   [167,167,288,288,288,288,349],
   [167,167,289,289,289,289,349],
   [167,168,288,288,288,288,349],
   [167,168,289,289,289,289,349],
   [167,177,278,278,288,288,349],
   [168,168,288,289,289,289,349],
   [168,168,289,289,289,289,348],
   [168,168,289,289,289,289,349],
   [168,177,278,278,288,288,349],
   [168,178,278,278,288,288,349],
   [177,177,278,278,278,278,349],
   [177,178,278,278,278,278,349],
   [178,178,277,278,278,278,349],
   [178,178,278,278,278,278,348],
   [178,178,278,278,278,278,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1712640 : (shape1712640.valid && moves1712640.all (supports shape1712640)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712640 : checkPart shape1712640 cards505 moves1712640 book1712640 (quartets shape1712640) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712640aa : closed 5 ((book1712640.take 35).take 9) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712640ab : closed 5 ((book1712640.take 35).drop 9) = true := by decide +kernel

lemma clear1712640a : closed 5 (book1712640.take 35) = true :=
  partition_book 5 (book1712640.take 35) 9 clear1712640aa clear1712640ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712640ba : closed 5 ((book1712640.drop 35).take 16) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712640bb : closed 5 ((book1712640.drop 35).drop 16) = true := by decide +kernel

lemma clear1712640b : closed 5 (book1712640.drop 35) = true :=
  partition_book 5 (book1712640.drop 35) 16 clear1712640ba clear1712640bb

lemma clear1712640 : closed 5 book1712640 = true :=
  partition_book 5 book1712640 35 clear1712640a clear1712640b

lemma done1712640 : eliminated 1712640 :=
  eliminateCard (G := shape1712640) (cs := cards505) (ps := moves1712640) (book := book1712640)
    safe505 ok1712640 scan1712640 clear1712640

def shape1712648 : Diagram := ⟨17661445560462,4,1712648,6⟩

def moves1712648 : List Pairing := [[(0,2),(1,4)],
   [(0,3),(1,4),(2,6)],
   [(0,1),(2,6)]]

def book1712648 : List (List ℕ) :=
  [[156,157,228,278,299,299,299],
   [156,178,228,278,278,299,299],
   [157,167,228,278,288,299,299],
   [157,177,228,278,278,299,299],
   [157,178,206,278,299,299,299],
   [157,178,217,278,288,299,299],
   [157,178,218,278,288,299,299],
   [157,178,227,278,278,299,299],
   [157,178,228,277,278,299,299],
   [157,178,228,278,278,298,299],
   [157,178,228,278,278,299,299],
   [157,189,218,267,288,299,299],
   [158,168,218,289,289,289,299],
   [158,168,218,289,289,299,299],
   [158,177,207,278,299,299,299],
   [158,177,218,278,288,299,299],
   [158,177,228,278,278,299,299],
   [158,178,207,278,299,299,299],
   [158,178,218,278,288,299,299],
   [158,178,228,278,278,299,299],
   [158,188,218,267,288,299,299],
   [158,189,207,267,299,299,299],
   [158,189,218,267,288,299,299],
   [167,178,228,278,278,288,288],
   [168,168,218,289,289,289,289],
   [168,178,228,278,278,288,288]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1712648 : (shape1712648.valid && moves1712648.all (supports shape1712648)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712648 : checkPart shape1712648 cards406 moves1712648 book1712648 (quartets shape1712648) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712648 : closed 4 book1712648 = true := by decide +kernel

lemma done1712648 : eliminated 1712648 :=
  eliminateCard (G := shape1712648) (cs := cards406) (ps := moves1712648) (book := book1712648)
    safe406 ok1712648 scan1712648 clear1712648

def shape1712650 : Diagram := ⟨88047369607310,4,1712650,7⟩

def moves1712650 : List Pairing := [[(0,2),(1,5),(4,6)],
   [(0,3),(1,4),(2,6)],
   [(0,1),(4,6)]]

def book1712650 : List (List ℕ) :=
  [[158,168,218,239,239,289,299]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1712650 : (shape1712650.valid && moves1712650.all (supports shape1712650)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1712650 : checkPart shape1712650 cards407 moves1712650 book1712650 (quartets shape1712650) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1712650 : closed 4 book1712650 = true := by decide +kernel

lemma done1712650 : eliminated 1712650 :=
  eliminateCard (G := shape1712650) (cs := cards407) (ps := moves1712650) (book := book1712650)
    safe407 ok1712650 scan1712650 clear1712650

def shape1716224 : Diagram := ⟨1612990606,5,1716224,5⟩

def moves1716224 : List Pairing := [[(0,1),(2,4)]]

def book1716224 : List (List ℕ) :=
  [[155,228,228,228,299,349,349],
   [156,218,239,239,299,349,349],
   [156,227,228,228,299,349,349],
   [156,228,228,228,298,349,349],
   [156,228,228,228,299,348,349],
   [156,228,228,228,299,349,349],
   [157,217,239,239,299,349,349],
   [157,218,238,239,299,349,349],
   [157,218,239,239,298,349,349],
   [157,218,239,239,299,348,349],
   [157,218,239,239,299,349,349],
   [157,227,227,228,299,349,349],
   [157,228,228,228,299,349,349],
   [158,217,239,239,299,349,349],
   [158,218,238,238,299,349,349],
   [158,218,238,239,299,349,349],
   [158,218,239,239,298,349,349],
   [158,218,239,239,299,348,349],
   [158,218,239,239,299,349,349],
   [158,228,228,228,299,349,349],
   [158,228,228,229,299,349,349],
   [165,217,239,239,289,349,349],
   [165,218,239,239,289,349,349],
   [166,217,239,239,288,349,349],
   [166,217,239,239,289,349,349],
   [166,218,218,239,289,349,349],
   [166,218,238,239,289,349,349],
   [166,218,239,239,288,349,349],
   [166,218,239,239,289,348,349],
   [166,218,239,239,289,349,349],
   [166,227,228,228,288,349,349],
   [166,228,228,228,288,349,349],
   [167,216,239,239,288,349,349],
   [167,217,238,239,288,349,349],
   [167,217,239,239,287,349,349],
   [167,217,239,239,288,348,349],
   [167,217,239,239,288,349,349],
   [167,217,239,239,289,349,349],
   [167,218,218,239,289,349,349],
   [167,218,238,238,288,349,349],
   [167,218,238,239,288,349,349],
   [167,218,238,239,289,349,349],
   [167,218,239,239,287,349,349],
   [167,218,239,239,288,348,349],
   [167,218,239,239,288,349,349],
   [167,218,239,239,289,348,349],
   [167,218,239,239,289,349,349],
   [167,227,227,227,288,349,349],
   [167,227,227,228,288,349,349],
   [167,227,228,228,288,349,349],
   [167,228,228,228,287,349,349],
   [167,228,228,228,288,348,349],
   [167,228,228,228,288,349,349],
   [167,228,229,229,289,349,349],
   [168,216,239,239,288,349,349],
   [168,217,238,238,288,349,349],
   [168,217,238,239,288,349,349],
   [168,217,239,239,287,349,349],
   [168,217,239,239,288,348,349],
   [168,217,239,239,288,349,349],
   [168,217,239,239,289,349,349],
   [168,218,218,239,289,349,349],
   [168,218,237,238,288,349,349],
   [168,218,237,239,288,349,349],
   [168,218,238,238,287,349,349],
   [168,218,238,238,288,348,349],
   [168,218,238,238,288,349,349],
   [168,218,238,239,287,349,349],
   [168,218,238,239,288,348,349],
   [168,218,238,239,288,349,349],
   [168,218,238,239,289,349,349],
   [168,218,239,239,286,349,349],
   [168,218,239,239,287,348,349],
   [168,218,239,239,287,349,349],
   [168,218,239,239,288,347,349],
   [168,218,239,239,288,348,348],
   [168,218,239,239,288,348,349],
   [168,218,239,239,288,349,349],
   [168,218,239,239,289,348,349],
   [168,218,239,239,289,349,349],
   [168,227,227,228,288,349,349],
   [168,228,228,228,288,349,349],
   [168,228,228,229,289,349,349],
   [176,218,218,238,278,349,349],
   [176,227,228,228,278,349,349],
   [176,228,228,228,278,349,349],
   [177,217,217,238,278,349,349],
   [177,218,218,238,278,349,349],
   [177,218,218,239,278,349,349],
   [177,226,228,228,277,349,349],
   [177,227,228,228,277,349,349],
   [177,227,228,228,278,349,349],
   [177,228,228,228,277,349,349],
   [177,228,228,228,278,348,349],
   [177,228,228,228,278,349,349],
   [178,217,217,239,278,349,349],
   [178,217,218,238,278,349,349],
   [178,217,218,239,278,349,349],
   [178,218,218,237,278,349,349],
   [178,218,218,238,277,349,349],
   [178,218,218,238,278,348,349],
   [178,218,218,238,278,349,349],
   [178,218,218,239,277,349,349],
   [178,218,218,239,278,348,349],
   [178,218,218,239,278,349,349],
   [178,227,227,228,277,349,349],
   [178,227,228,228,277,349,349],
   [178,228,228,228,276,349,349],
   [178,228,228,228,277,348,349],
   [178,228,228,228,277,349,349],
   [178,228,228,228,278,349,349],
   [178,228,229,229,278,349,349],
   [179,228,228,228,277,349,349],
   [187,218,218,238,267,349,349],
   [188,217,218,238,267,349,349],
   [188,218,218,237,267,349,349],
   [188,218,218,238,266,349,349],
   [188,218,218,238,267,348,349],
   [188,218,218,238,267,349,349],
   [188,218,218,239,267,349,349],
   [189,207,207,249,267,349,349],
   [189,217,217,238,266,349,349],
   [189,217,217,239,267,349,349],
   [189,217,218,238,267,349,349],
   [189,217,218,239,267,349,349],
   [189,218,218,237,267,349,349],
   [189,218,218,238,266,349,349],
   [189,218,218,238,267,348,349],
   [189,218,218,238,267,349,349],
   [189,218,218,239,266,349,349],
   [189,218,218,239,267,348,349],
   [189,218,218,239,267,349,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716224 : (shape1716224.valid && moves1716224.all (supports shape1716224)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716224 : checkPart shape1716224 cards505 moves1716224 book1716224 (quartets shape1716224) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224aaaaaa : closed 5 ((((((book1716224.take 56).take 34).take 21).take 12).take 7).take 6) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224aaaaab : closed 5 ((((((book1716224.take 56).take 34).take 21).take 12).take 7).drop 6) = true := by decide +kernel

lemma clear1716224aaaaa : closed 5 (((((book1716224.take 56).take 34).take 21).take 12).take 7) = true :=
  partition_book 5 (((((book1716224.take 56).take 34).take 21).take 12).take 7) 6 clear1716224aaaaaa clear1716224aaaaab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224aaaab : closed 5 (((((book1716224.take 56).take 34).take 21).take 12).drop 7) = true := by decide +kernel

lemma clear1716224aaaa : closed 5 ((((book1716224.take 56).take 34).take 21).take 12) = true :=
  partition_book 5 ((((book1716224.take 56).take 34).take 21).take 12) 7 clear1716224aaaaa clear1716224aaaab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224aaaba : closed 5 (((((book1716224.take 56).take 34).take 21).drop 12).take 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224aaabb : closed 5 (((((book1716224.take 56).take 34).take 21).drop 12).drop 4) = true := by decide +kernel

lemma clear1716224aaab : closed 5 ((((book1716224.take 56).take 34).take 21).drop 12) = true :=
  partition_book 5 ((((book1716224.take 56).take 34).take 21).drop 12) 4 clear1716224aaaba clear1716224aaabb

lemma clear1716224aaa : closed 5 (((book1716224.take 56).take 34).take 21) = true :=
  partition_book 5 (((book1716224.take 56).take 34).take 21) 12 clear1716224aaaa clear1716224aaab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224aabaaa : closed 5 ((((((book1716224.take 56).take 34).drop 21).take 8).take 4).take 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224aabaab : closed 5 ((((((book1716224.take 56).take 34).drop 21).take 8).take 4).drop 3) = true := by decide +kernel

lemma clear1716224aabaa : closed 5 (((((book1716224.take 56).take 34).drop 21).take 8).take 4) = true :=
  partition_book 5 (((((book1716224.take 56).take 34).drop 21).take 8).take 4) 3 clear1716224aabaaa clear1716224aabaab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224aabab : closed 5 (((((book1716224.take 56).take 34).drop 21).take 8).drop 4) = true := by decide +kernel

lemma clear1716224aaba : closed 5 ((((book1716224.take 56).take 34).drop 21).take 8) = true :=
  partition_book 5 ((((book1716224.take 56).take 34).drop 21).take 8) 4 clear1716224aabaa clear1716224aabab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224aabbaa : closed 5 ((((((book1716224.take 56).take 34).drop 21).drop 8).take 4).take 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224aabbab : closed 5 ((((((book1716224.take 56).take 34).drop 21).drop 8).take 4).drop 3) = true := by decide +kernel

lemma clear1716224aabba : closed 5 (((((book1716224.take 56).take 34).drop 21).drop 8).take 4) = true :=
  partition_book 5 (((((book1716224.take 56).take 34).drop 21).drop 8).take 4) 3 clear1716224aabbaa clear1716224aabbab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224aabbb : closed 5 (((((book1716224.take 56).take 34).drop 21).drop 8).drop 4) = true := by decide +kernel

lemma clear1716224aabb : closed 5 ((((book1716224.take 56).take 34).drop 21).drop 8) = true :=
  partition_book 5 ((((book1716224.take 56).take 34).drop 21).drop 8) 4 clear1716224aabba clear1716224aabbb

lemma clear1716224aab : closed 5 (((book1716224.take 56).take 34).drop 21) = true :=
  partition_book 5 (((book1716224.take 56).take 34).drop 21) 8 clear1716224aaba clear1716224aabb

lemma clear1716224aa : closed 5 ((book1716224.take 56).take 34) = true :=
  partition_book 5 ((book1716224.take 56).take 34) 21 clear1716224aaa clear1716224aab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224abaaa : closed 5 (((((book1716224.take 56).drop 34).take 7).take 3).take 2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224abaab : closed 5 (((((book1716224.take 56).drop 34).take 7).take 3).drop 2) = true := by decide +kernel

lemma clear1716224abaa : closed 5 ((((book1716224.take 56).drop 34).take 7).take 3) = true :=
  partition_book 5 ((((book1716224.take 56).drop 34).take 7).take 3) 2 clear1716224abaaa clear1716224abaab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224ababa : closed 5 (((((book1716224.take 56).drop 34).take 7).drop 3).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224ababb : closed 5 (((((book1716224.take 56).drop 34).take 7).drop 3).drop 1) = true := by decide +kernel

lemma clear1716224abab : closed 5 ((((book1716224.take 56).drop 34).take 7).drop 3) = true :=
  partition_book 5 ((((book1716224.take 56).drop 34).take 7).drop 3) 1 clear1716224ababa clear1716224ababb

lemma clear1716224aba : closed 5 (((book1716224.take 56).drop 34).take 7) = true :=
  partition_book 5 (((book1716224.take 56).drop 34).take 7) 3 clear1716224abaa clear1716224abab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224abbaa : closed 5 (((((book1716224.take 56).drop 34).drop 7).take 11).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224abbaba : closed 5 ((((((book1716224.take 56).drop 34).drop 7).take 11).drop 5).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224abbabb : closed 5 ((((((book1716224.take 56).drop 34).drop 7).take 11).drop 5).drop 1) = true := by decide +kernel

lemma clear1716224abbab : closed 5 (((((book1716224.take 56).drop 34).drop 7).take 11).drop 5) = true :=
  partition_book 5 (((((book1716224.take 56).drop 34).drop 7).take 11).drop 5) 1 clear1716224abbaba clear1716224abbabb

lemma clear1716224abba : closed 5 ((((book1716224.take 56).drop 34).drop 7).take 11) = true :=
  partition_book 5 ((((book1716224.take 56).drop 34).drop 7).take 11) 5 clear1716224abbaa clear1716224abbab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224abbba : closed 5 (((((book1716224.take 56).drop 34).drop 7).drop 11).take 2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224abbbba : closed 5 ((((((book1716224.take 56).drop 34).drop 7).drop 11).drop 2).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224abbbbb : closed 5 ((((((book1716224.take 56).drop 34).drop 7).drop 11).drop 2).drop 1) = true := by decide +kernel

lemma clear1716224abbbb : closed 5 (((((book1716224.take 56).drop 34).drop 7).drop 11).drop 2) = true :=
  partition_book 5 (((((book1716224.take 56).drop 34).drop 7).drop 11).drop 2) 1 clear1716224abbbba clear1716224abbbbb

lemma clear1716224abbb : closed 5 ((((book1716224.take 56).drop 34).drop 7).drop 11) = true :=
  partition_book 5 ((((book1716224.take 56).drop 34).drop 7).drop 11) 2 clear1716224abbba clear1716224abbbb

lemma clear1716224abb : closed 5 (((book1716224.take 56).drop 34).drop 7) = true :=
  partition_book 5 (((book1716224.take 56).drop 34).drop 7) 11 clear1716224abba clear1716224abbb

lemma clear1716224ab : closed 5 ((book1716224.take 56).drop 34) = true :=
  partition_book 5 ((book1716224.take 56).drop 34) 7 clear1716224aba clear1716224abb

lemma clear1716224a : closed 5 (book1716224.take 56) = true :=
  partition_book 5 (book1716224.take 56) 34 clear1716224aa clear1716224ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224baaaa : closed 5 (((((book1716224.drop 56).take 24).take 4).take 3).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224baaaba : closed 5 ((((((book1716224.drop 56).take 24).take 4).take 3).drop 1).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224baaabb : closed 5 ((((((book1716224.drop 56).take 24).take 4).take 3).drop 1).drop 1) = true := by decide +kernel

lemma clear1716224baaab : closed 5 (((((book1716224.drop 56).take 24).take 4).take 3).drop 1) = true :=
  partition_book 5 (((((book1716224.drop 56).take 24).take 4).take 3).drop 1) 1 clear1716224baaaba clear1716224baaabb

lemma clear1716224baaa : closed 5 ((((book1716224.drop 56).take 24).take 4).take 3) = true :=
  partition_book 5 ((((book1716224.drop 56).take 24).take 4).take 3) 1 clear1716224baaaa clear1716224baaab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224baab : closed 5 ((((book1716224.drop 56).take 24).take 4).drop 3) = true := by decide +kernel

lemma clear1716224baa : closed 5 (((book1716224.drop 56).take 24).take 4) = true :=
  partition_book 5 (((book1716224.drop 56).take 24).take 4) 3 clear1716224baaa clear1716224baab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224babaa : closed 5 (((((book1716224.drop 56).take 24).drop 4).take 10).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224babab : closed 5 (((((book1716224.drop 56).take 24).drop 4).take 10).drop 1) = true := by decide +kernel

lemma clear1716224baba : closed 5 ((((book1716224.drop 56).take 24).drop 4).take 10) = true :=
  partition_book 5 ((((book1716224.drop 56).take 24).drop 4).take 10) 1 clear1716224babaa clear1716224babab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224babba : closed 5 (((((book1716224.drop 56).take 24).drop 4).drop 10).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224babbb : closed 5 (((((book1716224.drop 56).take 24).drop 4).drop 10).drop 7) = true := by decide +kernel

lemma clear1716224babb : closed 5 ((((book1716224.drop 56).take 24).drop 4).drop 10) = true :=
  partition_book 5 ((((book1716224.drop 56).take 24).drop 4).drop 10) 7 clear1716224babba clear1716224babbb

lemma clear1716224bab : closed 5 (((book1716224.drop 56).take 24).drop 4) = true :=
  partition_book 5 (((book1716224.drop 56).take 24).drop 4) 10 clear1716224baba clear1716224babb

lemma clear1716224ba : closed 5 ((book1716224.drop 56).take 24) = true :=
  partition_book 5 ((book1716224.drop 56).take 24) 4 clear1716224baa clear1716224bab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224bbaaa : closed 5 (((((book1716224.drop 56).drop 24).take 30).take 23).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224bbaab : closed 5 (((((book1716224.drop 56).drop 24).take 30).take 23).drop 5) = true := by decide +kernel

lemma clear1716224bbaa : closed 5 ((((book1716224.drop 56).drop 24).take 30).take 23) = true :=
  partition_book 5 ((((book1716224.drop 56).drop 24).take 30).take 23) 5 clear1716224bbaaa clear1716224bbaab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224bbaba : closed 5 (((((book1716224.drop 56).drop 24).take 30).drop 23).take 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224bbabb : closed 5 (((((book1716224.drop 56).drop 24).take 30).drop 23).drop 4) = true := by decide +kernel

lemma clear1716224bbab : closed 5 ((((book1716224.drop 56).drop 24).take 30).drop 23) = true :=
  partition_book 5 ((((book1716224.drop 56).drop 24).take 30).drop 23) 4 clear1716224bbaba clear1716224bbabb

lemma clear1716224bba : closed 5 (((book1716224.drop 56).drop 24).take 30) = true :=
  partition_book 5 (((book1716224.drop 56).drop 24).take 30) 23 clear1716224bbaa clear1716224bbab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224bbbaa : closed 5 (((((book1716224.drop 56).drop 24).drop 30).take 2).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224bbbab : closed 5 (((((book1716224.drop 56).drop 24).drop 30).take 2).drop 1) = true := by decide +kernel

lemma clear1716224bbba : closed 5 ((((book1716224.drop 56).drop 24).drop 30).take 2) = true :=
  partition_book 5 ((((book1716224.drop 56).drop 24).drop 30).take 2) 1 clear1716224bbbaa clear1716224bbbab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224bbbba : closed 5 (((((book1716224.drop 56).drop 24).drop 30).drop 2).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716224bbbbb : closed 5 (((((book1716224.drop 56).drop 24).drop 30).drop 2).drop 5) = true := by decide +kernel

lemma clear1716224bbbb : closed 5 ((((book1716224.drop 56).drop 24).drop 30).drop 2) = true :=
  partition_book 5 ((((book1716224.drop 56).drop 24).drop 30).drop 2) 5 clear1716224bbbba clear1716224bbbbb

lemma clear1716224bbb : closed 5 (((book1716224.drop 56).drop 24).drop 30) = true :=
  partition_book 5 (((book1716224.drop 56).drop 24).drop 30) 2 clear1716224bbba clear1716224bbbb

lemma clear1716224bb : closed 5 ((book1716224.drop 56).drop 24) = true :=
  partition_book 5 ((book1716224.drop 56).drop 24) 30 clear1716224bba clear1716224bbb

lemma clear1716224b : closed 5 (book1716224.drop 56) = true :=
  partition_book 5 (book1716224.drop 56) 24 clear1716224ba clear1716224bb

lemma clear1716224 : closed 5 book1716224 = true :=
  partition_book 5 book1716224 56 clear1716224a clear1716224b

lemma done1716224 : eliminated 1716224 :=
  eliminateCard (G := shape1716224) (cs := cards505) (ps := moves1716224) (book := book1716224)
    safe505 ok1716224 scan1716224 clear1716224

def shape1716225 : Diagram := ⟨142938124601486,4,1716225,6⟩

def moves1716225 : List Pairing := [[(0,1),(2,4),(5,6)],
   [(0,3),(2,4),(5,6)]]

def book1716225 : List (List ℕ) :=
  [[157,206,249,249,278,278,299],
   [157,207,249,249,278,278,299],
   [157,218,239,239,278,278,299],
   [158,206,249,249,278,278,299],
   [158,207,248,249,278,278,299],
   [158,207,249,249,277,278,299],
   [158,207,249,249,278,278,298],
   [158,207,249,249,278,278,299],
   [168,218,239,239,278,278,288],
   [178,228,228,228,278,278,278]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716225 : (shape1716225.valid && moves1716225.all (supports shape1716225)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716225 : checkPart shape1716225 cards406 moves1716225 book1716225 (quartets shape1716225) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716225 : closed 4 book1716225 = true := by decide +kernel

lemma done1716225 : eliminated 1716225 :=
  eliminateCard (G := shape1716225) (cs := cards406) (ps := moves1716225) (book := book1716225)
    safe406 ok1716225 scan1716225 clear1716225

def shape1716288 : Diagram := ⟨559958739086,5,1716288,6⟩

def moves1716288 : List Pairing := [[(0,1),(2,4)],
   [(0,3),(4,5)]]

def book1716288 : List (List ℕ) :=
  [[156,178,228,228,278,299,349],
   [157,168,239,239,289,299,349],
   [158,167,239,239,289,299,349],
   [158,168,238,239,289,299,349],
   [158,168,239,239,288,299,349],
   [158,168,239,239,289,298,349],
   [158,168,239,239,289,299,348],
   [158,168,239,239,289,299,349],
   [167,168,239,239,289,289,349],
   [167,178,228,228,278,288,349],
   [168,168,228,228,288,288,349],
   [168,168,238,239,289,289,349],
   [168,168,239,239,288,289,349],
   [168,168,239,239,289,289,348],
   [168,168,239,239,289,289,349],
   [168,178,228,228,278,288,349],
   [177,178,228,228,278,278,349],
   [178,178,218,218,278,278,349],
   [178,178,227,228,278,278,349],
   [178,178,228,228,277,278,349],
   [178,178,228,228,278,278,348],
   [178,178,228,228,278,278,349],
   [178,189,218,218,267,278,349],
   [189,189,218,218,267,267,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716288 : (shape1716288.valid && moves1716288.all (supports shape1716288)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716288 : checkPart shape1716288 cards506 moves1716288 book1716288 (quartets shape1716288) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716288aa : closed 5 ((book1716288.take 10).take 8) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716288aba : closed 5 (((book1716288.take 10).drop 8).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716288abb : closed 5 (((book1716288.take 10).drop 8).drop 1) = true := by decide +kernel

lemma clear1716288ab : closed 5 ((book1716288.take 10).drop 8) = true :=
  partition_book 5 ((book1716288.take 10).drop 8) 1 clear1716288aba clear1716288abb

lemma clear1716288a : closed 5 (book1716288.take 10) = true :=
  partition_book 5 (book1716288.take 10) 8 clear1716288aa clear1716288ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716288baa : closed 5 (((book1716288.drop 10).take 4).take 2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716288baba : closed 5 ((((book1716288.drop 10).take 4).drop 2).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716288babb : closed 5 ((((book1716288.drop 10).take 4).drop 2).drop 1) = true := by decide +kernel

lemma clear1716288bab : closed 5 (((book1716288.drop 10).take 4).drop 2) = true :=
  partition_book 5 (((book1716288.drop 10).take 4).drop 2) 1 clear1716288baba clear1716288babb

lemma clear1716288ba : closed 5 ((book1716288.drop 10).take 4) = true :=
  partition_book 5 ((book1716288.drop 10).take 4) 2 clear1716288baa clear1716288bab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716288bba : closed 5 (((book1716288.drop 10).drop 4).take 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716288bbb : closed 5 (((book1716288.drop 10).drop 4).drop 4) = true := by decide +kernel

lemma clear1716288bb : closed 5 ((book1716288.drop 10).drop 4) = true :=
  partition_book 5 ((book1716288.drop 10).drop 4) 4 clear1716288bba clear1716288bbb

lemma clear1716288b : closed 5 (book1716288.drop 10) = true :=
  partition_book 5 (book1716288.drop 10) 4 clear1716288ba clear1716288bb

lemma clear1716288 : closed 5 book1716288 = true :=
  partition_book 5 book1716288 10 clear1716288a clear1716288b

lemma done1716288 : eliminated 1716288 :=
  eliminateCard (G := shape1716288) (cs := cards506) (ps := moves1716288) (book := book1716288)
    safe506 ok1716288 scan1716288 clear1716288

def shape1716352 : Diagram := ⟨276558006414,4,1716352,6⟩

def moves1716352 : List Pairing := [[(0,1),(2,4),(3,5)],
   [(0,3),(2,4)]]

def book1716352 : List (List ℕ) :=
  [[157,218,228,239,239,278,349],
   [157,218,239,239,239,267,349],
   [158,218,218,239,239,289,349],
   [166,228,228,228,228,278,349],
   [167,207,218,239,239,299,349],
   [167,216,228,239,239,278,349],
   [167,217,228,239,239,278,349],
   [167,218,218,239,239,288,349],
   [167,218,228,239,239,278,349],
   [167,218,239,239,239,267,349],
   [167,228,228,228,228,278,349],
   [168,206,218,239,239,299,349],
   [168,216,218,239,239,289,349],
   [168,217,218,239,239,288,349],
   [168,217,218,239,239,289,349],
   [168,217,228,239,239,278,349],
   [168,217,239,239,239,267,349],
   [168,218,218,228,239,278,349],
   [168,218,218,239,239,267,349],
   [168,218,218,239,239,289,349],
   [168,218,227,239,239,278,349],
   [168,218,228,238,238,278,349],
   [168,218,228,238,239,278,349],
   [168,218,228,239,239,277,349],
   [168,218,228,239,239,278,348],
   [168,218,228,239,239,278,349],
   [168,218,238,239,239,267,349],
   [168,218,239,239,239,266,349],
   [168,218,239,239,239,267,348],
   [168,218,239,239,239,267,349],
   [168,228,228,228,228,278,349],
   [177,228,228,228,228,278,349],
   [178,206,228,228,228,299,349],
   [178,217,228,228,228,288,349],
   [178,218,218,218,238,288,349],
   [178,218,218,218,239,288,349],
   [178,218,218,228,238,278,349],
   [178,218,218,228,239,278,349],
   [178,218,228,228,228,288,349],
   [178,218,228,229,229,289,349],
   [178,227,228,228,228,278,349],
   [178,228,228,228,228,277,349],
   [178,228,228,228,228,278,348],
   [178,228,228,228,228,278,349],
   [179,228,228,228,228,278,349],
   [188,207,218,218,238,299,349],
   [188,207,218,218,239,299,349],
   [188,218,218,218,239,288,349],
   [189,206,218,218,238,299,349],
   [189,206,218,218,239,299,349],
   [189,207,207,218,249,288,349],
   [189,207,217,217,239,299,349],
   [189,207,217,218,238,299,349],
   [189,207,217,218,239,299,349],
   [189,207,218,218,237,299,349],
   [189,207,218,218,238,298,349],
   [189,207,218,218,238,299,348],
   [189,207,218,218,238,299,349],
   [189,207,218,218,239,298,349],
   [189,207,218,218,239,299,348],
   [189,207,218,218,239,299,349],
   [189,216,218,218,239,289,349],
   [189,217,218,218,239,288,349],
   [189,217,218,218,239,289,349],
   [189,218,218,218,238,288,349],
   [189,218,218,218,239,287,349],
   [189,218,218,218,239,288,348],
   [189,218,218,218,239,288,349],
   [189,218,218,218,239,289,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716352 : (shape1716352.valid && moves1716352.all (supports shape1716352)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716352 : checkPart shape1716352 cards406 moves1716352 book1716352 (quartets shape1716352) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716352aaa : closed 4 (((book1716352.take 29).take 16).take 13) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716352aab : closed 4 (((book1716352.take 29).take 16).drop 13) = true := by decide +kernel

lemma clear1716352aa : closed 4 ((book1716352.take 29).take 16) = true :=
  partition_book 4 ((book1716352.take 29).take 16) 13 clear1716352aaa clear1716352aab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716352aba : closed 4 (((book1716352.take 29).drop 16).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716352abb : closed 4 (((book1716352.take 29).drop 16).drop 5) = true := by decide +kernel

lemma clear1716352ab : closed 4 ((book1716352.take 29).drop 16) = true :=
  partition_book 4 ((book1716352.take 29).drop 16) 5 clear1716352aba clear1716352abb

lemma clear1716352a : closed 4 (book1716352.take 29) = true :=
  partition_book 4 (book1716352.take 29) 16 clear1716352aa clear1716352ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716352baa : closed 4 (((book1716352.drop 29).take 16).take 11) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716352bab : closed 4 (((book1716352.drop 29).take 16).drop 11) = true := by decide +kernel

lemma clear1716352ba : closed 4 ((book1716352.drop 29).take 16) = true :=
  partition_book 4 ((book1716352.drop 29).take 16) 11 clear1716352baa clear1716352bab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716352bba : closed 4 (((book1716352.drop 29).drop 16).take 17) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716352bbb : closed 4 (((book1716352.drop 29).drop 16).drop 17) = true := by decide +kernel

lemma clear1716352bb : closed 4 ((book1716352.drop 29).drop 16) = true :=
  partition_book 4 ((book1716352.drop 29).drop 16) 17 clear1716352bba clear1716352bbb

lemma clear1716352b : closed 4 (book1716352.drop 29) = true :=
  partition_book 4 (book1716352.drop 29) 16 clear1716352ba clear1716352bb

lemma clear1716352 : closed 4 book1716352 = true :=
  partition_book 4 book1716352 29 clear1716352a clear1716352b

lemma done1716352 : eliminated 1716352 :=
  eliminateCard (G := shape1716352) (cs := cards406) (ps := moves1716352) (book := book1716352)
    safe406 ok1716352 scan1716352 clear1716352

def shape1716353 : Diagram := ⟨143213069617294,4,1716353,7⟩

def moves1716353 : List Pairing := [[(0,1),(2,4),(3,5)],
   [(0,3),(2,4),(5,6)]]

def book1716353 : List (List ℕ) :=
  [[158,218,218,239,239,239,289],
   [168,207,218,239,239,239,299]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716353 : (shape1716353.valid && moves1716353.all (supports shape1716353)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716353 : checkPart shape1716353 cards407 moves1716353 book1716353 (quartets shape1716353) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716353 : closed 4 book1716353 = true := by decide +kernel

lemma done1716353 : eliminated 1716353 :=
  eliminateCard (G := shape1716353) (cs := cards407) (ps := moves1716353) (book := book1716353)
    safe407 ok1716353 scan1716353 clear1716353

def shape1716354 : Diagram := ⟨70662482053262,4,1716354,7⟩

def moves1716354 : List Pairing := [[(0,1),(2,4),(3,5)],
   [(0,1),(3,5),(4,6)],
   [(0,3),(4,6)],
   [(0,3),(2,4)]]

def book1716354 : List (List ℕ) :=
  [[157,158,228,249,249,278,299],
   [158,158,216,249,249,289,299],
   [158,158,217,249,249,289,299],
   [158,158,218,249,249,289,299],
   [158,158,227,249,249,278,299],
   [158,158,228,249,249,278,299],
   [158,168,218,239,239,289,289],
   [158,168,218,239,239,289,299],
   [168,168,218,239,239,289,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716354 : (shape1716354.valid && moves1716354.all (supports shape1716354)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716354 : checkPart shape1716354 cards407 moves1716354 book1716354 (quartets shape1716354) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716354 : closed 4 book1716354 = true := by decide +kernel

lemma done1716354 : eliminated 1716354 :=
  eliminateCard (G := shape1716354) (cs := cards407) (ps := moves1716354) (book := book1716354)
    safe407 ok1716354 scan1716354 clear1716354

def shape1716355 : Diagram := ⟨213598993664142,4,1716355,8⟩

def moves1716355 : List Pairing := [[(0,1),(3,5),(4,6)],
   [(0,1),(2,4),(5,6)]]

def book1716355 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716355 : (shape1716355.valid && moves1716355.all (supports shape1716355)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716355 : checkPart shape1716355 cards408 moves1716355 book1716355 (quartets shape1716355) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716355 : closed 4 book1716355 = true := by decide +kernel

lemma done1716355 : eliminated 1716355 :=
  eliminateCard (G := shape1716355) (cs := cards408) (ps := moves1716355) (book := book1716355)
    safe408 ok1716355 scan1716355 clear1716355

def shape1716356 : Diagram := ⟨35461064312974,4,1716356,7⟩

def moves1716356 : List Pairing := [[(0,1),(2,4),(3,5)],
   [(0,3),(2,4)]]

def book1716356 : List (List ℕ) :=
  [[156,178,228,228,228,299,299],
   [157,168,218,239,239,299,299],
   [157,177,228,228,228,299,299],
   [157,178,228,228,228,299,299],
   [157,189,218,218,238,299,299],
   [157,189,218,218,239,299,299],
   [158,167,218,239,239,299,299],
   [158,168,218,239,239,289,289],
   [158,168,218,239,239,299,299],
   [158,177,228,228,228,299,299],
   [158,178,228,228,228,299,299],
   [158,188,218,218,238,299,299],
   [158,188,218,218,239,299,299],
   [158,189,217,217,239,299,299],
   [158,189,217,218,238,299,299],
   [158,189,217,218,239,299,299],
   [158,189,218,218,237,299,299],
   [158,189,218,218,238,298,299],
   [158,189,218,218,238,299,299],
   [158,189,218,218,239,298,299],
   [158,189,218,218,239,299,299],
   [167,168,218,239,239,289,289],
   [168,168,218,239,239,289,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716356 : (shape1716356.valid && moves1716356.all (supports shape1716356)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716356 : checkPart shape1716356 cards407 moves1716356 book1716356 (quartets shape1716356) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716356a : closed 4 (book1716356.take 16) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716356b : closed 4 (book1716356.drop 16) = true := by decide +kernel

lemma clear1716356 : closed 4 book1716356 = true :=
  partition_book 4 book1716356 16 clear1716356a clear1716356b

lemma done1716356 : eliminated 1716356 :=
  eliminateCard (G := shape1716356) (cs := cards407) (ps := moves1716356) (book := book1716356)
    safe407 ok1716356 scan1716356 clear1716356

def shape1716416 : Diagram := ⟨834903754894,4,1716416,7⟩

def moves1716416 : List Pairing := [[(0,1),(2,4),(3,5)],
   [(0,3),(4,5)],
   [(0,1),(4,5)],
   [(0,3),(2,4)]]

def book1716416 : List (List ℕ) :=
  [[157,168,218,239,239,239,349],
   [158,158,218,239,249,249,349],
   [158,158,228,228,249,249,349],
   [158,168,218,239,239,239,349],
   [167,167,218,228,239,239,349],
   [167,168,218,228,239,239,349],
   [168,168,206,239,239,239,349],
   [168,168,207,239,239,239,349],
   [168,168,217,228,239,239,349],
   [168,168,218,228,239,239,349],
   [168,168,228,228,228,228,349],
   [168,178,218,218,218,238,349],
   [168,178,218,218,228,228,349],
   [168,178,218,228,228,228,349],
   [168,188,218,218,218,228,349],
   [178,178,218,218,218,228,349],
   [178,188,218,218,218,218,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716416 : (shape1716416.valid && moves1716416.all (supports shape1716416)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716416 : checkPart shape1716416 cards407 moves1716416 book1716416 (quartets shape1716416) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716416 : closed 4 book1716416 = true := by decide +kernel

lemma done1716416 : eliminated 1716416 :=
  eliminateCard (G := shape1716416) (cs := cards407) (ps := moves1716416) (book := book1716416)
    safe407 ok1716416 scan1716416 clear1716416

def shape1716420 : Diagram := ⟨36019410061454,4,1716420,8⟩

def moves1716420 : List Pairing := [[(0,1),(2,4),(3,5)],
   [(0,1),(3,6),(4,5)]]

def book1716420 : List (List ℕ) :=
  [[157,158,168,239,239,249,299],
   [157,168,168,239,239,239,299],
   [158,158,168,239,239,249,299],
   [158,158,168,239,249,249,289],
   [158,158,189,218,218,249,299],
   [158,168,168,238,239,239,299],
   [158,168,168,239,239,239,289],
   [158,168,168,239,239,239,299],
   [158,189,189,218,218,218,299]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716420 : (shape1716420.valid && moves1716420.all (supports shape1716420)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716420 : checkPart shape1716420 cards408 moves1716420 book1716420 (quartets shape1716420) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716420 : closed 4 book1716420 = true := by decide +kernel

lemma done1716420 : eliminated 1716420 :=
  eliminateCard (G := shape1716420) (cs := cards408) (ps := moves1716420) (book := book1716420)
    safe408 ok1716420 scan1716420 clear1716420

def shape1716736 : Diagram := ⟨70332471438,4,1716736,6⟩

def moves1716736 : List Pairing := [[(0,2),(1,4)],
   [(0,3),(1,5),(2,4)],
   [(0,1),(2,4)],
   [(0,2),(1,5)],
   [(0,3),(1,4)]]

def book1716736 : List (List ℕ) :=
  [[156,178,228,228,278,299,349],
   [157,178,206,249,278,299,349],
   [157,178,217,238,278,299,349],
   [157,178,218,238,278,299,349],
   [157,178,218,239,278,299,349],
   [157,178,227,228,278,299,349],
   [157,189,218,238,267,299,349],
   [157,189,218,239,267,299,349],
   [158,168,218,239,289,299,349],
   [158,177,207,249,278,299,349],
   [158,178,207,249,278,299,349],
   [158,178,218,238,278,299,349],
   [158,189,207,249,267,299,349],
   [158,189,218,238,267,299,349],
   [167,178,228,228,278,288,349],
   [168,168,218,239,289,289,349],
   [168,178,217,238,278,288,349],
   [168,178,218,238,278,288,349],
   [168,178,218,239,278,288,349],
   [168,178,227,228,278,288,349],
   [168,178,228,228,278,288,349],
   [168,189,218,239,267,288,349],
   [177,178,228,228,278,278,349],
   [178,178,227,228,278,278,349],
   [178,178,228,228,277,278,349],
   [178,178,228,228,278,278,348],
   [178,178,228,228,278,278,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716736 : (shape1716736.valid && moves1716736.all (supports shape1716736)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716736 : checkPart shape1716736 cards406 moves1716736 book1716736 (quartets shape1716736) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716736a : closed 4 (book1716736.take 21) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716736b : closed 4 (book1716736.drop 21) = true := by decide +kernel

lemma clear1716736 : closed 4 book1716736 = true :=
  partition_book 4 book1716736 21 clear1716736a clear1716736b

lemma done1716736 : eliminated 1716736 :=
  eliminateCard (G := shape1716736) (cs := cards406) (ps := moves1716736) (book := book1716736)
    safe406 ok1716736 scan1716736 clear1716736

def shape1716740 : Diagram := ⟨35254838777998,4,1716740,7⟩

def moves1716740 : List Pairing := [[(0,2),(1,4),(3,6)],
   [(1,5),(2,4),(3,6)]]

def book1716740 : List (List ℕ) :=
  [[158,189,218,218,239,289,299]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716740 : (shape1716740.valid && moves1716740.all (supports shape1716740)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716740 : checkPart shape1716740 cards407 moves1716740 book1716740 (quartets shape1716740) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716740 : closed 4 book1716740 = true := by decide +kernel

lemma done1716740 : eliminated 1716740 :=
  eliminateCard (G := shape1716740) (cs := cards407) (ps := moves1716740) (book := book1716740)
    safe407 ok1716740 scan1716740 clear1716740

def shape1716741 : Diagram := ⟨178191350388878,3,1716741,8⟩

def moves1716741 : List Pairing := []

def book1716741 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716741 : (shape1716741.valid && moves1716741.all (supports shape1716741)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716741 : checkPart shape1716741 cards308 moves1716741 book1716741 (quartets shape1716741) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716741 : closed 3 book1716741 = true := by decide +kernel

lemma done1716741 : eliminated 1716741 :=
  eliminateCard (G := shape1716741) (cs := cards308) (ps := moves1716741) (book := book1716741)
    safe308 ok1716741 scan1716741 clear1716741

def shape1716744 : Diagram := ⟨17662519564430,4,1716744,7⟩

def moves1716744 : List Pairing := [[(0,3),(1,4),(2,6)],
   [(0,2),(1,5)],
   [(0,3),(1,5),(2,4)],
   [(0,1),(2,4)],
   [(0,3),(1,5),(2,6)]]

def book1716744 : List (List ℕ) :=
  [[157,158,178,249,278,299,299],
   [158,158,165,249,289,299,299],
   [158,158,166,249,289,299,299],
   [158,158,167,249,289,299,299],
   [158,158,168,249,289,299,299],
   [158,158,177,249,278,299,299],
   [158,158,178,248,278,299,299],
   [158,158,178,249,277,299,299],
   [158,158,178,249,278,298,299],
   [158,158,178,249,278,299,299],
   [158,168,168,239,289,289,299],
   [168,168,168,239,289,289,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716744 : (shape1716744.valid && moves1716744.all (supports shape1716744)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716744 : checkPart shape1716744 cards407 moves1716744 book1716744 (quartets shape1716744) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716744 : closed 4 book1716744 = true := by decide +kernel

lemma done1716744 : eliminated 1716744 :=
  eliminateCard (G := shape1716744) (cs := cards407) (ps := moves1716744) (book := book1716744)
    safe407 ok1716744 scan1716744 clear1716744

def shape1716745 : Diagram := ⟨160599031175310,3,1716745,8⟩

def moves1716745 : List Pairing := []

def book1716745 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716745 : (shape1716745.valid && moves1716745.all (supports shape1716745)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716745a : checkPart shape1716745 cards308 moves1716745 book1716745 ((quartets shape1716745).take 105) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716745b : checkPart shape1716745 cards308 moves1716745 book1716745 ((quartets shape1716745).drop 105) = true := by decide +kernel

lemma scan1716745 : checkPart shape1716745 cards308 moves1716745 book1716745 (quartets shape1716745) = true :=
  partition_quartets shape1716745 cards308 moves1716745 book1716745 (quartets shape1716745) 105 scan1716745a scan1716745b

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716745 : closed 3 book1716745 = true := by decide +kernel

lemma done1716745 : eliminated 1716745 :=
  eliminateCard (G := shape1716745) (cs := cards308) (ps := moves1716745) (book := book1716745)
    safe308 ok1716745 scan1716745 clear1716745

def shape1716864 : Diagram := ⟨345277487246,4,1716864,7⟩

def moves1716864 : List Pairing := [[(0,2),(1,4),(3,5)],
   [(0,1),(2,4),(3,5)],
   [(0,3),(1,5),(2,4)]]

def book1716864 : List (List ℕ) :=
  [[168,168,218,218,239,239,349],
   [168,178,218,228,228,238,349],
   [168,189,218,218,239,239,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716864 : (shape1716864.valid && moves1716864.all (supports shape1716864)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716864 : checkPart shape1716864 cards407 moves1716864 book1716864 (quartets shape1716864) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716864 : closed 4 book1716864 = true := by decide +kernel

lemma done1716864 : eliminated 1716864 :=
  eliminateCard (G := shape1716864) (cs := cards407) (ps := moves1716864) (book := book1716864)
    safe407 ok1716864 scan1716864 clear1716864

def shape1716872 : Diagram := ⟨17937464580238,4,1716872,8⟩

def moves1716872 : List Pairing := [[(0,1),(2,4),(3,5)]]

def book1716872 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716872 : (shape1716872.valid && moves1716872.all (supports shape1716872)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716872 : checkPart shape1716872 cards408 moves1716872 book1716872 (quartets shape1716872) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716872 : closed 4 book1716872 = true := by decide +kernel

lemma done1716872 : eliminated 1716872 :=
  eliminateCard (G := shape1716872) (cs := cards408) (ps := moves1716872) (book := book1716872)
    safe408 ok1716872 scan1716872 clear1716872

def shape1716873 : Diagram := ⟨160873976191118,3,1716873,9⟩

def moves1716873 : List Pairing := [[(0,1),(2,4),(5,6)]]

def book1716873 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716873 : (shape1716873.valid && moves1716873.all (supports shape1716873)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716873 : checkPart shape1716873 cards309 moves1716873 book1716873 (quartets shape1716873) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716873 : closed 3 book1716873 = true := by decide +kernel

lemma done1716873 : eliminated 1716873 :=
  eliminateCard (G := shape1716873) (cs := cards309) (ps := moves1716873) (book := book1716873)
    safe309 ok1716873 scan1716873 clear1716873

def shape1716876 : Diagram := ⟨53121970886798,4,1716876,9⟩

def moves1716876 : List Pairing := [[(1,4),(2,6),(3,5)]]

def book1716876 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1716876 : (shape1716876.valid && moves1716876.all (supports shape1716876)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1716876 : checkPart shape1716876 cards409 moves1716876 book1716876 (quartets shape1716876) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1716876 : closed 4 book1716876 = true := by decide +kernel

lemma done1716876 : eliminated 1716876 :=
  eliminateCard (G := shape1716876) (cs := cards409) (ps := moves1716876) (book := book1716876)
    safe409 ok1716876 scan1716876 clear1716876

def shape1718272 : Diagram := ⟨3794028686,5,1718272,6⟩

def moves1718272 : List Pairing := []

def book1718272 : List (List ℕ) :=
  [[166,168,239,239,239,349,349],
   [167,167,239,239,239,349,349],
   [167,168,238,239,239,349,349],
   [167,168,239,239,239,348,349],
   [167,168,239,239,239,349,349],
   [168,168,237,239,239,349,349],
   [168,168,238,238,239,349,349],
   [168,168,238,239,239,348,349],
   [168,168,238,239,239,349,349],
   [168,168,239,239,239,347,349],
   [168,168,239,239,239,348,348],
   [168,168,239,239,239,348,349],
   [168,168,239,239,239,349,349],
   [175,177,228,228,228,349,349],
   [176,176,228,228,228,349,349],
   [176,177,227,228,228,349,349],
   [176,177,228,228,228,348,349],
   [176,177,228,228,228,349,349],
   [176,178,228,228,228,349,349],
   [177,177,226,228,228,349,349],
   [177,177,227,227,228,349,349],
   [177,177,227,228,228,348,349],
   [177,177,227,228,228,349,349],
   [177,177,228,228,228,347,349],
   [177,177,228,228,228,348,348],
   [177,177,228,228,228,348,349],
   [177,177,228,228,228,349,349],
   [177,177,229,229,229,349,349],
   [177,178,227,227,227,349,349],
   [177,178,227,228,228,349,349],
   [177,178,228,228,228,348,349],
   [177,178,228,228,228,349,349],
   [177,178,229,229,229,349,349],
   [177,179,228,228,228,349,349],
   [178,178,226,227,227,349,349],
   [178,178,226,228,228,349,349],
   [178,178,227,227,227,348,349],
   [178,178,227,227,227,349,349],
   [178,178,227,227,228,349,349],
   [178,178,227,228,228,348,349],
   [178,178,227,228,228,349,349],
   [178,178,228,228,228,347,349],
   [178,178,228,228,228,348,348],
   [178,178,228,228,228,348,349],
   [178,178,228,228,228,349,349],
   [178,178,228,229,229,349,349],
   [178,178,229,229,229,348,349],
   [178,178,229,229,229,349,349],
   [178,179,227,228,228,349,349],
   [178,179,228,228,228,348,349],
   [178,179,228,228,228,349,349],
   [179,179,226,228,228,349,349],
   [179,179,227,227,227,349,349],
   [179,179,227,227,228,349,349],
   [179,179,227,228,228,348,349],
   [179,179,227,228,228,349,349],
   [179,179,228,228,228,347,349],
   [179,179,228,228,228,348,348],
   [179,179,228,228,228,348,349],
   [179,179,228,228,228,349,349],
   [186,189,218,218,218,349,349],
   [187,188,218,218,218,349,349],
   [187,189,217,218,218,349,349],
   [187,189,218,218,218,348,349],
   [187,189,218,218,218,349,349],
   [188,188,217,218,218,349,349],
   [188,188,218,218,218,348,349],
   [188,188,218,218,218,349,349],
   [188,189,216,218,218,349,349],
   [188,189,217,217,218,349,349],
   [188,189,217,218,218,348,349],
   [188,189,217,218,218,349,349],
   [188,189,218,218,218,347,349],
   [188,189,218,218,218,348,348],
   [188,189,218,218,218,348,349],
   [188,189,218,218,218,349,349],
   [189,189,215,218,218,349,349],
   [189,189,216,217,218,349,349],
   [189,189,216,218,218,348,349],
   [189,189,216,218,218,349,349],
   [189,189,217,217,217,349,349],
   [189,189,217,217,218,348,349],
   [189,189,217,217,218,349,349],
   [189,189,217,218,218,347,349],
   [189,189,217,218,218,348,348],
   [189,189,217,218,218,348,349],
   [189,189,217,218,218,349,349],
   [189,189,218,218,218,346,349],
   [189,189,218,218,218,347,348],
   [189,189,218,218,218,347,349],
   [189,189,218,218,218,348,348],
   [189,189,218,218,218,348,349],
   [189,189,218,218,218,349,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1718272 : (shape1718272.valid && moves1718272.all (supports shape1718272)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1718272 : checkPart shape1718272 cards506 moves1718272 book1718272 (quartets shape1718272) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272aaaaa : closed 5 (((((book1718272.take 45).take 12).take 7).take 4).take 2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272aaaab : closed 5 (((((book1718272.take 45).take 12).take 7).take 4).drop 2) = true := by decide +kernel

lemma clear1718272aaaa : closed 5 ((((book1718272.take 45).take 12).take 7).take 4) = true :=
  partition_book 5 ((((book1718272.take 45).take 12).take 7).take 4) 2 clear1718272aaaaa clear1718272aaaab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272aaaba : closed 5 (((((book1718272.take 45).take 12).take 7).drop 4).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272aaabb : closed 5 (((((book1718272.take 45).take 12).take 7).drop 4).drop 1) = true := by decide +kernel

lemma clear1718272aaab : closed 5 ((((book1718272.take 45).take 12).take 7).drop 4) = true :=
  partition_book 5 ((((book1718272.take 45).take 12).take 7).drop 4) 1 clear1718272aaaba clear1718272aaabb

lemma clear1718272aaa : closed 5 (((book1718272.take 45).take 12).take 7) = true :=
  partition_book 5 (((book1718272.take 45).take 12).take 7) 4 clear1718272aaaa clear1718272aaab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272aabaa : closed 5 (((((book1718272.take 45).take 12).drop 7).take 2).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272aabab : closed 5 (((((book1718272.take 45).take 12).drop 7).take 2).drop 1) = true := by decide +kernel

lemma clear1718272aaba : closed 5 ((((book1718272.take 45).take 12).drop 7).take 2) = true :=
  partition_book 5 ((((book1718272.take 45).take 12).drop 7).take 2) 1 clear1718272aabaa clear1718272aabab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272aabba : closed 5 (((((book1718272.take 45).take 12).drop 7).drop 2).take 2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272aabbb : closed 5 (((((book1718272.take 45).take 12).drop 7).drop 2).drop 2) = true := by decide +kernel

lemma clear1718272aabb : closed 5 ((((book1718272.take 45).take 12).drop 7).drop 2) = true :=
  partition_book 5 ((((book1718272.take 45).take 12).drop 7).drop 2) 2 clear1718272aabba clear1718272aabbb

lemma clear1718272aab : closed 5 (((book1718272.take 45).take 12).drop 7) = true :=
  partition_book 5 (((book1718272.take 45).take 12).drop 7) 2 clear1718272aaba clear1718272aabb

lemma clear1718272aa : closed 5 ((book1718272.take 45).take 12) = true :=
  partition_book 5 ((book1718272.take 45).take 12) 7 clear1718272aaa clear1718272aab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272abaaa : closed 5 (((((book1718272.take 45).drop 12).take 20).take 6).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272abaab : closed 5 (((((book1718272.take 45).drop 12).take 20).take 6).drop 1) = true := by decide +kernel

lemma clear1718272abaa : closed 5 ((((book1718272.take 45).drop 12).take 20).take 6) = true :=
  partition_book 5 ((((book1718272.take 45).drop 12).take 20).take 6) 1 clear1718272abaaa clear1718272abaab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272ababa : closed 5 (((((book1718272.take 45).drop 12).take 20).drop 6).take 10) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272ababb : closed 5 (((((book1718272.take 45).drop 12).take 20).drop 6).drop 10) = true := by decide +kernel

lemma clear1718272abab : closed 5 ((((book1718272.take 45).drop 12).take 20).drop 6) = true :=
  partition_book 5 ((((book1718272.take 45).drop 12).take 20).drop 6) 10 clear1718272ababa clear1718272ababb

lemma clear1718272aba : closed 5 (((book1718272.take 45).drop 12).take 20) = true :=
  partition_book 5 (((book1718272.take 45).drop 12).take 20) 6 clear1718272abaa clear1718272abab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272abbaa : closed 5 (((((book1718272.take 45).drop 12).drop 20).take 8).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272abbaba : closed 5 ((((((book1718272.take 45).drop 12).drop 20).take 8).drop 1).take 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272abbabb : closed 5 ((((((book1718272.take 45).drop 12).drop 20).take 8).drop 1).drop 3) = true := by decide +kernel

lemma clear1718272abbab : closed 5 (((((book1718272.take 45).drop 12).drop 20).take 8).drop 1) = true :=
  partition_book 5 (((((book1718272.take 45).drop 12).drop 20).take 8).drop 1) 3 clear1718272abbaba clear1718272abbabb

lemma clear1718272abba : closed 5 ((((book1718272.take 45).drop 12).drop 20).take 8) = true :=
  partition_book 5 ((((book1718272.take 45).drop 12).drop 20).take 8) 1 clear1718272abbaa clear1718272abbab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272abbbaa : closed 5 ((((((book1718272.take 45).drop 12).drop 20).drop 8).take 4).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272abbbab : closed 5 ((((((book1718272.take 45).drop 12).drop 20).drop 8).take 4).drop 1) = true := by decide +kernel

lemma clear1718272abbba : closed 5 (((((book1718272.take 45).drop 12).drop 20).drop 8).take 4) = true :=
  partition_book 5 (((((book1718272.take 45).drop 12).drop 20).drop 8).take 4) 1 clear1718272abbbaa clear1718272abbbab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272abbbb : closed 5 (((((book1718272.take 45).drop 12).drop 20).drop 8).drop 4) = true := by decide +kernel

lemma clear1718272abbb : closed 5 ((((book1718272.take 45).drop 12).drop 20).drop 8) = true :=
  partition_book 5 ((((book1718272.take 45).drop 12).drop 20).drop 8) 4 clear1718272abbba clear1718272abbbb

lemma clear1718272abb : closed 5 (((book1718272.take 45).drop 12).drop 20) = true :=
  partition_book 5 (((book1718272.take 45).drop 12).drop 20) 8 clear1718272abba clear1718272abbb

lemma clear1718272ab : closed 5 ((book1718272.take 45).drop 12) = true :=
  partition_book 5 ((book1718272.take 45).drop 12) 20 clear1718272aba clear1718272abb

lemma clear1718272a : closed 5 (book1718272.take 45) = true :=
  partition_book 5 (book1718272.take 45) 12 clear1718272aa clear1718272ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272baaa : closed 5 ((((book1718272.drop 45).take 11).take 3).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272baaba : closed 5 (((((book1718272.drop 45).take 11).take 3).drop 1).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272baabb : closed 5 (((((book1718272.drop 45).take 11).take 3).drop 1).drop 1) = true := by decide +kernel

lemma clear1718272baab : closed 5 ((((book1718272.drop 45).take 11).take 3).drop 1) = true :=
  partition_book 5 ((((book1718272.drop 45).take 11).take 3).drop 1) 1 clear1718272baaba clear1718272baabb

lemma clear1718272baa : closed 5 (((book1718272.drop 45).take 11).take 3) = true :=
  partition_book 5 (((book1718272.drop 45).take 11).take 3) 1 clear1718272baaa clear1718272baab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272babaa : closed 5 (((((book1718272.drop 45).take 11).drop 3).take 4).take 2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272babab : closed 5 (((((book1718272.drop 45).take 11).drop 3).take 4).drop 2) = true := by decide +kernel

lemma clear1718272baba : closed 5 ((((book1718272.drop 45).take 11).drop 3).take 4) = true :=
  partition_book 5 ((((book1718272.drop 45).take 11).drop 3).take 4) 2 clear1718272babaa clear1718272babab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272babba : closed 5 (((((book1718272.drop 45).take 11).drop 3).drop 4).take 2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272babbba : closed 5 ((((((book1718272.drop 45).take 11).drop 3).drop 4).drop 2).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272babbbb : closed 5 ((((((book1718272.drop 45).take 11).drop 3).drop 4).drop 2).drop 1) = true := by decide +kernel

lemma clear1718272babbb : closed 5 (((((book1718272.drop 45).take 11).drop 3).drop 4).drop 2) = true :=
  partition_book 5 (((((book1718272.drop 45).take 11).drop 3).drop 4).drop 2) 1 clear1718272babbba clear1718272babbbb

lemma clear1718272babb : closed 5 ((((book1718272.drop 45).take 11).drop 3).drop 4) = true :=
  partition_book 5 ((((book1718272.drop 45).take 11).drop 3).drop 4) 2 clear1718272babba clear1718272babbb

lemma clear1718272bab : closed 5 (((book1718272.drop 45).take 11).drop 3) = true :=
  partition_book 5 (((book1718272.drop 45).take 11).drop 3) 4 clear1718272baba clear1718272babb

lemma clear1718272ba : closed 5 ((book1718272.drop 45).take 11) = true :=
  partition_book 5 ((book1718272.drop 45).take 11) 3 clear1718272baa clear1718272bab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272bbaaa : closed 5 (((((book1718272.drop 45).drop 11).take 21).take 7).take 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272bbaab : closed 5 (((((book1718272.drop 45).drop 11).take 21).take 7).drop 3) = true := by decide +kernel

lemma clear1718272bbaa : closed 5 ((((book1718272.drop 45).drop 11).take 21).take 7) = true :=
  partition_book 5 ((((book1718272.drop 45).drop 11).take 21).take 7) 3 clear1718272bbaaa clear1718272bbaab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272bbaba : closed 5 (((((book1718272.drop 45).drop 11).take 21).drop 7).take 8) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272bbabb : closed 5 (((((book1718272.drop 45).drop 11).take 21).drop 7).drop 8) = true := by decide +kernel

lemma clear1718272bbab : closed 5 ((((book1718272.drop 45).drop 11).take 21).drop 7) = true :=
  partition_book 5 ((((book1718272.drop 45).drop 11).take 21).drop 7) 8 clear1718272bbaba clear1718272bbabb

lemma clear1718272bba : closed 5 (((book1718272.drop 45).drop 11).take 21) = true :=
  partition_book 5 (((book1718272.drop 45).drop 11).take 21) 7 clear1718272bbaa clear1718272bbab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272bbbaa : closed 5 (((((book1718272.drop 45).drop 11).drop 21).take 11).take 6) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272bbbab : closed 5 (((((book1718272.drop 45).drop 11).drop 21).take 11).drop 6) = true := by decide +kernel

lemma clear1718272bbba : closed 5 ((((book1718272.drop 45).drop 11).drop 21).take 11) = true :=
  partition_book 5 ((((book1718272.drop 45).drop 11).drop 21).take 11) 6 clear1718272bbbaa clear1718272bbbab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272bbbba : closed 5 (((((book1718272.drop 45).drop 11).drop 21).drop 11).take 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718272bbbbb : closed 5 (((((book1718272.drop 45).drop 11).drop 21).drop 11).drop 4) = true := by decide +kernel

lemma clear1718272bbbb : closed 5 ((((book1718272.drop 45).drop 11).drop 21).drop 11) = true :=
  partition_book 5 ((((book1718272.drop 45).drop 11).drop 21).drop 11) 4 clear1718272bbbba clear1718272bbbbb

lemma clear1718272bbb : closed 5 (((book1718272.drop 45).drop 11).drop 21) = true :=
  partition_book 5 (((book1718272.drop 45).drop 11).drop 21) 11 clear1718272bbba clear1718272bbbb

lemma clear1718272bb : closed 5 ((book1718272.drop 45).drop 11) = true :=
  partition_book 5 ((book1718272.drop 45).drop 11) 21 clear1718272bba clear1718272bbb

lemma clear1718272b : closed 5 (book1718272.drop 45) = true :=
  partition_book 5 (book1718272.drop 45) 11 clear1718272ba clear1718272bb

lemma clear1718272 : closed 5 book1718272 = true :=
  partition_book 5 book1718272 45 clear1718272a clear1718272b

lemma done1718272 : eliminated 1718272 :=
  eliminateCard (G := shape1718272) (cs := cards506) (ps := moves1718272) (book := book1718272)
    safe506 ok1718272 scan1718272 clear1718272

def shape1718273 : Diagram := ⟨142940305639566,4,1718273,7⟩

def moves1718273 : List Pairing := [[(0,1),(3,4),(5,6)]]

def book1718273 : List (List ℕ) :=
  [[157,158,249,249,249,278,278],
   [158,158,248,249,249,278,278],
   [158,158,249,249,249,277,278],
   [158,158,249,249,249,278,278],
   [168,168,239,239,239,267,288],
   [168,168,239,239,239,278,278],
   [178,178,228,228,228,278,278]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1718273 : (shape1718273.valid && moves1718273.all (supports shape1718273)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1718273 : checkPart shape1718273 cards407 moves1718273 book1718273 (quartets shape1718273) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718273 : closed 4 book1718273 = true := by decide +kernel

lemma done1718273 : eliminated 1718273 :=
  eliminateCard (G := shape1718273) (cs := cards407) (ps := moves1718273) (book := book1718273)
    safe407 ok1718273 scan1718273 clear1718273

def shape1718784 : Diagram := ⟨72513509518,4,1718784,7⟩

def moves1718784 : List Pairing := [[(0,2),(1,5),(3,4)],
   [(0,1),(3,4)]]

def book1718784 : List (List ℕ) :=
  [[156,168,168,239,239,299,349],
   [156,178,178,228,228,299,349],
   [156,189,189,218,218,299,349],
   [157,158,178,249,249,278,349],
   [157,167,167,239,239,299,349],
   [157,168,168,239,239,299,349],
   [157,178,178,228,228,299,349],
   [157,179,179,228,228,299,349],
   [157,188,189,218,218,299,349],
   [157,189,189,217,218,299,349],
   [157,189,189,218,218,298,349],
   [157,189,189,218,218,299,348],
   [157,189,189,218,218,299,349],
   [158,158,165,249,249,289,349],
   [158,158,166,249,249,289,349],
   [158,158,167,249,249,289,349],
   [158,158,168,249,249,289,349],
   [158,158,177,249,249,278,349],
   [158,158,178,248,249,278,349],
   [158,158,178,249,249,277,349],
   [158,158,178,249,249,278,348],
   [158,158,178,249,249,278,349],
   [158,168,168,239,239,299,349],
   [158,178,178,228,228,299,349],
   [158,178,178,229,229,299,349],
   [158,187,189,218,218,299,349],
   [158,188,188,218,218,299,349],
   [158,188,189,217,218,299,349],
   [158,188,189,218,218,298,349],
   [158,188,189,218,218,299,348],
   [158,188,189,218,218,299,349],
   [158,189,189,216,218,299,349],
   [158,189,189,217,217,299,349],
   [158,189,189,217,218,298,349],
   [158,189,189,217,218,299,348],
   [158,189,189,217,218,299,349],
   [158,189,189,218,218,297,349],
   [158,189,189,218,218,298,348],
   [158,189,189,218,218,298,349],
   [158,189,189,218,218,299,347],
   [158,189,189,218,218,299,348],
   [158,189,189,218,218,299,349],
   [166,168,168,239,239,289,349],
   [167,167,168,239,239,288,349],
   [167,168,168,239,239,288,349],
   [167,168,168,239,239,289,349],
   [167,168,178,239,239,278,349],
   [167,178,178,228,228,288,349],
   [167,179,179,228,228,289,349],
   [168,168,168,238,239,288,349],
   [168,168,168,239,239,287,349],
   [168,168,168,239,239,288,348],
   [168,168,168,239,239,288,349],
   [168,168,168,239,239,289,349],
   [168,168,177,239,239,278,349],
   [168,168,178,238,239,278,349],
   [168,168,178,239,239,277,349],
   [168,168,178,239,239,278,348],
   [168,168,178,239,239,278,349],
   [168,168,179,239,239,277,349],
   [168,178,178,228,228,288,349],
   [168,178,178,229,229,289,349],
   [168,179,179,228,228,288,349],
   [168,179,179,228,228,289,349],
   [168,189,189,218,218,289,349],
   [178,179,179,228,228,278,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1718784 : (shape1718784.valid && moves1718784.all (supports shape1718784)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1718784 : checkPart shape1718784 cards407 moves1718784 book1718784 (quartets shape1718784) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718784aaa : closed 4 (((book1718784.take 48).take 25).take 8) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718784aab : closed 4 (((book1718784.take 48).take 25).drop 8) = true := by decide +kernel

lemma clear1718784aa : closed 4 ((book1718784.take 48).take 25) = true :=
  partition_book 4 ((book1718784.take 48).take 25) 8 clear1718784aaa clear1718784aab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718784aba : closed 4 (((book1718784.take 48).drop 25).take 19) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718784abb : closed 4 (((book1718784.take 48).drop 25).drop 19) = true := by decide +kernel

lemma clear1718784ab : closed 4 ((book1718784.take 48).drop 25) = true :=
  partition_book 4 ((book1718784.take 48).drop 25) 19 clear1718784aba clear1718784abb

lemma clear1718784a : closed 4 (book1718784.take 48) = true :=
  partition_book 4 (book1718784.take 48) 25 clear1718784aa clear1718784ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718784baa : closed 4 (((book1718784.drop 48).take 12).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718784baba : closed 4 ((((book1718784.drop 48).take 12).drop 5).take 2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718784babb : closed 4 ((((book1718784.drop 48).take 12).drop 5).drop 2) = true := by decide +kernel

lemma clear1718784bab : closed 4 (((book1718784.drop 48).take 12).drop 5) = true :=
  partition_book 4 (((book1718784.drop 48).take 12).drop 5) 2 clear1718784baba clear1718784babb

lemma clear1718784ba : closed 4 ((book1718784.drop 48).take 12) = true :=
  partition_book 4 ((book1718784.drop 48).take 12) 5 clear1718784baa clear1718784bab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718784bba : closed 4 (((book1718784.drop 48).drop 12).take 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718784bbb : closed 4 (((book1718784.drop 48).drop 12).drop 4) = true := by decide +kernel

lemma clear1718784bb : closed 4 ((book1718784.drop 48).drop 12) = true :=
  partition_book 4 ((book1718784.drop 48).drop 12) 4 clear1718784bba clear1718784bbb

lemma clear1718784b : closed 4 (book1718784.drop 48) = true :=
  partition_book 4 (book1718784.drop 48) 12 clear1718784ba clear1718784bb

lemma clear1718784 : closed 4 book1718784 = true :=
  partition_book 4 book1718784 48 clear1718784a clear1718784b

lemma done1718784 : eliminated 1718784 :=
  eliminateCard (G := shape1718784) (cs := cards407) (ps := moves1718784) (book := book1718784)
    safe407 ok1718784 scan1718784 clear1718784

def shape1718785 : Diagram := ⟨143009025120398,4,1718785,8⟩

def moves1718785 : List Pairing := [[(0,1),(3,4),(5,6)],
   [(0,2),(3,4),(5,6)]]

def book1718785 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1718785 : (shape1718785.valid && moves1718785.all (supports shape1718785)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1718785 : checkPart shape1718785 cards408 moves1718785 book1718785 (quartets shape1718785) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718785 : closed 4 book1718785 = true := by decide +kernel

lemma done1718785 : eliminated 1718785 :=
  eliminateCard (G := shape1718785) (cs := cards408) (ps := moves1718785) (book := book1718785)
    safe408 ok1718785 scan1718785 clear1718785

def shape1718792 : Diagram := ⟨17664700602510,4,1718792,8⟩

def moves1718792 : List Pairing := [[(0,1),(2,6),(3,4)],
   [(0,2),(1,5),(3,4)]]

def book1718792 : List (List ℕ) :=
  [[158,158,168,168,239,299,299],
   [168,168,179,179,228,289,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1718792 : (shape1718792.valid && moves1718792.all (supports shape1718792)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1718792 : checkPart shape1718792 cards408 moves1718792 book1718792 (quartets shape1718792) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718792 : closed 4 book1718792 = true := by decide +kernel

lemma done1718792 : eliminated 1718792 :=
  eliminateCard (G := shape1718792) (cs := cards408) (ps := moves1718792) (book := book1718792)
    safe408 ok1718792 scan1718792 clear1718792

def shape1718793 : Diagram := ⟨160601212213390,3,1718793,9⟩

def moves1718793 : List Pairing := [[(1,5),(2,6),(3,4)]]

def book1718793 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1718793 : (shape1718793.valid && moves1718793.all (supports shape1718793)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1718793 : checkPart shape1718793 cards309 moves1718793 book1718793 (quartets shape1718793) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1718793 : closed 3 book1718793 = true := by decide +kernel

lemma done1718793 : eliminated 1718793 :=
  eliminateCard (G := shape1718793) (cs := cards309) (ps := moves1718793) (book := book1718793)
    safe309 ok1718793 scan1718793 clear1718793

def shape1719040 : Diagram := ⟨209952987278,4,1719040,8⟩

def moves1719040 : List Pairing := [[(0,1),(2,5),(3,4)]]

def book1719040 : List (List ℕ) :=
  [[158,158,168,168,239,249,349],
   [168,168,168,168,239,239,349],
   [168,168,179,179,228,239,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1719040 : (shape1719040.valid && moves1719040.all (supports shape1719040)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1719040 : checkPart shape1719040 cards408 moves1719040 book1719040 (quartets shape1719040) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1719040 : closed 4 book1719040 = true := by decide +kernel

lemma done1719040 : eliminated 1719040 :=
  eliminateCard (G := shape1719040) (cs := cards408) (ps := moves1719040) (book := book1719040)
    safe408 ok1719040 scan1719040 clear1719040

def shape1719044 : Diagram := ⟨35394459293838,4,1719044,9⟩

def moves1719044 : List Pairing := [[(1,4),(2,5),(3,6)]]

def book1719044 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1719044 : (shape1719044.valid && moves1719044.all (supports shape1719044)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1719044 : checkPart shape1719044 cards409 moves1719044 book1719044 (quartets shape1719044) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1719044 : closed 4 book1719044 = true := by decide +kernel

lemma done1719044 : eliminated 1719044 :=
  eliminateCard (G := shape1719044) (cs := cards409) (ps := moves1719044) (book := book1719044)
    safe409 ok1719044 scan1719044 clear1719044

def shape1719045 : Diagram := ⟨178330970904718,3,1719045,10⟩

def moves1719045 : List Pairing := []

def book1719045 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1719045 : (shape1719045.valid && moves1719045.all (supports shape1719045)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1719045 : checkPart shape1719045 cards310 moves1719045 book1719045 (quartets shape1719045) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1719045 : closed 3 book1719045 = true := by decide +kernel

lemma done1719045 : eliminated 1719045 :=
  eliminateCard (G := shape1719045) (cs := cards310) (ps := moves1719045) (book := book1719045)
    safe310 ok1719045 scan1719045 clear1719045

def shape1719168 : Diagram := ⟨484898003086,4,1719168,9⟩

def moves1719168 : List Pairing := []

def book1719168 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1719168 : (shape1719168.valid && moves1719168.all (supports shape1719168)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1719168 : checkPart shape1719168 cards409 moves1719168 book1719168 (quartets shape1719168) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1719168 : closed 4 book1719168 = true := by decide +kernel

lemma done1719168 : eliminated 1719168 :=
  eliminateCard (G := shape1719168) (cs := cards409) (ps := moves1719168) (book := book1719168)
    safe409 ok1719168 scan1719168 clear1719168

def shape1720320 : Diagram := ⟨270549150,6,1720320,4⟩

def moves1720320 : List Pairing := [[(0,1)]]

def book1720320 : List (List ℕ) :=
  [[116,288,289,289,289,349,349],
   [116,289,289,289,289,348,349],
   [116,289,289,289,289,349,349],
   [126,277,278,278,278,349,349],
   [126,278,278,278,278,348,349],
   [126,278,278,278,278,349,349],
   [127,277,278,278,278,349,349],
   [127,278,278,278,278,348,349],
   [127,278,278,278,278,349,349],
   [128,277,277,277,277,349,349],
   [128,278,278,278,278,349,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1720320 : (shape1720320.valid && moves1720320.all (supports shape1720320)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1720320 : checkPart shape1720320 cards604 moves1720320 book1720320 (quartets shape1720320) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720320 : closed 6 book1720320 = true := by decide +kernel

lemma done1720320 : eliminated 1720320 :=
  eliminateCard (G := shape1720320) (cs := cards604) (ps := moves1720320) (book := book1720320)
    safe604 ok1720320 scan1720320 clear1720320

def shape1720321 : Diagram := ⟨142936782160030,5,1720321,5⟩

def moves1720321 : List Pairing := [[(0,1),(5,6)]]

def book1720321 : List (List ℕ) :=
  [[108,267,289,299,299,299,299],
   [108,278,278,299,299,299,299],
   [116,278,278,289,289,289,289],
   [117,267,289,289,289,289,289],
   [117,278,278,289,289,289,289],
   [118,267,289,289,289,289,289],
   [118,278,278,289,289,289,289],
   [128,278,278,278,278,278,278]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1720321 : (shape1720321.valid && moves1720321.all (supports shape1720321)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1720321 : checkPart shape1720321 cards505 moves1720321 book1720321 (quartets shape1720321) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720321 : closed 5 book1720321 = true := by decide +kernel

lemma done1720321 : eliminated 1720321 :=
  eliminateCard (G := shape1720321) (cs := cards505) (ps := moves1720321) (book := book1720321)
    safe505 ok1720321 scan1720321 clear1720321

def shape1720832 : Diagram := ⟨68990029982,5,1720832,5⟩

def moves1720832 : List Pairing := [[(0,2),(1,5)],
   [(0,1)]]

def book1720832 : List (List ℕ) :=
  [[108,217,289,299,299,299,349],
   [108,228,278,299,299,299,349],
   [108,239,267,299,299,299,349],
   [116,207,289,289,289,299,349],
   [116,218,288,289,289,289,349],
   [116,228,278,289,289,289,349],
   [116,239,267,289,289,289,349],
   [117,207,289,289,289,299,349],
   [117,217,289,289,289,289,349],
   [117,218,288,289,289,289,349],
   [117,218,289,289,289,289,349],
   [117,228,278,289,289,289,349],
   [117,239,267,289,289,289,349],
   [118,206,288,288,288,299,349],
   [118,207,289,289,289,299,349],
   [118,217,288,288,288,288,349],
   [118,217,289,289,289,289,349],
   [118,218,288,289,289,289,349],
   [118,218,289,289,289,289,348],
   [118,218,289,289,289,289,349],
   [118,227,278,288,288,288,349],
   [118,228,277,288,288,288,349],
   [118,228,278,289,289,289,349],
   [118,229,277,289,289,289,349],
   [118,239,267,289,289,289,349],
   [127,206,278,278,278,299,349],
   [127,227,278,278,278,278,349],
   [127,228,277,278,278,278,349],
   [127,228,278,278,278,278,349],
   [128,206,278,278,278,299,349],
   [128,217,278,278,278,288,349],
   [128,218,278,278,278,288,349],
   [128,227,278,278,278,278,349],
   [128,228,277,278,278,278,349],
   [128,228,278,278,278,278,348],
   [128,228,278,278,278,278,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1720832 : (shape1720832.valid && moves1720832.all (supports shape1720832)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1720832 : checkPart shape1720832 cards505 moves1720832 book1720832 (quartets shape1720832) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720832aaa : closed 5 (((book1720832.take 17).take 11).take 9) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720832aab : closed 5 (((book1720832.take 17).take 11).drop 9) = true := by decide +kernel

lemma clear1720832aa : closed 5 ((book1720832.take 17).take 11) = true :=
  partition_book 5 ((book1720832.take 17).take 11) 9 clear1720832aaa clear1720832aab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720832aba : closed 5 (((book1720832.take 17).drop 11).take 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720832abb : closed 5 (((book1720832.take 17).drop 11).drop 4) = true := by decide +kernel

lemma clear1720832ab : closed 5 ((book1720832.take 17).drop 11) = true :=
  partition_book 5 ((book1720832.take 17).drop 11) 4 clear1720832aba clear1720832abb

lemma clear1720832a : closed 5 (book1720832.take 17) = true :=
  partition_book 5 (book1720832.take 17) 11 clear1720832aa clear1720832ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720832baa : closed 5 (((book1720832.drop 17).take 5).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720832bab : closed 5 (((book1720832.drop 17).take 5).drop 1) = true := by decide +kernel

lemma clear1720832ba : closed 5 ((book1720832.drop 17).take 5) = true :=
  partition_book 5 ((book1720832.drop 17).take 5) 1 clear1720832baa clear1720832bab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720832bba : closed 5 (((book1720832.drop 17).drop 5).take 2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720832bbb : closed 5 (((book1720832.drop 17).drop 5).drop 2) = true := by decide +kernel

lemma clear1720832bb : closed 5 ((book1720832.drop 17).drop 5) = true :=
  partition_book 5 ((book1720832.drop 17).drop 5) 2 clear1720832bba clear1720832bbb

lemma clear1720832b : closed 5 (book1720832.drop 17) = true :=
  partition_book 5 (book1720832.drop 17) 5 clear1720832ba clear1720832bb

lemma clear1720832 : closed 5 book1720832 = true :=
  partition_book 5 book1720832 17 clear1720832a clear1720832b

lemma done1720832 : eliminated 1720832 :=
  eliminateCard (G := shape1720832) (cs := cards505) (ps := moves1720832) (book := book1720832)
    safe505 ok1720832 scan1720832 clear1720832

def shape1720833 : Diagram := ⟨143005501640862,5,1720833,6⟩

def moves1720833 : List Pairing := [[(0,2),(1,5)],
   [(0,1),(5,6)]]

def book1720833 : List (List ℕ) :=
  [[107,228,228,278,299,299,299],
   [108,217,239,267,299,299,299],
   [108,218,239,289,299,299,299],
   [108,227,228,278,299,299,299],
   [108,228,228,277,299,299,299],
   [108,228,228,278,298,299,299],
   [108,228,228,278,299,299,299],
   [117,207,239,289,289,289,299],
   [118,207,239,289,289,289,299],
   [118,218,228,289,289,289,289],
   [118,218,239,289,289,289,289],
   [118,228,229,278,289,289,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1720833 : (shape1720833.valid && moves1720833.all (supports shape1720833)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1720833 : checkPart shape1720833 cards506 moves1720833 book1720833 (quartets shape1720833) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720833aa : closed 5 ((book1720833.take 10).take 9) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720833ab : closed 5 ((book1720833.take 10).drop 9) = true := by decide +kernel

lemma clear1720833a : closed 5 (book1720833.take 10) = true :=
  partition_book 5 (book1720833.take 10) 9 clear1720833aa clear1720833ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720833b : closed 5 (book1720833.drop 10) = true := by decide +kernel

lemma clear1720833 : closed 5 book1720833 = true :=
  partition_book 5 book1720833 10 clear1720833a clear1720833b

lemma done1720833 : eliminated 1720833 :=
  eliminateCard (G := shape1720833) (cs := cards506) (ps := moves1720833) (book := book1720833)
    safe506 ok1720833 scan1720833 clear1720833

def shape1720840 : Diagram := ⟨17661177122974,4,1720840,6⟩

def moves1720840 : List Pairing := [[(0,3),(1,5),(2,6)],
   [(0,1),(2,6)],
   [(0,2),(1,5)]]

def book1720840 : List (List ℕ) :=
  [[106,228,228,278,278,299,299],
   [107,227,228,278,278,299,299],
   [107,228,228,277,278,299,299],
   [107,228,228,278,278,298,299],
   [107,228,228,278,278,299,299],
   [107,228,238,267,278,299,299],
   [108,218,218,289,289,299,299],
   [108,228,228,278,278,299,299],
   [108,228,239,267,278,299,299],
   [108,239,239,267,267,299,299],
   [117,228,228,278,278,288,288],
   [118,218,218,289,289,289,289],
   [118,228,228,278,278,288,288]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1720840 : (shape1720840.valid && moves1720840.all (supports shape1720840)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1720840a : checkPart shape1720840 cards406 moves1720840 book1720840 ((quartets shape1720840).take 32) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1720840b : checkPart shape1720840 cards406 moves1720840 book1720840 ((quartets shape1720840).drop 32) = true := by decide +kernel

lemma scan1720840 : checkPart shape1720840 cards406 moves1720840 book1720840 (quartets shape1720840) = true :=
  partition_quartets shape1720840 cards406 moves1720840 book1720840 (quartets shape1720840) 32 scan1720840a scan1720840b

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720840 : closed 4 book1720840 = true := by decide +kernel

lemma done1720840 : eliminated 1720840 :=
  eliminateCard (G := shape1720840) (cs := cards406) (ps := moves1720840) (book := book1720840)
    safe406 ok1720840 scan1720840 clear1720840

def shape1720841 : Diagram := ⟨160597688733854,4,1720841,7⟩

def moves1720841 : List Pairing := [[(0,3),(1,5),(2,6)],
   [(0,1),(5,6)],
   [(0,2),(5,6)]]

def book1720841 : List (List ℕ) :=
  [[106,228,228,228,228,299,299],
   [107,227,228,228,228,299,299],
   [107,228,228,228,228,298,299],
   [107,228,228,228,228,299,299],
   [108,217,218,239,239,299,299],
   [108,218,218,239,239,299,299],
   [108,218,228,228,238,299,299],
   [108,218,228,228,239,299,299],
   [108,228,228,228,228,299,299]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1720841 : (shape1720841.valid && moves1720841.all (supports shape1720841)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1720841 : checkPart shape1720841 cards407 moves1720841 book1720841 (quartets shape1720841) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720841 : closed 4 book1720841 = true := by decide +kernel

lemma done1720841 : eliminated 1720841 :=
  eliminateCard (G := shape1720841) (cs := cards407) (ps := moves1720841) (book := book1720841)
    safe407 ok1720841 scan1720841 clear1720841

def shape1720848 : Diagram := ⟨8865083060382,5,1720848,6⟩

def moves1720848 : List Pairing := [[(0,2),(1,5)]]

def book1720848 : List (List ℕ) :=
  [[107,167,289,289,299,299,299],
   [107,168,289,289,299,299,299],
   [107,178,278,278,299,299,299],
   [107,189,267,267,299,299,299],
   [108,166,289,289,299,299,299],
   [108,167,288,289,299,299,299],
   [108,167,289,289,298,299,299],
   [108,167,289,289,299,299,299],
   [108,168,288,288,299,299,299],
   [108,168,288,289,299,299,299],
   [108,168,289,289,298,299,299],
   [108,168,289,289,299,299,299],
   [108,177,278,278,299,299,299],
   [108,178,277,278,299,299,299],
   [108,178,278,278,298,299,299],
   [108,178,278,278,299,299,299],
   [108,188,267,267,299,299,299],
   [108,189,266,267,299,299,299],
   [108,189,267,267,298,299,299],
   [108,189,267,267,299,299,299],
   [116,157,289,289,289,299,299],
   [116,158,288,289,289,299,299],
   [116,158,289,289,289,298,299],
   [116,158,289,289,289,299,299],
   [117,157,289,289,289,299,299],
   [117,158,288,289,289,299,299],
   [117,158,289,289,289,298,299],
   [117,158,289,289,289,299,299],
   [117,167,289,289,289,289,289],
   [117,168,289,289,289,289,289],
   [118,157,289,289,289,299,299],
   [118,158,288,289,289,299,299],
   [118,158,289,289,289,298,299],
   [118,158,289,289,289,299,299],
   [118,167,288,288,288,288,288],
   [118,167,289,289,289,289,289],
   [118,168,288,288,288,288,288],
   [118,168,288,289,289,289,289],
   [118,168,289,289,289,289,289],
   [118,178,278,278,288,288,288],
   [127,156,278,278,278,299,299],
   [127,157,278,278,278,299,299],
   [127,158,278,278,278,299,299],
   [128,156,278,278,278,299,299],
   [128,157,277,278,278,299,299],
   [128,157,278,278,278,298,299],
   [128,157,278,278,278,299,299],
   [128,158,278,278,278,299,299],
   [128,167,278,278,278,288,288],
   [128,168,278,278,278,288,288]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1720848 : (shape1720848.valid && moves1720848.all (supports shape1720848)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1720848 : checkPart shape1720848 cards506 moves1720848 book1720848 (quartets shape1720848) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720848aaa : closed 5 (((book1720848.take 31).take 18).take 8) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720848aab : closed 5 (((book1720848.take 31).take 18).drop 8) = true := by decide +kernel

lemma clear1720848aa : closed 5 ((book1720848.take 31).take 18) = true :=
  partition_book 5 ((book1720848.take 31).take 18) 8 clear1720848aaa clear1720848aab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720848aba : closed 5 (((book1720848.take 31).drop 18).take 12) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720848abb : closed 5 (((book1720848.take 31).drop 18).drop 12) = true := by decide +kernel

lemma clear1720848ab : closed 5 ((book1720848.take 31).drop 18) = true :=
  partition_book 5 ((book1720848.take 31).drop 18) 12 clear1720848aba clear1720848abb

lemma clear1720848a : closed 5 (book1720848.take 31) = true :=
  partition_book 5 (book1720848.take 31) 18 clear1720848aa clear1720848ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720848baa : closed 5 (((book1720848.drop 31).take 5).take 2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720848bab : closed 5 (((book1720848.drop 31).take 5).drop 2) = true := by decide +kernel

lemma clear1720848ba : closed 5 ((book1720848.drop 31).take 5) = true :=
  partition_book 5 ((book1720848.drop 31).take 5) 2 clear1720848baa clear1720848bab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720848bba : closed 5 (((book1720848.drop 31).drop 5).take 2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1720848bbb : closed 5 (((book1720848.drop 31).drop 5).drop 2) = true := by decide +kernel

lemma clear1720848bb : closed 5 ((book1720848.drop 31).drop 5) = true :=
  partition_book 5 ((book1720848.drop 31).drop 5) 2 clear1720848bba clear1720848bbb

lemma clear1720848b : closed 5 (book1720848.drop 31) = true :=
  partition_book 5 (book1720848.drop 31) 5 clear1720848ba clear1720848bb

lemma clear1720848 : closed 5 book1720848 = true :=
  partition_book 5 book1720848 31 clear1720848a clear1720848b

lemma done1720848 : eliminated 1720848 :=
  eliminateCard (G := shape1720848) (cs := cards506) (ps := moves1720848) (book := book1720848)
    safe506 ok1720848 scan1720848 clear1720848

def shape1721088 : Diagram := ⟨206429507742,5,1721088,6⟩

def moves1721088 : List Pairing := [[(0,1),(2,5)]]

def book1721088 : List (List ℕ) :=
  [[107,217,217,239,299,299,349],
   [107,228,228,228,299,299,349],
   [108,217,217,239,299,299,349],
   [108,218,239,239,299,299,349],
   [108,227,228,228,299,299,349],
   [108,228,228,228,298,299,349],
   [108,228,228,228,299,299,348],
   [108,228,228,228,299,299,349],
   [108,228,228,229,299,299,349],
   [116,218,218,239,289,289,349],
   [117,218,218,239,289,289,349],
   [117,218,239,239,289,289,349],
   [118,217,239,239,289,289,349],
   [118,218,218,239,289,289,349],
   [118,218,238,239,289,289,349],
   [118,218,239,239,288,289,349],
   [118,218,239,239,289,289,348],
   [118,218,239,239,289,289,349],
   [118,227,229,229,289,289,349],
   [118,228,228,228,288,288,349],
   [118,228,228,229,289,289,349],
   [118,228,229,229,288,289,349],
   [118,228,229,229,289,289,348],
   [118,228,229,229,289,289,349],
   [127,228,228,228,278,278,349],
   [128,218,218,238,278,278,349],
   [128,218,218,239,278,278,349],
   [128,227,228,228,278,278,349],
   [128,228,228,228,277,278,349],
   [128,228,228,228,278,278,348],
   [128,228,228,228,278,278,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721088 : (shape1721088.valid && moves1721088.all (supports shape1721088)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721088 : checkPart shape1721088 cards506 moves1721088 book1721088 (quartets shape1721088) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721088aaa : closed 5 (((book1721088.take 14).take 12).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721088aab : closed 5 (((book1721088.take 14).take 12).drop 7) = true := by decide +kernel

lemma clear1721088aa : closed 5 ((book1721088.take 14).take 12) = true :=
  partition_book 5 ((book1721088.take 14).take 12) 7 clear1721088aaa clear1721088aab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721088aba : closed 5 (((book1721088.take 14).drop 12).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721088abb : closed 5 (((book1721088.take 14).drop 12).drop 1) = true := by decide +kernel

lemma clear1721088ab : closed 5 ((book1721088.take 14).drop 12) = true :=
  partition_book 5 ((book1721088.take 14).drop 12) 1 clear1721088aba clear1721088abb

lemma clear1721088a : closed 5 (book1721088.take 14) = true :=
  partition_book 5 (book1721088.take 14) 12 clear1721088aa clear1721088ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721088baa : closed 5 (((book1721088.drop 14).take 3).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721088baba : closed 5 ((((book1721088.drop 14).take 3).drop 1).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721088babb : closed 5 ((((book1721088.drop 14).take 3).drop 1).drop 1) = true := by decide +kernel

lemma clear1721088bab : closed 5 (((book1721088.drop 14).take 3).drop 1) = true :=
  partition_book 5 (((book1721088.drop 14).take 3).drop 1) 1 clear1721088baba clear1721088babb

lemma clear1721088ba : closed 5 ((book1721088.drop 14).take 3) = true :=
  partition_book 5 ((book1721088.drop 14).take 3) 1 clear1721088baa clear1721088bab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721088bbaa : closed 5 ((((book1721088.drop 14).drop 3).take 3).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721088bbab : closed 5 ((((book1721088.drop 14).drop 3).take 3).drop 1) = true := by decide +kernel

lemma clear1721088bba : closed 5 (((book1721088.drop 14).drop 3).take 3) = true :=
  partition_book 5 (((book1721088.drop 14).drop 3).take 3) 1 clear1721088bbaa clear1721088bbab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721088bbba : closed 5 ((((book1721088.drop 14).drop 3).drop 3).take 2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721088bbbb : closed 5 ((((book1721088.drop 14).drop 3).drop 3).drop 2) = true := by decide +kernel

lemma clear1721088bbb : closed 5 (((book1721088.drop 14).drop 3).drop 3) = true :=
  partition_book 5 (((book1721088.drop 14).drop 3).drop 3) 2 clear1721088bbba clear1721088bbbb

lemma clear1721088bb : closed 5 ((book1721088.drop 14).drop 3) = true :=
  partition_book 5 ((book1721088.drop 14).drop 3) 3 clear1721088bba clear1721088bbb

lemma clear1721088b : closed 5 (book1721088.drop 14) = true :=
  partition_book 5 (book1721088.drop 14) 3 clear1721088ba clear1721088bb

lemma clear1721088 : closed 5 book1721088 = true :=
  partition_book 5 book1721088 14 clear1721088a clear1721088b

lemma done1721088 : eliminated 1721088 :=
  eliminateCard (G := shape1721088) (cs := cards506) (ps := moves1721088) (book := book1721088)
    safe506 ok1721088 scan1721088 clear1721088

def shape1721089 : Diagram := ⟨143142941118622,5,1721089,7⟩

def moves1721089 : List Pairing := [[(0,1),(2,5)],
   [(0,3),(5,6)]]

def book1721089 : List (List ℕ) :=
  [[108,178,228,228,278,299,299],
   [118,158,239,239,289,289,299],
   [118,167,229,229,289,289,289],
   [118,178,229,229,278,289,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721089 : (shape1721089.valid && moves1721089.all (supports shape1721089)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721089 : checkPart shape1721089 cards507 moves1721089 book1721089 (quartets shape1721089) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721089 : closed 5 book1721089 = true := by decide +kernel

lemma done1721089 : eliminated 1721089 :=
  eliminateCard (G := shape1721089) (cs := cards507) (ps := moves1721089) (book := book1721089)
    safe507 ok1721089 scan1721089 clear1721089

def shape1721092 : Diagram := ⟨35390935814302,4,1721092,7⟩

def moves1721092 : List Pairing := [[(0,1),(2,5),(3,6)],
   [(0,4),(2,5),(3,6)],
   [(0,3),(2,5)]]

def book1721092 : List (List ℕ) :=
  [[108,207,228,249,249,278,299],
   [108,217,218,239,239,289,299],
   [108,218,218,239,239,288,299],
   [108,218,218,239,239,289,299],
   [108,218,228,239,239,278,299],
   [108,218,239,239,239,267,299],
   [118,218,218,239,239,289,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721092 : (shape1721092.valid && moves1721092.all (supports shape1721092)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721092 : checkPart shape1721092 cards407 moves1721092 book1721092 (quartets shape1721092) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721092 : closed 4 book1721092 = true := by decide +kernel

lemma done1721092 : eliminated 1721092 :=
  eliminateCard (G := shape1721092) (cs := cards407) (ps := moves1721092) (book := book1721092)
    safe407 ok1721092 scan1721092 clear1721092

def shape1721093 : Diagram := ⟨178327447425182,4,1721093,8⟩

def moves1721093 : List Pairing := [[(0,1),(2,5),(3,6)],
   [(0,4),(2,5),(3,6)]]

def book1721093 : List (List ℕ) :=
  [[108,168,218,239,239,239,299],
   [118,158,218,239,239,239,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721093 : (shape1721093.valid && moves1721093.all (supports shape1721093)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721093 : checkPart shape1721093 cards408 moves1721093 book1721093 (quartets shape1721093) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721093 : closed 4 book1721093 = true := by decide +kernel

lemma done1721093 : eliminated 1721093 :=
  eliminateCard (G := shape1721093) (cs := cards408) (ps := moves1721093) (book := book1721093)
    safe408 ok1721093 scan1721093 clear1721093

def shape1721094 : Diagram := ⟨105776859861150,4,1721094,8⟩

def moves1721094 : List Pairing := [[(0,1),(2,5),(4,6)],
   [(0,3),(2,5),(4,6)]]

def book1721094 : List (List ℕ) :=
  [[108,218,218,239,239,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721094 : (shape1721094.valid && moves1721094.all (supports shape1721094)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721094 : checkPart shape1721094 cards408 moves1721094 book1721094 (quartets shape1721094) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721094 : closed 4 book1721094 = true := by decide +kernel

lemma done1721094 : eliminated 1721094 :=
  eliminateCard (G := shape1721094) (cs := cards408) (ps := moves1721094) (book := book1721094)
    safe408 ok1721094 scan1721094 clear1721094

def shape1721095 : Diagram := ⟨248713371472030,4,1721095,9⟩

def moves1721095 : List Pairing := [[(0,1),(2,5),(4,6)]]

def book1721095 : List (List ℕ) :=
  [[108,168,168,239,239,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721095 : (shape1721095.valid && moves1721095.all (supports shape1721095)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721095 : checkPart shape1721095 cards409 moves1721095 book1721095 (quartets shape1721095) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721095 : closed 4 book1721095 = true := by decide +kernel

lemma done1721095 : eliminated 1721095 :=
  eliminateCard (G := shape1721095) (cs := cards409) (ps := moves1721095) (book := book1721095)
    safe409 ok1721095 scan1721095 clear1721095

def shape1721104 : Diagram := ⟨9002522538142,4,1721104,7⟩

def moves1721104 : List Pairing := [[(0,3),(1,6),(2,5)],
   [(0,2),(1,5)],
   [(0,1),(2,5)],
   [(0,3),(1,5)],
   [(0,2),(1,6)]]

def book1721104 : List (List ℕ) :=
  [[106,178,228,228,278,299,299],
   [107,156,228,228,299,299,299],
   [107,167,228,228,288,299,299],
   [107,168,228,228,288,299,299],
   [107,177,228,228,278,299,299],
   [107,178,217,238,278,299,299],
   [107,178,218,238,278,299,299],
   [107,178,227,228,278,299,299],
   [107,178,228,228,277,299,299],
   [107,178,228,228,278,298,299],
   [107,178,228,228,278,299,299],
   [108,167,218,239,289,299,299],
   [108,168,218,239,289,299,299],
   [108,177,218,238,278,299,299],
   [108,178,207,249,278,299,299],
   [108,178,217,238,278,299,299],
   [108,178,218,237,278,299,299],
   [108,178,218,238,277,299,299],
   [108,178,218,238,278,298,299],
   [108,178,218,238,278,299,299],
   [108,178,218,239,278,299,299],
   [108,178,227,228,278,299,299],
   [108,178,228,228,278,299,299],
   [108,189,218,238,267,299,299],
   [108,189,218,239,267,299,299],
   [117,158,218,239,289,289,299],
   [118,158,218,239,289,289,299],
   [118,168,218,239,289,289,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721104 : (shape1721104.valid && moves1721104.all (supports shape1721104)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721104 : checkPart shape1721104 cards407 moves1721104 book1721104 (quartets shape1721104) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721104 : closed 4 book1721104 = true := by decide +kernel

lemma done1721104 : eliminated 1721104 :=
  eliminateCard (G := shape1721104) (cs := cards407) (ps := moves1721104) (book := book1721104)
    safe407 ok1721104 scan1721104 clear1721104

def shape1721108 : Diagram := ⟨44187028844702,4,1721108,8⟩

def moves1721108 : List Pairing := [[(0,2),(1,5),(3,6)]]

def book1721108 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721108 : (shape1721108.valid && moves1721108.all (supports shape1721108)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721108 : checkPart shape1721108 cards408 moves1721108 book1721108 (quartets shape1721108) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721108 : closed 4 book1721108 = true := by decide +kernel

lemma done1721108 : eliminated 1721108 :=
  eliminateCard (G := shape1721108) (cs := cards408) (ps := moves1721108) (book := book1721108)
    safe408 ok1721108 scan1721108 clear1721108

def shape1721112 : Diagram := ⟨26594709631134,4,1721112,8⟩

def moves1721112 : List Pairing := [[(0,3),(1,5),(2,6)],
   [(0,1),(2,5)]]

def book1721112 : List (List ℕ) :=
  [[106,178,178,228,228,299,299],
   [107,168,168,239,239,299,299],
   [107,177,178,228,228,299,299],
   [107,178,178,227,228,299,299],
   [107,178,178,228,228,298,299],
   [107,178,178,228,228,299,299],
   [108,167,167,239,239,299,299],
   [108,168,168,239,239,299,299],
   [108,178,178,228,228,299,299],
   [108,179,179,228,228,299,299],
   [108,189,189,218,218,299,299],
   [116,158,158,249,249,289,289],
   [117,158,158,249,249,289,289],
   [117,168,168,239,239,289,289],
   [118,158,158,249,249,289,289],
   [118,168,168,239,239,289,289],
   [118,179,179,228,228,289,289],
   [128,158,158,249,249,278,278]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721112 : (shape1721112.valid && moves1721112.all (supports shape1721112)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721112 : checkPart shape1721112 cards408 moves1721112 book1721112 (quartets shape1721112) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721112aa : closed 4 ((book1721112.take 10).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721112ab : closed 4 ((book1721112.take 10).drop 7) = true := by decide +kernel

lemma clear1721112a : closed 4 (book1721112.take 10) = true :=
  partition_book 4 (book1721112.take 10) 7 clear1721112aa clear1721112ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721112ba : closed 4 ((book1721112.drop 10).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721112bb : closed 4 ((book1721112.drop 10).drop 5) = true := by decide +kernel

lemma clear1721112b : closed 4 (book1721112.drop 10) = true :=
  partition_book 4 (book1721112.drop 10) 5 clear1721112ba clear1721112bb

lemma clear1721112 : closed 4 book1721112 = true :=
  partition_book 4 book1721112 10 clear1721112a clear1721112b

lemma done1721112 : eliminated 1721112 :=
  eliminateCard (G := shape1721112) (cs := cards408) (ps := moves1721112) (book := book1721112)
    safe408 ok1721112 scan1721112 clear1721112

def shape1721216 : Diagram := ⟨481374523550,5,1721216,7⟩

def moves1721216 : List Pairing := [[(0,1),(3,5)],
   [(0,4),(3,5)]]

def book1721216 : List (List ℕ) :=
  [[107,189,218,218,218,299,349],
   [108,178,228,228,228,299,349],
   [108,179,228,228,228,299,349],
   [108,189,218,218,218,299,349],
   [118,177,229,229,229,289,349],
   [118,178,228,229,229,289,349],
   [118,178,229,229,229,288,349],
   [118,178,229,229,229,289,348],
   [118,178,229,229,229,289,349],
   [118,189,218,218,218,288,349],
   [128,178,229,229,229,278,349],
   [128,188,218,218,218,278,349],
   [128,189,218,218,218,278,349],
   [139,189,218,218,218,267,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721216 : (shape1721216.valid && moves1721216.all (supports shape1721216)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721216 : checkPart shape1721216 cards507 moves1721216 book1721216 (quartets shape1721216) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721216aa : closed 5 ((book1721216.take 7).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721216ab : closed 5 ((book1721216.take 7).drop 5) = true := by decide +kernel

lemma clear1721216a : closed 5 (book1721216.take 7) = true :=
  partition_book 5 (book1721216.take 7) 5 clear1721216aa clear1721216ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721216ba : closed 5 ((book1721216.drop 7).take 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721216bba : closed 5 (((book1721216.drop 7).drop 3).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721216bbb : closed 5 (((book1721216.drop 7).drop 3).drop 1) = true := by decide +kernel

lemma clear1721216bb : closed 5 ((book1721216.drop 7).drop 3) = true :=
  partition_book 5 ((book1721216.drop 7).drop 3) 1 clear1721216bba clear1721216bbb

lemma clear1721216b : closed 5 (book1721216.drop 7) = true :=
  partition_book 5 (book1721216.drop 7) 3 clear1721216ba clear1721216bb

lemma clear1721216 : closed 5 book1721216 = true :=
  partition_book 5 book1721216 7 clear1721216a clear1721216b

lemma done1721216 : eliminated 1721216 :=
  eliminateCard (G := shape1721216) (cs := cards507) (ps := moves1721216) (book := book1721216)
    safe507 ok1721216 scan1721216 clear1721216

def shape1721217 : Diagram := ⟨143417886134430,5,1721217,8⟩

def moves1721217 : List Pairing := [[(0,1),(3,5)],
   [(0,1),(5,6)]]

def book1721217 : List (List ℕ) :=
  [[118,118,229,229,229,289,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721217 : (shape1721217.valid && moves1721217.all (supports shape1721217)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721217 : checkPart shape1721217 cards508 moves1721217 book1721217 (quartets shape1721217) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721217 : closed 5 book1721217 = true := by decide +kernel

lemma done1721217 : eliminated 1721217 :=
  eliminateCard (G := shape1721217) (cs := cards508) (ps := moves1721217) (book := book1721217)
    safe508 ok1721217 scan1721217 clear1721217

def shape1721218 : Diagram := ⟨70867298570398,4,1721218,8⟩

def moves1721218 : List Pairing := [[(0,1),(3,5),(4,6)]]

def book1721218 : List (List ℕ) :=
  [[118,168,207,239,239,239,299],
   [118,168,218,239,239,239,288]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721218 : (shape1721218.valid && moves1721218.all (supports shape1721218)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721218 : checkPart shape1721218 cards408 moves1721218 book1721218 (quartets shape1721218) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721218 : closed 4 book1721218 = true := by decide +kernel

lemma done1721218 : eliminated 1721218 :=
  eliminateCard (G := shape1721218) (cs := cards408) (ps := moves1721218) (book := book1721218)
    safe408 ok1721218 scan1721218 clear1721218

def shape1721219 : Diagram := ⟨213803810181278,4,1721219,9⟩

def moves1721219 : List Pairing := [[(0,1),(3,5),(4,6)]]

def book1721219 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721219 : (shape1721219.valid && moves1721219.all (supports shape1721219)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721219 : checkPart shape1721219 cards409 moves1721219 book1721219 (quartets shape1721219) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721219 : closed 4 book1721219 = true := by decide +kernel

lemma done1721219 : eliminated 1721219 :=
  eliminateCard (G := shape1721219) (cs := cards409) (ps := moves1721219) (book := book1721219)
    safe409 ok1721219 scan1721219 clear1721219

def shape1721232 : Diagram := ⟨9277467553950,4,1721232,8⟩

def moves1721232 : List Pairing := [[(0,2),(1,6),(3,5)],
   [(0,1),(3,5)],
   [(0,4),(1,5)],
   [(0,4),(1,6),(3,5)]]

def book1721232 : List (List ℕ) :=
  [[108,158,166,249,249,289,299],
   [108,158,167,249,249,289,299],
   [108,158,168,249,249,289,299],
   [108,168,168,239,239,289,299],
   [117,158,168,239,239,289,299],
   [118,158,168,239,239,288,299],
   [118,158,168,239,239,289,299],
   [118,168,168,239,239,289,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721232 : (shape1721232.valid && moves1721232.all (supports shape1721232)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721232 : checkPart shape1721232 cards408 moves1721232 book1721232 (quartets shape1721232) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721232a : closed 4 (book1721232.take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721232b : closed 4 (book1721232.drop 7) = true := by decide +kernel

lemma clear1721232 : closed 4 book1721232 = true :=
  partition_book 4 book1721232 7 clear1721232a clear1721232b

lemma done1721232 : eliminated 1721232 :=
  eliminateCard (G := shape1721232) (cs := cards408) (ps := moves1721232) (book := book1721232)
    safe408 ok1721232 scan1721232 clear1721232

def shape1721234 : Diagram := ⟨79663391600798,4,1721234,9⟩

def moves1721234 : List Pairing := [[(0,1),(3,5),(4,6)]]

def book1721234 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721234 : (shape1721234.valid && moves1721234.all (supports shape1721234)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721234 : checkPart shape1721234 cards409 moves1721234 book1721234 (quartets shape1721234) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721234 : closed 4 book1721234 = true := by decide +kernel

lemma done1721234 : eliminated 1721234 :=
  eliminateCard (G := shape1721234) (cs := cards409) (ps := moves1721234) (book := book1721234)
    safe409 ok1721234 scan1721234 clear1721234

def shape1721240 : Diagram := ⟨26869654646942,4,1721240,9⟩

def moves1721240 : List Pairing := [[(0,1),(2,6),(3,5)]]

def book1721240 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721240 : (shape1721240.valid && moves1721240.all (supports shape1721240)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721240 : checkPart shape1721240 cards409 moves1721240 book1721240 (quartets shape1721240) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721240 : closed 4 book1721240 = true := by decide +kernel

lemma done1721240 : eliminated 1721240 :=
  eliminateCard (G := shape1721240) (cs := cards409) (ps := moves1721240) (book := book1721240)
    safe409 ok1721240 scan1721240 clear1721240

def shape1721242 : Diagram := ⟨97255578693790,4,1721242,10⟩

def moves1721242 : List Pairing := [[(0,1),(3,5),(4,6)]]

def book1721242 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721242 : (shape1721242.valid && moves1721242.all (supports shape1721242)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721242 : checkPart shape1721242 cards410 moves1721242 book1721242 (quartets shape1721242) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721242 : closed 4 book1721242 = true := by decide +kernel

lemma done1721242 : eliminated 1721242 :=
  eliminateCard (G := shape1721242) (cs := cards410) (ps := moves1721242) (book := book1721242)
    safe410 ok1721242 scan1721242 clear1721242

def shape1721244 : Diagram := ⟨62054160953502,4,1721244,10⟩

def moves1721244 : List Pairing := [[(0,1),(2,5),(3,6)]]

def book1721244 : List (List ℕ) :=
  [[108,168,168,168,189,189,299]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721244 : (shape1721244.valid && moves1721244.all (supports shape1721244)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721244 : checkPart shape1721244 cards410 moves1721244 book1721244 (quartets shape1721244) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721244 : closed 4 book1721244 = true := by decide +kernel

lemma done1721244 : eliminated 1721244 :=
  eliminateCard (G := shape1721244) (cs := cards410) (ps := moves1721244) (book := book1721244)
    safe410 ok1721244 scan1721244 clear1721244

def shape1721280 : Diagram := ⟨1039720272030,5,1721280,8⟩

def moves1721280 : List Pairing := []

def book1721280 : List (List ℕ) :=
  [[127,128,229,229,229,229,349],
   [128,128,228,229,229,229,349],
   [128,128,229,229,229,229,348],
   [128,128,229,229,229,229,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721280 : (shape1721280.valid && moves1721280.all (supports shape1721280)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721280 : checkPart shape1721280 cards508 moves1721280 book1721280 (quartets shape1721280) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721280aa : closed 5 ((book1721280.take 2).take 1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721280ab : closed 5 ((book1721280.take 2).drop 1) = true := by decide +kernel

lemma clear1721280a : closed 5 (book1721280.take 2) = true :=
  partition_book 5 (book1721280.take 2) 1 clear1721280aa clear1721280ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721280b : closed 5 (book1721280.drop 2) = true := by decide +kernel

lemma clear1721280 : closed 5 book1721280 = true :=
  partition_book 5 book1721280 2 clear1721280a clear1721280b

lemma done1721280 : eliminated 1721280 :=
  eliminateCard (G := shape1721280) (cs := cards508) (ps := moves1721280) (book := book1721280)
    safe508 ok1721280 scan1721280 clear1721280

def shape1721296 : Diagram := ⟨9835813302430,4,1721296,9⟩

def moves1721296 : List Pairing := [[(0,2),(1,6),(4,5)]]

def book1721296 : List (List ℕ) :=
  [[117,118,158,239,239,239,299],
   [118,118,157,239,239,239,299],
   [118,118,158,238,239,239,299],
   [118,118,158,239,239,239,298],
   [118,118,158,239,239,239,299],
   [128,128,158,229,229,229,299]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721296 : (shape1721296.valid && moves1721296.all (supports shape1721296)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721296 : checkPart shape1721296 cards409 moves1721296 book1721296 (quartets shape1721296) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721296 : closed 4 book1721296 = true := by decide +kernel

lemma done1721296 : eliminated 1721296 :=
  eliminateCard (G := shape1721296) (cs := cards409) (ps := moves1721296) (book := book1721296)
    safe409 ok1721296 scan1721296 clear1721296

def shape1721304 : Diagram := ⟨27428000395422,4,1721304,10⟩

def moves1721304 : List Pairing := [[(0,1),(2,6),(4,5)]]

def book1721304 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721304 : (shape1721304.valid && moves1721304.all (supports shape1721304)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721304 : checkPart shape1721304 cards410 moves1721304 book1721304 (quartets shape1721304) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721304 : closed 4 book1721304 = true := by decide +kernel

lemma done1721304 : eliminated 1721304 :=
  eliminateCard (G := shape1721304) (cs := cards410) (ps := moves1721304) (book := book1721304)
    safe410 ok1721304 scan1721304 clear1721304

def shape1721308 : Diagram := ⟨62612506701982,4,1721308,11⟩

def moves1721308 : List Pairing := []

def book1721308 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721308 : (shape1721308.valid && moves1721308.all (supports shape1721308)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721308 : checkPart shape1721308 cards411 moves1721308 book1721308 (quartets shape1721308) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721308 : closed 4 book1721308 = true := by decide +kernel

lemma done1721308 : eliminated 1721308 :=
  eliminateCard (G := shape1721308) (cs := cards411) (ps := moves1721308) (book := book1721308)
    safe411 ok1721308 scan1721308 clear1721308

def shape1721310 : Diagram := ⟨132998430748830,4,1721310,12⟩

def moves1721310 : List Pairing := []

def book1721310 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721310 : (shape1721310.valid && moves1721310.all (supports shape1721310)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721310 : checkPart shape1721310 cards412 moves1721310 book1721310 (quartets shape1721310) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721310 : closed 4 book1721310 = true := by decide +kernel

lemma done1721310 : eliminated 1721310 :=
  eliminateCard (G := shape1721310) (cs := cards412) (ps := moves1721310) (book := book1721310)
    safe412 ok1721310 scan1721310 clear1721310

def shape1721344 : Diagram := ⟨34630287550,6,1721344,5⟩

def moves1721344 : List Pairing := []

def book1721344 : List (List ℕ) :=
  [[66,289,289,289,289,289,349],
   [67,288,289,289,289,289,349],
   [67,289,289,289,289,289,348],
   [67,289,289,289,289,289,349],
   [68,287,289,289,289,289,349],
   [68,288,288,289,289,289,349],
   [68,288,289,289,289,289,348],
   [68,288,289,289,289,289,349],
   [68,289,289,289,289,289,347],
   [68,289,289,289,289,289,348],
   [68,289,289,289,289,289,349],
   [77,277,278,278,278,278,349],
   [77,278,278,278,278,278,348],
   [77,278,278,278,278,278,349],
   [78,277,278,278,278,278,349],
   [78,278,278,278,278,278,348],
   [78,278,278,278,278,278,349]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721344 : (shape1721344.valid && moves1721344.all (supports shape1721344)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721344 : checkPart shape1721344 cards605 moves1721344 book1721344 (quartets shape1721344) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721344aa : closed 6 ((book1721344.take 6).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721344ab : closed 6 ((book1721344.take 6).drop 5) = true := by decide +kernel

lemma clear1721344a : closed 6 (book1721344.take 6) = true :=
  partition_book 6 (book1721344.take 6) 5 clear1721344aa clear1721344ab

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721344ba : closed 6 ((book1721344.drop 6).take 2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721344bb : closed 6 ((book1721344.drop 6).drop 2) = true := by decide +kernel

lemma clear1721344b : closed 6 (book1721344.drop 6) = true :=
  partition_book 6 (book1721344.drop 6) 2 clear1721344ba clear1721344bb

lemma clear1721344 : closed 6 book1721344 = true :=
  partition_book 6 book1721344 6 clear1721344a clear1721344b

lemma done1721344 : eliminated 1721344 :=
  eliminateCard (G := shape1721344) (cs := cards605) (ps := moves1721344) (book := book1721344)
    safe605 ok1721344 scan1721344 clear1721344

def shape1721360 : Diagram := ⟨8830723317950,5,1721360,6⟩

def moves1721360 : List Pairing := [[(0,2),(1,6)]]

def book1721360 : List (List ℕ) :=
  [[67,207,289,289,289,289,299],
   [67,217,289,289,289,289,289],
   [67,218,288,289,289,289,289],
   [67,218,289,289,289,289,289],
   [67,228,278,289,289,289,289],
   [68,207,289,289,289,289,299],
   [68,217,289,289,289,289,289],
   [68,218,288,289,289,289,289],
   [68,218,289,289,289,289,289],
   [68,228,278,289,289,289,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721360 : (shape1721360.valid && moves1721360.all (supports shape1721360)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721360 : checkPart shape1721360 cards506 moves1721360 book1721360 (quartets shape1721360) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721360a : closed 5 (book1721360.take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721360b : closed 5 (book1721360.drop 7) = true := by decide +kernel

lemma clear1721360 : closed 5 book1721360 = true :=
  partition_book 5 book1721360 7 clear1721360a clear1721360b

lemma done1721360 : eliminated 1721360 :=
  eliminateCard (G := shape1721360) (cs := cards506) (ps := moves1721360) (book := book1721360)
    safe506 ok1721360 scan1721360 clear1721360

def shape1721368 : Diagram := ⟨26422910410942,5,1721368,7⟩

def moves1721368 : List Pairing := [[(0,1),(2,6)],
   [(0,3),(2,6)]]

def book1721368 : List (List ℕ) :=
  [[67,218,218,239,289,289,289],
   [68,218,218,239,289,289,289]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721368 : (shape1721368.valid && moves1721368.all (supports shape1721368)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721368 : checkPart shape1721368 cards507 moves1721368 book1721368 (quartets shape1721368) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721368 : closed 5 book1721368 = true := by decide +kernel

lemma done1721368 : eliminated 1721368 :=
  eliminateCard (G := shape1721368) (cs := cards507) (ps := moves1721368) (book := book1721368)
    safe507 ok1721368 scan1721368 clear1721368

def shape1721372 : Diagram := ⟨61607416717502,5,1721372,8⟩

def moves1721372 : List Pairing := [[(0,1),(3,6)],
   [(0,4),(3,6)]]

def book1721372 : List (List ℕ) :=
  [[58,189,218,218,218,299,299]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721372 : (shape1721372.valid && moves1721372.all (supports shape1721372)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721372 : checkPart shape1721372 cards508 moves1721372 book1721372 (quartets shape1721372) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721372 : closed 5 book1721372 = true := by decide +kernel

lemma done1721372 : eliminated 1721372 :=
  eliminateCard (G := shape1721372) (cs := cards508) (ps := moves1721372) (book := book1721372)
    safe508 ok1721372 scan1721372 clear1721372

def shape1721374 : Diagram := ⟨131993340764350,5,1721374,9⟩

def moves1721374 : List Pairing := [[(0,1),(4,6)]]

def book1721374 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721374 : (shape1721374.valid && moves1721374.all (supports shape1721374)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721374 : checkPart shape1721374 cards509 moves1721374 book1721374 (quartets shape1721374) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721374 : closed 5 book1721374 = true := by decide +kernel

lemma done1721374 : eliminated 1721374 :=
  eliminateCard (G := shape1721374) (cs := cards509) (ps := moves1721374) (book := book1721374)
    safe509 ok1721374 scan1721374 clear1721374

def shape1721375 : Diagram := ⟨274929852375230,5,1721375,10⟩

def moves1721375 : List Pairing := []

def book1721375 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721375 : (shape1721375.valid && moves1721375.all (supports shape1721375)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721375 : checkPart shape1721375 cards510 moves1721375 book1721375 (quartets shape1721375) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721375 : closed 5 book1721375 = true := by decide +kernel

lemma done1721375 : eliminated 1721375 :=
  eliminateCard (G := shape1721375) (cs := cards510) (ps := moves1721375) (book := book1721375)
    safe510 ok1721375 scan1721375 clear1721375

def shape1721376 : Diagram := ⟨4432676798718,6,1721376,6⟩

def moves1721376 : List Pairing := []

def book1721376 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok1721376 : (shape1721376.valid && moves1721376.all (supports shape1721376)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma scan1721376 : checkPart shape1721376 cards606 moves1721376 book1721376 (quartets shape1721376) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear1721376 : closed 6 book1721376 = true := by decide +kernel

lemma done1721376 : eliminated 1721376 :=
  eliminateCard (G := shape1721376) (cs := cards606) (ps := moves1721376) (book := book1721376)
    safe606 ok1721376 scan1721376 clear1721376

end Seven

namespace Seven

lemma steps0 {n : ℕ} (a : n ∈ [0,1048576,1081344,1081408,1572864,1574912,1574913,1575040,1638400,1638464,1638466,1642496,1642497,1642624,
  1642626]) : eliminated n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact done0
  · exact done1048576
  · exact done1081344
  · exact done1081408
  · exact done1572864
  · exact done1574912
  · exact done1574913
  · exact done1575040
  · exact done1638400
  · exact done1638464
  · exact done1638466
  · exact done1642496
  · exact done1642497
  · exact done1642624
  · exact done1642626

lemma steps1 {n : ℕ} (a : n ∈ [1642627,1642688,1644544,1644545,1671168,1671232,1671234,1703936,1704000,1704002,1712128,1712129,1712192,1712193,
  1712194]) : eliminated n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact done1642627
  · exact done1642688
  · exact done1644544
  · exact done1644545
  · exact done1671168
  · exact done1671232
  · exact done1671234
  · exact done1703936
  · exact done1704000
  · exact done1704002
  · exact done1712128
  · exact done1712129
  · exact done1712192
  · exact done1712193
  · exact done1712194

lemma steps2 {n : ℕ} (a : n ∈ [1712384,1712386,1712387,1712388,1712448,1712450,1712452,1712454,1712640,1712648,1712650,1716224,1716225,1716288,
  1716352]) : eliminated n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact done1712384
  · exact done1712386
  · exact done1712387
  · exact done1712388
  · exact done1712448
  · exact done1712450
  · exact done1712452
  · exact done1712454
  · exact done1712640
  · exact done1712648
  · exact done1712650
  · exact done1716224
  · exact done1716225
  · exact done1716288
  · exact done1716352

lemma steps3 {n : ℕ} (a : n ∈ [1716353,1716354,1716355,1716356,1716416,1716420,1716736,1716740,1716741,1716744,1716745,1716864,1716872,1716873,
  1716876]) : eliminated n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact done1716353
  · exact done1716354
  · exact done1716355
  · exact done1716356
  · exact done1716416
  · exact done1716420
  · exact done1716736
  · exact done1716740
  · exact done1716741
  · exact done1716744
  · exact done1716745
  · exact done1716864
  · exact done1716872
  · exact done1716873
  · exact done1716876

lemma steps4 {n : ℕ} (a : n ∈ [1718272,1718273,1718784,1718785,1718792,1718793,1719040,1719044,1719045,1719168,1720320,1720321,1720832,1720833,
  1720840]) : eliminated n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact done1718272
  · exact done1718273
  · exact done1718784
  · exact done1718785
  · exact done1718792
  · exact done1718793
  · exact done1719040
  · exact done1719044
  · exact done1719045
  · exact done1719168
  · exact done1720320
  · exact done1720321
  · exact done1720832
  · exact done1720833
  · exact done1720840

lemma steps5 {n : ℕ} (a : n ∈ [1720841,1720848,1721088,1721089,1721092,1721093,1721094,1721095,1721104,1721108,1721112,1721216,1721217,1721218,
  1721219]) : eliminated n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact done1720841
  · exact done1720848
  · exact done1721088
  · exact done1721089
  · exact done1721092
  · exact done1721093
  · exact done1721094
  · exact done1721095
  · exact done1721104
  · exact done1721108
  · exact done1721112
  · exact done1721216
  · exact done1721217
  · exact done1721218
  · exact done1721219

lemma steps6 {n : ℕ} (a : n ∈ [1721232,1721234,1721240,1721242,1721244,1721280,1721296,1721304,1721308,1721310,1721344,1721360,1721368,1721372,
  1721374]) : eliminated n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact done1721232
  · exact done1721234
  · exact done1721240
  · exact done1721242
  · exact done1721244
  · exact done1721280
  · exact done1721296
  · exact done1721304
  · exact done1721308
  · exact done1721310
  · exact done1721344
  · exact done1721360
  · exact done1721368
  · exact done1721372
  · exact done1721374

lemma steps7 {n : ℕ} (a : n ∈ [1721375,1721376]) : eliminated n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl | rfl
  · exact done1721375
  · exact done1721376

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
lemma all_shapes {n : ℕ} (a : n ∈ forms) : eliminated n := by
  change n ∈ ([0,1048576,1081344,1081408,1572864,1574912,1574913,1575040,1638400,1638464,1638466,1642496,1642497,1642624,
  1642626] ++ ([1642627,1642688,1644544,1644545,1671168,1671232,1671234,1703936,1704000,1704002,1712128,1712129,1712192,1712193,
  1712194] ++ ([1712384,1712386,1712387,1712388,1712448,1712450,1712452,1712454,1712640,1712648,1712650,1716224,1716225,1716288,
  1716352] ++ ([1716353,1716354,1716355,1716356,1716416,1716420,1716736,1716740,1716741,1716744,1716745,1716864,1716872,1716873,
  1716876] ++ ([1718272,1718273,1718784,1718785,1718792,1718793,1719040,1719044,1719045,1719168,1720320,1720321,1720832,1720833,
  1720840] ++ ([1720841,1720848,1721088,1721089,1721092,1721093,1721094,1721095,1721104,1721108,1721112,1721216,1721217,1721218,
  1721219] ++ ([1721232,1721234,1721240,1721242,1721244,1721280,1721296,1721304,1721308,1721310,1721344,1721360,1721368,1721372,
  1721374] ++ ([1721375,1721376])))))))) at a
  simp only [List.mem_append] at a
  rcases a with a | a | a | a | a | a | a | a
  · exact steps0 a
  · exact steps1 a
  · exact steps2 a
  · exact steps3 a
  · exact steps4 a
  · exact steps5 a
  · exact steps6 a
  · exact steps7 a

end Seven

lemma solve : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
  apply reduce
  intro F df C X Y Z b p K g h w ord
  obtain ⟨f,l⟩ := Seven.ranking F w.nz
  have z := l.covered w.tf Seven.examined (Nat.zero_le _)
  exact Seven.all_shapes z F C X Y Z b p K g h w ord f l.toLabel rfl

end FiveApart

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := FiveApart.solve
