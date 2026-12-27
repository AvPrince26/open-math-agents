import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386054
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383816
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385956
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381822

/- Six exclusive neighbors on each side. The first part derives
   inequalities for independent sets, degree deficits, exchanges,
   pairs of rows and thresholds on missing edges. The second part
   certifies the search. First draw the six remaining vertices and
   the supports of the three common neighbors. Project the possible
   degree assignments to sorted row numbers, then check all feasible
   splits of each row between the exclusive sides. Each computation
   is a closed proposition checked by the kernel. -/
open Finset
namespace SixApart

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
    (Y : Finset (Fin 23)) (x : Fin 23) := 6 - hits F x Y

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

/- Extract only the data that the row argument uses. There are six
   rows Z, three common columns C and two sets X,Y of six columns. -/
structure Side (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (b K g : ℕ) : Prop where
  budget : degrees F (C ∪ Y) + 20 + (g+3) = F.edgeFinset.card
  width : b + mass F Z X = 17 + g
  cost : K = g + 3 + loss F X
  link : ∀ x ∈ X, F.degree x ≤ 8 ∧ 1 ≤ hits F x Y ∧
    hits F x Z + hits F x Y + 1 = F.degree x
  charge : 2 * toll F X Y ≤ K
  high : ∀ i ∈ Z, F.degree i = 9 → hits F i Z + hits F i X ≤ 6
  pack : ∀ T ⊆ Z, indep F T → gain F (C ∪ Y) T ≤ g
  star : ∀ i, 2 * (hits F i X * (4 + hits F i Y - 6)) +
    gain F (C ∪ Y) (traceOn F i Z) ≤ K
  move : ∀ T ⊆ Z, degrees F T + (∑ x ∈ C, (2 * hits F x T - hits F x Z)) + 12 ≤
    g+3 + 9 + 2 * mass F T (C ∪ Y) + mass F T T
  sep : Disjoint C X
  away : Disjoint X Z
  big : X.card = 6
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
  nc : C.card = 3
  nz : Z.card = 6
  row : ∀ i ∈ Z, hits F i Z + hits F i C + hits F i X + hits F i Y = F.degree i ∧
    hits F i X + hits F i Y ≤ 6
  column : ∀ x ∈ C, hits F x Z + 2 = F.degree x ∧
    ∀ i ∈ Z, ¬ F.Adj i x → ∃ j ∈ Z, F.Adj i j ∧ F.Adj x j
  inside : mass F Z Z = 2 * b
  total : F.edgeFinset.card + b = 18 + mass F X Y + degrees F Z
  gap : mass F X Y + p = 36
  fee : K + 20 + mass F X Y = b + 48
  twice : K + 40 ≤ 2*b + 48
  left : Side F C X Y Z b K g
  right : Side F C Y X Z b K h

lemma Board.rev (w : Board F C X Y Z b p K g h) : Board F C Y X Z b p K h g := by
  refine ⟨w.tf,w.low,w.deg,w.cut,w.high,w.cz,w.xy.symm,w.nc,w.nz,?_,w.column,
    w.inside,?_,?_,?_,w.twice,w.right,w.left⟩
  · intro i hi
    have := w.row i hi
    omega
  · rw [sym_mass]; exact w.total
  · rw [sym_mass]; exact w.gap
  rw [sym_mass]; exact w.fee

lemma Side.base (w : Side F C X Y Z b K g) : g + 3 ≤ K := by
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
  have f : ∀ x ∈ X, miss F Y x + hits F x Y = 6 := by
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

lemma width_arith {B M g : ℕ} (a : B + M + 6 = 20 + (g+3)) : B + M = 17 + g := by omega

lemma size_arith {a b : ℕ} (t : a + 6 = b) : a = b - 6 := by omega

lemma reduce
    (close : ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
      (C X Y Z : Finset (Fin 23)) (b p K g h : ℕ),
      Board F C X Y Z b p K g h → h ≤ g → False) :
    OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro F inst H C X Y Z u v b p K g h k N d m ind t D L η side
    tf lo _ deg cut _ high ih _ _ _ _ _ _ _ _ hc hx hy hz
    cc cx cy cz _ row cols inside total gap _ _ fee twice order lhs rhs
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
  change C.card + 6 = 9 at cc
  change Z.card + 6 = 12 at cz
  exact close F C X Y Z b p K g h ⟨tf,lo,deg,cut,free,cn,xy,size_arith cc,size_arith cz,row,cols,
    inside,total,gap,fee,twice,a,q⟩ order

abbrev deficit (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S : Finset (Fin 23)) :=
  ∑ i ∈ S, (9 - F.degree i)

lemma Board.numbers (w : Board F C X Y Z b p K g h) :
    degrees F Z + deficit F Z = 54 ∧
    K + F.edgeFinset.card + deficit F Z = 100 ∧
    K + 8 = b + p ∧ K ≤ 8 + 2*b ∧ K + deficit F Z ≤ 12 ∧
    g + h + mass F Z C + deficit F Z = 20 := by
  have total : degrees F Z + deficit F Z = 54 := by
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

lemma Board.upper (w : Board F C X Y Z b p K g h) : K ≤ 11 := by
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
    mass F I Z ≤ b ∧ ∀ i ∈ I, hits F i Z + I.card ≤ 6 := by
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
    3 ≤ hits F i C + mass F (traceOn F i Z) C := by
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
    mass F Z C ≤ 3*s ∧ 17 + g ≤ b + 6*s := by
  have f : mass F C Z ≤ C.card * s := cap_sum (fun x _ => support w.tf rank x)
  have f' : mass F X Z ≤ X.card * s := cap_sum (fun x _ => support w.tf rank x)
  rw [sym_mass,w.nc] at f
  rw [sym_mass,w.left.big] at f'
  have := w.left.width
  omega

lemma Board.isolated (w : Board F C X Y Z b p K g h) (hi : i ∈ Z)
    (z : hits F i Z = 0) : hits F i C = 3 := by
  have a : traceOn F i Z = ∅ := card_eq_zero.mp z
  have t := w.contacts hi
  rw [a,show mass F ∅ C = 0 from sum_empty] at t
  have := hits_le F i C
  have := w.nc
  omega

lemma Board.pendant (w : Board F C X Y Z b p K g h) (hi : i ∈ Z)
    (hj : j ∈ Z) (a : F.Adj i j) (one : hits F i Z = 1) :
    hits F i C + hits F j C = 3 := by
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
    hits F i Z ≤ 5 := by
  have f : indep F {i} := by simp [indep]
  have b := (w.bound (singleton_subset_iff.mpr hi) f).2 i (mem_singleton_self _)
  rw [card_singleton] at b
  omega

lemma Board.avoid (w : Board F C X Y Z b p K g h) (e : F.Adj i x) :
    hits F x Z ≤ 6 - hits F i Z := by
  have t : hits F i Z + hits F x Z ≤ Z.card := meet_bound F w.tf Z e
  have := w.nz
  omega

lemma Board.losses (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    (i : Fin 23) :
    hits F i X * (1 + hits F i Y - min s (6 - hits F i Z)) + g + 3 ≤ K := by
  have point (x) (hx : x ∈ traceOn F i X) :
      1 + hits F i Y - min s (6 - hits F i Z) ≤ 8 - F.degree x := by
    obtain ⟨a,l⟩ := mem_trace.mp hx
    have := w.left.link x l
    have m : hits F i Y + hits F x Y ≤ Y.card := meet_bound F w.tf Y a
    have := w.right.big
    have := support w.tf rank x
    have := w.avoid a
    omega
  have f : hits F i X * (1 + hits F i Y - min s (6 - hits F i Z)) ≤ loss F X :=
    (floor_sum point).trans (sum_sub_le inter_subset_right)
  have := w.left.cost
  omega

lemma Board.star (w : Board F C X Y Z b p K g h) (i : Fin 23) :
    2 * (hits F i X * (hits F i Y - 2)) +
      gain F (C ∪ Y) (traceOn F i Z) ≤ K := by
  have t := w.left.star i
  rw [show 4 + hits F i Y - 6 = hits F i Y - 2 by omega] at t
  exact t

lemma Board.neighbor (w : Board F C X Y Z b p K g h) (hj : j ∈ Z) (a : F.Adj i j) :
    2 * (hits F i X * (hits F i Y - 2)) + (F.degree j - 2*hits F j (C ∪ Y)) ≤ K := by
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
      (3 - hits F i C) * s := by
  let I := traceOn F i Z
  let M := traceOn F i C
  have sub : M ⊆ C := inter_subset_right
  have none : mass F M I = 0 :=
    no_mass fun _ a _ b => common_free w.tf (mem_trace.mp a).1 (mem_trace.mp b).1
  have size : (C \ M).card = 3 - hits F i C := by rw [card_sdiff_of_subset sub,w.nc]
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
    degrees F (traceOn F i Z) ≤ g + (3 - hits F i C)*s + 2 * mass F (traceOn F i Z) Y := by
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

/- Each column of X meeting rows i,j misses their combined supports
   in Y. Charge for its missing neighbors beyond the first two. -/
abbrev ov (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (i j : Fin 23)
    (X : Finset (Fin 23)) := (traceOn F i X ∩ traceOn F j X).card

lemma ov_size (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (i j : Fin 23)
    (X : Finset (Fin 23)) :
    ov F i j X ≤ hits F i X ∧ ov F i j X ≤ hits F j X ∧
    hits F i X + hits F j X ≤ X.card + ov F i j X := by
  refine ⟨card_le_card inter_subset_left,card_le_card inter_subset_right,?_⟩
  have t := card_union_add_card_inter (traceOn F i X) (traceOn F j X)
  rw [← t]
  exact Nat.add_le_add_right (card_le_card (union_subset inter_subset_right inter_subset_right)) _

lemma toll_regions {f : Fin 23 → ℕ} (a : U ⊆ X) (d : V ⊆ X)
    (one : ∀ i ∈ U, m ≤ f i) (two : ∀ i ∈ V, n ≤ f i)
    (both : ∀ i ∈ U ∩ V, r ≤ f i) :
    (U.card - (U ∩ V).card)*m + (V.card - (U ∩ V).card)*n + (U ∩ V).card*r ≤
      ∑ i ∈ X, f i := by
  let W := U ∩ V
  have e : W ⊆ U := inter_subset_left
  have h : W ⊆ V := inter_subset_right
  have x := floor_sum (f := f) (I := U \ W) (fun i hi => one i (mem_sdiff.mp hi).1)
  have y := floor_sum (f := f) (I := V \ W) (fun i hi => two i (mem_sdiff.mp hi).1)
  rw [card_sdiff_of_subset e] at x
  rw [card_sdiff_of_subset h] at y
  have s : (∑ i ∈ U ∪ V, f i) + (∑ i ∈ U ∩ V, f i) =
      (∑ i ∈ U, f i) + ∑ i ∈ V, f i := sum_union_inter
  have j := sum_sdiff (f := f) e
  have k := sum_sdiff (f := f) h
  have l := sum_sub_le (f := f) (union_subset a d)
  have z := floor_sum both
  change _ + (∑ i ∈ W, f i) = _ at s
  change W.card * r ≤ (∑ i ∈ W, f i) at z
  change (U.card - W.card)*m + (V.card - W.card)*n + W.card*r ≤ _
  omega

lemma trace_subset (e : F.Adj x y) (tf : F.CliqueFree 3) (S : Finset (Fin 23)) :
    traceOn F x S ⊆ S \ traceOn F y S :=
  fun _ h => mem_sdiff.mpr ⟨(mem_trace.mp h).2,
    disjoint_left.mp (traces_disjoint tf e S) h⟩

lemma Board.blank (w : Board F C X Y Z b p K g h) (e : F.Adj i x) :
    hits F i Y ≤ miss F Y x ∧ hits F i Y - 2 ≤ price F Y x := by
  have d : hits F i Y + hits F x Y ≤ Y.card := meet_bound F w.tf Y e
  rw [w.right.big] at d
  unfold miss price
  omega

lemma Board.blank_two (w : Board F C X Y Z b p K g h)
    (e : F.Adj i x) (t : F.Adj j x) :
    hits F i Y + hits F j Y ≤ 5 + ov F i j Y ∨ x ∉ X := by
  by_cases a : x ∈ X
  · left
    have d := union_subset (trace_subset e w.tf Y) (trace_subset t w.tf Y)
    have f := card_le_card d
    rw [card_sdiff_of_subset inter_subset_right,w.right.big] at f
    have q := card_union_add_card_inter (traceOn F i Y) (traceOn F j Y)
    have n : (traceOn F x Y).card ≥ 1 := (w.left.link x a).2.1
    unfold hits ov
    unfold traceOn at q n f ⊢
    omega
  exact Or.inr a

lemma Board.shared (w : Board F C X Y Z b p K g h)
    (e : F.Adj i x) (t : F.Adj j x) :
    hits F i Y + hits F j Y - ov F i j Y - 2 ≤ price F Y x := by
  have d := union_subset (trace_subset e w.tf Y) (trace_subset t w.tf Y)
  have f := card_le_card d
  rw [card_sdiff_of_subset inter_subset_right,w.right.big] at f
  have q := card_union_add_card_inter (traceOn F i Y) (traceOn F j Y)
  have n : (traceOn F x Y).card ≤ 6 := (hits_le F x Y).trans w.right.big.le
  unfold price hits ov
  unfold traceOn at q n f ⊢
  omega

def paid (x y r s u v : ℕ) :=
  (x-u)*(y-2) + (r-u)*(s-2) + u*(y+s-v-2)

lemma Board.overlap (w : Board F C X Y Z b p K g h) (i j : Fin 23) :
    2 * paid (hits F i X) (hits F i Y) (hits F j X) (hits F j Y)
        (ov F i j X) (ov F i j Y) ≤ K := by
  have a : ∀ x ∈ traceOn F i X, hits F i Y - 2 ≤ price F Y x :=
    fun _ e => (w.blank (mem_trace.mp e).1).2
  have l : ∀ x ∈ traceOn F j X, hits F j Y - 2 ≤ price F Y x :=
    fun _ e => (w.blank (mem_trace.mp e).1).2
  have t : ∀ x ∈ traceOn F i X ∩ traceOn F j X,
      hits F i Y + hits F j Y - ov F i j Y - 2 ≤ price F Y x := by
    intro x hx
    obtain ⟨q,r⟩ := mem_inter.mp hx
    exact w.shared (mem_trace.mp q).1 (mem_trace.mp r).1
  have b := toll_regions (X := X) inter_subset_right inter_subset_right a l t
  exact (Nat.mul_le_mul_left 2 b).trans w.left.charge

def twoBase (K x y : ℕ) :=
  max (x-4) (if 3 ≤ y then x - (if y = 3 ∧ 10 ≤ K then 1 else 0) else 0)

def threeBase (K x y : ℕ) :=
  if 0 < x ∧ 0 < y ∧ 5 ≤ x+y ∧ K < 2*(x+y) then min 3 x else 0

lemma mul_gain {a b : ℕ} (p : 0 < a) (q : 0 < b) : a+b ≤ a*b+1 := by
  have t := Nat.mul_le_mul_left (a-1) q
  rw [Nat.mul_one,Nat.sub_mul,one_mul] at t
  have v := Nat.mul_le_mul_right b (show 1 ≤ a from p)
  rw [one_mul] at v
  omega

lemma two_paid {r s u v : ℕ} (l : u ≤ 2) (z : v ≤ s) :
    paid 2 4 r s u v = 4 + (r-u)*(s-2) + u*(s-v) := by
  unfold paid
  rw [show 4+s-v-2 = 2+(s-v) by omega,Nat.mul_add]
  omega

lemma two_lower {r s u v : ℕ} (l : u ≤ 2) (z : v ≤ s)
    (n : 2 + r ≤ 6 + u) (b : 2 * paid 2 4 r s u v ≤ K) (top : K ≤ 11) :
    twoBase K r s ≤ u ∧ (r = 2 → s = 4 → u = 2 ∧ v = 4) := by
  rw [two_paid l z] at b
  have a : 3 ≤ s → r ≤ u + (if s = 3 ∧ 10 ≤ K then 1 else 0) := by
    intro high
    have m := Nat.mul_le_mul_left (r-u) (show 1 ≤ s-2 by omega)
    split
    · omega
    next no =>
      by_cases c : 4 ≤ s
      · have := Nat.mul_le_mul_left (r-u) (show 2 ≤ s-2 by omega)
        omega
      omega
  constructor
  · unfold twoBase
    split <;> omega
  rintro rfl rfl
  have : u = 2 := by have := a (by decide); omega
  subst u
  omega

lemma three_paid {r s u v : ℕ} (l : u ≤ 3) (z : v ≤ s) :
    paid 3 3 r s u v = 3 + (r-u)*(s-2) + u*(s-v) := by
  unfold paid
  rw [show 3+s-v-2 = 1+(s-v) by omega,Nat.mul_add]
  omega

lemma three_large {r s u v : ℕ} (a : 3 ≤ r) (y : 1 ≤ s) (small : s ≤ 3)
    (l : u ≤ 3) (z : v ≤ s) (j : v ≤ 3) (t : u ≤ r)
    (f : paid 3 3 r s u v < r+s) (g : paid 3 3 s r v u < s+r) :
    u = 3 ∧ v = s := by
  rw [three_paid l z] at f
  rw [three_paid j t] at g
  have full : v = s := by
    by_contra no
    have q : 0 < s-v := by omega
    by_cases c : r = u
    · have := Nat.mul_le_mul_left u q
      omega
    have := mul_gain q (show 0 < r-2 by omega)
    have := Nat.mul_le_mul_left v (show 1 ≤ r-u by omega)
    omega
  subst v
  by_cases eq : r = u
  · omega
  have := mul_gain y (show 0 < r-u by omega)
  omega

lemma three_lower {r s u v : ℕ} (a : r+s ≤ 6)
    (l : u ≤ 3) (t : u ≤ r) (j : v ≤ 3) (z : v ≤ s)
    (f : 2 * paid 3 3 r s u v ≤ K) (g : 2 * paid 3 3 s r v u ≤ K) :
    threeBase K r s ≤ u := by
  unfold threeBase
  split
  next ok =>
    by_cases b : 3 ≤ r
    · have := three_large b (show 1 ≤ s by omega) (by omega) l z j t (by omega) (by omega)
      omega
    have := three_large (show 3 ≤ s by omega) (show 1 ≤ r by omega) (by omega)
      j t l z (by omega) (by omega)
    omega
  exact Nat.zero_le _

lemma Board.twos (w : Board F C X Y Z b p K g h) (a : hits F i X = 2)
    (d : hits F i Y = 4) (j : Fin 23) :
    twoBase K (hits F j X) (hits F j Y) ≤ ov F i j X ∧
    (hits F j X = 2 → hits F j Y = 4 → ov F i j X = 2 ∧ ov F i j Y = 4) := by
  have t := w.overlap i j
  have u := ov_size F i j X
  have z := ov_size F i j Y
  rw [a,d] at t
  rw [a,w.left.big] at u
  exact two_lower u.1 z.2.1 u.2.2 t w.upper

lemma Board.threes (w : Board F C X Y Z b p K g h) (a : hits F i X = 3)
    (d : hits F i Y = 3) (hj : j ∈ Z) : threeBase K (hits F j X) (hits F j Y) ≤ ov F i j X := by
  have t := w.overlap i j
  have l := w.rev.overlap i j
  have u := ov_size F i j X
  have z := ov_size F i j Y
  rw [a,d] at t l
  rw [a] at u
  rw [d] at z
  exact three_lower (w.row j hj).2 u.1 u.2.1 z.1 z.2.1 t l

lemma same_trace (a : hits F i X = n) (d : hits F j X = n) (e : ov F i j X = n) :
    traceOn F i X = traceOn F j X := by
  have t : traceOn F i X ∩ traceOn F j X = traceOn F i X :=
    eq_of_subset_of_card_le inter_subset_left (a.trans e.symm).le
  have s : traceOn F i X ∩ traceOn F j X = traceOn F j X :=
    eq_of_subset_of_card_le inter_subset_right (d.trans e.symm).le
  exact t.symm.trans s

lemma Board.opposite (w : Board F C X Y Z b p K g h)
    (a : hits F i X + hits F j X = 6) (n : ov F i j X = 0) : ov F i j Y = 0 := by
  by_contra! no
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
  obtain ⟨l,r⟩ := mem_inter.mp hx
  obtain ⟨e,q⟩ := mem_trace.mp l
  have := (w.rev.blank_two e (mem_trace.mp r).1).resolve_right (not_not.mpr q)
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
    2 * (hits F i X * (hits F i Y - 2) + hits F j X * (hits F j Y - 2)) ≤ K := by
  constructor
  · rw [← w.missing]
    exact sum_pair_region (U := traceOn F i X) (V := traceOn F j X)
      inter_subset_right inter_subset_right d
      (fun _ s => (w.blank (mem_trace.mp s).1).1) (fun _ s => (w.blank (mem_trace.mp s).1).1)
  have f : hits F i X * (hits F i Y - 2) + hits F j X * (hits F j Y - 2) ≤ toll F X Y :=
    sum_pair_region (U := traceOn F i X) (V := traceOn F j X)
      inter_subset_right inter_subset_right d
      (fun _ s => (w.blank (mem_trace.mp s).1).2) (fun _ s => (w.blank (mem_trace.mp s).1).2)
  exact (Nat.mul_le_mul_left 2 f).trans w.left.charge

/- Moving a selection of rows and columns. -/
lemma Board.take (w : Board F C X Y Z b p K g h) (s : indep F S)
    (t : indep F T) (d : Disjoint S T) :
    degrees F S + 20 + gain F S T ≤ F.edgeFinset.card := by
  let L := T.filter fun x => 2 * hits F x S ≤ F.degree x
  have sub : L ⊆ T := filter_subset _ _
  have f := free_part t sub
  have a : gain F S L = gain F S T := by
    refine sum_subset sub ?_
    intro x hx n
    exact Nat.sub_eq_zero_of_le (by
      have m : ¬ 2 * hits F x S ≤ F.degree x := fun v => n (mem_filter.mpr ⟨hx,v⟩)
      omega)
  have e : gain F S L + 2 * mass F L S = degrees F L := by
    unfold gain mass degrees
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ q => Nat.sub_add_cancel (mem_filter.mp q).2
  have m := move_bound F S s w.cut ∅ L (empty_subset _) (d.mono_right sub)
  change degrees F S + 20 + (∑ x ∈ L, (F.degree x + 2 * hits F x ∅)) ≤
    F.edgeFinset.card + degrees F ∅ + (∑ x ∈ L, (2 * hits F x S + hits F x L)) at m
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at m
  change degrees F S + 20 + (degrees F L + 2 * mass F L ∅) ≤
    F.edgeFinset.card + degrees F ∅ + (2 * mass F L S + mass F L L) at m
  rw [show degrees F ∅ = 0 from sum_empty,mass_zero F f] at m
  omega

lemma degree_join (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (d : Disjoint U V) :
    degrees F (U ∪ V) = degrees F U + degrees F V := sum_union d

lemma gain_join (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (S : Finset (Fin 23)) (d : Disjoint U V) :
    gain F S (U ∪ V) = gain F S U + gain F S V := sum_union d

lemma overlap_mass (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (X Z : Finset (Fin 23))
    (i : Fin 23) : (∑ j ∈ Z, ov F i j X) = mass F (traceOn F i X) Z := by
  rw [sym_mass]
  refine sum_congr rfl ?_
  intro j _
  apply congrArg card
  ext x
  simp only [traceOn,mem_inter]
  tauto

lemma Board.local_cut (w : Board F C X Y Z b p K g h) (i : Fin 23) :
    (∑ j ∈ Z, ov F i j X) + gain F (C ∪ Y) (traceOn F i Z) ≤
      g + 3 + hits F i X * (5 - hits F i Y) := by
  let A := traceOn F i X
  let T := traceOn F i Z
  have d : Disjoint A T := w.left.away.mono inter_subset_right inter_subset_right
  have f : indep F (A ∪ T) := free_part (independent_neighbors F w.tf i)
    (union_subset inter_subset_left inter_subset_left)
  have l : Disjoint (C ∪ Y) (A ∪ T) :=
    disjoint_union_right.mpr ⟨(disjoint_union_left.mpr
      ⟨w.left.sep,w.xy.symm⟩).mono_right inter_subset_right,
      (disjoint_union_left.mpr ⟨w.cz,w.right.away⟩).mono_right inter_subset_right⟩
  have u := w.take w.right.free f l
  rw [gain_join F _ d] at u
  have b := w.left.budget
  have point (x) (hx : x ∈ A) :
      hits F x Z ≤ (F.degree x - 2*hits F x (C ∪ Y)) + (5-hits F i Y) := by
    obtain ⟨e,hx⟩ := mem_trace.mp hx
    have := w.left.link x hx
    have q : hits F i Y + hits F x Y ≤ Y.card := meet_bound F w.tf Y e
    rw [w.right.big] at q
    rw [(w.left.near hx).2]
    omega
  have a := sum_le_sum point
  rw [sum_add_distrib,sum_const,smul_eq_mul] at a
  change mass F A Z ≤ gain F (C ∪ Y) A + hits F i X * (5-hits F i Y) at a
  rw [overlap_mass]
  change mass F A Z + gain F (C ∪ Y) T ≤ _
  omega

abbrev wing (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (i : Fin 23) (X Y : Finset (Fin 23)) :=
  traceOn F i X ∪ traceOn F i Y

abbrev tall (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y Z : Finset (Fin 23)) :=
  Z.filter fun i => hits F i X = 2 ∧ hits F i Y = 4

lemma wing_sub (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (i : Fin 23) :
    wing F i X Y ⊆ X ∪ Y := union_subset_union inter_subset_right inter_subset_right

lemma Board.wing_free (w : Board F C X Y Z b p K g h) (i : Fin 23) :
    indep F (C ∪ wing F i X Y) := by
  have f : indep F (wing F i X Y) := free_part (independent_neighbors F w.tf i)
    (union_subset inter_subset_left inter_subset_left)
  refine join_free (free_part w.left.free subset_union_left) f ?_
  intro c hc x hx
  rcases mem_union.mp (wing_sub (X := X) (Y := Y) F i hx) with a|a
  · exact w.left.free _ (mem_union_left _ hc) _ (mem_union_right _ a)
  exact w.right.free _ (mem_union_left _ hc) _ (mem_union_right _ a)

lemma Board.wing_cut (w : Board F C X Y Z b p K g h) (i : Fin 23) (s : I ⊆ Z)
    (f : indep F I)
    (quiet : ∀ j ∈ I, hits F j (wing F i X Y) = 0) :
    degrees F C + degrees F (wing F i X Y) + 20 + gain F C I ≤ F.edgeFinset.card := by
  have d : Disjoint C (wing F i X Y) :=
    (disjoint_union_right.mpr ⟨w.left.sep,w.right.sep⟩).mono_right (wing_sub (X := X) (Y := Y) F i)
  have e : Disjoint (wing F i X Y) Z :=
    (disjoint_union_left.mpr ⟨w.left.away,w.right.away⟩).mono_left (wing_sub (X := X) (Y := Y) F i)
  have q : gain F (C ∪ wing F i X Y) I = gain F C I := by
    refine sum_congr rfl ?_
    intro j hj
    rw [hit_join F j d,quiet j hj,add_zero]
  have a := w.take (w.wing_free i) f
    ((disjoint_union_left.mpr ⟨w.cz,e⟩).mono_right s)
  rw [degree_join F d,q] at a
  exact a

lemma Board.gap_wing (w : Board F C X Y Z b p K g h) (i : Fin 23) :
    hits F i X * 5 + hits F i Y * 5 +
        (∑ j ∈ Z, ov F i j X) + (∑ j ∈ Z, ov F i j Y) ≤
      degrees F (wing F i X Y) + K := by
  have one (A B g h) (l : Board F C A B Z b p K g h) :
      hits F i A * 5 + (∑ j ∈ Z, ov F i j A) ≤
        degrees F (traceOn F i A) + toll F A B := by
    have point (x) (hx : x ∈ traceOn F i A) :
        5 + hits F x Z ≤ F.degree x + price F B x := by
      have := l.left.link x (mem_trace.mp hx).2
      unfold price
      omega
    have a := sum_le_sum point
    rw [sum_add_distrib,sum_const,smul_eq_mul,sum_add_distrib] at a
    change hits F i A * 5 + mass F (traceOn F i A) Z ≤ degrees F (traceOn F i A) +
      toll F (traceOn F i A) B at a
    have t : toll F (traceOn F i A) B ≤ toll F A B := sum_sub_le inter_subset_right
    rw [overlap_mass]
    omega
  have := one _ _ _ _ w
  have := one _ _ _ _ w.rev
  have := w.left.charge
  have := w.right.charge
  have v : Disjoint (traceOn F i X) (traceOn F i Y) :=
    w.xy.mono inter_subset_right inter_subset_right
  rw [wing,degree_join F v]
  omega

lemma Board.degree_C (w : Board F C X Y Z b p K g h) :
    degrees F C = mass F Z C + 6 := by
  have t : mass F C Z + (∑ _x ∈ C, 2) = degrees F C := by
    unfold mass
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x hx => (w.column x hx).1
  rw [sym_mass,sum_const,smul_eq_mul,w.nc] at t
  exact t.symm

lemma Board.joint (w : Board F C X Y Z b p K g h) (i : Fin 23)
    (a : hits F i X = 3) (d : hits F i Y = 3) :
    (∑ j ∈ Z, ov F i j X) + (∑ j ∈ Z, ov F i j Y) +
      gain F C (traceOn F i Z) ≤ 24 + g + h := by
  have quiet : ∀ j ∈ traceOn F i Z, hits F j (wing F i X Y) = 0 := by
    intro j hj
    refine (zero_iff F j _).mpr ?_
    intro x hx
    have e : x ∈ F.neighborFinset i := (union_subset inter_subset_left inter_subset_left) hx
    exact common_free w.tf (mem_trace.mp hj).1 ((F.mem_neighborFinset _ _).mp e)
  have f := w.wing_cut (I := traceOn F i Z) i inter_subset_right (trace_ind w.tf i Z) quiet
  have := w.degree_C
  have := w.numbers
  have := w.gap_wing i
  omega

lemma Board.tall_free (w : Board F C X Y Z b p K g h) :
    indep F (tall F X Y Z) := by
  intro i hi j hj e
  have t : hits F i Y + hits F j Y ≤ Y.card := meet_bound F w.tf Y e
  rw [(mem_filter.mp hi).2.2,(mem_filter.mp hj).2.2,w.right.big] at t
  omega

lemma Board.wing_eq (w : Board F C X Y Z b p K g h) (hi : i ∈ tall F X Y Z)
    (hj : j ∈ tall F X Y Z) : wing F i X Y = wing F j X Y := by
  obtain ⟨_,u,v⟩ := mem_filter.mp hi
  obtain ⟨_,u',v'⟩ := mem_filter.mp hj
  obtain ⟨e,f⟩ := (w.twos u v j).2 u' v'
  rw [wing,wing,same_trace u u' e,same_trace v v' f]

lemma Board.opposite_cut (w : Board F C X Y Z b p K g h)
    (hj : j ∈ tall F Y X Z) (d : Disjoint (wing F i X Y) (wing F j X Y)) :
    degrees F C + degrees F (wing F i X Y) + 20 + gain F C (tall F Y X Z) ≤
      F.edgeFinset.card := by
  refine w.wing_cut i (filter_subset _ _) w.rev.tall_free ?_
  intro z hz
  apply (zero_iff F _ _).mpr
  intro y hy e
  have q : y ∈ wing F z Y X := by
    rcases mem_union.mp (wing_sub F i hy) with l|r
    · exact mem_union_right _ (mem_trace.mpr ⟨e,l⟩)
    exact mem_union_left _ (mem_trace.mpr ⟨e,r⟩)
  rw [w.rev.wing_eq hz hj,wing,union_comm] at q
  exact disjoint_left.mp d hy q

lemma ov_zero (a : ov F i j X = 0) : Disjoint (traceOn F i X) (traceOn F j X) :=
  disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp a)

lemma trace_full (a : hits F i X + hits F j X = X.card)
    (d : Disjoint (traceOn F i X) (traceOn F j X)) : traceOn F i X ∪ traceOn F j X = X := by
  refine eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right) ?_
  rw [card_union_of_disjoint d]
  exact a.ge

lemma Board.opposite_bound (w : Board F C X Y Z b p K g h) (hi : i ∈ tall F X Y Z)
    (hj : j ∈ tall F Y X Z) (n : ov F i j X = 0) :
    16 ≤ p ∧ gain F C (tall F X Y Z) + gain F C (tall F Y X Z) ≤ g+h+6 := by
  obtain ⟨_,a,b'⟩ := mem_filter.mp hi
  obtain ⟨_,c,d⟩ := mem_filter.mp hj
  have dx := ov_zero n
  have dy := ov_zero (w.opposite (by omega) n)
  have wide := (w.unshared dx).1
  rw [a,b',c,d] at wide
  have di : Disjoint (wing F i X Y) (wing F j X Y) := by
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨dx,?_⟩,
      disjoint_union_right.mpr ⟨?_,dy⟩⟩
    · exact w.xy.mono inter_subset_right inter_subset_right
    exact w.xy.symm.mono inter_subset_right inter_subset_right
  have f := w.opposite_cut hj di
  have e : Disjoint (wing F j Y X) (wing F i Y X) := by
    rw [wing,wing,union_comm,union_comm (traceOn F i Y)]
    exact di.symm
  have r := w.rev.opposite_cut hi e
  rw [wing,union_comm,← wing] at r
  have s : wing F i X Y ∪ wing F j X Y = X ∪ Y := by
    have u := trace_full (by rw [a,d,w.left.big]) dx
    have v := trace_full (by rw [b',c,w.right.big]) dy
    calc
      _ = (traceOn F i X ∪ traceOn F j X) ∪ (traceOn F i Y ∪ traceOn F j Y) := by unfold wing; ac_rfl
      _ = _ := by rw [u,v]
  have z := degree_join F di
  rw [s,degree_join F w.xy] at z
  have l := w.left.budget
  have t := w.right.budget
  rw [degree_join F w.right.sep] at l
  rw [degree_join F w.left.sep] at t
  exact ⟨wide,by omega⟩

def twoMin (K p g h e x y : ℕ) :=
  if x = 4 ∧ y = 2 ∧ (p < 16 ∨ g+h+6 < e) then 1 else twoBase K x y

abbrev excess (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (C X Y Z : Finset (Fin 23)) :=
  gain F C (tall F X Y Z) + gain F C (tall F Y X Z)

lemma twoMono {K K' p p' g h e x y : ℕ} (a : K ≤ K') (d : p ≤ p') :
    twoMin K' p' g h e x y ≤ twoMin K p g h e x y := by
  unfold twoMin twoBase
  split_ifs <;> omega

lemma threeMono {K K' x y : ℕ} (a : K ≤ K') : threeBase K' x y ≤ threeBase K x y := by
  unfold threeBase
  split_ifs <;> omega

lemma Board.twoCut (w : Board F C X Y Z b p K g h) (hi : i ∈ Z)
    (a : hits F i X = 2) (d : hits F i Y = 4) (q : K ≤ n) (r : p ≤ t) :
    (∑ j ∈ Z, twoMin n t g h (excess F C X Y Z) (hits F j X) (hits F j Y)) +
       gain F (C ∪ Y) (traceOn F i Z) ≤ g + 5 := by
  have bound (j) (hj : j ∈ Z) : twoMin n t g h (excess F C X Y Z) (hits F j X) (hits F j Y) ≤
      ov F i j X := by
    refine (twoMono q r).trans ?_
    unfold twoMin
    split
    next u =>
      by_contra! no
      have f := w.opposite_bound (i := i) (j := j) (mem_filter.mpr ⟨hi,a,d⟩)
        (mem_filter.mpr ⟨hj,u.2.1,u.1⟩) (by omega)
      unfold excess at u
      omega
    exact (w.twos a d j).1
  have x := sum_le_sum bound
  have c := w.local_cut i
  rw [a,d] at c
  omega

lemma Board.threeCut (w : Board F C X Y Z b p K g h)
    (a : hits F i X = 3) (d : hits F i Y = 3) (q : K ≤ n) :
    (∑ j ∈ Z, threeBase n (hits F j X) (hits F j Y)) +
      gain F (C ∪ Y) (traceOn F i Z) ≤ g + 9 ∧
    (∑ j ∈ Z, threeBase n (hits F j X) (hits F j Y)) +
      (∑ j ∈ Z, threeBase n (hits F j Y) (hits F j X)) +
      gain F C (traceOn F i Z) ≤ 24 + g + h := by
  have x := sum_le_sum fun _ hj => (threeMono q).trans (w.threes a d hj)
  have y := sum_le_sum fun _ hj => (threeMono q).trans (w.rev.threes d a hj)
  have c := w.local_cut i
  rw [a,d] at c
  have := w.joint i a d
  omega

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
      (heavy F X Y 4).card + (heavy F X Y 5).card ≤ p ∧
    2 * ((heavy F X Y 3).card + (heavy F X Y 4).card + (heavy F X Y 5).card) ≤ K := by
  let f (t : ℕ) (x : Fin 23) := if t ≤ miss F Y x then 1 else 0
  have point (x) (_ : x ∈ X) :
      f 1 x + f 2 x + f 3 x + f 4 x + f 5 x ≤ miss F Y x := by
    unfold f
    split_ifs <;> omega
  have top (x) (_ : x ∈ X) : f 3 x + f 4 x + f 5 x ≤ price F Y x := by
    unfold f price miss
    split_ifs <;> omega
  have a := sum_le_sum point
  have d := sum_le_sum top
  have c (t) : (∑ x ∈ X, f t x) = (heavy F X Y t).card := sum_top
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,c,c,c,c,c] at a
  rw [sum_add_distrib,sum_add_distrib,c,c,c] at d
  rw [← w.missing]
  exact ⟨a,(Nat.mul_le_mul_left 2 d).trans w.left.charge⟩

/- Lists preserve multiplicities of identical rows. Deleting one
   occurrence keeps exactly the rows for the other five vertices. -/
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
def Row.tx (r : Row) := r.x*(r.y-2)
def Row.ty (r : Row) := r.y*(r.x-2)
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
  decide (r ≤ copies ls fun l => decide (l+r ≤ 6)) &&
  (List.range 7).all fun t => decide (r*t ≤ b + tally ls fun l => t-l)

def rank (ls : List ℕ) (b : ℕ) :=
  largest (List.range 7) fun r => if possible ls b r then r else 0

lemma Board.rank_test (w : Board F C X Y Z b p K g h)
    {ls : List ℕ} (u : Shows S (fun i => hits F i Z) ls)
    (s : S ⊆ Z) (a : I ⊆ S) (f : indep F I) : I.card ≤ rank ls b := by
  have t := a.trans s
  obtain ⟨m,e⟩ := w.bound t f
  have size := card_le_card t
  rw [w.nz] at size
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

def eligible (r : Base) : Bool := decide (3 ≤ r.l + r.a ∧ r.l ≤ r.a + 3)

def highCap (B : List Base) (b : ℕ) := rank ((B.filter eligible).map Base.l) b

def lowest (v : Base) := 2 - (v.l + v.a)

def allowance (B : List Base) (b e : ℕ) := e + highCap B b - 6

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
  change decide (3 ≤ hits F i Z + hits F i C ∧ hits F i Z ≤ hits F i C + 3) = true
  rw [decide_eq_true_eq]
  omega

lemma Board.allow (w : Board F C X Y Z b p K g h) {ls : List Base}
    (l : Shows Z (stamp F C Z) ls) :
    6 + tally ls lowest ≤ deficit F Z + highCap ls b ∧
    ∀ i ∈ Z, 8 - F.degree i ≤ allowance ls b (deficit F Z) := by
  have point (i) (hi : i ∈ Z) : (9 - F.degree i) + (if F.degree i = 9 then 1 else 0) =
      1 + (8 - F.degree i) := by
    have := w.deg i
    split <;> omega
  have e := sum_congr (s₁ := Z) rfl point
  rw [sum_add_distrib,sum_top,sum_add_distrib,sum_const,smul_eq_mul,w.nz] at e
  change deficit F Z + _ = 6 * 1 + loss F Z at e
  have d := w.nineCount l
  have t : tally ls lowest ≤ loss F Z := by
    rw [l.total]
    apply sum_le_sum
    intro i hi
    have := w.row i hi
    change 2 - (hits F i Z + hits F i C) ≤ 8 - F.degree i
    omega
  refine ⟨by omega,?_⟩
  intro i hi
  have q : 8 - F.degree i ≤ loss F Z := term_le_sum (f := fun z => 8 - F.degree z) hi
  unfold allowance
  omega

def upperK (b e : ℕ) := min (8+2*b) (12-e)
def upperP (b e : ℕ) := upperK b e + 8 - b

lemma Board.caps (w : Board F C X Y Z b p K g h) :
    K ≤ upperK b (deficit F Z) ∧ p ≤ upperP b (deficit F Z) ∧
    deficit F Z ≤ 9 ∧ upperK b (deficit F Z) ≤ 11 := by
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
    decide (3 ≤ common x + tally ns common) &&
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
  stepEdge n u.l v.l && decide (u.a+v.a ≤ 3) &&
    (decide (u.a+v.a = 3) || (decide (1 < u.l) && decide (1 < v.l)))

def joins (n K p : ℕ) (u v : Row) : Bool :=
  nearEdge n u.key v.key &&
  decide (u.x+v.x ≤ 6) && decide (u.y+v.y ≤ 6) &&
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
  change hits F i C + hits F j C = 3 ∨ 1 < hits F i Z ∧ 1 < hits F j Z
  omega

lemma Board.linked (w : Board F C X Y Z b p K g h) (e : K ≤ m) (d : p ≤ t) :
    allows F Z (entry F C X Y Z) (joins (alive F Z) m t) := by
  intro i hi j hj a
  have tx : hits F i X + hits F j X ≤ 6 := (meet_bound F w.tf X a).trans w.left.big.le
  have ty : hits F i Y + hits F j Y ≤ 6 := (meet_bound F w.tf Y a).trans w.right.big.le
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
    below ys x.l 0 (G + 2*((3-x.a)*s)) (fun y => 2*(y.l+y.a)) (fun _ => 0)

lemma Board.reduce_row (w : Board F C X Y Z b p K g h) (s : I ⊆ Z) :
    degrees F I = mass F I Z + mass F I C + mass F I X + mass F I Y := by
  unfold mass
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i hi => (w.row i (s hi)).1.symm

lemma Board.nice (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    (i : Fin 23) :
    2 * mass F (traceOn F i Z) Z ≤ g+h + 2 * mass F (traceOn F i Z) C ∧
    2 * (mass F (traceOn F i Z) Z + mass F (traceOn F i Z) C) ≤
      g+h + 2*((3-hits F i C)*s) := by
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
  change degrees F I ≤ g + (3-hits F i C)*s + 2 * mass F I Y at l
  change degrees F I ≤ h + (3-hits F i C)*s + 2 * mass F I X at r
  rw [w.reduce_row sub] at l r
  change 2 * mass F I Z ≤ g+h + 2 * mass F I C ∧
      2 * (mass F I Z + mass F I C) ≤ g+h + 2*((3-hits F i C)*s)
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
    g+h + 2*((3-hits F i C)*s) + ∑ _j ∈ traceOn F i Z, 0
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
  let c := v 3 + v 4 + v 5
  decide (2*c ≤ K) && decide (v 1 + v 2 + c ≤ p)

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
  have := x 5
  simp only [timetable,Bool.and_eq_true,decide_eq_true_eq]
  omega

def bare (rs : List Row) := tally (rs.filter fun r => decide (r.zdeg = 0)) Row.px

def premium (rs : List Row) :=
  tally (rs.filter fun r => decide (r.x = 2 ∧ r.y = 4)) Row.rest

lemma Board.bare_value (w : Board F C X Y Z b p K g h) {rs : List Row}
    (u : Shows Z (entry F C X Y Z) rs) :
    bare rs = gain F (C ∪ Y) (emptyRows F Z) := by
  unfold bare
  rw [(u.select _).total]
  simp only [decide_eq_true_eq]
  exact sum_congr rfl fun _ hj => w.p_row (mem_filter.mp hj).1

lemma Board.premium_value (w : Board F C X Y Z b p K g h) {rs : List Row}
    (u : Shows Z (entry F C X Y Z) rs) :
    premium rs = gain F C (tall F X Y Z) := by
  unfold premium
  rw [(u.select _).total]
  simp only [decide_eq_true_eq]
  exact sum_congr rfl fun _ hj => w.rest_row (mem_filter.mp hj).1

lemma Board.balance (w : Board F C X Y Z b p K g h) {rs : List Row}
    (u : Shows Z (entry F C X Y Z) rs) {test : Row → Row → Bool}
    (a : allows F Z (entry F C X Y Z) test) (hi : i ∈ Z) {L R : ℕ}
    (bound : L + gain F (C ∪ Y) (traceOn F i Z) ≤ R) :
    below (options rs test (entry F C X Y Z i)) (hits F i Z) L R Row.px (fun _ => 0) = true := by
  apply u.below_all a hi
  rw [sum_const_zero,add_zero]
  have e : (∑ j ∈ traceOn F i Z, (entry F C X Y Z j).px) = gain F (C ∪ Y) (traceOn F i Z) :=
    sum_congr rfl fun _ hj => w.p_row (mem_inter.mp hj).2
  rwa [e]

def stageSide (rs : List Row) (n s K p g h : ℕ) :=
  let test := joins n K p
  let e := premium rs + premium (rs.map Row.op)
  let m := tally rs fun j => twoMin K p g h e j.x j.y
  let v := tally rs fun j => threeBase K j.x j.y
  let q := tally rs fun j => threeBase K j.y j.x
  rs.all fun r =>
    let ts := options rs test r
    below ts r.zdeg (bare rs) g Row.px (fun _ => 0) &&
    below ts r.zdeg 0 (g+(3-r.cdeg)*s) Row.d (fun j => 2*j.y) &&
    (if r.x = 2 ∧ r.y = 4 then below ts r.zdeg m (g+5) Row.px (fun _ => 0)
     else if r.x = 3 ∧ r.y = 3 then
       below ts r.zdeg v (g+9) Row.px (fun _ => 0) &&
       below ts r.zdeg (v+q) (24+g+h) Row.rest (fun _ => 0)
     else true)

lemma Board.stage_pass (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    {rs : List Row} (u : Shows Z (entry F C X Y Z) rs) (e : K ≤ m) (d : p ≤ t) :
    stageSide rs (alive F Z) s m t g h = true := by
  have a := w.linked e d
  unfold stageSide
  dsimp only
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i,hi,rfl⟩ := u.mem.mp hx
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [w.bare_value u]
    exact w.balance u a hi (w.plus_empty hi)
  · apply u.below_all a hi
    have z : (∑ j ∈ traceOn F i Z, (entry F C X Y Z j).d) = degrees F (traceOn F i Z) :=
      sum_congr rfl fun _ hj => w.d_row (mem_inter.mp hj).2
    rw [zero_add,z,← mul_sum]
    exact w.switch rank i
  split
  · next f =>
      rw [w.premium_value u,w.rev.premium_value (u.record Row.op),u.total]
      exact w.balance u a hi (w.twoCut hi f.1 f.2 e d)
  split
  · next f =>
      obtain ⟨m₁,m₂⟩ := w.threeCut f.1 f.2 e
      rw [Bool.and_eq_true,u.total,u.total]
      refine ⟨w.balance u a hi m₁,?_⟩
      apply u.below_all a hi
      have z : (∑ j ∈ traceOn F i Z, (entry F C X Y Z j).rest) = gain F C (traceOn F i Z) :=
        sum_congr rfl fun _ hj => w.rest_row (mem_inter.mp hj).2
      rw [sum_const_zero,add_zero,z]
      exact m₂
  rfl

def finalTest (rs : List Row) (n s K p g h : ℕ) :=
  fits rs (joins n K p) Row.zdeg Row.cdeg &&
  stageSide rs n s K p g h && stageSide (rs.map Row.op) n s K p h g &&
  timetable rs n K p && timetable (rs.map Row.op) n K p

lemma Board.finish_pass (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    {rs : List Row} (u : Shows Z (entry F C X Y Z) rs) (e : K ≤ m) (d : p ≤ t) :
    finalTest rs (alive F Z) s m t g h = true := by
  have v : Shows Z (entry F C Y X Z) (rs.map Row.op) := u.record Row.op
  simp only [finalTest,Bool.and_eq_true]
  exact ⟨⟨⟨⟨w.fitting u (w.linked e d) (joins_sym _ _ _) Row.zdeg Row.cdeg
    (fun _ => rfl) (fun _ => rfl),w.stage_pass rank u e d⟩,
    w.rev.stage_pass rank v e d⟩,w.time_pass u e d⟩,w.rev.time_pass v e d⟩

def admissible (s K p g h e : ℕ) (r : Row) : Bool :=
  decide (3 ≤ r.d) && decide (r.d ≤ 9) && decide (8-r.d ≤ e) &&
  decide (r.d = 9 → r.zdeg + max r.x r.y ≤ 6) &&
  decide (r.px ≤ g) && decide (r.py ≤ h) && decide (r.x*r.y ≤ p) &&
  decide (2*r.tx ≤ K) && decide (2*r.ty ≤ K) &&
  decide (r.x * (1+r.y-min s (6-r.zdeg)) + g + 3 ≤ K) &&
  decide (r.y * (1+r.x-min s (6-r.zdeg)) + h + 3 ≤ K)

def choices (s K p g h e : ℕ) (a : Base) :=
  ((List.range 7).flatMap fun x => (List.range (7-x)).map (fun y => Row.mk a x y)).filter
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
  have f : F.degree i = 9 → hits F i Z + max (hits F i X) (hits F i Y) ≤ 6 := by
    intro u
    have := w.left.high i hi u
    have := w.right.high i hi u
    omega
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a.1,a.2⟩,loss⟩,f⟩,w.left.plus hi⟩,w.right.plus hi⟩,
    (w.prod_le i).trans r⟩,?_⟩,?_⟩,(w.losses rank i).trans q⟩,(w.rev.losses rank i).trans q⟩
  · exact (Nat.le_add_right _ _).trans ((w.star i).trans q)
  exact (Nat.le_add_right _ _).trans ((w.rev.star i).trans q)

def Base.serial (r : Base) := (5-r.l)*4+r.a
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

def unpack (i : ℕ) : Base := ⟨5 - i / 40, i / 10 % 4⟩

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

def seek (n s K p g h : ℕ) : List (List Row) → List Row → ℕ → ℕ → Bool
  | [], as, x, y => decide (x = 0) && decide (y = 0) && finalTest as n s K p g h
  | ys :: slots, as, x, y =>
    ys.any fun r =>
      decide (r.x ≤ x) && decide (r.y ≤ y) &&
      window slots Row.x (x-r.x) &&
      as.all (fun j => follow n K p g h j r) &&
      decide (r.zdeg ≤ (as.filter (joins n K p r)).length +
        (slots.filter fun v => v.any (joins n K p r)).length) &&
      seek n s K p g h slots (as ++ [r]) (x-r.x) (y-r.y)

lemma Board.recover (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    {rs : List Row} (u : Shows Z (entry F C X Y Z) rs)
    (e : K ≤ m) (d : p ≤ t)
    (so : rs.Pairwise fun i j => follow (alive F Z) m t g h i j = true)
    {as bs : List Row} {slots : List (List Row)}
    (eq : rs = as ++ bs) (ok : picks bs slots) :
    seek (alive F Z) s m t g h slots as (tally bs Row.x) (tally bs Row.y) = true := by
  induction ok generalizing as with
  | nil =>
    rw [List.append_nil] at eq
    subst as
    exact w.finish_pass rank u e d
  | @cons r ys bs slots a ok ih =>
    have f : ∀ j ∈ as, follow (alive F Z) m t g h j r = true := by
      have c := so
      rw [eq,List.pairwise_append] at c
      exact fun _ hj => c.2.2 _ hj r List.mem_cons_self
    have q := u.available (w.linked e d) (fun _ => rfl) eq ok
    have next : rs = (as ++ [r]) ++ bs := by rw [List.append_assoc]; exact eq
    rw [seek,tally_cons,tally_cons,List.any_eq_true]
    refine ⟨r,a,?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_cancel_left]
    exact ⟨⟨⟨⟨⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩,in_window ok Row.x⟩,
      List.all_eq_true.mpr f⟩,q⟩,ih next⟩

def trySlots (n s K p g h x y : ℕ) (slots : List (List Row)) :=
  slots.all (fun v => decide (0 < v.length)) && feasible slots x y &&
  seek n s K p g h slots [] x y

lemma Board.cover_rows (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s)
    {rs : List Row} (u : Shows Z (entry F C X Y Z) rs)
    (e : K ≤ m) (d : p ≤ t) (so : rs.Pairwise fun i j => i.code ≤ j.code)
    {slots : List (List Row)} (ok : picks rs slots) :
    trySlots (alive F Z) s m t g h (17+g-b) (17+h-b) slots = true := by
  have x : 17+g-b = tally rs Row.x := by
    rw [u.total,← w.left.width,Nat.add_sub_cancel_left]
  have y : 17+h-b = tally rs Row.y := by
    rw [u.total,← w.right.width,Nat.add_sub_cancel_left]
  have order : rs.Pairwise (fun i j => follow (alive F Z) m t g h i j = true) := by
    have a : rs.Pairwise (fun i j => cohabit (alive F Z) m t g h i j = true) :=
      u.paired fun _ hi _ hj => w.share e d hi hj
    simpa only [follow,Bool.and_eq_true,decide_eq_true_eq] using so.and a
  rw [trySlots,x,y,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨?_,attainable ok⟩,w.recover rank u e d order rfl ok⟩
  clear x y order so u
  induction ok with
  | nil => rfl
  | @cons r ys bs slots a _ ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨List.length_pos_of_mem a,ih⟩

def solveNames (s : ℕ) (ns : List ℕ) :=
  let ls := ns.map unpack
  let b := tally ls Base.l / 2
  let n := copies ls (fun j => decide (0 < j.l))
  let e := tally ns (fun i => 9-i%10)
  let K := upperK b e
  let p := upperP b e
  let G := 20 - tally ls Base.a - e
  (List.range 9).any fun g =>
    let h := G-g
    decide (g ≤ G) && decide (h ≤ g) && decide (g+3 ≤ K) && decide (17+g ≤ b+6*s) &&
    trySlots n s K p g h (17+g-b) (17+h-b) (ns.map (narrow s K p g h))

lemma Board.name_data (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    unpack (entry F C X Y Z i).serial = stamp F C Z i ∧
    (entry F C X Y Z i).serial % 10 = F.degree i := by
  have e := (w.deg i).2
  have y := w.limit hi
  have z : hits F i C ≤ 3 := (hits_le _ _ _).trans w.nc.le
  rw [Row.serial,w.d_row hi]
  change unpack (((5-hits F i Z)*4+hits F i C)*10+F.degree i) = stamp F C Z i ∧ _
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
  have j : 20-mass F Z C-deficit F Z = g+h := by omega
  change solveNames s ns = true
  unfold ls at sb z a
  simp only [solveNames,sb,z,se,a,j,List.any_eq_true]
  refine ⟨g,List.mem_range.mpr (by omega),?_⟩
  simp only [Nat.add_sub_cancel_left,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨Nat.le_add_right _ _,order⟩,w.left.base.trans le⟩,(w.capacity rank).2⟩,
    w.cover_rows rank u le lt so ?_⟩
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
    have d : y.x ≤ 6 := by
      obtain ⟨i,hi,rfl⟩ := v.mem.mp hy
      exact (Nat.le_add_right _ _).trans (w.row i hi).2
    unfold Row.code at e
    omega
  have qt : (sortIds ids).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have pr : (sortIds ids).Perm (rs.map Row.serial) :=
    (List.perm_insertionSort _ _).trans (u.trans (v.record Row.serial).symm)
  rw [pr.eq_of_pairwise' qt ps]
  exact w.by_name rank v so order

/- The six-vertex encoding is adapted from #385956. A set of vertices
   is a six-bit mask, with vertex zero in the low bit. -/
namespace Six

def bit (m i : ℕ) : ℕ := (m >>> i) &&& 1

def pop (m : ℕ) := bit m 0 + bit m 1 + bit m 2 + bit m 3 + bit m 4 + bit m 5

def dot (m : ℕ) (u : ℕ → ℕ) : ℕ :=
  bit m 0 * u 0 + bit m 1 * u 1 + bit m 2 * u 2 +
  bit m 3 * u 3 + bit m 4 * u 4 + bit m 5 * u 5

def triplet (w i : ℕ) := (w >>> (3*i)) &&& 7

def sixOr (u : ℕ → ℕ) : ℕ :=
  u 0 ||| u 1 ||| u 2 ||| u 3 ||| u 4 ||| u 5

structure Diagram where
  word : ℕ
  alpha : ℕ
  tag : ℕ
  edges : ℕ

def Diagram.row (G : Diagram) (i : ℕ) := (G.word >>> (6*i)) &&& 63

def Diagram.around (G : Diagram) (s : ℕ) : ℕ :=
  sixOr fun i => bit s i * G.row i

def Diagram.free (G : Diagram) (s : ℕ) : Bool := (G.around s &&& s) == 0

def Diagram.sets (G : Diagram) : List ℕ := (List.range 64).filter G.free

def Diagram.far (G : Diagram) (s : ℕ) := 63 - (s ||| G.around s)

def Diagram.weight (G : Diagram) (s : ℕ) := dot s (fun i => pop (G.row i))

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram}

lemma bit_one (m i : ℕ) : bit m i = 1 ↔ m.testBit i = true := by
  rw [bit,Nat.and_one_is_mod,Nat.mod_two_eq_one_iff_testBit_zero,
    Nat.testBit_shiftRight,add_zero]

lemma bit_low (m i : ℕ) : bit m i ≤ 1 := Nat.and_le_right

lemma maskOr (ha : a < 64) (hb : b < 64) : a ||| b < 64 :=
  Nat.or_lt_two_pow (n := 6) ha hb

lemma maskAnd (ha : a < 64) (b : ℕ) : a &&& b < 64 :=
  lt_of_le_of_lt Nat.and_le_left ha

lemma off_bit (ha : a < 64) (j : Fin 6) :
    bit (63-a) j.val = 1 ↔ bit a j.val ≠ 1 := by
  have t := Nat.testBit_two_pow_sub_succ (n := 6) ha j.val
  have z : 2^6 - (a+1) = 63-a := by omega
  rw [z] at t
  simp [bit_one,t,j.isLt]

lemma bits_eq (ha : a < 64) (hb : b < 64)
    (h : ∀ i : Fin 6, bit a i.val = 1 ↔ bit b i.val = 1) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · have s := h ⟨i,hi⟩
    rw [bit_one,bit_one] at s
    exact Bool.eq_iff_iff.mpr s
  have t : 64 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha t),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb t)]

def sel (f : Fin 6 → Fin 23) (a : ℕ) : Finset (Fin 23) :=
  (univ.filter fun i : Fin 6 => bit a i.val = 1).image f

structure Label (f : Fin 6 → Fin 23) (V : Finset (Fin 23)) : Prop where
  inj : Function.Injective f
  onto : univ.image f = V

lemma Label.mem (l : Label f V) (i : Fin 6) : f i ∈ V := by
  rw [← l.onto]; exact mem_image_of_mem f (mem_univ i)

lemma Label.each (l : Label f V) (hx : x ∈ V) : ∃ i, f i = x := by
  rw [← l.onto] at hx
  simpa using mem_image.mp hx

lemma Label.atBit (l : Label f V) (a : ℕ) (i : Fin 6) :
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

lemma Label.cover (l : Label f V) (sub : T ⊆ V) : ∃ a < 64, sel f a = T := by
  let z := fun a : Fin 64 => sel f a.val
  have inj : Function.Injective z := by
    intro i j h
    apply Fin.ext
    apply bits_eq i.isLt j.isLt
    intro k
    rw [← l.atBit,← l.atBit,show sel f i.val = sel f j.val from h]
  have size : V.card = 6 := by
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

lemma Label.full (l : Label f V) : sel f 63 = V := by
  apply l.equal (l.sub _) (Subset.refl _)
  intro i
  have : ∀ j : Fin 6, bit 63 j.val = 1 := by decide +kernel
  simp [l.atBit,this,l.mem]

lemma Label.uni (l : Label f V) (a b : ℕ) : sel f (a ||| b) = sel f a ∪ sel f b := by
  apply l.equal (l.sub _) (union_subset (l.sub _) (l.sub _))
  intro i
  simp only [mem_union,l.atBit,bit_one,Nat.testBit_or,Bool.or_eq_true]

lemma Label.inter (l : Label f V) (a b : ℕ) : sel f (a &&& b) = sel f a ∩ sel f b := by
  apply l.equal (l.sub _) (Subset.trans inter_subset_left (l.sub a))
  intro i
  simp only [mem_inter,l.atBit,bit_one,Nat.testBit_and,Bool.and_eq_true]

lemma Label.comp (l : Label f V) (ha : a < 64) : sel f (63-a) = V \ sel f a := by
  apply l.equal (l.sub _) sdiff_subset
  intro i
  simp [l.atBit,l.mem,off_bit ha]

lemma Label.diff (l : Label f V) (a : ℕ) (hb : b < 64) :
    sel f (a &&& (63-b)) = sel f a \ sel f b := by
  apply l.equal (l.sub _) (Subset.trans sdiff_subset (l.sub a))
  intro i
  rw [l.inter]
  simp [l.atBit,off_bit hb]

lemma Label.isZero (l : Label f V) (ha : a < 64) :
    a = 0 ↔ sel f a = ∅ := by
  constructor
  · rintro rfl; exact l.empty
  intro h
  apply bits_eq ha (by decide : 0 < 64)
  intro i
  rw [← l.atBit,← l.atBit,h,l.empty]

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram}

lemma dot_sum (a : ℕ) (w : ℕ → ℕ) :
    dot a w = ∑ i : Fin 6, bit a i.val * w i.val := by
  rw [show (univ : Finset (Fin 6)) = {0,1,2,3,4,5} by decide +kernel]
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

lemma sixOr_bit (z : ℕ → ℕ) (i : ℕ) :
    bit (sixOr z) i = 1 ↔ ∃ j : Fin 6, bit (z j.val) i = 1 := by
  rw [bit_one]
  simp only [sixOr,Nat.testBit_or,Bool.or_eq_true,bit_one]
  simp [Fin.exists_fin_succ,or_assoc]

lemma Diagram.row_lt (G : Diagram) (i : ℕ) : G.row i < 64 :=
  lt_of_le_of_lt Nat.and_le_right (by decide : 63 < 64)

lemma Diagram.around_lt (G : Diagram) (s : ℕ) : G.around s < 64 := by
  have h (i : ℕ) : bit s i * G.row i < 64 := by
    apply lt_of_le_of_lt _ (G.row_lt i)
    simpa only [one_mul] using Nat.mul_le_mul_right (G.row i) (bit_low s i)
  exact maskOr (maskOr (maskOr (maskOr (maskOr (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)

structure Draw (F : SimpleGraph (Fin 23)) (f : Fin 6 → Fin 23) (V : Finset (Fin 23))
    (G : Diagram) : Prop extends Label f V where
  adj : ∀ i j, F.Adj (f i) (f j) ↔ bit (G.row i.val) j.val = 1

lemma Draw.nb (l : Draw F f V G) (i : Fin 6) :
    sel f (G.row i.val) = traceOn F (f i) V := by
  apply l.equal (l.sub _) inter_subset_right
  intro j
  simp only [l.atBit, mem_trace,l.mem,and_true,l.adj]

lemma Draw.rel (l : Draw F f V G) (i : Fin 6) (a : ℕ) :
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
    rw [l.atBit,Diagram.around,sixOr_bit,and_iff_right hx]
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

lemma Draw.far (l : Draw F f V G) (ha : a < 64) :
    x ∈ sel f (G.far a) ↔ x ∈ V ∧ x ∉ sel f a ∧ hits F x (sel f a) = 0 := by
  rw [Diagram.far,l.comp (maskOr ha (G.around_lt a)),l.uni,mem_sdiff,mem_union,
    l.near,zero_iff]
  push Not
  tauto

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram}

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

def ix (i : ℕ) : Fin 6 := ⟨i%6,Nat.mod_lt _ (by decide)⟩

lemma ix_val (i : Fin 6) : ix i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

def perm (r : ℕ) (i : Fin 6) : Fin 6 := ix (triplet r i.val)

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

def first (i : ℕ) : Fin 6 := ix (triplet 5664467475309 i)
def nextEnd (i : ℕ) : Fin 6 := ix (triplet 70064374428 i)

def place (i j : Fin 6) := 14 - (max i.val j.val * (max i.val j.val-1)/2 + min i.val j.val)

lemma positions : ∀ i j : Fin 6, i ≠ j → place i j < 15 ∧
    ((first (place i j) = i ∧ nextEnd (place i j) = j) ∨
     (first (place i j) = j ∧ nextEnd (place i j) = i)) := by decide +kernel

def atEdge (w : ℕ) (i j : Fin 6) : ℕ :=
  if i = j then 0 else bit w (place i j)

def hasEdge (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (f : Fin 6 → Fin 23)
    (i j : Fin 6) := if F.Adj (f i) (f j) then 1 else 0

def tagF (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (f : Fin 6 → Fin 23) :=
  pack 2 (fun n => hasEdge F f (first n) (nextEnd n)) 15

lemma tagF_lt (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (f : Fin 6 → Fin 23) :
    tagF F f < 32768 :=
  pack_lt (n := 15) (b := 2) _ (by intro i hi; unfold hasEdge; split <;> decide)

lemma atEdge_eq (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (f : Fin 6 → Fin 23)
    (i j : Fin 6) : atEdge (tagF F f) i j = hasEdge F f i j := by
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

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram}

structure Ranked (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (V : Finset (Fin 23))
    (f : Fin 6 → Fin 23) : Prop extends Label f V where
  lead : ∀ t, Label t V → tagF F t ≤ tagF F f

lemma ranking (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (sz : V.card = 6) :
    ∃ f, Ranked F V f := by
  let f := V.orderEmbOfFin sz
  have lab0 : Label f V := by
    refine ⟨f.injective,eq_of_subset_of_card_le ?_ ?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact V.orderEmbOfFin_mem sz i
    rw [card_image_of_injective _ f.injective,card_univ,Fintype.card_fin,sz]
  let all := (univ : Finset (Fin 6 → Fin 23)).filter fun t => Label t V
  have lab (t : Fin 6 → Fin 23) : t ∈ all ↔ Label t V := by simp [all]
  obtain ⟨w,hw,maxw⟩ := exists_max_image all (tagF F) ⟨f,(lab f).mpr lab0⟩
  exact ⟨w,(lab w).mp hw,fun _ h => maxw _ ((lab _).mpr h)⟩

def mappedTag (n r : ℕ) :=
  pack 2 (fun k => atEdge n (perm r (first k)) (perm r (nextEnd k))) 15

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

def Minor (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (f : Fin 6 → Fin 23)
    (n : ℕ) := ∀ i j, atEdge n i j ≤ hasEdge F f i j

lemma minor_interval (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (f : Fin 6 → Fin 23)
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

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram}

def tri (n r : ℕ) : Bool :=
  let i := perm r 0
  let j := perm r 1
  let k := perm r 2
  atEdge n i j == 1 && atEdge n i k == 1 && atEdge n j k == 1

lemma Minor.adj (h : Minor F f a) {i j : Fin 6} (e : atEdge a i j = 1) :
    F.Adj (f i) (f j) := by
  have t := h i j
  by_contra no
  simp [hasEdge,no,e] at t

lemma Minor.noTri (h : Minor F f a) (tf : F.CliqueFree 3) (y : tri a b = true) : False := by
  simp only [tri,Bool.and_eq_true,beq_iff_eq] at y
  exact common_free tf (h.adj y.1.1) (h.adj y.1.2) (h.adj y.2)

/- Cover the full interval [0,2^15) by aligned binary intervals.
   The possible reasons for stopping at an interval are a surviving
   singleton, a triangle, or a better labelling. -/
def stopAt (tags : List ℕ) (lo span op r : ℕ) : Bool :=
  if op = 0 then span == 1 && tags.contains lo
  else if op = 1 then tri lo r
  else goodPerm r && lo + span ≤ mappedTag lo r

def atlas (tags : List ℕ) (lo : ℕ) : List ℕ → Bool
  | [] => 32768 ≤ lo
  | code :: more =>
    let span := 2 ^ (code &&& 15)
    lo % span == 0 && stopAt tags lo span ((code >>> 4) &&& 3) (code >>> 6) &&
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
    by_cases h : tagF F f < a + 2^(code &&& 15)
    · exact l.stop tf tags _ _ _ _ valid.1.1 valid.1.2 low h
    exact ih valid.2 (le_of_not_gt h)

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram}

def Diagram.valid (G : Diagram) : Bool :=
  G.weight 63 == 2*G.edges &&
  decide (∀ i j : Fin 6, atEdge G.tag i j = bit (G.row i.val) j.val) &&
  G.sets.all fun u => decide (pop u ≤ G.alpha)

def Diagram.tops (G : Diagram) := G.sets.filter fun u => G.far u == 0

lemma Diagram.drawing (good : G.valid = true) (lab : Label f V)
    (tag : tagF F f = G.tag) : Draw F f V G := by
  rw [Diagram.valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at good
  refine ⟨lab,fun i j => ?_⟩
  rw [← good.1.2 i j,← tag,atEdge_eq]
  simp [hasEdge]

lemma Draw.weight (l : Draw F f V G) : G.weight 63 = mass F V V := by
  rw [Diagram.weight,l.sum 63 (fun x => hits F x V) _ (by intro i;rw [l.count,l.nb]),l.full]

lemma Draw.edge_count (l : Draw F f Z G) (w : Board F C X Y Z b p K g h) (good : G.valid = true) :
    G.edges = b := by
  rw [Diagram.valid,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,l.weight,w.inside] at good
  omega

omit [DecidableRel F.Adj] in
lemma Draw.member (l : Draw F f V G) (ha : a < 64) (hf : indep F (sel f a)) :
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
  have sm : G.far a < 64 := by unfold Diagram.far; omega
  rw [beq_iff_eq,l.isZero sm,eq_empty_iff_forall_notMem]
  intro j hj
  obtain ⟨m,ne,d⟩ := (l.far ha).mp hj
  rw [e] at ne d
  obtain ⟨x,hx,t,r⟩ := (w.column i hi).2 j m fun q => ne (mem_trace.mpr ⟨q.symm,m⟩)
  exact (zero_iff F j _).mp d x (mem_trace.mpr ⟨r,hx⟩) t

end Six

namespace Six

def forms := [0,16384,16896,16897,24576,24608,24610,25600,25601,
    25664,25666,25667,25696,26112,26113,26624,26625,26752,
    26753,26756,26757,26760,26816,26817,26818,26819,26824,
    26826,26848,26856,26860,26862,26880,26888,26892,26894,
    26895,26896]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma examined : atlas forms 0
   [0,11412016,9806385,9806386,9806387,9806388,11612725,11412022,11412023,
    11412024,11637817,11612730,11612731,11640956,11637821,0,11412016,9806385,
    9806386,9806387,9806388,11612725,11412022,11412023,11412024,0,0,
    9806385,9806386,9806387,9806388,11612725,11568822,11412023,11412024,11612730,
    11612731,11640956,0,11412016,9806385,9806386,9806387,9806388,0,
    11412016,0,14672,9806386,9806387,9806388,11412022,11412023,11412024,
    11637817,0,0,9806385,9806386,9806387,9806388,11612277,0,
    11408432,0,0,11408434,9806387,9806388,0,11408432,11612273,
    11408434,9806387,9806388,11612279,11412024,0,0,9806385,9806386,
    9806387,9806388,11568821,11637814,11612279,11412024,0,0,9806385,
    9806386,9806387,9806388,11612725,11637814,0,0,11612721,0,
    0,9802801,0,6480,9806385,9806386,9806388,11612725,0,
    0,0,0,11637810,0,6480,0,6480,6996082,
    9806388,0,10593072,11612721,11637810,0,6480,11612721,0,
    6480,0,6480,9806388,0,11412016,11612721,11637810,0,
    11412016,11612721,0,11412016,0,0,0,2384,1873,
    1362,851,1813,1302,791,1241,730,668] = true := by decide +kernel

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram}

structure Trio where
  x : ℕ
  y : ℕ
  z : ℕ

def trios (G : Diagram) :=
  G.tops.flatMap fun i => G.tops.flatMap fun j =>
    if i ≤ j then (G.tops.filter fun k => decide (j ≤ k)).map (fun k => Trio.mk i j k)
    else []

def Tracks (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (f : Fin 6 → Fin 23)
    (C Z : Finset (Fin 23)) (T : Trio) :=
  ∀ r : Finset (Fin 23) → ℕ, r (sel f T.x) + r (sel f T.y) + r (sel f T.z) =
    ∑ i ∈ C, r (traceOn F i Z)

lemma initialTrio {u : List ℕ} (a : u.length = 3) : ∃ i j k, u = [i,j,k] := by
  match u with
  | [] => contradiction
  | [_] => simp at a
  | [_,_] => simp at a
  | [i,j,k] => exact ⟨i,j,k,rfl⟩
  | _::_::_::_::_ => simp at a

lemma Draw.find_trio (l : Draw F f Z G) (w : Board F C X Y Z b p K g h) :
    ∃ t ∈ trios G, Tracks F f C Z t := by
  choose! m hm hb using fun i hi => l.top w (i := i) hi
  let ns := C.toList.map m
  let q (i j : ℕ) := decide (i ≤ j)
  have su : Shows C m (ns.mergeSort q) := List.mergeSort_perm ns q
  have so : (ns.mergeSort q).Pairwise (· ≤ ·) := by
    have a : ∀ i j k : ℕ, q i j = true → q j k = true → q i k = true := by
      simp only [q,decide_eq_true_eq]; exact fun _ _ _ a b => a.trans b
    have b : ∀ i j : ℕ, (q i j || q j i) = true := by
      simp only [q,Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => le_total _ _
    simpa only [q,decide_eq_true_eq] using List.pairwise_mergeSort a b ns
  obtain ⟨i,j,k,r⟩ := initialTrio (su.size.trans w.nc)
  rw [r] at su so
  have mem : ∀ a ∈ [i,j,k], a ∈ G.tops := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := su.mem.mp ha
    exact hm v hv
  obtain ⟨mi,mj,mk⟩ : i ∈ G.tops ∧ j ∈ G.tops ∧ k ∈ G.tops :=
    ⟨mem i (by simp),mem j (by simp),mem k (by simp)⟩
  rw [List.pairwise_cons,List.pairwise_cons] at so
  have ij := so.1 j (by simp)
  have jk := so.2.1 k (by simp)
  refine ⟨⟨i,j,k⟩,List.mem_flatMap.mpr ⟨i,mi,List.mem_flatMap.mpr ⟨j,mj,?_⟩⟩,?_⟩
  · rw [if_pos ij]
    exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨mk,decide_eq_true jk⟩,rfl⟩
  intro v
  have e := su.total fun a => v (sel f a)
  simp only [tally_cons,tally_nil,add_zero,← add_assoc] at e
  exact e.trans (sum_congr rfl fun x hx => congrArg v (hb x hx))

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {D₀ : Trio}

def Trio.weight (D : Trio) := pop D.x + pop D.y + pop D.z
def Trio.atRow (D : Trio) (i : ℕ) := bit D.x i + bit D.y i + bit D.z i
def Trio.base (D : Trio) (G : Diagram) (i : ℕ) : Base := ⟨pop (G.row i),D.atRow i⟩
def impact (j u : ℕ) := 2 * pop (j &&& u) - pop j
def Trio.credit (D : Trio) (u : ℕ) := impact D.x u + impact D.y u + impact D.z u

lemma Tracks.weight (q : Tracks F f C Z D₀) (l : Draw F f Z G) :
    D₀.weight = mass F Z C := by
  rw [Trio.weight,l.count,l.count,l.count,q card,sym_mass F Z C]

lemma Tracks.atRow (q : Tracks F f C Z D₀) (l : Draw F f Z G) (i : Fin 6) :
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
  rw [Trio.atRow,← t,← t,← t,q v]
  have e : (∑ x ∈ C, v (traceOn F x Z)) =
      ∑ x ∈ C, if F.Adj (f i) x then 1 else 0 := by
    refine sum_congr rfl fun x _ => ?_
    simp only [v,mem_trace,l.mem,and_true,F.adj_comm x (f i)]
  rw [e,sum_top]
  apply congrArg card
  ext x
  simp [and_comm]

lemma Tracks.base (q : Tracks F f C Z D₀) (l : Draw F f Z G) (i : Fin 6) :
    D₀.base G i.val = stamp F C Z (f i) := by
  rw [Trio.base,l.count,l.nb,q.atRow l]

lemma Tracks.credit (q : Tracks F f C Z D₀) (l : Draw F f Z G) (u : ℕ) :
    D₀.credit u = ∑ x ∈ C, (2 * hits F x (sel f u) - hits F x Z) := by
  let v (S : Finset (Fin 23)) := 2 * (S ∩ sel f u).card - S.card
  have t (j : ℕ) : impact j u = v (sel f j) := by
    rw [impact,l.count,l.count,l.inter]
  rw [Trio.credit,t,t,t,q v]
  apply sum_congr rfl
  intro x _
  have sub := l.sub u
  unfold v traceOn
  rw [inter_assoc,show Z ∩ sel f u = sel f u from inf_eq_right.mpr sub]

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {D₀ : Trio}

def Trio.demand (D : Trio) (G : Diagram) (u : ℕ) :=
  2 * (G.weight u + D.credit u - dot u D.atRow)

def Trio.required (D : Trio) (G : Diagram) :=
  largest G.sets (D.demand G)

def Trio.minimum (D : Trio) (G : Diagram) := dot 63 fun i => lowest (D.base G i)

def Trio.ceiling (D : Trio) (G : Diagram) :=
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
  rw [Trio.demand,a,z,q.credit l]
  change 2 * (mass F I Z + (∑ j ∈ C, (2 * hits F j I - hits F j Z)) - mass F I C) ≤ g+h
  omega

lemma Tracks.required (q : Tracks F f C Z D₀) (l : Draw F f Z G)
    (w : Board F C X Y Z b p K g h) :
    D₀.required G ≤ g+h := largest_top fun _ hu => q.demand l w hu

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
  change decide (3 ≤ hits F i Z + hits F i C ∧ hits F i Z ≤ hits F i C + 3) = true
  rw [decide_eq_true_eq]
  omega

lemma Tracks.minimum (q : Tracks F f C Z D₀) (l : Draw F f Z G)
    (w : Board F C X Y Z b p K g h) :
    6 + D₀.minimum G ≤ deficit F Z + D₀.ceiling G := by
  have point (i) (hi : i ∈ Z) : (9 - F.degree i) + (if F.degree i = 9 then 1 else 0) =
      1 + (8 - F.degree i) := by
    have := w.deg i
    split <;> omega
  have e := sum_congr (s₁ := Z) rfl point
  rw [sum_add_distrib,sum_top,sum_add_distrib,sum_const,smul_eq_mul,w.nz] at e
  change deficit F Z + _ = 6 * 1 + loss F Z at e
  have d := q.ceiling l w
  have t : D₀.minimum G ≤ loss F Z := by
    rw [Trio.minimum,l.sum 63 (fun j => lowest (stamp F C Z j)) _ (by intro i;rw [q.base l]),l.full]
    apply sum_le_sum
    intro i hi
    have := w.row i hi
    change 2 - (hits F i Z + hits F i C) ≤ 8 - F.degree i
    omega
  omega

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {D₀ : Trio}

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
  ⟨s,upperP b e,k,j,min j (min (k-3) (b+6*s-17))⟩

def tollAt (s x y : ℕ) := x*(1+y-s)

def Limits.keep (v : Limits) (r : Row) :=
  decide (r.d = 9 → r.zdeg + max r.x r.y ≤ 6) &&
  decide (r.px ≤ v.top) && decide (2*r.py ≤ v.total) && decide (r.px+r.py ≤ v.total) &&
  decide (r.x*r.y ≤ v.p) && decide (2*r.tx ≤ v.k) && decide (2*r.ty ≤ v.k) &&
  decide (tollAt v.s r.x r.y + (v.total+1)/2 + 3 ≤ v.k) &&
  decide (tollAt v.s r.y r.x + v.total + 3 ≤ v.k + v.top) &&
  decide (tollAt v.s r.x r.y + tollAt v.s r.y r.x + v.total + 6 ≤ 2*v.k)

def Limits.level (v : Limits) (r : Base) (t : ℕ) : List Row :=
  let m := 9 - (t + r.l + r.a)
  if t+r.l+r.a ≤ 9 ∧ m ≤ 6 then
    ((List.range (m+1)).map fun x => Row.mk r x (m-x)).filter v.keep
  else []

lemma exposure (w : Board F C X Y Z b p K g h) (rank : rankBound F Z s) (i : Fin 23) :
    tollAt s (hits F i X) (hits F i Y) + g + 3 ≤ K := by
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
    have := exposure w rank i
    have := exposure w.rev rank i
    have eq : v.s = s := rfl
    simp only [eq]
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

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {D₀ : Trio}

structure Cell where
  point : ℕ
  charge : ℕ
  number : ℕ
  values : List Row

def node (G : Diagram) (D : Trio) (v : Limits) (i t : ℕ) : Cell :=
  let r := D.base G i
  ⟨i,t,r.serial*10+(9-t),v.level r t⟩

def domain (G : Diagram) (D : Trio) (v : Limits) (e i : ℕ) :=
  ((List.range (min 6 e + 1)).map (node G D v i)).filter fun r => decide (0 < r.values.length)

def compatible (G : Diagram) (v : Limits) (a b : Cell) :=
  (bit (G.row a.point) b.point == 0) ||
  a.values.any fun x => b.values.any (joins 6 v.k v.p x)

def minFee (ls : List Cell) := (ls.map Cell.charge).foldr min 10
abbrev inSlots (xs : List Cell) (slots : List (List Cell)) :=
  List.Forall₂ (fun x ys => x ∈ ys) xs slots

lemma minFee_le {c : Cell} {ls : List Cell} (mem : c ∈ ls) :
    minFee ls ≤ c.charge := by
  induction ls with
  | nil => simp at mem
  | cons y ls ih =>
    change min y.charge (minFee ls) ≤ _
    rcases List.mem_cons.mp mem with e|m
    · exact e.symm ▸ min_le_left _ _
    exact (min_le_right _ _).trans (ih m)

lemma fees_le {xs : List Cell} {slots : List (List Cell)} (u : inSlots xs slots) :
    tally slots minFee ≤ tally xs Cell.charge := by
  induction u with
  | nil => exact le_rfl
  | cons a _ ih => rw [tally_cons,tally_cons]; exact Nat.add_le_add (minFee_le a) ih

lemma allowed {xs : List Cell} {slots : List (List Cell)} (u : inSlots xs slots)
    {t : Cell → Bool} (k : ∀ j ∈ xs, t j = true) :
    inSlots xs (slots.map fun ys => ys.filter t) := by
  induction u with
  | nil => exact List.Forall₂.nil
  | cons a _ ih =>
    exact List.Forall₂.cons (List.mem_filter.mpr ⟨a,k _ List.mem_cons_self⟩)
      (ih fun _ m => k _ (List.mem_cons_of_mem _ m))

def inspect (G : Diagram) (v : Limits) (book : List (List ℕ)) :
    ℕ → List (List Cell) → List ℕ → ℕ → Bool
  | 0, _, known, e => decide (e ≠ 0) || book.contains (sortIds known)
  | _+1, [], _, _ => false
  | n+1, ys :: more, known, e =>
    ys.all fun c =>
      if c.charge ≤ e then
        let now := more.map fun zs => zs.filter (compatible G v c)
        decide (e-c.charge < tally now minFee) ||
          inspect G v book n now (known ++ [c.number]) (e-c.charge)
      else true

lemma inspected {xs : List Cell} {slots : List (List Cell)} {v : Limits}
    {book : List (List ℕ)} {known : List ℕ}
    (u : inSlots xs slots) (edges : ∀ c ∈ xs, ∀ d ∈ xs, compatible G v c d = true)
    (cert : inspect G v book xs.length slots known (tally xs Cell.charge) = true) :
    sortIds (known ++ xs.map Cell.number) ∈ book := by
  induction xs generalizing slots known with
  | nil =>
    cases u
    simp only [List.map_nil,List.append_nil]
    simpa [inspect,tally_nil,List.contains_iff_mem] using cert
  | cons c xs ih =>
    cases u with
    | @cons _ ys _ slots a ok =>
      rw [List.length_cons,inspect,List.all_eq_true] at cert
      have d := cert c a
      have r := allowed ok (t := compatible G v c)
        (fun _ hm => edges c List.mem_cons_self _ (List.mem_cons_of_mem _ hm))
      rw [tally_cons,if_pos (Nat.le_add_right _ _)] at d
      simp only [Nat.add_sub_cancel_left,Bool.or_eq_true,decide_eq_true_eq] at d
      have next := d.resolve_left (not_lt.mpr (fees_le r))
      have ea : ∀ i ∈ xs, ∀ j ∈ xs, compatible G v i j = true :=
        fun i hi j hj => edges i (List.mem_cons_of_mem c hi) j (List.mem_cons_of_mem c hj)
      have d' := ih r ea next
      rw [List.append_assoc] at d'
      exact d'

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {D₀ : Trio}

def points : List (Fin 6) := [0,1,2,3,4,5]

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

lemma monojoin {x y : Row} (a : n ≤ 6) (test : joins n m t x y = true) :
    joins 6 m t x y = true := by
  simp only [joins,Bool.and_eq_true] at test ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d,l⟩,r⟩,u⟩,v⟩,x₁⟩,x₂⟩,x₃⟩,x₄⟩,x₅⟩,x₆⟩ := test
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,l⟩,r⟩,u⟩,v⟩,x₁⟩,x₂⟩,x₃⟩,x₄⟩,x₅⟩,x₆⟩
  simp only [nearEdge,stepEdge,Bool.and_eq_true,decide_eq_true_eq] at d ⊢
  exact ⟨⟨⟨d.1.1.1,d.1.1.2.trans a⟩,d.1.2⟩,d.2⟩

abbrev current (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (f : Fin 6 → Fin 23)
    (G : Diagram) (D : Trio) (v : Limits) (i : Fin 6) :=
  node G D v i.val (9 - F.degree (f i))

lemma current_mem (q : Tracks F f C Z D₀) (l : Draw F f Z G) (good : G.valid = true)
    (w : Board F C X Y Z b p K g h) (ord : h ≤ g) (i : Fin 6) :
    entry F C X Y Z (f i) ∈ (current F f G D₀ (forecast F Z b G.alpha g h) i).values := by
  unfold current node
  simp only [q.base l]
  exact level_mem w (l.rank good) ord (l.mem _)

lemma in_domain (q : Tracks F f C Z D₀) (l : Draw F f Z G) (good : G.valid = true)
    (w : Board F C X Y Z b p K g h) (ord : h ≤ g) (i : Fin 6) :
    current F f G D₀ (forecast F Z b G.alpha g h) i ∈
    domain G D₀ (forecast F Z b G.alpha g h) (deficit F Z) i.val := by
  have t : 9 - F.degree (f i) ≤ deficit F Z :=
    term_le_sum (f := fun j => 9 - F.degree j) (l.mem i)
  have := w.deg (f i)
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨9 - F.degree (f i),List.mem_range.mpr
    (by omega),rfl⟩,decide_eq_true (List.length_pos_of_mem (current_mem q l good w ord i))⟩

lemma paired_cells (q : Tracks F f C Z D₀) (l : Draw F f Z G) (good : G.valid = true)
    (w : Board F C X Y Z b p K g h) (ord : h ≤ g) (i j : Fin 6) :
    let v := forecast F Z b G.alpha g h
    compatible G v (current F f G D₀ v i) (current F f G D₀ v j) = true := by
  dsimp only
  rw [compatible,Bool.or_eq_true,beq_iff_eq]
  by_cases z : bit (G.row i.val) j.val = 0
  · exact Or.inl z
  have d : F.Adj (f i) (f j) := (l.adj i j).mpr (by have := bit_low (G.row i.val) j.val; omega)
  right
  have y : alive F Z ≤ 6 := (card_filter_le _ _).trans w.nz.le
  exact List.any_eq_true.mpr ⟨_,current_mem q l good w ord i,
    List.any_eq_true.mpr ⟨_,current_mem q l good w ord j,monojoin y
      (w.linked w.caps.1 w.caps.2.1 _ (l.mem i) _ (l.mem j) d)⟩⟩

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {D₀ : Trio}

def probe (G : Diagram) (D : Trio) (book : List (List ℕ)) (e : ℕ) :=
  let v := limits G.edges G.alpha (20-D.weight-e) e
  decide (D.weight+e > 20) || decide (v.total < D.required G) ||
  decide (2*v.top < v.total) || decide (e+D.ceiling G < 6+D.minimum G) ||
  inspect G v book 6 (points.map fun i => domain G D v e i.val) [] e

def checkBook (G : Diagram) (book : List (List ℕ)) :=
  G.valid && (trios G).all fun D => (List.range 10).all (probe G D book)

lemma cells_present (q : Tracks F f C Z D₀) (l : Draw F f Z G) (good : G.valid = true)
    (w : Board F C X Y Z b p K g h) (ord : h ≤ g) (ls : List (Fin 6)) :
    let v := forecast F Z b G.alpha g h
    inSlots (ls.map (current F f G D₀ v)) (ls.map fun i => domain G D₀ v (deficit F Z) i.val) := by
  induction ls with
  | nil => exact List.Forall₂.nil
  | cons i ls ih => exact List.Forall₂.cons (in_domain q l good w ord i) ih

lemma all_paid (l : Draw F f Z G) (D : Trio) (v : Limits) :
    tally (points.map (current F f G D v)) Cell.charge = deficit F Z := by
  have a := l.names.total fun j => 9 - F.degree j
  rw [tally,List.map_map] at a ⊢
  exact a

lemma cell_names (q : Tracks F f C Z D₀) (l : Draw F f Z G)
    (w : Board F C X Y Z b p K g h) (v : Limits) :
    Shows Z (fun i => (entry F C X Y Z i).serial)
      ((points.map (current F f G D₀ v)).map Cell.number) := by
  have e : ∀ i, (current F f G D₀ v i).number = (entry F C X Y Z (f i)).serial := by
    intro i
    change (D₀.base G i.val).serial * 10 + (9-(9-F.degree (f i))) = _
    rw [q.base l,Row.serial,w.d_row (l.mem i),Nat.sub_sub_self (w.deg (f i)).2]
  have a := l.names.record fun i => (entry F C X Y Z i).serial
  rw [List.map_map] at a ⊢
  unfold Shows at a ⊢
  rw [show (Cell.number ∘ current F f G D₀ v) = (fun i => (entry F C X Y Z (f i)).serial) from funext e]
  exact a

lemma inside_book (q : Tracks F f C Z D₀) (l : Draw F f Z G) (good : G.valid = true)
    (w : Board F C X Y Z b p K g h) (ord : h ≤ g) {book : List (List ℕ)}
    (z : probe G D₀ book (deficit F Z) = true) :
    ∃ ns ∈ book, solveNames G.alpha ns = true := by
  let v := forecast F Z b G.alpha g h
  let cs := points.map (current F f G D₀ v)
  have size : cs.length = 6 := by unfold cs;rw [List.length_map];rfl
  have paid : tally cs Cell.charge = deficit F Z := all_paid l _ _
  have ok := cells_present q l good w ord points
  have a := w.numbers
  have eq : 20-mass F Z C-deficit F Z = g+h := by omega
  have le : D₀.weight+deficit F Z ≤ 20 := by rw [q.weight l]; omega
  have big : v.total ≤ 2*v.top := by
    have := ordered w (l.rank good)
    change g+h ≤ 2*(forecast F Z b G.alpha g h).top
    omega
  have e : limits G.edges G.alpha (20-D₀.weight-deficit F Z) (deficit F Z) = v := by
    rw [q.weight l,eq,l.edge_count w good]
  have req : D₀.required G ≤ v.total := q.required l w
  simp only [probe,e,Bool.or_eq_true,decide_eq_true_eq,not_lt.mpr le,not_lt.mpr req,
    not_lt.mpr big,not_lt.mpr (q.minimum l w),false_or] at z
  have c : ∀ i ∈ cs, ∀ j ∈ cs, compatible G v i j = true := by
    intro i hi j hj
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hj
    exact paired_cells q l good w ord x y
  have yes : sortIds (cs.map Cell.number) ∈ book := by
    apply inspected (known := []) ok c
    change inspect G v book cs.length _ [] (tally cs Cell.charge) = true
    rw [size,paid]
    exact z
  exact ⟨_,yes,w.sorted_test (l.rank good) ord (cell_names q l w v)⟩

end Six

namespace Six

def shape0 : Diagram := ⟨0,6,0,0⟩

def book0 : List (List ℕ) :=
  [[237,239,239,239,239,239],
   [238,238,239,239,239,239],
   [238,239,239,239,239,239],
   [239,239,239,239,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover0 : checkBook shape0 book0 = true := by decide +kernel

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {D₀ : Trio}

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

lemma eliminate {book : List (List ℕ)} (a : checkBook G book = true)
    (b : closed G.alpha book = true) : eliminated G.tag := by
  intro F df C X Y Z edges p K g h w ord f lab tag
  rw [checkBook,Bool.and_eq_true,List.all_eq_true] at a
  have l := Diagram.drawing a.1 lab tag
  obtain ⟨D,m,q⟩ := l.find_trio w
  have z := List.all_eq_true.mp (a.2 D m) (deficit F Z)
    (List.mem_range.mpr (Nat.lt_succ_of_le w.caps.2.2.1))
  obtain ⟨ns,mem,t⟩ := inside_book q l a.1 w ord z
  have := List.all_eq_true.mp b ns mem
  simp [t] at this

end Six

namespace Six

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear0 : closed 6 book0 = true := by decide +kernel

lemma done0 : eliminated 0 := eliminate cover0 clear0

end Six

namespace Six

def shape16384 : Diagram := ⟨66,5,16384,1⟩

def book16384 : List (List ℕ) :=
  [[166,199,239,239,239,239],
   [167,198,239,239,239,239],
   [167,199,239,239,239,239],
   [174,189,239,239,239,239],
   [175,189,239,239,239,239],
   [176,187,239,239,239,239],
   [176,188,238,239,239,239],
   [176,188,239,239,239,239],
   [176,189,237,239,239,239],
   [176,189,238,238,239,239],
   [176,189,238,239,239,239],
   [176,189,239,239,239,239],
   [177,187,239,239,239,239],
   [177,188,238,239,239,239],
   [177,188,239,239,239,239],
   [177,189,238,239,239,239],
   [177,189,239,239,239,239],
   [178,185,239,239,239,239],
   [178,186,238,239,239,239],
   [178,186,239,239,239,239],
   [178,187,237,239,239,239],
   [178,187,238,238,239,239],
   [178,187,238,239,239,239],
   [178,187,239,239,239,239],
   [178,188,238,239,239,239],
   [178,188,239,239,239,239],
   [178,189,238,239,239,239],
   [178,189,239,239,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover16384 : checkBook shape16384 book16384 = true := by decide +kernel

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {D₀ : Trio}

def admissibleList (G : Diagram) (book : List (List ℕ)) (ds : List Trio) :=
  ds.all fun D => (List.range 10).all (probe G D book)

lemma partition_trios (G : Diagram) (book : List (List ℕ)) (ds : List Trio) (n : ℕ)
    (l : admissibleList G book (ds.take n) = true)
    (r : admissibleList G book (ds.drop n) = true) :
    admissibleList G book ds = true := by
  have a : admissibleList G book (ds.take n ++ ds.drop n) = true := by
    rw [admissibleList,List.all_append,Bool.and_eq_true]
    exact ⟨l,r⟩
  rwa [List.take_append_drop] at a

lemma partition_book (s : ℕ) (xs : List (List ℕ)) (n : ℕ)
    (l : closed s (xs.take n) = true)
    (r : closed s (xs.drop n) = true) :
    closed s xs = true := by
  have a := append_closed l r
  rwa [List.take_append_drop] at a

lemma whole (G : Diagram) (book : List (List ℕ)) (good : G.valid = true)
    (q : admissibleList G book (trios G) = true) :
    checkBook G book = true := by
  rw [checkBook,Bool.and_eq_true]
  exact ⟨good,q⟩

end Six

namespace Six

def book16384_0 : List (List ℕ) :=
  [[166,199,239,239,239,239],
   [167,198,239,239,239,239],
   [167,199,239,239,239,239],
   [174,189,239,239,239,239],
   [175,189,239,239,239,239],
   [176,187,239,239,239,239],
   [176,188,238,239,239,239],
   [176,188,239,239,239,239],
   [176,189,237,239,239,239],
   [176,189,238,238,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook16384_0 : closed 5 book16384_0 = true := by decide +kernel

def book16384_1 : List (List ℕ) :=
  [[176,189,238,239,239,239],
   [176,189,239,239,239,239],
   [177,187,239,239,239,239],
   [177,188,238,239,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook16384_1 : closed 5 book16384_1 = true := by decide +kernel

def book16384_2 : List (List ℕ) :=
  [[177,188,239,239,239,239],
   [177,189,238,239,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook16384_2 : closed 5 book16384_2 = true := by decide +kernel

def book16384_3 : List (List ℕ) :=
  [[177,189,239,239,239,239],
   [178,185,239,239,239,239],
   [178,186,238,239,239,239],
   [178,186,239,239,239,239],
   [178,187,237,239,239,239],
   [178,187,238,238,239,239],
   [178,187,238,239,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook16384_3 : closed 5 book16384_3 = true := by decide +kernel

def book16384_4 : List (List ℕ) :=
  [[178,187,239,239,239,239],
   [178,188,238,239,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook16384_4 : closed 5 book16384_4 = true := by decide +kernel

def book16384_5 : List (List ℕ) :=
  [[178,188,239,239,239,239],
   [178,189,238,239,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook16384_5 : closed 5 book16384_5 = true := by decide +kernel

def book16384_6 : List (List ℕ) :=
  [[178,189,239,239,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook16384_6 : closed 5 book16384_6 = true := by decide +kernel

lemma clear16384 : closed 5 book16384 = true := by exact (append_closed partbook16384_0 (append_closed partbook16384_1 (append_closed partbook16384_2 (append_closed partbook16384_3 (append_closed partbook16384_4 (append_closed partbook16384_5 partbook16384_6))))))

lemma done16384 : eliminated 16384 := eliminate cover16384 clear16384

end Six

namespace Six

def shape16896 : Diagram := ⟨1081410,4,16896,2⟩

def book16896 : List (List ℕ) :=
  [[166,177,188,199,239,239],
   [167,167,199,199,239,239],
   [167,178,188,199,239,239],
   [177,177,188,188,239,239],
   [178,178,188,188,239,239],
   [178,178,189,189,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok16896 : shape16896.valid = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16896_1 : admissibleList shape16896 book16896 ((trios shape16896).take 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16896_2 : admissibleList shape16896 book16896 (((trios shape16896).drop 3).take 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16896_3 : admissibleList shape16896 book16896 ((((trios shape16896).drop 3).drop 3).take 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16896_4 : admissibleList shape16896 book16896 (((((trios shape16896).drop 3).drop 3).drop 3).take 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16896_5 : admissibleList shape16896 book16896 ((((((trios shape16896).drop 3).drop 3).drop 3).drop 3).take 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16896_6 : admissibleList shape16896 book16896 (((((((trios shape16896).drop 3).drop 3).drop 3).drop 3).drop 3).take 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16896_7 : admissibleList shape16896 book16896 (((((((trios shape16896).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

lemma area16896_part6 : admissibleList shape16896 book16896 ((((((trios shape16896).drop 3).drop 3).drop 3).drop 3).drop 3) = true := by exact partition_trios shape16896 book16896 ((((((trios shape16896).drop 3).drop 3).drop 3).drop 3).drop 3) 3 area16896_6 area16896_7

lemma area16896_part5 : admissibleList shape16896 book16896 (((((trios shape16896).drop 3).drop 3).drop 3).drop 3) = true := by exact partition_trios shape16896 book16896 (((((trios shape16896).drop 3).drop 3).drop 3).drop 3) 3 area16896_5 area16896_part6

lemma area16896_part4 : admissibleList shape16896 book16896 ((((trios shape16896).drop 3).drop 3).drop 3) = true := by exact partition_trios shape16896 book16896 ((((trios shape16896).drop 3).drop 3).drop 3) 3 area16896_4 area16896_part5

lemma area16896_part3 : admissibleList shape16896 book16896 (((trios shape16896).drop 3).drop 3) = true := by exact partition_trios shape16896 book16896 (((trios shape16896).drop 3).drop 3) 3 area16896_3 area16896_part4

lemma area16896_part2 : admissibleList shape16896 book16896 ((trios shape16896).drop 3) = true := by exact partition_trios shape16896 book16896 ((trios shape16896).drop 3) 3 area16896_2 area16896_part3

lemma area16896_part1 : admissibleList shape16896 book16896 (trios shape16896) = true := by exact partition_trios shape16896 book16896 (trios shape16896) 3 area16896_1 area16896_part2

lemma cover16896 : checkBook shape16896 book16896 = true := by exact whole shape16896 book16896 ok16896 area16896_part1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear16896 : closed 4 book16896 = true := by decide +kernel

lemma done16896 : eliminated 16896 := eliminate cover16896 clear16896

end Six

namespace Six

def shape16897 : Diagram := ⟨17717821506,3,16897,3⟩

def book16897 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok16897 : shape16897.valid = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_1 : admissibleList shape16897 book16897 ((trios shape16897).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_2 : admissibleList shape16897 book16897 (((trios shape16897).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_3 : admissibleList shape16897 book16897 ((((trios shape16897).drop 7).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_4 : admissibleList shape16897 book16897 (((((trios shape16897).drop 7).drop 7).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_5 : admissibleList shape16897 book16897 ((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_6 : admissibleList shape16897 book16897 (((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_7 : admissibleList shape16897 book16897 ((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_8 : admissibleList shape16897 book16897 (((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_9 : admissibleList shape16897 book16897 ((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_10 : admissibleList shape16897 book16897 (((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_11 : admissibleList shape16897 book16897 ((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_12 : admissibleList shape16897 book16897 (((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_13 : admissibleList shape16897 book16897 ((((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_14 : admissibleList shape16897 book16897 (((((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_15 : admissibleList shape16897 book16897 ((((((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_16 : admissibleList shape16897 book16897 (((((((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_17 : admissibleList shape16897 book16897 ((((((((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area16897_18 : admissibleList shape16897 book16897 ((((((((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) = true := by decide +kernel

lemma area16897_part17 : admissibleList shape16897 book16897 (((((((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) = true := by exact partition_trios shape16897 book16897 (((((((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) 7 area16897_17 area16897_18

lemma area16897_part16 : admissibleList shape16897 book16897 ((((((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) = true := by exact partition_trios shape16897 book16897 ((((((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) 7 area16897_16 area16897_part17

lemma area16897_part15 : admissibleList shape16897 book16897 (((((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) = true := by exact partition_trios shape16897 book16897 (((((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) 7 area16897_15 area16897_part16

lemma area16897_part14 : admissibleList shape16897 book16897 ((((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) = true := by exact partition_trios shape16897 book16897 ((((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) 7 area16897_14 area16897_part15

lemma area16897_part13 : admissibleList shape16897 book16897 (((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) = true := by exact partition_trios shape16897 book16897 (((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) 7 area16897_13 area16897_part14

lemma area16897_part12 : admissibleList shape16897 book16897 ((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) = true := by exact partition_trios shape16897 book16897 ((((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) 7 area16897_12 area16897_part13

lemma area16897_part11 : admissibleList shape16897 book16897 (((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) = true := by exact partition_trios shape16897 book16897 (((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) 7 area16897_11 area16897_part12

lemma area16897_part10 : admissibleList shape16897 book16897 ((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) = true := by exact partition_trios shape16897 book16897 ((((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) 7 area16897_10 area16897_part11

lemma area16897_part9 : admissibleList shape16897 book16897 (((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) = true := by exact partition_trios shape16897 book16897 (((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) 7 area16897_9 area16897_part10

lemma area16897_part8 : admissibleList shape16897 book16897 ((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) = true := by exact partition_trios shape16897 book16897 ((((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) 7 area16897_8 area16897_part9

lemma area16897_part7 : admissibleList shape16897 book16897 (((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) = true := by exact partition_trios shape16897 book16897 (((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) 7 area16897_7 area16897_part8

lemma area16897_part6 : admissibleList shape16897 book16897 ((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7) = true := by exact partition_trios shape16897 book16897 ((((((trios shape16897).drop 7).drop 7).drop 7).drop 7).drop 7) 7 area16897_6 area16897_part7

lemma area16897_part5 : admissibleList shape16897 book16897 (((((trios shape16897).drop 7).drop 7).drop 7).drop 7) = true := by exact partition_trios shape16897 book16897 (((((trios shape16897).drop 7).drop 7).drop 7).drop 7) 7 area16897_5 area16897_part6

lemma area16897_part4 : admissibleList shape16897 book16897 ((((trios shape16897).drop 7).drop 7).drop 7) = true := by exact partition_trios shape16897 book16897 ((((trios shape16897).drop 7).drop 7).drop 7) 7 area16897_4 area16897_part5

lemma area16897_part3 : admissibleList shape16897 book16897 (((trios shape16897).drop 7).drop 7) = true := by exact partition_trios shape16897 book16897 (((trios shape16897).drop 7).drop 7) 7 area16897_3 area16897_part4

lemma area16897_part2 : admissibleList shape16897 book16897 ((trios shape16897).drop 7) = true := by exact partition_trios shape16897 book16897 ((trios shape16897).drop 7) 7 area16897_2 area16897_part3

lemma area16897_part1 : admissibleList shape16897 book16897 (trios shape16897) = true := by exact partition_trios shape16897 book16897 (trios shape16897) 7 area16897_1 area16897_part2

lemma cover16897 : checkBook shape16897 book16897 = true := by exact whole shape16897 book16897 ok16897 area16897_part1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear16897 : closed 3 book16897 = true := by decide +kernel

lemma done16897 : eliminated 16897 := eliminate cover16897 clear16897

end Six

namespace Six

def shape24576 : Diagram := ⟨4166,5,24576,2⟩

def book24576 : List (List ℕ) :=
  [[128,199,199,239,239,239],
   [135,189,189,239,239,239],
   [136,188,189,239,239,239],
   [136,189,189,238,239,239],
   [136,189,189,239,239,239],
   [137,187,189,239,239,239],
   [137,188,188,239,239,239],
   [137,188,189,238,239,239],
   [137,188,189,239,239,239],
   [137,189,189,237,239,239],
   [137,189,189,238,238,239],
   [137,189,189,238,239,239],
   [137,189,189,239,239,239],
   [138,187,188,239,239,239],
   [138,188,188,238,239,239],
   [138,188,188,239,239,239],
   [138,188,189,239,239,239],
   [138,189,189,238,239,239],
   [138,189,189,239,239,239],
   [139,187,187,239,239,239],
   [139,187,188,239,239,239],
   [139,188,188,238,239,239],
   [139,188,188,239,239,239],
   [146,177,178,239,239,239],
   [146,178,178,238,239,239],
   [146,178,178,239,239,239],
   [147,177,177,239,239,239],
   [147,177,178,239,239,239],
   [147,178,178,238,239,239],
   [147,178,178,239,239,239],
   [148,176,177,239,239,239],
   [148,176,178,239,239,239],
   [148,177,177,238,239,239],
   [148,177,177,239,239,239],
   [148,177,178,238,239,239],
   [148,177,178,239,239,239],
   [148,178,178,237,239,239],
   [148,178,178,238,238,239],
   [148,178,178,238,239,239],
   [148,178,178,239,239,239],
   [149,176,176,239,239,239],
   [149,176,177,239,239,239],
   [149,177,177,238,239,239],
   [149,177,177,239,239,239],
   [149,177,178,239,239,239],
   [149,178,178,238,239,239],
   [149,178,178,239,239,239],
   [159,167,167,239,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover24576 : checkBook shape24576 book24576 = true := by decide +kernel

def book24576_0 : List (List ℕ) :=
  [[128,199,199,239,239,239],
   [135,189,189,239,239,239],
   [136,188,189,239,239,239],
   [136,189,189,238,239,239],
   [136,189,189,239,239,239],
   [137,187,189,239,239,239],
   [137,188,188,239,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook24576_0 : closed 5 book24576_0 = true := by decide +kernel

def book24576_1 : List (List ℕ) :=
  [[137,188,189,238,239,239],
   [137,188,189,239,239,239],
   [137,189,189,237,239,239],
   [137,189,189,238,238,239],
   [137,189,189,238,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook24576_1 : closed 5 book24576_1 = true := by decide +kernel

def book24576_2 : List (List ℕ) :=
  [[137,189,189,239,239,239],
   [138,187,188,239,239,239],
   [138,188,188,238,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook24576_2 : closed 5 book24576_2 = true := by decide +kernel

def book24576_3 : List (List ℕ) :=
  [[138,188,188,239,239,239],
   [138,188,189,239,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook24576_3 : closed 5 book24576_3 = true := by decide +kernel

def book24576_4 : List (List ℕ) :=
  [[138,189,189,238,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook24576_4 : closed 5 book24576_4 = true := by decide +kernel

def book24576_5 : List (List ℕ) :=
  [[138,189,189,239,239,239],
   [139,187,187,239,239,239],
   [139,187,188,239,239,239],
   [139,188,188,238,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook24576_5 : closed 5 book24576_5 = true := by decide +kernel

def book24576_6 : List (List ℕ) :=
  [[139,188,188,239,239,239],
   [146,177,178,239,239,239],
   [146,178,178,238,239,239],
   [146,178,178,239,239,239],
   [147,177,177,239,239,239],
   [147,177,178,239,239,239],
   [147,178,178,238,239,239],
   [147,178,178,239,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook24576_6 : closed 5 book24576_6 = true := by decide +kernel

def book24576_7 : List (List ℕ) :=
  [[148,176,177,239,239,239],
   [148,176,178,239,239,239],
   [148,177,177,238,239,239],
   [148,177,177,239,239,239],
   [148,177,178,238,239,239],
   [148,177,178,239,239,239],
   [148,178,178,237,239,239],
   [148,178,178,238,238,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook24576_7 : closed 5 book24576_7 = true := by decide +kernel

def book24576_8 : List (List ℕ) :=
  [[148,178,178,238,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook24576_8 : closed 5 book24576_8 = true := by decide +kernel

def book24576_9 : List (List ℕ) :=
  [[148,178,178,239,239,239],
   [149,176,176,239,239,239],
   [149,176,177,239,239,239],
   [149,177,177,238,239,239],
   [149,177,177,239,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook24576_9 : closed 5 book24576_9 = true := by decide +kernel

def book24576_10 : List (List ℕ) :=
  [[149,177,178,239,239,239],
   [149,178,178,238,239,239],
   [149,178,178,239,239,239],
   [159,167,167,239,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook24576_10 : closed 5 book24576_10 = true := by decide +kernel

lemma clear24576 : closed 5 book24576 = true := by exact (append_closed partbook24576_0 (append_closed partbook24576_1 (append_closed partbook24576_2 (append_closed partbook24576_3 (append_closed partbook24576_4 (append_closed partbook24576_5 (append_closed partbook24576_6 (append_closed partbook24576_7 (append_closed partbook24576_8 (append_closed partbook24576_9 partbook24576_10))))))))))

lemma done24576 : eliminated 24576 := eliminate cover24576 clear24576

end Six

namespace Six

def shape24608 : Diagram := ⟨138416198,4,24608,3⟩

def book24608 : List (List ℕ) :=
  [[127,178,188,199,199,239],
   [128,177,189,199,199,239],
   [128,178,188,199,199,239],
   [128,178,189,199,199,239],
   [137,178,188,189,189,239],
   [138,178,189,189,189,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok24608 : shape24608.valid = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area24608_1 : admissibleList shape24608 book24608 ((trios shape24608).take 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area24608_2 : admissibleList shape24608 book24608 (((trios shape24608).drop 4).take 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area24608_3 : admissibleList shape24608 book24608 ((((trios shape24608).drop 4).drop 4).take 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area24608_4 : admissibleList shape24608 book24608 (((((trios shape24608).drop 4).drop 4).drop 4).take 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area24608_5 : admissibleList shape24608 book24608 (((((trios shape24608).drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

lemma area24608_part4 : admissibleList shape24608 book24608 ((((trios shape24608).drop 4).drop 4).drop 4) = true := by exact partition_trios shape24608 book24608 ((((trios shape24608).drop 4).drop 4).drop 4) 4 area24608_4 area24608_5

lemma area24608_part3 : admissibleList shape24608 book24608 (((trios shape24608).drop 4).drop 4) = true := by exact partition_trios shape24608 book24608 (((trios shape24608).drop 4).drop 4) 4 area24608_3 area24608_part4

lemma area24608_part2 : admissibleList shape24608 book24608 ((trios shape24608).drop 4) = true := by exact partition_trios shape24608 book24608 ((trios shape24608).drop 4) 4 area24608_2 area24608_part3

lemma area24608_part1 : admissibleList shape24608 book24608 (trios shape24608) = true := by exact partition_trios shape24608 book24608 (trios shape24608) 4 area24608_1 area24608_part2

lemma cover24608 : checkBook shape24608 book24608 = true := by exact whole shape24608 book24608 ok24608 area24608_part1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear24608 : closed 4 book24608 = true := by decide +kernel

lemma done24608 : eliminated 24608 := eliminate cover24608 clear24608

end Six

namespace Six

def shape24610 : Diagram := ⟨8736739398,4,24610,4⟩

def book24610 : List (List ℕ) :=
  [[128,137,189,189,199,199],
   [128,138,189,189,199,199],
   [128,149,178,178,199,199],
   [138,138,188,188,188,188],
   [138,138,189,189,189,189]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok24610 : shape24610.valid = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area24610_1 : admissibleList shape24610 book24610 ((trios shape24610).take 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area24610_2 : admissibleList shape24610 book24610 (((trios shape24610).drop 4).take 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area24610_3 : admissibleList shape24610 book24610 ((((trios shape24610).drop 4).drop 4).take 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area24610_4 : admissibleList shape24610 book24610 (((((trios shape24610).drop 4).drop 4).drop 4).take 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area24610_5 : admissibleList shape24610 book24610 (((((trios shape24610).drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

lemma area24610_part4 : admissibleList shape24610 book24610 ((((trios shape24610).drop 4).drop 4).drop 4) = true := by exact partition_trios shape24610 book24610 ((((trios shape24610).drop 4).drop 4).drop 4) 4 area24610_4 area24610_5

lemma area24610_part3 : admissibleList shape24610 book24610 (((trios shape24610).drop 4).drop 4) = true := by exact partition_trios shape24610 book24610 (((trios shape24610).drop 4).drop 4) 4 area24610_3 area24610_part4

lemma area24610_part2 : admissibleList shape24610 book24610 ((trios shape24610).drop 4) = true := by exact partition_trios shape24610 book24610 ((trios shape24610).drop 4) 4 area24610_2 area24610_part3

lemma area24610_part1 : admissibleList shape24610 book24610 (trios shape24610) = true := by exact partition_trios shape24610 book24610 (trios shape24610) 4 area24610_1 area24610_part2

lemma cover24610 : checkBook shape24610 book24610 = true := by exact whole shape24610 book24610 ok24610 area24610_part1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear24610 : closed 4 book24610 = true := by decide +kernel

lemma done24610 : eliminated 24610 := eliminate cover24610 clear24610

end Six

namespace Six

def shape25600 : Diagram := ⟨528966,4,25600,3⟩

def book25600 : List (List ℕ) :=
  [[127,127,199,199,239,239],
   [127,137,189,199,239,239],
   [127,138,188,199,239,239],
   [127,148,178,199,239,239],
   [127,149,177,199,239,239],
   [127,149,178,199,239,239],
   [128,137,189,198,239,239],
   [128,137,189,199,239,239],
   [128,138,189,199,239,239],
   [128,148,178,198,239,239],
   [128,148,178,199,239,239],
   [128,149,177,199,239,239],
   [128,149,178,198,239,239],
   [128,149,178,199,238,239],
   [128,149,178,199,239,239],
   [137,137,188,188,239,239],
   [137,137,189,189,239,239],
   [137,138,187,188,239,239],
   [137,138,188,188,239,239],
   [137,138,188,189,239,239],
   [137,139,187,189,239,239],
   [137,139,188,189,239,239],
   [137,148,177,188,239,239],
   [137,148,178,189,239,239],
   [137,149,176,188,239,239],
   [137,149,177,188,239,239],
   [137,149,177,189,239,239],
   [137,149,178,189,239,239],
   [138,138,188,188,239,239],
   [138,138,189,189,239,239],
   [138,139,188,189,239,239],
   [138,147,178,188,239,239],
   [138,148,177,187,239,239],
   [138,148,177,188,239,239],
   [138,148,178,188,239,239],
   [138,149,176,188,239,239],
   [138,149,177,187,239,239],
   [138,149,177,188,238,239],
   [138,149,177,188,239,239],
   [138,149,178,188,239,239],
   [138,149,178,189,239,239],
   [139,148,178,187,239,239],
   [139,148,178,188,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok25600 : shape25600.valid = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25600_1 : admissibleList shape25600 book25600 ((trios shape25600).take 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25600_2 : admissibleList shape25600 book25600 (((trios shape25600).drop 3).take 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25600_3 : admissibleList shape25600 book25600 ((((trios shape25600).drop 3).drop 3).take 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25600_4 : admissibleList shape25600 book25600 ((((trios shape25600).drop 3).drop 3).drop 3) = true := by decide +kernel

lemma area25600_part3 : admissibleList shape25600 book25600 (((trios shape25600).drop 3).drop 3) = true := by exact partition_trios shape25600 book25600 (((trios shape25600).drop 3).drop 3) 3 area25600_3 area25600_4

lemma area25600_part2 : admissibleList shape25600 book25600 ((trios shape25600).drop 3) = true := by exact partition_trios shape25600 book25600 ((trios shape25600).drop 3) 3 area25600_2 area25600_part3

lemma area25600_part1 : admissibleList shape25600 book25600 (trios shape25600) = true := by exact partition_trios shape25600 book25600 (trios shape25600) 3 area25600_1 area25600_part2

lemma cover25600 : checkBook shape25600 book25600 = true := by exact whole shape25600 book25600 ok25600 area25600_part1

def book25600_0 : List (List ℕ) :=
  [[127,127,199,199,239,239],
   [127,137,189,199,239,239],
   [127,138,188,199,239,239],
   [127,148,178,199,239,239],
   [127,149,177,199,239,239],
   [127,149,178,199,239,239],
   [128,137,189,198,239,239],
   [128,137,189,199,239,239],
   [128,138,189,199,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook25600_0 : closed 4 book25600_0 = true := by decide +kernel

def book25600_1 : List (List ℕ) :=
  [[128,148,178,198,239,239],
   [128,148,178,199,239,239],
   [128,149,177,199,239,239],
   [128,149,178,198,239,239],
   [128,149,178,199,238,239],
   [128,149,178,199,239,239],
   [137,137,188,188,239,239],
   [137,137,189,189,239,239],
   [137,138,187,188,239,239],
   [137,138,188,188,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook25600_1 : closed 4 book25600_1 = true := by decide +kernel

def book25600_2 : List (List ℕ) :=
  [[137,138,188,189,239,239],
   [137,139,187,189,239,239],
   [137,139,188,189,239,239],
   [137,148,177,188,239,239],
   [137,148,178,189,239,239],
   [137,149,176,188,239,239],
   [137,149,177,188,239,239],
   [137,149,177,189,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook25600_2 : closed 4 book25600_2 = true := by decide +kernel

def book25600_3 : List (List ℕ) :=
  [[137,149,178,189,239,239],
   [138,138,188,188,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook25600_3 : closed 4 book25600_3 = true := by decide +kernel

def book25600_4 : List (List ℕ) :=
  [[138,138,189,189,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook25600_4 : closed 4 book25600_4 = true := by decide +kernel

def book25600_5 : List (List ℕ) :=
  [[138,139,188,189,239,239],
   [138,147,178,188,239,239],
   [138,148,177,187,239,239],
   [138,148,177,188,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook25600_5 : closed 4 book25600_5 = true := by decide +kernel

def book25600_6 : List (List ℕ) :=
  [[138,148,178,188,239,239],
   [138,149,176,188,239,239],
   [138,149,177,187,239,239],
   [138,149,177,188,238,239],
   [138,149,177,188,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook25600_6 : closed 4 book25600_6 = true := by decide +kernel

def book25600_7 : List (List ℕ) :=
  [[138,149,178,188,239,239],
   [138,149,178,189,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook25600_7 : closed 4 book25600_7 = true := by decide +kernel

def book25600_8 : List (List ℕ) :=
  [[139,148,178,187,239,239],
   [139,148,178,188,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook25600_8 : closed 4 book25600_8 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
lemma clear25600 : closed 4 book25600 = true := by exact (append_closed partbook25600_0 (append_closed partbook25600_1 (append_closed partbook25600_2 (append_closed partbook25600_3 (append_closed partbook25600_4 (append_closed partbook25600_5 (append_closed partbook25600_6 (append_closed partbook25600_7 partbook25600_8))))))))

lemma done25600 : eliminated 25600 := eliminate cover25600 clear25600

end Six

namespace Six

def shape25601 : Diagram := ⟨17717269062,3,25601,4⟩

def book25601 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok25601 : shape25601.valid = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25601_1 : admissibleList shape25601 book25601 ((trios shape25601).take 9) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25601_2 : admissibleList shape25601 book25601 (((trios shape25601).drop 9).take 9) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25601_3 : admissibleList shape25601 book25601 ((((trios shape25601).drop 9).drop 9).take 9) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25601_4 : admissibleList shape25601 book25601 (((((trios shape25601).drop 9).drop 9).drop 9).take 9) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25601_5 : admissibleList shape25601 book25601 ((((((trios shape25601).drop 9).drop 9).drop 9).drop 9).take 9) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25601_6 : admissibleList shape25601 book25601 (((((((trios shape25601).drop 9).drop 9).drop 9).drop 9).drop 9).take 9) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25601_7 : admissibleList shape25601 book25601 (((((((trios shape25601).drop 9).drop 9).drop 9).drop 9).drop 9).drop 9) = true := by decide +kernel

lemma area25601_part6 : admissibleList shape25601 book25601 ((((((trios shape25601).drop 9).drop 9).drop 9).drop 9).drop 9) = true := by exact partition_trios shape25601 book25601 ((((((trios shape25601).drop 9).drop 9).drop 9).drop 9).drop 9) 9 area25601_6 area25601_7

lemma area25601_part5 : admissibleList shape25601 book25601 (((((trios shape25601).drop 9).drop 9).drop 9).drop 9) = true := by exact partition_trios shape25601 book25601 (((((trios shape25601).drop 9).drop 9).drop 9).drop 9) 9 area25601_5 area25601_part6

lemma area25601_part4 : admissibleList shape25601 book25601 ((((trios shape25601).drop 9).drop 9).drop 9) = true := by exact partition_trios shape25601 book25601 ((((trios shape25601).drop 9).drop 9).drop 9) 9 area25601_4 area25601_part5

lemma area25601_part3 : admissibleList shape25601 book25601 (((trios shape25601).drop 9).drop 9) = true := by exact partition_trios shape25601 book25601 (((trios shape25601).drop 9).drop 9) 9 area25601_3 area25601_part4

lemma area25601_part2 : admissibleList shape25601 book25601 ((trios shape25601).drop 9) = true := by exact partition_trios shape25601 book25601 ((trios shape25601).drop 9) 9 area25601_2 area25601_part3

lemma area25601_part1 : admissibleList shape25601 book25601 (trios shape25601) = true := by exact partition_trios shape25601 book25601 (trios shape25601) 9 area25601_1 area25601_part2

lemma cover25601 : checkBook shape25601 book25601 = true := by exact whole shape25601 book25601 ok25601 area25601_part1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear25601 : closed 3 book25601 = true := by decide +kernel

lemma done25601 : eliminated 25601 := eliminate cover25601 clear25601

end Six

namespace Six

def shape25664 : Diagram := ⟨67703366,4,25664,4⟩

def book25664 : List (List ℕ) :=
  [[128,138,149,189,199,239],
   [137,138,138,188,188,239],
   [138,138,139,189,189,239],
   [138,138,149,189,189,239],
   [138,149,149,178,178,239],
   [139,148,148,178,178,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok25664 : shape25664.valid = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25664_1 : admissibleList shape25664 book25664 ((trios shape25664).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25664_2 : admissibleList shape25664 book25664 (((trios shape25664).drop 5).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25664_3 : admissibleList shape25664 book25664 ((((trios shape25664).drop 5).drop 5).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25664_4 : admissibleList shape25664 book25664 ((((trios shape25664).drop 5).drop 5).drop 5) = true := by decide +kernel

lemma area25664_part3 : admissibleList shape25664 book25664 (((trios shape25664).drop 5).drop 5) = true := by exact partition_trios shape25664 book25664 (((trios shape25664).drop 5).drop 5) 5 area25664_3 area25664_4

lemma area25664_part2 : admissibleList shape25664 book25664 ((trios shape25664).drop 5) = true := by exact partition_trios shape25664 book25664 ((trios shape25664).drop 5) 5 area25664_2 area25664_part3

lemma area25664_part1 : admissibleList shape25664 book25664 (trios shape25664) = true := by exact partition_trios shape25664 book25664 (trios shape25664) 5 area25664_1 area25664_part2

lemma cover25664 : checkBook shape25664 book25664 = true := by exact whole shape25664 book25664 ok25664 area25664_part1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear25664 : closed 4 book25664 = true := by decide +kernel

lemma done25664 : eliminated 25664 := eliminate cover25664 clear25664

end Six

namespace Six

def shape25666 : Diagram := ⟨8666026566,3,25666,5⟩

def book25666 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover25666 : checkBook shape25666 book25666 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear25666 : closed 3 book25666 = true := by decide +kernel

lemma done25666 : eliminated 25666 := eliminate cover25666 clear25666

end Six

namespace Six

def shape25667 : Diagram := ⟨26382766662,3,25667,6⟩

def book25667 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover25667 : checkBook shape25667 book25667 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear25667 : closed 3 book25667 = true := by decide +kernel

lemma done25667 : eliminated 25667 := eliminate cover25667 clear25667

end Six

namespace Six

def shape25696 : Diagram := ⟨206115398,3,25696,5⟩

def book25696 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok25696 : shape25696.valid = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25696_1 : admissibleList shape25696 book25696 ((trios shape25696).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25696_2 : admissibleList shape25696 book25696 (((trios shape25696).drop 5).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25696_3 : admissibleList shape25696 book25696 ((((trios shape25696).drop 5).drop 5).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25696_4 : admissibleList shape25696 book25696 (((((trios shape25696).drop 5).drop 5).drop 5).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25696_5 : admissibleList shape25696 book25696 ((((((trios shape25696).drop 5).drop 5).drop 5).drop 5).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25696_6 : admissibleList shape25696 book25696 (((((((trios shape25696).drop 5).drop 5).drop 5).drop 5).drop 5).take 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area25696_7 : admissibleList shape25696 book25696 (((((((trios shape25696).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5) = true := by decide +kernel

lemma area25696_part6 : admissibleList shape25696 book25696 ((((((trios shape25696).drop 5).drop 5).drop 5).drop 5).drop 5) = true := by exact partition_trios shape25696 book25696 ((((((trios shape25696).drop 5).drop 5).drop 5).drop 5).drop 5) 5 area25696_6 area25696_7

lemma area25696_part5 : admissibleList shape25696 book25696 (((((trios shape25696).drop 5).drop 5).drop 5).drop 5) = true := by exact partition_trios shape25696 book25696 (((((trios shape25696).drop 5).drop 5).drop 5).drop 5) 5 area25696_5 area25696_part6

lemma area25696_part4 : admissibleList shape25696 book25696 ((((trios shape25696).drop 5).drop 5).drop 5) = true := by exact partition_trios shape25696 book25696 ((((trios shape25696).drop 5).drop 5).drop 5) 5 area25696_4 area25696_part5

lemma area25696_part3 : admissibleList shape25696 book25696 (((trios shape25696).drop 5).drop 5) = true := by exact partition_trios shape25696 book25696 (((trios shape25696).drop 5).drop 5) 5 area25696_3 area25696_part4

lemma area25696_part2 : admissibleList shape25696 book25696 ((trios shape25696).drop 5) = true := by exact partition_trios shape25696 book25696 ((trios shape25696).drop 5) 5 area25696_2 area25696_part3

lemma area25696_part1 : admissibleList shape25696 book25696 (trios shape25696) = true := by exact partition_trios shape25696 book25696 (trios shape25696) 5 area25696_1 area25696_part2

lemma cover25696 : checkBook shape25696 book25696 = true := by exact whole shape25696 book25696 ok25696 area25696_part1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear25696 : closed 3 book25696 = true := by decide +kernel

lemma done25696 : eliminated 25696 := eliminate cover25696 clear25696

end Six

namespace Six

def shape26112 : Diagram := ⟨1610310,4,26112,4⟩

def book26112 : List (List ℕ) :=
  [[136,138,149,149,239,239],
   [137,137,149,149,239,239],
   [137,138,148,149,239,239],
   [137,138,149,149,238,239],
   [137,138,149,149,239,239],
   [137,139,148,148,239,239],
   [138,138,147,149,239,239],
   [138,138,148,148,239,239],
   [138,138,148,149,238,239],
   [138,138,148,149,239,239],
   [138,138,149,149,237,239],
   [138,138,149,149,238,238],
   [138,138,149,149,238,239],
   [138,138,149,149,239,239],
   [138,139,147,148,239,239],
   [138,139,148,148,238,239],
   [138,139,148,148,239,239],
   [139,139,146,148,239,239],
   [139,139,147,147,239,239],
   [139,139,147,148,238,239],
   [139,139,147,148,239,239],
   [139,139,148,148,237,239],
   [139,139,148,148,238,238],
   [139,139,148,148,238,239],
   [139,139,148,148,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok26112 : shape26112.valid = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area26112_1 : admissibleList shape26112 book26112 ((trios shape26112).take 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area26112_2 : admissibleList shape26112 book26112 ((trios shape26112).drop 3) = true := by decide +kernel

lemma area26112_part1 : admissibleList shape26112 book26112 (trios shape26112) = true := by exact partition_trios shape26112 book26112 (trios shape26112) 3 area26112_1 area26112_2

lemma cover26112 : checkBook shape26112 book26112 = true := by exact whole shape26112 book26112 ok26112 area26112_part1

def book26112_0 : List (List ℕ) :=
  [[136,138,149,149,239,239],
   [137,137,149,149,239,239],
   [137,138,148,149,239,239],
   [137,138,149,149,238,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook26112_0 : closed 4 book26112_0 = true := by decide +kernel

def book26112_1 : List (List ℕ) :=
  [[137,138,149,149,239,239],
   [137,139,148,148,239,239],
   [138,138,147,149,239,239],
   [138,138,148,148,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook26112_1 : closed 4 book26112_1 = true := by decide +kernel

def book26112_2 : List (List ℕ) :=
  [[138,138,148,149,238,239],
   [138,138,148,149,239,239],
   [138,138,149,149,237,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook26112_2 : closed 4 book26112_2 = true := by decide +kernel

def book26112_3 : List (List ℕ) :=
  [[138,138,149,149,238,238],
   [138,138,149,149,238,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook26112_3 : closed 4 book26112_3 = true := by decide +kernel

def book26112_4 : List (List ℕ) :=
  [[138,138,149,149,239,239],
   [138,139,147,148,239,239],
   [138,139,148,148,238,239],
   [138,139,148,148,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook26112_4 : closed 4 book26112_4 = true := by decide +kernel

def book26112_5 : List (List ℕ) :=
  [[139,139,146,148,239,239],
   [139,139,147,147,239,239],
   [139,139,147,148,238,239],
   [139,139,147,148,239,239],
   [139,139,148,148,237,239],
   [139,139,148,148,238,238],
   [139,139,148,148,238,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook26112_5 : closed 4 book26112_5 = true := by decide +kernel

def book26112_6 : List (List ℕ) :=
  [[139,139,148,148,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook26112_6 : closed 4 book26112_6 = true := by decide +kernel

lemma clear26112 : closed 4 book26112 = true := by exact (append_closed partbook26112_0 (append_closed partbook26112_1 (append_closed partbook26112_2 (append_closed partbook26112_3 (append_closed partbook26112_4 (append_closed partbook26112_5 partbook26112_6))))))

lemma done26112 : eliminated 26112 := eliminate cover26112 clear26112

end Six

namespace Six

def shape26113 : Diagram := ⟨17718350406,3,26113,5⟩

def book26113 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26113 : checkBook shape26113 book26113 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26113 : closed 3 book26113 = true := by decide +kernel

lemma done26113 : eliminated 26113 := eliminate cover26113 clear26113

end Six

namespace Six

def shape26624 : Diagram := ⟨266318,5,26624,3⟩

def book26624 : List (List ℕ) :=
  [[96,189,189,189,239,239],
   [97,188,189,189,239,239],
   [97,189,189,189,238,239],
   [97,189,189,189,239,239],
   [98,187,189,189,239,239],
   [98,188,188,189,239,239],
   [98,188,189,189,238,239],
   [98,188,189,189,239,239],
   [98,189,189,189,237,239],
   [98,189,189,189,238,238],
   [98,189,189,189,238,239],
   [98,189,189,189,239,239],
   [99,188,188,188,239,239],
   [107,178,178,178,239,239],
   [108,178,178,178,239,239],
   [109,177,177,177,239,239],
   [109,177,178,178,239,239],
   [109,178,178,178,238,239],
   [109,178,178,178,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26624 : checkBook shape26624 book26624 = true := by decide +kernel

def book26624_0 : List (List ℕ) :=
  [[96,189,189,189,239,239],
   [97,188,189,189,239,239],
   [97,189,189,189,238,239],
   [97,189,189,189,239,239],
   [98,187,189,189,239,239],
   [98,188,188,189,239,239],
   [98,188,189,189,238,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook26624_0 : closed 5 book26624_0 = true := by decide +kernel

def book26624_1 : List (List ℕ) :=
  [[98,188,189,189,239,239],
   [98,189,189,189,237,239],
   [98,189,189,189,238,238],
   [98,189,189,189,238,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook26624_1 : closed 5 book26624_1 = true := by decide +kernel

def book26624_2 : List (List ℕ) :=
  [[98,189,189,189,239,239],
   [99,188,188,188,239,239],
   [107,178,178,178,239,239],
   [108,178,178,178,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook26624_2 : closed 5 book26624_2 = true := by decide +kernel

def book26624_3 : List (List ℕ) :=
  [[109,177,177,177,239,239],
   [109,177,178,178,239,239],
   [109,178,178,178,238,239],
   [109,178,178,178,239,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook26624_3 : closed 5 book26624_3 = true := by decide +kernel

lemma clear26624 : closed 5 book26624 = true := by exact (append_closed partbook26624_0 (append_closed partbook26624_1 (append_closed partbook26624_2 partbook26624_3)))

lemma done26624 : eliminated 26624 := eliminate cover26624 clear26624

end Six

namespace Six

def shape26625 : Diagram := ⟨17717006414,4,26625,4⟩

def book26625 : List (List ℕ) :=
  [[88,178,189,199,199,199],
   [98,167,189,189,189,199],
   [98,177,189,189,189,189],
   [98,178,188,189,189,189],
   [98,178,189,189,189,189]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26625 : checkBook shape26625 book26625 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26625 : closed 4 book26625 = true := by decide +kernel

lemma done26625 : eliminated 26625 := eliminate cover26625 clear26625

end Six

namespace Six

def shape26752 : Diagram := ⟨33821774,4,26752,4⟩

def book26752 : List (List ℕ) :=
  [[88,138,189,199,199,239],
   [88,149,178,199,199,239],
   [97,128,189,189,199,239],
   [97,149,178,189,189,239],
   [98,127,188,188,199,239],
   [98,127,189,189,199,239],
   [98,128,188,189,199,239],
   [98,128,189,189,198,239],
   [98,128,189,189,199,238],
   [98,128,189,189,199,239],
   [98,137,189,189,189,239],
   [98,138,188,188,188,239],
   [98,138,188,189,189,239],
   [98,138,189,189,189,239],
   [98,139,187,189,189,239],
   [98,139,188,189,189,239],
   [98,148,178,189,189,239],
   [98,149,177,189,189,239],
   [98,149,178,188,189,239],
   [98,149,178,189,189,238],
   [98,149,178,189,189,239],
   [99,126,188,188,199,239],
   [99,127,188,188,199,239],
   [99,137,188,188,188,239],
   [99,138,188,188,188,239],
   [109,128,178,178,199,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26752 : checkBook shape26752 book26752 = true := by decide +kernel

def book26752_0 : List (List ℕ) :=
  [[88,138,189,199,199,239],
   [88,149,178,199,199,239],
   [97,128,189,189,199,239],
   [97,149,178,189,189,239],
   [98,127,188,188,199,239],
   [98,127,189,189,199,239],
   [98,128,188,189,199,239],
   [98,128,189,189,198,239],
   [98,128,189,189,199,238],
   [98,128,189,189,199,239],
   [98,137,189,189,189,239],
   [98,138,188,188,188,239],
   [98,138,188,189,189,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook26752_0 : closed 4 book26752_0 = true := by decide +kernel

def book26752_1 : List (List ℕ) :=
  [[98,138,189,189,189,239],
   [98,139,187,189,189,239],
   [98,139,188,189,189,239],
   [98,148,178,189,189,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook26752_1 : closed 4 book26752_1 = true := by decide +kernel

def book26752_2 : List (List ℕ) :=
  [[98,149,177,189,189,239],
   [98,149,178,188,189,239],
   [98,149,178,189,189,238],
   [98,149,178,189,189,239],
   [99,126,188,188,199,239],
   [99,127,188,188,199,239],
   [99,137,188,188,188,239],
   [99,138,188,188,188,239],
   [109,128,178,178,199,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook26752_2 : closed 4 book26752_2 = true := by decide +kernel

lemma clear26752 : closed 4 book26752 = true := by exact (append_closed partbook26752_0 (append_closed partbook26752_1 partbook26752_2))

lemma done26752 : eliminated 26752 := eliminate cover26752 clear26752

end Six

namespace Six

def shape26753 : Diagram := ⟨17750561870,4,26753,5⟩

def book26753 : List (List ℕ) :=
  [[88,138,149,178,199,199],
   [98,128,149,189,189,199]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26753 : checkBook shape26753 book26753 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26753 : closed 4 book26753 = true := by decide +kernel

lemma done26753 : eliminated 26753 := eliminate cover26753 clear26753

end Six

namespace Six

def shape26756 : Diagram := ⟨4328920142,3,26756,5⟩

def book26756 : List (List ℕ) :=
  [[88,149,149,178,178,199],
   [109,128,128,178,199,199]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma ok26756 : shape26756.valid = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area26756_1 : admissibleList shape26756 book26756 ((trios shape26756).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area26756_2 : admissibleList shape26756 book26756 (((trios shape26756).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area26756_3 : admissibleList shape26756 book26756 ((((trios shape26756).drop 7).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area26756_4 : admissibleList shape26756 book26756 (((((trios shape26756).drop 7).drop 7).drop 7).take 7) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma area26756_5 : admissibleList shape26756 book26756 (((((trios shape26756).drop 7).drop 7).drop 7).drop 7) = true := by decide +kernel

lemma area26756_part4 : admissibleList shape26756 book26756 ((((trios shape26756).drop 7).drop 7).drop 7) = true := by exact partition_trios shape26756 book26756 ((((trios shape26756).drop 7).drop 7).drop 7) 7 area26756_4 area26756_5

lemma area26756_part3 : admissibleList shape26756 book26756 (((trios shape26756).drop 7).drop 7) = true := by exact partition_trios shape26756 book26756 (((trios shape26756).drop 7).drop 7) 7 area26756_3 area26756_part4

lemma area26756_part2 : admissibleList shape26756 book26756 ((trios shape26756).drop 7) = true := by exact partition_trios shape26756 book26756 ((trios shape26756).drop 7) 7 area26756_2 area26756_part3

lemma area26756_part1 : admissibleList shape26756 book26756 (trios shape26756) = true := by exact partition_trios shape26756 book26756 (trios shape26756) 7 area26756_1 area26756_part2

lemma cover26756 : checkBook shape26756 book26756 = true := by exact whole shape26756 book26756 ok26756 area26756_part1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26756 : closed 3 book26756 = true := by decide +kernel

lemma done26756 : eliminated 26756 := eliminate cover26756 clear26756

end Six

namespace Six

def shape26757 : Diagram := ⟨22045660238,3,26757,6⟩

def book26757 : List (List ℕ) :=
  [[88,138,138,149,149,199]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26757 : checkBook shape26757 book26757 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26757 : closed 3 book26757 = true := by decide +kernel

lemma done26757 : eliminated 26757 := eliminate cover26757 clear26757

end Six

namespace Six

def shape26760 : Diagram := ⟨2181307470,4,26760,5⟩

def book26760 : List (List ℕ) :=
  [[88,97,189,189,199,199],
   [88,98,189,189,199,199],
   [88,99,188,188,199,199],
   [88,108,178,178,199,199],
   [88,109,178,178,199,199],
   [98,98,189,189,189,189]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26760 : checkBook shape26760 book26760 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26760 : closed 4 book26760 = true := by decide +kernel

lemma done26760 : eliminated 26760 := eliminate cover26760 clear26760

end Six

namespace Six

def shape26816 : Diagram := ⟨100996174,4,26816,5⟩

def book26816 : List (List ℕ) :=
  [[87,138,138,149,199,239],
   [88,138,138,149,199,239],
   [97,139,139,148,189,239],
   [98,138,138,149,188,239],
   [98,139,139,148,189,239],
   [99,137,138,149,188,239],
   [99,138,138,148,188,239],
   [99,138,138,149,187,239],
   [99,138,138,149,188,238],
   [99,138,138,149,188,239],
   [109,128,128,159,178,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26816 : checkBook shape26816 book26816 = true := by decide +kernel

def book26816_0 : List (List ℕ) :=
  [[87,138,138,149,199,239],
   [88,138,138,149,199,239],
   [97,139,139,148,189,239],
   [98,138,138,149,188,239],
   [98,139,139,148,189,239],
   [99,137,138,149,188,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook26816_0 : closed 4 book26816_0 = true := by decide +kernel

def book26816_1 : List (List ℕ) :=
  [[99,138,138,148,188,239],
   [99,138,138,149,187,239],
   [99,138,138,149,188,238],
   [99,138,138,149,188,239],
   [109,128,128,159,178,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma partbook26816_1 : closed 4 book26816_1 = true := by decide +kernel

lemma clear26816 : closed 4 book26816 = true := by exact (append_closed partbook26816_0 partbook26816_1)

lemma done26816 : eliminated 26816 := eliminate cover26816 clear26816

end Six

namespace Six

def shape26817 : Diagram := ⟨17817736270,4,26817,6⟩

def book26817 : List (List ℕ) :=
  [[98,98,139,139,189,189],
   [99,99,138,138,188,188]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26817 : checkBook shape26817 book26817 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26817 : closed 4 book26817 = true := by decide +kernel

lemma done26817 : eliminated 26817 := eliminate cover26817 clear26817

end Six

namespace Six

def shape26818 : Diagram := ⟨8699319374,3,26818,6⟩

def book26818 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26818 : checkBook shape26818 book26818 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26818 : closed 3 book26818 = true := by decide +kernel

lemma done26818 : eliminated 26818 := eliminate cover26818 clear26818

end Six

namespace Six

def shape26819 : Diagram := ⟨26416059470,3,26819,7⟩

def book26819 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26819 : checkBook shape26819 book26819 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26819 : closed 3 book26819 = true := by decide +kernel

lemma done26819 : eliminated 26819 := eliminate cover26819 clear26819

end Six

namespace Six

def shape26824 : Diagram := ⟨2248481870,3,26824,6⟩

def book26824 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26824 : checkBook shape26824 book26824 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26824 : closed 3 book26824 = true := by decide +kernel

lemma done26824 : eliminated 26824 := eliminate cover26824 clear26824

end Six

namespace Six

def shape26826 : Diagram := ⟨10846805070,3,26826,7⟩

def book26826 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26826 : checkBook shape26826 book26826 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26826 : closed 3 book26826 = true := by decide +kernel

lemma done26826 : eliminated 26826 := eliminate cover26826 clear26826

end Six

namespace Six

def shape26848 : Diagram := ⟨239408206,4,26848,6⟩

def book26848 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26848 : checkBook shape26848 book26848 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26848 : closed 4 book26848 = true := by decide +kernel

lemma done26848 : eliminated 26848 := eliminate cover26848 clear26848

end Six

namespace Six

def shape26856 : Diagram := ⟨2386893902,3,26856,7⟩

def book26856 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26856 : checkBook shape26856 book26856 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26856 : closed 3 book26856 = true := by decide +kernel

lemma done26856 : eliminated 26856 := eliminate cover26856 clear26856

end Six

namespace Six

def shape26860 : Diagram := ⟨6681992270,3,26860,8⟩

def book26860 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26860 : checkBook shape26860 book26860 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26860 : closed 3 book26860 = true := by decide +kernel

lemma done26860 : eliminated 26860 := eliminate cover26860 clear26860

end Six

namespace Six

def shape26862 : Diagram := ⟨15280315470,3,26862,9⟩

def book26862 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26862 : checkBook shape26862 book26862 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26862 : closed 3 book26862 = true := by decide +kernel

lemma done26862 : eliminated 26862 := eliminate cover26862 clear26862

end Six

namespace Six

def shape26880 : Diagram := ⟨17043550,5,26880,4⟩

def book26880 : List (List ℕ) :=
  [[57,189,189,189,189,239],
   [58,188,189,189,189,239],
   [58,189,189,189,189,238],
   [58,189,189,189,189,239]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26880 : checkBook shape26880 book26880 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26880 : closed 5 book26880 = true := by decide +kernel

lemma done26880 : eliminated 26880 := eliminate cover26880 clear26880

end Six

namespace Six

def shape26888 : Diagram := ⟨2164529246,4,26888,5⟩

def book26888 : List (List ℕ) :=
  [[57,128,189,189,189,199],
   [58,128,189,189,189,199],
   [58,138,189,189,189,189],
   [58,139,188,189,189,189]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26888 : checkBook shape26888 book26888 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26888 : closed 4 book26888 = true := by decide +kernel

lemma done26888 : eliminated 26888 := eliminate cover26888 clear26888

end Six

namespace Six

def shape26892 : Diagram := ⟨6459627614,4,26892,6⟩

def book26892 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26892 : checkBook shape26892 book26892 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26892 : closed 4 book26892 = true := by decide +kernel

lemma done26892 : eliminated 26892 := eliminate cover26892 clear26892

end Six

namespace Six

def shape26894 : Diagram := ⟨15057950814,4,26894,7⟩

def book26894 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26894 : checkBook shape26894 book26894 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26894 : closed 4 book26894 = true := by decide +kernel

lemma done26894 : eliminated 26894 := eliminate cover26894 clear26894

end Six

namespace Six

def shape26895 : Diagram := ⟨32774690910,4,26895,8⟩

def book26895 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26895 : checkBook shape26895 book26895 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26895 : closed 4 book26895 = true := by decide +kernel

lemma done26895 : eliminated 26895 := eliminate cover26895 clear26895

end Six

namespace Six

def shape26896 : Diagram := ⟨1090785406,5,26896,5⟩

def book26896 : List (List ℕ) :=
  []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma cover26896 : checkBook shape26896 book26896 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma clear26896 : closed 5 book26896 = true := by decide +kernel

lemma done26896 : eliminated 26896 := eliminate cover26896 clear26896

end Six

namespace Six

set_option maxHeartbeats 1500000 in
lemma all_shapes {n : ℕ} (a : n ∈ forms) : eliminated n := by
  simp only [forms,List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact done0
  · exact done16384
  · exact done16896
  · exact done16897
  · exact done24576
  · exact done24608
  · exact done24610
  · exact done25600
  · exact done25601
  · exact done25664
  · exact done25666
  · exact done25667
  · exact done25696
  · exact done26112
  · exact done26113
  · exact done26624
  · exact done26625
  · exact done26752
  · exact done26753
  · exact done26756
  · exact done26757
  · exact done26760
  · exact done26816
  · exact done26817
  · exact done26818
  · exact done26819
  · exact done26824
  · exact done26826
  · exact done26848
  · exact done26856
  · exact done26860
  · exact done26862
  · exact done26880
  · exact done26888
  · exact done26892
  · exact done26894
  · exact done26895
  · exact done26896

end Six

lemma solve : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
  apply reduce
  intro F df C X Y Z b p K g h w ord
  obtain ⟨f,l⟩ := Six.ranking F w.nz
  have z := l.covered w.tf Six.examined (Nat.zero_le _)
  exact Six.all_shapes z F C X Y Z b p K g h w ord f l.toLabel rfl

end SixApart

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := SixApart.solve
