import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386054
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383816
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381822
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386499
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386957

/- Four neighbors on each exclusive side. Count the price of
   changing sides for rows with positive gain. Such rows induce
   a bipartite graph. This gives bounds on both the total gain
   and the loss of each row. When six ordinary vertices remain,
   their graph is bipartite with at most one edge missing.
   A final family of cuts moves a whole part along with any
   subset of the two remaining degree-nine vertices. -/
open Finset
namespace FourApart

open SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1
variable {F : SimpleGraph (Fin 23)} [DecidableRel F.Adj] {A C B H S T U V X Y R P Q D W I J Z E N : Finset (Fin 23)} {k b p K g h m n s t e q r a c l f : ℕ} {u v x y z i j : Fin 23}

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

abbrev miss (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (Y : Finset (Fin 23)) (x : Fin 23) := 4 - hits F x Y

abbrev absent (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y : Finset (Fin 23)) := ∑ x ∈ X, miss F Y x

abbrev nines (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (Z : Finset (Fin 23)) :=
  Z.filter fun i => F.degree i = 9

abbrev normal (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (Z : Finset (Fin 23)) :=
  Z \ nines F Z

abbrev profit (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C Y : Finset (Fin 23)) (i : Fin 23) := F.degree i - 2*hits F i (C ∪ Y)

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

/- The two sides are recorded separately so that the cut arguments
   apply in either orientation, including when the margins agree. -/
abbrev nearNine (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (p : ℕ) :=
  ∀ i ∈ Z, F.degree i = 9 →
    let d := hits F i Z + hits F i Y
    let r := mass F (traceOn F i Z) (C ∪ X) + hits F i Y * (4 - hits F i X)
    8*d ≤ 11 + 2*r ∧ (d = 4 → 16 ≤ p + r)

structure Side (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (b p K g : ℕ) : Prop where
  budget : degrees F (C ∪ Y) + 20 + g = F.edgeFinset.card
  width : b + mass F Z X = 16 + g
  cost : K = g + loss F X
  link : ∀ x ∈ X, F.degree x ≤ 8 ∧ 1 ≤ hits F x Y ∧
    hits F x Z + hits F x Y + 1 = F.degree x
  high : ∀ i ∈ Z, F.degree i = 9 → hits F i Z + hits F i X ≤ 4
  pack : ∀ T ⊆ Z, indep F T → gain F (C ∪ Y) T ≤ g
  star : ∀ i, 2 * (hits F i X * hits F i Y) +
    gain F (C ∪ Y) (traceOn F i Z) ≤ K
  move : ∀ T ⊆ Z, degrees F T + (∑ x ∈ C, (2 * hits F x T - hits F x Z)) ≤
    g+1 + 2 * mass F T (C ∪ Y) + mass F T T
  sep : Disjoint C X
  away : Disjoint X Z
  big : X.card = 4
  free : indep F (C ∪ X)
  sees : ∀ i ∈ Z, 1 ≤ hits F i C + hits F i X
  compare : nearNine F C X Y Z p

structure Board (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (b p K g h : ℕ) : Prop where
  tf : F.CliqueFree 3
  low : 88 ≤ F.edgeFinset.card
  sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z
  deg : ∀ i, 3 ≤ F.degree i ∧ F.degree i ≤ 9
  cut : ∀ S : Finset (Fin 23), mass F S Sᶜ + 20 ≤ F.edgeFinset.card
  cap : ∀ T, indep F T → T.card ≤ 9
  high : indep F (nines F Z)
  bound : 9 * (nines F Z).card + 38 ≤ F.edgeFinset.card
  cz : Disjoint C Z
  xy : Disjoint X Y
  nc : C.card = 5
  nz : Z.card = 8
  small : ∀ T ⊆ Z, indep F T → T.card ≤ 6
  row : ∀ i ∈ Z, hits F i Z + hits F i C + hits F i X + hits F i Y = F.degree i ∧
    hits F i X + hits F i Y ≤ 4
  column : ∀ x ∈ C, hits F x Z + 2 = F.degree x ∧
    ∀ i ∈ Z, ¬ F.Adj i x → ∃ j ∈ Z, F.Adj i j ∧ F.Adj x j
  cover : ∀ x ∈ X, ∀ y ∈ Y, ¬ F.Adj x y → ∃ z ∈ Z, F.Adj x z ∧ F.Adj y z
  inside : mass F Z Z = 2 * b
  total : F.edgeFinset.card + b = 18 + mass F X Y + degrees F Z
  gap : mass F X Y + p = 16
  five : p ≤ 5
  fee : K + 4 = b + p
  twice : 2*p ≤ K
  left : Side F C X Y Z b p K g
  right : Side F C Y X Z b p K h

lemma Board.rev (w : Board F C X Y Z b p K g h) : Board F C Y X Z b p K h g := by
  refine ⟨w.tf,w.low,w.sat,w.deg,w.cut,w.cap,w.high,w.bound,w.cz,w.xy.symm,w.nc,w.nz,w.small,?_,w.column,?_,
    w.inside,?_,?_,w.five,w.fee,w.twice,w.right,w.left⟩
  · intro i hi
    have := w.row i hi
    omega
  · intro y hy x hx miss
    obtain ⟨z,hz,ex,ey⟩ := w.cover x hx y hy (fun e => miss e.symm)
    exact ⟨z,hz,ey,ex⟩
  · rw [sym_mass]; exact w.total
  rw [sym_mass]; exact w.gap

lemma Side.base (w : Side F C X Y Z b p K g) : g ≤ K := by
  have := w.cost
  omega

lemma Side.near (w : Side F C X Y Z b p K g) (hx : x ∈ X) :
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

lemma Side.plus (w : Side F C X Y Z b p K g) (hi : i ∈ Z) :
    F.degree i - 2*hits F i (C ∪ Y) ≤ g := by
  have a := w.pack {i} (singleton_subset_iff.mpr hi) (by simp [indep])
  simpa only [gain,sum_singleton] using a

lemma Board.missing (w : Board F C X Y Z b p K g h) : absent F X Y = p := by
  have f : ∀ x ∈ X, miss F Y x + hits F x Y = 4 := by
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

lemma width_arith {B M g : ℕ} (a : B + M + 4 = 20 + (g+0)) : B + M = 16 + g := by omega

lemma size_arith {a b : ℕ} (t : a + 4 = b) : a = b - 4 := by omega

lemma degree_rem (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (i : Fin 23)
    (S : Finset (Fin 23)) :
    hits F i S + (F.neighborFinset i \ S).card = F.degree i := by
  have t := congrArg card (join_difference (F.neighborFinset i) S)
  rw [card_union_of_disjoint ((disjoint_complement _ _).mono_left inter_subset_right),
    card_neighborFinset_eq_degree] at t
  exact t.symm

lemma meets_part (sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    (n : F.neighborFinset u = C ∪ X) (s : Disjoint C X) (sep : Disjoint (C ∪ X) Z)
    (abs : u ∉ Z) (hi : i ∈ Z) : 1 ≤ hits F i C + hits F i X := by
  have v : i ≠ u := fun e => abs (e ▸ hi)
  have no : ¬ F.Adj i u :=
    fun e => disjoint_left.mp sep (n ▸ (F.mem_neighborFinset _ _).mpr e.symm) hi
  obtain ⟨z,a,q⟩ := sat i u v no
  rw [← hit_join F i s,← n]
  exact card_pos.mpr ⟨z,mem_trace.mpr ⟨a,(F.mem_neighborFinset _ _).mpr q⟩⟩

abbrev outside (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (x y : Fin 23) :=
  F.neighborFinset x \ F.neighborFinset y

lemma comparison
    (n : F.neighborFinset u = C ∪ X)
    (s : Disjoint C X) (s' : Disjoint C Y) (cz : Disjoint C Z)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (iy : indep F (C ∪ Y)) (nx : X.card = 4)
    (row : ∀ i ∈ Z, hits F i Z + hits F i C + hits F i X + hits F i Y = F.degree i)
    (cond : ∀ i ∈ Z, F.degree i = 9 →
      8*(outside F i u).card ≤ 11 + 2 * mass F (outside F i u) (outside F u i) ∧
      ((outside F i u).card = 4 → 16 ≤ p + mass F (outside F i u) (outside F u i))) :
    nearNine F C X Y Z p := by
  intro i hi high
  let M := traceOn F i Z
  let T := traceOn F i Y
  have ds : Disjoint M T := yz.symm.mono inter_subset_right inter_subset_right
  have eq : outside F i u = M ∪ T := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · have a : Disjoint (C ∪ X) (Z ∪ Y) := disjoint_union_right.mpr
        ⟨disjoint_union_left.mpr ⟨cz,xz⟩,disjoint_union_left.mpr ⟨s',xy⟩⟩
      intro j hj
      have q : F.Adj i j ∧ j ∈ Z ∪ Y := by
        rcases mem_union.mp hj with k|k
        · exact ⟨(mem_trace.mp k).1,mem_union_left _ (mem_trace.mp k).2⟩
        exact ⟨(mem_trace.mp k).1,mem_union_right _ (mem_trace.mp k).2⟩
      rw [outside,n]
      exact mem_sdiff.mpr ⟨(F.mem_neighborFinset _ _).mpr q.1,
        fun m => disjoint_left.mp a m q.2⟩
    rw [card_union_of_disjoint ds,outside,n]
    have t := degree_rem F i (C ∪ X)
    rw [hit_join F i s] at t
    have := row i hi
    change _ ≤ hits F i Z + hits F i Y
    omega
  have small : outside F u i ⊆ C ∪ X := by rw [outside,n];exact sdiff_subset
  have first : mass F M (outside F u i) ≤ mass F M (C ∪ X) :=
    sum_le_sum (fun _ _ => hit_mono F small)
  have second : mass F T (outside F u i) ≤ T.card * (4 - hits F i X) := by
    apply cap_sum
    intro j hj
    have a : traceOn F j (outside F u i) ⊆ X \ traceOn F i X := by
      intro z hz
      obtain ⟨e,q⟩ := mem_trace.mp hz
      have w : z ∉ C := fun m => iy j (mem_union_right _ (mem_trace.mp hj).2)
        z (mem_union_left _ m) e
      exact mem_sdiff.mpr ⟨(mem_union.mp (small q)).resolve_left w,
        fun l => (mem_sdiff.mp q).2 (mem_inter.mp l).1⟩
    have v := card_le_card a
    rw [card_sdiff_of_subset (show traceOn F i X ⊆ X from inter_subset_right),nx] at v
    exact v
  obtain ⟨e,k⟩ := cond i hi high
  rw [eq,card_union_of_disjoint ds,mass_join F ds] at e k
  exact ⟨e.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add first second)) _),
    fun t => (k t).trans (Nat.add_le_add_left (Nat.add_le_add first second) _)⟩

lemma reduce
    (close : ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
      (C X Y Z : Finset (Fin 23)) (b p K g h : ℕ),
      Board F C X Y Z b p K g h → h ≤ g → False) :
    OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro F inst H C X Y Z u v b p K g h k N d m ind t D L η side
    tf lo sat deg cut cap high ih bound _ hu hv uv _ tie pairK hc hx hy hz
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
  have notin : u ∉ Z ∧ v ∉ Z := by simp [hz]
  have count : (nines F Z).card + 2 ≤ H.card := by
    have d : insert u (insert v (nines F Z)) ⊆ H :=
      insert_subset hu (insert_subset hv (fun i a => (high i).mpr (mem_filter.mp a).2))
    have c := card_le_card d
    rw [card_insert_of_notMem,card_insert_of_notMem] at c
    · exact c
    · exact fun a => notin.2 (mem_filter.mp a).1
    rw [mem_insert]
    exact fun a => notin.1 (mem_filter.mp (a.resolve_left uv)).1
  have cmp (z) (hz : z ∈ H) (i) (_hi : i ∈ Z) (e : F.degree i = 9) :
      8*(outside F i z).card ≤ 11 + 2 * mass F (outside F i z) (outside F z i) ∧
      ((outside F i z).card = 4 → 16 ≤ p + mass F (outside F i z) (outside F z i)) := by
    have hiH := (high i).mpr e
    change 8*(D i z).card ≤ 11 + 2*L i z ∧ ((D i z).card = 4 → 16 ≤ p + L i z)
    refine ⟨?_,fun a => ?_⟩
    · have := pairK i hiH z hz
      omega
    have x := tie i hiH z hz a
    rw [mass0] at x
    change mass F X Y + p = 16 at gap
    omega
  have a : Side F C X Y Z b p K g := by
    obtain ⟨a,b,c,e,_,l,o,j,w⟩ := lhs
    rw [v0] at a o j w
    refine ⟨a,width_arith b,c,e,l,o,?_,?_,sep,xc,cx,fi,
      fun i hi => meets_part sat n sep (disjoint_union_left.mpr ⟨cn,xc⟩) notin.1 hi,
      comparison n sep sep' cn xy xc yc fj cx (fun i hi => (row i hi).1) (cmp u hu)⟩
    · intro i
      have t := j i
      change 2 * (hits F i X * (4 + hits F i Y - 4)) + gain F (C ∪ Y) (traceOn F i Z) ≤ K at t
      rw [Nat.add_sub_cancel_left] at t
      exact t
    intro T ht
    have t := w T ht
    change degrees F T + (∑ x ∈ C, (2 * hits F x T - hits F x Z)) + 8 ≤
      g+0 + 9 + 2 * mass F T (C ∪ Y) + mass F T T at t
    omega
  have q : Side F C Y X Z b p K h := by
    obtain ⟨a,b,c,e,_,l,o,j,w⟩ := rhs
    rw [n] at a o j w
    refine ⟨a,width_arith b,c,e,l,o,?_,?_,sep',yc,cy,fj,
      fun i hi => meets_part sat v0 sep' (disjoint_union_left.mpr ⟨cn,yc⟩) notin.2 hi,
      comparison v0 sep' sep cn xy.symm yc xc fi cy ?_ (cmp v hv)⟩
    · intro i
      have t := j i
      change 2 * (hits F i Y * (4 + hits F i X - 4)) + gain F (C ∪ X) (traceOn F i Z) ≤ K at t
      rw [Nat.add_sub_cancel_left] at t
      exact t
    · intro T ht
      have t := w T ht
      change degrees F T + (∑ x ∈ C, (2 * hits F x T - hits F x Z)) + 8 ≤
        h+0 + 9 + 2 * mass F T (C ∪ X) + mass F T T at t
      omega
    intro i hi
    rw [Nat.add_right_comm]
    exact (row i hi).1
  change C.card + 4 = 9 at cc
  change Z.card + 4 = 12 at cz
  change K + 20 + mass F X Y = b + 32 at fee
  change K + 40 ≤ 2*b + 32 at twice
  change mass F X Y + p = 16 at gap
  have cap9 : 9 * (nines F Z).card + 38 ≤ F.edgeFinset.card := by
    change 9*H.card + 20 ≤ F.edgeFinset.card at bound
    omega
  have cover (x) (ex : x ∈ X) (y) (ey : y ∈ Y) (ne : ¬ F.Adj x y) :
      ∃ z ∈ Z, F.Adj x z ∧ F.Adj y z := by
    obtain ⟨z,a,b⟩ := sat x y (fun e => disjoint_left.mp xy ex (e.symm ▸ ey)) ne
    refine ⟨z,?_,a,b⟩
    rw [hz,mem_compl]
    intro bad
    rcases mem_insert.mp bad with e|e
    · have h : y ∈ N u := (F.mem_neighborFinset u y).mpr (e ▸ b.symm)
      rw [n] at h
      exact disjoint_left.mp (disjoint_union_left.mpr ⟨sep',xy⟩) h ey
    rcases mem_insert.mp e with l|l
    · have h : x ∈ N v := (F.mem_neighborFinset v x).mpr (l ▸ a.symm)
      rw [v0] at h
      exact disjoint_left.mp (disjoint_union_left.mpr ⟨sep,xy.symm⟩) h ex
    rw [n,v0] at l
    rcases mem_union.mp l with q|q
    · exact fi x (mem_union_right _ ex) z q a
    exact fj y (mem_union_right _ ey) z q b
  exact close F C X Y Z b p K g h ⟨tf,lo,sat,deg,cut,cap,free,cap9,cn,xy,
    size_arith cc,size_arith cz,small,row,cols,cover,inside,total,gap,ten,
    by omega,by omega,a,q⟩ order

lemma Board.size (w : Board F C X Y Z b p K g h) :
    (nines F Z).card ≤ 6 ∧ (normal F Z).card + (nines F Z).card = 8 := by
  refine ⟨w.small _ (filter_subset _ _) w.high,?_⟩
  rw [← w.nz]
  exact card_split (filter_subset _ _)

lemma Board.d_ord (w : Board F C X Y Z b p K g h) (hi : i ∈ normal F Z) :
    F.degree i ≤ 8 := by
  obtain ⟨u,n⟩ := mem_sdiff.mp hi
  by_contra! no
  have := w.deg i
  exact n (mem_filter.mpr ⟨u,by omega⟩)

lemma Board.tally (w : Board F C X Y Z b p K g h) :
    degrees F Z + loss F Z = 64 + (nines F Z).card := by
  have t : ∀ i ∈ Z, F.degree i + (8 - F.degree i) =
      8 + (if F.degree i = 9 then 1 else 0) := by
    intro i _
    have := w.deg i
    split <;> omega
  have e := sum_congr rfl t
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,w.nz,sum_top] at e
  exact e

lemma Board.numbers (w : Board F C X Y Z b p K g h) :
    K + F.edgeFinset.card + loss F Z = 94 + (nines F Z).card ∧
    g+h + mass F Z C + loss F Z = 32 + (nines F Z).card ∧
    K + loss F Z ≤ 6 + (nines F Z).card ∧
    K + loss F Z + 8*(nines F Z).card ≤ 56 ∧ K + loss F Z ≤ 11 := by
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
  have := w.tally
  have := w.bound
  omega

lemma Board.bounds (w : Board F C X Y Z b p K g h) :
    4+p ≤ b ∧ b+loss F Z+p ≤ 10+(nines F Z).card ∧
    K+loss F Z ≤ 11 ∧ g ≤ K ∧ h ≤ K := by
  have := w.numbers
  have := w.fee
  have := w.twice
  exact ⟨by omega,by omega,by omega,w.left.base,w.right.base⟩

lemma Board.count (w : Board F C X Y Z b p K g h) (s : I ⊆ Z) (f : indep F I) :
    mass F I Z ≤ b ∧ ∀ i ∈ I, hits F i Z + I.card ≤ 8 := by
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

lemma Board.value (w : Board F C X Y Z b p K g h) (i : Fin 23) :
    profit F C Y i = F.degree i - 2 * (hits F i C + hits F i Y) := by
  rw [profit,hit_join F i w.right.sep]

lemma Board.mixed (w : Board F C X Y Z b p K g h) (hi : i ∈ Z)
    (a : hits F i C = 0) : 1 ≤ hits F i X ∧ 1 ≤ hits F i Y := by
  have := w.left.sees i hi
  have := w.right.sees i hi
  omega

lemma Board.high_low (w : Board F C X Y Z b p K g h) (hi : i ∈ Z)
    (d : F.degree i = 9) :
    5 ≤ hits F i C + hits F i X ∧ 5 ≤ hits F i C + hits F i Y ∧
    profit F C X i = 0 ∧ profit F C Y i = 0 := by
  rw [w.value,w.rev.value]
  have := w.row i hi
  have := w.left.high i hi d
  have := w.right.high i hi d
  omega

lemma Board.blank (w : Board F C X Y Z b p K g h) (e : F.Adj i x) :
    hits F i Y ≤ miss F Y x := by
  have d : hits F i Y + hits F x Y ≤ Y.card := meet_bound F w.tf Y e
  rw [w.right.big] at d
  unfold miss
  omega

lemma sum_pair_region {f : Fin 23 → ℕ} (a : U ⊆ X) (d : V ⊆ X) (c : Disjoint U V)
    (one : ∀ i ∈ U, m ≤ f i) (two : ∀ i ∈ V, n ≤ f i) :
    U.card * m + V.card * n ≤ ∑ i ∈ X, f i := by
  have q := sum_sub_le (f := f) (union_subset a d)
  rw [sum_union c] at q
  exact (Nat.add_le_add (floor_sum one) (floor_sum two)).trans q

lemma Board.unshared (w : Board F C X Y Z b p K g h)
    (d : Disjoint (traceOn F i X) (traceOn F j X)) :
    hits F i X * hits F i Y + hits F j X * hits F j Y ≤ p := by
  rw [← w.missing]
  exact sum_pair_region (U := traceOn F i X) (V := traceOn F j X)
    inter_subset_right inter_subset_right d
    (fun _ s => w.blank (mem_trace.mp s).1) (fun _ s => w.blank (mem_trace.mp s).1)

lemma Board.area (w : Board F C X Y Z b p K g h) (i : Fin 23) :
    hits F i X * hits F i Y ≤ p := by
  rw [← w.missing]
  exact le_trans (floor_sum (I := traceOn F i X) (fun _ s => w.blank (mem_trace.mp s).1))
    (sum_sub_le inter_subset_right)

lemma Board.edge (w : Board F C X Y Z b p K g h) (e : F.Adj i j) :
    hits F i C + hits F j C ≤ 5 ∧ hits F i X + hits F j X ≤ 4 ∧
    hits F i Y + hits F j Y ≤ 4 ∧ hits F i X * hits F i Y + hits F j X * hits F j Y ≤ p := by
  exact ⟨(meet_bound F w.tf C e).trans w.nc.le,(meet_bound F w.tf X e).trans w.left.big.le,
    (meet_bound F w.tf Y e).trans w.right.big.le,w.unshared (traces_disjoint w.tf e X)⟩

lemma Board.compare (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) (d : F.degree i = 9) :
    let l := hits F i Z
    let x := hits F i X
    let y := hits F i Y
    let a := mass F (traceOn F i Z) C
    let u := mass F (traceOn F i Z) X
    let v := mass F (traceOn F i Z) Y
    8*(l+y) ≤ 11 + 2*(a+u+y*(4-x)) ∧ (l+y = 4 → 16 ≤ p+a+u+y*(4-x)) ∧
    8*(l+x) ≤ 11 + 2*(a+v+x*(4-y)) ∧ (l+x = 4 → 16 ≤ p+a+v+x*(4-y)) := by
  have a := w.left.compare i hi d
  have c := w.right.compare i hi d
  dsimp only at a c ⊢
  rw [mass_join' F _ w.left.sep] at a
  rw [mass_join' F _ w.right.sep] at c
  omega

lemma sum_eq_at_max {S : Finset (Fin 23)} {f : Fin 23 → ℕ} {u : ℕ}
    (hi : ∀ x ∈ S, f x ≤ u) (lo : S.card*u ≤ ∑ x ∈ S, f x) {z} (hz : z ∈ S) :
    f z = u := by
  by_contra fail
  have lt : (∑ x ∈ S, f x) < ∑ _x ∈ S, u :=
    sum_lt_sum hi ⟨z,hz,lt_of_le_of_ne (hi z hz) fail⟩
  rw [sum_const,smul_eq_mul] at lt
  omega

lemma sum_eq_at_min {S : Finset (Fin 23)} {f : Fin 23 → ℕ} {u : ℕ}
    (hi : ∀ x ∈ S, u ≤ f x) (lo : (∑ x ∈ S, f x) ≤ S.card*u) {z} (hz : z ∈ S) :
    f z = u := by
  by_contra fail
  have lt : (∑ _x ∈ S, u) < ∑ x ∈ S, f x :=
    sum_lt_sum hi ⟨z,hz,lt_of_le_of_ne (hi z hz) (Ne.symm fail)⟩
  rw [sum_const,smul_eq_mul] at lt
  omega

lemma Board.adj_cap (_w : Board F C X Y Z b p K g h) (_hi : i ∈ Z) (t : ℕ)
    (bound : ∀ j ∈ traceOn F i Z, 2 * hits F j C + hits F j X + hits F j Y ≤ t) :
    2 * mass F (traceOn F i Z) C + mass F (traceOn F i Z) X +
      mass F (traceOn F i Z) Y ≤ hits F i Z * t := by
  have d := cap_sum bound
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at d
  exact d

lemma Board.three (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) (d : F.degree i = 9)
    (a : hits F i C = 3) : False := by
  have z := w.high_low hi d
  have r := w.row i hi
  have x : hits F i X = 2 := by omega
  have y : hits F i Y = 2 := by omega
  have l : hits F i Z = 2 := by omega
  have t := w.compare hi d
  dsimp only at t
  rw [x,y,l] at t
  have c := w.adj_cap hi 6 (by
    intro j hj
    have e := w.edge (mem_trace.mp hj).1
    rw [x,y,a] at e
    have := w.five
    rcases (show hits F j X = 0 ∨ hits F j X = 1 ∨ hits F j X = 2 from by omega) with m|m|m <;>
      rw [m] at e ⊢ <;> omega)
  omega

lemma Board.three_neighbors (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) (d : F.degree i = 9)
    (pp : p ≤ 4) (a : hits F i C = 4) (x : hits F i X = 1) (y : hits F i Y = 1) :
    False := by
  let S := traceOn F i Z
  have l : hits F i Z = 3 := by have := w.row i hi; omega
  have t := w.compare hi d
  dsimp only at t
  rw [x,y,l] at t
  have small : ∀ j ∈ S, 2 * hits F j C + hits F j X + hits F j Y ≤ 6 := by
    intro j hj
    have e := w.edge (mem_trace.mp hj).1
    have r := w.row j (mem_trace.mp hj).2
    omega
  have r := w.adj_cap hi 6 small
  have c : S.card = 3 := l
  have k : S.card*6 ≤ ∑ j ∈ S, (2 * hits F j C + hits F j X + hits F j Y) := by
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,c]
    change 3*6 ≤ 2*mass F (traceOn F i Z) C + mass F (traceOn F i Z) X + mass F (traceOn F i Z) Y
    omega
  have parity : ∀ j ∈ S, hits F j C + hits F j X =
      2 * (1 + if hits F j X = 3 then 1 else 0) := by
    intro j hj
    have q := sum_eq_at_max small k hj
    have e := w.edge (mem_trace.mp hj).1
    rw [x,y,a] at e
    have := w.row j (mem_trace.mp hj).2
    by_cases v : hits F j X = 2
    · rw [v] at e
      omega
    split <;> omega
  have z := sum_congr rfl parity
  rw [sum_add_distrib,← mul_sum] at z
  change mass F (traceOn F i Z) C + mass F (traceOn F i Z) X = _ at z
  omega

lemma Board.two_neighbors (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) (d : F.degree i = 9)
    (pp : p ≤ 4) (a : hits F i C = 4) (x : hits F i X = 1) (y : hits F i Y = 2) :
    False := by
  have l : hits F i Z = 2 := by have := w.row i hi; omega
  have t := w.compare hi d
  dsimp only at t
  rw [x,y,l] at t
  have c := w.adj_cap hi 5 (by
    intro j hj
    have e := w.edge (mem_trace.mp hj).1
    rw [x,y,a] at e
    rcases (show hits F j Y = 0 ∨ hits F j Y = 1 ∨ hits F j Y = 2 from by omega) with m|m|m <;>
      rw [m] at e ⊢ <;> omega)
  omega

lemma Board.one_neighbor (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) (d : F.degree i = 9)
    (pp : p ≤ 4) (a : hits F i C = 4)
    (v : hits F i X = 1 ∧ hits F i Y = 3 ∨ hits F i X = 2 ∧ hits F i Y = 2) :
    False := by
  have l : hits F i Z = 1 := by have := w.row i hi; omega
  obtain ⟨j,e⟩ := card_eq_one.mp (show (traceOn F i Z).card = 1 from l)
  change traceOn F i Z = {j} at e
  have hj : j ∈ traceOn F i Z := by rw [e];simp
  have k := w.edge (mem_trace.mp hj).1
  have t := w.compare hi d
  dsimp only at t
  rw [l,e] at t
  simp only [mass,sum_singleton] at t
  have u : 2 ≤ hits F j X ∧ 1 ≤ hits F j Y := by
    rcases v with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] at t <;> omega
  have f := Nat.mul_le_mul u.1 u.2
  rcases v with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] at k <;> omega

lemma Board.four_no (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) (d : F.degree i = 9)
    (pp : p ≤ 4) (a : hits F i C = 4) (ord : hits F i X ≤ hits F i Y) :
    False := by
  have v := w.row i hi
  have u := w.high_low hi d
  by_cases q : hits F i Y = 1
  · exact w.three_neighbors hi d pp a (by omega) q
  by_cases s : hits F i X = 1 ∧ hits F i Y = 2
  · exact w.two_neighbors hi d pp a s.1 s.2
  exact w.one_neighbor hi d pp a (by omega)

lemma Board.hub (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) (d : F.degree i = 9) :
    4 ≤ hits F i C ∧ (p ≤ 4 → hits F i C = 5) := by
  have v := w.row i hi
  have u := w.high_low hi d
  have t := hits_le F i C
  have := w.nc
  have a : 4 ≤ hits F i C := by
    by_contra! no
    exact w.three hi d (by omega)
  refine ⟨a,?_⟩
  intro pp
  by_contra n
  rcases Nat.le_total (hits F i X) (hits F i Y) with f|f
  · exact w.four_no hi d pp (by omega) f
  exact w.rev.four_no hi d pp (by omega) f

lemma Board.nine_alone_aux (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) (d : F.degree i = 9)
    (pp : p ≤ 1) (ord : hits F i X ≤ hits F i Y) : hits F i Z = 0 := by
  have a := (w.hub hi d).2 (by omega)
  have link (j) (hj : j ∈ traceOn F i Z) :
      hits F j C = 0 ∧ hits F j X = 1 ∧ hits F i X = 0 := by
    have e := w.edge (mem_trace.mp hj).1
    have z : hits F j C = 0 := by omega
    obtain ⟨s,t⟩ := w.mixed (mem_trace.mp hj).2 z
    have m := Nat.mul_le_mul s t
    have r := Nat.mul_le_mul (Nat.le_refl (hits F j X)) t
    have x : hits F i X = 0 := by
      by_contra! no
      have k := Nat.mul_le_mul (show 1 ≤ hits F i X by omega) (show 1 ≤ hits F i Y by omega)
      omega
    exact ⟨z,by omega,x⟩
  by_contra! no
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
  have x := (link j hj).2.2
  have l := w.row i hi
  have vc := exact_mass (F := F) (S := traceOn F i Z) (T := C) (fun j hj => (link j hj).1)
  have vx := exact_mass (F := F) (S := traceOn F i Z) (T := X) (fun j hj => (link j hj).2.1)
  have t := w.compare hi d
  dsimp only at t
  rw [vc,vx,x] at t
  change (traceOn F i Z).card ≠ 0 at no
  unfold hits at l x a
  unfold hits at t
  unfold traceOn at t no
  omega

lemma Board.nine_alone (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) (d : F.degree i = 9)
    (pp : p ≤ 1) : hits F i Z = 0 := by
  rcases Nat.le_total (hits F i X) (hits F i Y) with e|e
  · exact w.nine_alone_aux hi d pp e
  exact w.rev.nine_alone_aux hi d pp e

/- The positive rows for either cut induce a bipartite graph. We
   first record the properties of a minimal obstruction. -/
def proper (F : SimpleGraph (Fin 23)) (S : Finset (Fin 23)) (f : Fin 23 → Prop) :=
  ∀ x ∈ S, ∀ y ∈ S, F.Adj x y → (f x ↔ ¬ f y)

def colored (F : SimpleGraph (Fin 23)) (S : Finset (Fin 23)) :=
  ∃ f, proper F S f

structure Critical (F : SimpleGraph (Fin 23)) (S : Finset (Fin 23)) : Prop where
  bad : ¬colored F S
  drop : ∀ i ∈ S, colored F (S.erase i)

omit [DecidableRel F.Adj] in
lemma critical_part (h : ¬colored F S) : ∃ T ⊆ S, Critical F T := by
  let L := S.powerset.filter fun T => ¬colored F T
  have v : S ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩
  obtain ⟨T,ht,d⟩ := exists_min_image L card ⟨S,v⟩
  obtain ⟨sub,no⟩ := mem_filter.mp ht
  refine ⟨T,mem_powerset.mp sub,no,?_⟩
  intro i hi
  by_contra z
  have m := d (T.erase i)
    (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sub)),z⟩)
  have := card_erase_add_one hi
  omega

omit [DecidableRel F.Adj] in
lemma Critical.nonempty (c : Critical F S) : S.Nonempty := by
  by_contra h
  exact c.bad ⟨fun _ => False,fun i hi => (h ⟨i,hi⟩).elim⟩

lemma Critical.two (c : Critical F S) (hi : i ∈ S) : 2 ≤ hits F i S := by
  by_contra! h
  obtain ⟨f,col⟩ := c.drop i hi
  let a := ¬ ∃ j ∈ traceOn F i S, f j
  have same (j) (hj : j ∈ S) (e : F.Adj i j) : a ↔ ¬ f j := by
    refine ⟨fun p q => p ⟨j,mem_trace.mpr ⟨e,hj⟩,q⟩,?_⟩
    rintro n ⟨k,hk,p⟩
    have d : k = j := card_le_one.mp (show (traceOn F i S).card ≤ 1 by
      change hits F i S ≤ 1
      omega) k hk j (mem_trace.mpr ⟨e,hj⟩)
    exact n (d ▸ p)
  apply c.bad
  refine ⟨fun j => if j = i then a else f j,?_⟩
  intro x hx y hy e
  change (if x = i then a else f x) ↔ ¬ (if y = i then a else f y)
  by_cases u : x = i
  · subst x
    rw [if_pos rfl,if_neg e.ne.symm]
    exact same y hy e
  by_cases t : y = i
  · subst y
    rw [if_pos rfl,if_neg e.ne]
    have d := same x hx e.symm
    exact ⟨fun p q => d.mp q p,fun r => Classical.byContradiction fun n => r (d.mpr n)⟩
  simp only [if_neg u,if_neg t]
  exact col x (mem_erase.mpr ⟨u,hx⟩) y (mem_erase.mpr ⟨t,hy⟩) e

omit [DecidableRel F.Adj] in
lemma Critical.oriented (c : Critical F S) (_hi : i ∈ S) (ha : x ∈ S)
    (_e : F.Adj i x) : ∃ f, proper F (S.erase x) f ∧ f i := by
  obtain ⟨f,col⟩ := c.drop x ha
  by_cases t : f i
  · exact ⟨f,col,t⟩
  refine ⟨fun j => ¬ f j,?_,t⟩
  intro j hj k hk b
  exact not_congr (col j hj k hk b)

def vote (a b c : Prop) := (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)

lemma vote_flip {a b c d e f : Prop} (h : a ↔ ¬ d) (i : b ↔ ¬ e) (j : c ↔ ¬ f) :
    vote a b c ↔ ¬ vote d e f := by
  rw [h,i,j]
  unfold vote
  tauto

omit [DecidableRel F.Adj] in
lemma strike {f : Fin 23 → Prop} (d : proper F (S.erase z) f)
    (hi : i ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (u : F.Adj i x) (v : F.Adj x y) (r : F.Adj i z)
    (a : x ≠ z) (f0 : f i) (tf : F.CliqueFree 3) : ¬ f x ∧ f y := by
  have xz := mem_erase.mpr ⟨a,hx⟩
  have yz : y ≠ z := fun e => common_free tf u r (e ▸ v)
  have nx := (d i (mem_erase.mpr ⟨r.ne,hi⟩) x xz u).mp f0
  exact ⟨nx,((d y (mem_erase.mpr ⟨yz,hy⟩) x xz v.symm).mpr nx)⟩

omit [DecidableRel F.Adj] in
lemma Critical.no_three (c : Critical F S) (tf : F.CliqueFree 3) (hi : i ∈ S)
    (hu : u ∈ S) (hv : v ∈ S) (hz : z ∈ S) (eu : F.Adj i u) (ev : F.Adj i v)
    (ez : F.Adj i z) (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z) : False := by
  obtain ⟨a,A,p⟩ := c.oriented hi hu eu
  obtain ⟨b,B,q⟩ := c.oriented hi hv ev
  obtain ⟨d,D,r⟩ := c.oriented hi hz ez
  let f := fun j => vote (a j) (b j) (d j)
  have step (x) (hx : x ∈ S) (y) (hy : y ∈ S) (e : F.Adj x y)
      (w : x = u ∨ x = v ∨ x = z) : ¬ f x ∧ f y := by
    rcases w with rfl|rfl|rfl
    · obtain ⟨j,k⟩ := strike B hi hx hy eu e ev uv q tf
      obtain ⟨l,m⟩ := strike D hi hx hy eu e ez uz r tf
      exact ⟨by simp [f,vote,j,l],Or.inr (Or.inr ⟨k,m⟩)⟩
    · obtain ⟨j,k⟩ := strike A hi hx hy ev e eu uv.symm p tf
      obtain ⟨l,m⟩ := strike D hi hx hy ev e ez vz r tf
      exact ⟨by simp [f,vote,j,l],Or.inr (Or.inl ⟨k,m⟩)⟩
    obtain ⟨j,k⟩ := strike A hi hx hy ez e eu uz.symm p tf
    obtain ⟨l,m⟩ := strike B hi hx hy ez e ev vz.symm q tf
    exact ⟨by simp [f,vote,j,l],Or.inl ⟨k,m⟩⟩
  apply c.bad
  refine ⟨f,?_⟩
  intro x hx y hy e
  by_cases a : x = u ∨ x = v ∨ x = z
  · have s := step x hx y hy e a
    exact iff_of_false s.1 (not_not.mpr s.2)
  by_cases b : y = u ∨ y = v ∨ y = z
  · have t := step y hy x hx e.symm b
    exact iff_of_true t.2 t.1
  push Not at a b
  exact vote_flip
    (A x (mem_erase.mpr ⟨a.1,hx⟩) y (mem_erase.mpr ⟨b.1,hy⟩) e)
    (B x (mem_erase.mpr ⟨a.2.1,hx⟩) y (mem_erase.mpr ⟨b.2.1,hy⟩) e)
    (D x (mem_erase.mpr ⟨a.2.2,hx⟩) y (mem_erase.mpr ⟨b.2.2,hy⟩) e)

lemma Critical.degree (c : Critical F S) (tf : F.CliqueFree 3) (hi : i ∈ S) :
    hits F i S = 2 := by
  have t := c.two hi
  by_contra v
  let A := traceOn F i S
  have k : 3 ≤ A.card := by change 3 ≤ hits F i S;omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have f := card_erase_add_one hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A.erase x).card by omega)
  have h := card_erase_add_one hy
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((A.erase x).erase y).card by omega)
  obtain ⟨yx,hy⟩ := mem_erase.mp hy
  obtain ⟨zy,j⟩ := mem_erase.mp hz
  obtain ⟨zx,hz⟩ := mem_erase.mp j
  obtain ⟨ex,sx⟩ := mem_trace.mp hx
  obtain ⟨ey,sy⟩ := mem_trace.mp hy
  obtain ⟨ez,sz⟩ := mem_trace.mp hz
  exact c.no_three tf hi sx sy sz ex ey ez yx.symm zx.symm zy.symm

lemma free_of_mass (z : mass F S S = 0) : indep F S := by
  intro i hi
  have t : hits F i S ≤ mass F S S := term_le_sum (f := fun j => hits F j S) hi
  exact (zero_iff F i S).mp (by omega)

lemma Critical.half (c : Critical F S) (tf : F.CliqueFree 3)
    (sub : I ⊆ S) (f : indep F I) : 2*I.card < S.card := by
  have v := ind_account F sub f
  have e : mass F S S = S.card * 2 := exact_mass (fun _ hx => c.degree tf hx)
  have d : mass F I S = I.card * 2 := exact_mass (fun _ hx => c.degree tf (sub hx))
  by_contra! h
  have t := free_of_mass (show mass F (S \ I) (S \ I) = 0 by omega)
  apply c.bad
  refine ⟨fun i => i ∈ I,?_⟩
  intro i hi j hj a
  exact ⟨fun u v => f i u j v a,fun no => by
    by_contra n
    exact t i (mem_sdiff.mpr ⟨hi,n⟩) j (mem_sdiff.mpr ⟨hj,no⟩) a⟩

lemma Critical.five (c : Critical F S) (tf : F.CliqueFree 3) : 5 ≤ S.card := by
  obtain ⟨x,hx⟩ := c.nonempty
  have m := c.half tf inter_subset_right (trace_ind tf x S)
  change 2*hits F x S < S.card at m
  rw [c.degree tf hx] at m
  exact m

lemma Critical.columns (c : Critical F S) (tf : F.CliqueFree 3) (T : Finset (Fin 23)) :
    2*mass F S T + T.card ≤ T.card*S.card := by
  have h (x) (_ : x ∈ T) : 2*hits F x S + 1 ≤ S.card :=
    c.half tf inter_subset_right (trace_ind tf x S)
  have z := cap_sum h
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one] at z
  rw [sym_mass]
  exact z

lemma Board.submass (w : Board F C X Y Z b p K g h) (s : S ⊆ Z) :
    2*mass F S Z ≤ 2*b + mass F S S := by
  have a := edge_split F (show Disjoint S (Z \ S) from
    disjoint_left.mpr fun _ m r => (mem_sdiff.mp r).2 m)
  rw [union_sdiff_of_subset s,w.inside] at a
  have := msplit' F S s
  omega

lemma Board.pos (w : Board F C X Y Z b p K g h) (hi : i ∈ Z)
    (t : 0 < profit F C Y i) :
    i ∈ normal F Z ∧ 5 ≤ hits F i Z + hits F i X + (8 - F.degree i) ∧
    9 ≤ 2 * (hits F i Z + hits F i X) + (8 - F.degree i) := by
  have r : i ∈ normal F Z :=
    mem_sdiff.mpr ⟨hi,fun v => t.ne' (w.high_low hi (mem_filter.mp v).2).2.2.2⟩
  rw [w.value] at t
  have := w.d_ord r
  have := w.row i hi
  exact ⟨r,by omega,by omega⟩

lemma Board.whole (w : Board F C X Y Z b p K g h) (s : S ⊆ Z)
    (r : S ⊆ normal F Z) :
    mass F S Z + mass F S C + mass F S X + mass F S Y + loss F S = S.card*8 := by
  unfold mass loss
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  exact trace_sum (by
    intro i hi
    have := w.d_ord (r hi)
    have := w.row i (s hi)
    omega)

lemma Board.five_positive (w : Board F C X Y Z b p K g h) (s : S ⊆ Z)
    (c : Critical F S) (pos : ∀ i ∈ S, 0 < profit F C Y i) :
    S.card = 5 ∧ 2+p ≤ (nines F Z).card ∧ (nines F Z).card ≤ 3 ∧
    mass F S Z + mass F S X + loss F S ≤ 23 + (nines F Z).card - p := by
  have r : S ⊆ normal F Z := fun i hi => (w.pos (s hi) (pos i hi)).1
  have z := w.submass s
  rw [show mass F S S = S.card * 2 from exact_mass (fun _ hx => c.degree w.tf hx)] at z
  have x := c.columns w.tf X
  rw [w.left.big] at x
  have l : loss F S ≤ loss F Z := sum_sub_le s
  have a := floor_sum (fun i hi => (w.pos (s hi) (pos i hi)).2.1)
  rw [sum_add_distrib,sum_add_distrib] at a
  change S.card*5 ≤ mass F S Z + mass F S X + loss F S at a
  have := card_le_card r
  have := w.bounds
  have := w.size
  have := c.five w.tf
  omega

lemma Board.isolates (w : Board F C X Y Z b p K g h) (pp : p ≤ 1) (i : Fin 23) (hi : i ∈ Z) :
    hits F i Z = hits F i (normal F Z) := by
  have d : hits F i (nines F Z) = 0 := (zero_iff F _ _).mpr (by
    intro j hj a
    obtain ⟨jz,jd⟩ := mem_filter.mp hj
    exact (zero_iff F j Z).mp (w.nine_alone jz jd pp) i hi a.symm)
  have f := intersect_add F i (show nines F Z ⊆ Z from filter_subset _ _)
  rw [d,zero_add] at f
  exact f.symm

lemma Board.positive_meets (w : Board F C X Y Z b p K g h) (s : S ⊆ Z)
    (c : Critical F S) (pos : ∀ i ∈ S, 0 < profit F C Y i)
    (x : i ∈ S) : 1 ≤ hits F i X := by
  obtain ⟨size,k,h9,m⟩ := w.five_positive s c pos
  have pp : p ≤ 1 := by omega
  have r : S ⊆ normal F Z := fun i hi => (w.pos (s hi) (pos i hi)).1
  have d := intersect_add F i r
  rw [c.degree w.tf x,← w.isolates pp i (s x)] at d
  have e := hits_le F i (normal F Z \ S)
  have j := card_split r
  have n := w.size
  let f := fun j => hits F j Z + hits F j X + (8 - F.degree j)
  have z : (S.erase i).card * 5 ≤ ∑ j ∈ S.erase i, f j :=
    floor_sum fun j hj => (w.pos (s (mem_of_mem_erase hj)) (pos j (mem_of_mem_erase hj))).2.1
  have l : f i + ∑ j ∈ S.erase i, f j = mass F S Z + mass F S X + loss F S := by
    rw [add_sum_erase _ _ x]
    unfold f
    rw [sum_add_distrib,sum_add_distrib]
  have := (w.pos (s x) (pos i x)).2.2
  have := card_erase_add_one x
  unfold f at l z
  omega

lemma Board.bip (w : Board F C X Y Z b p K g h) (s : S ⊆ Z)
    (pos : ∀ i ∈ S, 0 < profit F C Y i) : colored F S := by
  by_contra no
  obtain ⟨U,u,c⟩ := critical_part no
  have us := u.trans s
  have q (i) (hi : i ∈ U) := pos i (u hi)
  obtain ⟨size,k,h9,_⟩ := w.five_positive us c q
  have pp : p ≤ 1 := by omega
  have l : loss F U ≤ loss F Z := sum_sub_le us
  have z := w.submass us
  rw [show mass F U U = U.card * 2 from exact_mass (fun _ hx => c.degree w.tf hx)] at z
  have x := c.columns w.tf X
  have y := c.columns w.tf C
  rw [w.left.big] at x
  rw [w.nc] at y
  let T := U.filter fun i => 0 < hits F i Y
  have a (i) (hi : i ∈ U) : hits F i Y ≤ p := by
    have t := Nat.mul_le_mul (w.positive_meets us c q hi) (le_refl (hits F i Y))
    exact (by rw [one_mul] at t; exact t.trans (w.area i))
  have it : indep F T := by
    intro i hi j hj e
    obtain ⟨si,ti⟩ := mem_filter.mp hi
    obtain ⟨sj,tj⟩ := mem_filter.mp hj
    have b := Nat.mul_le_mul (w.positive_meets us c q si) ti
    have d := Nat.mul_le_mul (w.positive_meets us c q sj) tj
    have := w.edge e
    omega
  have f := c.half w.tf (show T ⊆ U from filter_subset _ _) it
  have e : mass F U Y = mass F T Y := by
    symm
    exact sum_subset (filter_subset _ _) (fun i hi t => Nat.eq_zero_of_not_pos
      (fun p => t (mem_filter.mpr ⟨hi,p⟩)))
  have v : mass F T Y ≤ T.card * 1 := cap_sum fun i hi => (a i (mem_filter.mp hi).1).trans pp
  have := w.whole us (fun i hi => (w.pos (us hi) (q i hi)).1)
  have := w.bounds
  omega

/- In a weighted independent set, one can insert all vertices whose
   weights exceed those of their whole neighborhoods. -/
abbrev nearSum (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (Z : Finset (Fin 23)) (f : Fin 23 → ℕ) (i : Fin 23) :=
  ∑ j ∈ traceOn F i Z, f j

abbrev excess (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (Z : Finset (Fin 23)) (f : Fin 23 → ℕ) (i : Fin 23) :=
  f i - nearSum F Z f i

lemma adjacent_weight {f : Fin 23 → ℕ} (hj : j ∈ Z) (e : F.Adj i j) :
    f j ≤ nearSum F Z f i := term_le_sum (mem_trace.mpr ⟨e,hj⟩)

lemma higher_free {f : Fin 23 → ℕ} (sub : T ⊆ Z)
    (a : ∀ i ∈ T, nearSum F Z f i < f i) : indep F T := by
  intro i hi j hj e
  have x := adjacent_weight (f := f) (sub hj) e
  have y := adjacent_weight (f := f) (sub hi) e.symm
  have := a i hi
  have := a j hj
  omega

lemma lost_weight {f : Fin 23 → ℕ} (s : S ⊆ Z)
    (z : ∀ i ∈ S, ∃ j ∈ T, F.Adj j i) :
    (∑ i ∈ S, f i) ≤ ∑ j ∈ T, nearSum F Z f j := by
  have q (i) (hi : i ∈ S) : f i ≤ ∑ j ∈ T, (if F.Adj j i then f i else 0) := by
    obtain ⟨j,hj,e⟩ := z i hi
    have d := term_le_sum (f := fun j => if F.Adj j i then f i else 0) hj
    rw [if_pos e] at d
    exact d
  refine (sum_le_sum q).trans ?_
  rw [sum_comm]
  refine sum_le_sum (fun j _ => ?_)
  rw [← sum_filter]
  exact sum_sub_le (fun _ hi => mem_trace.mpr ⟨(mem_filter.mp hi).2,s (mem_filter.mp hi).1⟩)

lemma shift_weight {f : Fin 23 → ℕ} (u : ∀ A ⊆ Z, indep F A → (∑ i ∈ A, f i) ≤ g)
    (s : S ⊆ Z) (t : T ⊆ Z) (d : Disjoint S T) (a : indep F S) :
    (∑ i ∈ S, f i) + (∑ j ∈ T, excess F Z f j) ≤ g := by
  let L := T.filter fun j => nearSum F Z f j < f j
  let R := S.filter fun i => ∃ j ∈ L, F.Adj j i
  have l : L ⊆ T := filter_subset _ _
  have r : R ⊆ S := filter_subset _ _
  have j := higher_free (f := f) (l.trans t) (fun _ hx => (mem_filter.mp hx).2)
  have no : ∀ i ∈ S \ R, ∀ j ∈ L, ¬ F.Adj i j := by
    intro i hi j hj e
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,j,hj,e.symm⟩)
  have k := u _ (union_subset (sdiff_subset.trans s) (l.trans t))
    (join_free (free_part a sdiff_subset) j no)
  rw [sum_union (d.mono sdiff_subset l)] at k
  have e : (∑ j ∈ T, excess F Z f j) = ∑ j ∈ L, excess F Z f j := by
    symm
    exact sum_subset l (fun x hx o => Nat.sub_eq_zero_of_le (le_of_not_gt
      (fun p => o (mem_filter.mpr ⟨hx,p⟩))))
  have m : (∑ j ∈ L, excess F Z f j) + (∑ j ∈ L, nearSum F Z f j) = ∑ j ∈ L, f j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ h => Nat.sub_add_cancel (mem_filter.mp h).2.le
  have v := lost_weight (F := F) (f := f) (T := L) (r.trans s) (fun _ hi => (mem_filter.mp hi).2)
  have y := sum_sdiff (f := f) r
  omega

lemma Board.bonus (w : Board F C X Y Z b p K g h) :
    (∑ i ∈ Z, (profit F C Y i + excess F Z (profit F C Y) i)) ≤ 2*g := by
  let f := profit F C Y
  let S := Z.filter fun i => 0 < f i
  have sub : S ⊆ Z := filter_subset _ _
  obtain ⟨col,d⟩ := w.bip sub fun i hi => (mem_filter.mp hi).2
  let A := S.filter col
  have a : A ⊆ S := filter_subset _ _
  have x : indep F A := by
    intro i hi j hj e
    exact (d i (a hi) j (a hj) e).mp (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have y : indep F (S \ A) := by
    intro i hi j hj e
    have si := (mem_sdiff.mp hi).1
    have sj := (mem_sdiff.mp hj).1
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨si,(d i si j sj e).mpr
      (fun z => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨sj,z⟩))⟩)
  have cut : ∀ T ⊆ Z, indep F T → (∑ i ∈ T, f i) ≤ g := w.left.pack
  have sep : Disjoint A (S \ A) :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hv).2 hu
  have q := shift_weight cut (a.trans sub) (sdiff_subset.trans sub) sep x
  have t := shift_weight cut (sdiff_subset.trans sub) (a.trans sub) sep.symm y
  have l := sum_sdiff (f := f) a
  have m := sum_sdiff (f := excess F Z f) a
  have e : (∑ i ∈ S, (f i + excess F Z f i)) = ∑ i ∈ Z, (f i + excess F Z f i) := by
    apply sum_subset sub
    intro i hi n
    have o : f i = 0 := Nat.eq_zero_of_not_pos fun p => n (mem_filter.mpr ⟨hi,p⟩)
    simp [excess,o]
  change (∑ i ∈ Z, (f i + excess F Z f i)) ≤ 2*g
  rw [← e,sum_add_distrib]
  omega

abbrev weight (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (i : Fin 23) :=
  profit F C Y i + excess F Z (profit F C Y) i +
    (profit F C X i + excess F Z (profit F C X) i)

abbrev expense (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (i : Fin 23) :=
  weight F C X Y Z i + 2*(hits F i C + (8 - F.degree i))

lemma Board.aggregate (w : Board F C X Y Z b p K g h) :
    (∑ i ∈ Z, weight F C X Y Z i) ≤ 2*(g+h) := by
  unfold weight
  rw [sum_add_distrib]
  have := w.bonus
  have := w.rev.bonus
  omega

lemma Board.bank (w : Board F C X Y Z b p K g h) (pp : p ≤ 4) :
    (∑ i ∈ normal F Z, expense F C X Y Z i) ≤ 8*(normal F Z).card := by
  have e : ∀ i ∈ nines F Z, expense F C X Y Z i = 10 := by
    intro i hi
    obtain ⟨u,v⟩ := mem_filter.mp hi
    obtain ⟨_,_,a,b⟩ := w.high_low u v
    have z := (w.hub u v).2 pp
    simp [expense,weight,excess,a,b,z,v]
  have z : (∑ i ∈ Z, expense F C X Y Z i) ≤ 64+2*(nines F Z).card := by
    have q := w.aggregate
    have := w.numbers
    unfold expense
    rw [sum_add_distrib,← mul_sum]
    have v : (∑ i ∈ Z, (hits F i C + (8 - F.degree i))) = mass F Z C + loss F Z :=
      sum_add_distrib
    rw [v]
    change (∑ i ∈ Z, weight F C X Y Z i) + 2*(mass F Z C + loss F Z) ≤ _
    omega
  have u := sum_sdiff (f := expense F C X Y Z) (show nines F Z ⊆ Z from filter_subset _ _)
  rw [trace_sum e] at u
  have := w.size
  unfold normal at *
  omega

lemma edge_exists (m : 0 < mass F S S) : ∃ i ∈ S, ∃ j ∈ S, F.Adj i j := by
  by_contra! no
  have := mass_zero F (show indep F S from no)
  omega

lemma hit_one {F : SimpleGraph (Fin 23)} [DecidableRel F.Adj] {i j}
    (a : F.Adj i j) : hits F i {j} = 1 :=
  (full_hits.mpr (by simpa using a) : hits F i {j} = _).trans (card_singleton _)

lemma remove_one (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (hi : i ∈ S) :
    mass F (S \ {i}) (S \ {i}) + 2 * hits F i S = mass F S S := by
  have a := ind_account F (singleton_subset_iff.mpr hi) (by simp [indep])
  rw [show mass F {i} S = hits F i S from sum_singleton _ _] at a
  exact a

lemma two_ends (hi : i ∈ S) (hj : j ∈ S) (e : F.Adj i j) :
    2 * (hits F i S + hits F j S) ≤ mass F S S + 2 := by
  have a := remove_one F hi
  have r : j ∈ S \ {i} := mem_sdiff.mpr ⟨hj,fun h => e.ne (mem_singleton.mp h).symm⟩
  have b := remove_one F r
  have c := intersect_add F j (singleton_subset_iff.mpr hi)
  rw [hit_one e.symm] at c
  omega

lemma hit_pos (a : F.Adj i j) (hj : j ∈ S) : 1 ≤ hits F i S :=
  card_pos.mpr ⟨j,mem_trace.mpr ⟨a,hj⟩⟩

lemma mantel (tf : F.CliqueFree 3)
    (bound : ∀ j k : ℕ, j+k=S.card → 2*(j*k) ≤ m) : mass F S S ≤ m := by
  rcases S.eq_empty_or_nonempty with z|n
  · simp [mass,z]
  obtain ⟨v,hv,q⟩ := exists_max_image S (fun i => hits F i S) n
  let I := traceOn F v S
  have sub : I ⊆ S := inter_subset_right
  have t := ind_account F sub (trace_ind tf v S)
  have a : mass F (S \ I) S ≤ (S \ I).card * I.card := cap_sum fun i hi => q i (mem_sdiff.mp hi).1
  have f := msplit F S sub
  have := bound _ _ (card_split sub)
  omega

lemma mantel6 (tf : F.CliqueFree 3) (le : S.card ≤ 6) : mass F S S ≤ 18 := by
  apply mantel tf
  intro j k v
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

lemma mantel5 (tf : F.CliqueFree 3) (le : S.card ≤ 5) : mass F S S ≤ 12 := by
  apply mantel tf
  intro j k v
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

lemma mantel4 (tf : F.CliqueFree 3) (le : S.card ≤ 4) : mass F S S ≤ 8 := by
  apply mantel tf
  intro j k v
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega)
    with rfl|rfl|rfl|rfl|rfl <;> omega

lemma mantel3 (tf : F.CliqueFree 3) (le : S.card ≤ 3) : mass F S S ≤ 4 := by
  apply mantel tf
  intro j k v
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega)
    with rfl|rfl|rfl|rfl <;> omega

lemma cap_one (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] {z : Fin 23} (hz : z ∈ S) :
    hits F z S < S.card := by
  refine card_lt_card (ssubset_def.mpr ⟨inter_subset_right,?_⟩)
  intro k
  exact F.loopless.irrefl z (mem_trace.mp (k hz)).1

lemma Board.contacts (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    5 ≤ hits F i C + mass F (traceOn F i Z) C := by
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

lemma Board.isolated (w : Board F C X Y Z b p K g h) (hi : i ∈ Z)
    (z : hits F i Z = 0) : hits F i C = 5 := by
  have a : traceOn F i Z = ∅ := card_eq_zero.mp z
  have t := w.contacts hi
  rw [a,show mass F ∅ C = 0 from sum_empty] at t
  have := hits_le F i C
  have := w.nc
  omega

lemma Board.within (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) (e : F.Adj i j) :
    j ∈ C ∪ X ∪ Y ∪ Z := by
  let V := C ∪ X ∪ Y ∪ Z
  have d : Disjoint (C ∪ X) Y := disjoint_union_left.mpr ⟨w.right.sep,w.xy⟩
  have t : Disjoint (C ∪ X ∪ Y) Z := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨w.cz,w.left.away⟩,w.right.away⟩
  have k : hits F i V = F.degree i := by
    unfold V
    rw [hit_join F i t,hit_join F i d,hit_join F i w.left.sep]
    have := w.row i hi
    omega
  have m : traceOn F i V = F.neighborFinset i := eq_of_subset_of_card_le
    inter_subset_left (by rw [card_neighborFinset_eq_degree];exact k.ge)
  have f : j ∈ traceOn F i V := m.symm ▸ (F.mem_neighborFinset _ _).mpr e
  exact (mem_trace.mp f).2

lemma Board.pure (w : Board F C X Y Z b p K g h) (hi : i ∈ Z)
    (y : hits F i Y = 0) : 4 ≤ hits F i X + mass F (traceOn F i Z) X := by
  have q : ∀ c ∈ X, 1 ≤ hits F c {i} + hits F c (traceOn F i Z) := by
    intro c hc
    by_cases a : F.Adj i c
    · have h := hit_pos a.symm (mem_singleton_self i)
      omega
    have ne : i ≠ c := fun z => disjoint_left.mp w.left.away hc (z ▸ hi)
    obtain ⟨j,e,v⟩ := w.sat i c ne a
    have jz : j ∈ Z := by
      rcases mem_union.mp (w.within hi e) with l | l
      · rcases mem_union.mp l with k | k
        · exact (w.left.free _ (mem_union_right _ hc) j k v).elim
        exact ((zero_iff F _ _).mp y j k e).elim
      exact l
    have t := hit_pos v (show j ∈ traceOn F i Z from mem_trace.mpr ⟨e,jz⟩)
    omega
  have t := floor_sum q
  rw [sum_add_distrib,w.left.big] at t
  change _ ≤ mass F X {i} + mass F X (traceOn F i Z) at t
  rw [sym_mass F X {i},sym_mass F X (traceOn F i Z),
    show mass F {i} X = hits F i X from sum_singleton _ _] at t
  exact t

lemma Board.pure_active (w : Board F C X Y Z b p K g h) (hi : i ∈ normal F Z)
    (y : hits F i Y = 0) : 0 < hits F i Z := by
  by_contra! h
  have m := (mem_sdiff.mp hi).1
  have t := w.pure m y
  have x : hits F i Z = 0 := by omega
  rw [show traceOn F i Z = ∅ from card_eq_zero.mp x,show mass F ∅ X = 0 from sum_empty] at t
  have := w.isolated m x
  have := w.row i m
  have := w.d_ord hi
  omega

lemma Board.on_nines (w : Board F C X Y Z b p K g h) (a : ∀ j ∈ nines F Z, hits F j Z = 0) :
    mass F (normal F Z) (normal F Z) = 2*b ∧
    ∀ i ∈ Z, hits F i Z = hits F i (normal F Z) := by
  have d (i) (hi : i ∈ Z) : hits F i Z = hits F i (normal F Z) := by
    have z : hits F i (nines F Z) = 0 := (zero_iff F _ _).mpr
      (fun j hj e => (zero_iff F _ _).mp (a j hj) _ hi e.symm)
    have t := intersect_add F i (show nines F Z ⊆ Z from filter_subset _ _)
    rw [z,zero_add] at t
    exact t.symm
  refine ⟨?_,d⟩
  have m := ind_account F (filter_subset _ _) w.high
  rw [w.inside,show mass F (nines F Z) Z = 0 from sum_eq_zero a] at m
  unfold normal
  omega

/- Small p, or at most one more vertex of degree nine. -/
structure Few (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (b p K g h : ℕ) : Prop
    extends Board F C X Y Z b p K g h where
  scarce : p ≤ 1 ∨ (nines F Z).card ≤ 1

lemma Few.flip (w : Few F C X Y Z b p K g h) : Few F C Y X Z b p K h g :=
  ⟨w.toBoard.rev,w.scarce⟩

lemma Few.big (w : Few F C X Y Z b p K g h) (pp : 2 ≤ p) :
    (nines F Z).card ≤ 1 ∧ K + loss F Z ≤ 7 ∧ b+p+loss F Z ≤ 11 := by
  have := w.scarce
  have := w.numbers
  have := w.fee
  omega

lemma Few.tight (w : Few F C X Y Z b p K g h) :
    p ≤ 3 ∧ K ≤ 7 ∧ 2*K + loss F Z ≤ 15 ∧ b ≤ 11 := by
  have := w.fee
  have := w.numbers
  have := w.twice
  have := w.size
  by_cases q : (nines F Z).card ≤ 1
  · omega
  have pp := w.scarce.resolve_right q
  have m := (w.on_nines (fun i hi =>
    w.nine_alone (mem_filter.mp hi).1 (mem_filter.mp hi).2 pp)).1
  have a := mantel6 w.tf (show (normal F Z).card ≤ 6 by omega)
  by_cases h : (nines F Z).card = 2
  · omega
  have d := mantel5 w.tf (show (normal F Z).card ≤ 5 by omega)
  omega

lemma Few.ordinary (w : Few F C X Y Z b p K g h) (_hi : i ∈ Z) (t : 0 < hits F i C) :
    traceOn F i Z ⊆ normal F Z := by
  intro j hj
  obtain ⟨e,jz⟩ := mem_trace.mp hj
  refine mem_sdiff.mpr ⟨jz,fun a => ?_⟩
  have c := (w.hub jz (mem_filter.mp a).2).2 (by have := w.tight;omega)
  have := w.edge e
  omega

lemma Board.adj_loss (_w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    8 - F.degree i + loss F (traceOn F i Z) ≤ loss F Z := by
  have j : i ∉ traceOn F i Z := fun h => (mem_trace.mp h).1.ne rfl
  have sub : insert i (traceOn F i Z) ⊆ Z := insert_subset hi inter_subset_right
  have h := sum_sub_le (f := fun z => 8 - F.degree z) sub
  rw [sum_insert j] at h
  exact h

lemma Board.neighbors (w : Board F C X Y Z b p K g h) (i : Fin 23) :
    2*(hits F i X * hits F i Y) + nearSum F Z (profit F C Y) i ≤ K ∧
    2*(hits F i X * hits F i Y) + nearSum F Z (profit F C X) i ≤ K ∧
    mass F (traceOn F i Z) Z ≤ b := by
  refine ⟨w.left.star i,?_,(w.count inter_subset_right (trace_ind w.tf i Z)).1⟩
  rw [Nat.mul_comm (hits F i X)]
  exact w.right.star i

lemma Board.neighbor_cap (w : Board F C X Y Z b p K g h) (e : F.Adj i j)
    (hj : j ∈ Z) :
    2*(hits F i X * hits F i Y) + profit F C Y j ≤ K ∧
    2*(hits F i X * hits F i Y) + profit F C X j ≤ K := by
  have t := w.neighbors i
  have := adjacent_weight (f := profit F C Y) hj e
  have := adjacent_weight (f := profit F C X) hj e
  omega

lemma Board.mixed_iff (_w : Board F C X Y Z b p K g h) (e : hits F i X * hits F i Y ≤ 1) :
    hits F i X = 0 ∨ hits F i Y = 0 ∨ (hits F i X = 1 ∧ hits F i Y = 1) := by
  by_cases a : hits F i X = 0
  · exact Or.inl a
  by_cases b : hits F i Y = 0
  · exact Or.inr (Or.inl b)
  have := Nat.mul_le_mul (show 1 ≤ hits F i X by omega) (le_refl (hits F i Y))
  have := Nat.mul_le_mul (le_refl (hits F i X)) (show 1 ≤ hits F i Y by omega)
  omega

lemma Few.one_one (w : Few F C X Y Z b p K g h) (hi : i ∈ Z)
    (d : F.degree i = 8) (a : hits F i C = 3) (x : hits F i X = 1) (y : hits F i Y = 1) :
    False := by
  let S := traceOn F i Z
  have n : S.card = 3 := by
    change hits F i Z = 3
    have := w.row i hi
    omega
  have f (j) (hj : j ∈ S) : hits F j Z + (8 - F.degree j) ≥ 3 := by
    have e := w.edge (mem_trace.mp hj).1
    have r := w.row j (mem_trace.mp hj).2
    have q := w.tight
    rw [x,y,a] at e
    by_cases t : hits F j X + hits F j Y = 4
    · rcases (show hits F j X = 1 ∨ hits F j X = 2 ∨ hits F j X = 3 by omega) with z|z|z <;>
        rw [z] at e <;> omega
    omega
  have m := floor_sum f
  rw [n,sum_add_distrib] at m
  change 3*3 ≤ mass F S Z + loss F S at m
  have k := w.neighbors i
  rw [x,y] at k
  have bk : mass F S Z ≤ b := k.2.2
  have l : loss F S ≤ loss F Z := sum_sub_le inter_subset_right
  have all (j) (hj : j ∈ S) : hits F j X = 0 ∨ hits F j Y = 0 := by
    have e := w.edge (mem_trace.mp hj).1
    rw [x,y,a] at e
    by_cases r : 2 ≤ p
    · have v := w.big r
      have u := sum_eq_at_min f (show (∑ j ∈ S, (hits F j Z + (8-F.degree j))) ≤ S.card*3 by
        rw [sum_add_distrib,n]
        change mass F S Z + loss F S ≤ _
        omega) hj
      have s := w.row j (mem_trace.mp hj).2
      have p := w.mixed_iff (i := j) (by omega)
      omega
    by_contra! no
    have := Nat.mul_le_mul (show 1 ≤ hits F j X by omega) (show 1 ≤ hits F j Y by omega)
    omega
  have t (j) (hj : j ∈ S) :
      4 ≤ profit F C Y j + profit F C X j + (8 - F.degree j) := by
    rw [w.value,w.toBoard.rev.value]
    have := all j hj
    have := w.edge (mem_trace.mp hj).1
    omega
  have v := floor_sum t
  rw [n,sum_add_distrib,sum_add_distrib] at v
  change 3*4 ≤ nearSum F Z (profit F C Y) i + nearSum F Z (profit F C X) i +
    loss F S at v
  have := w.tight
  omega

lemma Few.two_one (w : Few F C X Y Z b p K g h) (hi : i ∈ Z)
    (d : F.degree i = 8) (a : hits F i C = 3) (x : hits F i X = 2) (y : hits F i Y = 1) :
    False := by
  have v := w.neighbors i
  rw [x,y] at v
  have r := w.big (by have q := w.area i;rw [x,y] at q;omega)
  have f (j) (hj : j ∈ traceOn F i Z) :
      4 ≤ profit F C Y j + profit F C X j + 2*(8 - F.degree j) := by
    rw [w.value,w.toBoard.rev.value]
    have e := w.edge (mem_trace.mp hj).1
    rw [x,y] at e
    have := w.tight
    have := w.mixed_iff (i := j) (by omega)
    omega
  have t := floor_sum f
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at t
  change hits F i Z * 4 ≤ nearSum F Z (profit F C Y) i + nearSum F Z (profit F C X) i +
    2*loss F (traceOn F i Z) at t
  have := w.row i hi
  have := w.adj_loss hi
  omega

abbrev localBill (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y : Finset (Fin 23)) (i : Fin 23) :=
  profit F C Y i + profit F C X i + 2*(8 - F.degree i)

abbrev baseCost (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y : Finset (Fin 23)) (i : Fin 23) :=
  localBill F C X Y i + 2 * hits F i C

lemma cost_eq (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (C X Y Z : Finset (Fin 23))
    (i : Fin 23) : expense F C X Y Z i = baseCost F C X Y i +
      excess F Z (profit F C Y) i + excess F Z (profit F C X) i := by
  unfold expense weight baseCost localBill
  omega

lemma base_flip (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (C X Y : Finset (Fin 23))
    (i : Fin 23) : baseCost F C X Y i = baseCost F C Y X i := by
  unfold baseCost localBill
  omega

lemma Few.three_one (w : Few F C X Y Z b p K g h) (hi : i ∈ Z)
    (a : 2 ≤ hits F i C) (c : hits F i C ≤ 3) (x : hits F i X = 3) (y : hits F i Y = 1) :
    False := by
  have r := w.big (by have q := w.area i;rw [x,y] at q;omega)
  have f : hits F i Z ≠ 0 := fun q => by have := w.isolated hi q;omega
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero f)
  obtain ⟨e,jz⟩ := mem_trace.mp hj
  have k := w.edge e
  have t := w.neighbor_cap e jz
  rw [x,y] at k t
  rw [w.value,w.toBoard.rev.value] at t
  have u : 8 - F.degree j ≤ loss F Z := term_le_sum (f := fun z => 8 - F.degree z) jz
  have := w.tight
  have n : hits F j X = 0 ∨ hits F j Y = 0 :=
    Nat.mul_eq_zero.mp (by omega)
  omega

lemma fee_flip (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (C X Y Z : Finset (Fin 23))
    (i : Fin 23) : expense F C X Y Z i = expense F C Y X Z i := by
  unfold expense weight
  omega

lemma Few.cheap_ordered (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z)
    (ord : hits F i Y ≤ hits F i X) (low : baseCost F C X Y i < 8)
    (cap : K + expense F C X Y Z i ≤ 15) :
    hits F i X = 2 ∧ hits F i Y = 1 ∧ hits F i C = 2 ∧ 7 ≤ F.degree i := by
  have v := w.d_ord hi
  have iz := (mem_sdiff.mp hi).1
  have j := w.row i iz
  have z := w.tight
  have f := w.area i
  have u := w.neighbors i
  unfold baseCost localBill at low
  unfold expense weight excess at cap
  have v1 := w.value i
  have v2 := w.toBoard.rev.value i
  have y : hits F i Y = 1 := by
    by_contra n
    have d : 2 ≤ hits F i Y := by omega
    have := Nat.mul_le_mul (d.trans ord) d
    omega
  rw [y,mul_one] at f u
  by_cases a : hits F i X = 1
  · exact (w.one_one iz (by omega) (by omega) a y).elim
  by_cases b : hits F i X = 3
  · exact (w.three_one iz (by omega) (by omega) b y).elim
  have x : hits F i X = 2 := by omega
  by_cases c : hits F i C = 3
  · exact (w.two_one iz (by omega) c x y).elim
  omega

lemma Few.cheap (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z)
    (low : baseCost F C X Y i < 8)
    (cap : K + expense F C X Y Z i ≤ 15) :
    (hits F i X = 2 ∧ hits F i Y = 1 ∨ hits F i X = 1 ∧ hits F i Y = 2) ∧
    hits F i C = 2 ∧ 7 ≤ F.degree i := by
  rcases Nat.le_total (hits F i Y) (hits F i X) with r|r
  · obtain ⟨x,y,t⟩ := w.cheap_ordered hi r low cap
    exact ⟨Or.inl ⟨x,y⟩,t⟩
  rw [base_flip] at low
  rw [fee_flip] at cap
  obtain ⟨y,x,t⟩ := w.flip.cheap_ordered hi r low cap
  exact ⟨Or.inr ⟨x,y⟩,t⟩

/- Equality around a row which costs less than eight. -/
lemma Few.adj_min (w : Few F C X Y Z b p K g h) (e : F.Adj i j)
    (hj : j ∈ Z) (a : hits F i C = 2) (m : hits F i X * hits F i Y = 2) :
    2 ≤ localBill F C X Y j ∧ (localBill F C X Y j = 2 →
      hits F j C = 3 ∧ (F.degree j = 8 ∧
        ((hits F j X = 0 ∧ profit F C Y j = 0 ∧ profit F C X j = 2) ∨
         (hits F j Y = 0 ∧ profit F C Y j = 2 ∧ profit F C X j = 0)) ∨
        F.degree j = 7 ∧ hits F j X = 1 ∧ hits F j Y = 1 ∧
          profit F C Y j = 0 ∧ profit F C X j = 0)) := by
  have t := w.edge e
  have := w.tight
  have c : hits F j C ≤ 3 := by omega
  have d := w.mixed_iff (i := j) (by omega)
  have o : F.degree j ≤ 8 := by
    by_contra! h
    have := w.deg j
    have := (w.hub hj (by omega)).2 (by omega)
    omega
  have u := w.value j
  have s := w.toBoard.rev.value j
  unfold localBill
  rcases d with x|y|⟨x,y⟩
  · have l : 2 ≤ profit F C X j + (8 - F.degree j) := by omega
    exact ⟨by omega,fun hl => ⟨by omega,Or.inl ⟨by omega,
      Or.inl ⟨x,by omega,by omega⟩⟩⟩⟩
  · have l : 2 ≤ profit F C Y j + (8 - F.degree j) := by omega
    exact ⟨by omega,fun hl => ⟨by omega,Or.inl ⟨by omega,
      Or.inr ⟨y,by omega,by omega⟩⟩⟩⟩
  have r : F.degree j ≤ 7 ∨ hits F j C ≤ 2 := by
    by_contra! h
    exact w.one_one hj (by omega) (by omega) x y
  exact ⟨by omega,fun hl => ⟨by omega,Or.inr ⟨by omega,x,y,by omega,by omega⟩⟩⟩

lemma sum_even {f : Fin 23 → ℕ} (a : ∀ i ∈ S, f i = 0 ∨ f i = 2) :
    (∑ i ∈ S, f i) = 2 * (S.filter fun i => f i = 2).card := by
  rw [← sum_top, mul_sum]
  exact sum_congr rfl fun i hi => by split <;> have := a i hi <;> omega

lemma Few.adj_exact (w : Few F C X Y Z b p K g h) (hi : i ∈ Z)
    (a : hits F i C = 2) (d : 7 ≤ F.degree i) (o : F.degree i ≤ 8)
    (x : hits F i X = 2) (y : hits F i Y = 1) :
    K = 6 ∧ loss F Z = 1 ∧ (nines F Z).card = 1 ∧
    nearSum F Z (profit F C Y) i = 2 ∧ nearSum F Z (profit F C X) i = 2 ∧
    (∀ j ∈ traceOn F i Z, localBill F C X Y j = 2) := by
  let S := traceOn F i Z
  have ar := w.area i
  rw [x,y] at ar
  have v := w.big (by omega)
  have m : hits F i X * hits F i Y = 2 := by rw [x,y]
  have s (j) (hj : j ∈ S) := w.adj_min (mem_trace.mp hj).1 (mem_trace.mp hj).2 a m
  have l (j) (hj : j ∈ S) := (s j hj).1
  have ee : (∑ j ∈ S, localBill F C X Y j) =
      nearSum F Z (profit F C Y) i + nearSum F Z (profit F C X) i + 2*loss F S := by
    unfold localBill
    rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  have b1 := w.adj_loss hi
  change 8 - F.degree i + loss F S ≤ _ at b1
  have b2 := w.neighbors i
  rw [m] at b2
  have n : S.card + 5 = F.degree i := by
    change hits F i Z + 5 = _
    have := w.row i hi
    omega
  have := w.numbers
  have lo := floor_sum l
  have eq (j) (hj : j ∈ S) := sum_eq_at_min l (by omega) hj
  have first : nearSum F Z (profit F C Y) i = 2 *
      (S.filter fun j => profit F C Y j = 2).card :=
    sum_even (S := S) (f := profit F C Y) fun j hj => by
      have := (s j hj).2 (eq j hj)
      omega
  by_cases q : K = 4
  · have u := w.twice
    have p0 := w.tight
    have hh : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨j,hj⟩ := hh
    have r := (s j hj).2 (eq j hj)
    have c := w.edge (mem_trace.mp hj).1
    have aj := adjacent_weight (f := profit F C Y) (mem_trace.mp hj).2 (mem_trace.mp hj).1
    have bj := adjacent_weight (f := profit F C X) (mem_trace.mp hj).2 (mem_trace.mp hj).1
    by_cases f : hits F j X = 1 ∧ hits F j Y = 1
    · rw [f.1,f.2] at c
      omega
    omega
  exact ⟨by omega,by omega,by omega,by omega,by omega,eq⟩

lemma Board.mixed_width (w : Board F C X Y Z b p K g h) (e : F.Adj i j)
    (hi : i ∈ Z) (x : hits F j X = 1) (y : hits F j Y = 1) (pp : p ≤ 3) :
    hits F i X + hits F i Y ≤ 3 := by
  have t := w.edge e
  have := w.row i hi
  rw [x,y] at t
  by_contra! no
  rcases (show hits F i X = 1 ∨ hits F i X = 2 ∨ hits F i X = 3 by omega) with z|z|z <;>
    rw [z] at t <;> omega

lemma no_single {f : Fin 23 → ℕ} (a : ∀ i ∈ S, f i ≠ 1) : (∑ i ∈ S, f i) ≠ 1 := by
  intro t
  have c : ∀ i ∈ S, f i = 0 := by
    intro i hi
    have := term_le_sum (f := f) hi
    have := a i hi
    omega
  have := sum_eq_zero c
  omega

lemma Board.no_leftover (w : Board F C X Y Z b p K g h)
    (hi : i ∈ Z) (n : hits F i Z = 3)
    (top : mass F (traceOn F i Z) Z = 7) (bb : b = 7) (dd : loss F Z = 1)
    (a : ∀ r ∈ traceOn F i Z, hits F r C = 3)
    (hj : j ∈ traceOn F i Z) (d : F.degree j = 7)
    (x : hits F j X = 1) (y : hits F j Y = 1) (pp : p ≤ 3) : False := by
  let T := traceOn F i Z
  let U := Z \ T
  have sub : T ⊆ Z := inter_subset_right
  have total : mass F Z Z = 14 := by rw [w.inside,bb]
  have t : mass F T Z = 7 := top
  have size : T.card = 3 := n
  have fr : indep F U := by
    have q := ind_account F sub (trace_ind w.tf i Z)
    apply free_of_mass
    change mass F U U + 2 * mass F T Z = _ at q
    omega
  have side (l) (hl : l ∈ U) :
      8 ≤ F.degree l ∧ hits F l Z ≤ 3 ∧ (1 ≤ hits F l Z → hits F l C ≤ 2) := by
    obtain ⟨lz,lt⟩ := mem_sdiff.mp hl
    have ne : l ≠ j := fun z => lt (z.symm ▸ hj)
    have r := pair_sum_le (f := fun z => 8-F.degree z) (sub hj) lz ne
    change _ + _ ≤ loss F Z at r
    have q := intersect_add F l sub
    rw [indep_hits F fr hl] at q
    have := hits_le F l T
    refine ⟨by omega,by omega,?_⟩
    intro pos
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < hits F l T by omega)
    have := w.edge (mem_trace.mp hk).1
    have := a k (mem_trace.mp hk).2
    omega
  have iu : i ∈ U := mem_sdiff.mpr ⟨hi,fun hh => (mem_trace.mp hh).1.ne rfl⟩
  have jz := (mem_trace.mp hj).2
  have rel := (mem_trace.mp hj).1
  have two : hits F j Z = 2 := by
    have := w.row j jz
    have := a j hj
    omega
  have kj := intersect_add F j (singleton_subset_iff.mpr hi)
  rw [hit_one rel.symm] at kj
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < hits F j (Z \ {i}) by omega)
  obtain ⟨e,kc⟩ := mem_trace.mp hk
  obtain ⟨kz,ki⟩ := mem_sdiff.mp kc
  have ku : k ∈ U :=
    mem_sdiff.mpr ⟨kz,fun h => trace_ind w.tf i Z j hj k h e⟩
  have kn : hits F k Z = 3 := by
    have f := side k ku
    have := f.2.2 (hit_pos e.symm jz)
    have := w.row k kz
    have := w.mixed_width e.symm kz x y pp
    omega
  have kni : k ∈ U.erase i := mem_erase.mpr ⟨fun h => ki (mem_singleton.mpr h),ku⟩
  have eq := msplit F Z sub
  change mass F U Z + mass F T Z = mass F Z Z at eq
  have ms : mass F U Z = 7 := by omega
  unfold mass at ms
  rw [← add_sum_erase _ _ iu,← add_sum_erase _ _ kni] at ms
  apply no_single (S := (U.erase i).erase k) (f := fun x => hits F x Z) _ (by omega)
  intro z hz h
  have sz := (mem_erase.mp (mem_erase.mp hz).2).2
  have f := side z sz
  have := f.2.2 h.ge
  have := w.row z (mem_sdiff.mp sz).1
  omega

lemma Few.exact_seven (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z)
    (a : hits F i C = 2) (d : 7 ≤ F.degree i)
    (x : hits F i X = 2) (y : hits F i Y = 1) :
    K = 6 ∧ loss F Z = 1 ∧ (nines F Z).card = 1 ∧ F.degree i = 7 := by
  have iz := (mem_sdiff.mp hi).1
  obtain ⟨k,dd,rn,t,u,all⟩ := w.adj_exact iz a d (w.d_ord hi) x y
  refine ⟨k,dd,rn,?_⟩
  let T := traceOn F i Z
  have full (j) (hj : j ∈ T) := (w.adj_min (mem_trace.mp hj).1 (mem_trace.mp hj).2
    a (by rw [x,y])).2 (all j hj)
  have f (j) (hj : j ∈ T) : 4 + profit F C Y j ≤ 2 * hits F j Z := by
    have := full j hj
    have := w.edge (mem_trace.mp hj).1
    have := w.row j (mem_trace.mp hj).2
    omega
  by_contra n
  have s : T.card = 3 := by
    change hits F i Z = _
    have := w.d_ord hi
    have := w.row i iz
    omega
  have ex : ∃ j ∈ T, F.degree j = 7 := by
    by_contra! no
    have pos (j) (hj : j ∈ T) : 2 ≤ profit F C Y j + profit F C X j := by
      have := full j hj
      have := no j hj
      omega
    have lo := floor_sum pos
    rw [sum_add_distrib,s] at lo
    change 3*2 ≤ nearSum F Z (profit F C Y) i + nearSum F Z (profit F C X) i at lo
    omega
  obtain ⟨j,hj,dj⟩ := ex
  have j1 := full j hj
  have jx : hits F j X = 1 := by omega
  have jy : hits F j Y = 1 := by omega
  have e := w.edge (mem_trace.mp hj).1
  rw [x,y,jx,jy] at e
  have pp := w.tight
  have bb : b = 7 := by have := w.fee;omega
  have top : mass F (traceOn F i Z) Z = 7 := by
    have sum := sum_le_sum f
    rw [sum_add_distrib,sum_const,smul_eq_mul,s,← mul_sum] at sum
    change 3*4 + nearSum F Z (profit F C Y) i ≤ 2*mass F (traceOn F i Z) Z at sum
    have := w.neighbors i
    omega
  exact w.no_leftover iz s top bb dd (fun l hl => (full l hl).1) hj dj jx jy pp.1

lemma Few.discount (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z)
    (low : baseCost F C X Y i < 8)
    (cap : K + expense F C X Y Z i ≤ 15) :
    K = 6 ∧ loss F Z = 1 ∧ (nines F Z).card = 1 ∧ F.degree i = 7 ∧
    baseCost F C X Y i = 7 := by
  obtain ⟨q,a,d⟩ := w.cheap hi low cap
  have p : K = 6 ∧ loss F Z = 1 ∧ (nines F Z).card = 1 ∧ F.degree i = 7 := by
    rcases q with ⟨x,y⟩|⟨x,y⟩
    · exact w.exact_seven hi a d x y
    exact w.flip.exact_seven hi a d y x
  have av : baseCost F C X Y i = 7 := by
    unfold baseCost localBill
    rw [w.value,w.toBoard.rev.value]
    omega
  exact ⟨p.1,p.2.1,p.2.2.1,p.2.2.2,av⟩

lemma Few.overrun (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z)
    (over : 8 < expense F C X Y Z i) :
    expense F C X Y Z i ≤ 9 ∧ K = 6 ∧ F.degree i = 8 := by
  let S := normal F Z
  let f := expense F C X Y Z
  have tight := w.tight
  have total : (∑ j ∈ S, f j) ≤ 8 * S.card := w.bank (by omega)
  have ex : ∃ j ∈ S, f j < 8 := by
    by_contra! no
    have := sum_eq_at_min no (by rw [Nat.mul_comm]; exact total) hi
    exact (Nat.ne_of_gt over) this
  have disc (j) (hj : j ∈ S) (l : f j < 8) :
      K = 6 ∧ loss F Z = 1 ∧ F.degree j = 7 ∧ f j = 7 := by
    change expense F C X Y Z j < _ at l
    have := cost_eq F C X Y Z j
    have := w.discount hj (by omega) (by omega)
    unfold f
    omega
  obtain ⟨j,hj,l⟩ := ex
  have dj := disc j hj l
  have diff : i ≠ j := by
    rintro rfl
    exact (Nat.not_lt_of_ge over.le) l
  have sep := pair_sum_le (f := fun z => 8 - F.degree z) (mem_sdiff.mp hj).1
    (mem_sdiff.mp hi).1 diff
  change _ + _ ≤ loss F Z at sep
  have res (j) (hj : j ∈ S.erase i) : 8 ≤ f j + (8 - F.degree j) := by
    by_cases q : f j < 8
    · have := disc j (mem_erase.mp hj).2 q
      omega
    omega
  have z := floor_sum res
  rw [sum_add_distrib] at z
  have u : loss F (S.erase i) ≤ loss F Z :=
    sum_sub_le ((erase_subset i S).trans sdiff_subset)
  change _ ≤ (∑ x ∈ S.erase i, f x) + loss F (S.erase i) at z
  have eq : (S.erase i).card + 1 = S.card := card_erase_add_one hi
  rw [← add_sum_erase S f hi] at total
  have o := w.d_ord hi
  change f i ≤ _ ∧ _
  omega

lemma Few.balanced (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z) :
    baseCost F C X Y i ≤ 8 ∧ K + expense F C X Y Z i ≤ 15 ∧
    excess F Z (profit F C Y) i ≤ 1 ∧ K + excess F Z (profit F C Y) i ≤ 7 := by
  have u := w.tight
  have a := cost_eq F C X Y Z i
  have top : expense F C X Y Z i ≤ 9 ∧ K + expense F C X Y Z i ≤ 15 ∧
      (expense F C X Y Z i = 9 → F.degree i = 8) := by
    by_cases q : 8 < expense F C X Y Z i
    · have := w.overrun hi q
      omega
    omega
  have le : baseCost F C X Y i ≤ 8 := by
    by_contra! fail
    have d := top.2.2 (by omega)
    have c : baseCost F C X Y i = 9 := by omega
    unfold baseCost localBill at c
    rw [w.value,w.toBoard.rev.value,d] at c
    omega
  by_cases v : baseCost F C X Y i < 8
  · have := w.discount hi v top.2.1
    have := w.cheap hi v top.2.1
    have r : profit F C Y i ≤ 1 := by rw [w.value]; omega
    have s : excess F Z (profit F C Y) i ≤ 1 := (Nat.sub_le _ _).trans r
    omega
  omega

lemma Few.positive (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z) :
    hits F i C ≤ 4 ∧ 0 < hits F i Z := by
  have a := (w.balanced hi).1
  unfold baseCost at a
  refine ⟨by omega,?_⟩
  by_contra! n
  have := w.isolated (mem_sdiff.mp hi).1 (by omega)
  omega

lemma Few.straight (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z)
    (y : hits F i Y = 0) :
    F.degree i = 8 ∧ 4 ≤ hits F i X + hits F i C ∧
    profit F C X i = 0 ∧ profit F C Y i + 2*hits F i C = 8 := by
  have t := (w.balanced hi).1
  unfold baseCost localBill at t
  rw [w.value,w.toBoard.rev.value] at t
  rw [w.value,w.toBoard.rev.value]
  have := w.d_ord hi
  omega

lemma Few.pure_width (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z)
    (y : hits F i Y = 0) : hits F i X ≤ 3 := by
  have iz := (mem_sdiff.mp hi).1
  have a := w.straight hi y
  have pos := w.positive hi
  have r := w.row i iz
  have := w.right.sees i iz
  by_contra! no
  have sub := w.ordinary iz (show 0 < hits F i C by omega)
  have z : nearSum F Z (profit F C Y) i = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have := w.edge (mem_trace.mp hj).1
    exact (w.flip.straight (sub hj) (by omega)).2.2.1
  have v := (w.balanced hi).2.2.1
  unfold excess at v
  omega

lemma Few.pure_large (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z)
    (y : hits F i Y = 0) : 2 ≤ hits F i C := by
  have iz := (mem_sdiff.mp hi).1
  have st := w.straight hi y
  have wid := w.pure_width hi y
  have t := w.tight
  by_contra! no
  have sub := w.ordinary iz (show 0 < hits F i C by omega)
  let T := traceOn F i Z
  have e (j) (hj : j ∈ T) :
      (profit F C Y j = 0 ∨ profit F C Y j = 2) ∧ 2 * profit F C Y j ≤ hits F j Z := by
    obtain ⟨eq,jz⟩ := mem_trace.mp hj
    have q := w.neighbor_cap eq.symm iz
    have p0 := Nat.mul_eq_zero.mp (show hits F j X * hits F j Y = 0 by omega)
    rcases p0 with x|z
    · have h := w.flip.straight (sub hj) x
      omega
    have a := w.straight (sub hj) z
    have := w.row j jz
    have := w.edge eq
    omega
  have ev : nearSum F Z (profit F C Y) i =
      2 * (T.filter fun j => profit F C Y j = 2).card :=
    sum_even (S := T) (f := profit F C Y) (fun j hj => (e j hj).1)
  have f := sum_le_sum (fun j (hj : j ∈ T) => (e j hj).2)
  rw [← mul_sum] at f
  change 2 * nearSum F Z (profit F C Y) i ≤ mass F (traceOn F i Z) Z at f
  have := w.neighbors i
  have ex := (w.balanced hi).2.2.1
  unfold excess at ex
  omega

lemma Few.mixed_large (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z)
    (y : 1 ≤ hits F i Y) (ord : hits F i Y ≤ hits F i X) :
    2 ≤ hits F i C ∧ hits F i X ≤ 2 ∧ hits F i Y = 1 := by
  have iz := (mem_sdiff.mp hi).1
  have r := w.row i iz
  have pos := w.positive hi
  have ar := w.area i
  have t := w.tight
  have v := w.balanced hi
  have u := w.neighbors i
  have d := w.d_ord hi
  have c := cost_eq F C X Y Z i
  have y1 : hits F i Y = 1 := by
    by_contra n
    have d : 2 ≤ hits F i Y := by omega
    have := Nat.mul_le_mul (d.trans ord) d
    omega
  rw [y1,mul_one] at ar u
  have large : 2 ≤ hits F i C := by
    by_contra! no
    have be : baseCost F C X Y i = 8 := by
      by_contra n
      have := w.cheap hi (by omega) v.2.1
      omega
    have a1 := w.value i
    have a2 := w.toBoard.rev.value i
    have q : K + excess F Z (profit F C Y) i + (8 - F.degree i) ≤ 7 ∨
        hits F i X = 1 := by
      by_cases x : hits F i X = 1
      · exact Or.inr x
      have l := w.big (by omega)
      have := term_le_sum (f := fun z => 8-F.degree z) iz
      change 8 - F.degree i ≤ loss F Z at this
      left
      by_cases f : 8 < expense F C X Y Z i
      · have := w.overrun hi f
        omega
      omega
    unfold excess at q
    unfold baseCost localBill at be
    omega
  by_cases x : hits F i X = 3
  · exact (w.three_one iz large (by omega) x y1).elim
  omega

lemma Few.axis (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z) :
    2 ≤ hits F i C ∧ hits F i X + hits F i Y ≤ 3 := by
  by_cases y : hits F i Y = 0
  · have := w.pure_width hi y
    have := w.pure_large hi y
    omega
  by_cases x : hits F i X = 0
  · have := w.flip.pure_width hi x
    have := w.flip.pure_large hi x
    omega
  rcases Nat.le_total (hits F i Y) (hits F i X) with r|r
  · have := w.mixed_large hi (by omega) r
    omega
  have := w.flip.mixed_large hi (by omega) r
  omega

lemma Few.middle (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z) :
    2 ≤ hits F i C ∧ hits F i C ≤ 3 ∧ hits F i X + hits F i Y ≤ 3 ∧
    2 ≤ hits F i Z + (8 - F.degree i) := by
  have iz := (mem_sdiff.mp hi).1
  obtain ⟨j,hj⟩ := card_pos.mp (w.positive hi).2
  have a := w.axis hi
  have jn := w.ordinary iz (by omega) hj
  have := w.axis jn
  have := w.edge (mem_trace.mp hj).1
  have := w.row i iz
  omega

lemma Few.high_iso (w : Few F C X Y Z b p K g h) (hi : i ∈ nines F Z) :
    hits F i Z = 0 := by
  obtain ⟨iz,d⟩ := mem_filter.mp hi
  have a := (w.hub iz d).2 (by have := w.tight;omega)
  apply (zero_iff F _ _).mpr
  intro j hj e
  have jn := w.ordinary iz (by omega) (mem_trace.mpr ⟨e,hj⟩)
  have := w.axis jn
  have := w.edge e
  omega

lemma filter_adj (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S : Finset (Fin 23))
    (i : Fin 23) : (S.filter fun j => F.Adj i j) = traceOn F i S := by
  ext j
  rw [mem_filter,mem_trace,and_comm]

lemma near_eq (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (T : Finset (Fin 23))
    (f : Fin 23 → ℕ) (i : Fin 23) :
    nearSum F T f i = ∑ j ∈ T, (if F.Adj i j then f j else 0) := by
  rw [← sum_filter,filter_adj]

lemma sum_near (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (S T : Finset (Fin 23)) (f : Fin 23 → ℕ) :
    (∑ i ∈ S, nearSum F T f i) = ∑ j ∈ T, hits F j S * f j := by
  simp_rw [near_eq]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h (i) : (if F.Adj i j then f j else 0) = (if F.Adj j i then f j else 0) :=
    if_congr ⟨Adj.symm,Adj.symm⟩ rfl rfl
  simp_rw [h]
  rw [← sum_filter,filter_adj,sum_const,smul_eq_mul]

lemma Board.covered (w : Board F C X Y Z b p K g h) :
    p ≤ ∑ j ∈ Z, hits F j X * hits F j Y := by
  have t (x) (hx : x ∈ X) :
      miss F Y x ≤ nearSum F Z (fun j => hits F j Y) x := by
    have q (y) (hy : y ∈ Y) :
        1 ≤ hits F y {x} + hits F y (traceOn F x Z) := by
      by_cases a : F.Adj x y
      · rw [hit_one a.symm]
        omega
      obtain ⟨z,hz,c,d⟩ := w.cover x hx y hy a
      have := hit_pos d (show z ∈ traceOn F x Z from mem_trace.mpr ⟨c,hz⟩)
      omega
    have v := floor_sum q
    rw [sum_add_distrib,w.right.big] at v
    change 4 * 1 ≤ mass F Y {x} + mass F Y (traceOn F x Z) at v
    rw [sym_mass F Y {x},sym_mass F Y (traceOn F x Z),
      show mass F {x} Y = hits F x Y from sum_singleton _ _] at v
    change 4 - hits F x Y ≤ mass F (traceOn F x Z) Y
    omega
  rw [← w.missing]
  have z := sum_le_sum t
  rw [sum_near] at z
  exact z

lemma Few.high_pure (w : Few F C X Y Z b p K g h) (hi : i ∈ nines F Z)
    (pp : p ≤ 2) :
    hits F i X * hits F i Y = 0 := by
  obtain ⟨iz,d⟩ := mem_filter.mp hi
  have e := w.high_iso hi
  have a := w.isolated iz e
  have := w.row i iz
  have m := w.area i
  rcases (show hits F i X = 0 ∨ hits F i X = 4 ∨ hits F i X = 1 ∨
      hits F i X = 2 ∨ hits F i X = 3 by omega) with x|x|x|x|x <;>
    rw [x] at m ⊢ <;> omega

abbrev thin (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y Z : Finset (Fin 23)) :=
  (normal F Z).filter fun i => hits F i X + hits F i Y ≤ 2

lemma Few.small_set (w : Few F C X Y Z b p K g h) :
    6*(normal F Z).card + 2*(thin F X Y Z).card ≤ 5*b + 3*loss F Z := by
  let R := normal F Z
  let L := R.filter fun i => hits F i C = 3
  have sub : R ⊆ Z := sdiff_subset
  have ls : L ⊆ R := filter_subset _ _
  have bound : 2*L.card ≤ b + loss F Z := by
    have ind : indep F L := by
      intro i hi j hj e
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      have := w.edge e
      omega
    have z := (w.count (ls.trans sub) ind).1
    have r (i) (hi : i ∈ L) := (w.middle (ls hi)).2.2.2
    have q := floor_sum r
    rw [sum_add_distrib] at q
    change L.card * 2 ≤ mass F L Z + loss F L at q
    have d : loss F L ≤ loss F Z := sum_sub_le (ls.trans sub)
    omega
  have all (i) (hi : i ∈ R) :
      3 + (if hits F i X + hits F i Y ≤ 2 then 1 else 0) ≤
      hits F i Z + (8-F.degree i) + (if hits F i C = 3 then 1 else 0) := by
    have := w.middle hi
    have := w.row i (sub hi)
    split <;> split <;> omega
  have sum := sum_le_sum all
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_top,sum_add_distrib,sum_top,
    sum_add_distrib] at sum
  change R.card*3 + (thin F X Y Z).card ≤ mass F R Z + loss F R + L.card at sum
  have d : loss F R ≤ loss F Z := sum_sub_le sub
  have t : mass F R Z ≤ mass F Z Z := sum_sub_le sub
  have := w.inside
  change 6*R.card + _ ≤ _
  omega

lemma Few.big_two (w : Few F C X Y Z b p K g h) (pp : 2 ≤ p) :
    p = 2 ∧ (nines F Z).card = 1 ∧ loss F Z + (thin F X Y Z).card ≤ 1 := by
  have := w.big pp
  have := w.small_set
  have := w.size
  omega

lemma Few.has_double (w : Few F C X Y Z b p K g h) (pp : 2 ≤ p) :
    ∃ i ∈ normal F Z, hits F i X * hits F i Y = 2 := by
  have t := w.big_two pp
  by_contra! no
  have z (i) (hi : i ∈ nines F Z) : hits F i X * hits F i Y = 0 :=
    w.high_pure hi t.1.le
  have q (i) (hi : i ∈ normal F Z) :
      hits F i X * hits F i Y ≤ (if hits F i X + hits F i Y ≤ 2 then 1 else 0) := by
    have := w.area i
    have := no i hi
    have := w.mixed_iff (i := i) (by omega)
    split
    · omega
    rcases (show hits F i X = 0 ∨ hits F i Y = 0 by omega) with x|y
    · rw [x,zero_mul]
    rw [y,mul_zero]
  have s := sum_le_sum q
  rw [sum_top] at s
  change _ ≤ (thin F X Y Z).card at s
  have a := w.covered
  rw [← sum_sdiff (show nines F Z ⊆ Z from filter_subset _ _),sum_eq_zero z] at a
  unfold normal at s
  omega

lemma Few.two_cost (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z)
    (x : hits F i X = 2) (y : hits F i Y = 1) : False := by
  have iz := (mem_sdiff.mp hi).1
  have ar := w.area i
  rw [x,y] at ar
  have t := w.big_two (by omega)
  have a := w.middle hi
  have v := w.balanced hi
  have z : 8 - F.degree i ≤ loss F Z := term_le_sum (f := fun l => 8-F.degree l) iz
  have d : F.degree i = 7 := by
    have := w.d_ord hi
    by_contra n
    have low : baseCost F C X Y i < 8 := by
      unfold baseCost localBill
      rw [w.value,w.toBoard.rev.value]
      omega
    have := w.discount hi low v.2.1
    omega
  have sub := w.ordinary iz (show 0 < hits F i C by omega)
  have lo (j) (hj : j ∈ traceOn F i Z) : 2*hits F i C - 2 ≤ profit F C X j := by
    obtain ⟨e,jz⟩ := mem_trace.mp hj
    have q := w.edge e
    rw [x,y] at q
    have f : 3 ≤ hits F j X + hits F j Y := by
      by_contra! h
      have u : 0 < (thin F X Y Z).card := card_pos.mpr
        ⟨j,mem_filter.mpr ⟨sub hj,by omega⟩⟩
      omega
    have := Nat.mul_eq_zero.mp (show hits F j X * hits F j Y = 0 by omega)
    have tt := pair_sum_le (f := fun k => 8-F.degree k) iz jz e.ne.symm
    change _ + _ ≤ loss F Z at tt
    rw [w.toBoard.rev.value]
    omega
  have s := floor_sum lo
  change hits F i Z * (2*hits F i C - 2) ≤ nearSum F Z (profit F C X) i at s
  have q := w.neighbors i
  rw [x,y] at q
  have := w.big (by omega)
  have := w.row i iz
  rcases (show hits F i C = 2 ∨ hits F i C = 3 by omega) with u|u <;>
    rw [u] at s <;> omega

lemma Few.one (w : Few F C X Y Z b p K g h) : p ≤ 1 := by
  by_contra! q
  obtain ⟨i,hi,m⟩ := w.has_double q
  have := w.middle hi
  rcases (show hits F i X = 0 ∨ hits F i X = 1 ∨ hits F i X = 2 ∨ hits F i X = 3
    by omega) with h|h|h|h <;> rw [h] at m
  · omega
  · exact w.flip.two_cost hi (by omega) h
  · exact w.two_cost hi h (by omega)
  omega

lemma Few.clean (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z) :
    expense F C X Y Z i = 8 ∧ baseCost F C X Y i = 8 ∧
    profit F C Y i ≤ nearSum F Z (profit F C Y) i := by
  have v (j) (hj : j ∈ normal F Z) : baseCost F C X Y j = 8 := by
    have q := w.balanced hj
    by_contra n
    have u := w.cheap hj (by omega) q.2.1
    have a := w.area j
    have := w.one
    rcases u.1 with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] at a <;> omega
  have low (j) (hj : j ∈ normal F Z) : 8 ≤ expense F C X Y Z j := by
    rw [cost_eq,v j hj]
    omega
  have t := w.bank (by have := w.one;omega)
  rw [Nat.mul_comm] at t
  have a := sum_eq_at_min low t hi
  have b := v i hi
  have q := cost_eq F C X Y Z i
  unfold excess at q
  exact ⟨a,b,by omega⟩

lemma Few.full_gain (w : Few F C X Y Z b p K g h) :
    (∑ i ∈ Z, profit F C Y i) = 2*g := by
  have hc (i) (hi : i ∈ nines F Z) : baseCost F C X Y i = 10 := by
    obtain ⟨iz,d⟩ := mem_filter.mp hi
    have r := w.high_low iz d
    have a := (w.hub iz d).2 (by have := w.one;omega)
    unfold baseCost localBill
    omega
  have rc (i) (hi : i ∈ normal F Z) : baseCost F C X Y i = 8 := (w.clean hi).2.1
  have t : (normal F Z).card * 8 + (nines F Z).card * 10 =
      ∑ i ∈ Z, baseCost F C X Y i := by
    rw [← trace_sum rc,← trace_sum hc]
    exact sum_sdiff (filter_subset _ _)
  unfold baseCost localBill at t
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at t
  change _ = (∑ i ∈ Z, profit F C Y i) + (∑ i ∈ Z, profit F C X i) +
    2 * loss F Z + 2 * mass F Z C at t
  have := w.size
  have := w.numbers
  have v := w.bonus
  have u := w.toBoard.rev.bonus
  rw [sum_add_distrib] at u v
  omega

lemma Few.one_case (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z)
    (x : hits F i X = 1) (y : hits F i Y = 1) :
    profit F C Y i = profit F C X i ∧ hits F i Z = profit F C Y i + 2 ∧
    (profit F C Y i = 0 → F.degree i ≤ 7) ∧ (0 < profit F C Y i →
      hits F i C = 2 ∧ (F.degree i = 7 ∨ F.degree i = 8)) := by
  have t := (w.clean hi).2.1
  unfold baseCost localBill at t
  have := w.value i
  have := w.toBoard.rev.value i
  have := w.middle hi
  have := w.d_ord hi
  have := w.row i (mem_sdiff.mp hi).1
  omega

lemma Few.isolated_part (w : Few F C X Y Z b p K g h) :
    mass F (normal F Z) Z = 2*b ∧
    ∀ i ∈ Z, hits F i Z = hits F i (normal F Z) := by
  obtain ⟨eq,a⟩ := w.on_nines (fun _ hi => w.high_iso hi)
  have f : mass F (normal F Z) Z = mass F (normal F Z) (normal F Z) :=
    sum_congr rfl fun _ hi => a _ (mem_sdiff.mp hi).1
  exact ⟨f.trans eq,a⟩

lemma Few.arc (w : Few F C X Y Z b p K g h) (e : F.Adj i j)
    (hi : i ∈ normal F Z) (hj : j ∈ normal F Z) :
    hits F i Z + hits F j Z ≤ (normal F Z).card := by
  have a := w.isolated_part.2
  rw [a _ (mem_sdiff.mp hi).1,a _ (mem_sdiff.mp hj).1]
  exact meet_bound F w.tf _ e

abbrev quiet (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (C X Y Z : Finset (Fin 23)) :=
  ∀ i ∈ normal F Z, hits F i X = 1 → hits F i Y = 1 → profit F C Y i = 0

lemma Few.quiet_flip (w : Few F C X Y Z b p K g h) (no : quiet F C X Y Z) :
    quiet F C Y X Z := fun i hi y x => (w.one_case hi x y).1.symm.trans (no i hi x y)

lemma Few.partner (w : Few F C X Y Z b p K g h) (no : quiet F C X Y Z)
    (hi : i ∈ normal F Z) (y : hits F i Y = 0) :
    7 ≤ (normal F Z).card ∧ 3 ≤ hits F i Z := by
  have iz := (mem_sdiff.mp hi).1
  have a := w.straight hi y
  have t := w.middle hi
  have u := (w.clean hi).2.2
  have sub := w.ordinary iz (show 0 < hits F i C by omega)
  have ex : ∃ j ∈ traceOn F i Z, 0 < profit F C Y j := by
    by_contra! h
    have z : nearSum F Z (profit F C Y) i = 0 := sum_eq_zero
      (fun j hj => Nat.eq_zero_of_le_zero (h j hj))
    omega
  obtain ⟨j,hj,pos⟩ := ex
  obtain ⟨e,jz⟩ := mem_trace.mp hj
  have jn := sub hj
  have yj : hits F j Y = 0 := by
    have ar := (w.area j).trans w.one
    rcases w.mixed_iff ar with x | y | ⟨x,y⟩
    · have := w.flip.straight jn x
      omega
    · exact y
    have := no j jn x y
    omega
  have := w.straight jn yj
  have := w.edge e
  have := w.arc e hi jn
  have := w.row i iz
  have := w.row j jz
  have := w.middle jn
  omega

lemma Few.firm (w : Few F C X Y Z b p K g h) (no : quiet F C X Y Z)
    (hi : i ∈ normal F Z) (m : hits F i X * hits F i Y = 0) :
    7 ≤ (normal F Z).card ∧ 3 ≤ hits F i Z := by
  rcases Nat.mul_eq_zero.mp m with x|y
  · exact w.flip.partner (w.quiet_flip no) hi x
  exact w.partner no hi y

lemma Few.some_pure (w : Few F C X Y Z b p K g h) :
    ∃ i ∈ normal F Z, hits F i X * hits F i Y = 0 := by
  have t := (w.on_nines (fun _ hi => w.high_iso hi)).1
  have := w.bounds
  obtain ⟨i,hi,j,hj,e⟩ := edge_exists (F := F) (S := normal F Z) (by omega)
  have := w.one
  have := w.edge e
  by_cases a : hits F i X * hits F i Y = 0
  · exact ⟨i,hi,a⟩
  exact ⟨j,hj,by omega⟩

lemma Few.active (w : Few F C X Y Z b p K g h) :
    ∃ i ∈ normal F Z, hits F i X = 1 ∧ hits F i Y = 1 ∧ 0 < profit F C Y i := by
  by_contra! h
  have no : quiet F C X Y Z := fun i hi x y => Nat.eq_zero_of_le_zero (h i hi x y)
  obtain ⟨i,hi,v⟩ := w.some_pure
  have n := (w.firm no hi v).1
  let R := normal F Z
  have a (j) (hj : j ∈ R) : 3 ≤ hits F j Z + (8 - F.degree j) := by
    by_cases q : hits F j X * hits F j Y = 0
    · have := w.firm no hj q
      omega
    rcases w.mixed_iff ((w.area j).trans w.one) with x|y|⟨x,y⟩
    · simp [x] at q
    · simp [y] at q
    have := w.one_case hj x y
    have := no j hj x y
    omega
  have m := floor_sum a
  rw [sum_add_distrib] at m
  change R.card*3 ≤ mass F R Z + loss F R at m
  have t := w.isolated_part.1
  have l : loss F R ≤ loss F Z := sum_sub_le sdiff_subset
  have := w.size
  have := w.bounds
  have same : R = normal F Z := rfl
  rw [same] at m l
  have zero : p = 0 := by omega
  have all (j) (hj : j ∈ R) : 3 ≤ hits F j Z :=
    (w.firm no hj (Nat.eq_zero_of_le_zero ((w.area j).trans zero.le))).2
  have cap (j) (hj : j ∈ R) : hits F j Z ≤ 3 := by
    have f := w.middle hj
    have sub := w.ordinary (mem_sdiff.mp hj).1 (show 0 < hits F j C by omega)
    have z := floor_sum (I := traceOn F j Z) (fun k hk => all k (sub hk))
    change hits F j Z * 3 ≤ mass F (traceOn F j Z) Z at z
    have := w.neighbors j
    omega
  have e : mass F R Z = R.card * 3 := exact_mass (fun j hj => le_antisymm (cap j hj) (all j hj))
  rw [same] at e
  omega

lemma even_four {f : Fin 23 → ℕ} (a : ∀ i ∈ S, f i = 0 ∨ f i = 2 ∨ f i = 4) :
    ∃ k, (∑ i ∈ S, f i) = 2 * k := by
  refine ⟨∑ i ∈ S, f i / 2,?_⟩
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by have := a i hi;omega

lemma Few.pure_value (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z)
    (m : hits F i X * hits F i Y = 0) :
    (profit F C Y i = 0 ∨ profit F C Y i = 2 ∨ profit F C Y i = 4) ∧
    2 ≤ profit F C Y i + profit F C X i ∧
    (profit F C Y i + profit F C X i = 2 → hits F i C = 3) := by
  have := w.middle hi
  rcases Nat.mul_eq_zero.mp m with x|y
  · have := w.flip.straight hi x
    omega
  have := w.straight hi y
  omega

lemma Few.sole (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z)
    (odd : F.degree i = 7) (low : loss F Z ≤ 1) (c : profit F C Y i = 1) : False := by
  have iz := (mem_sdiff.mp hi).1
  have even (j) (hj : j ∈ Z.erase i) : profit F C Y j = 0 ∨
      profit F C Y j = 2 ∨ profit F C Y j = 4 := by
    obtain ⟨ne,jz⟩ := mem_erase.mp hj
    have q := pair_sum_le (f := fun z => 8-F.degree z) iz jz ne
    change _ + _ ≤ loss F Z at q
    by_cases d : F.degree j = 9
    · exact Or.inl (w.high_low jz d).2.2.2
    have jn : j ∈ normal F Z :=
      mem_sdiff.mpr ⟨jz,fun a => d (mem_filter.mp a).2⟩
    have := w.d_ord jn
    have := w.middle jn
    rw [w.value]
    omega
  obtain ⟨k,s⟩ := even_four even
  have t := w.full_gain
  rw [← add_sum_erase _ _ iz,c,s] at t
  omega

lemma Few.large_gain (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z)
    (x : hits F i X = 1) (y : hits F i Y = 1) (pos : 0 < profit F C Y i) :
    p = 1 ∧ 6 ≤ K ∧ 9 ≤ b ∧ (nines F Z).card ≤ 2 ∧
    ((nines F Z).card ≤ 1 → hits F i Z = 4) := by
  have iz := (mem_sdiff.mp hi).1
  have act := w.one_case hi x y
  have one := w.one
  have t := w.area i
  rw [x,y] at t
  have sub := w.ordinary iz (show 0 < hits F i C by omega)
  let A := traceOn F i Z
  have q (j) (hj : j ∈ A) := w.pure_value (sub hj)
    (by have a := w.edge (mem_trace.mp hj).1;rw [x,y] at a;omega)
  have r := floor_sum fun j (hj : j ∈ A) => (q j hj).2.1
  rw [sum_add_distrib] at r
  change hits F i Z * 2 ≤ nearSum F Z (profit F C Y) i + nearSum F Z (profit F C X) i at r
  obtain ⟨n,e⟩ := even_four (S := A) (f := profit F C Y) (fun j hj => (q j hj).1)
  change nearSum F Z (profit F C Y) i = 2*n at e
  have u := w.neighbors i
  rw [x,y] at u
  have := w.fee
  have high : (nines F Z).card ≤ 2 := by
    by_contra! h
    have z := w.size
    have mt := mantel5 w.tf (S := normal F Z) (by omega)
    have := (w.on_nines (fun _ hi => w.high_iso hi)).1
    omega
  refine ⟨by omega,by omega,by omega,high,?_⟩
  intro small
  have := w.numbers
  have := w.value i
  by_contra! bad
  exact w.sole hi (by omega) (by omega) (by omega)

/- Keeping the sign of a chosen set of common columns. -/
lemma Board.marginal (w : Board F C X Y Z b p K g h) (s : T ⊆ Z) (j : I ⊆ C) :
    mass F T Z + mass F T X + 2 * mass F I T ≤
    g + 1 + mass F T C + mass F T Y + mass F T T + mass F I Z := by
  have t := w.left.move T s
  rw [mass_join' F _ w.right.sep] at t
  have c : ∀ i ∈ I, 2 * hits F i T ≤ 2 * hits F i T - hits F i Z + hits F i Z :=
    fun i _ => by omega
  have l := sum_le_sum c
  rw [← mul_sum,sum_add_distrib] at l
  have sl := sum_sub_le (f := fun i => 2 * hits F i T - hits F i Z) j
  have r : mass F T Z + mass F T C + mass F T X + mass F T Y = degrees F T := by
    unfold mass
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i hi => (w.row i (s hi)).1
  change 2 * mass F I T ≤ _ + mass F I Z at l
  omega

lemma Board.complete_hits (w : Board F C X Y Z b p K g h) (i) (hi : i ∈ Z)
    (z : hits F i Z = 0) (j : I ⊆ C) : hits F i I = I.card :=
  full_hits.mpr (fun x hx =>
    (full_hits.mp ((w.isolated hi z).trans w.nc.symm)) x (j hx))

lemma Board.isolated_mass (w : Board F C X Y Z b p K g h)
    (s : T ⊆ Z) (z : ∀ i ∈ T, hits F i Z = 0) (j : I ⊆ C) :
    mass F T I = T.card * I.card := exact_mass (fun i hi => w.complete_hits i (s hi) (z i hi) j)

lemma Board.marginal_add (w : Board F C X Y Z b p K g h) (s : T ⊆ Z) (j : I ⊆ C)
    (u : U ⊆ Z) (d : Disjoint T U) (z : ∀ i ∈ U, hits F i Z = 0) :
    mass F T Z + mass F T X + mass F U X + 2 * mass F I T + 2*(U.card*I.card) ≤
    g + 1 + mass F T C + U.card*5 + mass F T Y + mass F U Y + mass F T T + mass F I Z := by
  have none : ∀ i ∈ U, ∀ k ∈ Z, ¬ F.Adj i k := fun i hi => (zero_iff F _ _).mp (z i hi)
  have a : mass F U Z = 0 := no_mass none
  have b : mass F U U = 0 := no_mass fun i hi k hk => none i hi k (u hk)
  have c : mass F T U = 0 := by
    rw [sym_mass]
    exact no_mass fun i hi k hk => none i hi k (s hk)
  have e : mass F U C = U.card * 5 := (w.isolated_mass u z (Subset.refl C)).trans (by rw [w.nc])
  have f : mass F I U = U.card * I.card := (sym_mass F _ _).trans (w.isolated_mass u z j)
  have q := w.marginal (union_subset s u) j
  rw [edge_split F d,mass_join F d,mass_join F d _,
    mass_join' F _ d,mass_join F d _,mass_join F d _,a,b,c,e,f] at q
  omega

lemma Few.pure_nine (w : Few F C X Y Z b p K g h) (hi : i ∈ nines F Z) :
    (hits F i X = 4 ∧ hits F i Y = 0) ∨ (hits F i X = 0 ∧ hits F i Y = 4) := by
  obtain ⟨iz,d⟩ := mem_filter.mp hi
  have n := w.high_iso hi
  have := w.isolated iz n
  have := w.row i iz
  have := Nat.mul_eq_zero.mp (w.high_pure hi (w.one.trans (by decide)))
  omega

lemma Few.cut_side (w : Few F C X Y Z b p K g h) (s : T ⊆ normal F Z)
    (fr : indep F T) (j : I ⊆ C) (size : I.card = 3)
    (hs : U ⊆ nines F Z) (x : ∀ i ∈ U, hits F i X = 4) :
    mass F T Z + mass F T X + 5*U.card + 2 * mass F I T ≤
    g + 1 + mass F T C + mass F T Y + mass F I Z := by
  have d : Disjoint T U := disjoint_left.mpr fun _ ht hu => (mem_sdiff.mp (s ht)).2 (hs hu)
  have xu : mass F U X = U.card * 4 := exact_mass x
  have yu : mass F U Y = U.card * 0 := exact_mass fun i hi => by
    have := w.pure_nine (hs hi)
    have := x i hi
    omega
  have a := w.marginal_add (s.trans sdiff_subset) j (hs.trans (filter_subset _ _))
    d (fun _ hi => w.high_iso (hs hi))
  rw [size,mass_zero F fr] at a
  omega

lemma Few.cut_pair (w : Few F C X Y Z b p K g h) (s : T ⊆ normal F Z)
    (fr : indep F T) (j : I ⊆ C) (size : I.card = 3) :
    2 * mass F T Z + 5*(nines F Z).card + 4 * mass F I T ≤
    g+h + 2 + 2*mass F T C + 2*mass F I Z := by
  let U := (nines F Z).filter fun r => hits F r X = 4
  have hs : U ⊆ nines F Z := filter_subset _ _
  have x := w.cut_side s fr j size hs (fun _ a => (mem_filter.mp a).2)
  have y := w.flip.cut_side s fr j size (show nines F Z \ U ⊆ nines F Z from sdiff_subset)
    (fun r hr => by
      obtain ⟨r9,ru⟩ := mem_sdiff.mp hr
      have ne : hits F r X ≠ 4 := fun z => ru (mem_filter.mpr ⟨r9,z⟩)
      have := w.pure_nine r9
      omega)
  have := card_split hs
  omega

lemma Few.separated (w : Few F C X Y Z b p K g h) (s : T ⊆ normal F Z)
    (fr : indep F T) (j : I ⊆ C) (size : I.card = 3)
    (full : mass F T C = mass F T I)
    (none : ∀ l ∈ normal F Z \ T, ∀ c ∈ I, ¬ F.Adj l c) :
    2 * mass F T Z + mass F T C + 2 * (normal F Z \ T).card + 3*(nines F Z).card ≤ 34 := by
  have y := w.cut_pair s fr j size
  have sub : nines F Z ⊆ Z := filter_subset _ _
  have top := w.isolated_mass sub (fun _ hi => w.high_iso hi) j
  have all := w.isolated_mass sub (fun _ hi => w.high_iso hi) (Subset.refl C)
  rw [size] at top
  rw [w.nc] at all
  have out := msplit F I s
  rw [no_mass none] at out
  have sep := msplit F I sub
  have tot := msplit F C sub
  change mass F (normal F Z) I + _ = _ at sep
  change mass F (normal F Z) C + _ = _ at tot
  have ex := msplit F C s
  have q : (normal F Z \ T).card*2 ≤ mass F (normal F Z \ T) C :=
    floor_sum fun _ hi => (w.middle (mem_sdiff.mp hi).1).1
  rw [sym_mass F I T,sym_mass F I Z] at y
  have := w.numbers
  omega

lemma Few.every_two (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z) :
    2 ≤ hits F i Z := by
  rcases w.mixed_iff ((w.area i).trans w.one) with x|y|⟨x,y⟩
  · have := w.flip.straight hi x
    have := w.middle hi
    omega
  · have := w.straight hi y
    have := w.middle hi
    omega
  have := w.one_case hi x y
  omega

lemma Few.right_columns (w : Few F C X Y Z b p K g h)
    (hi : i ∈ normal F Z) (a : hits F i C = 2) :
    traceOn F i Z ⊆ normal F Z ∧ (C \ traceOn F i C).card = 3 ∧
    mass F (traceOn F i Z) C = mass F (traceOn F i Z) (C \ traceOn F i C) := by
  have iz := (mem_sdiff.mp hi).1
  have j : traceOn F i C ⊆ C := inter_subset_right
  have p := card_split j
  change _ + hits F i C = _ at p
  have := w.nc
  refine ⟨w.ordinary iz (by omega),by omega,?_⟩
  have d := msplit' F (traceOn F i Z) j
  have t : mass F (traceOn F i Z) (traceOn F i C) = 0 := no_mass
    (fun _ hl _ hc => common_free w.tf (mem_trace.mp hl).1 (mem_trace.mp hc).1)
  rw [t,add_zero] at d
  exact d.symm

lemma Board.mantle (w : Board F C X Y Z b p K g h) (hh : (nines F Z).card = 2)
    (iso : ∀ i ∈ nines F Z, hits F i Z = 0) (nine : 9 ≤ b) :
    ∀ i ∈ normal F Z, hits F i Z = 3 := by
  let R := normal F Z
  have n : R.card = 6 := by have := w.size;unfold R;omega
  obtain ⟨eq,a⟩ := w.on_nines iso
  have low (j) (hj : j ∈ R) : 3 ≤ hits F j R := by
    have q := remove_one F hj
    have k := card_split (singleton_subset_iff.mpr hj)
    rw [card_singleton] at k
    have u := mantel5 w.tf (S := R \ {j}) (by omega)
    change mass F R R = _ at eq
    omega
  have top := mantel6 w.tf n.le
  intro i hi
  rw [a i (mem_sdiff.mp hi).1]
  exact sum_eq_at_min low (by change mass F R R ≤ _;omega) hi

lemma Few.complete (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z)
    (a : hits F i C = 2) (nine : 9 ≤ b) (hh : (nines F Z).card = 2) : False := by
  let R := normal F Z
  let T := traceOn F i Z
  let I := C \ traceOn F i C
  have iz := (mem_sdiff.mp hi).1
  obtain ⟨s,size,full⟩ := w.right_columns hi a
  have top := w.mantle hh (fun _ hz => w.high_iso hz) nine
  have n : T.card = 3 := top i hi
  have q : R.card = 6 := by have := w.size;unfold R;omega
  have k : (R \ T).card = 3 := by
    have e : (R \ T).card + T.card = R.card := card_split s
    omega
  have fr : indep F T := trace_ind w.tf i Z
  have all (r) (hr : r ∈ T) (z) (hz : z ∈ R \ T) : F.Adj r z := by
    have eq : hits F r R = 3 :=
      (w.isolated_part.2 r (mem_trace.mp hr).2).symm.trans (top r (s hr))
    have v := intersect_add F r (show T ⊆ R from s)
    rw [indep_hits F fr hr] at v
    exact full_hits.mp (show hits F r (R \ T) = (R \ T).card by omega) z hz
  have no (l) (hl : l ∈ R \ T) (c) (hc : c ∈ I) : ¬ F.Adj l c := by
    obtain ⟨cC,nc⟩ := mem_sdiff.mp hc
    obtain ⟨r,rz,e,h⟩ := (w.column c cC).2 i iz (fun e => nc (mem_trace.mpr ⟨e,cC⟩))
    exact common_free w.tf (all r (mem_trace.mpr ⟨e,rz⟩) l hl) h.symm
  have bound := w.separated s fr (show I ⊆ C from sdiff_subset) size full no
  have m : mass F T Z = T.card*3 := exact_mass (fun r hr => top r (s hr))
  have p : T.card*2 ≤ mass F T C := floor_sum fun _ hr => (w.middle (s hr)).1
  change 2 * mass F T Z + mass F T C + 2 * (R \ T).card + _ ≤ _ at bound
  omega

lemma Few.pure_near (w : Few F C X Y Z b p K g h) (s : traceOn F i Z ⊆ normal F Z)
    (x : hits F i X = 1) (y : hits F i Y = 1) :
    nearSum F Z (profit F C Y) i ≤ 4 := by
  let T := traceOn F i Z
  have v := w.neighbors i
  rw [x,y] at v
  obtain ⟨k,e⟩ := even_four (S := T) (f := profit F C Y) fun j hj => by
    have r := w.edge (mem_trace.mp hj).1
    rw [x,y] at r
    have := w.one
    exact (w.pure_value (s hj) (by omega)).1
  change nearSum F Z (profit F C Y) i = 2*k at e
  have := w.tight
  omega

lemma Few.three_cols (w : Few F C X Y Z b p K g h)
    (s : traceOn F i Z ⊆ normal F Z) (x : hits F i X = 1)
    (y : hits F i Y = 1) (l : hits F i Z = 4) :
    ∀ j ∈ traceOn F i Z, hits F j C = 3 := by
  let T := traceOn F i Z
  have t := w.pure_near s x y
  have q := w.flip.pure_near s y x
  have u (j) (hj : j ∈ T) := w.pure_value (s hj)
    (by have a := w.edge (mem_trace.mp hj).1;rw [x,y] at a;have := w.one;omega)
  have f (j) (hj : j ∈ T) := (u j hj).2.1
  intro j hj
  apply (u j hj).2.2
  refine sum_eq_at_min f ?_ hj
  rw [sum_add_distrib]
  change nearSum F Z (profit F C Y) i + nearSum F Z (profit F C X) i ≤ hits F i Z*2
  omega

lemma Few.touches (w : Few F C X Y Z b p K g h) (hi : i ∈ normal F Z)
    (s : traceOn F i Z ⊆ normal F Z)
    (k : (normal F Z \ traceOn F i Z).card = 3)
    (hl : j ∈ normal F Z \ traceOn F i Z) : 1 ≤ hits F j (traceOn F i Z) := by
  let T := traceOn F i Z
  let R := normal F Z
  let U := R \ T
  have iu : i ∈ U := mem_sdiff.mpr ⟨hi,fun h => (mem_trace.mp h).1.ne rfl⟩
  have jn := (mem_sdiff.mp hl).1
  have jz := (mem_sdiff.mp jn).1
  have l := w.every_two jn
  have a : hits F j Z = hits F j R := w.isolated_part.2 j jz
  have b : hits F j T + hits F j U = hits F j R := intersect_add F j s
  change 1 ≤ hits F j T
  by_cases e : j = i
  · have u : hits F j U = 0 := (zero_iff F j U).mpr fun r hr h =>
      (mem_sdiff.mp hr).2 (mem_trace.mpr ⟨e ▸ h,(mem_sdiff.mp (mem_sdiff.mp hr).1).1⟩)
    omega
  have n : ¬ F.Adj j i := fun h =>
    (mem_sdiff.mp hl).2 (mem_trace.mpr ⟨h.symm,jz⟩)
  have t := intersect_add F j (singleton_subset_iff.mpr iu)
  rw [show hits F j {i} = 0 from (zero_iff _ _ _).mpr (by simpa using n)] at t
  have v := cap_one F (hz := (show j ∈ U \ {i} from
    mem_sdiff.mpr ⟨hl,fun q => e (mem_singleton.mp q)⟩))
  have p := card_split (singleton_subset_iff.mpr iu)
  rw [card_singleton] at p
  change U.card = _ at k
  omega

lemma Few.impossible (w : Few F C X Y Z b p K g h) : False := by
  obtain ⟨i,hi,x,y,pos⟩ := w.active
  obtain ⟨p1,k6,b9,h2,reg⟩ := w.large_gain hi x y pos
  have a := ((w.one_case hi x y).2.2.2 pos).1
  have one : (nines F Z).card = 1 := by
    by_cases q : (nines F Z).card = 2
    · exact (w.complete hi a b9 q).elim
    have := w.size
    have := w.bounds
    have := w.small_set
    omega
  let T := traceOn F i Z
  let I := C \ traceOn F i C
  have l := reg one.le
  obtain ⟨s,size,full⟩ := w.right_columns hi a
  have r := w.three_cols s x y l
  have n : T.card = 4 := l
  have k : (normal F Z \ T).card = 3 := by
    have e : (normal F Z \ T).card + T.card = (normal F Z).card := card_split s
    have := w.size
    omega
  have covers (j) (hj : j ∈ T) (c) (hc : c ∈ I) : F.Adj j c := by
    have t : traceOn F j C ⊆ I := fun _ hz =>
      mem_sdiff.mpr ⟨(mem_trace.mp hz).2,fun hb =>
        disjoint_left.mp (traces_disjoint w.tf (mem_trace.mp hj).1 C) hb hz⟩
    have e : traceOn F j C = I := eq_of_subset_of_card_le t ((r j hj).trans size.symm).ge
    exact (mem_trace.mp (show c ∈ traceOn F j C from e.symm ▸ hc)).1
  have no (z) (hz : z ∈ normal F Z \ T) (c) (hc : c ∈ I) : ¬ F.Adj z c := by
    obtain ⟨j,hj⟩ := card_pos.mp (w.touches hi s k hz)
    exact common_free w.tf (mem_trace.mp hj).1.symm (covers j (mem_trace.mp hj).2 c hc)
  have bound := w.separated s (trace_ind w.tf i Z) (show I ⊆ C from sdiff_subset) size full no
  have z : T.card*2 ≤ mass F T Z := floor_sum fun _ hj => w.every_two (s hj)
  have m : mass F T C = T.card*3 := exact_mass r
  change 2 * mass F T Z + mass F T C + 2 * (normal F Z \ T).card + _ ≤ _ at bound
  omega

lemma Board.many (w : Board F C X Y Z b p K g h) :
    2 ≤ p ∧ 2 ≤ (nines F Z).card := by
  by_contra! no
  exact Few.impossible (show Few F C X Y Z b p K g h from ⟨w,by omega⟩)

/- Moving some columns and rows together from the side C ∪ Y. -/
lemma degree_join (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (d : Disjoint U V) :
    degrees F (U ∪ V) = degrees F U + degrees F V := sum_union d

lemma Board.lateral (w : Board F C X Y Z b p K g h) (s : S ⊆ X) (t : T ⊆ Z) :
    degrees F S + degrees F T ≤ g + 2 * mass F S Y + 2 * mass F T (C ∪ Y) +
      mass F T T + 2 * mass F T S := by
  have d := w.left.away.mono s t
  have sep : Disjoint (C ∪ Y) (S ∪ T) :=
    disjoint_union_right.mpr ⟨(disjoint_union_left.mpr
      ⟨w.left.sep,w.xy.symm⟩).mono_right s,
      (disjoint_union_left.mpr ⟨w.cz,w.right.away⟩).mono_right t⟩
  have m := move_bound F (C ∪ Y) w.right.free w.cut ∅ (S ∪ T) (empty_subset _) sep
  change degrees F (C ∪ Y) + 20 + (∑ x ∈ S ∪ T, (F.degree x + 2 * hits F x ∅)) ≤
    F.edgeFinset.card + degrees F ∅ +
      (∑ x ∈ S ∪ T, (2 * hits F x (C ∪ Y) + hits F x (S ∪ T))) at m
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at m
  change degrees F (C ∪ Y) + 20 + (degrees F (S ∪ T) + 2 * mass F (S ∪ T) ∅) ≤
    F.edgeFinset.card + degrees F ∅ +
      (2 * mass F (S ∪ T) (C ∪ Y) + mass F (S ∪ T) (S ∪ T)) at m
  have fr := free_part w.left.free (s.trans (show X ⊆ C ∪ X from subset_union_right))
  have a : mass F S (C ∪ Y) = mass F S Y :=
    sum_congr rfl fun _ hx => (w.left.near (s hx)).2
  rw [show degrees F ∅ = 0 from sum_empty,degree_join F d,mass_join F d (C ∪ Y),a,
    edge_split F d,mass_zero F fr,sym_mass F S T] at m
  have := w.left.budget
  omega

lemma Side.deficit (w : Side F C X Y Z b p K g) (s : S ⊆ X) :
    degrees F S + loss F S = S.card * 8 := by
  have t := trace_sum (S := S) (h := fun x => F.degree x + (8 - F.degree x))
    (u := 8) (fun _ hx => Nat.add_sub_of_le (w.link _ (s hx)).1)
  rw [sum_add_distrib] at t
  exact t

lemma Board.all_red (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    2 * hits F i Z + 2 * p ≤ F.degree i + K := by
  have t := w.lateral (Subset.refl X) (singleton_subset_iff.mpr hi)
  have f : indep F {i} := by simp [indep]
  rw [show degrees F {i} = F.degree i from sum_singleton _ _,
    show mass F {i} (C ∪ Y) = hits F i (C ∪ Y) from sum_singleton _ _,
    mass_zero F f,show mass F {i} X = hits F i X from sum_singleton _ _,
    hit_join F i w.right.sep] at t
  have := w.left.deficit (Subset.refl X)
  have := w.left.big
  have := w.row i hi
  have := w.gap
  have := w.left.cost
  omega

abbrev idle (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (X Y : Finset (Fin 23)) :=
  X.filter fun r => hits F r Y = 4

lemma Board.no_loss (w : Board F C X Y Z b p K g h) (s : S ⊆ X) :
    degrees F S ≤ g + 2 * mass F S Y := by
  have t := w.lateral s (empty_subset _)
  simpa only [degrees,mass,sum_empty,Nat.mul_zero,Nat.add_zero] using t

lemma Board.idle_loss (w : Board F C X Y Z b p K g h) :
    loss F (idle F X Y) + 2*p ≤ K := by
  let I := idle F X Y
  have s : I ⊆ X := filter_subset _ _
  have f : mass F I Y = I.card * 4 := exact_mass (fun _ hx => (mem_filter.mp hx).2)
  have a := w.no_loss (show X \ I ⊆ X from sdiff_subset)
  have b := w.left.deficit (Subset.refl X)
  have c := w.left.deficit s
  have e := msplit F Y s
  have u : degrees F (X \ I) + degrees F I = degrees F X := sum_sdiff s
  have := w.left.cost
  have := w.left.big
  have := w.gap
  change loss F I + _ ≤ K
  omega

lemma Board.count_idle (w : Board F C X Y Z b p K g h) :
    4 ≤ (idle F X Y).card + p := by
  let I := idle F X Y
  have s : I ⊆ X := filter_subset _ _
  have f (i) (hi : i ∈ X \ I) : 1 ≤ miss F Y i := by
    obtain ⟨ix,ni⟩ := mem_sdiff.mp hi
    have ne : hits F i Y ≠ 4 := fun z => ni (mem_filter.mpr ⟨ix,z⟩)
    have := hits_le F i Y
    have := w.right.big
    unfold miss
    omega
  have q := (floor_sum f).trans (sum_sub_le sdiff_subset)
  change _ ≤ absent F X Y at q
  rw [w.missing] at q
  have := card_split s
  have := w.left.big
  change 4 ≤ I.card + p
  omega

lemma Board.idle_contact (w : Board F C X Y Z b p K g h) (hx : x ∈ idle F X Y) :
    3+2*p ≤ hits F x Z + K ∧ (∀ i ∈ traceOn F x Z, hits F i Y = 0) := by
  obtain ⟨xx,q⟩ := mem_filter.mp hx
  have m : 8 - F.degree x ≤ loss F (idle F X Y) := term_le_sum (f := fun i => 8-F.degree i) hx
  have := w.idle_loss
  have := w.left.link x xx
  refine ⟨by omega,?_⟩
  intro i hi
  have := w.edge (mem_trace.mp hi).1
  omega

/- The extremal case of five missing pairs between X and Y. -/
structure Peak (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (b p K g h : ℕ) : Prop
    extends Board F C X Y Z b p K g h where
  five_eq : p = 5

lemma Peak.flip (w : Peak F C X Y Z b p K g h) : Peak F C Y X Z b p K h g :=
  ⟨w.toBoard.rev,w.five_eq⟩

abbrev closeRows (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (Z : Finset (Fin 23)) :=
  (normal F Z).filter fun i => 0 < hits F i (nines F Z)

abbrev farRows (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (Z : Finset (Fin 23)) :=
  normal F Z \ closeRows F Z

abbrev shortNine (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C Z : Finset (Fin 23)) := (nines F Z).filter fun i => hits F i C = 4

lemma normal_sub (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (Z : Finset (Fin 23)) :
    normal F Z ⊆ Z := sdiff_subset

lemma nine_sub (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (Z : Finset (Fin 23)) :
    nines F Z ⊆ Z := filter_subset _ _

lemma close_sub (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (Z : Finset (Fin 23)) :
    closeRows F Z ⊆ normal F Z := filter_subset _ _

lemma Peak.range (w : Peak F C X Y Z b p K g h) :
    4 ≤ (nines F Z).card ∧ (nines F Z).card ≤ 5 ∧
    9 ≤ b ∧ b+1 = K ∧ K + loss F Z ≤ 11 ∧
    K + loss F Z ≤ 6+(nines F Z).card ∧
    (normal F Z).card + (nines F Z).card = 8 := by
  have := w.numbers
  have := w.size
  have := w.five_eq
  have := w.fee
  have := w.twice
  omega

lemma Peak.row_bound (w : Peak F C X Y Z b p K g h) (hi : i ∈ normal F Z) :
    7 ≤ F.degree i ∧ F.degree i ≤ 8 ∧ hits F i Z + (8 - F.degree i) ≤ 4 ∧
    4 ≤ hits F i C + hits F i X + hits F i Y := by
  have iz := normal_sub F Z hi
  have t : 8 - F.degree i ≤ loss F Z := term_le_sum (f := fun z => 8 - F.degree z) iz
  have := w.range
  have := w.d_ord hi
  have := w.row i iz
  have := w.five_eq
  have := w.all_red iz
  omega

lemma Board.close_edge (w : Board F C X Y Z b p K g h)
    (hi : i ∈ nines F Z) (e : F.Adj i j) (hj : j ∈ Z) : j ∈ closeRows F Z := by
  have jn : j ∈ normal F Z := mem_sdiff.mpr ⟨hj,fun q => w.high i hi j q e⟩
  exact mem_filter.mpr ⟨jn,hit_pos e.symm hi⟩

lemma Board.close_witness (_w : Board F C X Y Z b p K g h)
    (hi : i ∈ closeRows F Z) : ∃ j ∈ nines F Z, F.Adj i j := by
  obtain ⟨j,hj⟩ := card_pos.mp (mem_filter.mp hi).2
  exact ⟨j,(mem_trace.mp hj).2,(mem_trace.mp hj).1⟩

lemma Board.close_small (w : Board F C X Y Z b p K g h)
    (hi : i ∈ closeRows F Z) : hits F i C ≤ 1 := by
  obtain ⟨j,hj,e⟩ := w.close_witness hi
  have := (w.hub (nine_sub F Z hj) (mem_filter.mp hj).2).1
  have := w.edge e
  omega

lemma Board.split_mass (w : Board F C X Y Z b p K g h) (s : S ⊆ Z) :
    2 * mass F S Z + mass F (Z \ S) (Z \ S) = 2*b + mass F S S := by
  have t := edge_split F (disjoint_complement Z S)
  rw [union_sdiff_of_subset s,w.inside] at t
  have := msplit' F S s
  omega

lemma Board.normal_mass (w : Board F C X Y Z b p K g h) :
    2 * mass F (normal F Z) Z = 2*b + mass F (normal F Z) (normal F Z) := by
  have q := w.split_mass (normal_sub F Z)
  have f : indep F (Z \ normal F Z) := by
    refine free_part w.high (fun i hi => ?_)
    obtain ⟨iz,n⟩ := mem_sdiff.mp hi
    by_contra v
    exact n (mem_sdiff.mpr ⟨iz,v⟩)
  simpa only [mass_zero F f,add_zero] using q

lemma Board.close_mass (w : Board F C X Y Z b p K g h) :
    2 * mass F (closeRows F Z) Z + mass F (farRows F Z) (farRows F Z) =
      2*b + mass F (closeRows F Z) (closeRows F Z) := by
  have cs := close_sub F Z
  have out := w.split_mass (cs.trans (normal_sub F Z))
  have s : Z \ closeRows F Z = nines F Z ∪ farRows F Z := by
    ext x
    simp only [farRows,normal,mem_sdiff,mem_union]
    have a : x ∈ nines F Z → x ∈ Z := fun h => nine_sub F Z h
    have d : x ∈ closeRows F Z → x ∈ Z ∧ x ∉ nines F Z := fun h => mem_sdiff.mp (cs h)
    tauto
  have dis : Disjoint (nines F Z) (farRows F Z) := disjoint_left.mpr
    fun _ hi hj => (mem_sdiff.mp (mem_sdiff.mp hj).1).2 hi
  have m : mass F (nines F Z) (farRows F Z) = 0 := by
    refine no_mass (fun _ hi j hj e => ?_)
    exact (mem_sdiff.mp hj).2 (w.close_edge hi e (normal_sub F Z (mem_sdiff.mp hj).1))
  rw [s,edge_split F dis,mass_zero F w.high,m] at out
  omega

lemma Peak.many_near (w : Peak F C X Y Z b p K g h) :
    2 ≤ (closeRows F Z).card ∧
    ((nines F Z).card = 5 → closeRows F Z = normal F Z) := by
  let S := closeRows F Z
  let L := farRows F Z
  have sub : S ⊆ normal F Z := close_sub F Z
  have u : L.card + S.card = (normal F Z).card := card_split sub
  have r := w.range
  have d : mass F S Z ≤ S.card*4 := cap_sum (fun _ hi => by
    have := w.row_bound (sub hi)
    omega)
  have t : 2*mass F S Z + mass F L L = 2*b + mass F S S := w.close_mass
  have two : 2 ≤ S.card := by
    by_contra! h
    by_cases v : S.card = 0
    · have := mantel4 w.tf (S := L) (by omega)
      omega
    have := mantel3 w.tf (S := L) (by omega)
    omega
  refine ⟨two,fun hh => eq_of_subset_of_card_le sub ?_⟩
  change (normal F Z).card ≤ S.card
  by_contra! lt
  have n : L.card ≤ 1 := by omega
  have m : mass F L L = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := cap_one F hi
    omega
  omega

lemma Board.fours (w : Board F C X Y Z b p K g h) (hi : i ∈ shortNine F C Z) :
    1 ≤ hits F i X ∧ 1 ≤ hits F i Y ∧ hits F i Z + hits F i X + hits F i Y = 5 ∧
    1 ≤ hits F i Z := by
  obtain ⟨r,a⟩ := mem_filter.mp hi
  obtain ⟨iz,d⟩ := mem_filter.mp r
  have := w.high_low iz d
  have := w.row i iz
  omega

lemma Board.fours_count (w : Board F C X Y Z b p K g h) :
    g+h + mass F (normal F Z) C + loss F Z =
      4*(normal F Z).card + (shortNine F C Z).card := by
  have t (j) (hj : j ∈ nines F Z) :
      hits F j C + (if hits F j C = 4 then 1 else 0) = 5 := by
    have := (w.hub (nine_sub F Z hj) (mem_filter.mp hj).2).1
    have := hits_le F j C
    have := w.nc
    split <;> omega
  have z := trace_sum t
  rw [sum_add_distrib,sum_top] at z
  change mass F (nines F Z) C + (shortNine F C Z).card = _ at z
  have u := msplit F C (nine_sub F Z)
  change mass F (normal F Z) C + _ = _ at u
  have := w.numbers
  have := w.size
  omega

lemma Board.four_nbr (w : Board F C X Y Z b p K g h) (e : F.Adj i j)
    (hj : j ∈ nines F Z) (a : hits F i C = 1) : j ∈ shortNine F C Z := by
  have := (w.hub (nine_sub F Z hj) (mem_filter.mp hj).2).1
  have := w.edge e
  exact mem_filter.mpr ⟨hj,by omega⟩

lemma Board.four_limit (w : Board F C X Y Z b p K g h)
    (a : hits F i C = 1) : hits F i (nines F Z) ≤ (shortNine F C Z).card :=
  card_le_card (fun _ hj => w.four_nbr (mem_trace.mp hj).1 (mem_trace.mp hj).2 a)

lemma Board.nbr_total (_w : Board F C X Y Z b p K g h) (i : Fin 23) :
    hits F i (nines F Z) + hits F i (normal F Z) = hits F i Z :=
  intersect_add F i (nine_sub F Z)

lemma Board.no_nbr (w : Board F C X Y Z b p K g h) (hi : i ∈ farRows F Z) :
    hits F i Z = hits F i (normal F Z) := by
  obtain ⟨inr,f⟩ := mem_sdiff.mp hi
  have s : ¬ 0 < hits F i (nines F Z) := fun h => f (mem_filter.mpr ⟨inr,h⟩)
  have := w.nbr_total i
  omega

lemma Board.both_sides (w : Board F C X Y Z b p K g h) (sub : S ⊆ Z) (fr : indep F S) :
    (∑ i ∈ S, (profit F C Y i + profit F C X i)) ≤ g+h := by
  rw [sum_add_distrib]
  exact Nat.add_le_add (w.left.pack S sub fr) (w.right.pack S sub fr)

lemma Board.missing_lower (w : Board F C X Y Z b p K g h) (s : S ⊆ X)
    (none : idle F X Y = ∅) :
    (∑ x ∈ S, miss F Y x) + 4 ≤ p + S.card := by
  have one (x) (hx : x ∈ X \ S) : 1 ≤ miss F Y x := by
    have d : hits F x Y ≠ 4 := fun z => by
      have u : x ∈ idle F X Y := mem_filter.mpr ⟨(mem_sdiff.mp hx).1,z⟩
      rw [none] at u
      exact notMem_empty _ u
    have := hits_le F x Y
    have := w.right.big
    unfold miss
    omega
  have t := floor_sum one
  have e := sum_sdiff (f := miss F Y) s
  change _ + _ = absent F X Y at e
  have := w.missing
  have := card_split s
  have := w.left.big
  omega

lemma Board.no_zero (w : Board F C X Y Z b p K g h) (none : idle F X Y = ∅)
    (i : Fin 23) : hits F i X * hits F i Y + 4 ≤ p + hits F i X := by
  have q := w.missing_lower (show traceOn F i X ⊆ X from inter_subset_right) none
  have t := floor_sum (I := traceOn F i X) fun _ hx => w.blank (mem_trace.mp hx).1
  exact (Nat.add_le_add_right t _).trans q

lemma Board.no_zero_pair (w : Board F C X Y Z b p K g h) (none : idle F X Y = ∅)
    (e : F.Adj i j) :
    hits F i X * hits F i Y + hits F j X * hits F j Y + 4 ≤ p + hits F i X + hits F j X := by
  let A := traceOn F i X
  let B := traceOn F j X
  have d : Disjoint A B := traces_disjoint w.tf e X
  have t := w.missing_lower (show A ∪ B ⊆ X from union_subset inter_subset_right inter_subset_right) none
  rw [card_union_of_disjoint d,sum_union d,← Nat.add_assoc p] at t
  have r := floor_sum (I := A) fun _ hx => w.blank (mem_trace.mp hx).1
  have u := floor_sum (I := B) fun _ hx => w.blank (mem_trace.mp hx).1
  exact (Nat.add_le_add_right (Nat.add_le_add r u) _).trans t

lemma Board.no_zero_mixed (w : Board F C X Y Z b p K g h) (none : idle F X Y = ∅)
    (x : 1 ≤ hits F i X) : hits F i Y ≤ 2 ∧ (hits F i Y = 2 → hits F i X = 1) := by
  have := w.no_zero none i
  have := w.five
  by_cases y : 3 ≤ hits F i Y
  · have := Nat.mul_le_mul (Nat.le_refl (hits F i X)) y
    omega
  refine ⟨by omega,fun e => ?_⟩
  have a := w.no_zero none i
  rw [e] at a
  omega

lemma Board.alternates (w : Board F C X Y Z b p K g h) (none : idle F X Y = ∅)
    (e : F.Adj i j) (x : 1 ≤ hits F i X) (y : hits F i Y = 2) (z : 1 ≤ hits F j X) :
    hits F j Y ≤ 1 := by
  have u := w.no_zero_pair none e
  rw [y] at u
  have := w.five
  by_contra! h
  have := Nat.mul_le_mul (Nat.le_refl (hits F j X)) h
  omega

lemma Board.contact_min (w : Board F C X Y Z b p K g h) (hi : i ∈ shortNine F C Z)
    (x : hits F i X = 1) :
    3*hits F i Z ≤ 1 + mass F (traceOn F i Z) C + mass F (traceOn F i Z) X ∧
    3*hits F i Z ≤ 1 + mass F (traceOn F i Z) C + mass F (traceOn F i Z) Y := by
  obtain ⟨r,a⟩ := mem_filter.mp hi
  obtain ⟨iz,d⟩ := mem_filter.mp r
  have t := w.compare iz d
  dsimp only at t
  rw [x] at t
  have := w.row i iz
  have := w.five
  omega

lemma Board.nbr_ordinary (w : Board F C X Y Z b p K g h) (hi : i ∈ nines F Z) :
    traceOn F i Z ⊆ closeRows F Z :=
  fun _ hj => w.close_edge hi (mem_trace.mp hj).1 (mem_trace.mp hj).2

lemma Peak.idle_covers (w : Peak F C X Y Z b p K g h) (hx : x ∈ idle F X Y) :
    12 ≤ (traceOn F x Z).card + b ∧ (∀ i ∈ traceOn F x Z, hits F i Y = 0) := by
  have q := w.idle_contact hx
  have := w.range
  have := w.five_eq
  exact ⟨show 12 ≤ hits F x Z + b by omega,q.2⟩

lemma Peak.pair_limit (w : Peak F C X Y Z b p K g h) (hx : x ∈ idle F X Y)
    (hy : y ∈ idle F Y X) (s : S ⊆ normal F Z)
    (pos : ∀ i ∈ S, 1 ≤ hits F i X ∧ 1 ≤ hits F i Y) :
    S.card + (shortNine F C Z).card + 16 ≤ 2*b := by
  let L := traceOn F x Z
  let R := traceOn F y Z
  let T := shortNine F C Z
  have a := w.idle_covers hx
  have c := w.flip.idle_covers hy
  have d : Disjoint L R := disjoint_left.mpr fun i hi hj => by
    have := a.2 i hi
    have := hit_pos (mem_trace.mp hj).1.symm (mem_filter.mp hy).1
    omega
  have e : Disjoint S T := disjoint_left.mpr fun i hi hj =>
    (mem_sdiff.mp (s hi)).2 (mem_filter.mp hj).1
  have z : Disjoint (L ∪ R) (S ∪ T) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have q : 1 ≤ hits F i X ∧ 1 ≤ hits F i Y := by
      rcases mem_union.mp hj with k|k
      · exact pos i k
      have := w.fours k
      omega
    rcases mem_union.mp hi with k|k
    · have := a.2 i k
      omega
    have := c.2 i k
    omega
  have u : (L ∪ R) ∪ (S ∪ T) ⊆ Z :=
    union_subset (union_subset inter_subset_right inter_subset_right)
      (union_subset (s.trans (normal_sub F Z)) ((filter_subset _ _).trans (nine_sub F Z)))
  have o := card_le_card u
  rw [card_union_of_disjoint z,card_union_of_disjoint d,card_union_of_disjoint e,w.nz] at o
  change 12 ≤ L.card + b ∧ _ at a
  change 12 ≤ R.card + b ∧ _ at c
  change S.card + T.card + _ ≤ _
  omega

lemma Board.degree_load (w : Board F C X Y Z b p K g h) (s : S ⊆ Z)
    (fr : indep F S) : (∑ j ∈ S, (hits F j Z + (8-F.degree j))) ≤ b + loss F Z := by
  rw [sum_add_distrib]
  exact Nat.add_le_add (w.count s fr).1 (sum_sub_le s)

lemma Peak.triple_load (w : Peak F C X Y Z b p K g h) (hi : i ∈ shortNine F C Z)
    (x : hits F i X = 1) (y : hits F i Y = 1) (none : idle F Y X = ∅) :
    (nines F Z).card = 5 ∧
    (∀ j ∈ traceOn F i Z, hits F j C = 1 ∧
      (hits F j X = 1 ∧ hits F j Y = 3 ∨ hits F j X = 3 ∧ hits F j Y = 0)) := by
  let T := traceOn F i Z
  have n : T.card = 3 := by change hits F i Z = _;have := w.fours hi;omega
  have sub : T ⊆ closeRows F Z := w.nbr_ordinary (mem_filter.mp hi).1
  have c := (w.contact_min hi x).1
  change 3*T.card ≤ 1 + mass F T C + mass F T X at c
  have high (j) (hj : j ∈ T) :
      4 + hits F j C + hits F j X ≤ 2*(hits F j Z + (8-F.degree j)) ∧
      (4 + hits F j C + hits F j X = 2*(hits F j Z + (8-F.degree j)) →
        hits F j C = 1 ∧ (hits F j X = 1 ∧ hits F j Y = 3 ∨ hits F j X = 3 ∧ hits F j Y = 0)) := by
    have := w.close_small (sub hj)
    have := w.row_bound (close_sub F Z (sub hj))
    have := w.row j (mem_trace.mp hj).2
    have := w.edge (mem_trace.mp hj).1
    by_cases q : hits F j Y = 0
    · omega
    have := w.toBoard.rev.no_zero_mixed none (show 1 ≤ hits F j Y by omega)
    omega
  have f (j) (hj : j ∈ T) := (high j hj).1
  have top := w.degree_load (show T ⊆ Z from inter_subset_right) (trace_ind w.tf i Z)
  have lim : (∑ j ∈ T, (4 + hits F j C + hits F j X)) =
      T.card*4 + mass F T C + mass F T X := by
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul]
  have s := sum_le_sum f
  rw [lim,← mul_sum] at s
  have r := w.range
  refine ⟨by omega,fun j hj => (high j hj).2 ?_⟩
  by_contra v
  have l := sum_lt_sum f ⟨j,hj,lt_of_le_of_ne (f j hj) v⟩
  rw [lim,← mul_sum] at l
  omega

lemma Peak.triple_empty (w : Peak F C X Y Z b p K g h) (hi : i ∈ shortNine F C Z)
    (x : hits F i X = 1) (y : hits F i Y = 1) (none : idle F Y X = ∅) : False := by
  let T := traceOn F i Z
  let N := nines F Z
  let U := shortNine F C Z
  obtain ⟨five,types⟩ := w.triple_load hi x y none
  have n : T.card = 3 := by change hits F i Z = _;have := w.fours hi;omega
  have sub : T ⊆ normal F Z := (w.nbr_ordinary (mem_filter.mp hi).1).trans (close_sub F Z)
  have f : indep F T := trace_ind w.tf i Z
  have r := w.range
  have eq : T = normal F Z := eq_of_subset_of_card_le sub (by omega)
  have q (j) (hj : j ∈ T) :
      3 + hits F j X ≤ profit F C Y j + profit F C X j + (8-F.degree j) ∧
      3 + (if hits F j Y = 0 then 1 else 0) ≤ hits F j Z + (8-F.degree j) := by
    have := types j hj
    have := w.row_bound (sub hj)
    have := w.row j (mem_trace.mp hj).2
    rw [w.value,w.toBoard.rev.value]
    split <;> omega
  have t := w.degree_load (show T ⊆ Z from inter_subset_right) f
  let P := T.filter fun j => hits F j Y = 0
  have hl : P.card ≤ 1 := by
    have a := (sum_le_sum (fun j (hj : j ∈ T) => (q j hj).2)).trans t
    rw [sum_add_distrib,sum_const,smul_eq_mul,sum_top] at a
    change T.card*3 + P.card ≤ _ at a
    omega
  have high : U = N := by
    have a := sum_le_sum (fun j (hj : j ∈ T) => (q j hj).1)
    rw [sum_add_distrib,sum_const,smul_eq_mul,sum_add_distrib] at a
    change T.card*3 + mass F T X ≤ (∑ j ∈ T, (profit F C Y j + profit F C X j)) + loss F T at a
    have cm : mass F T C = T.card*1 := exact_mass (fun _ hj => (types _ hj).1)
    have t1 := w.both_sides (show T ⊆ Z from inter_subset_right) f
    have lc : loss F T ≤ loss F Z := sum_sub_le inter_subset_right
    have c := (w.contact_min hi x).1
    change 3*T.card ≤ 1 + mass F T C + mass F T X at c
    have cnt := w.fours_count
    rw [← eq] at cnt
    refine eq_of_subset_of_card_le (filter_subset _ _) ?_
    change (nines F Z).card ≤ (shortNine F C Z).card
    omega
  have act : (idle F X Y).Nonempty := by
    by_contra v
    have e := not_nonempty_iff_eq_empty.mp v
    have tt : T ⊆ P := by
      intro j hj
      refine mem_filter.mpr ⟨hj,?_⟩
      have := types j hj
      have := w.no_zero_mixed e (show 1 ≤ hits F j X by omega)
      omega
    have := card_le_card tt
    omega
  obtain ⟨u,hu⟩ := act
  have l := w.idle_covers hu
  have small : traceOn F u Z ⊆ P := by
    intro j hj
    have jy := l.2 j hj
    refine mem_filter.mpr ⟨?_,jy⟩
    rw [eq]
    refine mem_sdiff.mpr ⟨(mem_trace.mp hj).2,fun jn => ?_⟩
    have ju : j ∈ U := high.symm ▸ (show j ∈ N from jn)
    have := w.fours ju
    omega
  have := card_le_card small
  omega

lemma Peak.triple (w : Peak F C X Y Z b p K g h) (hi : i ∈ shortNine F C Z)
    (x : hits F i X = 1) (y : hits F i Y = 1) : False := by
  rcases (idle F X Y).eq_empty_or_nonempty with u|⟨u,hu⟩
  · exact w.flip.triple_empty hi y x u
  rcases (idle F Y X).eq_empty_or_nonempty with v|⟨v,hv⟩
  · exact w.triple_empty hi x y v
  let T := traceOn F i Z
  let A := T.filter fun j => hits F j Z + (8-F.degree j) = 3
  have n : T.card = 3 := by change hits F i Z = _;have := w.fours hi;omega
  have sub : T ⊆ closeRows F Z := w.nbr_ordinary (mem_filter.mp hi).1
  have s : T ⊆ normal F Z := sub.trans (close_sub F Z)
  have f : indep F T := trace_ind w.tf i Z
  have r := w.range
  have a (j) (hj : j ∈ T) :
      4 ≤ (hits F j Z + (8-F.degree j)) +
        (if hits F j Z + (8-F.degree j) = 3 then 1 else 0) := by
    have := w.close_small (sub hj)
    have := w.row j (mem_trace.mp hj).2
    split <;> omega
  have count : 2 ≤ A.card := by
    have l := floor_sum a
    rw [sum_add_distrib,sum_top,n] at l
    change 3*4 ≤ (∑ j ∈ T, (hits F j Z + (8-F.degree j))) + A.card at l
    have := w.degree_load (show T ⊆ Z from inter_subset_right) f
    omega
  have wide (j) (hj : j ∈ A) :
      hits F j C = 1 ∧ 1 ≤ hits F j X ∧ 1 ≤ hits F j Y := by
    obtain ⟨jt,d⟩ := mem_filter.mp hj
    have := w.close_small (sub jt)
    have := w.row j (mem_trace.mp jt).2
    have := w.edge (mem_trace.mp jt).1
    omega
  have bound := w.pair_limit hu hv (show A ⊆ normal F Z from (filter_subset _ _).trans s)
    (fun j hj => (wide j hj).2)
  have pos : 0 < (shortNine F C Z).card := card_pos.mpr ⟨i,hi⟩
  have eq : T = normal F Z := eq_of_subset_of_card_le s (by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨jt,d⟩ := mem_filter.mp hj
  have k := w.four_limit (wide j hj).1
  have m := w.nbr_total j
  rw [← eq,indep_hits F f jt] at m
  have q : 8 - F.degree j ≤ loss F Z :=
    term_le_sum (f := fun z => 8 - F.degree z) (mem_trace.mp jt).2
  omega

lemma min_one_term {f : Fin 23 → ℕ} (a : ∀ i ∈ S, f i ≤ 3)
    (b : 3*S.card ≤ 1 + ∑ j ∈ S, f j) (hi : i ∈ S) : 2 ≤ f i := by
  have t := cap_sum (I := S.erase i) (fun j hj => a j (mem_erase.mp hj).2)
  have := card_erase_add_one hi
  rw [← add_sum_erase _ _ hi] at b
  omega

lemma Peak.close_positive (w : Peak F C X Y Z b p K g h) (hj : j ∈ closeRows F Z) :
    1 ≤ hits F j Y := by
  by_contra! no
  obtain ⟨i,hi,e⟩ := w.close_witness hj
  have jn := close_sub F Z hj
  have jz := normal_sub F Z jn
  have a : hits F j C = 1 := by
    have := w.close_small hj
    have := w.right.sees j jz
    omega
  have sh := w.four_nbr e hi a
  have t := w.fours sh
  have := w.row_bound jn
  have := w.edge e
  have x : hits F i X = 1 := by omega
  have y : 2 ≤ hits F i Y := by
    by_contra! n
    exact w.triple sh x (by omega)
  let T := traceOn F i Z
  have f (l) (hl : l ∈ T) : hits F l C + hits F l Y ≤ 3 := by
    have := w.close_small (w.nbr_ordinary hi hl)
    have := w.edge (mem_trace.mp hl).1
    omega
  have q := (w.contact_min sh x).2
  have s : 3*T.card ≤ 1 + ∑ l ∈ T, (hits F l C + hits F l Y) := by
    rw [sum_add_distrib,← Nat.add_assoc]
    exact q
  have := min_one_term f s (mem_trace.mpr ⟨e.symm,jz⟩)
  omega

lemma Peak.positive (w : Peak F C X Y Z b p K g h) (hi : i ∈ closeRows F Z) :
    1 ≤ hits F i X ∧ 1 ≤ hits F i Y := ⟨w.flip.close_positive hi,w.close_positive hi⟩

lemma Peak.no_two_one (w : Peak F C X Y Z b p K g h) (none : idle F Y X = ∅)
    (hi : i ∈ shortNine F C Z) (x : hits F i X = 2) (y : hits F i Y = 1) : False := by
  let T := traceOn F i Z
  have f (j) (hj : j ∈ T) : hits F j C + hits F j X ≤ 2 := by
    have a := w.nbr_ordinary (mem_filter.mp hi).1 hj
    have := w.close_small a
    have := w.toBoard.rev.alternates none (mem_trace.mp hj).1 y.ge x (w.positive a).2
    omega
  have u := cap_sum f
  rw [sum_add_distrib] at u
  change mass F (traceOn F i Z) C + mass F (traceOn F i Z) X ≤ hits F i Z*2 at u
  have := (w.toBoard.rev.contact_min hi y).2
  have := w.fours hi
  omega

lemma Peak.short_side (w : Peak F C X Y Z b p K g h) (none : idle F Y X = ∅)
    (hi : i ∈ shortNine F C Z) : hits F i X = 1 ∧ 2 ≤ hits F i Y := by
  have t := w.fours hi
  have u := w.toBoard.rev.no_zero_mixed none t.2.1
  by_cases q : hits F i X = 2
  · exact (w.no_two_one none hi q (by omega)).elim
  by_cases r : hits F i Y = 1
  · exact (w.triple hi (by omega) r).elim
  omega

lemma Peak.full_width (w : Peak F C X Y Z b p K g h) (none : idle F Y X = ∅)
    (hi : i ∈ closeRows F Z) :
    hits F i Z + (8-F.degree i) = 4 ∧
    ((hits F i C = 0 ∧ hits F i X = 1 ∧ hits F i Y = 3) ∨
     (hits F i C = 1 ∧ hits F i X + hits F i Y = 3)) := by
  have n := close_sub F Z hi
  have t := w.positive hi
  have r := w.row_bound n
  have := w.close_small hi
  have := w.row i (normal_sub F Z n)
  have := w.toBoard.rev.no_zero_mixed none t.2
  by_cases a : hits F i C = 1
  · obtain ⟨j,hj,e⟩ := w.close_witness hi
    have := w.short_side none (w.four_nbr e hj a)
    have := w.edge e
    omega
  omega

lemma Peak.has_idle (w : Peak F C X Y Z b p K g h) (none : idle F Y X = ∅) :
    (idle F X Y).Nonempty := by
  by_contra v
  have a := not_nonempty_iff_eq_empty.mp v
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (closeRows F Z).card from
    lt_of_lt_of_le (by decide : 0 < 2) w.many_near.1)
  have t := w.full_width none hi
  have z := w.no_zero_mixed a (w.positive hi).1
  obtain ⟨j,hj,e⟩ := w.close_witness hi
  have r := w.four_nbr e hj (by omega)
  have := w.short_side none r
  have := w.flip.short_side a r
  omega

lemma Board.mixed_rectangle (w : Board F C X Y Z b p K g h) (hi : i ∈ Z)
    (x : 1 ≤ hits F i X) (y : 1 ≤ hits F i Y) (v : 4 ≤ hits F i X + hits F i Y) :
    3 ≤ hits F i X * hits F i Y := by
  have := w.row i hi
  rcases (show hits F i X = 1 ∨ hits F i X = 2 ∨ hits F i X = 3 by omega) with q|q|q <;>
    rw [q] <;> omega

lemma Board.wide_free (w : Board F C X Y Z b p K g h)
    (all : ∀ i ∈ S, 3 ≤ hits F i X * hits F i Y) : indep F S := by
  intro i hi j hj e
  have := w.edge e
  have := all i hi
  have := all j hj
  have := w.five
  omega

lemma Peak.both_four (w : Peak F C X Y Z b p K g h) (hx : x ∈ idle F X Y)
    (hy : y ∈ idle F Y X) (small : b = 9) : False := by
  let S := closeRows F Z
  let N := shortNine F C Z
  have u := w.pair_limit hx hy (close_sub F Z) (fun _ hi => w.positive hi)
  have := w.many_near
  have r := w.range
  have size : S.card = 2 := by change (closeRows F Z).card = 2;omega
  have zero : N.card = 0 := by change (shortNine F C Z).card = 0;omega
  have hh : (nines F Z).card = 4 := by
    by_contra v
    have e : S = normal F Z := w.many_near.2 (by omega)
    rw [e] at size
    omega
  have sub : S ⊆ Z := (close_sub F Z).trans (normal_sub F Z)
  have t (i) (hi : i ∈ S) :
      hits F i C = 0 ∧ hits F i X + hits F i Y = 4 ∧ F.degree i = 8 := by
    obtain ⟨j,hj,e⟩ := w.close_witness hi
    have q : hits F i C ≠ 1 := fun a => by
      have t : 0 < N.card := card_pos.mpr ⟨j,w.four_nbr e hj a⟩
      omega
    have v : 8 - F.degree i ≤ loss F Z := term_le_sum (f := fun z => 8-F.degree z) (sub hi)
    have := w.row_bound (close_sub F Z hi)
    have := w.row i (sub hi)
    have := w.close_small hi
    omega
  have fr : indep F S := w.wide_free (fun _ hi =>
    w.mixed_rectangle (sub hi) (w.positive hi).1 (w.positive hi).2 (t _ hi).2.1.ge)
  have cost (i) (hi : i ∈ S) : 8 ≤ profit F C Y i + profit F C X i := by
    rw [w.value,w.toBoard.rev.value]
    have := t i hi
    omega
  have low := (floor_sum cost).trans (w.both_sides sub fr)
  have cap := w.fours_count
  change _ = _ + N.card at cap
  have pos (i) (hi : i ∈ normal F Z) : 1 ≤ hits F i X ∧ 1 ≤ hits F i Y := by
    have a : hits F i C ≤ mass F (normal F Z) C :=
      term_le_sum (f := fun z => hits F z C) hi
    exact w.mixed (normal_sub F Z hi) (by omega)
  have := w.pair_limit hx hy (Subset.refl (normal F Z)) pos
  omega

lemma Peak.both (w : Peak F C X Y Z b p K g h) (hx : x ∈ idle F X Y)
    (hy : y ∈ idle F Y X) : False := by
  by_cases q : b = 9
  · exact w.both_four hx hy q
  have r := w.range
  have eq := w.many_near.2 (by omega)
  let R := normal F Z
  have n : R.card = 3 := by unfold R;omega
  have close (i) (hi : i ∈ R) : i ∈ closeRows F Z := eq.symm ▸ hi
  have t := w.pair_limit hx hy (Subset.refl R) (fun _ hi => w.positive (close _ hi))
  have small : (shortNine F C Z).card ≤ 1 := by omega
  have data (i) (hi : i ∈ R) : F.degree i = 8 ∧ hits F i C ≤ 1 ∧
      1 ≤ hits F i X ∧ 1 ≤ hits F i Y := by
    have d : 8 - F.degree i ≤ loss F Z :=
      term_le_sum (f := fun z => 8-F.degree z) (normal_sub F Z hi)
    have := w.d_ord hi
    exact ⟨by omega,w.close_small (close _ hi),w.positive (close _ hi)⟩
  have fr : indep F R := by
    refine w.wide_free fun i hi => ?_
    have a := data i hi
    have iz := normal_sub F Z hi
    have u := w.row i iz
    apply w.mixed_rectangle iz a.2.2.1 a.2.2.2
    by_contra! h
    have e : hits F i C = 1 := by have := w.row_bound hi;omega
    have := w.four_limit e
    have v := cap_one F hi
    have b : hits F i (nines F Z) + hits F i R = hits F i Z := w.nbr_total i
    omega
  have all (i) (hi : i ∈ R) : hits F i Z = 4 := by
    have v := data i hi
    have a := w.row i (normal_sub F Z hi)
    have t := w.row_bound hi
    have b : hits F i (nines F Z) + hits F i R = hits F i Z := w.nbr_total i
    rw [indep_hits F fr hi] at b
    by_cases q : hits F i C = 1
    · have := w.four_limit q
      omega
    omega
  have cap := (w.count (show R ⊆ Z from normal_sub F Z) fr).1
  rw [exact_mass all,n] at cap
  omega

lemma mass_two (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (q : S.card = 2) :
    mass F S S ≤ 2 := by
  have t : mass F S S ≤ S.card*1 := cap_sum (fun i hi => by
    have := cap_one F hi
    omega)
  omega

lemma Peak.four_core (w : Peak F C X Y Z b p K g h) (none : idle F Y X = ∅)
    (hh : (nines F Z).card = 4) :
    (closeRows F Z).card = 2 ∧ indep F (closeRows F Z) ∧
    (farRows F Z).card = 2 ∧ 0 < mass F (farRows F Z) (farRows F Z) := by
  let S := closeRows F Z
  let L := farRows F Z
  have r := w.range
  have n : L.card + S.card = (normal F Z).card := card_split (close_sub F Z)
  have size : 2 ≤ S.card := w.many_near.1
  have q (i) (hi : i ∈ S) : hits F i Z = 4 := by
    have := w.full_width none hi
    have v : 8 - F.degree i ≤ loss F Z :=
      term_le_sum (f := fun z => 8-F.degree z) (normal_sub F Z (close_sub F Z hi))
    omega
  have t : 2 * mass F S Z + mass F L L = 2*b + mass F S S := w.close_mass
  rw [exact_mass q] at t
  have first := mantel4 w.tf (S := S) (by omega)
  have second := mantel3 w.tf (S := S) (by omega)
  have nl : L.card = 2 := by omega
  have := mass_two F nl
  exact ⟨show S.card = 2 by omega,free_of_mass (show mass F S S = 0 by omega),nl,
    show 0 < mass F L L by omega⟩

lemma Peak.idle_nines (w : Peak F C X Y Z b p K g h) (hx : x ∈ idle F X Y) :
    hits F x (nines F Z) + (shortNine F C Z).card ≤ (nines F Z).card := by
  have s : shortNine F C Z ⊆ nines F Z := filter_subset _ _
  have f : traceOn F x (nines F Z) ⊆ nines F Z \ shortNine F C Z := by
    intro i hi
    obtain ⟨e,j⟩ := mem_trace.mp hi
    refine mem_sdiff.mpr ⟨j,fun v => ?_⟩
    have := w.fours v
    have := (w.idle_contact hx).2 i (mem_trace.mpr ⟨e,nine_sub F Z j⟩)
    omega
  have q : hits F x (nines F Z) ≤ (nines F Z \ shortNine F C Z).card := card_le_card f
  have := card_split s
  omega

lemma Board.none_close (w : Board F C X Y Z b p K g h)
    (l : (farRows F Z).card = 2) (m : 0 < mass F (farRows F Z) (farRows F Z))
    (e : hits F i (closeRows F Z) = 0) : hits F i (normal F Z) ≤ 1 := by
  have t := intersect_add F i (close_sub F Z)
  change _ + hits F i (farRows F Z) = _ at t
  have := hits_le F i (farRows F Z)
  by_contra! h
  have f := full_hits.mp (show hits F i (farRows F Z) = (farRows F Z).card by omega)
  obtain ⟨j,hj,k,hk,a⟩ := edge_exists m
  exact common_free w.tf (f _ hj) (f _ hk) a

lemma Peak.idle_excludes (w : Peak F C X Y Z b p K g h) (hx : x ∈ idle F X Y) :
    hits F x (closeRows F Z) = 0 := by
  apply (zero_iff _ _ _).mpr
  intro i hi e
  have iz := normal_sub F Z (close_sub F Z hi)
  have := w.close_positive hi
  have := (w.idle_contact hx).2 i (mem_trace.mpr ⟨e,iz⟩)
  omega

lemma Peak.four (w : Peak F C X Y Z b p K g h) (none : idle F Y X = ∅)
    (hh : (nines F Z).card = 4) : False := by
  obtain ⟨x,hx⟩ := w.has_idle none
  obtain ⟨size,fr,l,m⟩ := w.four_core none hh
  have r := w.range
  have u := w.nbr_total x
  have v := w.idle_contact hx
  have t := w.idle_nines hx
  have small := w.none_close l m (w.idle_excludes hx)
  have := w.five_eq
  have sub := (close_sub F Z).trans (normal_sub F Z)
  have all (i) (hi : i ∈ closeRows F Z) : 6 ≤ profit F C X i := by
    have q := w.full_width none hi
    have z := w.nbr_total i
    have n := w.none_close l m (indep_hits F fr hi)
    have d : 8 - F.degree i ≤ loss F Z :=
      term_le_sum (f := fun z => 8-F.degree z) (sub hi)
    have a : hits F i C = 0 := by
      by_contra fail
      have := w.four_limit (show hits F i C = 1 by omega)
      omega
    rw [w.toBoard.rev.value]
    omega
  have cap := (floor_sum all).trans (w.right.pack _ sub fr)
  have := w.right.base
  omega

lemma Peak.blank_pair (w : Peak F C X Y Z b p K g h) (none : idle F Y X = ∅)
    (hi : i ∈ closeRows F Z) (hj : j ∈ closeRows F Z) (a : hits F i C = 0)
    (c : hits F j C = 0) : i = j := by
  by_contra ne
  have s := w.full_width none hi
  have t := w.full_width none hj
  have sub := (close_sub F Z).trans (normal_sub F Z)
  have f : indep F {i,j} := by
    have no : ¬ F.Adj i j := fun e => by
      have q := w.edge e
      rw [show hits F i X = 1 by omega,show hits F j X = 1 by omega] at q
      have := w.five
      omega
    intro l hl k hk
    simp only [mem_insert,mem_singleton] at hl hk
    have no' : ¬ F.Adj j i := fun e => no e.symm
    rcases hl with rfl|rfl <;> rcases hk with rfl|rfl <;> simp [no,no']
  have v := w.right.pack _ (insert_subset (sub hi) (singleton_subset_iff.mpr (sub hj))) f
  change (∑ z ∈ ({i,j} : Finset _), profit F C X z) ≤ h at v
  rw [sum_insert (by simpa using ne),sum_singleton,w.toBoard.rev.value,w.toBoard.rev.value] at v
  have q := pair_sum_le (f := fun k => 8-F.degree k) (sub hi) (sub hj) (Ne.symm ne)
  change _ + _ ≤ loss F Z at q
  have := w.right.base
  have := w.range
  omega

lemma Peak.five_core (w : Peak F C X Y Z b p K g h) (none : idle F Y X = ∅)
    (hh : (nines F Z).card = 5) :
    (shortNine F C Z).card ≤ 3 ∧ mass F (normal F Z) (normal F Z) = 4 ∧
    7 ≤ mass F (nines F Z) Z ∧ (∀ i ∈ normal F Z, 1 ≤ hits F i (normal F Z)) := by
  let R := normal F Z
  have eq := w.many_near.2 hh
  have r := w.range
  have n : R.card = 3 := by unfold R;omega
  obtain ⟨x,hx⟩ := w.has_idle none
  have u := w.nbr_total x
  have v := w.idle_contact hx
  have t := w.idle_nines hx
  have z := w.idle_excludes hx
  rw [eq] at z
  have := w.five_eq
  have f (i) (hi : i ∈ R) : hits F i Z + (8-F.degree i) = 4 :=
    (w.full_width none (eq.symm ▸ hi)).1
  have sum := trace_sum f
  rw [sum_add_distrib] at sum
  change mass F R Z + loss F R = _ at sum
  have dl : loss F R ≤ loss F Z := sum_sub_le (normal_sub F Z)
  have m := mantel3 w.tf n.le
  have q : 2*mass F R Z = 2*b + mass F R R := w.normal_mass
  have p := msplit F Z (nine_sub F Z)
  change mass F R Z + mass F (nines F Z) Z = _ at p
  have := w.inside
  refine ⟨by omega,show mass F R R = _ by omega,by omega,fun i hi => ?_⟩
  have h := remove_one F (show i ∈ R from hi)
  have k := card_split (singleton_subset_iff.mpr (show i ∈ R from hi))
  rw [card_singleton] at k
  have := mass_two F (S := R \ {i}) (by omega)
  change 1 ≤ hits F i R
  omega

lemma Board.nbr_short (w : Board F C X Y Z b p K g h) (a : hits F i C = 1) :
    hits F i (nines F Z) = hits F i (shortNine F C Z) := by
  have s : traceOn F i (nines F Z) ⊆ traceOn F i (shortNine F C Z) :=
    fun _ hj => mem_trace.mpr ⟨(mem_trace.mp hj).1,
      w.four_nbr (mem_trace.mp hj).1 (mem_trace.mp hj).2 a⟩
  exact le_antisymm (card_le_card s) (hit_mono F (filter_subset _ _))

lemma Peak.five_edge (w : Peak F C X Y Z b p K g h) (none : idle F Y X = ∅)
    (hh : (nines F Z).card = 5) (hi : i ∈ normal F Z) (hj : j ∈ normal F Z)
    (e : F.Adj i j) (a : hits F i C = 1) (c : hits F j C = 1) : False := by
  have r := w.range
  have eq := w.many_near.2 hh
  have m := (w.five_core none hh).1
  have d := pair_sum_le (f := fun k => 8-F.degree k)
    (normal_sub F Z hi) (normal_sub F Z hj) e.ne.symm
  change _ + _ ≤ loss F Z at d
  have s := w.nbr_total i
  have t := w.nbr_total j
  rw [w.nbr_short a] at s
  rw [w.nbr_short c] at t
  have u := (w.full_width none (eq.symm ▸ hi)).1
  have v := (w.full_width none (eq.symm ▸ hj)).1
  have first : hits F i (normal F Z) + hits F j (normal F Z) ≤ (normal F Z).card :=
    meet_bound F w.tf _ e
  have second : hits F i (shortNine F C Z) + hits F j (shortNine F C Z) ≤
      (shortNine F C Z).card := meet_bound F w.tf _ e
  omega

lemma Peak.five_degree (w : Peak F C X Y Z b p K g h) (none : idle F Y X = ∅)
    (hh : (nines F Z).card = 5) (hi : i ∈ nines F Z) : hits F i Z ≤ 1 := by
  let T := traceOn F i Z
  have sub : T ⊆ closeRows F Z := w.nbr_ordinary hi
  by_cases a : hits F i C = 4
  · have u : i ∈ shortNine F C Z := mem_filter.mpr ⟨hi,a⟩
    have r := w.short_side none u
    have small (j) (hj : j ∈ T) : hits F j C + hits F j Y ≤ 2 := by
      have jn := close_sub F Z (sub hj)
      have := w.edge (mem_trace.mp hj).1
      have := w.full_width none (sub hj)
      have c : hits F j C = 1 := by omega
      obtain ⟨k,hk⟩ := card_pos.mp ((w.five_core none hh).2.2.2 j jn)
      obtain ⟨e,kn⟩ := mem_trace.mp hk
      have z := w.full_width none ((w.many_near.2 hh).symm ▸ kn)
      have f : hits F k C ≠ 1 := w.five_edge none hh jn kn e c
      have := w.edge e
      omega
    have t := cap_sum small
    rw [sum_add_distrib] at t
    change mass F (traceOn F i Z) C + mass F (traceOn F i Z) Y ≤ hits F i Z * 2 at t
    have := (w.contact_min u r.1).2
    omega
  have high := (w.hub (nine_sub F Z hi) (mem_filter.mp hi).2).1
  have blank (j) (hj : j ∈ T) : hits F j C = 0 := by
    have := w.edge (mem_trace.mp hj).1
    omega
  exact card_le_one.mpr (fun _ hj _ hk =>
    w.blank_pair none (sub hj) (sub hk) (blank _ hj) (blank _ hk))

lemma Peak.one_idle (w : Peak F C X Y Z b p K g h) (none : idle F Y X = ∅) :
    False := by
  have := w.range
  by_cases e : (nines F Z).card = 4
  · exact w.four none e
  have hh : (nines F Z).card = 5 := by omega
  have cap : mass F (nines F Z) Z ≤ (nines F Z).card * 1 := cap_sum
    (fun _ hi => w.five_degree none hh hi)
  have := (w.five_core none hh).2.2.1
  omega

lemma Peak.impossible (w : Peak F C X Y Z b p K g h) : False := by
  rcases (idle F X Y).eq_empty_or_nonempty with u|⟨u,hu⟩
  · exact w.flip.one_idle u
  rcases (idle F Y X).eq_empty_or_nonempty with v|⟨v,hv⟩
  · exact w.one_idle v
  exact w.both hu hv

lemma Board.four_or_less (w : Board F C X Y Z b p K g h) : p ≤ 4 := by
  by_contra! no
  have := w.five
  exact Peak.impossible (show Peak F C X Y Z b p K g h from ⟨w,by omega⟩)

/- Rows missed by every common neighbor. -/
abbrev bare (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (C Z : Finset (Fin 23)) :=
  (normal F Z).filter fun i => hits F i C = 0

abbrev innerRows (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (C Z : Finset (Fin 23)) :=
  normal F Z \ bare F C Z

lemma Board.nine_full (w : Board F C X Y Z b p K g h) (hi : i ∈ nines F Z) :
    hits F i C = 5 :=
  (w.hub (nine_sub F Z hi) (mem_filter.mp hi).2).2 w.four_or_less

lemma Board.regular_counts (w : Board F C X Y Z b p K g h) :
    g+h + mass F (normal F Z) C + loss F Z = 4*(normal F Z).card := by
  have t : shortNine F C Z = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    have := w.nine_full (mem_filter.mp hi).1
    have := (mem_filter.mp hi).2
    omega
  have e := w.fours_count
  rwa [t,card_empty,add_zero] at e

lemma bare_sub (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (C Z : Finset (Fin 23)) :
    bare F C Z ⊆ Z := (filter_subset _ _).trans (normal_sub F Z)

lemma inner_sub (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (C Z : Finset (Fin 23)) :
    innerRows F C Z ⊆ Z := sdiff_subset.trans (normal_sub F Z)

lemma Board.inner_pos (_w : Board F C X Y Z b p K g h) (hi : i ∈ innerRows F C Z) :
    1 ≤ hits F i C := by
  obtain ⟨r,n⟩ := mem_sdiff.mp hi
  by_contra! h
  exact n (mem_filter.mpr ⟨r,by omega⟩)

lemma Board.avoid_high (w : Board F C X Y Z b p K g h) (hi : i ∈ innerRows F C Z)
    (hj : j ∈ nines F Z) : ¬ F.Adj i j := by
  intro e
  have := w.inner_pos hi
  have := w.nine_full hj
  have := w.edge e
  omega

lemma Board.support (w : Board F C X Y Z b p K g h) (hc : x ∈ C)
    (hi : i ∈ innerRows F C Z) (no : ¬ F.Adj i x) :
    ∃ j ∈ innerRows F C Z, F.Adj i j ∧ F.Adj x j := by
  obtain ⟨j,hj,e,v⟩ := (w.column x hc).2 i (inner_sub F C Z hi) no
  have r : j ∈ normal F Z := mem_sdiff.mpr ⟨hj,fun h => w.avoid_high hi h e⟩
  have z : 1 ≤ hits F j C := hit_pos v.symm hc
  exact ⟨j,mem_sdiff.mpr ⟨r,fun a => by have := (mem_filter.mp a).2;omega⟩,e,v⟩

lemma Board.support_bound (w : Board F C X Y Z b p K g h) (hc : x ∈ C) :
    2*(innerRows F C Z).card ≤
    2*hits F x (innerRows F C Z) + mass F (innerRows F C Z) (innerRows F C Z) ∧
    ((innerRows F C Z).Nonempty → 1 ≤ hits F x (innerRows F C Z)) := by
  let L := innerRows F C Z
  let S := traceOn F x L
  have sub : S ⊆ L := inter_subset_right
  have u := ind_account F sub (trace_ind w.tf x L)
  have f (i) (hi : i ∈ L \ S) : 1 ≤ hits F i S := by
    obtain ⟨il,n⟩ := mem_sdiff.mp hi
    obtain ⟨j,hj,e,v⟩ := w.support hc il (fun a => n (mem_trace.mpr ⟨a.symm,il⟩))
    exact hit_pos e (mem_trace.mpr ⟨v,hj⟩)
  have a : (L \ S).card*1 ≤ mass F (L \ S) S := floor_sum f
  rw [sym_mass,indep_cross F sub (trace_ind w.tf x L)] at a
  have := card_split sub
  refine ⟨show 2*L.card ≤ 2*S.card + mass F L L by omega,?_⟩
  rintro ⟨i,hi⟩
  by_cases q : F.Adj i x
  · exact hit_pos q.symm hi
  obtain ⟨j,hj,_,e⟩ := w.support hc hi q
  exact hit_pos e hj

lemma Board.inner_bound (w : Board F C X Y Z b p K g h) :
    let L := innerRows F C Z
    let T := bare F C Z
    L.card + T.card + (nines F Z).card = 8 ∧
    g+h + mass F L C + loss F Z = 4*(L.card+T.card) ∧
    10*L.card ≤ 2 * mass F L C + 5 * mass F L L ∧
    (0 < L.card → 5 ≤ mass F L C) := by
  let L := innerRows F C Z
  let T := bare F C Z
  have b : T ⊆ normal F Z := filter_subset _ _
  have n : L.card + T.card = (normal F Z).card := card_split b
  have t := w.regular_counts
  have a : mass F L C + mass F T C = mass F (normal F Z) C := msplit F C b
  rw [show mass F T C = 0 from sum_eq_zero (fun _ hi => (mem_filter.mp hi).2)] at a
  have := w.size
  have e := floor_sum (I := C) fun _ hx => (w.support_bound hx).1
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,w.nc] at e
  change 5 * (2*L.card) ≤ 2*mass F C L + 5*mass F L L at e
  rw [sym_mass F C L] at e
  change L.card + T.card + _ = _ ∧ g+h + mass F L C + loss F Z = 4*(L.card+T.card) ∧
    10*L.card ≤ 2*mass F L C + 5*mass F L L ∧ (0 < L.card → 5 ≤ mass F L C)
  refine ⟨by omega,by omega,by omega,fun pos => ?_⟩
  rw [sym_mass F L C]
  have z : C.card * 1 ≤ mass F C L := floor_sum fun _ hc =>
    (w.support_bound hc).2 (card_pos.mp pos)
  rw [w.nc] at z
  exact z

lemma Board.crowd (w : Board F C X Y Z b p K g h) (x : Fin 23) :
    hits F x (bare F C Z) + hits F x X + hits F x Y ≤ 4 := by
  let T := bare F C Z
  let U := T ∪ X ∪ Y
  have s : T ⊆ Z := bare_sub F C Z
  have t : Disjoint T X := w.left.away.symm.mono_left s
  have y : Disjoint (T ∪ X) Y :=
    disjoint_union_left.mpr ⟨w.right.away.symm.mono_left s,w.xy⟩
  have d : Disjoint C U := disjoint_union_right.mpr
    ⟨disjoint_union_right.mpr ⟨w.cz.mono_right s,w.left.sep⟩,w.right.sep⟩
  have f : indep F C := free_part w.left.free subset_union_left
  have none : ∀ i ∈ C, ∀ j ∈ traceOn F x U, ¬ F.Adj i j := by
    intro i hi j hj
    rcases mem_union.mp (mem_trace.mp hj).2 with q|q
    · rcases mem_union.mp q with a|a
      · exact fun e => (zero_iff F j C).mp (mem_filter.mp a).2 i hi e.symm
      exact w.left.free i (mem_union_left _ hi) j (mem_union_right _ a)
    exact w.right.free i (mem_union_left _ hi) j (mem_union_right _ q)
  have bound := w.cap _ (join_free f (trace_ind w.tf x U) none)
  rw [card_union_of_disjoint (d.mono_right inter_subset_right),w.nc] at bound
  change 5 + hits F x (T ∪ X ∪ Y) ≤ 9 at bound
  rw [hit_join F x y,hit_join F x t] at bound
  change hits F x T + _ + _ ≤ 4
  omega

lemma Board.bare_width (w : Board F C X Y Z b p K g h) :
    mass F (bare F C Z) X ≤ p := by
  let T := bare F C Z
  have f (i) (_hi : i ∈ X) : hits F i T + hits F i Y ≤ 4 := by
    have := w.crowd i
    unfold T
    omega
  have e := cap_sum f
  rw [sum_add_distrib,w.left.big] at e
  change mass F X T + mass F X Y ≤ _ at e
  rw [sym_mass F X T] at e
  have := w.gap
  change mass F T X ≤ p
  omega

lemma Board.inner_mass (w : Board F C X Y Z b p K g h) :
    2 * mass F (bare F C Z) Z + mass F (innerRows F C Z) (innerRows F C Z) =
      2*b + mass F (bare F C Z) (bare F C Z) := by
  let L := innerRows F C Z
  have q := w.split_mass (bare_sub F C Z)
  have s : Z \ bare F C Z = L ∪ nines F Z := by
    ext x
    simp only [L,innerRows,normal,mem_sdiff,mem_union]
    have a : x ∈ nines F Z → x ∈ Z := fun h => nine_sub F Z h
    have b : x ∈ bare F C Z → x ∈ Z ∧ x ∉ nines F Z :=
      fun h => mem_sdiff.mp (mem_filter.mp h).1
    tauto
  have d : Disjoint L (nines F Z) :=
    disjoint_left.mpr fun _ hl hn => (mem_sdiff.mp (mem_sdiff.mp hl).1).2 hn
  have m : mass F L (nines F Z) = 0 := no_mass (fun _ hl _ hn => w.avoid_high hl hn)
  rw [s,edge_split F d,mass_zero F w.high,m] at q
  change _ + mass F L L = _
  omega

lemma Board.bare_cost (w : Board F C X Y Z b p K g h) :
    let T := bare F C Z
    mass F T Z + mass F T X + mass F T Y + loss F T = 8*T.card ∧
    mass F T X + mass F T Y ≤ 2*p ∧
    mass F T X + mass F T Y + mass F T T ≤ 4*T.card ∧
    2 * mass F T Z ≤ g+h+2+2*mass F T T ∧ loss F T ≤ loss F Z := by
  let T := bare F C Z
  have sub : T ⊆ Z := bare_sub F C Z
  have q (i) (hi : i ∈ T) :
      hits F i Z + hits F i X + hits F i Y + (8-F.degree i) = 8 := by
    have := w.row i (sub hi)
    have := (mem_filter.mp hi).2
    have := w.d_ord (mem_filter.mp hi).1
    omega
  have v := trace_sum q
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib] at v
  have t := cap_sum (I := T) fun i _ => w.crowd i
  rw [sum_add_distrib,sum_add_distrib] at t
  change mass F T T + mass F T X + mass F T Y ≤ T.card*4 at t
  have left := w.marginal sub (empty_subset _)
  have right := w.rev.marginal sub (empty_subset _)
  have m : mass F T C = 0 := sum_eq_zero fun _ h => (mem_filter.mp h).2
  rw [show mass F ∅ Z = 0 from sum_empty,m] at left right
  refine ⟨?_,?_,show mass F T X + mass F T Y + mass F T T ≤ 4*T.card by omega,
    show 2*mass F T Z ≤ g+h+2+2*mass F T T by omega,sum_sub_le sub⟩
  · rw [Nat.mul_comm]
    exact v
  have := w.bare_width
  have := w.rev.bare_width
  omega

lemma Board.bare_two (w : Board F C X Y Z b p K g h) :
    (bare F C Z).card ≤ 2 := by
  have a := w.bare_cost
  dsimp only at a
  have := w.inner_mass
  have := w.bounds
  have := w.size
  omega

lemma Board.bare_product (w : Board F C X Y Z b p K g h) (e : F.Adj i j)
    (hi : i ∈ bare F C Z) (hj : j ∈ bare F C Z) :
    hits F i X + hits F j X + (hits F i Y + hits F j Y) ≤ p + 2 := by
  have one (k) (hk : k ∈ bare F C Z) :
      hits F k X + hits F k Y ≤ hits F k X * hits F k Y + 1 := by
    have v := w.row k (bare_sub F C Z hk)
    have := w.mixed (bare_sub F C Z hk) (mem_filter.mp hk).2
    rcases (show hits F k X = 1 ∨ hits F k X = 2 ∨ hits F k X = 3 by omega) with x|x|x <;>
      rw [x] <;> omega
  have := one i hi
  have := one j hj
  have := w.edge e
  omega

lemma Board.bare_one (w : Board F C X Y Z b p K g h) :
    (bare F C Z).card ≤ 1 := by
  let T := bare F C Z
  have n0 : T.card ≤ 2 := w.bare_two
  by_contra! h
  have n : T.card = 2 := by change 1 < T.card at h;omega
  have lim : mass F T T ≤ 2 := mass_two F n
  have split : mass F T T = 0 ∨ mass F T X + mass F T Y ≤ p+2 := by
    by_cases q : mass F T T = 0
    · exact Or.inl q
    obtain ⟨i,hi,j,hj,e⟩ := edge_exists (Nat.pos_of_ne_zero q)
    have ne : i ∉ ({j} : Finset _) := by simpa using e.ne
    have d : ({i,j} : Finset _) = T :=
      eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
        (by rw [card_insert_of_notMem ne,card_singleton,n])
    right
    rw [← d]
    unfold mass
    rw [sum_insert ne,sum_insert ne,sum_singleton,sum_singleton]
    exact w.bare_product e hi hj
  have a := w.inner_bound
  have b0 := w.bare_cost
  dsimp only at a b0
  have := w.many
  have := w.four_or_less
  have := w.inner_mass
  have := w.bounds
  have := w.twice
  have := w.numbers
  have := w.size
  unfold T at n lim split
  omega

lemma Board.bare_eq (w : Board F C X Y Z b p K g h) (hi : i ∈ bare F C Z) :
    bare F C Z = {i} :=
  eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by rw [card_singleton]; exact w.bare_one)
    |>.symm

lemma Board.nine_tip (w : Board F C X Y Z b p K g h) (hi : i ∈ bare F C Z)
    (hj : j ∈ nines F Z) : traceOn F j Z ⊆ {i} := by
  rw [← w.bare_eq hi]
  intro k hk
  have far := w.nbr_ordinary hj hk
  have := w.nine_full hj
  have := w.edge (mem_trace.mp hk).1
  exact mem_filter.mpr ⟨close_sub F Z far,by omega⟩

lemma Board.inner_of (w : Board F C X Y Z b p K g h) (hi : i ∈ bare F C Z)
    (hj : j ∈ normal F Z) (ne : j ≠ i) : j ∈ innerRows F C Z := by
  refine mem_sdiff.mpr ⟨hj,?_⟩
  rw [w.bare_eq hi]
  exact fun a => ne (mem_singleton.mp a)

lemma Board.single_inner (w : Board F C X Y Z b p K g h) (hi : i ∈ bare F C Z) :
    2 * hits F i Z + mass F (innerRows F C Z) (innerRows F C Z) = 2*b ∧
    (innerRows F C Z).card + 1 + (nines F Z).card = 8 ∧
    (8-F.degree i) + loss F (innerRows F C Z) ≤ loss F Z := by
  have t := w.inner_mass
  have c := w.inner_bound.1
  rw [w.bare_eq hi,card_singleton] at c
  rw [w.bare_eq hi,mass_zero F (show indep F {i} by simp [indep]),
    show mass F {i} Z = hits F i Z from sum_singleton _ _,add_zero] at t
  have eq := sum_sdiff (f := fun z => 8-F.degree z)
    (show bare F C Z ⊆ normal F Z from filter_subset _ _)
  change loss F (innerRows F C Z) + loss F (bare F C Z) = loss F (normal F Z) at eq
  have v : loss F (bare F C Z) = 8-F.degree i := by
    rw [w.bare_eq hi]
    exact sum_singleton _ _
  have := (show loss F (normal F Z) ≤ loss F Z from sum_sub_le (normal_sub F Z))
  exact ⟨t,c,by omega⟩

lemma Board.bare_nines (w : Board F C X Y Z b p K g h) (hi : i ∈ bare F C Z)
    (x : hits F i X = 2) (y : hits F i Y = 2) :
    ∀ j ∈ nines F Z, hits F j Z = 0 := by
  intro j hj
  obtain ⟨jz,d⟩ := mem_filter.mp hj
  have q := w.nine_tip hi hj
  have t : hits F j Z ≤ 1 := (card_le_card q).trans (card_singleton _).le
  by_contra! h
  obtain ⟨r,hr⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  have e : F.Adj j i := (mem_singleton.mp (q hr)) ▸ (mem_trace.mp hr).1
  have a := w.edge e
  rw [x,y] at a
  have := w.four_or_less
  have := w.nine_full hj
  have := w.row j jz
  have := Nat.mul_eq_zero.mp (show hits F j X * hits F j Y = 0 by omega)
  omega

lemma Board.bare_grid (w : Board F C X Y Z b p K g h) (hi : i ∈ bare F C Z)
    (x : hits F i X = 2) (y : hits F i Y = 2) : False := by
  let R := normal F Z
  let A := traceOn F i Z
  let B := R \ A
  have iz := bare_sub F C Z hi
  have ir := (mem_filter.mp hi).1
  have t := w.area i
  rw [x,y] at t
  have high := w.bare_nines hi x y
  have c := w.on_nines high
  have u := w.numbers
  have := w.many
  have := w.four_or_less
  have := w.size
  have := w.twice
  have := w.fee
  have n : R.card = 6 := by
    change (normal F Z).card = 6
    by_contra v
    have z := mantel5 w.tf (S := normal F Z) (by omega)
    omega
  have nr : (normal F Z).card = 6 := n
  have m : A.card = 4 := by
    have d : 8 - F.degree i ≤ loss F Z := term_le_sum (f := fun z => 8-F.degree z) iz
    have := w.d_ord ir
    have := (mem_filter.mp hi).2
    have := w.row i iz
    change hits F i Z = _
    omega
  have sub : A ⊆ R := by
    intro j hj
    obtain ⟨e,jz⟩ := mem_trace.mp hj
    exact mem_sdiff.mpr ⟨jz,fun a => (zero_iff _ _ _).mp (high j a) _ iz e.symm⟩
  have r : B.card + A.card = R.card := card_split sub
  have v : B.card = 2 := by omega
  have fr : indep F A := trace_ind w.tf i Z
  have maxa := mass_le F A B
  have count : 2*b = mass F B R + mass F A B := by
    have q := msplit F R sub
    rw [← indep_cross F sub fr] at q
    exact c.1.symm.trans q.symm
  have cap : mass F B R ≤ B.card*4 := by
    refine cap_sum (fun j hj => ?_)
    have jn := (mem_sdiff.mp hj).1
    have jz := normal_sub F Z jn
    have := w.d_ord jn
    have := w.all_red jz
    have h : hits F j Z = hits F j R := c.2 _ jz
    omega
  have all (j) (hj : j ∈ A) : hits F j B = B.card :=
    sum_eq_at_max (S := A) (f := fun z => hits F z B) (fun k _ => hits_le F k B)
      (show A.card*B.card ≤ mass F A B by rw [m,v];omega) hj
  have ib : i ∈ B := mem_sdiff.mpr ⟨ir,fun h => (mem_trace.mp h).1.ne rfl⟩
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (B.erase i).card by
    have := card_erase_add_one ib
    omega)
  obtain ⟨ne,kb⟩ := mem_erase.mp hk
  have kn := w.inner_of hi (mem_sdiff.mp kb).1 ne
  obtain ⟨z,hz⟩ := card_pos.mp (w.inner_pos kn)
  obtain ⟨e,zc⟩ := mem_trace.mp hz
  have off : ¬ F.Adj i z := (zero_iff F _ _).mp (mem_filter.mp hi).2 _ zc
  obtain ⟨j,jz,ij,jc⟩ := (w.column z zc).2 i iz off
  have jk := full_hits.mp (all j (mem_trace.mpr ⟨ij,jz⟩)) k kb
  exact common_free w.tf jk jc.symm e

/- A single row missed by C. Choose the orientation with one contact in Y. -/
structure Point (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (b p K g h : ℕ) (z : Fin 23) (q e r : ℕ) : Prop
    extends Board F C X Y Z b p K g h where
  hz : z ∈ bare F C Z
  xz : hits F z X = q
  yz : hits F z Y = 1
  rem : q+r = p
  balance : mass F (innerRows F C Z) (innerRows F C Z) = 2*e


lemma Board.choose_point (w : Board F C X Y Z b p K g h) (hz : z ∈ bare F C Z)
    (y : hits F z Y = 1) :
    ∃ q e r : ℕ, Point F C X Y Z b p K g h z q e r := by
  have a := w.area z
  rw [y,mul_one] at a
  have := w.single_inner hz
  exact ⟨hits F z X,b - hits F z Z,p - hits F z X,w,hz,rfl,y,
    by omega,by omega⟩

lemma Point.member (w : Point F C X Y Z b p K g h z q e r) :
    z ∈ normal F Z ∧ z ∈ Z ∧ hits F z C = 0 :=
  ⟨(mem_filter.mp w.hz).1,bare_sub F C Z w.hz,(mem_filter.mp w.hz).2⟩

lemma Point.limits (w : Point F C X Y Z b p K g h z q e r) :
    1 ≤ q ∧ q ≤ 3 ∧ hits F z Z + q + (8-F.degree z) = 7 ∧
    K + (8-F.degree z) = e+3+r ∧ 3+r ≤ e ∧
    e+r+loss F (innerRows F C Z) ≤ 3+(nines F Z).card := by
  obtain ⟨n,u,a⟩ := w.member
  have := w.d_ord n
  have := w.row z u
  have := w.mixed u a
  have := w.all_red u
  have := w.numbers
  have := w.single_inner w.hz
  have := w.xz
  have := w.yz
  have := w.fee
  have := w.rem
  have := w.balance
  omega

lemma Point.narrow (w : Point F C X Y Z b p K g h z q e r) :
    (nines F Z).card ≤ 3 ∧ r ≤ 1 ∧ e+r ≤ 5 ∧
    ((nines F Z).card = 3 → e ≤ 4) ∧
    (innerRows F C Z).card + (nines F Z).card = 7 := by
  have := w.many
  have := w.single_inner w.hz
  have := w.limits
  have := w.balance
  by_cases a : (nines F Z).card = 2
  · omega
  have := mantel4 w.tf (S := innerRows F C Z) (by omega)
  by_cases b : (nines F Z).card = 3
  · omega
  have := mantel3 w.tf (S := innerRows F C Z) (by omega)
  omega

lemma Point.overlap (w : Point F C X Y Z b p K g h z q e r)
    (m : 2 ≤ hits F i X * hits F i Y) :
    traceOn F z Y ⊆ traceOn F i Y := by
  intro u hu
  by_contra v
  have n : (traceOn F z Y).card = 1 := w.yz
  have s : traceOn F z Y = {u} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu) (by rw [card_singleton,n])).symm
  have d : Disjoint (traceOn F z Y) (traceOn F i Y) := by
    rw [s]
    exact disjoint_singleton_left.mpr v
  have t := w.toBoard.rev.unshared d
  rw [w.yz,w.xz,one_mul,Nat.mul_comm (hits F i Y)] at t
  have := w.narrow
  have := w.rem
  omega

lemma Point.product_free (w : Point F C X Y Z b p K g h z q e r)
    (m : 2 ≤ hits F i X * hits F i Y) (n : 2 ≤ hits F j X * hits F j Y) :
    ¬ F.Adj i j := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < hits F z Y by rw [w.yz];decide)
  exact common_free w.tf (mem_trace.mp (w.overlap m hu)).1.symm
    (mem_trace.mp (w.overlap n hu)).1.symm

lemma Point.avoid (w : Point F C X Y Z b p K g h z q e r)
    (m : 2 ≤ hits F i X * hits F i Y) : ¬ F.Adj i z := by
  intro a
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < hits F z Y by rw [w.yz];decide)
  exact disjoint_left.mp (traces_disjoint w.tf a Y) (w.overlap m hu) hu

lemma Point.cross (w : Point F C X Y Z b p K g h z q e r)
    (x : 1 ≤ hits F i X) (y : 2 ≤ hits F i Y) :
    hits F i X = 1 ∧ hits F i Y = 2 ∧ r = 1 := by
  have mul := Nat.mul_le_mul x y
  let S := traceOn F z Y
  let T := traceOn F i Y
  have sub : S ⊆ T := w.overlap (by omega)
  have miss := sum_pair_region (f := miss F X) (X := Y) (U := S) (V := T \ S)
    inter_subset_right (sdiff_subset.trans inter_subset_right) (disjoint_complement T S)
    (fun _ hx => w.toBoard.rev.blank (mem_trace.mp hx).1)
    (fun _ hx => w.toBoard.rev.blank (mem_trace.mp (mem_sdiff.mp hx).1).1)
  change hits F z Y * hits F z X + (T \ S).card * hits F i X ≤ absent F Y X at miss
  rw [w.yz,w.xz,w.toBoard.rev.missing] at miss
  have v : (T \ S).card + hits F z Y = hits F i Y := card_split sub
  have := w.yz
  have := w.rem
  have := w.narrow
  have := Nat.mul_le_mul (show 1 ≤ (T \ S).card by omega) (Nat.le_refl (hits F i X))
  have := Nat.mul_le_mul (Nat.le_refl (T \ S).card) x
  omega

abbrev sources (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (C X Y Z : Finset (Fin 23)) :=
  (innerRows F C Z).filter fun i => baseCost F C X Y i < 8

lemma Point.charge (w : Point F C X Y Z b p K g h z q e r) :
    22 ≤ expense F C X Y Z z + 2*(e+r) := by
  have t := w.neighbors z
  rw [w.xz,w.yz,mul_one] at t
  have := w.value z
  have := w.toBoard.rev.value z
  have := w.limits
  have := w.member
  have := w.xz
  have := w.yz
  unfold expense weight excess
  omega

lemma Point.fund (w : Point F C X Y Z b p K g h z q e r) :
    14 + (∑ i ∈ innerRows F C Z, baseCost F C X Y i) ≤
      2*(e+r) + 8*(innerRows F C Z).card := by
  let L := innerRows F C Z
  have sub : bare F C Z ⊆ normal F Z := filter_subset _ _
  have n : L.card + 1 = (normal F Z).card := by
    have d := card_split sub
    rw [show (bare F C Z).card = 1 by rw [w.bare_eq w.hz,card_singleton]] at d
    exact d
  have eq := sum_sdiff (f := expense F C X Y Z) sub
  change (∑ i ∈ L, expense F C X Y Z i) + (∑ i ∈ bare F C Z, expense F C X Y Z i) = _ at eq
  have eq' : (∑ i ∈ bare F C Z, expense F C X Y Z i) = expense F C X Y Z z := by
    rw [w.bare_eq w.hz,sum_singleton]
  rw [eq'] at eq
  have t : (∑ i ∈ L, baseCost F C X Y i) ≤ ∑ i ∈ L, expense F C X Y Z i :=
    sum_le_sum fun i _ => by rw [cost_eq];omega
  have := w.charge
  have := w.bank w.four_or_less
  change 14 + (∑ i ∈ L, baseCost F C X Y i) ≤ 2*(e+r) + 8*L.card
  omega

lemma Point.base_min (w : Point F C X Y Z b p K g h z q e r) (hi : i ∈ normal F Z) :
    6 + (8-F.degree i) ≤ baseCost F C X Y i ∧
    ((hits F i X = 0 ∨ hits F i Y = 0) → 8 + (8-F.degree i) ≤ baseCost F C X Y i) := by
  have v := w.d_ord hi
  have m : hits F i X ≤ 1 ∨ hits F i Y ≤ 1 := by
    by_cases h : 1 ≤ hits F i X ∧ 2 ≤ hits F i Y
    · exact Or.inl (w.cross h.1 h.2).1.le
    omega
  unfold baseCost localBill
  rw [w.value,w.toBoard.rev.value]
  omega

lemma Point.source_pos (w : Point F C X Y Z b p K g h z q e r) (hi : i ∈ sources F C X Y Z) :
    1 ≤ hits F i X ∧ 1 ≤ hits F i Y ∧ 7 ≤ F.degree i ∧
    1 ≤ hits F i C ∧ hits F i C ≤ 3 := by
  obtain ⟨hl,lo⟩ := mem_filter.mp hi
  have := w.base_min (mem_sdiff.mp hl).1
  have := w.inner_pos hl
  have a : 2*hits F i C ≤ baseCost F C X Y i := Nat.le_add_left _ _
  omega

lemma Point.not_center (w : Point F C X Y Z b p K g h z q e r)
    (hi : i ∈ innerRows F C Z) : i ≠ z :=
  fun a => (mem_sdiff.mp hi).2 (a.symm ▸ w.hz)

lemma Point.lost (w : Point F C X Y Z b p K g h z q e r) (hi : i ∈ innerRows F C Z) :
    hits F i Z = hits F i (innerRows F C Z) + hits F i {z} := by
  have a : hits F i (nines F Z) = 0 := (zero_iff _ _ _).mpr (fun _ hj => w.avoid_high hi hj)
  have t := w.nbr_total i
  have u := intersect_add F i (show bare F C Z ⊆ normal F Z from filter_subset _ _)
  change hits F i (bare F C Z) + hits F i (innerRows F C Z) = _ at u
  rw [w.bare_eq w.hz] at u
  omega

lemma Point.internal (w : Point F C X Y Z b p K g h z q e r) (hi : i ∈ innerRows F C Z)
    (n : ¬ F.Adj i z) : hits F i Z = hits F i (innerRows F C Z) := by
  have t := w.lost hi
  rw [show hits F i {z} = 0 from (zero_iff _ _ _).mpr (by simpa using n),add_zero] at t
  exact t

lemma Point.proximity (w : Point F C X Y Z b p K g h z q e r)
    (_hi : i ∈ innerRows F C Z) (a : F.Adj i z) :
    hits F i X * hits F i Y ≤ r ∧ hits F i X + hits F i Y ≤ 3 := by
  have k := w.edge a
  rw [w.xz,w.yz,mul_one] at k
  have := w.rem
  have := w.narrow
  have := w.limits
  have := w.mixed_iff (i := i) (by omega)
  omega

lemma Point.capacity (w : Point F C X Y Z b p K g h z q e r)
    (s : S ⊆ innerRows F C Z) (fr : indep F S) :
    mass F S (innerRows F C Z) ≤ e ∧
    (∑ j ∈ S, (hits F j (innerRows F C Z) + (8-F.degree j))) ≤
      e + loss F (innerRows F C Z) := by
  have t := ind_account F s fr
  rw [w.balance] at t
  have a : mass F S (innerRows F C Z) ≤ e := by omega
  rw [sum_add_distrib]
  exact ⟨a,Nat.add_le_add a (sum_sub_le s)⟩

lemma Point.fund_loss (w : Point F C X Y Z b p K g h z q e r) :
    14 + loss F (innerRows F C Z) ≤ 2*(e+r) + 2*(innerRows F C Z).card := by
  let L := innerRows F C Z
  have a : (∑ i ∈ L, (6+(8-F.degree i))) ≤ ∑ i ∈ L, baseCost F C X Y i :=
    sum_le_sum (fun i hi => (w.base_min (mem_sdiff.mp hi).1).1)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at a
  change L.card*6 + loss F L ≤ _ at a
  have t := w.fund
  unfold L at a
  omega

lemma Point.no_extra (w : Point F C X Y Z b p K g h z q e r)
    (a : F.Adj i j) (x : 1 ≤ hits F i X) (y : 1 ≤ hits F i Y)
    (xx : 1 ≤ hits F j X) : hits F j Y ≤ 1 := by
  let S := traceOn F z Y
  let T := traceOn F i Y ∪ traceOn F j Y
  have n : T.card = hits F i Y + hits F j Y :=
    card_union_of_disjoint (traces_disjoint w.tf a Y)
  have size : S.card = 1 := w.yz
  have b : T ⊆ Y := union_subset inter_subset_right inter_subset_right
  have v (u) (hu : u ∈ T \ S) : 1 ≤ miss F X u := by
    rcases mem_union.mp (mem_sdiff.mp hu).1 with l|l
    · exact x.trans (w.toBoard.rev.blank (mem_trace.mp l).1)
    exact xx.trans (w.toBoard.rev.blank (mem_trace.mp l).1)
  have t := sum_pair_region (f := miss F X) (X := Y) (U := S) (V := T \ S)
    inter_subset_right (sdiff_subset.trans b)
    (disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hv).2 hu)
    (fun _ hx => w.toBoard.rev.blank (mem_trace.mp hx).1) v
  change S.card*hits F z X + (T \ S).card*1 ≤ absent F Y X at t
  rw [size,w.xz,w.toBoard.rev.missing] at t
  have := w.narrow
  have := w.rem
  have l := card_le_card (show T ⊆ S ∪ (T \ S) from fun k hk => by
    by_cases q : k ∈ S
    · exact mem_union_left _ q
    exact mem_union_right _ (mem_sdiff.mpr ⟨hk,q⟩))
  have := card_union_le S (T \ S)
  omega

lemma Point.small_source (w : Point F C X Y Z b p K g h z q e r)
    (hi : i ∈ sources F C X Y Z) (x : hits F i X = 1) (y : hits F i Y = 1) :
    hits F i C = 3 ∧ F.degree i = 8 ∧ hits F i Z = 3 := by
  obtain ⟨il,c⟩ := mem_filter.mp hi
  have := w.d_ord (mem_sdiff.mp il).1
  have := w.row i (inner_sub F C Z il)
  unfold baseCost localBill at c
  rw [w.value,w.toBoard.rev.value] at c
  omega

lemma Point.small_far (w : Point F C X Y Z b p K g h z q e r)
    (hi : i ∈ sources F C X Y Z) (x : hits F i X = 1) (y : hits F i Y = 1)
    (sep : ¬ F.Adj i z) : False := by
  let L := innerRows F C Z
  let S := traceOn F i L
  have sub : S ⊆ L := inter_subset_right
  have t := w.small_source hi x y
  have n : S.card = 3 := (w.internal (mem_filter.mp hi).1 sep).symm.trans t.2.2
  have f : indep F S := trace_ind w.tf i L
  have low (j) (hj : j ∈ S) : 2 ≤ hits F j L + (8-F.degree j) := by
    obtain ⟨a,jl⟩ := mem_trace.mp hj
    have := w.edge a
    have := w.row j (inner_sub F C Z jl)
    change 2 ≤ hits F j (innerRows F C Z) + _
    by_cases q : F.Adj j z
    · have h := w.lost jl
      rw [hit_one q] at h
      have := w.proximity jl q
      omega
    have := w.internal jl q
    omega
  have s := (floor_sum low).trans (w.capacity sub f).2
  have := w.limits
  have := w.narrow
  have := w.fund_loss
  have small : mass F S L ≤ S.card*1 := by
    apply cap_sum
    intro j hj
    have v := intersect_add F j sub
    rw [indep_hits F f hj] at v
    have := hits_le F j (L \ S)
    have := card_split sub
    unfold L at *
    omega
  have p := floor_sum low
  rw [sum_add_distrib] at p
  change S.card*2 ≤ mass F S L + loss F S at p
  have t : loss F S ≤ loss F L := sum_sub_le sub
  unfold L at *
  omega

lemma Point.no_small (w : Point F C X Y Z b p K g h z q e r)
    (hi : i ∈ sources F C X Y Z) (x : hits F i X = 1) (y : hits F i Y = 1) :
    False := by
  by_cases a : F.Adj i z
  · have il := (mem_filter.mp hi).1
    have iz := inner_sub F C Z il
    let L := innerRows F C Z
    let S := traceOn F i L
    have sub : S ⊆ L := inter_subset_right
    have t := w.small_source hi x y
    have n : S.card = 2 := by
      have n := w.lost il
      rw [hit_one a] at n
      change hits F i (innerRows F C Z) = _
      omega
    have d := w.proximity il a
    rw [x,y] at d
    have u := w.narrow
    have h := w.limits
    have hz := w.member
    have v := w.neighbor_cap a hz.2.1
    rw [x,y] at v
    have c := w.value z
    rw [w.yz] at c
    have small : loss F L ≤ 1 := by unfold L;omega
    have f (j) (hj : j ∈ S) : 3 ≤ hits F j L + (8 - F.degree j) := by
      obtain ⟨eq,jl⟩ := mem_trace.mp hj
      have jz := inner_sub F C Z jl
      have p := pair_sum_le (f := profit F C Y)
        (show z ∈ traceOn F i Z from mem_trace.mpr ⟨a,hz.2.1⟩)
        (mem_trace.mpr ⟨eq,jz⟩) (w.not_center jl)
      change _ + _ ≤ nearSum F Z (profit F C Y) i at p
      have cap := (w.neighbors i).1
      rw [x,y] at cap
      have jfee : 8-F.degree j ≤ loss F L := term_le_sum (f := fun z => 8-F.degree z) jl
      have := w.value j
      have := w.edge eq
      have := w.row j jz
      have := w.internal jl (common_free w.tf eq a)
      have := w.no_extra eq x.ge y.ge
      change 3 ≤ hits F j (innerRows F C Z) + _
      omega
    have lo := (floor_sum f).trans (w.capacity sub (trace_ind w.tf i L)).2
    unfold L at small
    omega
  exact w.small_far hi x y a

lemma Point.product (w : Point F C X Y Z b p K g h z q e r)
    (hi : i ∈ sources F C X Y Z) : 2 ≤ hits F i X * hits F i Y := by
  have t := w.source_pos hi
  by_contra! h
  have := w.mixed_iff (i := i) (by omega)
  exact w.no_small hi (by omega) (by omega)

lemma Point.free_sources (w : Point F C X Y Z b p K g h z q e r) :
    indep F (sources F C X Y Z) ∧ (∀ i ∈ sources F C X Y Z, ¬ F.Adj i z) :=
  ⟨fun _ hi _ hj => w.product_free (w.product hi) (w.product hj),
    fun _ hi => w.avoid (w.product hi)⟩

lemma Point.inner_neighbors (w : Point F C X Y Z b p K g h z q e r) :
    hits F z Z ≤ (nines F Z).card + hits F z (innerRows F C Z) := by
  have t := w.nbr_total z
  have d := intersect_add F z (show bare F C Z ⊆ normal F Z from filter_subset _ _)
  have no : hits F z (bare F C Z) = 0 := by
    rw [w.bare_eq w.hz]
    exact indep_hits F (show indep F {z} by simp [indep]) (mem_singleton_self _)
  change _ + hits F z (innerRows F C Z) = _ at d
  have := hits_le F z (nines F Z)
  omega

lemma Point.four_cycle (w : Point F C X Y Z b p K g h z q e r)
    (n : (nines F Z).card = 3) (four : e = 4) (hi : i ∈ innerRows F C Z) :
    hits F i (innerRows F C Z) = 2 := by
  let L := innerRows F C Z
  have nz : L.card = 4 := by have := w.narrow;unfold L;omega
  have m : mass F L L = 8 := w.balance.trans (by omega)
  have l (j) (hj : j ∈ L) : 2 ≤ hits F j L := by
    have := remove_one F hj
    have s := card_split (singleton_subset_iff.mpr hj)
    rw [card_singleton] at s
    have := mantel3 w.tf (S := L \ {j}) (by omega)
    omega
  exact sum_eq_at_min l (show mass F L L ≤ L.card*2 by omega) hi

lemma Point.eight (w : Point F C X Y Z b p K g h z q e r)
    (low : loss F (innerRows F C Z) = 0) (hi : i ∈ innerRows F C Z) : F.degree i = 8 := by
  have := w.d_ord (mem_sdiff.mp hi).1
  have t : 8 - F.degree i ≤ loss F (innerRows F C Z) :=
    term_le_sum (f := fun z => 8-F.degree z) hi
  omega

lemma Point.numerical (w : Point F C X Y Z b p K g h z q e r)
    (hi : i ∈ innerRows F C Z) : hits F i Z ≤ hits F i (innerRows F C Z) + 1 := by
  have := w.lost hi
  have t := hits_le F i {z}
  rw [card_singleton] at t
  omega

lemma Point.no_leaf_data (w : Point F C X Y Z b p K g h z q e r)
    (hi : i ∈ sources F C X Y Z) (l : hits F i Z = 1) (regular : F.degree i = 8) :
    hits F i C = 3 ∧ hits F i X = 3 ∧ hits F i Y = 1 ∧ F.degree i = 8 := by
  have a := w.source_pos hi
  have il := (mem_filter.mp hi).1
  have u := w.row i (inner_sub F C Z il)
  have := w.d_ord (mem_sdiff.mp il).1
  have low := (mem_filter.mp hi).2
  unfold baseCost localBill at low
  rw [w.value,w.toBoard.rev.value] at low
  by_cases y : 2 ≤ hits F i Y
  · have := w.cross a.1 y
    omega
  omega

lemma Point.leaf (w : Point F C X Y Z b p K g h z q e r)
    (hi : i ∈ sources F C X Y Z) (l : hits F i Z = 1) (regular : F.degree i = 8) :
    (nines F Z).card = 2 ∧ q = 3 ∧ K = 8 ∧ e = 4 ∧ loss F Z = 0 ∧
    ∃ j ∈ innerRows F C Z, hits F j X = 1 ∧ hits F j Y = 1 ∧
      hits F j C = 2 ∧ hits F j Z = 4 := by
  let L := innerRows F C Z
  have il := (mem_filter.mp hi).1
  have iz := inner_sub F C Z il
  obtain ⟨a,x,y,d⟩ := w.no_leaf_data hi l regular
  have int : hits F i L = 1 := (w.internal il (w.free_sources.2 i hi)).symm.trans l
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < hits F i L by omega)
  obtain ⟨edge,jl⟩ := mem_trace.mp hj
  have jz := inner_sub F C Z jl
  have c := w.edge edge
  rw [x,y,a] at c
  have t := w.contacts iz
  have tr : traceOn F i Z = {j} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_trace.mpr ⟨edge,jz⟩))
      (show (traceOn F i Z).card ≤ ({j} : Finset _).card by rw [card_singleton];exact l.le)).symm
  rw [tr,show mass F {j} C = hits F j C from sum_singleton _ _] at t
  have u := w.narrow
  have b := w.numbers
  have := w.many
  have := w.four_or_less
  have v := w.neighbor_cap edge jz
  rw [x,y,w.value,w.toBoard.rev.value] at v
  have dz : 8-F.degree j ≤ loss F Z := term_le_sum (f := fun z => 8-F.degree z) jz
  have f := w.mixed_iff (i := j) (by omega)
  have xj : hits F j X = 1 := by omega
  have yj : hits F j Y = 1 := by omega
  rw [xj,yj] at c
  have := w.rem
  have := w.limits
  have two : (nines F Z).card = 2 := by
    by_contra v
    have z := w.four_cycle (by omega) (by omega) il
    unfold L at int
    omega
  have := w.row j jz
  have := w.d_ord (mem_sdiff.mp jl).1
  have := w.twice
  exact ⟨two,by omega,by omega,by omega,by omega,j,jl,xj,yj,by omega,by omega⟩

structure Pivot (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (b p g h : ℕ) (z : Fin 23) (r : ℕ) (v : Fin 23) : Prop
    extends Point F C X Y Z b p 8 g h z 3 4 r where
  countNine : (nines F Z).card = 2
  totalLoss : loss F Z = 0
  pivot : v ∈ innerRows F C Z
  vx : hits F v X = 1
  vy : hits F v Y = 1
  vc : hits F v C = 2
  vz : hits F v Z = 4

lemma Pivot.fixed (w : Pivot F C X Y Z b p g h z r v) :
    (innerRows F C Z).card = 5 ∧ loss F (innerRows F C Z) = 0 ∧
    F.degree z = 8 ∧ hits F z Z = 4 ∧ 2 ≤ hits F z (innerRows F C Z) ∧
    nearSum F Z (profit F C X) z ≤ 2 ∧ nearSum F Z (profit F C Y) v ≤ 6 := by
  have t := w.neighbors z
  have u := w.neighbors v
  rw [w.xz,w.yz] at t
  rw [w.vx,w.vy] at u
  have := w.countNine
  have := w.inner_neighbors
  have := w.limits
  have := w.single_inner w.hz
  have := w.totalLoss
  have := w.d_ord w.member.1
  omega

lemma Pivot.must_touch (w : Pivot F C X Y Z b p g h z r v) : F.Adj v z := by
  by_contra no
  let L := innerRows F C Z
  let S := traceOn F z L
  have t := w.fixed
  have e : hits F v L = 4 := (w.internal w.pivot no).symm.trans w.vz
  have all (i) (hi : i ∈ S) : 2 ≤ profit F C X i := by
    obtain ⟨zi,il⟩ := mem_trace.mp hi
    have vi : F.Adj v i := by
      by_contra nv
      have sub : traceOn F v L ⊆ (L.erase v).erase i := by
        intro j hj
        obtain ⟨a,jl⟩ := mem_trace.mp hj
        exact mem_erase.mpr ⟨fun l => nv (l ▸ a),mem_erase.mpr ⟨a.ne.symm,jl⟩⟩
      have iv : i ≠ v := fun q => no (q ▸ zi.symm)
      have := card_erase_add_one (show v ∈ L from w.pivot)
      have := card_erase_add_one (mem_erase.mpr ⟨iv,il⟩)
      have := card_le_card sub
      change (traceOn F v L).card = 4 at e
      have sz : L.card = 5 := t.1
      omega
    have k : hits F v L + hits F i L ≤ L.card := meet_bound F w.tf L vi
    have sz : L.card = 5 := t.1
    have l : hits F i Z ≤ hits F i L + 1 := w.numerical il
    have j := w.edge vi
    have d := w.proximity il zi.symm
    have bound := w.edge zi
    rw [w.xz] at bound
    have := w.row i (inner_sub F C Z il)
    have := w.vc
    have := w.vy
    have := w.eight t.2.1 il
    have := w.narrow
    have := w.mixed_iff (i := i) (by omega)
    rw [w.toBoard.rev.value]
    omega
  have q : (∑ i ∈ S, profit F C X i) ≤ nearSum F Z (profit F C X) z :=
    sum_sub_le (inter_subset_inter (Subset.refl _) (inner_sub F C Z))
  have a := (floor_sum all).trans q
  change hits F z (innerRows F C Z) * 2 ≤ _ at a
  omega

lemma Pivot.rest (w : Pivot F C X Y Z b p g h z r v) :
    let L := innerRows F C Z
    let B := L \ {v}
    B.card = 4 ∧ hits F v L = 3 ∧ mass F B B = 2 ∧
    ∀ i ∈ B, hits F i L ≤ 2 ∧ (¬ F.Adj v i → hits F i L ≤ 1) := by
  let L := innerRows F C Z
  let B := L \ {v}
  have t := w.fixed
  have n : L.card = 5 := t.1
  have sz : B.card + 1 = L.card := by
    have := card_split (singleton_subset_iff.mpr (show v ∈ L from w.pivot))
    rw [card_singleton] at this
    exact this
  have l := w.lost w.pivot
  rw [hit_one w.must_touch,w.vz] at l
  have lv : hits F v L = 3 := by unfold L;omega
  have m : mass F B B = 2 := by
    have a := remove_one F (show v ∈ L from w.pivot)
    have b : mass F L L = 2*4 := w.balance
    unfold B
    omega
  refine ⟨show B.card = 4 by omega,lv,m,fun i hi => ?_⟩
  have q := remove_one F (show i ∈ B from hi)
  have f : hits F i {v} + hits F i B = hits F i L :=
    intersect_add F i (singleton_subset_iff.mpr w.pivot)
  have := hits_le F i {v}
  rw [card_singleton] at this
  refine ⟨show hits F i L ≤ 2 by omega,fun no => ?_⟩
  have z : hits F i {v} = 0 := (zero_iff F _ _).mpr (by
    have d : ¬ F.Adj i v := fun e => no e.symm
    simpa using d)
  change hits F i L ≤ 1
  omega

lemma Pivot.row_three (w : Pivot F C X Y Z b p g h z r v) (hi : i ∈ innerRows F C Z)
    (a : F.Adj v i) : 3 ≤ hits F i C := by
  have t := w.fixed
  have r := w.rest
  dsimp only at r
  have ib : i ∈ innerRows F C Z \ {v} := mem_sdiff.mpr ⟨hi,fun q => a.ne (mem_singleton.mp q).symm⟩
  have b := (r.2.2.2 i ib).1
  have n := w.internal hi (common_free w.tf a w.must_touch)
  have p := pair_sum_le (f := profit F C Y)
    (show z ∈ traceOn F v Z from mem_trace.mpr ⟨w.must_touch,w.member.2.1⟩)
    (mem_trace.mpr ⟨a,inner_sub F C Z hi⟩) (w.not_center hi)
  change _ + _ ≤ nearSum F Z (profit F C Y) v at p
  have d := w.eight t.2.1 hi
  have v1 := w.value z
  have v2 := w.value i
  have := w.member
  have := w.yz
  have := w.no_extra a w.vx.ge w.vy.ge
  have := w.edge a
  have := w.vy
  have := w.row i (inner_sub F C Z hi)
  omega

lemma Pivot.impossible (w : Pivot F C X Y Z b p g h z r v) : False := by
  let L := innerRows F C Z
  let A := traceOn F v L
  let B := L \ {v}
  have t := w.fixed
  have r := w.rest
  dsimp only at r
  have n : B.card = 4 := r.1
  have m : mass F B B = 2 := r.2.2.1
  have s : A ⊆ B := fun i hi => mem_sdiff.mpr ⟨(mem_trace.mp hi).2,
    fun h => (mem_trace.mp hi).1.ne (mem_singleton.mp h).symm⟩
  have sz : A.card = 3 := r.2.1
  have f : indep F A := trace_ind w.tf v L
  have uB : 0 < hits F z B := by
    have d := intersect_add F z (singleton_subset_iff.mpr (show v ∈ L from w.pivot))
    rw [hit_one w.must_touch.symm] at d
    have l : 2 ≤ hits F z L := t.2.2.2.2.1
    unfold B
    omega
  obtain ⟨u,hu⟩ := card_pos.mp uB
  obtain ⟨zu,ub⟩ := mem_trace.mp hu
  have ul := (mem_sdiff.mp ub).1
  have no : ¬ F.Adj v u := common_free w.tf w.must_touch.symm zu
  have ua : u ∉ A := fun h => no (mem_trace.mp h).1
  have eq : insert u A = B := eq_of_subset_of_card_le (insert_subset ub s)
    (by rw [card_insert_of_notMem ua,sz,n])
  have l := (r.2.2.2 u ub).2 no
  have := w.numerical ul
  have := w.eight t.2.1 ul
  have := w.proximity ul zu.symm
  have := w.row u (inner_sub F C Z ul)
  have a : 3 ≤ hits F u C := by omega
  have d : indep F B := by
    rw [← eq,← singleton_union]
    apply join_free (by simp [indep]) f
    intro x hx j hj e
    rw [mem_singleton.mp hx] at e
    have := w.row_three (mem_trace.mp hj).2 (mem_trace.mp hj).1
    have := w.edge e
    omega
  have := mass_zero F d
  omega

lemma Point.no_leaf (w : Point F C X Y Z b p K g h z q e r)
    (hi : i ∈ sources F C X Y Z) (regular : F.degree i = 8) : hits F i Z ≠ 1 := by
  intro l
  obtain ⟨n,q3,k8,e4,d,v,hv,x,y,a,last⟩ := w.leaf hi l regular
  subst q K e
  exact Pivot.impossible (show Pivot F C X Y Z b p g h z r v from ⟨w,n,d,hv,x,y,a,last⟩)

lemma Point.source_credit (w : Point F C X Y Z b p K g h z q e r)
    (hi : i ∈ sources F C X Y Z) :
    2 ≤ hits F i (innerRows F C Z) + (8-F.degree i) := by
  have t := w.source_pos hi
  have il := (mem_filter.mp hi).1
  have x : hits F i Z ≠ 0 := fun h =>
    by have := w.isolated (inner_sub F C Z il) h;omega
  have := w.internal il (w.free_sources.2 i hi)
  have := w.d_ord (mem_sdiff.mp il).1
  by_contra! h
  exact w.no_leaf hi (by omega) (by omega)

lemma Point.share (w : Point F C X Y Z b p K g h z q e r) :
    let S := sources F C X Y Z
    let L := innerRows F C Z
    2*S.card ≤ mass F S L ∧ mass F S L ≤ e ∧
    14 + (∑ i ∈ S, baseCost F C X Y i) + (∑ i ∈ L \ S, baseCost F C X Y i) ≤
      2*(e+r) + 8*(S.card + (L \ S).card) ∧ S.card = 2 ∧ e+r = 5 := by
  let S := sources F C X Y Z
  let L := innerRows F C Z
  have s : S ⊆ L := filter_subset _ _
  have lo : S.card*2 ≤ ∑ i ∈ S, (hits F i L + (8-F.degree i)) :=
    floor_sum fun i hi => w.source_credit hi
  rw [sum_add_distrib] at lo
  change S.card*2 ≤ mass F S L + loss F S at lo
  have high : mass F S L ≤ e := (w.capacity s w.free_sources.1).1
  have small : (∑ i ∈ S, (6+(8-F.degree i))) ≤ ∑ i ∈ S, baseCost F C X Y i :=
    sum_le_sum fun i hi => (w.base_min (mem_sdiff.mp (s hi)).1).1
  rw [sum_add_distrib,sum_const,smul_eq_mul] at small
  change S.card*6 + loss F S ≤ _ at small
  have cap : loss F S ≤ loss F (innerRows F C Z) :=
    sum_sub_le (f := fun z => 8-F.degree z) s
  have := w.limits
  have big : (L \ S).card * 8 ≤ ∑ i ∈ L \ S, baseCost F C X Y i := by
    refine floor_sum fun i hi => le_of_not_gt (fun z => ?_)
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,z⟩)
  have f : 14 + (∑ i ∈ S, baseCost F C X Y i) + (∑ i ∈ L \ S, baseCost F C X Y i) ≤
      2*(e+r) + 8*(S.card + (L \ S).card) := by
    have := card_split s
    have := sum_sdiff (f := baseCost F C X Y) s
    have t : 14 + (∑ i ∈ L, baseCost F C X Y i) ≤ 2*(e+r)+8*L.card := w.fund
    omega
  have := w.narrow
  exact ⟨show 2*S.card ≤ mass F S L by omega,high,f,show S.card = 2 by omega,by omega⟩

lemma Point.flat (w : Point F C X Y Z b p K g h z q e r) :
    (∀ i ∈ sources F C X Y Z, baseCost F C X Y i = 6 ∧ F.degree i = 8) ∧
    ∀ i ∈ innerRows F C Z \ sources F C X Y Z, baseCost F C X Y i = 8 := by
  let S := sources F C X Y Z
  let L := innerRows F C Z
  have s : S ⊆ L := filter_subset _ _
  have small (i) (hi : i ∈ S) : 6 ≤ baseCost F C X Y i :=
    (Nat.le_add_right _ _).trans (w.base_min (mem_sdiff.mp (s hi)).1).1
  have big (i) (hi : i ∈ L \ S) : 8 ≤ baseCost F C X Y i :=
    le_of_not_gt (fun z => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,z⟩))
  have p := w.share
  dsimp only at p
  have a := floor_sum small
  have b := floor_sum big
  change (∀ i ∈ S, baseCost F C X Y i = 6 ∧ F.degree i = 8) ∧
    ∀ i ∈ L \ S, baseCost F C X Y i = 8
  unfold L S at *
  refine ⟨fun i hi => ?_,fun i hi => sum_eq_at_min big (by omega) hi⟩
  have t := sum_eq_at_min small (by omega) hi
  have := w.base_min (mem_sdiff.mp (s hi)).1
  have := w.d_ord (mem_sdiff.mp (s hi)).1
  exact ⟨t,by omega⟩

lemma Point.profits (w : Point F C X Y Z b p K g h z q e r) :
    (∑ i ∈ sources F C X Y Z, profit F C Y i) ≤ 2 := by
  let S := sources F C X Y Z
  have sub : S ⊆ innerRows F C Z := filter_subset _ _
  have no : z ∉ S := fun hz => w.not_center (sub hz) rfl
  have f : indep F (insert z S) := by
    rw [← singleton_union]
    apply join_free (by simp [indep]) w.free_sources.1
    intro x hx j hj a
    rw [mem_singleton.mp hx] at a
    exact w.free_sources.2 j hj a.symm
  have a := w.left.pack _ (insert_subset w.member.2.1 (sub.trans (inner_sub F C Z))) f
  change (∑ i ∈ insert z S, profit F C Y i) ≤ g at a
  rw [sum_insert no] at a
  have := w.member
  have := w.limits
  have := w.narrow
  have := w.value z
  have := w.yz
  have := w.left.base
  change (∑ i ∈ S, profit F C Y i) ≤ _
  omega

lemma Point.source_degree (w : Point F C X Y Z b p K g h z q e r)
    (hi : i ∈ sources F C X Y Z) :
    2 ≤ hits F i Z ∧ hits F i Z = hits F i (innerRows F C Z) := by
  have t := w.source_pos hi
  have il := (mem_filter.mp hi).1
  have n := w.no_leaf hi (w.flat.1 i hi).2
  have x : hits F i Z ≠ 0 := fun h =>
    by have := w.isolated (inner_sub F C Z il) h;omega
  exact ⟨by omega,w.internal il (w.free_sources.2 i hi)⟩

lemma Point.light (w : Point F C X Y Z b p K g h z q e r) :
    ∃ i ∈ sources F C X Y Z, hits F i C = 3 ∧ hits F i Z = 2 ∧
      (hits F i X = 2 ∧ hits F i Y = 1 ∨ hits F i X = 1 ∧ hits F i Y = 2) := by
  let S := sources F C X Y Z
  let L := innerRows F C Z
  have t := w.share
  dsimp only at t
  have ex : ∃ i ∈ S, profit F C Y i < 2 := by
    by_contra! h
    have cap : (∑ i ∈ S, profit F C Y i) ≤ 2 := w.profits
    have := floor_sum h
    have n : S.card = 2 := t.2.2.2.1
    omega
  obtain ⟨i,hi,c⟩ := ex
  have a := w.source_pos hi
  have l := w.source_degree hi
  have d := (w.flat.1 i hi).2
  have v := w.row i (inner_sub F C Z (mem_filter.mp hi).1)
  have := w.value i
  have u : hits F i C = 3 := by
    by_contra n
    have q := w.cross a.1 (show 2 ≤ hits F i Y by omega)
    have f (j) (hj : j ∈ S) : 2 ≤ hits F j L :=
      (w.source_degree hj).1.trans (w.source_degree hj).2.le
    have z := sum_eq_at_min f (show mass F S L ≤ S.card*2 by unfold S L;omega) hi
    unfold L at z
    omega
  by_cases x : hits F i X = 1
  · have y : hits F i Y = 2 := by
      by_cases q : hits F i Y = 1
      · exact (w.no_small hi x q).elim
      omega
    exact ⟨i,hi,u,by omega,Or.inr ⟨x,y⟩⟩
  exact ⟨i,hi,u,by omega,Or.inl ⟨by omega,by omega⟩⟩

lemma Point.stable (w : Point F C X Y Z b p K g h z q e r) :
    e+r = 5 ∧ e ≤ 5 ∧ K ≤ 8 ∧ loss F (innerRows F C Z) ≤ 1 ∧
    (e = 5 → (nines F Z).card = 2) ∧
    ((nines F Z).card = 3 → e = 4) := by
  have t := w.share
  dsimp only at t
  have := w.many
  have := w.limits
  have := w.narrow
  omega

lemma Point.distinct (w : Point F C X Y Z b p K g h z q e r)
    (hi : i ∈ innerRows F C Z) : 1 ≤ hits F i (innerRows F C Z) := by
  have t : baseCost F C X Y i ≤ 8 := by
    by_cases v : i ∈ sources F C X Y Z
    · exact (mem_filter.mp v).2.le
    exact (w.flat.2 i (mem_sdiff.mpr ⟨hi,v⟩)).le
  by_contra! h
  have all : hits F i C = C.card := by
    refine full_hits.mpr fun x hx => ?_
    by_contra no
    obtain ⟨j,hj,e,_⟩ := w.support hx hi no
    have := hit_pos e hj
    omega
  unfold baseCost at t
  have := w.nc
  omega

lemma Point.regular_inner (w : Point F C X Y Z b p K g h z q e r)
    (hi : i ∈ innerRows F C Z) :
    7 ≤ F.degree i ∧ F.degree i ≤ 8 ∧ (F.degree i = 7 → hits F i Z ≤ 3) ∧
    (4 ≤ hits F i Z → (nines F Z).card = 2) := by
  have c := w.stable
  have d : 8 - F.degree i ≤ loss F (innerRows F C Z) :=
    term_le_sum (f := fun z => 8-F.degree z) hi
  have := w.d_ord (mem_sdiff.mp hi).1
  have := w.limits
  have := w.narrow
  have := w.many
  by_cases a : (nines F Z).card = 3
  · have := w.numerical hi
    have := w.four_cycle a (by omega) hi
    omega
  omega

lemma Point.source_neighbor (w : Point F C X Y Z b p K g h z q e r)
    (hi : i ∈ sources F C X Y Z) (a : hits F i C = 3)
    (m : hits F i X * hits F i Y = 2) (hj : j ∈ traceOn F i (innerRows F C Z)) :
    hits F j C = 2 ∧
    ((hits F j X = 0 ∧ profit F C X j = 4 ∧ profit F C Y j = 0 ∧
        2 + hits F i Y ≤ hits F j Z ∧ 6 = hits F j Z + hits F j Y) ∨
     (hits F j Y = 0 ∧ profit F C Y j = 4 ∧ profit F C X j = 0 ∧
        2 + hits F i X ≤ hits F j Z ∧ 6 = hits F j Z + hits F j X) ∨
     (hits F j X = 1 ∧ hits F j Y = 1 ∧ 1 ≤ profit F C Y j ∧ 1 ≤ profit F C X j ∧
        hits F j Z + (8 - F.degree j) = 4)) := by
  obtain ⟨eq,jl⟩ := mem_trace.mp hj
  have jz := inner_sub F C Z jl
  have c := w.edge eq
  obtain ⟨d1,d2,_⟩ := w.regular_inner jl
  have s := w.stable.2.2.1
  have t := w.neighbor_cap eq jz
  rw [m] at t
  have sm : hits F j X * hits F j Y ≤ 1 := by
    by_contra! h
    exact w.product_free m.ge h eq
  have no : j ∉ sources F C X Y Z := fun a => w.free_sources.1 i hi j a eq
  have b := w.flat.2 j (mem_sdiff.mpr ⟨jl,no⟩)
  have choices := w.mixed_iff sm
  have := w.row j jz
  have := w.value j
  have := w.toBoard.rev.value j
  unfold baseCost localBill at b
  rcases choices with x|y|⟨x,y⟩
  · have u : F.degree j = 8 ∧ profit F C Y j = 0 := by omega
    exact ⟨by omega,Or.inl ⟨x,by omega,u.2,by omega,by omega⟩⟩
  · have u : F.degree j = 8 ∧ profit F C X j = 0 := by omega
    exact ⟨by omega,Or.inr (Or.inl ⟨y,by omega,u.2,by omega,by omega⟩)⟩
  have u : hits F j C = 2 := by omega
  exact ⟨u,Or.inr (Or.inr ⟨x,y,by omega,by omega,by omega⟩)⟩

lemma Point.rigid_pair {k : Fin 23} (w : Point F C X Y Z b p K g h z q e r)
    (hi : i ∈ sources F C X Y Z) (a : hits F i C = 3)
    (orient : hits F i X = 2 ∧ hits F i Y = 1 ∨ hits F i X = 1 ∧ hits F i Y = 2)
    (hj : j ∈ traceOn F i (innerRows F C Z)) (hk : k ∈ traceOn F i (innerRows F C Z))
    (ne : k ≠ j) :
    (nines F Z).card = 2 ∧ hits F z Z = 5 ∧ e = 5 ∧
    hits F j (innerRows F C Z) + hits F k (innerRows F C Z) = 5 ∧
    F.Adj j z ∧ F.Adj k z := by
  let L := innerRows F C Z
  let T := traceOn F i L
  have t := w.stable
  have s := w.limits
  have u := w.narrow
  have m : hits F i X * hits F i Y = 2 := by
    rcases orient with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y]
  have v := w.neighbors i
  rw [m] at v
  have sub : T ⊆ traceOn F i Z :=
    inter_subset_inter (Subset.refl _) (inner_sub F C Z)
  have f : hits F j L + hits F k L ≤ e :=
    (pair_sum_le (f := fun z => hits F z L) hj hk ne).trans
      (w.capacity (show T ⊆ L from inter_subset_right) (trace_ind w.tf i L)).1
  have pj : profit F C Y j + profit F C Y k ≤ nearSum F Z (profit F C Y) i :=
    pair_sum_le (sub hj) (sub hk) ne
  have qj : profit F C X j + profit F C X k ≤ nearSum F Z (profit F C X) i :=
    pair_sum_le (sub hj) (sub hk) ne
  obtain ⟨_,b1⟩ := w.source_neighbor hi a m hj
  obtain ⟨_,b2⟩ := w.source_neighbor hi a m hk
  have h1 := w.numerical (mem_trace.mp hj).2
  have h2 := w.numerical (mem_trace.mp hk).2
  have d := pair_sum_le (f := fun z => 8-F.degree z) (mem_trace.mp hj).2
    (mem_trace.mp hk).2 ne
  change _ + _ ≤ loss F (innerRows F C Z) at d
  unfold L at f
  have pair : 7 ≤ hits F j Z + hits F k Z ∧ 8 ≤ K ∧
      (2 ≤ hits F j X ∨ 2 ≤ hits F k X) := by
    rcases b1 with ⟨_,u1,u2,u3,u4⟩|⟨_,u1,u2,u3,u4⟩|⟨_,_,u1,u2,u3⟩ <;>
      rcases b2 with ⟨_,r1,r2,r3,r4⟩|⟨_,r1,r2,r3,r4⟩|⟨_,_,r1,r2,r3⟩ <;>
      omega
  clear b1 b2 orient
  have both : F.Adj j z ∧ F.Adj k z := by
    constructor
    · by_contra no
      have := w.internal (mem_trace.mp hj).2 no
      omega
    by_contra no
    have := w.internal (mem_trace.mp hk).2 no
    omega
  have := w.edge both.1
  have := w.edge both.2
  have := w.many
  have := w.xz
  have := w.rem
  exact ⟨by omega,by omega,by omega,by omega,both⟩

lemma Point.impossible (w : Point F C X Y Z b p K g h z q e r) : False := by
  let L := innerRows F C Z
  obtain ⟨i,hi,a,t,od⟩ := w.light
  let S := traceOn F i L
  let T := traceOn F z L
  have n : S.card = 2 := (w.source_degree hi).2.symm.trans t
  obtain ⟨j,k,ne,c⟩ := card_eq_two.mp n
  have hj : j ∈ S := c.symm ▸ (mem_insert_self _ _)
  have hk : k ∈ S := c.symm ▸ (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨h,nz,e5,sum,jz,kz⟩ := w.rigid_pair hi a od hj hk ne.symm
  have sz : 3 ≤ T.card := by
    have := w.inner_neighbors
    change 3 ≤ hits F z (innerRows F C Z)
    omega
  have sub : S ⊆ T := by
    have u : j ∈ T := mem_trace.mpr ⟨jz.symm,(mem_trace.mp hj).2⟩
    have v : k ∈ T := mem_trace.mpr ⟨kz.symm,(mem_trace.mp hk).2⟩
    rw [c]
    exact insert_subset u (singleton_subset_iff.mpr v)
  have fr : indep F T := trace_ind w.tf z L
  have s : T ⊆ L := inter_subset_right
  have cap : mass F T L ≤ e := (w.capacity s fr).1
  have lo : (T \ S).card * 1 ≤ mass F (T \ S) L :=
    floor_sum fun _ hr => w.distinct (s (mem_sdiff.mp hr).1)
  have eq : mass F S L = 5 := by
    rw [c]
    unfold mass
    rw [sum_insert (by simpa using ne),sum_singleton]
    exact sum
  have := msplit F L sub
  have := card_split sub
  omega

lemma Board.no_empty (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    1 ≤ hits F i C := by
  by_contra! no
  have a : hits F i C = 0 := by omega
  have rn : i ∈ normal F Z := mem_sdiff.mpr ⟨hi,fun t => by have := w.nine_full t;omega⟩
  have q : i ∈ bare F C Z := mem_filter.mpr ⟨rn,a⟩
  by_cases y : hits F i Y = 1
  · obtain ⟨_,_,_,t⟩ := w.choose_point q y
    exact t.impossible
  by_cases x : hits F i X = 1
  · obtain ⟨_,_,_,t⟩ := w.rev.choose_point q x
    exact t.impossible
  have := w.mixed hi a
  have := w.row i hi
  exact w.bare_grid q (by omega) (by omega)

lemma Board.all_iso (w : Board F C X Y Z b p K g h)
    (hi : i ∈ nines F Z) : hits F i Z = 0 := by
  refine (zero_iff _ _ _).mpr (fun j hj e => ?_)
  have := w.nine_full hi
  have := w.no_empty hj
  have := w.edge e
  omega

/- The graph remaining after removing all vertices of degree nine. -/
lemma Board.isolated_core (w : Board F C X Y Z b p K g h) :
    mass F (normal F Z) (normal F Z) = 2*b ∧
    ∀ i ∈ Z, hits F i Z = hits F i (normal F Z) :=
  w.on_nines (fun _ hi => w.all_iso hi)

lemma Board.bands (w : Board F C X Y Z b p K g h) :
    2 ≤ p ∧ p ≤ 4 ∧ 6 ≤ b ∧ b ≤ 9 ∧
    5 ≤ (normal F Z).card ∧ (normal F Z).card ≤ 6 ∧
    (7 ≤ b → (normal F Z).card = 6) ∧ K + loss F Z ≤ 9 ∧
    (7 ≤ b → K + loss F Z ≤ 8) := by
  have := w.many
  have := w.four_or_less
  have := w.bounds
  have := w.numbers
  have := w.size
  have := w.isolated_core
  have := mantel6 w.tf (S := normal F Z) (by omega)
  by_cases a : (normal F Z).card = 6
  · omega
  have := mantel5 w.tf (S := normal F Z) (by omega)
  by_cases c : (normal F Z).card = 5
  · omega
  have := mantel4 w.tf (S := normal F Z) (by omega)
  omega

lemma Board.core_ind (w : Board F C X Y Z b p K g h) (s : S ⊆ normal F Z)
    (fr : indep F S) : S.card + 2 ≤ (normal F Z).card := by
  have a : ∀ i ∈ S, ∀ j ∈ nines F Z, ¬ F.Adj i j := fun i hi j hj f =>
    (zero_iff _ _ _).mp (w.all_iso hj) i (normal_sub F Z (s hi)) f.symm
  have t := w.small _ (union_subset (s.trans (normal_sub F Z)) (nine_sub F Z))
    (join_free fr w.high a)
  have d : Disjoint S (nines F Z) := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (s hi)).2
  rw [card_union_of_disjoint d] at t
  have := w.size
  omega

lemma Board.core_degree (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) : hits F i Z ≤ 4 := by
  have t := w.core_ind (show traceOn F i (normal F Z) ⊆ normal F Z from inter_subset_right)
    (trace_ind w.tf i _)
  change hits F i (normal F Z) + 2 ≤ _ at t
  rw [w.isolated_core.2 i hi]
  have := w.bands
  omega

lemma Board.core_arc (w : Board F C X Y Z b p K g h) (hi : i ∈ Z)
    (hj : j ∈ Z) (e : F.Adj i j) :
    hits F i Z + hits F j Z ≤ (normal F Z).card := by
  rw [w.isolated_core.2 i hi,w.isolated_core.2 j hj]
  exact meet_bound F w.tf _ e

structure Sparse (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (b p K g h : ℕ) : Prop
    extends Board F C X Y Z b p K g h where
  top : b ≤ 7

abbrev blends (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (X Y Z : Finset (Fin 23)) :=
  Z.filter fun i => 0 < hits F i X * hits F i Y

abbrev monoRows (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y Z : Finset (Fin 23)) := normal F Z \ blends F X Y (normal F Z)

lemma Sparse.flip (w : Sparse F C X Y Z b p K g h) : Sparse F C Y X Z b p K h g :=
  ⟨w.toBoard.rev,w.top⟩

lemma blends_symm (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (X Y Z : Finset (Fin 23)) :
    blends F X Y Z = blends F Y X Z := by
  ext i
  simp only [blends,mem_filter,Nat.mul_comm (hits F i X)]

lemma mono_symm (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (X Y Z : Finset (Fin 23)) :
    monoRows F X Y Z = monoRows F Y X Z := by
  unfold monoRows
  rw [blends_symm]

lemma mono_zero (hi : i ∈ monoRows F X Y Z) : hits F i X * hits F i Y = 0 := by
  obtain ⟨r,n⟩ := mem_sdiff.mp hi
  by_contra v
  exact n (mem_filter.mpr ⟨r,Nat.pos_of_ne_zero v⟩)

lemma mono_sub (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (X Y Z : Finset (Fin 23)) :
    monoRows F X Y Z ⊆ Z := sdiff_subset.trans (normal_sub F Z)

lemma Board.mono_bound (w : Board F C X Y Z b p K g h) (hi : i ∈ monoRows F X Y Z) :
    hits F i C ≤ 4 ∧ 0 < hits F i Z ∧
    8 + (8-F.degree i) ≤ expense F C X Y Z i := by
  have n := (mem_sdiff.mp hi).1
  have iz := normal_sub F Z n
  have t := Nat.mul_eq_zero.mp (mono_zero hi)
  have l : 0 < hits F i Z := by
    rcases t with x|y
    · exact w.rev.pure_active n x
    exact w.pure_active n y
  obtain ⟨j,hj⟩ := card_pos.mp l
  have := w.edge (mem_trace.mp hj).1
  have := w.no_empty (mem_trace.mp hj).2
  have := w.d_ord n
  have := w.value i
  have := w.rev.value i
  unfold expense weight
  omega

lemma Sparse.few (w : Sparse F C X Y Z b p K g h) :
    2 ≤ p ∧ p ≤ 3 ∧ K ≤ 6 ∧ 2*p ≤ K ∧ K ≤ 2*p+1 ∧
    (K = 6 → b = 7 ∧ p = 3) ∧ (5 ≤ K → b = 7) := by
  have := w.top
  have := w.bands
  have := w.twice
  have := w.fee
  omega

lemma Sparse.idle_three (w : Sparse F C X Y Z b p K g h) :
    ∃ x ∈ idle F X Y, hits F x Z = 3 := by
  by_contra! h
  have f (x) (hx : x ∈ idle F X Y) : 1 ≤ 8 - F.degree x := by
    obtain ⟨xx,q⟩ := mem_filter.mp hx
    have := w.left.link x xx
    have := h x hx
    omega
  have l : (idle F X Y).card*1 ≤ loss F (idle F X Y) := floor_sum f
  have := w.idle_loss
  have := w.count_idle
  have := w.few
  have := w.fee
  omega

lemma Board.idle_union (w : Board F C X Y Z b p K g h)
    (hx : x ∈ idle F X Y) (hy : y ∈ idle F Y X)
    (a : hits F x Z = 3) (d : hits F y Z = 3) :
    (traceOn F x Z ∪ traceOn F y Z).card = 6 ∧
    traceOn F x Z ∪ traceOn F y Z ⊆ Z \ blends F X Y Z := by
  have tx := (w.idle_contact hx).2
  have ty := (w.rev.idle_contact hy).2
  have dis : Disjoint (traceOn F x Z) (traceOn F y Z) := disjoint_left.mpr fun i hi hj => by
    have := tx i hi
    have := hit_pos (mem_trace.mp hj).1.symm (mem_filter.mp hy).1
    omega
  constructor
  · rw [card_union_of_disjoint dis]
    change hits F x Z + hits F y Z = _
    omega
  intro i hi
  refine mem_sdiff.mpr ⟨(union_subset inter_subset_right inter_subset_right) hi,fun m => ?_⟩
  have t := (mem_filter.mp m).2
  rcases mem_union.mp hi with h|h
  · rw [tx i h,mul_zero] at t
    omega
  rw [ty i h,zero_mul] at t
  omega

lemma Sparse.blend_cap (w : Sparse F C X Y Z b p K g h) :
    (blends F X Y Z).card ≤ 2 ∧
    (blends F X Y (normal F Z)).card ≤ (blends F X Y Z).card := by
  obtain ⟨x,hx,a⟩ := w.idle_three
  obtain ⟨y,hy,d⟩ := w.flip.idle_three
  obtain ⟨n,s⟩ := w.idle_union hx hy a d
  have := card_le_card s
  have := card_split (show blends F X Y Z ⊆ Z from filter_subset _ _)
  have := w.nz
  exact ⟨by omega,card_le_card (fun i hi =>
    mem_filter.mpr ⟨normal_sub F Z (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)⟩

lemma Sparse.idle_straight (w : Sparse F C X Y Z b p K g h)
    (two : (blends F X Y Z).card = 2) :
    indep F ((monoRows F X Y Z).filter fun i => hits F i Y = 0) := by
  obtain ⟨x,hx,a⟩ := w.idle_three
  obtain ⟨y,hy,d⟩ := w.flip.idle_three
  obtain ⟨n,s⟩ := w.idle_union hx hy a d
  have := card_split (show blends F X Y Z ⊆ Z from filter_subset _ _)
  have := w.nz
  have eq := eq_of_subset_of_card_le s (by omega)
  refine free_part (trace_ind w.tf x Z) (fun i hi => ?_)
  obtain ⟨m,iy⟩ := mem_filter.mp hi
  have v : i ∈ Z \ blends F X Y Z := mem_sdiff.mpr ⟨mono_sub F X Y Z m,fun r =>
    (Nat.ne_of_gt (mem_filter.mp r).2) (mono_zero m)⟩
  rw [← eq] at v
  refine (mem_union.mp v).resolve_right (fun k => ?_)
  have := hit_pos (mem_trace.mp k).1.symm (mem_filter.mp hy).1
  omega

abbrev wing (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C Y : Finset (Fin 23)) (i : Fin 23) :=
  if hits F i Y = 0 then profit F C Y i else 0

abbrev toll (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (i : Fin 23) :=
  hits F i C + (8-F.degree i) + excess F Z (profit F C Y) i + excess F Z (profit F C X) i

abbrev reserve (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C : Finset (Fin 23)) (i : Fin 23) := 4-hits F i C

lemma Board.wing_bound (w : Board F C X Y Z b p K g h) (s : U ⊆ Z) (t : T ⊆ Z)
    (d : Disjoint U T) (fr : indep F (U.filter fun i => hits F i Y = 0)) :
    (∑ i ∈ U, wing F C Y i) + (∑ j ∈ T, excess F Z (profit F C Y) j) ≤ g := by
  let V := U.filter fun i => hits F i Y = 0
  have v : V ⊆ U := filter_subset _ _
  unfold wing
  rw [← sum_filter]
  exact shift_weight (f := profit F C Y) w.left.pack (v.trans s) t (d.mono_left v) fr

lemma Board.quota (w : Board F C X Y Z b p K g h)
    (a : indep F ((monoRows F X Y Z).filter fun i => hits F i Y = 0))
    (d : indep F ((monoRows F X Y Z).filter fun i => hits F i X = 0)) :
    let U := monoRows F X Y Z
    let T := blends F X Y (normal F Z)
    (∑ i ∈ U, reserve F C i) + (∑ j ∈ T, toll F C X Y Z j) ≤ 4*T.card := by
  let R := normal F Z
  let T := blends F X Y R
  let U := monoRows F X Y Z
  have s : T ⊆ R := filter_subset _ _
  have sub : T ⊆ Z := s.trans (normal_sub F Z)
  have ss : U ⊆ Z := mono_sub F X Y Z
  have sep : Disjoint U T := (disjoint_complement R T).symm
  have l := w.wing_bound ss sub sep a
  have other := w.rev.wing_bound ss sub sep d
  have p (i) (hi : i ∈ U) :
      8 ≤ wing F C Y i + wing F C X i + 2*hits F i C + (8-F.degree i) := by
    have := Nat.mul_eq_zero.mp (mono_zero hi)
    have := w.value i
    have := w.rev.value i
    unfold wing
    split <;> split <;> omega
  have q := floor_sum p
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum] at q
  change U.card*8 ≤ (∑ i ∈ U, wing F C Y i) + (∑ i ∈ U, wing F C X i) +
    2*mass F U C + loss F U at q
  have v : (∑ i ∈ U, reserve F C i) + mass F U C = U.card*4 := by
    unfold mass
    rw [← sum_add_distrib]
    exact trace_sum (fun _ hi => Nat.sub_add_cancel (w.mono_bound hi).1)
  have sz : U.card + T.card = R.card := card_split s
  have c : mass F U C + mass F T C = mass F R C := msplit F C s
  have k : loss F U + loss F T = loss F R := sum_sdiff s
  have o : loss F R ≤ loss F Z := sum_sub_le (normal_sub F Z)
  have f : g+h+mass F R C+loss F Z = 4*R.card := w.regular_counts
  change (∑ i ∈ U, reserve F C i) + (∑ j ∈ T, toll F C X Y Z j) ≤ 4*T.card
  unfold toll
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
  change (∑ i ∈ U, reserve F C i) + (mass F T C + loss F T +
    (∑ j ∈ T, excess F Z (profit F C Y) j) + (∑ j ∈ T, excess F Z (profit F C X) j)) ≤ _
  omega

lemma Board.mono_spend (w : Board F C X Y Z b p K g h) :
    let U := monoRows F X Y Z
    let T := blends F X Y (normal F Z)
    loss F U + (∑ i ∈ T, expense F C X Y Z i) ≤ 8*T.card := by
  let R := normal F Z
  let T := blends F X Y R
  let U := monoRows F X Y Z
  have s : T ⊆ R := filter_subset _ _
  have f := sum_le_sum (fun i (hi : i ∈ U) => (w.mono_bound hi).2.2)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at f
  change U.card*8 + loss F U ≤ _ at f
  have sz : U.card + T.card = R.card := card_split s
  have t : (∑ i ∈ U, expense F C X Y Z i) + (∑ i ∈ T, expense F C X Y Z i)
      = ∑ i ∈ R, expense F C X Y Z i := sum_sdiff s
  have a : (∑ i ∈ R, expense F C X Y Z i) ≤ 8 * R.card := w.bank w.four_or_less
  change loss F U + (∑ i ∈ T, expense F C X Y Z i) ≤ 8*T.card
  omega

lemma Sparse.product_shape (w : Sparse F C X Y Z b p K g h)
    (hi : i ∈ blends F X Y (normal F Z)) :
    1 ≤ hits F i X ∧ 1 ≤ hits F i Y ∧ (hits F i X = 1 ∨ hits F i Y = 1) ∧
    hits F i X + hits F i Y = 1 + hits F i X * hits F i Y ∧
    1 ≤ hits F i X * hits F i Y ∧ hits F i X * hits F i Y ≤ p := by
  have t := (mem_filter.mp hi).2
  have x : 1 ≤ hits F i X := by
    by_contra! h
    rw [show hits F i X = 0 by omega,zero_mul] at t
    omega
  have y : 1 ≤ hits F i Y := by
    by_contra! h
    rw [show hits F i Y = 0 by omega,mul_zero] at t
    omega
  have a := w.area i
  have := w.few
  have d : hits F i X = 1 ∨ hits F i Y = 1 := by
    by_contra! h
    have := Nat.mul_le_mul (show 2 ≤ hits F i X by omega) (show 2 ≤ hits F i Y by omega)
    omega
  refine ⟨x,y,d,?_,t,a⟩
  rcases d with d|d <;> rw [d] <;> omega

lemma Sparse.prices (w : Sparse F C X Y Z b p K g h)
    (hi : i ∈ blends F X Y (normal F Z)) :
    let j := hits F i X * hits F i Y
    let a := hits F i C
    let d := 8-F.degree i
    let f := toll F C X Y Z i
    let t := expense F C X Y Z i
    1 ≤ j ∧ j ≤ p ∧ 1 ≤ a ∧ hits F i Z + a + j + d = 7 ∧ hits F i Z ≤ 4 ∧
    2*hits F i Z + d + 2*p ≤ 8+K ∧ a+d ≤ f ∧ 6+2*j ≤ f+K+a ∧ 2 ≤ f ∧
    2*a+2*d ≤ t ∧ 6+d ≤ t ∧ 14 ≤ t+2*a+2*j ∧
    12+2*j ≤ t+2*a+K ∧ 20 ≤ t+K+4*a+d := by
  have u := (mem_filter.mp hi).1
  have iz := normal_sub F Z u
  have lo := w.no_empty iz
  have cap := w.all_red iz
  have high := w.core_degree iz
  have d := w.d_ord u
  have width := w.row i iz
  have sh := w.product_shape hi
  have p := w.value i
  have q := w.toBoard.rev.value i
  have v := w.neighbors i
  have kg := w.few.2.2.1
  have a : 6 ≤ profit F C Y i + profit F C X i + (8-F.degree i) + 2*hits F i C := by
    rcases sh.2.2.1 with h|h <;> omega
  have c : 14 ≤ profit F C Y i + profit F C X i + 2*(8-F.degree i) +
      4*hits F i C + 2*(hits F i X * hits F i Y) := by omega
  have f : 6+2*(hits F i X * hits F i Y) ≤ toll F C X Y Z i + K + hits F i C := by
    unfold toll excess
    rcases sh.2.2.1 with h|h <;> omega
  have l : hits F i C + (8-F.degree i) ≤ toll F C X Y Z i := by
    unfold toll
    omega
  have bill : expense F C X Y Z i = profit F C Y i + profit F C X i +
      toll F C X Y Z i + hits F i C + (8-F.degree i) := by
    unfold expense weight toll
    omega
  clear p q v
  dsimp only
  omega

lemma Board.mono_edge (w : Board F C X Y Z b p K g h)
    (low : (blends F X Y (normal F Z)).card ≤ 1) :
    ∃ i ∈ monoRows F X Y Z, ∃ j ∈ monoRows F X Y Z, F.Adj i j := by
  let R := normal F Z
  let T := blends F X Y R
  let U := monoRows F X Y Z
  have s : T ⊆ R := filter_subset _ _
  have sub := s.trans (normal_sub F Z)
  have f : indep F T := fun i hi j hj e => e.ne (card_le_one.mp low i hi j hj)
  have t : mass F U U + 2 * mass F T R = 2*b :=
    (ind_account F s f).trans w.isolated_core.1
  have upper : mass F T R ≤ T.card * 4 := cap_sum fun i hi =>
    (hit_mono F (normal_sub F Z)).trans (w.core_degree (sub hi))
  have := w.bands
  change T.card ≤ 1 at low
  exact edge_exists (S := U) (by omega)

lemma Board.mono_link (w : Board F C X Y Z b p K g h) (e : F.Adj i j) :
    3 ≤ reserve F C i + reserve F C j := by
  have := w.edge e
  unfold reserve
  omega

lemma Board.reserve_edge (w : Board F C X Y Z b p K g h)
    (pos : 0 < mass F S S) : 3 ≤ ∑ i ∈ S, reserve F C i := by
  obtain ⟨i,hi,j,hj,e⟩ := edge_exists pos
  exact (w.mono_link e).trans (pair_sum_le hi hj e.ne.symm)

lemma Board.straight_when_free (w : Board F C X Y Z b p K g h)
    (low : loss F (monoRows F X Y Z) = 0) :
    indep F ((monoRows F X Y Z).filter fun i => hits F i Y = 0) := by
  intro i hi j hj e
  obtain ⟨a,y⟩ := mem_filter.mp hi
  obtain ⟨c,z⟩ := mem_filter.mp hj
  have iz := mono_sub F X Y Z a
  have jz := mono_sub F X Y Z c
  have t := pair_sum_le (f := fun z => 8-F.degree z) a c e.ne.symm
  change _ + _ ≤ loss F (monoRows F X Y Z) at t
  have := w.row i iz
  have := w.row j jz
  have := w.edge e
  have := w.core_arc iz jz e
  have := w.bands
  omega

lemma Board.mono_quota (w : Board F C X Y Z b p K g h)
    (low : loss F (monoRows F X Y Z) = 0) :
    (∑ i ∈ monoRows F X Y Z, reserve F C i) +
      (∑ j ∈ blends F X Y (normal F Z), toll F C X Y Z j) ≤
      4*(blends F X Y (normal F Z)).card := by
  have t := w.straight_when_free low
  rw [mono_symm] at low
  have s := w.rev.straight_when_free low
  rw [mono_symm] at s
  exact w.quota t s

lemma Sparse.together (w : Sparse F C X Y Z b p K g h) (two : (blends F X Y Z).card = 2) :
    (∑ i ∈ monoRows F X Y Z, reserve F C i) +
      (∑ j ∈ blends F X Y (normal F Z), toll F C X Y Z j) ≤
      4*(blends F X Y (normal F Z)).card := by
  have t := w.idle_straight two
  rw [blends_symm] at two
  have s := w.flip.idle_straight two
  rw [mono_symm] at s
  exact w.quota t s

lemma Sparse.one_mixed (w : Sparse F C X Y Z b p K g h)
    (low : (blends F X Y (normal F Z)).card ≤ 1) :
    ∃ i ∈ blends F X Y (normal F Z), blends F X Y Z = {i} ∧
      hits F i X * hits F i Y = p ∧ loss F (monoRows F X Y Z) + expense F C X Y Z i ≤ 8 := by
  let T := blends F X Y (normal F Z)
  let U := monoRows F X Y Z
  obtain ⟨j,hj,k,hk,e⟩ := w.mono_edge low
  have heavy : 3 ≤ ∑ j ∈ U, reserve F C j :=
    (w.mono_link e).trans (pair_sum_le hj hk e.ne.symm)
  have no : (∑ i ∈ U, reserve F C i) + (∑ j ∈ T, toll F C X Y Z j) > 4*T.card := by
    have z : T.card*2 ≤ ∑ j ∈ T, toll F C X Y Z j :=
      floor_sum (fun j hj => by have s := w.prices hj;dsimp only at s;omega)
    change T.card ≤ 1 at low
    omega
  have q := w.mono_spend
  change loss F U + (∑ i ∈ T, expense F C X Y Z i) ≤ 8*T.card at q
  have ne : T.Nonempty := by
    by_contra v
    rw [not_nonempty_iff_eq_empty.mp v,sum_empty,card_empty] at q
    exact (Nat.not_le_of_lt no) (w.mono_quota (by change loss F U = _;omega))
  obtain ⟨i,hi⟩ := ne
  have eq : T = {i} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by rw [card_singleton]; exact low)).symm
  have all : blends F X Y Z = {i} := by
    have n : (blends F X Y Z).card ≠ 2 := fun z => (Nat.not_le_of_lt no) (w.together z)
    have := w.blend_cap
    have s : i ∈ blends F X Y Z :=
      mem_filter.mpr ⟨normal_sub F Z (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr s) (by rw [card_singleton];omega)).symm
  have t : (∑ j ∈ blends F X Y Z, hits F j X * hits F j Y) =
      ∑ j ∈ Z, hits F j X * hits F j Y := by
    refine sum_subset (filter_subset _ _) fun j hj nj => ?_
    by_contra v
    exact nj (mem_filter.mpr ⟨hj,Nat.pos_of_ne_zero v⟩)
  rw [all,sum_singleton] at t
  rw [eq,sum_singleton,card_singleton] at q
  exact ⟨i,hi,all,(w.area i).antisymm (t.symm ▸ w.covered),q⟩

lemma Board.mono_near (w : Board F C X Y Z b p K g h) (e : F.Adj i j)
    (hj : j ∈ monoRows F X Y Z) :
    2 * hits F i C + 2 * (hits F i X * hits F i Y) ≤ 2 + K + (8-F.degree j) := by
  have := w.edge e
  have := w.neighbor_cap e (mono_sub F X Y Z hj)
  have := Nat.mul_eq_zero.mp (mono_zero hj)
  have := w.value j
  have := w.rev.value j
  omega

lemma Board.trace_normal (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    traceOn F i Z ⊆ normal F Z := by
  intro j hj
  obtain ⟨eq,jz⟩ := mem_trace.mp hj
  exact mem_sdiff.mpr ⟨jz,fun a => (zero_iff _ _ _).mp (w.all_iso a) _ hi eq.symm⟩

lemma Sparse.exactly_two (w : Sparse F C X Y Z b p K g h) :
    (blends F X Y (normal F Z)).card = 2 := by
  by_contra v
  obtain ⟨i,hi,all,m,cost⟩ := w.one_mixed (by have := w.blend_cap;omega)
  have iz := normal_sub F Z (mem_filter.mp hi).1
  let S := traceOn F i Z
  let U := monoRows F X Y Z
  have s : S ⊆ U := by
    intro j hj
    refine mem_sdiff.mpr ⟨w.trace_normal iz hj,fun n => ?_⟩
    have q : j ∈ blends F X Y Z :=
      mem_filter.mpr ⟨(mem_trace.mp hj).2,(mem_filter.mp n).2⟩
    rw [all] at q
    exact (mem_trace.mp hj).1.ne (mem_singleton.mp q).symm
  have pr := w.prices hi
  dsimp only at pr
  have t := w.few
  have n : 0 < hits F i Z := by
    by_contra! h
    have := w.isolated iz (by omega)
    omega
  obtain ⟨j,hj⟩ := card_pos.mp n
  have e := w.mono_near (mem_trace.mp hj).1 (s hj)
  have u : 8-F.degree j ≤ loss F (monoRows F X Y Z) :=
    term_le_sum (f := fun z => 8-F.degree z) (s hj)
  have a : 2 ≤ hits F i Z ∧ hits F i C = 2 ∧ loss F (monoRows F X Y Z) = 1 := by omega
  have b (j) (hj : j ∈ S) : 1 ≤ 8-F.degree j := by
    have := w.mono_near (mem_trace.mp hj).1 (s hj)
    omega
  have q : hits F i Z * 1 ≤ loss F (monoRows F X Y Z) := (floor_sum b).trans (sum_sub_le s)
  omega

structure Dual (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (b p K g h : ℕ) (i j : Fin 23) : Prop
    extends Sparse F C X Y Z b p K g h where
  diff : i ≠ j
  pair : blends F X Y (normal F Z) = {i,j}

lemma Dual.switch (w : Dual F C X Y Z b p K g h i j) :
    Dual F C X Y Z b p K g h j i :=
  ⟨w.toSparse,w.diff.symm,w.pair.trans (pair_comm _ _)⟩

lemma Dual.first (w : Dual F C X Y Z b p K g h i j) :
    i ∈ blends F X Y (normal F Z) := w.pair.symm ▸ mem_insert_self _ _

lemma Dual.inZ (w : Dual F C X Y Z b p K g h i j) : i ∈ Z :=
  normal_sub F Z (mem_filter.mp w.first).1

lemma Dual.size_pure (w : Dual F C X Y Z b p K g h i j) :
    (monoRows F X Y Z).card + 2 = (normal F Z).card := by
  have t := card_split (show blends F X Y (normal F Z) ⊆ normal F Z from filter_subset _ _)
  have n := w.exactly_two
  rw [n] at t
  exact t

lemma Dual.cost (w : Dual F C X Y Z b p K g h i j) :
    (∑ u ∈ monoRows F X Y Z, reserve F C u) + toll F C X Y Z i + toll F C X Y Z j ≤ 8 ∧
    loss F (monoRows F X Y Z) + expense F C X Y Z i + expense F C X Y Z j ≤ 16 := by
  have n := w.exactly_two
  have t := w.together (by have := w.blend_cap;omega)
  have m := w.mono_spend
  dsimp only at m
  have ne : i ∉ ({j} : Finset _) := by simpa using w.diff
  rw [n,w.pair,sum_insert ne,sum_singleton] at t m
  omega

lemma Dual.pure_part (w : Dual F C X Y Z b p K g h i j) :
    let U := monoRows F X Y Z
    (F.Adj i j → hits F i U + 1 = hits F i Z) ∧
    (¬ F.Adj i j → hits F i U = hits F i Z) := by
  have s := intersect_add F i (show blends F X Y (normal F Z) ⊆ normal F Z from filter_subset _ _)
  have sz : hits F i (blends F X Y (normal F Z)) = hits F i {j} := by
    rw [w.pair]
    apply congrArg card
    ext x
    simp only [mem_inter,mem_insert,mem_singleton,mem_neighborFinset]
    have h : F.Adj i x → x ≠ i := fun e => e.ne.symm
    tauto
  rw [sz,← w.isolated_core.2 i w.inZ] at s
  change hits F i {j} + hits F i (monoRows F X Y Z) = _ at s
  dsimp only
  constructor
  · intro h
    rw [hit_one h] at s
    omega
  intro h
  rw [show hits F i {j} = 0 from (zero_iff _ _ _).mpr (by simpa using h)] at s
  omega

lemma Board.mono_floor (w : Board F C X Y Z b p K g h) (e : F.Adj i j) :
    hits F i C - 1 ≤ reserve F C j := by
  have := w.edge e
  unfold reserve
  omega

lemma Board.cost_all (w : Board F C X Y Z b p K g h) :
    hits F i S * (hits F i C - 1) ≤ ∑ j ∈ S, reserve F C j := by
  have t := floor_sum (I := traceOn F i S) (fun _ hj => w.mono_floor (mem_trace.mp hj).1)
  exact t.trans (sum_sub_le inter_subset_right)

lemma Board.cost_above (w : Board F C X Y Z b p K g h) (pos : 0 < mass F S S) (i : Fin 23) :
    3 + (hits F i S - 1) * (hits F i C - 1) ≤ ∑ j ∈ S, reserve F C j := by
  obtain ⟨j,hj,k,hk,e⟩ := edge_exists pos
  let P := ({j,k} : Finset _)
  let A := traceOn F i S
  let T := A \ P
  have sub : T ⊆ S := sdiff_subset.trans inter_subset_right
  have first : P ⊆ S := insert_subset hj (singleton_subset_iff.mpr hk)
  have link : 3 ≤ ∑ l ∈ P, reserve F C l := by
    unfold P
    rw [sum_insert (by simpa using e.ne),sum_singleton]
    exact w.mono_link e
  have t : hits F i S - 1 ≤ T.card := by
    have d : (A ∩ P).card ≤ 1 := by
      by_cases a : j ∈ A
      · have n : k ∉ A := fun f => trace_ind w.tf i S j a k f e
        have s : A ∩ P ⊆ ({j} : Finset _) := by
          intro l hl
          obtain ⟨la,lp⟩ := mem_inter.mp hl
          rw [mem_singleton]
          exact (mem_insert.mp lp).resolve_right (fun z => n ((mem_singleton.mp z) ▸ la))
        exact (card_le_card s).trans (card_singleton _).le
      have s : A ∩ P ⊆ ({k} : Finset _) := by
        intro l hl
        obtain ⟨la,lp⟩ := mem_inter.mp hl
        exact (mem_insert.mp lp).resolve_left (fun z => a (z ▸ la))
      exact (card_le_card s).trans (card_singleton _).le
    have f : A.card ≤ (A ∩ P).card + T.card := by
      have c := card_union_le (A ∩ P) T
      rw [show A ∩ P ∪ T = A from (join_difference A P).symm] at c
      exact c
    change A.card - 1 ≤ T.card
    omega
  have z := sum_sub_le (f := reserve F C) (union_subset first sub)
  rw [sum_union (disjoint_complement A P)] at z
  have q : T.card * (hits F i C - 1) ≤ ∑ j ∈ T, reserve F C j :=
    floor_sum fun _ hj => w.mono_floor (mem_trace.mp (mem_sdiff.mp hj).1).1
  exact (Nat.add_le_add link ((Nat.mul_le_mul_right _ t).trans q)).trans z

lemma Dual.ceiling (w : Dual F C X Y Z b p K g h i j)
    (pos : 0 < mass F (monoRows F X Y Z) (monoRows F X Y Z)) :
    let k := hits F i (monoRows F X Y Z)
    let W := ∑ u ∈ monoRows F X Y Z, reserve F C u
    3 ≤ W ∧ (2 ≤ hits F i C → 2+k ≤ W) ∧ (3 ≤ hits F i C → 1+2*k ≤ W) := by
  let k := hits F i (monoRows F X Y Z)
  have t := w.cost_above pos i
  have v := w.reserve_edge pos
  dsimp only
  refine ⟨v,fun c => ?_,fun c => ?_⟩
  · have := Nat.mul_le_mul_left (k-1) (show 1 ≤ hits F i C - 1 by omega)
    unfold k at this
    omega
  have := Nat.mul_le_mul_left (k-1) (show 2 ≤ hits F i C - 1 by omega)
  unfold k at this
  omega

lemma Dual.close_rates (w : Dual F C X Y Z b p K g h i j)
    (pos : 0 < mass F (monoRows F X Y Z) (monoRows F X Y Z))
    (low : toll F C X Y Z i = 2) :
    (hits F i C = 2 ∧ hits F i X * hits F i Y = 2 ∧ hits F i Z = 3 ∧
        F.Adj i j ∧ toll F C X Y Z j = 2) ∨
    (hits F i C = 1 ∧ hits F i X * hits F i Y = 1 ∧ hits F i Z = 4 ∧
        p = 2 ∧ K = 5 ∧ expense F C X Y Z j = 6) := by
  have a := w.prices w.first
  have d := w.prices w.switch.first
  have c := w.ceiling pos
  have v := w.pure_part
  dsimp only at a d c v
  have := w.cost
  have := w.few
  by_cases x : hits F i C = 1
  · right
    have m : hits F i X * hits F i Y = 1 := by omega
    have b : hits F i Z = 4 := by omega
    have z : p = 2 ∧ K = 5 := by omega
    exact ⟨x,m,b,z.1,z.2,by omega⟩
  left
  have y : hits F i C = 2 := by omega
  have k := c.2.1 y.ge
  have e : F.Adj i j := by
    by_contra no
    have := v.2 no
    omega
  have := v.1 e
  exact ⟨y,by omega,by omega,e,by omega⟩

lemma Dual.no_cross (w : Dual F C X Y Z b p K g h i j)
    (pos : 0 < mass F (monoRows F X Y Z) (monoRows F X Y Z))
    (low : toll F C X Y Z i = 2) : False := by
  have a := w.close_rates pos low
  have d := w.prices w.switch.first
  have c := w.switch.ceiling pos
  have v := w.switch.pure_part
  dsimp only at d c v
  have := w.cost
  have := w.few
  have := w.bands
  by_cases e : F.Adj i j
  · have := w.edge e
    have := w.core_arc w.inZ w.switch.inZ e
    rcases a with a|a <;> omega
  have := v.2 (fun t => e t.symm)
  rcases a with a|a
  · exact e a.2.2.2.1
  have q : 3 ≤ hits F j C := by omega
  have := c.2.2 q
  omega

lemma Dual.free (w : Dual F C X Y Z b p K g h i j) :
    indep F (monoRows F X Y Z) := by
  apply free_of_mass
  by_contra v
  have pos := Nat.pos_of_ne_zero v
  have := w.reserve_edge pos
  have a := w.prices w.first
  have d := w.prices w.switch.first
  dsimp only at a d
  have := w.cost
  by_cases q : toll F C X Y Z i = 2
  · exact w.no_cross pos q
  exact w.switch.no_cross pos (by omega)

lemma Board.split_core (w : Board F C X Y Z b p K g h) (s : S ⊆ normal F Z) :
    2 * mass F S Z + mass F (normal F Z \ S) (normal F Z \ S) = 2*b + mass F S S := by
  let R := normal F Z
  have t := edge_split F (disjoint_complement R S)
  rw [union_sdiff_of_subset s] at t
  have n : mass F R R = 2*b := w.isolated_core.1
  have c := msplit' F S s
  have x : mass F S Z = mass F S R :=
    sum_congr rfl fun _ hi => w.isolated_core.2 _ (normal_sub F Z (s hi))
  unfold R at *
  omega

lemma sum_two {j k : Fin 23} (f : Fin 23 → ℕ) (d : j ≠ k) :
    (∑ i ∈ ({j,k} : Finset _), f i) = f j + f k := by
  rw [sum_insert (by simpa using d),sum_singleton]

lemma Dual.only (w : Dual F C X Y Z b p K g h i j) :
    ¬ F.Adj i j ∧ hits F i Z + hits F j Z = b ∧
    hits F i (monoRows F X Y Z) = hits F i Z ∧ 2 ≤ hits F i Z := by
  let T := blends F X Y (normal F Z)
  have f : T ⊆ normal F Z := filter_subset _ _
  have q := w.split_core f
  change 2 * mass F T Z + mass F (monoRows F X Y Z) (monoRows F X Y Z) = 2*b + mass F T T at q
  rw [mass_zero F w.free,show mass F T Z = hits F i Z + hits F j Z by
    unfold T
    rw [w.pair]
    exact sum_two _ w.diff] at q
  have := w.bands
  have no : ¬ F.Adj i j := by
    intro e
    have := w.core_arc w.inZ w.switch.inZ e
    have jn : j ∈ T := w.switch.first
    have u : hits F i T ≤ mass F T T := term_le_sum (f := fun z => hits F z T) w.first
    have := hit_pos e jn
    omega
  have ind : indep F T := by
    unfold T
    rw [w.pair]
    rw [← singleton_union]
    apply join_free (by simp [indep]) (by simp [indep])
    simpa using no
  rw [mass_zero F ind] at q
  have := w.core_degree w.switch.inZ
  exact ⟨no,by omega,w.pure_part.2 no,by omega⟩

lemma Dual.spend (w : Dual F C X Y Z b p K g h i j) :
    hits F i C ≤ 2 ∧
    (hits F i C = 2 → hits F i Z ≤ ∑ u ∈ monoRows F X Y Z, reserve F C u) := by
  have t := w.cost_all (S := monoRows F X Y Z) (i := i)
  rw [w.only.2.2.1] at t
  have v := w.prices w.first
  have u := w.prices w.switch.first
  dsimp only at v u
  have := w.only
  have := w.cost
  constructor
  · by_contra! h
    have := Nat.mul_le_mul (show 2 ≤ hits F i Z by omega) (show 2 ≤ hits F i C - 1 by omega)
    omega
  intro a
  rw [a] at t
  omega

lemma Dual.low_rates (w : Dual F C X Y Z b p K g h i j) (low : K ≤ 5) :
    7 ≤ expense F C X Y Z i ∧
    (expense F C X Y Z i ≤ 9 → hits F i C = 2 ∧
      6 ≤ toll F C X Y Z i + hits F i Z ∧
      hits F i Z ≤ ∑ u ∈ monoRows F X Y Z, reserve F C u) := by
  have v := w.prices w.first
  dsimp only at v
  have up := w.spend.1
  have lo : 2 ≤ hits F i Z := w.only.2.2.2
  have edge : 5 ≤ K → 3 ≤ hits F i Z := by
    intro k
    have := w.few.2.2.2.2.2.2 k
    have := w.core_degree w.switch.inZ
    have := w.only.2.1
    omega
  have sharp : hits F i C ≠ 2 → 10 ≤ expense F C X Y Z i := by
    intro no
    by_cases q : K = 5
    · have := edge q.ge
      omega
    omega
  refine ⟨?_,fun a => ?_⟩
  · by_contra! h
    have : hits F i C = 2 := by omega
    omega
  have two : hits F i C = 2 := by omega
  refine ⟨two,?_,w.spend.2 two⟩
  by_cases q : K = 5
  · have := edge q.ge
    omega
  omega

lemma Dual.high_rates (w : Dual F C X Y Z b p K g h i j) :
    K = 6 ∧ b = 7 := by
  have cap := w.few
  have q : K = 6 := by
    by_contra h
    have d : K ≤ 5 := by omega
    have t := w.low_rates d
    have s := w.switch.low_rates d
    have := w.cost
    obtain ⟨_,u,f⟩ := t.2 (by omega)
    obtain ⟨_,r,c⟩ := s.2 (by omega)
    have := w.only.2.1
    have := w.top
    omega
  exact ⟨q,(cap.2.2.2.2.2.1 q).1⟩

lemma Dual.large_pay (w : Dual F C X Y Z b p K g h i j)
    (n : hits F i Z = 4) :
    8 ≤ expense F C X Y Z i ∧
    ((expense F C X Y Z i ≤ 9) → hits F i C = 2 ∧
      toll F C X Y Z j ≤ 2) := by
  have v := w.prices w.first
  dsimp only at v
  have q := w.high_rates.1
  have := w.few.2.2.2.2.2.1 q
  have := w.spend.1
  have a : hits F i C = 2 ∨ 10 ≤ expense F C X Y Z i := by omega
  refine ⟨?_,fun low => ?_⟩
  · rcases a with x|x <;> omega
  have eq : hits F i C = 2 := by omega
  have := w.spend.2 eq
  have := w.cost
  exact ⟨eq,by omega⟩

lemma Dual.smaller_pay (w : Dual F C X Y Z b p K g h i j)
    (n : hits F i Z = 3) (small : toll F C X Y Z i ≤ 2 ∨ expense F C X Y Z i ≤ 6) :
    hits F i C = 2 ∧ hits F i X * hits F i Y = 2 := by
  have v := w.prices w.first
  dsimp only at v
  have := w.high_rates.1
  have := w.spend.1
  rcases small with small|small <;> omega

lemma Dual.final_rates (w : Dual F C X Y Z b p K g h i j) (ord : hits F j Z ≤ hits F i Z) :
    b = 7 ∧ K = 6 ∧ hits F i Z = 4 ∧ hits F j Z = 3 ∧ hits F j C = 2 ∧
    hits F j X * hits F j Y = 2 ∧ (8 ≤ expense F C X Y Z i) ∧
    (expense F C X Y Z i = 8 → hits F i C = 2) := by
  obtain ⟨k6,b7⟩ := w.high_rates
  have num : hits F i Z = 4 ∧ hits F j Z = 3 := by
    have := w.only.2.1
    have := w.core_degree w.inZ
    omega
  have bill := w.large_pay num.1
  have cap : toll F C X Y Z j ≤ 2 ∨ expense F C X Y Z j ≤ 6 := by
    by_cases small : expense F C X Y Z i ≤ 9
    · exact Or.inl (bill.2 small).2
    have := w.cost
    exact Or.inr (by omega)
  obtain ⟨a,m⟩ := w.switch.smaller_pay num.2 cap
  exact ⟨b7,k6,num.1,num.2,a,m,bill.1,fun e => (bill.2 (by omega)).1⟩

lemma Dual.neighbor_mono (w : Dual F C X Y Z b p K g h i j) :
    traceOn F i Z ⊆ monoRows F X Y Z := by
  intro l hl
  refine mem_sdiff.mpr ⟨w.trace_normal w.inZ hl,fun n => ?_⟩
  have e := (mem_trace.mp hl).1
  rw [w.pair,mem_insert,mem_singleton] at n
  rcases n with f|f
  · exact e.ne f.symm
  exact w.only.1 (f ▸ e)

lemma Dual.neighbor_loss (w : Dual F C X Y Z b p K g h i j)
    (k6 : K = 6) (n : hits F i Z = 3) (a : hits F i C = 2)
    (m : hits F i X * hits F i Y = 2) :
    2 ≤ loss F (traceOn F i Z) := by
  have point (l) (hl : l ∈ traceOn F i Z) :
      2 ≤ profit F C Y l + profit F C X l + (8-F.degree l) := by
    have := Nat.mul_eq_zero.mp (mono_zero (w.neighbor_mono hl))
    have := w.edge (mem_trace.mp hl).1
    rw [w.value,w.toBoard.rev.value]
    omega
  have t := floor_sum point
  rw [sum_add_distrib,sum_add_distrib] at t
  change hits F i Z * 2 ≤ nearSum F Z (profit F C Y) i + nearSum F Z (profit F C X) i +
    loss F (traceOn F i Z) at t
  have := w.neighbors i
  omega

lemma Dual.order_absurd (w : Dual F C X Y Z b p K g h i j) (ord : hits F j Z ≤ hits F i Z) :
    False := by
  let U := monoRows F X Y Z
  let V := traceOn F j Z
  obtain ⟨b7,k6,i4,j3,cj,mj,fee,exactCost⟩ := w.final_rates ord
  have sub : V ⊆ U := w.switch.neighbor_mono
  have high : 2 ≤ loss F V := w.switch.neighbor_loss k6 j3 cj mj
  have v := w.prices w.switch.first
  dsimp only at v
  have s := w.cost
  have lm : loss F V ≤ loss F (monoRows F X Y Z) := sum_sub_le sub
  have ci : hits F i C = 2 := exactCost (by omega)
  have ns : U.card = 4 := by
    have := w.size_pure
    have := w.bands
    have := w.size
    have := w.numbers
    unfold U
    omega
  have nv : V.card = 3 := j3
  have n : 0 < (U \ V).card := by have := card_split sub;omega
  obtain ⟨k,hk⟩ := card_pos.mp n
  obtain ⟨ku,kv⟩ := mem_sdiff.mp hk
  have kz := mono_sub F X Y Z ku
  have lk : 8 ≤ F.degree k := by
    have sub' := insert_subset ku sub
    have d := sum_sub_le (f := fun l => 8-F.degree l) sub'
    rw [sum_insert kv] at d
    change 8-F.degree k + loss F V ≤ loss F (monoRows F X Y Z) at d
    omega
  have f : traceOn F k Z ⊆ {i} := by
    intro l hl
    have kl := (mem_trace.mp hl).1
    have a : l ∈ blends F X Y (normal F Z) := by
      by_contra x
      exact w.free k ku l (mem_sdiff.mpr ⟨w.trace_normal kz hl,x⟩) kl
    rw [w.pair,mem_insert,mem_singleton] at a
    refine mem_singleton.mpr (a.resolve_right (fun x => kv ?_))
    exact mem_trace.mpr ⟨x ▸ kl.symm,kz⟩
  have lone : hits F k Z ≤ 1 := (card_le_card f).trans (card_singleton _).le
  obtain ⟨l,hl⟩ := card_pos.mp (w.mono_bound ku).2.1
  have ik : F.Adj i k := (mem_singleton.mp (f hl)) ▸ (mem_trace.mp hl).1.symm
  have := Nat.mul_eq_zero.mp (mono_zero ku)
  have := w.row k kz
  have := w.edge ik
  have := w.product_shape w.first
  omega

lemma Sparse.impossible (w : Sparse F C X Y Z b p K g h) : False := by
  obtain ⟨i,j,d,t⟩ := card_eq_two.mp w.exactly_two
  have u : Dual F C X Y Z b p K g h i j := ⟨w,d,t⟩
  rcases Nat.le_total (hits F j Z) (hits F i Z) with h|h
  · exact u.order_absurd h
  exact u.switch.order_absurd h

lemma Board.eight_or_nine (w : Board F C X Y Z b p K g h) :
    (b = 8 ∨ b = 9) ∧ (normal F Z).card = 6 ∧ (nines F Z).card = 2 := by
  have n : 8 ≤ b := by
    by_contra! no
    exact Sparse.impossible (show Sparse F C X Y Z b p K g h from ⟨w,by omega⟩)
  have := w.bands
  have := w.size
  omega

/- The remaining six vertices span eight or nine edges. -/
structure Parts (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (b p K g h : ℕ) (A B : Finset (Fin 23)) : Prop
    extends Board F C X Y Z b p K g h where
  split : A ∪ B = normal F Z
  dis : Disjoint A B
  one : indep F A
  two : indep F B
  sizes : (A.card = 2 ∧ B.card = 4) ∨ (A.card = 4 ∧ B.card = 2) ∨
    (A.card = 3 ∧ B.card = 3)


lemma Parts.swap (w : Parts F C X Y Z b p K g h A B) : Parts F C X Y Z b p K g h B A :=
  ⟨w.toBoard,(union_comm _ _).trans w.split,w.dis.symm,w.two,w.one,
    by have := w.sizes;omega⟩

lemma Parts.flip (w : Parts F C X Y Z b p K g h A B) : Parts F C Y X Z b p K h g A B :=
  ⟨w.toBoard.rev,w.split,w.dis,w.one,w.two,w.sizes⟩

lemma Parts.sub (w : Parts F C X Y Z b p K g h A B) : A ⊆ normal F Z :=
  w.split ▸ (show A ⊆ A ∪ B from subset_union_left)

lemma Parts.inZ (w : Parts F C X Y Z b p K g h A B) : A ⊆ Z :=
  w.sub.trans (normal_sub F Z)

lemma Parts.across (w : Parts F C X Y Z b p K g h A B) (hi : i ∈ A) :
    hits F i Z = hits F i B := by
  rw [w.isolated_core.2 i (w.inZ hi),← w.split,hit_join F i w.dis,indep_hits F w.one hi,zero_add]

lemma Parts.trace (w : Parts F C X Y Z b p K g h A B) (hi : i ∈ A) :
    traceOn F i Z = traceOn F i B :=
  (eq_of_subset_of_card_le (inter_subset_inter (Subset.refl _) w.swap.inZ) (w.across hi).le).symm

lemma Parts.mass_side (w : Parts F C X Y Z b p K g h A B) :
    mass F A B = b ∧ mass F A Z = b := by
  have t := edge_split F w.dis
  rw [w.split,w.isolated_core.1,mass_zero F w.one,mass_zero F w.two] at t
  have f : mass F A Z = mass F A B := sum_congr rfl fun _ hi => w.across hi
  omega

lemma Parts.product (w : Parts F C X Y Z b p K g h A B) :
    b ≤ A.card * B.card ∧ A.card * B.card ≤ b+1 := by
  refine ⟨w.mass_side.1.symm.le.trans (mass_le F A B), ?_⟩
  have := w.eight_or_nine
  rcases w.sizes with ⟨a,c⟩|⟨a,c⟩|⟨a,c⟩ <;> rw [a,c] <;> omega

lemma Board.large_side (w : Board F C X Y Z b p K g h) (s : A ⊆ normal F Z)
    (fr : indep F A) (size : A.card = 4) :
    Parts F C X Y Z b p K g h A (normal F Z \ A) := by
  let R := normal F Z
  let B := R \ A
  have n : R.card = 6 := w.eight_or_nine.2.1
  have m : B.card + A.card = R.card := card_split s
  have l := w.split_core s
  have v := msplit F Z s
  have cap : mass F B Z ≤ B.card * 4 := cap_sum fun _ hj =>
    w.core_degree (normal_sub F Z (mem_sdiff.mp hj).1)
  have f : mass F R Z = 2*b := by
    have e : mass F R Z = mass F R R :=
      sum_congr rfl fun _ hj => w.isolated_core.2 _ (normal_sub F Z hj)
    exact e.trans w.isolated_core.1
  change mass F B Z + mass F A Z = mass F R Z at v
  change 2*mass F A Z + mass F B B = 2*b + mass F A A at l
  have := w.eight_or_nine
  rw [mass_zero F fr] at l
  have ind : indep F B := free_of_mass (by omega)
  exact ⟨w,union_sdiff_of_subset s,disjoint_complement _ _,fr,ind,
    Or.inr (Or.inl ⟨size,show B.card = 2 by omega⟩)⟩

lemma Board.threes (w : Board F C X Y Z b p K g h)
    (low : ∀ i ∈ normal F Z, hits F i Z ≤ 3) :
    ∃ i ∈ normal F Z, ∃ j ∈ normal F Z, F.Adj i j ∧ hits F i Z = 3 ∧ hits F j Z = 3 := by
  let R := normal F Z
  let T := R.filter fun i => hits F i Z = 3
  have s : T ⊆ R := filter_subset _ _
  have n : R.card = 6 := w.eight_or_nine.2.1
  have m : (R \ T).card + T.card = R.card := card_split s
  have e : mass F T R = T.card*3 := exact_mass fun i hi =>
    (w.isolated_core.2 i (normal_sub F Z (s hi))).symm.trans (mem_filter.mp hi).2
  have a : mass F (R \ T) R ≤ (R \ T).card*2 := by
    refine cap_sum (fun i hi => ?_)
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    have q : hits F i Z ≠ 3 := fun t => v (mem_filter.mpr ⟨u,t⟩)
    have h : hits F i Z = hits F i R := w.isolated_core.2 _ (normal_sub F Z u)
    have := low _ u
    omega
  have v := msplit F R s
  have r : mass F R R = 2*b := w.isolated_core.1
  have := w.eight_or_nine
  by_contra! h
  have ind : indep F T := fun i hi j hj f =>
    h i (s hi) j (s hj) f (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have t := (w.count (s.trans (normal_sub F Z)) ind).1
  have z : mass F T Z = T.card*3 := exact_mass fun _ hi => (mem_filter.mp hi).2
  omega

lemma Board.bipart (w : Board F C X Y Z b p K g h) :
    ∃ A B, Parts F C X Y Z b p K g h A B := by
  by_cases q : ∀ i ∈ normal F Z, hits F i Z ≤ 3
  · obtain ⟨i,hi,j,hj,e,v,t⟩ := w.threes q
    let A := traceOn F i Z
    let B := traceOn F j Z
    have d : Disjoint A B := traces_disjoint w.tf e Z
    have r := w.eight_or_nine.2.1
    have s : A ∪ B ⊆ normal F Z := union_subset
      (w.trace_normal (normal_sub F Z hi)) (w.trace_normal (normal_sub F Z hj))
    have n : A.card = 3 := v
    have m : B.card = 3 := t
    have eq := eq_of_subset_of_card_le s (by rw [card_union_of_disjoint d,n,m,r])
    exact ⟨A,B,w,eq,d,trace_ind w.tf i Z,trace_ind w.tf j Z,Or.inr (Or.inr ⟨n,m⟩)⟩
  push Not at q
  obtain ⟨i,hi,t⟩ := q
  have iz := normal_sub F Z hi
  have := w.core_degree iz
  exact ⟨_,_,w.large_side (w.trace_normal iz) (trace_ind w.tf i Z)
    (show hits F i Z = 4 by omega)⟩

abbrev centers (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (A B : Finset (Fin 23)) :=
  A.filter fun i => hits F i B = B.card

abbrev tips (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (A B : Finset (Fin 23)) :=
  A \ centers F A B

abbrev common (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (C A : Finset (Fin 23)) :=
  C.filter fun c => hits F c A = A.card

lemma Parts.central (w : Parts F C X Y Z b p K g h A B)
    (hi : i ∈ centers F A B) : hits F i Z = B.card :=
  (w.across (mem_filter.mp hi).1).trans (mem_filter.mp hi).2

lemma Parts.faces (_w : Parts F C X Y Z b p K g h A B) (hi : i ∈ centers F A B)
    (hj : j ∈ B) : F.Adj i j := full_hits.mp (mem_filter.mp hi).2 _ hj

lemma Parts.boundary (w : Parts F C X Y Z b p K g h A B) :
    (tips F A B).card ≤ 1 ∧ (centers F A B).card + 1 ≥ A.card ∧
    (centers F A B).Nonempty ∧
    (A.card * B.card = b → centers F A B = A) := by
  let R := centers F A B
  let T := tips F A B
  have sub : R ⊆ A := filter_subset _ _
  have f (i) (hi : i ∈ A) :
      hits F i B + (if hits F i B = B.card then 0 else 1) ≤ B.card := by
    have := hits_le F i B
    split <;> omega
  have u := cap_sum f
  rw [sum_add_distrib] at u
  have e : (∑ i ∈ A, (if hits F i B = B.card then 0 else 1)) + R.card = A.card := by
    have g (i) (_hi : i ∈ A) : (if hits F i B = B.card then 0 else 1) +
        (if hits F i B = B.card then 1 else 0) = 1 := by split <;> omega
    have r := trace_sum g
    rw [sum_add_distrib,sum_top,mul_one] at r
    exact r
  change mass F A B + _ ≤ _ at u
  have a : T.card + R.card = A.card := card_split sub
  have := w.mass_side
  have := w.product
  have := w.sizes
  exact ⟨show T.card ≤ 1 by omega,show R.card + 1 ≥ A.card by omega,
    card_pos.mp (show 0 < R.card by omega),fun h => eq_of_subset_of_card_le sub (show A.card ≤ R.card by omega)⟩

lemma Parts.neighbors (w : Parts F C X Y Z b p K g h A B) (hi : i ∈ A)
    (hj : j ∈ Z) (e : F.Adj i j) : j ∈ B := by
  have t : j ∈ traceOn F i Z := mem_trace.mpr ⟨e,hj⟩
  rw [w.trace hi] at t
  exact (mem_trace.mp t).2

lemma Parts.tip (w : Parts F C X Y Z b p K g h A B) (hi : i ∈ tips F A B) :
    hits F i Z + 1 = B.card ∧ traceOn F i B = centers F B A := by
  obtain ⟨a,no⟩ := mem_sdiff.mp hi
  have v : hits F i B ≠ B.card := fun h => no (mem_filter.mpr ⟨a,h⟩)
  have s : centers F B A ⊆ traceOn F i B := fun j hj =>
    mem_trace.mpr ⟨(w.swap.faces hj a).symm,(mem_filter.mp hj).1⟩
  have := w.swap.boundary.2.1
  have t : (centers F B A).card ≤ hits F i B := card_le_card s
  have := hits_le F i B
  rw [w.across a]
  exact ⟨by omega,(eq_of_subset_of_card_le s (show hits F i B ≤ _ by omega)).symm⟩

lemma Parts.centers_size (w : Parts F C X Y Z b p K g h A B)
    (n : b < A.card*B.card) :
    (tips F A B).card = 1 ∧ (centers F A B).card + 1 = A.card := by
  have q := w.boundary.1
  have t : (tips F A B).card + (centers F A B).card = A.card := card_split (filter_subset _ _)
  have small : (centers F A B).card < A.card := by
    by_contra! h
    have e := eq_of_subset_of_card_le (show centers F A B ⊆ A from filter_subset _ _) h
    have m : mass F A B = A.card * B.card := exact_mass fun i hi =>
      (mem_filter.mp (show i ∈ centers F A B from e.symm ▸ hi)).2
    have := w.mass_side
    omega
  omega

lemma Parts.common_eq (w : Parts F C X Y Z b p K g h A B) (hi : i ∈ centers F A B) :
    traceOn F i C = common F C A := by
  obtain ⟨ia,full⟩ := mem_filter.mp hi
  ext x
  rw [mem_trace,common,mem_filter]
  constructor
  · rintro ⟨e,hx⟩
    refine ⟨hx,full_hits.mpr fun j hj => ?_⟩
    by_contra no
    obtain ⟨k,hk,u,v⟩ := (w.column x hx).2 j (w.inZ hj) (fun d => no d.symm)
    have ik := full_hits.mp full k (w.neighbors hj hk u)
    exact common_free w.tf e ik v
  rintro ⟨hx,t⟩
  exact ⟨(full_hits.mp t i ia).symm,hx⟩

lemma Parts.blocks (w : Parts F C X Y Z b p K g h A B) (hi : i ∈ tips F A B) :
    traceOn F i C = C \ common F C B := by
  have ia := (mem_sdiff.mp hi).1
  ext x
  rw [mem_trace,mem_sdiff]
  constructor
  · rintro ⟨e,hx⟩
    refine ⟨hx,fun b => ?_⟩
    obtain ⟨j,hj⟩ := w.swap.boundary.2.2.1
    have a := (full_hits.mp (mem_filter.mp b).2) j (mem_filter.mp hj).1
    exact common_free w.tf e (w.swap.faces hj ia).symm a
  rintro ⟨hx,b⟩
  refine ⟨?_,hx⟩
  by_contra no
  obtain ⟨j,hj,a,c⟩ := (w.column x hx).2 i (w.inZ ia) no
  have u : j ∈ traceOn F i Z := mem_trace.mpr ⟨a,hj⟩
  rw [w.trace ia,(w.tip hi).2] at u
  rw [← w.swap.common_eq u] at b
  exact b (mem_trace.mpr ⟨c.symm,hx⟩)

structure Panel (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (b p K g h : ℕ) (A B : Finset (Fin 23)) (r t f : ℕ) :
    Prop extends Parts F C X Y Z b p K g h A B where
  eqA : (common F C A).card = r
  eqB : (common F C B).card = t
  cols : r+t+f = 5


lemma Parts.panel (w : Parts F C X Y Z b p K g h A B) :
    ∃ r t f, Panel F C X Y Z b p K g h A B r t f := by
  obtain ⟨i,hi⟩ := w.boundary.2.2.1
  obtain ⟨j,hj⟩ := w.swap.boundary.2.2.1
  have v := (w.edge (w.faces hi (mem_filter.mp hj).1)).1
  change (traceOn F i C).card + (traceOn F j C).card ≤ 5 at v
  rw [w.common_eq hi,w.swap.common_eq hj] at v
  exact ⟨_,_,5-((common F C A).card+(common F C B).card),w,rfl,rfl,by omega⟩

lemma Panel.other (w : Panel F C X Y Z b p K g h A B r t f) :
    Panel F C X Y Z b p K g h B A t r f :=
  ⟨w.swap,w.eqB,w.eqA,by rw [add_comm t];exact w.cols⟩

lemma Panel.mirror (w : Panel F C X Y Z b p K g h A B r t f) :
    Panel F C Y X Z b p K h g A B r t f :=
  ⟨w.flip,w.eqA,w.eqB,w.cols⟩

lemma Panel.center_col (w : Panel F C X Y Z b p K g h A B r t f)
    (hi : i ∈ centers F A B) : hits F i C = r := by
  change (traceOn F i C).card = r
  rw [w.common_eq hi,w.eqA]

lemma Panel.positive_col (w : Panel F C X Y Z b p K g h A B r t f) : 1 ≤ r := by
  obtain ⟨i,hi⟩ := w.boundary.2.2.1
  exact (w.no_empty (w.inZ (mem_filter.mp hi).1)).trans_eq (w.center_col hi)

lemma Panel.tip_col (w : Panel F C X Y Z b p K g h A B r t f)
    (hi : i ∈ tips F A B) : hits F i C = r+f := by
  change (traceOn F i C).card = _
  rw [w.blocks hi,card_sdiff_of_subset (filter_subset _ _),w.eqB,w.nc]
  have := w.cols
  omega

lemma Panel.safe (w : Panel F C X Y Z b p K g h A B r t f)
    (c : x ∈ common F C A) (hj : j ∈ B) : ¬ F.Adj x j := by
  obtain ⟨i,hi⟩ := w.boundary.2.2.1
  have e := full_hits.mp (mem_filter.mp c).2 i (mem_filter.mp hi).1
  exact common_free w.tf e.symm (w.faces hi hj)

lemma Panel.full (w : Panel F C X Y Z b p K g h A B r t f)
    (n : A.card*B.card = b) : f = 0 := by
  obtain ⟨i,hi⟩ := w.boundary.2.2.1
  have v : C ⊆ common F C A ∪ common F C B := by
    intro x hx
    by_cases h : F.Adj i x
    · apply mem_union_left
      rw [← w.common_eq hi]
      exact mem_trace.mpr ⟨h,hx⟩
    obtain ⟨j,hj,e,d⟩ := (w.column x hx).2 i (w.inZ (mem_filter.mp hi).1) h
    have u : j ∈ centers F B A := by
      rw [w.swap.boundary.2.2.2 ((Nat.mul_comm _ _).trans n)]
      exact w.neighbors (mem_filter.mp hi).1 hj e
    apply mem_union_right
    rw [← w.swap.common_eq u]
    exact mem_trace.mpr ⟨d.symm,hx⟩
  have l := (card_le_card v).trans (card_union_le _ _)
  rw [w.nc,w.eqA,w.eqB] at l
  have := w.cols
  omega

lemma Panel.column_total (w : Panel F C X Y Z b p K g h A B r t f) :
    mass F A C = A.card*r+f := by
  have h : mass F (centers F A B) C = (centers F A B).card*r :=
    exact_mass fun _ hi => w.center_col hi
  by_cases e : A.card*B.card = b
  · rw [w.boundary.2.2.2 e] at h
    rw [w.full e,add_zero,h]
  have z := w.product
  obtain ⟨s,t⟩ := w.centers_size (by omega)
  have l : mass F (tips F A B) C = (tips F A B).card*(r+f) :=
    exact_mass fun _ hi => w.tip_col hi
  have g : mass F (tips F A B) C + mass F (centers F A B) C = mass F A C :=
    msplit F C (filter_subset _ _)
  rw [← g,h,l,s,one_mul,← t,Nat.add_mul,one_mul]
  omega

lemma Panel.common_total (w : Panel F C X Y Z b p K g h A B r t f) :
    mass F (common F C A) A = A.card*r ∧ mass F (common F C A) Z = A.card*r+2*r := by
  have a : mass F (common F C A) A = (common F C A).card * A.card :=
    exact_mass fun _ hx => (mem_filter.mp hx).2
  rw [w.eqA,Nat.mul_comm] at a
  refine ⟨a,?_⟩
  have z : mass F (common F C A) B = 0 := no_mass fun _ hx _ hj => w.safe hx hj
  have n : mass F (nines F Z) (common F C A) = (nines F Z).card * (common F C A).card :=
    w.isolated_mass (nine_sub F Z) (fun _ hi => w.all_iso hi) (filter_subset _ _)
  rw [w.eight_or_nine.2.2,w.eqA] at n
  have v : mass F (normal F Z) (common F C A) + mass F (nines F Z) (common F C A) =
      mass F Z (common F C A) := msplit _ _ (nine_sub F Z)
  rw [n,sym_mass F (normal F Z),← w.split,mass_join' F _ w.dis,a,z] at v
  rw [sym_mass,← v,add_zero]

lemma Panel.sums (w : Panel F C X Y Z b p K g h A B r t f) :
    g+h + A.card*r + B.card*t + 2*f + loss F Z = 24 := by
  have q := w.regular_counts
  rw [w.eight_or_nine.2.1,← w.split,mass_join F w.dis,w.column_total,w.other.column_total] at q
  omega

lemma Board.flat_four (w : Board F C X Y Z b p K g h) (hi : i ∈ nines F Z) :
    hits F i X + hits F i Y = 4 := by
  have := w.nine_full hi
  have := w.all_iso hi
  have := w.row i (nine_sub F Z hi)
  have := (mem_filter.mp hi).2
  omega

lemma Panel.axis (w : Panel F C X Y Z b p K g h A B r t f) :
    b + mass F A X + mass F B X + mass F (nines F Z) X = 16 + g := by
  have e : mass F (normal F Z) X + mass F (nines F Z) X = mass F Z X :=
    msplit _ _ (nine_sub F Z)
  rw [← w.split,mass_join F w.dis] at e
  have := w.left.width
  omega

lemma Panel.line (w : Panel F C X Y Z b p K g h A B r t f) :
    b + A.card*r + f + mass F A X + mass F A Y + loss F A = A.card*8 := by
  have v := w.whole w.inZ w.sub
  rw [w.mass_side.2,w.column_total] at v
  omega

lemma Panel.reserve (w : Panel F C X Y Z b p K g h A B r t f) :
    loss F A + loss F B = loss F Z := by
  have v : loss F (normal F Z) + loss F (nines F Z) = loss F Z :=
    sum_sdiff (nine_sub F Z)
  have l : loss F (nines F Z) = 0 := sum_eq_zero fun _ hi => by rw [(mem_filter.mp hi).2];decide
  rw [l,add_zero,← w.split] at v
  exact (sum_union w.dis).symm.trans v

lemma Panel.offset (w : Panel F C X Y Z b p K g h A B r t f) (s : U ⊆ nines F Z) :
    15 + mass F U X + 2*(U.card*r) ≤ mass F A Y + mass F B X + f + 2*r +
      mass F (nines F Z) X + mass F U Y + 5*U.card := by
  have d : Disjoint A U := disjoint_left.mpr fun _ hi hj =>
    (mem_sdiff.mp (w.sub hi)).2 (s hj)
  have j : common F C A ⊆ C := filter_subset _ _
  have v := w.marginal_add w.inZ j (s.trans (nine_sub F Z)) d
    (fun _ hi => w.all_iso (s hi))
  rw [w.mass_side.2,w.common_total.1,w.common_total.2,w.eqA,w.column_total,
    mass_zero F w.one] at v
  have := w.axis
  omega

lemma Panel.margins (w : Panel F C X Y Z b p K g h A B r t f)
    (d : i ≠ j) (pair : nines F Z = {i,j}) :
    let l := mass F A Y + mass F B X + f
    15 ≤ l + 2*r + hits F i X + hits F j X ∧
    6 + hits F i X ≤ l + hits F j X ∧
    6 + hits F j X ≤ l + hits F i X ∧
    hits F i X + hits F j X + 2*r ≤ l + 3 := by
  dsimp only
  have a := w.offset (empty_subset _)
  have iu : i ∈ nines F Z := pair.symm ▸ mem_insert_self _ _
  have ju : j ∈ nines F Z := pair.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have c := w.offset (singleton_subset_iff.mpr iu)
  have e := w.offset (singleton_subset_iff.mpr ju)
  have z := w.offset (Subset.refl (nines F Z))
  have rx : mass F (nines F Z) X = hits F i X + hits F j X := by
    rw [pair];exact sum_two _ d
  have ry : mass F (nines F Z) Y = hits F i Y + hits F j Y := by
    rw [pair];exact sum_two _ d
  rw [rx] at a c e z
  rw [ry,w.eight_or_nine.2.2] at z
  have := w.flat_four iu
  have := w.flat_four ju
  simp only [mass,sum_empty,sum_singleton,card_empty,card_singleton,zero_mul,one_mul] at a c e
  unfold mass
  unfold mass at z
  omega

lemma Panel.seven (w : Panel F C X Y Z b p K g h A B r t f) :
    7 ≤ mass F A Y + mass F B X + f := by
  obtain ⟨i,j,d,eq⟩ := card_eq_two.mp w.eight_or_nine.2.2
  have := w.margins d eq
  dsimp only at this
  omega

lemma Panel.balance (w : Panel F C X Y Z b p K g h A B r t f) :
    (mass F A Y + mass F B X + f) + (mass F A X + mass F B Y + f) + loss F Z +
    A.card*r + B.card*t + 2*b = 48 := by
  have := w.sizes
  have := w.line
  have := w.other.line
  have := w.reserve
  omega

lemma Panel.not_middle (w : Panel F C X Y Z b p K g h A B r t f)
    (hi : i ∈ nines F Z) (small : p ≤ 3) : hits F i X ≠ 2 := by
  intro e
  have v := w.area i
  rw [e] at v
  have := w.flat_four hi
  omega

lemma Panel.eight (w : Panel F C X Y Z b p K g h A B r t f) : b = 8 := by
  rcases w.eight_or_nine.1 with h|h
  · exact h
  have u := w.product
  obtain ⟨a,c⟩ : A.card = 3 ∧ B.card = 3 := by
    rcases w.sizes with ⟨a,c⟩|⟨a,c⟩|⟨a,c⟩ <;> rw [a,c] at u <;> omega
  have k := w.full (by rw [a,c,h])
  have v := w.balance
  rw [a,c,h] at v
  have := w.cols
  have small : p ≤ 3 := by have := w.fee;have := w.numbers;have := w.eight_or_nine;omega
  obtain ⟨i,j,d,eq⟩ := card_eq_two.mp w.eight_or_nine.2.2
  have iu : i ∈ nines F Z := eq.symm ▸ mem_insert_self _ _
  have ju : j ∈ nines F Z := eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have := w.not_middle iu small
  have := w.not_middle ju small
  have := w.flat_four iu
  have := w.flat_four ju
  have l := w.margins d eq
  have m := w.mirror.margins d eq
  dsimp only at l m
  omega

lemma Panel.range (w : Panel F C X Y Z b p K g h A B r t f) :
    b = 8 ∧ K = 4+p ∧ loss F Z + p ≤ 4 ∧ 2 ≤ p ∧ p ≤ 4 ∧
    1 ≤ r ∧ 1 ≤ t ∧ r+t+f = 5 ∧
    (A.card = 2 ∧ B.card = 4 ∧ f = 0 ∨ A.card = 4 ∧ B.card = 2 ∧ f = 0 ∨
      A.card = 3 ∧ B.card = 3) := by
  have := w.eight
  have := w.eight_or_nine
  have := w.fee
  have := w.numbers
  refine ⟨w.eight,by omega,by omega,w.many.1,w.four_or_less,w.positive_col,
    w.other.positive_col,w.cols,?_⟩
  rcases w.sizes with ⟨a,c⟩|⟨a,c⟩|⟨a,c⟩
  · exact Or.inl ⟨a,c,w.full (by rw [a,c,w.eight])⟩
  · exact Or.inr (Or.inl ⟨a,c,w.full (by rw [a,c,w.eight])⟩)
  exact Or.inr (Or.inr ⟨a,c⟩)

lemma Board.split_gain (w : Board F C X Y Z b p K g h) (s : S ⊆ X) (t : T ⊆ Z)
    (fr : indep F T) (avoid : ∀ i ∈ T, ∀ x ∈ S, ¬ F.Adj i x) :
    degrees F S + gain F (C ∪ Y) T ≤ g + 2 * mass F S Y := by
  let L := T.filter fun i => 0 < profit F C Y i
  have sub : L ⊆ T := filter_subset _ _
  have ge : (∑ i ∈ L, profit F C Y i) = gain F (C ∪ Y) T := by
    refine sum_subset sub ?_
    intro i hi hn
    exact Nat.eq_zero_of_not_pos fun p => hn (mem_filter.mpr ⟨hi,p⟩)
  have f (i) (hi : i ∈ L) :
      profit F C Y i + 2*hits F i (C ∪ Y) = F.degree i := by
    have e : 0 < profit F C Y i := (mem_filter.mp hi).2
    unfold profit at *
    omega
  have u := sum_congr rfl f
  rw [sum_add_distrib,ge,← mul_sum] at u
  change gain F (C ∪ Y) T + 2*mass F L (C ∪ Y) = degrees F L at u
  have v := w.lateral s (sub.trans t)
  have z : mass F L S = 0 := no_mass fun i hi => avoid i (sub hi)
  rw [mass_zero F (free_part fr sub),z] at v
  omega

lemma Board.combined (w : Board F C X Y Z b p K g h) (s : S ⊆ Z) (t : T ⊆ Z)
    (fr : indep F S) (ft : indep F T) (ac : ∀ i ∈ S, ∀ j ∈ T, F.Adj i j) :
    gain F (C ∪ Y) S + gain F (C ∪ Y) T + 2*p ≤ g + K := by
  let L := X.filter fun x => hits F x S = 0
  have l : L ⊆ X := filter_subset _ _
  have a : ∀ i ∈ S, ∀ x ∈ L, ¬ F.Adj i x := by
    intro i hi x hx e
    exact (zero_iff _ _ _).mp (mem_filter.mp hx).2 i hi e.symm
  have u : ∀ j ∈ T, ∀ x ∈ X \ L, ¬ F.Adj j x := by
    intro j hj x hx e
    obtain ⟨xi,no⟩ := mem_sdiff.mp hx
    apply no
    refine mem_filter.mpr ⟨xi,(zero_iff F x S).mpr fun i hi d => ?_⟩
    exact common_free w.tf d e.symm (ac i hi j hj)
  have := w.split_gain l s fr a
  have := w.split_gain sdiff_subset t ft u
  have v : degrees F (X \ L) + degrees F L = degrees F X := sum_sdiff l
  have := msplit F Y l
  have := w.left.deficit (Subset.refl X)
  have := w.left.big
  have := w.left.cost
  have := w.gap
  omega

abbrev regularIdle (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (X Y : Finset (Fin 23)) :=
  (idle F X Y).filter fun x => F.degree x = 8

lemma Board.price (w : Board F C X Y Z b p K g h) (i : Fin 23) :
    4 + hits F i X * (hits F i Y - 1) ≤ (idle F X Y).card + p := by
  let L := idle F X Y
  let T := traceOn F i X
  have f (x) (hx : x ∈ X) :
      1 + (if x ∈ T then hits F i Y - 1 else 0) ≤
        (if hits F x Y = 4 then 1 else 0) + miss F Y x := by
    have := hits_le F x Y
    have := w.right.big
    by_cases v : x ∈ T
    · have h := w.blank (mem_trace.mp v).1
      rw [if_pos v]
      unfold miss at *
      split <;> omega
    rw [if_neg v]
    unfold miss
    split <;> omega
  have e := sum_le_sum f
  have q : X.filter (fun x => x ∈ T) = T := by
    ext x;rw [mem_filter]
    exact ⟨And.right,fun hx => ⟨(mem_trace.mp hx).2,hx⟩⟩
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,w.left.big,
    ← sum_filter,q,sum_const,smul_eq_mul,sum_top] at e
  change 4 + hits F i X * (hits F i Y - 1) ≤ L.card + absent F X Y at e
  rw [w.missing] at e
  exact e

lemma Panel.idles (w : Panel F C X Y Z b p K g h A B r t f) (i : Fin 23) :
    hits F i X * (hits F i Y - 1) ≤ (regularIdle F X Y).card := by
  let L := idle F X Y
  let J := regularIdle F X Y
  have j : J ⊆ L := filter_subset _ _
  have v (x) (hx : x ∈ L \ J) : 1 ≤ 8 - F.degree x := by
    obtain ⟨hi,no⟩ := mem_sdiff.mp hx
    have u : F.degree x ≠ 8 := fun d => no (mem_filter.mpr ⟨hi,d⟩)
    have := w.left.link _ (mem_filter.mp hi).1
    omega
  have c : (L \ J).card * 1 ≤ loss F L := (floor_sum v).trans (sum_sub_le sdiff_subset)
  have := card_split j
  have d : loss F L + 2*p ≤ K := w.idle_loss
  have k : 4 + hits F i X * (hits F i Y - 1) ≤ L.card + p := w.price i
  have := w.range.2.1
  change _ ≤ J.card
  omega

lemma Board.ternary (w : Board F C X Y Z b p K g h) (hx : x ∈ regularIdle F X Y) :
    x ∈ X ∧ hits F x Z = 3 ∧ ∀ i ∈ traceOn F x Z, hits F i Y = 0 := by
  obtain ⟨ix,d⟩ := mem_filter.mp hx
  obtain ⟨xx,t⟩ := mem_filter.mp ix
  have := w.left.link x xx
  exact ⟨xx,by omega,(w.idle_contact ix).2⟩

lemma Board.active_size (w : Board F C X Y Z b p K g h)
    (hj : 1 ≤ hits F j Y) : hits F j X + (idle F X Y).card ≤ 4 := by
  have s : idle F X Y ⊆ X := filter_subset _ _
  have t : traceOn F j X ⊆ X \ idle F X Y := by
    intro x hx
    refine mem_sdiff.mpr ⟨(mem_trace.mp hx).2,fun h => ?_⟩
    have := w.edge (mem_trace.mp hx).1
    have := (mem_filter.mp h).2
    omega
  have v : hits F j X ≤ (X \ idle F X Y).card := card_le_card t
  have := card_split s
  have := w.left.big
  omega

abbrev rewards (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y : Finset (Fin 23)) (i : Fin 23) :=
  profit F C Y i + profit F C X i

lemma Board.floor_award (w : Board F C X Y Z b p K g h) (hi : i ∈ Z) :
    2*hits F i Z ≤ 2*hits F i C + rewards F C X Y i := by
  rw [rewards,w.value,w.rev.value]
  have := w.row i hi
  omega

lemma Board.mono_award (w : Board F C X Y Z b p K g h)
    (u : hits F i X * hits F i Y = 0) :
    8 ≤ 2*hits F i C + rewards F C X Y i + (8-F.degree i) := by
  rw [rewards,w.value,w.rev.value]
  have := Nat.mul_eq_zero.mp u
  omega

lemma Board.reward_limit (w : Board F C X Y Z b p K g h)
    (s : S ⊆ Z) (fr : indep F S) : (∑ i ∈ S, rewards F C X Y i) ≤ g+h := by
  unfold rewards
  rw [sum_add_distrib]
  exact Nat.add_le_add (w.left.pack _ s fr) (w.right.pack _ s fr)

lemma Panel.joint (w : Panel F C X Y Z b p K g h A B r t f) :
    (∑ i ∈ A, rewards F C X Y i) + (∑ i ∈ centers F B A, rewards F C X Y i) + 4*p ≤
      g+h+2*K := by
  have v : centers F B A ⊆ B := filter_subset _ _
  have s := v.trans w.swap.inZ
  have a : ∀ i ∈ A, ∀ j ∈ centers F B A, F.Adj i j := fun _ hi _ hj =>
    (w.swap.faces hj hi).symm
  have u := w.combined w.inZ s w.one (free_part w.two v) a
  have d := w.rev.combined w.inZ s w.one (free_part w.two v) a
  unfold rewards
  rw [sum_add_distrib,sum_add_distrib]
  unfold gain at u d
  unfold profit
  omega

lemma Panel.star_limit (w : Panel F C X Y Z b p K g h A B r t f)
    (hj : j ∈ centers F B A) :
    4*(hits F j X*hits F j Y) + (∑ i ∈ A, rewards F C X Y i) ≤ 2*K := by
  have s : A ⊆ traceOn F j Z :=
    fun _ hi => mem_trace.mpr ⟨w.swap.faces hj hi,w.inZ hi⟩
  have u := sum_sub_le (f := profit F C Y) s
  have v := sum_sub_le (f := profit F C X) s
  have n := w.toBoard.neighbors j
  unfold nearSum at n
  unfold rewards
  rw [sum_add_distrib]
  omega

structure Slender (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (b p K g h : ℕ) (A B : Finset (Fin 23)) (t f : ℕ) :
    Prop extends Panel F C X Y Z b p K g h A B 1 t f where
  ac : A.card = 3
  bc : B.card = 3

lemma Slender.turn (w : Slender F C X Y Z b p K g h A B t f) :
    Slender F C Y X Z b p K h g A B t f := ⟨w.mirror,w.ac,w.bc⟩

lemma Slender.config (w : Slender F C X Y Z b p K g h A B t f) :
    (centers F A B).card = 2 ∧ (centers F B A).card = 2 ∧ (tips F A B).card = 1 ∧
    g+h+t+loss F Z = 13 := by
  have u := w.centers_size (by rw [w.eight,w.ac,w.bc];omega)
  have v := w.swap.centers_size (by rw [w.eight,w.ac,w.bc];omega)
  have a := w.sums
  rw [w.ac,w.bc] at a
  have := w.cols
  have := w.ac
  have := w.bc
  omega

lemma Slender.at_center (w : Slender F C X Y Z b p K g h A B t f)
    (hi : i ∈ centers F A B) :
    4 ≤ rewards F C X Y i ∧ hits F i X+hits F i Y+4 = F.degree i ∧
    (p = 2 → 5 ≤ rewards F C X Y i + (8-F.degree i)) := by
  have iz := w.inZ (mem_filter.mp hi).1
  have l := w.central hi
  have a := w.center_col hi
  have := w.bc
  have := w.floor_award iz
  have := w.row i iz
  refine ⟨by omega,by omega,fun z => ?_⟩
  by_cases q : hits F i X * hits F i Y = 0
  · have := w.mono_award q;omega
  have h := mt Nat.mul_eq_zero.mpr q
  have key := w.mixed_rectangle iz (by omega) (by omega)
  have := w.area i
  omega

lemma Slender.tip_value (w : Slender F C X Y Z b p K g h A B t f)
    (hi : i ∈ tips F A B) :
    2*t ≤ 6 + rewards F C X Y i ∧
    (t = 3 → p ≤ 3 → 2 ≤ rewards F C X Y i + (8-F.degree i)) := by
  have iz := w.inZ (mem_sdiff.mp hi).1
  have l := (w.tip hi).1
  have := w.bc
  have := w.tip_col hi
  have := w.cols
  have := w.floor_award iz
  refine ⟨by omega,fun z e => ?_⟩
  have n : hits F i X ≤ 1 ∨ hits F i Y ≤ 1 := by
    by_contra! no
    have d := Nat.mul_le_mul no.1 no.2
    have := w.area i
    omega
  rw [rewards,w.value,w.rev.value]
  omega

lemma Slender.minimum (w : Slender F C X Y Z b p K g h A B t f) :
    8 ≤ (∑ i ∈ A, rewards F C X Y i) ∧ t ≤ 3 := by
  have s : centers F A B ⊆ A := filter_subset _ _
  have u := floor_sum fun i hi => (w.at_center (i := i) hi).1
  rw [w.config.1] at u
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (tips F A B).card by rw [w.config.2.2.1];omega)
  have a : rewards F C X Y j ≤ ∑ i ∈ tips F A B, rewards F C X Y i :=
    term_le_sum (f := rewards F C X Y) hj
  have b : (∑ i ∈ tips F A B, rewards F C X Y i) +
      (∑ i ∈ centers F A B, rewards F C X Y i) = ∑ i ∈ A, rewards F C X Y i := sum_sdiff s
  have := (w.tip_value hj).1
  have := w.config.2.2.2
  have := w.reward_limit w.inZ w.one
  omega

lemma Slender.improved (w : Slender F C X Y Z b p K g h A B t f)
    (e : t = 3) (q : p ≤ 3) :
    10 + (if p = 2 then 2 else 0) ≤ (∑ i ∈ A, rewards F C X Y i) + loss F A := by
  let d := fun i => rewards F C X Y i + (8-F.degree i)
  have a : ∀ i ∈ centers F A B, 4 + (if p = 2 then 1 else 0) ≤ d i := by
    intro i hi
    have := w.at_center hi
    unfold d
    split <;> omega
  have v := floor_sum a
  have u : (tips F A B).card * 2 ≤ ∑ i ∈ tips F A B, d i :=
    floor_sum fun _ hi => (w.tip_value hi).2 e q
  have h : (∑ i ∈ tips F A B, d i) + (∑ i ∈ centers F A B, d i) = ∑ i ∈ A, d i :=
    sum_sdiff (filter_subset _ _)
  have z : (∑ i ∈ A, d i) = (∑ i ∈ A, rewards F C X Y i) + loss F A :=
    sum_add_distrib
  rw [w.config.1] at v
  rw [w.config.2.2.1] at u
  split_ifs at * <;> omega

lemma Slender.mixed (w : Slender F C X Y Z b p K g h A B t f) :
    ∃ j ∈ centers F B A, 1 ≤ hits F j X*hits F j Y := by
  by_contra! no
  have a (i) (hi : i ∈ centers F B A) :
      8 ≤ 2*t + rewards F C X Y i + (8-F.degree i) := by
    rw [← w.other.center_col hi]
    exact w.mono_award (by have := no i hi;omega)
  have v := floor_sum a
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,w.config.2.1] at v
  change _ ≤ _ + loss F (centers F B A) at v
  have l : loss F (centers F B A) ≤ loss F B :=
    sum_sub_le (f := fun i => 8-F.degree i) (filter_subset _ _)
  have := w.range.2.1
  have := w.many.1
  have := w.config.2.2.2
  have := w.minimum
  have := w.reserve
  have := w.joint
  have s := w.improved (by omega) (by omega)
  split at s <;> omega

lemma Board.degree_part (w : Board F C X Y Z b p K g h) (s : S ⊆ normal F Z)
    (hi : i ∈ S) : F.degree i ≤ 8 ∧ 8 ≤ F.degree i + loss F S := by
  have v : 8-F.degree i ≤ loss F S := term_le_sum (f := fun i => 8-F.degree i) hi
  exact ⟨w.d_ord (s hi),by omega⟩

lemma Board.member_deg (w : Board F C X Y Z b p K g h) (hi : i ∈ normal F Z) :
    F.degree i ≤ 8 ∧ 8 ≤ F.degree i + loss F Z := by
  have v : 8-F.degree i ≤ loss F Z :=
    term_le_sum (f := fun i => 8-F.degree i) (normal_sub F Z hi)
  exact ⟨w.d_ord hi,by omega⟩

lemma Slender.forced (w : Slender F C X Y Z b p K g h A B t f)
    (hj : j ∈ centers F B A) (m : 1 ≤ hits F j X*hits F j Y)
    (hi : i ∈ centers F A B) :
    hits F i X ≤ 3 ∧ hits F i Y ≤ 3 ∧
    (p ≤ 3 → F.degree i ≤ 7) ∧ (F.degree i = 8 → hits F i X*hits F i Y = 3) := by
  have v := w.edge (w.swap.faces hj (mem_filter.mp hi).1)
  have := (w.at_center hi).2.1
  have pair := mt Nat.mul_eq_zero.mpr (show hits F j X * hits F j Y ≠ 0 by omega)
  have := w.four_or_less
  have t : F.degree i = 8 → 3 ≤ hits F i X * hits F i Y := by
    intro q
    apply w.mixed_rectangle (w.inZ (mem_filter.mp hi).1) <;> omega
  have := w.d_ord (w.sub (mem_filter.mp hi).1)
  omega

lemma Slender.perfect (w : Slender F C X Y Z b p K g h A B t f)
    (hj : j ∈ centers F B A) (m : 1 ≤ hits F j X*hits F j Y) :
    p = 4 ∧ loss F Z = 0 ∧ t = 3 ∧ f = 1 ∧ hits F j X = 1 ∧ hits F j Y = 1 := by
  have l := w.range.2.2.1
  have k := w.range.2.1
  have u := w.many.1
  have p4 : p = 4 := by
    by_contra v
    have a (i) (hi : i ∈ centers F A B) : 1 ≤ 8 - F.degree i := by
      have := (w.forced hj m hi).2.2.1 (by omega)
      omega
    have z := (floor_sum a).trans (sum_sub_le
      ((show centers F A B ⊆ A from filter_subset _ _).trans w.inZ))
    rw [w.config.1] at z
    change 2*1 ≤ loss F Z at z
    have pay (i) (hi : i ∈ centers F A B) : 5 ≤ rewards F C X Y i := by
      have v : 8-F.degree i ≤ 1 :=
        (sum_eq_at_min a (by
          rw [w.config.1]
          have sub := (show centers F A B ⊆ A from filter_subset _ _).trans w.inZ
          exact (sum_sub_le (f := fun i => 8-F.degree i) sub).trans
            (show loss F Z ≤ 2*1 by omega)) hi).le
      have := w.forced hj m hi
      have := w.at_center hi
      have := w.edge (w.swap.faces hj (mem_filter.mp hi).1)
      have := w.mixed_iff (i := i) (by omega)
      have q : hits F i X * hits F i Y = 0 := Nat.mul_eq_zero.mpr (by omega)
      have := w.mono_award q
      have := w.center_col hi
      omega
    have e := (floor_sum pay).trans (sum_sub_le
      (show centers F A B ⊆ A from filter_subset _ _))
    rw [w.config.1] at e
    have := w.star_limit hj
    omega
  obtain ⟨i,hi⟩ := w.boundary.2.2.1
  have q := (w.forced hj m hi).2.2.2 (by
    have := w.member_deg (w.sub (mem_filter.mp hi).1)
    omega)
  have := w.edge (w.swap.faces hj (mem_filter.mp hi).1)
  have := w.mixed_iff (i := j) (by omega)
  have := mt Nat.mul_eq_zero.mpr (show hits F j X * hits F j Y ≠ 0 by omega)
  have := w.member_deg (w.swap.sub (mem_filter.mp hj).1)
  have := w.swap.central hj
  have := w.ac
  have := w.other.center_col hj
  have := w.row j (w.swap.inZ (mem_filter.mp hj).1)
  have := w.cols
  omega

lemma Slender.full_width (w : Slender F C X Y Z b p K g h A B t f)
    (hj : j ∈ centers F B A) (m : 1 ≤ hits F j X*hits F j Y)
    (hi : i ∈ A) :
    (hits F i X = 1 ∧ hits F i Y = 3) ∨ (hits F i X = 3 ∧ hits F i Y = 1) := by
  obtain ⟨p4,none,t3,f1,x,y⟩ := w.perfect hj m
  have v := w.edge (w.swap.faces hj hi)
  have := w.member_deg (w.sub hi)
  have := w.row i (w.inZ hi)
  have := w.bc
  have l : hits F i X * hits F i Y ≤ 3 := by rw [x,y] at v;omega
  have a : hits F i C + hits F i Z = 4 := by
    by_cases q : i ∈ centers F A B
    · have := w.center_col q
      have := w.central q
      omega
    have u : i ∈ tips F A B := mem_sdiff.mpr ⟨hi,q⟩
    have := w.tip_col u
    have := w.tip u
    omega
  have no : hits F i X ≠ 2 := by intro e;rw [e] at l;omega
  omega

lemma Slender.one_way (w : Slender F C X Y Z b p K g h A B t f)
    (hj : j ∈ centers F B A) (m : 1 ≤ hits F j X*hits F j Y)
    (x : hits F i X = 1) (y : hits F i Y = 3) : False := by
  obtain ⟨p4,none,t3,f1,_,_⟩ := w.perfect hj m
  have a := w.price i
  rw [x,y] at a
  have v (k) (hk : k ∈ A) :
      6 ≤ profit F C X k + 2 * hits F k C := by
    have q := w.full_width hj m hk
    have r := w.active_size (j := k) (by omega)
    have := w.member_deg (w.sub hk)
    rw [w.rev.value]
    omega
  have c := floor_sum v
  rw [sum_add_distrib,← mul_sum,w.ac] at c
  change _ ≤ gain F (C ∪ X) A + 2 * mass F A C at c
  rw [w.column_total,w.ac] at c
  have := w.right.pack _ w.inZ w.one
  have := w.right.base
  have := w.range.2.1
  omega

lemma Slender.impossible (w : Slender F C X Y Z b p K g h A B t f) : False := by
  obtain ⟨j,hj,m⟩ := w.mixed
  obtain ⟨i,hi⟩ := w.boundary.2.2.1
  rcases w.full_width hj m (mem_filter.mp hi).1 with c|c
  · exact w.one_way hj m c.1 c.2
  exact w.turn.one_way hj (by rw [Nat.mul_comm];exact m) c.2 c.1

lemma Panel.three_bound (w : Panel F C X Y Z b p K g h A B r t f)
    (a : A.card = 3) (c : B.card = 3) : 2 ≤ r := by
  by_contra! no
  have e : r = 1 := by have := w.positive_col;omega
  subst r
  exact Slender.impossible (show Slender F C X Y Z b p K g h A B t f from ⟨w,a,c⟩)

lemma Board.pick (w : Board F C X Y Z b p K g h) (s : S ⊆ normal F Z)
    (n : loss F Z < S.card) : ∃ i ∈ S, F.degree i = 8 := by
  by_contra! no
  have v (i) (hi : i ∈ S) : 1 ≤ 8 - F.degree i := by
    have := no i hi
    have := w.d_ord (s hi)
    omega
  have d : S.card*1 ≤ loss F Z :=
    (floor_sum v).trans (sum_sub_le (s.trans (normal_sub F Z)))
  omega

lemma Panel.min_load (w : Panel F C X Y Z b p K g h A B r t f) :
    22 ≤ (mass F A Y + mass F B X + f) + (mass F A X + mass F B Y + f) + 4*r := by
  obtain ⟨i,j,d,eq⟩ := card_eq_two.mp w.eight_or_nine.2.2
  have u := (w.margins d eq).1
  have v := (w.mirror.margins d eq).1
  have := w.flat_four (i := i) (eq.symm ▸ mem_insert_self _ _)
  have := w.flat_four (i := j) (eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  omega

lemma Panel.min_col (w : Panel F C X Y Z b p K g h A B r t f) : 2 ≤ r := by
  have v := w.balance
  rw [w.eight] at v
  have := w.cols
  rcases w.range.2.2.2.2.2.2.2.2 with ⟨a,c,k⟩|⟨a,c,k⟩|⟨a,c⟩
  · rw [a,c] at v
    have := w.min_load
    omega
  · have s : 2 < (centers F A B).card := by have := w.boundary.2.1;omega
    have := w.range.2.2.1
    have := w.many.1
    obtain ⟨i,hi,h8⟩ := w.pick ((show centers F A B ⊆ A from filter_subset _ _).trans w.sub)
      (by omega)
    have := w.row i (w.inZ (mem_filter.mp hi).1)
    have := w.central hi
    have := w.center_col hi
    omega
  exact w.three_bound a c

lemma Panel.shape (w : Panel F C X Y Z b p K g h A B r t f) :
    2 ≤ r ∧ 2 ≤ t ∧ r+t+f = 5 ∧ f ≤ 1 ∧
    ((A.card = 2 ∧ B.card = 4 ∧ f = 0) ∨ (A.card = 4 ∧ B.card = 2 ∧ f = 0) ∨
      (A.card = 3 ∧ B.card = 3)) := by
  have := w.min_col
  have := w.other.min_col
  have := w.cols
  exact ⟨w.min_col,w.other.min_col,w.cols,by omega,w.range.2.2.2.2.2.2.2.2⟩

lemma Panel.core_size (w : Panel F C X Y Z b p K g h A B r t f) :
    (tips F A B).card + 2 = A.card ∧ (centers F A B).card = 2 ∨
    A.card = 4 ∧ centers F A B = A ∨ A.card = 2 ∧ centers F A B = A := by
  rcases w.sizes with ⟨a,c⟩|⟨a,c⟩|⟨a,c⟩
  · exact Or.inr (Or.inr ⟨a,w.boundary.2.2.2 (by rw [a,c,w.eight])⟩)
  · exact Or.inr (Or.inl ⟨a,w.boundary.2.2.2 (by rw [a,c,w.eight])⟩)
  have := w.centers_size (by rw [a,c,w.eight];omega)
  exact Or.inl ⟨by omega,by omega⟩

lemma Panel.small_complement (w : Panel F C X Y Z b p K g h A B r t f)
    (sm : A.card ≠ 3) : centers F A B = A := by
  apply w.boundary.2.2.2
  rcases w.sizes with ⟨a,c⟩|⟨a,c⟩|⟨a,c⟩ <;> rw [a,c,w.eight]
  omega

lemma Panel.width (w : Panel F C X Y Z b p K g h A B r t f) (hi : i ∈ A) :
    let a := 8-B.card-r
    a ≤ hits F i X+hits F i Y+(8-F.degree i) ∧
    hits F i X+hits F i Y+(8-F.degree i) ≤ a + 1 - f ∧
    ((i ∈ centers F A B ∨ A.card ≠ 3 ∨ f = 1) →
      hits F i X+hits F i Y+(8-F.degree i) = a) := by
  have n := w.shape
  have := w.row i (w.inZ hi)
  have := w.d_ord (w.sub hi)
  by_cases u : i ∈ centers F A B
  · have := w.central u
    have := w.center_col u
    dsimp only
    omega
  have e : A.card = 3 := by
    by_contra v
    exact u ((w.small_complement v).symm ▸ hi)
  have h : i ∈ tips F A B := mem_sdiff.mpr ⟨hi,u⟩
  have := (w.tip h).1
  have := w.tip_col h
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  rintro (hc|hc|hc)
  · exact (u hc).elim
  · exact (hc e).elim
  · omega

lemma Panel.width_sum (w : Panel F C X Y Z b p K g h A B r t f) :
    (mass F A Y + mass F B X + f) + (mass F A X + mass F B Y + f) +
      loss F Z ≤ 18 + 2*f ∧
    (A.card = 3 →
      (mass F A Y + mass F B X + f) + (mass F A X + mass F B Y + f) +
        loss F Z = 17 + 3*f) := by
  have v := w.balance
  rw [w.eight] at v
  have := w.shape
  rcases w.sizes with ⟨a,c⟩|⟨a,c⟩|⟨a,c⟩ <;> rw [a,c] at v <;> omega

lemma Panel.difference (w : Panel F C X Y Z b p K g h A B r t f)
    (hi : i ∈ nines F Z) (hj : j ∈ nines F Z) (d : i ≠ j) :
    6 + hits F i X ≤ mass F A Y + mass F B X + f + hits F j X := by
  have eq : nines F Z = {i,j} := by
    have s := insert_subset hi (singleton_subset_iff.mpr hj)
    exact (eq_of_subset_of_card_le s (by
      rw [w.eight_or_nine.2.2,card_insert_of_notMem (by simpa using d),card_singleton])).symm
  exact (w.margins d eq).2.1

/- A mixed degree-nine vertex supplies two regular columns on one
   side. Their ordinary neighbors form independent sets of size two or three. -/
structure Slant (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (b p K g h : ℕ) (A B : Finset (Fin 23))
    (r t f : ℕ) (i j : Fin 23) : Prop
    extends Panel F C X Y Z b p K g h A B r t f where
  diff : i ≠ j
  both : nines F Z = {i,j}
  narrow : 1 ≤ hits F i X ∧ hits F i X ≤ 2
  direction : hits F j Y = 0 → hits F i X = 1

lemma Slant.change (w : Slant F C X Y Z b p K g h A B r t f i j) :
    Slant F C X Y Z b p K g h B A t r f i j :=
  ⟨w.other,w.diff,w.both,w.narrow,w.direction⟩

lemma Slant.high_pair (w : Slant F C X Y Z b p K g h A B r t f i j) :
    i ∈ nines F Z ∧ j ∈ nines F Z := by
  rw [w.both]
  exact ⟨mem_insert_self _ _,mem_insert_of_mem (mem_singleton_self _)⟩

lemma Slant.plenty (w : Slant F C X Y Z b p K g h A B r t f i j) :
    3 ≤ p ∧ loss F Z ≤ 1 ∧ 2 ≤ (regularIdle F X Y).card ∧ 2 ≤ hits F i Y := by
  have a := w.flat_four w.high_pair.1
  have k := w.narrow
  have := w.mixed_rectangle (nine_sub F Z w.high_pair.1) k.1 (by omega) a.ge
  have := w.area i
  have := w.range.2.2.1
  have d := w.idles i
  rcases (show hits F i X = 1 ∨ hits F i X = 2 by omega) with v|v <;> rw [v] at d <;> omega

lemma Slant.contacts (w : Slant F C X Y Z b p K g h A B r t f i j)
    (hx : x ∈ regularIdle F X Y) :
    hits F x (normal F Z) = 3 ∧ 0 < hits F j Y ∨
    hits F x (normal F Z) = 2 ∧ hits F j Y = 0 := by
  obtain ⟨xx,n,avoid⟩ := w.ternary hx
  have no : ¬ F.Adj x i := by
    intro e
    have := avoid _ (mem_trace.mpr ⟨e,nine_sub F Z w.high_pair.1⟩)
    have := w.plenty
    omega
  have yes : F.Adj x j ↔ hits F j Y = 0 := by
    refine ⟨fun h => avoid _ (mem_trace.mpr ⟨h,nine_sub F Z w.high_pair.2⟩),fun h => ?_⟩
    have v := w.flat_four w.high_pair.2
    exact (full_hits.mp (show hits F j X = X.card by rw [w.left.big];omega) x xx).symm
  have t : hits F x (nines F Z) + hits F x (normal F Z) = hits F x Z :=
    intersect_add _ _ (nine_sub F Z)
  by_cases v : F.Adj x j
  · have eq : traceOn F x (nines F Z) = {j} := by
      ext k
      rw [mem_trace,w.both,mem_insert,mem_singleton]
      exact ⟨fun h => h.2.resolve_left (fun e => no (e ▸ h.1)),
        fun e => ⟨e.symm ▸ v,Or.inr e⟩⟩
    have z : hits F x (nines F Z) = 1 := (congrArg card eq).trans (card_singleton _)
    exact Or.inr ⟨by omega,yes.mp v⟩
  have z : hits F x (nines F Z) = 0 := by
    rw [w.both,zero_iff]
    intro k hk
    rcases mem_insert.mp hk with a|a
    · exact a.symm ▸ no
    exact (mem_singleton.mp a).symm ▸ v
  exact Or.inl ⟨by omega,Nat.pos_of_ne_zero (mt yes.mpr v)⟩

lemma Slant.columns (w : Slant F C X Y Z b p K g h A B r t f i j)
    (hx : x ∈ regularIdle F X Y) :
    let I := traceOn F x (normal F Z)
    (I.card = 2 ∨ I.card = 3) ∧
    13 ≤ mass F A Y + mass F B X + f + 2*I.card ∧
    (I.card = 2 → (A.card = 3 → f = 1) ∧ hits F i X = 1 ∧ hits F j X = 4) := by
  dsimp only
  change (hits F x (normal F Z) = 2 ∨ hits F x (normal F Z) = 3) ∧
    13 ≤ mass F A Y + mass F B X + f + 2*hits F x (normal F Z) ∧
    (hits F x (normal F Z) = 2 → (A.card = 3 → f = 1) ∧ hits F i X = 1 ∧ hits F j X = 4)
  have := w.seven
  rcases w.contacts hx with v|v
  · omega
  obtain ⟨u,n⟩ := w.high_pair
  have := w.direction v.2
  have := w.flat_four u
  have := w.flat_four n
  have := w.difference n u w.diff.symm
  have := w.mirror.difference u n w.diff
  have := w.width_sum
  have := w.shape.2.2.2.1
  omega

lemma Slant.dry (w : Slant F C X Y Z b p K g h A B r t f i j)
    (hx : x ∈ regularIdle F X Y) {k : Fin 23} (hk : k ∈ traceOn F x (normal F Z)) :
    hits F k Y = 0 ∧ 1 ≤ hits F k X := by
  obtain ⟨u,_,d⟩ := w.ternary hx
  obtain ⟨e,r⟩ := mem_trace.mp hk
  exact ⟨d k (mem_trace.mpr ⟨e,normal_sub F Z r⟩),hit_pos e.symm u⟩

lemma Slant.side_total (w : Slant F C X Y Z b p K g h A B r t f i j)
    (hx : x ∈ regularIdle F X Y) (s : traceOn F x (normal F Z) ⊆ A) :
    let I := traceOn F x (normal F Z)
    mass F A Y ≤ (A.card-I.card)*(8-B.card-r) := by
  let I := traceOn F x (normal F Z)
  have v : mass F I Y = 0 := sum_eq_zero fun _ h => (w.dry hx h).1
  have e : mass F (A \ I) Y + mass F I Y = mass F A Y := msplit F Y s
  rw [v,add_zero] at e
  have c := w.columns hx
  dsimp only at c
  have cap (k) (hk : k ∈ A \ I) : hits F k Y ≤ 8-B.card-r := by
    have d := w.width (mem_sdiff.mp hk).1
    dsimp only at d
    have t : I.card < A.card := card_lt_card ⟨s,fun v => (mem_sdiff.mp hk).2 (v (mem_sdiff.mp hk).1)⟩
    have h : A.card ≠ 3 ∨ f = 1 := by unfold I at t;omega
    have := d.2.2 (Or.inr h)
    omega
  have g : mass F (A \ I) Y ≤ (A \ I).card*(8-B.card-r) := cap_sum cap
  rw [card_sdiff_of_subset s,e] at g
  exact g

lemma Slant.center_count (w : Slant F C X Y Z b p K g h A B r t f i j)
    (hx : x ∈ regularIdle F X Y) (s : traceOn F x (normal F Z) ⊆ A) :
    2 ≤ (traceOn F x (normal F Z) ∩ centers F A B).card + f := by
  let L := traceOn F x (normal F Z)
  have c := w.columns hx
  dsimp only at c
  by_cases a : A.card = 3
  · have u : L \ (L ∩ centers F A B) ⊆ tips F A B := fun _ h =>
      mem_sdiff.mpr ⟨s (mem_sdiff.mp h).1,fun v =>
        (mem_sdiff.mp h).2 (mem_inter.mpr ⟨(mem_sdiff.mp h).1,v⟩)⟩
    have d := (card_le_card u).trans w.boundary.1
    have t : (L \ (L ∩ centers F A B)).card + (L ∩ centers F A B).card = L.card :=
      card_split inter_subset_left
    unfold L at d t
    omega
  rw [w.small_complement a,inter_eq_left.mpr s]
  omega

lemma Slant.opposite (w : Slant F C X Y Z b p K g h A B r t f i j)
    (hx : x ∈ regularIdle F X Y) (s : traceOn F x (normal F Z) ⊆ A) :
    let a := 8-B.card-r
    mass F B X + B.card*a ≤ B.card*4 + f := by
  let I := traceOn F x (normal F Z)
  let J := I ∩ centers F A B
  let a := 8-B.card-r
  have v := w.columns hx
  dsimp only at v
  have l := w.plenty.2.1
  obtain ⟨z,hz,d⟩ := w.pick (show I ⊆ normal F Z from inter_subset_right)
    (by unfold I;omega)
  have h : a ≤ hits F z X := by
    have u := (w.width (s hz)).1
    have := (w.dry hx hz).1
    unfold a
    omega
  have g (y) (hy : y ∈ centers F B A) : hits F y X+a ≤ 4 := by
    have := w.edge (w.swap.faces hy (s hz))
    omega
  have cc : 2 ≤ J.card + f := w.center_count hx s
  have n := w.shape.2.2.2.1
  have yb : ∃ k ∈ J, a ≤ hits F k X + f := by
    have jj : J ⊆ normal F Z := inter_subset_left.trans (show I ⊆ normal F Z from inter_subset_right)
    by_cases q : f = 0
    · obtain ⟨k,hk,d⟩ := w.pick jj (by omega)
      have ki := (mem_inter.mp hk).1
      have := (w.width (s ki)).1
      have := (w.dry hx ki).1
      exact ⟨k,hk,by unfold a;omega⟩
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < J.card by omega)
    have ki := (mem_inter.mp hk).1
    have := (w.width (s ki)).1
    have := (w.dry hx ki).1
    have := w.member_deg (jj hk)
    exact ⟨k,hk,by unfold a;omega⟩
  obtain ⟨k,hk,m⟩ := yb
  have u (y) (hy : y ∈ tips F B A) : hits F y X+a ≤ 4+f := by
    have := w.edge (w.faces (mem_inter.mp hk).2 (mem_sdiff.mp hy).1)
    omega
  have cg := cap_sum g
  have cu := cap_sum u
  rw [sum_add_distrib,sum_const,smul_eq_mul] at cg cu
  rw [Nat.mul_add] at cu
  have cap : (tips F B A).card*f ≤ f :=
    (Nat.mul_le_mul_right f w.swap.boundary.1).trans_eq (Nat.one_mul f)
  have r : (tips F B A).card + (centers F B A).card = B.card := card_split (filter_subset _ _)
  have m1 := congrArg (· * a) r
  rw [Nat.add_mul] at m1
  have m2 : (∑ y ∈ tips F B A, hits F y X) +
      (∑ y ∈ centers F B A, hits F y X) = mass F B X := sum_sdiff (filter_subset _ _)
  change mass F B X + B.card*a ≤ _
  omega

lemma Slant.contained (w : Slant F C X Y Z b p K g h A B r t f i j)
    (hx : x ∈ regularIdle F X Y) (s : traceOn F x (normal F Z) ⊆ A) :
    A.card = 2 ∧ r = 3 ∧ traceOn F x (normal F Z) = A := by
  let I := traceOn F x (normal F Z)
  let a := 8-B.card-r
  let u := B.card - (A.card-I.card)
  have := w.shape
  have v := w.columns hx
  have n : I.card ≤ A.card := card_le_card s
  change (I.card = 2 ∨ I.card = 3) ∧ 13 ≤ mass F A Y + mass F B X + f + 2*I.card ∧ _ at v
  have h : mass F A Y ≤ (A.card-I.card)*a := w.side_total hx s
  have g : mass F B X + B.card*a ≤ B.card*4+f := w.opposite hx s
  have z : A.card-I.card + u = B.card := by unfold u;omega
  have b := congrArg (· * a) z
  rw [Nat.add_mul] at b
  have q : u*a < 2*u + 2*f := by omega
  have small : a < 2 + f := by
    by_contra! no
    have d := Nat.mul_le_mul_left u no
    rw [Nat.mul_add] at d
    have e : 2*f ≤ u*f := by
      by_cases c : f = 0
      · rw [c];simp
      exact Nat.mul_le_mul_right f (by omega)
    omega
  unfold a at small
  exact ⟨by omega,by omega,eq_of_subset_of_card_le s (show A.card ≤ I.card by omega)⟩

lemma Parts.blocked (w : Parts F C X Y Z b p K g h A B)
    (s : S ⊆ normal F Z) (fr : indep F S) (na : ¬ S ⊆ A) :
    S ⊆ B ∪ tips F A B := by
  intro i hi
  have v := s hi
  rw [← w.split,mem_union] at v
  rcases v with a|c
  · refine mem_union_right _ (mem_sdiff.mpr ⟨a,fun e => na ?_⟩)
    intro j hj
    have z := s hj
    rw [← w.split,mem_union] at z
    exact z.resolve_right fun b => fr i hi j hj (w.faces e b)
  exact mem_union_left _ c

lemma Slant.locate (w : Slant F C X Y Z b p K g h A B r t f i j)
    (hx : x ∈ regularIdle F X Y)
    (na : ¬ traceOn F x (normal F Z) ⊆ A) (nb : ¬ traceOn F x (normal F Z) ⊆ B) :
    A.card = 3 ∧ B.card = 3 ∧ f = 1 ∧ r = 2 ∧ t = 2 ∧ hits F i X = 1 ∧ hits F j X = 4 ∧
    traceOn F x (normal F Z) = tips F A B ∪ tips F B A := by
  let I := traceOn F x (normal F Z)
  have s : I ⊆ normal F Z := inter_subset_right
  have u := w.blocked s (trace_ind w.tf x _) na
  have v := w.swap.blocked s (trace_ind w.tf x _) nb
  have c : I ⊆ tips F A B ∪ tips F B A := by
    intro k hk
    rcases mem_union.mp (u hk) with l|l
    · exact mem_union_right _ ((mem_union.mp (v hk)).resolve_left fun a =>
        disjoint_left.mp w.dis a l)
    exact mem_union_left _ l
  have a : A.card = 3 := by
    by_contra no
    apply nb
    intro k hk
    exact (mem_union.mp (u hk)).resolve_right fun q =>
      (mem_sdiff.mp q).2 ((w.small_complement no).symm ▸ (mem_sdiff.mp q).1)
  have d := w.columns hx
  change (I.card = 2 ∨ I.card = 3) ∧ _ ∧ (I.card = 2 → _) at d
  have := w.shape
  have e := (card_union_le (tips F A B) (tips F B A)).trans
    (Nat.add_le_add w.boundary.1 w.swap.boundary.1)
  have l := card_le_card c
  obtain ⟨k,ix,jx⟩ := d.2.2 (by omega)
  exact ⟨a,by omega,k a,by omega,by omega,ix,jx,eq_of_subset_of_card_le c
    (show (tips F A B ∪ tips F B A).card ≤ I.card by omega)⟩

structure Square (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C X Y Z : Finset (Fin 23)) (b p K g h : ℕ) (A B : Finset (Fin 23)) :
    Prop extends Panel F C X Y Z b p K g h A B 2 2 1 where
  ac : A.card = 3
  bc : B.card = 3

lemma Square.symm (w : Square F C X Y Z b p K g h A B) :
    Square F C X Y Z b p K g h B A := ⟨w.other,w.bc,w.ac⟩

lemma Square.transpose (w : Square F C X Y Z b p K g h A B) :
    Square F C Y X Z b p K h g A B := ⟨w.mirror,w.ac,w.bc⟩

lemma Square.size (w : Square F C X Y Z b p K g h A B) :
    (tips F A B).card = 1 ∧ (centers F A B).card = 2 ∧ g+h+loss F Z = 10 ∧ K = 4+p := by
  have v := w.centers_size (by rw [w.eight,w.ac,w.bc];omega)
  have s := w.sums
  rw [w.ac,w.bc] at s
  have := w.ac
  have := w.range.2.1
  omega

lemma Square.wide (w : Square F C X Y Z b p K g h A B) (hi : i ∈ A) :
    hits F i X+hits F i Y+(8-F.degree i) = 3 := by
  have t := (w.width hi).2.2 (Or.inr (Or.inr rfl))
  rw [w.bc] at t
  exact t

lemma Square.earn (w : Square F C X Y Z b p K g h A B) :
    8 ≤ gain F (C ∪ X) (centers F A B) + loss F A + 2 * mass F (centers F A B) X := by
  have z (i) (hi : i ∈ centers F A B) :
      4 ≤ profit F C X i + (8-F.degree i) + 2*hits F i X := by
    rw [w.rev.value,w.center_col hi]
    omega
  have s := floor_sum z
  rw [w.size.2.1,sum_add_distrib,sum_add_distrib,← mul_sum] at s
  change _ ≤ gain F (C ∪ X) (centers F A B) + loss F (centers F A B) + 2 * mass F (centers F A B) X at s
  have d : loss F (centers F A B) ≤ loss F A :=
    sum_sub_le (f := fun i => 8-F.degree i) (filter_subset _ _)
  omega

lemma Square.upper (w : Square F C X Y Z b p K g h A B) :
    gain F (C ∪ X) (centers F A B) + gain F (C ∪ X) (centers F B A) + 2*p ≤ h+K := by
  have s : centers F A B ⊆ A := filter_subset _ _
  have t : centers F B A ⊆ B := filter_subset _ _
  exact w.rev.combined (s.trans w.inZ) (t.trans w.swap.inZ) (free_part w.one s)
    (free_part w.two t) fun _ hi _ hj => w.faces hi (t hj)

lemma Square.tilt (w : Square F C X Y Z b p K g h A B)
    (n : ∀ i ∈ tips F A B, hits F i Y = 0) :
    3 + mass F (centers F A B) X ≤ mass F A X + loss F A ∧
    mass F (centers F B A) X ≤ 2+2*loss F A := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (tips F A B).card by rw [w.size.1];omega)
  have ia := (mem_sdiff.mp hi).1
  have := w.degree_part w.sub ia
  have := w.wide ia
  have := n i hi
  have t : tips F A B = {i} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by rw [w.size.1,card_singleton])).symm
  have e : mass F (tips F A B) X + mass F (centers F A B) X = mass F A X :=
    msplit F X (filter_subset _ _)
  rw [t,show mass F {i} X = hits F i X from sum_singleton _ _] at e
  have v (j) (hj : j ∈ centers F B A) : hits F j X ≤ 1 + loss F A := by
    have := w.edge (w.swap.faces hj ia)
    omega
  have l : mass F (centers F B A) X ≤ (centers F B A).card * (1+loss F A) := cap_sum v
  rw [w.symm.size.2.1] at l
  omega

lemma Square.cross_fail (w : Square F C X Y Z b p K g h A B)
    (n : ∀ i ∈ tips F A B, hits F i Y = 0)
    (m : ∀ i ∈ tips F B A, hits F i Y = 0)
    (o : mass F (nines F Z) X = 5) (p3 : 3 ≤ p) : False := by
  have := w.upper
  have := w.earn
  have := w.symm.earn
  have := w.reserve
  have := w.tilt n
  have := w.symm.tilt m
  have := w.range.2.2.1
  have := w.size
  have := w.axis
  have := w.eight
  omega

lemma Slant.one_side (w : Slant F C X Y Z b p K g h A B r t f i j)
    (hx : x ∈ regularIdle F X Y) :
    traceOn F x (normal F Z) ⊆ A ∨ traceOn F x (normal F Z) ⊆ B := by
  by_contra! no
  obtain ⟨a,c,ff,ra,tb,ix,jx,e⟩ := w.locate hx no.1 no.2
  subst r t f
  have z : Square F C X Y Z b p K g h A B := ⟨w.toPanel,a,c⟩
  have o : mass F (nines F Z) X = 5 := by
    rw [w.both,mass,sum_two _ w.diff,ix,jx]
  apply z.cross_fail _ _ o w.plenty.1
  · intro l hl
    exact (w.dry hx (k := l) (e.symm ▸ mem_union_left _ hl)).1
  intro l hl
  exact (w.dry hx (k := l) (e.symm ▸ mem_union_right _ hl)).1

lemma Slant.one_column (w : Slant F C X Y Z b p K g h A B r t f i j)
    (hx : x ∈ regularIdle F X Y) (hy : y ∈ regularIdle F X Y)
    (s : traceOn F x (normal F Z) ⊆ A) : x = y := by
  obtain ⟨a,n,e⟩ := w.contained hx s
  rcases w.one_side hy with u|u
  · have c := (w.contained hy u).2.2
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < A.card by omega)
    have h := (w.width hk).2.2 (Or.inr (Or.inl (by omega)))
    have := w.sizes
    have d : hits F k X ≤ 1 := by omega
    have ax := (mem_trace.mp (show k ∈ traceOn F x (normal F Z) from e.symm ▸ hk)).1
    have ay := (mem_trace.mp (show k ∈ traceOn F y (normal F Z) from c.symm ▸ hk)).1
    exact card_le_one.mp (show (traceOn F k X).card ≤ 1 from d)
      x (mem_trace.mpr ⟨ax.symm,(w.ternary hx).1⟩) y (mem_trace.mpr ⟨ay.symm,(w.ternary hy).1⟩)
  have := (w.change.contained hy u).1
  have := w.sizes
  omega

lemma Slant.impossible (w : Slant F C X Y Z b p K g h A B r t f i j) : False := by
  have v : (regularIdle F X Y).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    rcases w.one_side hx with t|t
    · exact w.one_column hx hy t
    exact w.change.one_column hx hy t
  have := w.plenty
  omega

lemma Panel.no_diagonal (w : Panel F C X Y Z b p K g h A B r t f)
    (d : i ≠ j) (eq : nines F Z = {i,j}) :
    hits F i X = 0 ∨ hits F i X = 4 := by
  have u := w.flat_four (i := i) (eq.symm ▸ mem_insert_self _ _)
  have v := w.flat_four (i := j) (eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  by_contra! no
  by_cases test : 1 ≤ hits F i X ∧ hits F i X ≤ 2 ∧ (hits F j Y = 0 → hits F i X = 1)
  · exact Slant.impossible (show Slant F C X Y Z b p K g h A B r t f i j from
      ⟨w,d,eq,⟨test.1,test.2.1⟩,test.2.2⟩)
  exact Slant.impossible (show Slant F C Y X Z b p K h g A B r t f i j from
    ⟨w.mirror,d,eq,by omega,by omega⟩)

lemma Panel.pure_pair (w : Panel F C X Y Z b p K g h A B r t f)
    (d : i ≠ j) (eq : nines F Z = {i,j}) :
    (hits F i X = 0 ∨ hits F i X = 4) ∧ (hits F j X = 0 ∨ hits F j X = 4) :=
  ⟨w.no_diagonal d eq,w.no_diagonal d.symm (by rw [eq,pair_comm])⟩

lemma Panel.only_square (w : Panel F C X Y Z b p K g h A B r t f) :
    Square F C X Y Z b p K g h A B ∧ loss F Z = 0 := by
  obtain ⟨i,j,d,eq⟩ := card_eq_two.mp w.eight_or_nine.2.2
  have v := w.pure_pair d eq
  have a := w.margins d eq
  have e := w.mirror.margins d eq
  dsimp only at a e
  have := w.flat_four (i := i) (eq.symm ▸ mem_insert_self _ _)
  have := w.flat_four (i := j) (eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have o : 20 ≤ (mass F A Y + mass F B X + f) + (mass F A X + mass F B Y + f) := by omega
  have := w.width_sum
  have := w.shape
  have ra : r = 2 := by omega
  have tb : t = 2 := by omega
  have ff : f = 1 := by omega
  subst r t f
  exact ⟨⟨w,by omega,by omega⟩,by omega⟩

lemma Square.limit (w : Square F C X Y Z b p K g h A B) :
    mass F A X ≤ mass F B X + 1 := by
  obtain ⟨i,j,d,eq⟩ := card_eq_two.mp w.eight_or_nine.2.2
  have v := w.pure_pair d eq
  have a := w.margins d eq
  dsimp only at a
  have h := w.line
  rw [w.eight,w.ac] at h
  omega

lemma Square.exact (w : Square F C X Y Z b p K g h A B) (hi : i ∈ A) :
    hits F i X + hits F i Y = 3 ∧ F.degree i = 8 := by
  have := w.member_deg (w.sub hi)
  have := w.only_square.2
  have := w.wide hi
  omega

lemma Square.not_pure (w : Square F C X Y Z b p K g h A B)
    (hi : i ∈ centers F A B) : 1 ≤ hits F i Y := by
  have ia := (mem_filter.mp hi).1
  by_contra! no
  have ix := w.exact ia
  have l (k) (hk : k ∈ B) : hits F k X ≤ 1 := by
    have := w.edge (w.faces hi hk)
    omega
  have z : mass F B X ≤ B.card*1 := cap_sum l
  obtain ⟨j,hj⟩ := w.swap.boundary.2.2.1
  have jz := (mem_filter.mp hj).1
  have r := w.symm.exact jz
  have h := l j jz
  have pos (k) (hk : k ∈ A.erase i) : 1 ≤ hits F k X := by
    have a := mem_of_mem_erase hk
    have := w.exact a
    have := w.edge (w.swap.faces hj a)
    omega
  have sum := floor_sum pos
  have e : hits F i X + (∑ k ∈ A.erase i, hits F k X) = mass F A X := add_sum_erase A (fun k => hits F k X) ia
  have := card_erase_add_one ia
  have := w.ac
  have := w.bc
  have := w.limit
  omega

lemma Square.mixed_center (w : Square F C X Y Z b p K g h A B) (hi : i ∈ centers F A B) :
    ((hits F i X = 1 ∧ hits F i Y = 2) ∨ (hits F i X = 2 ∧ hits F i Y = 1)) ∧
    hits F i X*hits F i Y = 2 := by
  have := w.not_pure hi
  have := w.transpose.not_pure hi
  have := w.exact (mem_filter.mp hi).1
  have v : hits F i X = 1 ∨ hits F i X = 2 := by omega
  rcases v with q|q <;> rw [q] <;> omega

lemma Square.centerset (w : Square F C X Y Z b p K g h A B) :
    centers F A B ⊆ blends F X Y Z := fun _ hi =>
  mem_filter.mpr ⟨w.inZ (mem_filter.mp hi).1,by rw [(w.mixed_center hi).2];omega⟩

lemma Square.count_mixed (w : Square F C X Y Z b p K g h A B) :
    4 ≤ (blends F X Y Z).card ∧ p = 4 := by
  have d : Disjoint (centers F A B) (centers F B A) :=
    w.dis.mono (filter_subset _ _) (filter_subset _ _)
  have e := card_le_card (union_subset w.centerset w.symm.centerset)
  rw [card_union_of_disjoint d,w.size.2.1,w.symm.size.2.1] at e
  obtain ⟨i,hi⟩ := w.boundary.2.2.1
  obtain ⟨j,hj⟩ := w.swap.boundary.2.2.1
  have z := (w.edge (w.faces hi (mem_filter.mp hj).1)).2.2.2
  rw [(w.mixed_center hi).2,(w.symm.mixed_center hj).2] at z
  have := w.four_or_less
  omega

lemma Square.uniform (w : Square F C X Y Z b p K g h A B)
    (hx : x ∈ regularIdle F X Y) (hi : i ∈ centers F A B) :
    hits F i X = 1 ∧ hits F i Y = 2 := by
  rcases (w.mixed_center hi).1 with h|⟨a,c⟩
  · exact h
  have t := w.mirror.idles i
  rw [a,c] at t
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (regularIdle F Y X).card by omega)
  obtain ⟨n,s⟩ := w.idle_union (mem_filter.mp hx).1 (mem_filter.mp hy).1
    (w.ternary hx).2.1 (w.rev.ternary hy).2.1
  have := card_le_card s
  have := card_split (show blends F X Y Z ⊆ Z from filter_subset _ _)
  have := w.nz
  have := w.count_mixed.1
  omega

lemma Square.return_gain (w : Square F C X Y Z b p K g h A B)
    (hx : x ∈ regularIdle F X Y) : 4 ≤ gain F (C ∪ X) (centers F A B) := by
  have v (i) (hi : i ∈ centers F A B) : 2 ≤ profit F C X i := by
    rw [w.rev.value,(w.exact (mem_filter.mp hi).1).2,w.center_col hi,(w.uniform hx hi).1]
  have z := floor_sum v
  rw [w.size.2.1] at z
  exact z

lemma Square.idle_fail (w : Square F C X Y Z b p K g h A B)
    (hx : x ∈ regularIdle F X Y) : False := by
  let T := traceOn F x Z
  let S := centers F A B ∪ centers F B A
  have a : T.card = 3 := (w.ternary hx).2.1
  have e : S.card = 4 := by
    unfold S
    rw [card_union_of_disjoint
      (show Disjoint (centers F A B) (centers F B A) from
        w.dis.mono (filter_subset _ _) (filter_subset _ _)),
      w.size.2.1,w.symm.size.2.1]
  have h : S ⊆ blends F X Y Z := union_subset w.centerset w.symm.centerset
  have d : Disjoint S T := disjoint_left.mpr fun i hi ht => by
    have := (w.ternary hx).2.2 i ht
    have v := (mem_filter.mp (h hi)).2
    rw [this,mul_zero] at v
    omega
  have v (i) (hi : i ∈ S) : 1 ≤ hits F i X := by
    have u := (mem_filter.mp (h hi)).2
    have := mt Nat.mul_eq_zero.mpr (Nat.ne_of_gt u)
    omega
  have t (i) (hi : i ∈ T) : 3 ≤ hits F i X := by
    have := (w.ternary hx).2.2 i hi
    have u := (mem_trace.mp hi).2
    by_cases q : i ∈ nines F Z
    · have := w.flat_four q;omega
    have r : i ∈ normal F Z := mem_sdiff.mpr ⟨u,q⟩
    rw [← w.split,mem_union] at r
    rcases r with r|r
    · have := w.exact r;omega
    have := w.symm.exact r;omega
  have m : S.card*1 + T.card*3 ≤ mass F Z X :=
    sum_pair_region (h.trans (filter_subset _ _)) inter_subset_right d v t
  have := w.return_gain hx
  have := w.symm.return_gain hx
  have := w.count_mixed.2
  have := w.eight
  have := w.size
  have := w.left.width
  have := w.upper
  omega

lemma Square.impossible (w : Square F C X Y Z b p K g h A B) : False := by
  obtain ⟨i,hi⟩ := w.boundary.2.2.1
  rcases (w.mixed_center hi).1 with ⟨a,c⟩|⟨a,c⟩
  · have t := w.idles i
    rw [a,c] at t
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (regularIdle F X Y).card by omega)
    exact w.idle_fail hx
  have t := w.mirror.idles i
  rw [a,c] at t
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (regularIdle F Y X).card by omega)
  exact w.transpose.idle_fail hx

theorem solve : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  apply reduce
  intro F inst C X Y Z b p K g h w _
  obtain ⟨A,B,v⟩ := w.bipart
  obtain ⟨r,t,f,d⟩ := v.panel
  exact d.only_square.1.impossible

end FourApart

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := FourApart.solve
