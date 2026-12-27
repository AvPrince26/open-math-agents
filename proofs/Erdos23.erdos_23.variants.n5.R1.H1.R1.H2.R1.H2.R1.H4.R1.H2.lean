import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382720
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381822

/- Close degree-nine neighborhoods first force a common core. Counts on the remaining columns and shifts of the cut rule out the last two high vertices. -/
open Finset
namespace NearCase

open SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1
variable {F : SimpleGraph (Fin 23)} [DecidableRel F.Adj] {A C B H S T U V X Y R K P Q D W I J Z E N : Finset (Fin 23)} {k : ℕ} {u v x y z i j : Fin 23}

/- The high vertices are exactly the vertices of degree nine.
   We work with the neighborhoods as finite sets, allowing equal ones. -/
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

abbrev nine (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H I : Finset (Fin 23)) := ∃ x ∈ H, F.neighborFinset x = I

abbrev holes (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y : Finset (Fin 23)) := X.card * Y.card - mass F X Y

structure World (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (H : Finset (Fin 23))
    (k : ℕ) : Prop where
  tf : F.CliqueFree 3
  lo : 88 ≤ F.edgeFinset.card
  sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z
  cut : ∀ S : Finset (Fin 23), mass F S Sᶜ + 20 ≤ F.edgeFinset.card
  alpha : ∀ I, indep F I → I.card ≤ 9
  hi : ∀ x, x ∈ H ↔ F.degree x = 9
  ih : indep F H
  top : ∀ x ∈ Hᶜ, F.degree x ≤ 8
  pay : 9 * H.card + 20 ≤ F.edgeFinset.card
  more : ∀ T ⊆ Hᶜ, indep F T → ∀ K ⊆ H, K.Nonempty →
    (∀ x ∈ T, ∀ v ∈ K, ¬ F.Adj x v) → T.card + K.card ≤ 8
  twins : (F.edgeFinset.card ≤ 91 ∨ H.card ≤ 2) → ∀ J I : Finset (Fin 23),
    J.card = 4 → I.card = 8 → (∀ x ∈ J, F.neighborFinset x = I) → False
  cap : H.card ≤ 8
  far : ∀ a ∈ H, ∀ b ∈ H, (F.neighborFinset a \ F.neighborFinset b).card ≤ k
  links : ∀ a ∈ H, ∀ b ∈ H,
    8 * (F.neighborFinset a \ F.neighborFinset b).card + F.edgeFinset.card ≤
      92 + H.card + 2 * mass F (F.neighborFinset a \ F.neighborFinset b)
        (F.neighborFinset b \ F.neighborFinset a)
  pos : 1 ≤ k
  sep : k ≤ 2 ∨ (k = 3 ∧ (5 ≤ H.card ∨ 91 ≤ F.edgeFinset.card))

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

lemma eq_at_bound {S : Finset (Fin 23)} {f : Fin 23 → ℕ} {u : ℕ}
    (hi : ∀ x ∈ S, f x ≤ u) (lo : S.card*u ≤ ∑ x ∈ S, f x) {z} (hz : z ∈ S) :
    f z = u := by
  by_contra fail
  have lt : (∑ x ∈ S, f x) < ∑ _x ∈ S, u :=
    sum_lt_sum hi ⟨z,hz,lt_of_le_of_ne (hi z hz) fail⟩
  rw [sum_const,smul_eq_mul] at lt
  omega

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

lemma hits_insert (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    {T : Finset (Fin 23)} {z} (nz : z ∉ T) (x : Fin 23) :
    hits F x (insert z T) = hits F x T + (if F.Adj x z then 1 else 0) := by
  by_cases e : F.Adj x z
  · have eq : F.neighborFinset x ∩ insert z T = insert z (F.neighborFinset x ∩ T) := by
      ext y
      simp only [mem_insert, mem_inter,mem_neighborFinset]
      by_cases a : y = z
      · simp [a,e]
      simp [a]
    unfold hits
    rw [eq,card_insert_of_notMem (fun a => nz (mem_inter.mp a).2), if_pos e]
  have eq : F.neighborFinset x ∩ insert z T = F.neighborFinset x ∩ T := by
    ext y
    by_cases a : y = z
    · simp [a,mem_neighborFinset,e]
    simp [a]
  unfold hits
  rw [eq,if_neg e,add_zero]

lemma indep_add {F : SimpleGraph (Fin 23)} {T : Finset (Fin 23)} (free : indep F T)
    {z} (empty : ∀ x ∈ T, ¬ F.Adj z x) : indep F (insert z T) := by
  intro x hx y hy xy
  rcases mem_insert.mp hx with rfl|a
  · rcases mem_insert.mp hy with rfl|b
    · exact xy.ne rfl
    · exact empty y b xy
  rcases mem_insert.mp hy with rfl|b
  · exact empty x a xy.symm
  exact free x a y b xy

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

lemma mass_insert (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] {w} (nw : w ∉ U)
    (V : Finset (Fin 23)) : mass F (insert w U) V = hits F w V + mass F U V := by
  exact sum_insert nw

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

lemma column_side {T : Finset (Fin 23)} (sub : T ⊆ Aᶜ) : Disjoint A T :=
  disjoint_left.mpr fun _ h h' => mem_compl.mp (sub h') h

lemma splits (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (S : Finset (Fin 23)) :
    hits F x S + hits F x Sᶜ = F.degree x := by
  have p := card_inter_add_card_sdiff (F.neighborFinset x) S
  rw [sdiff_eq_inter_compl,card_neighborFinset_eq_degree] at p
  exact p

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

lemma trace_subset (e : F.Adj x y) (tf : F.CliqueFree 3) (S : Finset (Fin 23)) :
    traceOn F x S ⊆ S \ traceOn F y S :=
  fun _ h => mem_sdiff.mpr ⟨(mem_trace.mp h).2,
    disjoint_left.mp (traces_disjoint tf e S) h⟩

lemma trace_comp (tf : F.CliqueFree 3) (e : F.Adj x y)
    (s : hits F x S + hits F y S = S.card) :
    traceOn F x S = S \ traceOn F y S := by
  apply eq_of_subset_of_card_le (trace_subset e tf S)
  rw [card_sdiff_of_subset inter_subset_right]
  change S.card - hits F y S ≤ hits F x S
  omega

lemma trace_eq (tf : F.CliqueFree 3) (ex : F.Adj z x) (ey : F.Adj z y)
    (sx : hits F z S + hits F x S = S.card) (sy : hits F z S + hits F y S = S.card) :
    traceOn F x S = traceOn F y S :=
  (trace_comp tf ex.symm (by omega : hits F x S + hits F z S = S.card)).trans
    (trace_comp tf ey.symm (by omega : hits F y S + hits F z S = S.card)).symm

lemma trace_sum {h : Fin 23 → ℕ} {u : ℕ} (e : ∀ i ∈ S, h i = u) :
    (∑ i ∈ S, h i) = S.card * u := by
  rw [← smul_eq_mul,← sum_const]
  exact sum_congr rfl e

lemma exact_mass {n : ℕ} (e : ∀ i ∈ S, hits F i T = n) :
    mass F S T = S.card * n := trace_sum e

lemma no_mass (none : ∀ i ∈ S, ∀ j ∈ T, ¬ F.Adj i j) :
    mass F S T = 0 := sum_eq_zero fun x hx => (zero_iff F x T).mpr (none x hx)

lemma no_loss (h : loss F S = 0) (t : ∀ x, F.degree x ≤ 8) (hx : x ∈ S) :
    F.degree x = 8 := by
  have p : 8 - F.degree x ≤ loss F S := term_le_sum (f := fun z => 8 - F.degree z) hx
  have := t x
  omega

omit [DecidableRel F.Adj] in
lemma free_part (h : indep F S) (sub : T ⊆ S) : indep F T :=
  fun x hx y hy => h x (sub hx) y (sub hy)

lemma disjoint_complement (A S : Finset (Fin 23)) :
    Disjoint S (A \ S) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a

lemma account (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (sub : U ⊆ S) :
    mass F (S \ U) (S \ U) + 2 * mass F U S = mass F S S + mass F U U := by
  have eq := inside_join F U (S \ U) (disjoint_complement S U)
  rw [union_sdiff_of_subset sub] at eq
  have p := msplit' F U sub
  change mass F S S = mass F U U + mass F (S \ U) (S \ U) + 2*mass F U (S \ U) at eq
  omega

lemma card_split (sub : U ⊆ S) : (S \ U).card + U.card = S.card := by
  rw [card_sdiff_of_subset sub]
  exact Nat.sub_add_cancel (card_le_card sub)

lemma edge_split (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (d : Disjoint U V) :
    mass F (U ∪ V) (U ∪ V) = mass F U U + mass F V V + 2 * mass F U V :=
  inside_join F U V d

lemma missing (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (X Y : Finset (Fin 23)) :
    holes F X Y + mass F X Y = X.card * Y.card := Nat.sub_add_cancel (mass_le F X Y)

lemma flip_holes (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (X Y : Finset (Fin 23)) :
    holes F X Y = holes F Y X := by rw [holes,holes,sym_mass F X Y,mul_comm]

lemma split_holes (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (sub : P ⊆ X) (Y : Finset (Fin 23)) :
    holes F (X \ P) Y + holes F P Y = holes F X Y := by
  have a := missing F (X \ P) Y
  have b := missing F P Y
  have c := missing F X Y
  have s := msplit F Y sub
  have e := congrArg (fun n => n * Y.card) (card_split sub)
  rw [add_mul] at e
  omega

lemma split_holes' (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X : Finset (Fin 23)) (sub : Q ⊆ Y) :
    holes F X (Y \ Q) + holes F X Q = holes F X Y := by
  rw [flip_holes F X,flip_holes F X Q,flip_holes F X Y]
  exact split_holes F sub X

lemma rectangles (p : P ⊆ X) (q : Q ⊆ Y)
    (none : ∀ i ∈ P, ∀ j ∈ Q, ¬ F.Adj i j) :
    holes F (X \ P) (Y \ Q) + P.card * Q.card ≤ holes F X Y := by
  have x := split_holes F p Y
  have a := split_holes' F (X \ P) q
  have b := split_holes' F P q
  have c := missing F P Q
  rw [no_mass none] at c
  omega

lemma sub_holes (p : P ⊆ X) (q : Q ⊆ Y) :
    holes F P Q ≤ holes F X Y := by
  have := split_holes F p Y
  have := split_holes' F P q
  omega

lemma all_link (a : holes F X Y = 0) (hx : x ∈ X) (hy : y ∈ Y) : F.Adj x y := by
  have m := missing F X Y
  have z : hits F x Y = Y.card := eq_at_bound (fun i (_ : i ∈ X) => hits_le F i Y)
    (show X.card * Y.card ≤ mass F X Y by omega) hx
  exact full_hits.mp z y hy

lemma gap_triangle (tf : F.CliqueFree 3)
    (x : 0 < X.card) (y : 0 < Y.card) (z : 0 < Z.card)
    (ab : holes F X Y = 0) (ac : holes F X Z = 0) (bc : holes F Y Z = 0) : False := by
  obtain ⟨i,hi⟩ := card_pos.mp x
  obtain ⟨j,hj⟩ := card_pos.mp y
  obtain ⟨t,ht⟩ := card_pos.mp z
  exact common_free tf (all_link ab hi hj) (all_link ac hi ht) (all_link bc hj ht)

lemma near_triangle (tf : F.CliqueFree 3)
    (x : X.card = 2) (y : Y.card = 2) (z : Z.card = 2)
    (ab : holes F X Y ≤ 1) (ac : holes F X Z ≤ 1) (bc : holes F Y Z ≤ 1) : False := by
  have m := missing F X Y
  rw [x,y] at m
  obtain ⟨i,hi,c⟩ : ∃ i ∈ X, hits F i Y = 2 := by
    by_contra! no
    have d : mass F X Y ≤ X.card * 1 := by
      apply cap_sum
      intro i hi
      have := hits_le F i Y
      have := no i hi
      omega
    omega
  have a : holes F {i} Z ≤ 1 := (sub_holes (singleton_subset_iff.mpr hi) (Subset.refl Z)).trans ac
  have b := missing F {i} Z
  rw [card_singleton,z] at b
  have w : mass F {i} Z = hits F i Z := sum_singleton _ _
  obtain ⟨j,hj,e⟩ := hit_edge F (by omega : 0 < hits F i Z)
  have f : ∀ l ∈ Y, ∀ t ∈ ({j} : Finset (Fin 23)), ¬ F.Adj l t := by
    intro l hl t ht
    rw [mem_singleton.mp ht]
    exact common_free tf (full_hits.mp (c.trans y.symm) l hl) ((F.mem_neighborFinset _ _).mp e)
  have d := rectangles (Subset.refl Y) (singleton_subset_iff.mpr hj) f
  rw [card_singleton,y] at d
  omega

lemma World.high (w : World F H k) (p : nine F H I) :
    I.card = 9 ∧ I ⊆ Hᶜ ∧ indep F I := by
  obtain ⟨i,hi,rfl⟩ := p
  exact ⟨(card_neighborFinset_eq_degree F i).trans ((w.hi i).mp hi),
    all_outside F H w.ih i hi,independent_neighbors F w.tf i⟩

lemma World.dist (w : World F H k) (p : nine F H I) (q : nine F H J) :
    (I \ J).card = (J \ I).card ∧ (I \ J).card ≤ k ∧
    8 * (I \ J).card + F.edgeFinset.card + 2 * holes F (I \ J) (J \ I) ≤
      92 + H.card + 2 * ((I \ J).card * (I \ J).card) := by
  have a := card_inter_add_card_sdiff I J
  have b := card_inter_add_card_sdiff J I
  rw [(w.high p).1] at a
  rw [(w.high q).1,inter_comm] at b
  have d : (I \ J).card = (J \ I).card := by omega
  have m := missing F (I \ J) (J \ I)
  rw [← d] at m
  obtain ⟨i,hi,rfl⟩ := p
  obtain ⟨j,hj,rfl⟩ := q
  exact ⟨d,w.far i hi j hj,by have := w.links i hi j hj; omega⟩

lemma World.zero (w : World F H k) (p : nine F H I) (q : nine F H J)
    (a : (I \ J).card = 1) : holes F (I \ J) (J \ I) = 0 := by
  have d := (w.dist p q).1
  have m := missing F (I \ J) (J \ I)
  rw [← d,a] at m
  by_contra! no
  have empty : mass F (I \ J) (J \ I) = 0 := by omega
  have pi := (w.high p).2.2
  have qi := (w.high q).2.2
  have free : indep F (I ∪ (J \ I)) := by
    refine join_free pi (free_part qi sdiff_subset) ?_
    intro x hx y hy e
    by_cases h : x ∈ J
    · exact qi x h y (mem_sdiff.mp hy).1 e
    have le : hits F x (J \ I) ≤ mass F (I \ J) (J \ I) :=
      term_le_sum (f := fun z => hits F z (J \ I)) (mem_sdiff.mpr ⟨hx,h⟩)
    exact (zero_iff F x _).mp (by omega) y hy e
  have l := w.alpha _ free
  rw [card_union_of_disjoint (disjoint_complement J I),(w.high p).1,← d,a] at l
  omega

lemma World.bound (w : World F H k) (p : nine F H I) (q : nine F H J) :
    holes F (I \ J) (J \ I) + 1 ≤ (I \ J).card ∨ (I \ J).card = 0 := by
  have a := w.dist p q
  have := w.cap
  have := w.lo
  have := w.pay
  have := w.sep
  have d : (I \ J).card ≤ 3 := by omega
  have s := a.2.2
  rcases show (I \ J).card = 0 ∨ (I \ J).card = 1 ∨ (I \ J).card = 2 ∨ (I \ J).card = 3
    from by omega with r|r|r|r
  · exact Or.inr r
  · exact Or.inl (by rw [w.zero p q r,r])
  · rw [r] at s
    omega
  rw [r] at s
  omega

lemma World.budget (w : World F H k) (p : nine F H I) (q : nine F H J)
    (c : H.card ≤ 4) (s : (I \ J).card ≤ 2) :
    holes F (I \ J) (J \ I) = 0 := by
  have m := missing F (I \ J) (J \ I)
  have a := (w.dist p q).2.2
  have := w.lo
  rcases show (I \ J).card = 0 ∨ (I \ J).card = 1 ∨ (I \ J).card = 2 from by omega with r|r|r
  · rw [r,zero_mul] at m
    omega
  · exact w.zero p q r
  rw [r] at a
  omega

/- The seven cells of three neighborhoods. The single-membership
   cells cannot force a triangle among themselves. -/
abbrev cell (I J A : Finset (Fin 23)) := I \ (J ∪ A)

abbrev twin (I J A : Finset (Fin 23)) := (I ∩ J) \ A

lemma side_cells (I J A : Finset (Fin 23)) :
    (I \ J) \ twin I A J = cell I J A ∧
    twin I A J ⊆ I \ J ∧
    (cell I J A).card + (twin I A J).card = (I \ J).card := by
  have e : (I \ J) \ twin I A J = cell I J A := by
    ext x
    simp only [cell,twin,mem_sdiff,mem_inter,mem_union]
    tauto
  have s : twin I A J ⊆ I \ J := fun _ h => mem_sdiff.mpr
    ⟨(mem_inter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
  exact ⟨e,s,by rw [← e]; exact card_split s⟩

lemma swap_cell (I J A : Finset (Fin 23)) : cell I J A = cell I A J := by
  rw [cell,cell,union_comm]

lemma swap_twin (I J A : Finset (Fin 23)) : twin I J A = twin J I A := by
  rw [twin,twin,inter_comm]

lemma cell_cost (h : indep F A) (I J : Finset (Fin 23)) :
    holes F (cell I J A) (cell J I A) + (twin I A J).card * (twin J A I).card ≤
    holes F (I \ J) (J \ I) := by
  have u := side_cells I J A
  have v := side_cells J I A
  rw [← u.1,← v.1]
  refine rectangles u.2.1 v.2.1 ?_
  exact fun i hi j hj => h i (mem_inter.mp (mem_sdiff.mp hi).1).2 j
    (mem_inter.mp (mem_sdiff.mp hj).1).2

lemma World.cell_bound (w : World F H k) (p : nine F H I) (q : nine F H J) (r : nine F H A) :
    holes F (cell I J A) (cell J I A) + (twin I A J).card * (twin J A I).card ≤
    (I \ J).card - 1 := by
  apply (cell_cost (w.high r).2.2 I J).trans
  rcases w.bound p q with a|a
  · omega
  have m := missing F (I \ J) (J \ I)
  rw [a,zero_mul] at m
  omega

lemma positive_cells {x y z a b c k l m p q r : ℕ}
    (ka : k ≤ 3) (le : l ≤ k) (me : m ≤ k)
    (u : x + c = k) (v : y + b = k)
    (u' : x + a = l) (v' : z + b = l)
    (u'' : y + a = m) (v'' : z + c = m)
    (n : 1 ≤ a)
    (xy : p + c*b ≤ k-1) (xz : q + a*b ≤ l-1) (yz : r + a*c ≤ m-1) :
    (0 < x ∧ 0 < y ∧ 0 < z ∧ p = 0 ∧ q = 0 ∧ r = 0) ∨
    (x = 2 ∧ y = 2 ∧ z = 2 ∧ p ≤ 1 ∧ q ≤ 1 ∧ r ≤ 1) := by
  have bc : 0 < b ∧ 0 < c := by omega
  have low := Nat.mul_le_mul (show 1 ≤ c by omega) (le_refl b)
  have low' := Nat.mul_le_mul (le_refl c) (show 1 ≤ b by omega)
  rw [one_mul] at low
  rw [mul_one] at low'
  have C : c = 1 ∨ c = 2 := by omega
  have B : b = 1 ∨ b = 2 := by omega
  rcases C with rfl|rfl <;> rcases B with rfl|rfl <;> omega

lemma World.core (w : World F H k) (p : nine F H I) (q : nine F H J)
    (d : (I \ J).card = k) (r : nine F H A) : I ∩ J ⊆ A := by
  by_contra no
  have n : 1 ≤ (twin I J A).card := card_pos.mpr (by
    by_contra em
    apply no
    intro i hi
    by_contra ni
    exact em ⟨i,mem_sdiff.mpr ⟨hi,ni⟩⟩)
  have f := (side_cells I J A).2.2
  have g := (side_cells J I A).2.2
  have h := (side_cells I A J).2.2
  have t := (side_cells A I J).2.2
  have u := (side_cells J A I).2.2
  have v := (side_cells A J I).2.2
  rw [d] at f
  rw [← (w.dist p q).1,d] at g
  rw [swap_cell] at h
  rw [swap_twin,← (w.dist p r).1] at t
  rw [swap_cell,swap_twin] at u
  rw [swap_cell,swap_twin,← (w.dist q r).1] at v
  have pq := w.cell_bound p q r
  have pr := w.cell_bound p r q
  have qr := w.cell_bound q r p
  rw [d] at pq
  rw [swap_cell I A J,swap_twin A J I] at pr
  rw [swap_cell J A I,swap_cell A J I,swap_twin J I A,swap_twin A I J] at qr
  have s := w.sep
  rcases positive_cells (show k ≤ 3 by omega) (w.dist p r).2.1 (w.dist q r).2.1
      f g h t u v n pq pr qr with a|a
  · exact gap_triangle w.tf a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
  exact near_triangle w.tf a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2

lemma World.two_only (w : World F H k) (p : nine F H I) (q : nine F H J)
    (d : (I \ J).card = k) (r : nine F H A) (c : H.card ≤ 4) (a : k ≤ 2) :
    A = I ∨ A = J := by
  have sub := w.core p q d r
  have na : twin I J A = ∅ := sdiff_eq_empty_iff_subset.mpr sub
  have hi := (side_cells I A J).2.2
  have hj := (side_cells J A I).2.2
  rw [swap_cell,na,card_empty,add_zero] at hi
  rw [swap_cell,swap_twin,na,card_empty,add_zero] at hj
  have f := (side_cells I J A).2.2
  have g := (side_cells J I A).2.2
  have t := (side_cells A I J).2.2
  rw [d] at f
  rw [← (w.dist p q).1,d] at g
  rw [swap_twin,← (w.dist p r).1] at t
  by_contra! no
  have ux : 0 < (cell I J A).card := by
    rw [hi]
    by_contra! n
    have s := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero n))
    exact no.1 (eq_of_subset_of_card_le s (by rw [(w.high r).1,(w.high p).1])).symm
  have uy : 0 < (cell J I A).card := by
    rw [hj]
    by_contra! n
    have s := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero n))
    exact no.2 (eq_of_subset_of_card_le s (by rw [(w.high r).1,(w.high q).1])).symm
  have xy := cell_cost (w.high r).2.2 I J
  have xz := cell_cost (w.high q).2.2 I A
  have yz := cell_cost (w.high p).2.2 J A
  rw [w.budget p q c (d.le.trans a)] at xy
  rw [w.budget p r c ((w.dist p r).2.1.trans a),swap_cell I A J] at xz
  rw [w.budget q r c ((w.dist q r).2.1.trans a),swap_cell J A I,swap_cell A J I] at yz
  have prod : (twin I A J).card * (twin J A I).card = 0 := by omega
  have uz : 0 < (cell A I J).card := by
    rcases Nat.mul_eq_zero.mp prod with l|l <;> omega
  exact gap_triangle w.tf ux uy uz (by omega) (by omega) (by omega)

/- The common columns C, the other active vertices P and the
   residual graph Z. The side opposite C ∪ P is H ∪ Z. -/
structure Board (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H C P Z : Finset (Fin 23)) (k : ℕ) : Prop extends World F H k where
  live : H.Nonempty
  cc : C.card + k = 9
  cp : Disjoint C P
  common : ∀ i ∈ H, C ⊆ F.neighborFinset i
  active : ∀ i, i ∈ C ∪ P ↔ ∃ z ∈ H, F.Adj z i
  rest : Z = (C ∪ P)ᶜ \ H

lemma World.board (w : World F H k) (p : nine F H I) (q : nine F H J)
    (d : (I \ J).card = k) : ∃ P Z, Board F H (I ∩ J) P Z k := by
  let C := I ∩ J
  let S := H.biUnion (fun x => F.neighborFinset x)
  have m : ∀ i, i ∈ S ↔ ∃ z ∈ H, F.Adj z i := by
    intro i
    simp [S,mem_neighborFinset]
  have c : ∀ i ∈ H, C ⊆ F.neighborFinset i :=
    fun i hi => w.core p q d ⟨i,hi,rfl⟩
  have n : H.Nonempty := by obtain ⟨i,hi,_⟩ := p; exact ⟨i,hi⟩
  have sub : C ⊆ S := by
    obtain ⟨i,hi⟩ := n
    exact fun z hz => (m z).mpr ⟨i,hi,(F.mem_neighborFinset i z).mp (c i hi hz)⟩
  have b := card_inter_add_card_sdiff I J
  rw [d,(w.high p).1] at b
  refine ⟨S \ C,_,w,n,b,disjoint_complement S C,c,?_,rfl⟩
  rw [union_sdiff_of_subset sub]
  exact m

lemma Board.right (h : Board F H C P Z k) : C ∪ P ⊆ Hᶜ := by
  intro i hi
  obtain ⟨z,hz,a⟩ := (h.active i).mp hi
  exact mem_compl.mpr (fun b => h.ih z hz i b a)

lemma Board.dh (h : Board F H C P Z k) : Disjoint H (C ∪ P) := column_side h.right

lemma Board.nc (h : Board F H C P Z k) : H ⊆ (C ∪ P)ᶜ :=
  fun _ a => mem_compl.mpr (disjoint_left.mp h.dh a)

lemma Board.side (h : Board F H C P Z k) : H ∪ Z = (C ∪ P)ᶜ := by
  rw [h.rest,union_sdiff_of_subset h.nc]

lemma Board.dz (h : Board F H C P Z k) : Disjoint H Z := by
  rw [h.rest]
  exact disjoint_complement _ _

lemma Board.low (h : Board F H C P Z k) : Z ⊆ Hᶜ :=
  fun _ a => mem_compl.mpr (disjoint_right.mp h.dz a)

lemma Board.inactive (h : Board F H C P Z k) (hz : z ∈ Z) : z ∉ C ∪ P := by
  rw [h.rest] at hz
  exact mem_compl.mp (mem_sdiff.mp hz).1

lemma Board.sz (h : Board F H C P Z k) :
    H.card + Z.card + C.card + P.card = 23 := by
  have w := congrArg Finset.card h.side
  rw [card_union_of_disjoint h.dz,card_compl,Fintype.card_fin,card_union_of_disjoint h.cp] at w
  have u := card_le_univ (C ∪ P)
  rw [Fintype.card_fin,card_union_of_disjoint h.cp] at u
  omega

lemma Board.noh (h : Board F H C P Z k) (hz : z ∈ Z) (hi : i ∈ H) : ¬ F.Adj z i :=
  fun e => h.inactive hz ((h.active z).mpr ⟨i,hi,e.symm⟩)

lemma Board.noC (h : Board F H C P Z k) (hx : x ∈ C) (hy : y ∈ C ∪ P) :
    ¬ F.Adj x y := by
  obtain ⟨i,hi,e⟩ := (h.active y).mp hy
  exact common_free h.tf ((F.mem_neighborFinset _ _).mp (h.common i hi hx)) e

lemma Board.ci (h : Board F H C P Z k) : indep F C :=
  fun _ hx _ hy => h.noC hx (mem_union_left _ hy)

lemma Board.zi (h : Board F H C P Z k) (s : I ⊆ Z) (f : indep F I) :
    I.card + H.card ≤ 8 :=
  h.more I (s.trans h.low) f H (Subset.refl _) h.live fun _ hx _ hy => h.noh (s hx) hy

lemma Board.pi (h : Board F H C P Z k) (s : I ⊆ P) (f : indep F I) :
    I.card ≤ k := by
  have free := join_free h.ci f (fun _ hx _ hy => h.noC hx (mem_union_right _ (s hy)))
  have ub := h.alpha _ free
  rw [card_union_of_disjoint (h.cp.mono_right s)] at ub
  have := h.cc
  omega

lemma total_degree (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S T : Finset (Fin 23)) :
    mass F S T + mass F S Tᶜ = ∑ x ∈ S, F.degree x := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => splits F x T

lemma whole_graph (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S : Finset (Fin 23)) :
    mass F S S + mass F Sᶜ Sᶜ + 2 * mass F S Sᶜ = 2 * F.edgeFinset.card := by
  have p := total_degree F S S
  have q := total_degree F Sᶜ S
  rw [sym_mass F Sᶜ S] at q
  have m := sum_add_sum_compl S (fun x => F.degree x)
  rw [F.sum_degrees_eq_twice_card_edges] at m
  omega

lemma World.min_cost (w : World F H k) (s : Sᶜ = T) :
    40 ≤ mass F S S + mass F T T := by
  have q := whole_graph F S
  have u := w.cut S
  rw [s] at q u
  omega

lemma Board.price (h : Board F H C P Z k) :
    40 ≤ mass F P P + mass F Z Z ∧
    mass F P P + 18 * H.card + 2 * (∑ z ∈ Z, F.degree z) =
      2 * F.edgeFinset.card + mass F Z Z := by
  have a : mass F (C ∪ P) (C ∪ P) = mass F P P := by
    have e : mass F C P = 0 := no_mass (fun _ hx _ hy => h.noC hx (mem_union_right _ hy))
    rw [edge_split F h.cp,mass_zero F h.ci,e]
    omega
  have zero : mass F Z H = 0 := no_mass (fun _ a _ b => h.noh a b)
  have b : mass F (H ∪ Z) (H ∪ Z) = mass F Z Z := by
    rw [edge_split F h.dz,mass_zero F h.ih,sym_mass F H Z,zero]
    omega
  have c := h.min_cost h.side.symm
  have q := whole_graph F (C ∪ P)
  have u := total_degree F (H ∪ Z) (C ∪ P)
  have d : (∑ i ∈ H, F.degree i) = H.card * 9 := trace_sum fun i hi => (h.hi i).mp hi
  rw [← h.side,sym_mass F (H ∪ Z) (C ∪ P),b,sum_union h.dz,d] at u
  rw [← h.side,a,b] at q
  rw [a,b] at c
  omega

lemma Board.thin (h : Board F H C P Z k) : H.card ≤ 4 := by
  by_contra! no
  have p : mass F P P ≤ P.card * 3 := by
    apply cap_sum
    intro x _
    have a := h.pi (show traceOn F x P ⊆ P from inter_subset_right) (trace_ind h.tf x P)
    have := h.sep
    change hits F x P ≤ k at a
    omega
  have z : mass F Z Z ≤ Z.card * 3 := by
    apply cap_sum
    intro x _
    have a := h.zi (show traceOn F x Z ⊆ Z from inter_subset_right) (trace_ind h.tf x Z)
    change hits F x Z + _ ≤ 8 at a
    omega
  have := h.price.1
  have := h.cc
  have := h.sep
  have := h.sz
  omega

lemma Board.near (h : Board F H C P Z k) (p : nine F H I) (q : nine F H J)
    (d : (I \ J).card = k) : k ≤ 2 := by
  have b := (h.dist p q).2.2
  rw [d] at b
  rcases h.sep with u|⟨a,n⟩
  · exact u
  rw [a] at b
  have := h.thin
  omega

/- Only the two chosen neighborhoods remain. Their exclusive sets X
   and Y form a complete bipartite graph. -/
structure Matched (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H C P Z X Y : Finset (Fin 23)) (k : ℕ) : Prop
    extends Board F H C P Z k where
  cx : X.card = k
  cy : Y.card = k
  d : Disjoint X Y
  pxy : P = X ∪ Y
  fx : indep F X
  fy : indep F Y
  adj : ∀ i ∈ X, ∀ j ∈ Y, F.Adj i j
  nx : nine F H (C ∪ X)
  ny : nine F H (C ∪ Y)
  two : ∀ i ∈ H, F.neighborFinset i = C ∪ X ∨ F.neighborFinset i = C ∪ Y
  small : k ≤ 2
  need : 8 * k + F.edgeFinset.card ≤ 92 + H.card + 2 * (k*k)

lemma Board.create (h : Board F H (I ∩ J) P Z k)
    (p : nine F H I) (q : nine F H J) (e : (I \ J).card = k) :
    Matched F H (I ∩ J) P Z (I \ J) (J \ I) k := by
  have a := h.near p q e
  have c := h.budget p q h.thin (e.le.trans a)
  have first : I ∩ J ∪ (I \ J) = I := by
    ext x; simp only [mem_union,mem_inter,mem_sdiff]; tauto
  have last : I ∩ J ∪ (J \ I) = J := by
    ext x; simp only [mem_union,mem_inter,mem_sdiff]; tauto
  have all : ∀ i ∈ H, F.neighborFinset i = I ∨ F.neighborFinset i = J :=
    fun i hi => h.two_only p q e ⟨i,hi,rfl⟩ h.thin a
  have b := h.dist p q
  have m := b.2.2
  rw [c,e] at m
  refine ⟨h,e,b.1.symm.trans e,?_,?_,free_part (h.high p).2.2 sdiff_subset,
    free_part (h.high q).2.2 sdiff_subset,fun _ hi _ hj => all_link c hi hj,
    by rw [first]; exact p,by rw [last]; exact q,by rw [first,last]; exact all,
    a,by omega⟩
  · exact disjoint_left.mpr fun _ l r => (mem_sdiff.mp l).2 (mem_sdiff.mp r).1
  have eq : I ∩ J ∪ P = I ∪ J := by
    ext i
    rw [h.active,mem_union]
    constructor
    · rintro ⟨z,hz,zi⟩
      have n := (F.mem_neighborFinset _ _).mpr zi
      rcases all z hz with s|s
      · exact Or.inl (s ▸ n)
      exact Or.inr (s ▸ n)
    rcases p with ⟨x,hx,rfl⟩
    rcases q with ⟨y,hy,rfl⟩
    rintro (u|v)
    · exact ⟨x,hx,(F.mem_neighborFinset _ _).mp u⟩
    exact ⟨y,hy,(F.mem_neighborFinset _ _).mp v⟩
  ext i
  have f : i ∈ I ∩ J ∪ P ↔ i ∈ I ∪ J := by rw [eq]
  have v : i ∈ P → i ∉ I ∩ J := fun t => disjoint_right.mp h.cp t
  simp only [mem_inter,mem_union,mem_sdiff] at f v ⊢
  tauto

lemma Matched.massP (h : Matched F H C P Z X Y k) :
    P.card = 2*k ∧ mass F P P = 2*(k*k) := by
  have m : mass F X Y = X.card * Y.card := exact_mass fun i a => full_hits.mpr (h.adj i a)
  rw [h.pxy,card_union_of_disjoint h.d,edge_split F h.d,m,mass_zero F h.fx,mass_zero F h.fy,h.cx,h.cy]
  omega

lemma Matched.stats (h : Matched F H C P Z X Y k) :
    Z.card + H.card + k = 14 ∧ 40 ≤ 2*(k*k) + mass F Z Z ∧
    2*(k*k) + 18*H.card + 2*(∑ z ∈ Z, F.degree z) =
      2 * F.edgeFinset.card + mass F Z Z ∧
    2 ≤ H.card := by
  have b := h.sz
  have := h.cc
  have := h.massP
  have := h.price
  obtain ⟨x,hx,a⟩ := h.nx
  obtain ⟨y,hy,d⟩ := h.ny
  have ne : x ≠ y := by
    rintro rfl
    have e : C ∪ X = C ∪ Y := a.symm.trans d
    obtain ⟨i,hi⟩ := card_pos.mp (h.pos.trans h.cx.ge)
    have t : i ∈ C ∪ X := mem_union_right _ hi
    rw [e] at t
    have l : i ∈ P := by rw [h.pxy]; exact mem_union_left _ hi
    exact (mem_union.mp t).elim (disjoint_right.mp h.cp l) (disjoint_left.mp h.d hi)
  have := one_lt_card.mpr ⟨x,hx,y,hy,ne⟩
  omega

lemma Board.split_v (h : Board F H C P Z k) (x : Fin 23) :
    hits F x C + hits F x P + hits F x H + hits F x Z = F.degree x := by
  have b := splits F x (C ∪ P)
  rw [← h.side,hit_join F x h.cp,hit_join F x h.dz] at b
  omega

lemma Board.dep (h : Board F H C P Z k) (hx : x ∈ Z) : hits F x H = 0 :=
  (zero_iff F x H).mpr fun _ a => h.noh hx a

lemma Board.small_v (h : Board F H C P Z k) (hx : x ∈ Z) : F.degree x ≤ 8 :=
  h.top x (h.low hx)

lemma Board.hits_c (h : Board F H C P Z k) (hx : x ∈ C) :
    hits F x H = H.card := by
  apply full_hits.mpr
  intro i hi
  exact ((F.mem_neighborFinset _ _).mp (h.common i hi hx)).symm

lemma Board.column (h : Board F H C P Z k) (hx : x ∈ C) :
    F.neighborFinset x = H ∪ traceOn F x Z := by
  ext i
  rw [mem_neighborFinset,mem_union,mem_trace]
  constructor
  · intro e
    by_cases a : i ∈ H
    · exact Or.inl a
    have m : i ∈ (C ∪ P)ᶜ := mem_compl.mpr (fun b => h.noC hx b e)
    rw [← h.side] at m
    exact Or.inr ⟨e,(mem_union.mp m).resolve_left a⟩
  rintro (a|a)
  · exact full_hits.mp (h.hits_c hx) i a
  exact a.1

lemma Board.coldeg (h : Board F H C P Z k) (hx : x ∈ C) :
    F.degree x = H.card + hits F x Z := by
  rw [← card_neighborFinset_eq_degree,h.column hx,
    card_union_of_disjoint (h.dz.mono_right inter_subset_right)]

lemma Board.maximal (h : Board F H C P Z k) (hx : x ∈ C) (hi : i ∈ Z)
    (miss : ¬ F.Adj x i) : ∃ j ∈ traceOn F x Z, F.Adj i j := by
  have ne : x ≠ i := by rintro rfl; exact h.inactive hi (mem_union_left _ hx)
  obtain ⟨j,a,b⟩ := h.sat x i ne miss
  have d := (F.mem_neighborFinset _ _).mpr a
  rw [h.column hx] at d
  exact ⟨j,(mem_union.mp d).resolve_left (fun s => h.noh hi s b),b⟩

lemma Board.pure (h : Board F H C P Z k) (hx : x ∈ C)
    (s : I ⊆ Z) (f : indep F I) (q : traceOn F x Z ⊆ I) :
    traceOn F x Z = I := by
  apply Subset.antisymm q
  intro i hi
  refine mem_trace.mpr ⟨?_,s hi⟩
  by_contra miss
  obtain ⟨j,hj,e⟩ := h.maximal hx (s hi) miss
  exact f i hi j (q hj) e

lemma Board.tcap (h : Board F H C P Z k) (x : Fin 23) :
    hits F x Z + H.card ≤ 8 :=
  h.zi inter_subset_right (trace_ind h.tf x Z)

lemma Board.four (h : Board F H C P Z k) (m : F.edgeFinset.card ≤ 91)
    (n : H.card = 4) (s : I ⊆ Z) (a : I.card = 4)
    (sub : U ⊆ C) (e : ∀ i ∈ U, traceOn F i Z = I) : U.card ≤ 3 := by
  by_contra! no
  obtain ⟨S,ss,c⟩ := exists_subset_card_eq (show 4 ≤ U.card by omega)
  apply h.twins (Or.inl m) S (H ∪ I) c
  · rw [card_union_of_disjoint (h.dz.mono_right s),n,a]
  intro i hi
  rw [h.column (sub (ss hi)),e i (ss hi)]

lemma full_sides (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (hi : indep F X) (side : X ∪ Y = Z)
    (t : ∀ i ∈ X, hits F i Z = Y.card) :
    ∀ i ∈ X, ∀ j ∈ Y, F.Adj i j := by
  intro i ix j jy
  have a : traceOn F i Z ⊆ Y := by
    intro b hb
    obtain ⟨e,bz⟩ := mem_trace.mp hb
    rw [← side] at bz
    exact (mem_union.mp bz).resolve_left (fun bx => hi i ix b bx e)
  have f := eq_of_subset_of_card_le a (t i ix).ge
  exact (mem_trace.mp (show j ∈ traceOn F i Z by rw [f]; exact jy)).1

lemma Board.split8 (h : Board F H C P Z k)
    (n : Z.card = 8) (v : ∀ i ∈ Z, hits F i Z = 4) :
    ∃ U V : Finset (Fin 23), U ⊆ Z ∧ V ⊆ Z ∧ U.card = 4 ∧ V.card = 4 ∧
      indep F U ∧ indep F V ∧ (∀ i ∈ C, traceOn F i Z = U ∨ traceOn F i Z = V) := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < Z.card)
  obtain ⟨j,hj,e⟩ := hit_edge F (by rw [v i hi]; decide : 0 < hits F i Z)
  let U := traceOn F i Z
  let V := traceOn F j Z
  have a : U.card = 4 := v i hi
  have b : V.card = 4 := v j hj
  have su : U ⊆ Z := inter_subset_right
  have sv : V ⊆ Z := inter_subset_right
  have d : Disjoint U V := traces_disjoint h.tf ((F.mem_neighborFinset _ _).mp e) Z
  have join := eq_of_subset_of_card_le (union_subset su sv) (by
    rw [card_union_of_disjoint d,a,b,n])
  have full := full_sides F (trace_ind h.tf i Z) join
    (fun l hl => (v l (su hl)).trans b.symm)
  refine ⟨U,V,su,sv,a,b,trace_ind h.tf i Z,trace_ind h.tf j Z,?_⟩
  intro t ht
  by_cases q : traceOn F t Z ⊆ U
  · exact Or.inl (h.pure ht su (trace_ind h.tf i Z) q)
  obtain ⟨l,hl,lu⟩ : ∃ l ∈ traceOn F t Z, l ∉ U := by
    by_contra! no
    exact q (fun l hl => no l hl)
  have lt := (mem_trace.mp hl).2
  rw [← join] at lt
  have lv := (mem_union.mp lt).resolve_left lu
  refine Or.inr (h.pure ht sv (trace_ind h.tf j Z) ?_)
  intro r hr
  have rz := (mem_trace.mp hr).2
  rw [← join] at rz
  exact (mem_union.mp rz).resolve_left (fun ru => trace_ind h.tf t Z r hr l hl (full r ru l lv))

lemma Matched.one (h : Matched F H C P Z X Y k) : k = 1 := by
  have a := h.small
  have := h.pos
  by_contra no
  have e : k = 2 := by omega
  have u := h.need
  have p := h.stats
  rw [e] at u p
  have := h.thin
  have := h.lo
  have n : H.card = 4 := by omega
  have m : F.edgeFinset.card = 88 := by omega
  have c : Z.card = 8 := by omega
  have v : ∀ i ∈ Z, hits F i Z = 4 := by
    have cap : ∀ i ∈ Z, hits F i Z ≤ 4 := by intro i _; have := h.tcap i; omega
    exact fun _ hi => eq_at_bound cap (show Z.card * 4 ≤ mass F Z Z by omega) hi
  obtain ⟨U,V,s,t,b,d,_,_,all⟩ := h.split8 c v
  let A := C.filter fun i => traceOn F i Z = U
  have sub : A ⊆ C := filter_subset _ _
  have f := h.four (by omega) n s b sub (fun _ x => (mem_filter.mp x).2)
  have g : (C \ A).card ≤ 3 := by
    refine h.four (by omega) n t d sdiff_subset ?_
    intro i hi
    obtain ⟨ic,na⟩ := mem_sdiff.mp hi
    exact (all i ic).resolve_left (fun q => na (mem_filter.mpr ⟨ic,q⟩))
  have := card_split sub
  have := h.cc
  omega

/- Separation one. The singletons on either side give an edge xy.
   The other eight columns are common to every high vertex. -/
structure Solo (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H C P Z : Finset (Fin 23)) (x y : Fin 23) : Prop
    extends Board F H C P Z 1 where
  xy : F.Adj x y
  pp : P = {x,y}
  nx : nine F H (C ∪ {x})
  ny : nine F H (C ∪ {y})
  two : ∀ i ∈ H, F.neighborFinset i = C ∪ {x} ∨ F.neighborFinset i = C ∪ {y}
  range : 2 ≤ H.card ∧ H.card ≤ 3
  priceP : mass F P P = 2

lemma Matched.solo (h : Matched F H C P Z X Y k) :
    ∃ x y, Solo F H C P Z x y := by
  have e := h.one
  subst k
  obtain ⟨x,rfl⟩ := card_eq_one.mp h.cx
  obtain ⟨y,rfl⟩ := card_eq_one.mp h.cy
  refine ⟨x,y,h.toBoard,h.adj x (mem_singleton_self _) y (mem_singleton_self _),
    by rw [h.pxy,singleton_union],h.nx,h.ny,h.two,⟨h.stats.2.2.2,?_⟩,h.massP.2⟩
  have a := h.thin
  obtain ⟨s,m,_⟩ := h.stats
  by_contra! no
  have b : mass F Z Z ≤ Z.card * 4 := by
    apply cap_sum
    intro i _
    have := h.tcap i
    omega
  omega

lemma Solo.rev (h : Solo F H C P Z x y) : Solo F H C P Z y x :=
  ⟨h.toBoard,h.xy.symm,h.pp.trans (pair_comm x y),h.ny,h.nx,
    fun i hi => (h.two i hi).symm,h.range,h.priceP⟩

lemma Solo.ca (h : Solo F H C P Z x y) : C.card = 8 := by have := h.cc; omega

lemma Solo.pa (h : Solo F H C P Z x y) : P.card = 2 := by simp [h.pp,h.xy.ne]

lemma Solo.za (h : Solo F H C P Z x y) : Z.card + H.card = 13 := by
  have := h.sz
  rw [h.ca,h.pa] at this
  omega

lemma Solo.sz10 (h : Solo F H C P Z x y) : (C ∪ P).card = 10 := by
  rw [card_union_of_disjoint h.cp,h.ca,h.pa]

lemma Solo.xp (h : Solo F H C P Z x y) : x ∈ P := by rw [h.pp]; simp

lemma Solo.yp (h : Solo F H C P Z x y) : y ∈ P := h.rev.xp

lemma Solo.xc (h : Solo F H C P Z x y) : x ∉ C := disjoint_right.mp h.cp h.xp

lemma Solo.xz (h : Solo F H C P Z x y) : x ∉ Z :=
  fun a => h.inactive a (mem_union_right _ h.xp)

lemma Solo.xlow (h : Solo F H C P Z x y) : x ∈ Hᶜ := h.right (mem_union_right _ h.xp)

lemma Solo.stats (h : Solo F H C P Z x y) :
    38 ≤ mass F Z Z ∧ mass F Z Z ≤ 34 + 2 * H.card ∧
    70 ≤ mass F (C ∪ P) Z + 10 * H.card ∧
    70 ≤ mass F C Z + hits F x Z + hits F y Z + 10 * H.card := by
  have a : ∑ i ∈ Z, F.degree i ≤ Z.card * 8 := cap_sum fun _ hi => h.small_v hi
  obtain ⟨m,c⟩ := h.price
  rw [h.priceP] at m c
  have b := h.za
  have d := h.lo
  have q := total_degree F Z (C ∪ P)
  have no : mass F Z H = 0 := sum_eq_zero fun _ t => h.dep t
  rw [← h.side,mass_join' F Z h.dz,no,sym_mass F Z (C ∪ P)] at q
  have r : mass F (C ∪ P) Z = mass F C Z + (hits F x Z + hits F y Z) := by
    rw [mass_join F h.cp,h.pp]
    exact congrArg (fun t => mass F C Z + t) (sum_pair h.xy.ne (f := fun i => hits F i Z))
  omega

lemma Solo.zfull (h : Solo F H C P Z x y) (m : mass F Z Z = 34 + 2 * H.card)
    (hi : i ∈ Z) : F.degree i = 8 := by
  have q := h.price.2
  rw [h.priceP] at q
  have := h.za
  have := h.lo
  exact eq_at_bound (fun _ hz => h.small_v hz)
    (show Z.card * 8 ≤ ∑ j ∈ Z, F.degree j by omega) hi

lemma Solo.uniform (h : Solo F H C P Z x y) (a : ∀ I ⊆ Z, indep F I → I.card + H.card ≤ 7)
    (hi : i ∈ C ∪ P) : hits F i Z + H.card = 7 := by
  have cap : ∀ j ∈ C ∪ P, hits F j Z ≤ 7 - H.card :=
    fun j _ => Nat.le_sub_of_add_le (a _ inter_subset_right (trace_ind h.tf j Z))
  have p := h.stats.2.2.1
  have v := h.range
  have b : (C ∪ P).card * (7 - H.card) ≤ mass F (C ∪ P) Z := by
    rw [h.sz10]; omega
  have u := eq_at_bound cap b hi
  omega

lemma change_sides (e : Aᶜ = B) (s : U ⊆ A) (t : I ⊆ B) :
    ((A \ U) ∪ I)ᶜ = (B \ I) ∪ U := by
  subst B
  ext i
  have a : i ∈ U → i ∈ A := fun u => s u
  have b : i ∈ I → i ∉ A := fun u => mem_compl.mp (t u)
  simp only [mem_compl,mem_union,mem_sdiff]
  tauto

lemma World.exchange (w : World F H k) (s : U ⊆ A) (t : I ⊆ B) (e : Aᶜ = B)
    (f : indep F U) (g : indep F I) :
    40 + 4 * (mass F U A + mass F I B) + 4 * mass F U I ≤
      mass F A A + mass F B B + 2 * (∑ z ∈ U, F.degree z) + 2 * (∑ z ∈ I, F.degree z) := by
  have d : Disjoint A B := column_side (show B ⊆ Aᶜ from e.ge)
  have a := w.min_cost (change_sides e s t)
  rw [edge_split F (d.mono sdiff_subset t),edge_split F (d.symm.mono sdiff_subset s),
    mass_zero F f,mass_zero F g] at a
  have b := ind_account F s f
  have c := ind_account F t g
  have h := msplit F I s
  have j := msplit F U t
  rw [sym_mass F I U,sym_mass F B U] at j
  rw [sym_mass F A I] at h
  have u := total_degree F U A
  have i := total_degree F I A
  rw [e] at u i
  omega

lemma Solo.credit (h : Solo F H C P Z x y)
    (sub : I ⊆ Z) (g : indep F I) (s : U ⊆ C)
    (all : ∀ i ∈ U, traceOn F i Z = I) :
    38 + 4 * mass F I Z + 2 * U.card * I.card ≤
      mass F Z Z + 16 * I.card + 2 * U.card * H.card := by
  have v := h.exchange (s.trans (show C ⊆ C ∪ P from subset_union_left))
    (sub.trans (show Z ⊆ H ∪ Z from subset_union_right)) h.side.symm (free_part h.ci s) g
  have u : mass F U I = U.card * I.card := by
    refine exact_mass fun i hi => ?_
    have a : I ⊆ F.neighborFinset i := by rw [← all i hi]; exact inter_subset_left
    rw [hits,inter_eq_right.mpr a]
  have z : mass F I H = 0 := sum_eq_zero fun _ a => h.dep (sub a)
  have l : mass F Z H = 0 := sum_eq_zero fun _ a => h.dep a
  have n : mass F C P = 0 := no_mass (fun _ a _ b => h.noC a (mem_union_right _ b))
  have p : mass F U (C ∪ P) = 0 := no_mass (fun _ a _ b => h.noC (s a) b)
  have w : (∑ i ∈ U, F.degree i) = U.card * (H.card + I.card) := by
    refine trace_sum fun i hi => ?_
    rw [h.coldeg (s hi)]
    exact congrArg (fun m => H.card + m) (congrArg Finset.card (all i hi))
  have a : (∑ i ∈ I, F.degree i) ≤ I.card * 8 := cap_sum fun _ i => h.small_v (sub i)
  rw [p,mass_join' F I h.dz,z,u,edge_split F h.cp,edge_split F h.dz,
    mass_zero F h.ci,mass_zero F h.ih,n,sym_mass F H Z,l,h.priceP,w] at v
  rw [mul_add U.card H.card I.card] at v
  rw [mul_assoc,mul_assoc]
  omega

lemma Solo.single (h : Solo F H C P Z x y) (hi : i ∈ Z) : hits F i Z ≤ 4 := by
  have m := h.credit (singleton_subset_iff.mpr hi) (by simp [indep]) (empty_subset _) (by simp)
  simp only [card_empty,zero_mul,mul_zero,card_singleton,mass,sum_singleton] at m
  have s := h.stats.2.1
  unfold mass at s
  have := h.range
  omega

lemma Solo.outer_sum (h : Solo F H C P Z x y) :
    2 * mass F (C ∪ P) Z + mass F Z Z + 18 * H.card + 2 = 2 * F.edgeFinset.card := by
  have a := h.price.2
  rw [h.priceP] at a
  have q := total_degree F Z (C ∪ P)
  have no : mass F Z H = 0 := sum_eq_zero fun _ t => h.dep t
  rw [← h.side,mass_join' F Z h.dz,no,sym_mass F Z (C ∪ P)] at q
  omega

lemma no_edges (m : mass F S S = 0) : indep F S := by
  intro i hi
  have n : hits F i S ≤ mass F S S := term_le_sum (f := fun z => hits F z S) hi
  exact (zero_iff F i S).mp (by omega)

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

lemma one_edge (m : mass F S S ≤ 2) (hi : i ∈ S) (hj : j ∈ S) (e : F.Adj i j) :
    hits F i S = 1 ∧ hits F j S = 1 := by
  have := two_ends hi hj e
  have := hit_pos e hj
  have := hit_pos e.symm hi
  omega

lemma single_cap (m : mass F S S ≤ 2) (hi : i ∈ S) : hits F i S ≤ 1 := by
  by_contra! no
  obtain ⟨j,hj,e⟩ := hit_edge F (by omega : 0 < hits F i S)
  have := (one_edge m hi hj ((F.mem_neighborFinset _ _).mp e)).1
  omega

lemma triangle_adjust (tf : F.CliqueFree 3) (e : F.Adj i j) (x : Fin 23) :
    hits F i {x} + hits F j {x} ≤ 1 := by
  have t := meet_bound F tf {x} e
  rw [card_singleton] at t
  exact t

structure Dense (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (Z : Finset (Fin 23)) :
    Prop where
  tf : F.CliqueFree 3
  size : Z.card = 10
  reg : ∀ i ∈ Z, hits F i Z = 4
  small : ∀ I ⊆ Z, indep F I → I.card ≤ 4

lemma Dense.below (h : Dense F Z) (sub : I ⊆ Z) (size : I.card = 4) (f : indep F I) :
    mass F (Z \ I) (Z \ I) = 8 ∧
    ∀ i ∈ Z \ I, hits F i (Z \ I) = 0 ∨ hits F i (Z \ I) = 2 := by
  let J := Z \ I
  have c : J.card = 6 := by rw [show J = Z \ I from rfl,card_sdiff_of_subset sub,h.size,size]
  have r : J ⊆ Z := sdiff_subset
  have m : mass F J J = 8 := by
    have d := ind_account F sub f
    have n : mass F I Z = I.card * 4 := exact_mass fun _ ai => h.reg _ (sub ai)
    rw [n,exact_mass h.reg,size,h.size] at d
    unfold J
    omega
  have p : ∀ i ∈ J, ∀ j ∈ J, F.Adj i j → 4 ≤ hits F i J + hits F j J := by
    intro i hi j hj e
    have a := intersect_add F i sub
    have b := intersect_add F j sub
    rw [h.reg _ (r hi)] at a
    rw [h.reg _ (r hj)] at b
    have q := meet_bound F h.tf I e
    change hits F i I + hits F j I ≤ I.card at q
    unfold J
    omega
  have ub : ∀ i ∈ J, hits F i J ≤ 2 := by
    intro i hi
    by_contra! no
    have t := remove_one F hi
    have w : mass F (J \ {i}) (J \ {i}) ≤ 2 := by omega
    by_cases q : mass F (J \ {i}) (J \ {i}) = 0
    · have l := h.small _ (sdiff_subset.trans r) (no_edges q)
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hi),c,card_singleton] at l
      omega
    obtain ⟨u,hu,v,hv,e⟩ := edge_exists (Nat.pos_of_ne_zero q)
    have a := intersect_add F u (singleton_subset_iff.mpr hi)
    have b := intersect_add F v (singleton_subset_iff.mpr hi)
    have g := one_edge w hu hv e
    have z := triangle_adjust h.tf e i
    have d := p u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 e
    omega
  refine ⟨m,?_⟩
  change ∀ i ∈ J, hits F i J = 0 ∨ hits F i J = 2
  intro i hi
  by_cases q : hits F i J = 0
  · exact Or.inl q
  obtain ⟨j,hj,e⟩ := hit_edge F (Nat.pos_of_ne_zero q)
  have d := p i hi j hj ((F.mem_neighborFinset _ _).mp e)
  have := ub i hi
  have := ub j hj
  omega

abbrev copies (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (Z C I : Finset (Fin 23)) := C.filter fun i => traceOn F i Z = I

lemma Dense.copies (h : Dense F Z) (sub : I ⊆ Z) (size : I.card = 4) (f : indep F I) :
    2 ≤ (NearCase.copies F Z Z I).card := by
  let J := Z \ I
  let K := J.filter fun i => hits F i J = 0
  have c : J.card = 6 := by rw [show J = Z \ I from rfl,card_sdiff_of_subset sub,h.size,size]
  have r : K ⊆ J := filter_subset _ _
  have s : J ⊆ Z := sdiff_subset
  have t : K ⊆ NearCase.copies F Z Z I := by
    intro i hi
    have iz := s (r hi)
    refine mem_filter.mpr ⟨iz,?_⟩
    have n : hits F i J = 0 := (mem_filter.mp hi).2
    have a : traceOn F i Z ⊆ I := by
      intro j hj
      by_contra miss
      exact (zero_iff F i J).mp n j
        (mem_sdiff.mpr ⟨(mem_trace.mp hj).2,miss⟩) (mem_trace.mp hj).1
    exact eq_of_subset_of_card_le a (le_of_eq (size.trans (h.reg _ iz).symm))
  obtain ⟨e,b⟩ := h.below sub size f
  have d : mass F (J \ K) J = (J \ K).card * 2 := by
    apply exact_mass
    intro i hi
    obtain ⟨ij,ik⟩ := mem_sdiff.mp hi
    exact (b i ij).resolve_left (fun q => ik (mem_filter.mpr ⟨ij,q⟩))
  have a := msplit F J r
  change mass F J J = 8 at e
  have := card_split r
  have := card_le_card t
  omega

lemma sum_copies (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (Z C : Finset (Fin 23)) :
    (∑ i ∈ C, (copies F Z Z (traceOn F i Z)).card) =
      ∑ i ∈ Z, (copies F Z C (traceOn F i Z)).card := by
  calc
    _ = ∑ i ∈ C, ∑ j ∈ Z, if traceOn F j Z = traceOn F i Z then 1 else 0 :=
      sum_congr rfl fun _ _ => sum_top.symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      have a : (∑ j ∈ C, if traceOn F j Z = traceOn F i Z then 1 else 0) =
          (copies F Z C (traceOn F i Z)).card := sum_top
      rw [← a]
      refine sum_congr rfl fun j _ => ?_
      simp only [eq_comm]

lemma Solo.not_dense (h : Solo F H C P Z x y) (a : H.card = 3)
    (b : ∀ I ⊆ Z, indep F I → I.card ≤ 4) : False := by
  have v : ∀ i ∈ C ∪ P, hits F i Z = 4 := by
    intro i hi
    have q := h.uniform (fun U s f => by have := b U s f; omega) hi
    omega
  have size := h.za
  have m := h.outer_sum
  rw [exact_mass v,h.sz10] at m
  have n := h.stats.2.1
  have l := h.lo
  have w : Dense F Z := by
    refine ⟨h.tf,by omega,?_,b⟩
    intro i hi
    exact eq_at_bound (fun _ q => h.single q)
      (show Z.card * 4 ≤ mass F Z Z by omega) hi
  have low : (C.card * 2) ≤ ∑ i ∈ C, (copies F Z Z (traceOn F i Z)).card := by
    apply floor_sum
    intro i hi
    exact w.copies inter_subset_right (v i (mem_union_left _ hi)) (trace_ind h.tf i Z)
  have hi : (∑ i ∈ Z, (copies F Z C (traceOn F i Z)).card) ≤ Z.card * 1 := by
    apply cap_sum
    intro i iz
    let I := traceOn F i Z
    let U := copies F Z C I
    have sub : I ⊆ Z := inter_subset_right
    have p := h.credit sub (trace_ind h.tf i Z) (show U ⊆ C from filter_subset _ _)
      (fun _ q => (mem_filter.mp q).2)
    have c : I.card = 4 := w.reg i iz
    have q : mass F I Z = I.card * 4 := exact_mass fun _ hz => w.reg _ (sub hz)
    rw [q,c,a] at p
    change U.card ≤ 1
    omega
  rw [sum_copies,h.ca] at low
  omega

lemma mass_min (hi : i ∈ S) (hj : j ∈ S) (e : F.Adj i j) :
    2 ≤ mass F S S := by
  have := hit_pos e hj
  have := remove_one F hi
  omega

lemma degree_rest (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (s : I ⊆ Z) (f : indep F I) :
    2 * mass F (Z \ I) Z = mass F Z Z + mass F (Z \ I) (Z \ I) := by
  have := ind_account F s f
  have := msplit F Z s
  omega

lemma Solo.other_five (h : Solo F H C P Z x y) (a : H.card = 3)
    (s : I ⊆ Z) (f : indep F I) (b : I.card = 5) : indep F (Z \ I) := by
  let J := Z \ I
  have j : J ⊆ Z := sdiff_subset
  have c : J.card = 5 := by
    have := h.za
    rw [show J = Z \ I from rfl,card_sdiff_of_subset s,b]
    omega
  have up : ∀ i ∈ J, hits F i Z ≤ 4 := fun _ hi => h.single (j hi)
  have pay : mass F J Z ≤ J.card * 4 := cap_sum up
  have lo := h.stats.1
  have m : 2 * mass F J Z = mass F Z Z + mass F J J := degree_rest F s f
  intro i hi l hl e
  have r : 2 ≤ mass F J J := mass_min hi hl e
  have p := one_edge (show mass F J J ≤ 2 by omega) hi hl e
  have tt : ∀ u ∈ J, hits F u Z = 4 := fun _ q => eq_at_bound up (by
    change J.card * 4 ≤ mass F J Z
    omega) q
  have q := intersect_add F i s
  have w := intersect_add F l s
  rw [tt i hi] at q
  rw [tt l hl] at w
  have d := meet_bound F h.tf I e
  change hits F i I + hits F l I ≤ I.card at d
  change hits F i I + hits F i J = _ at q
  change hits F l I + hits F l J = _ at w
  omega

lemma Solo.side_mass (h : Solo F H C P Z x y) (s : I ⊆ Z)
    (f : indep F I) (g : indep F (Z \ I)) :
    2 * mass F I Z = mass F Z Z ∧ 19 ≤ mass F I Z := by
  have p := ind_account F s f
  rw [mass_zero F g] at p
  have := h.stats.1
  omega

lemma Solo.overlap (h : Solo F H C P Z x y) (n : H.card = 3)
    (s : I ⊆ Z) (f : indep F I) (c : I.card = 5) :
    (copies F Z C I).card ≤ 1 := by
  let U := copies F Z C I
  have a := h.credit s f (show U ⊆ C from filter_subset _ _)
    (fun _ q => (mem_filter.mp q).2)
  rw [c,n] at a
  change U.card ≤ 1
  have := h.side_mass s f (h.other_five n s f c)
  omega

lemma Solo.mixed (h : Solo F H C P Z x y) (si : I ⊆ Z) (sj : J ⊆ Z)
    (ci : I.card = 5) (cj : J.card = 5)
    (b : 19 ≤ mass F I J) (f : indep F T)
    (p : 0 < (T ∩ I).card) (q : 0 < (T ∩ J).card) :
    (T ∩ J).card ≤ 2 ∧ (2 ≤ (T ∩ I).card → (T ∩ J).card ≤ 1) := by
  let U := T ∩ I
  let V := T ∩ J
  have u : U ⊆ I := inter_subset_right
  have v : V ⊆ J := inter_subset_right
  have z : mass F U V = 0 := no_mass (fun _ a _ c =>
    f _ (mem_inter.mp a).1 _ (mem_inter.mp c).1)
  have a : mass F (I \ U) J ≤ (I \ U).card * 4 :=
    cap_sum fun _ t => (hit_mono F sj).trans (h.single (si (mem_sdiff.mp t).1))
  have g := msplit F J u
  have w := msplit' F U v
  have l := mass_le F U (J \ V)
  have c := card_split u
  have d := card_split v
  change 0 < U.card at p
  change 0 < V.card at q
  change V.card ≤ 2 ∧ (2 ≤ U.card → V.card ≤ 1)
  constructor
  · by_contra! no
    have := Nat.mul_le_mul_left U.card (show (J \ V).card ≤ 2 by omega)
    omega
  intro hi
  by_contra! no
  have := Nat.mul_le_mul_left U.card (show (J \ V).card ≤ 3 by omega)
  omega

lemma Solo.only_three (h : Solo F H C P Z x y) (n : H.card = 3)
    (s : I ⊆ Z) (f : indep F I) (ci : I.card = 5)
    (hi : i ∈ C) (a : traceOn F i Z ≠ I) (b : traceOn F i Z ≠ Z \ I) :
    hits F i Z ≤ 3 := by
  let J := Z \ I
  let T := traceOn F i Z
  have tz : T ⊆ Z := inter_subset_right
  have t : J ⊆ Z := sdiff_subset
  have g : indep F J := h.other_five n s f ci
  have cj : J.card = 5 := by
    have := h.za
    rw [show J = Z \ I from rfl,card_sdiff_of_subset s,ci]
    omega
  have p : 0 < (T ∩ I).card := by
    by_contra! no
    apply b
    apply h.pure hi t g
    intro l hl
    exact mem_sdiff.mpr ⟨tz hl,fun w => no.not_gt (card_pos.mpr ⟨l,mem_inter.mpr ⟨hl,w⟩⟩)⟩
  have q : 0 < (T ∩ J).card := by
    by_contra! no
    apply a
    apply h.pure hi s f
    intro l hl
    by_contra w
    exact no.not_gt (card_pos.mpr ⟨l,mem_inter.mpr ⟨hl,mem_sdiff.mpr ⟨tz hl,w⟩⟩⟩)
  have m : 19 ≤ mass F I J := by
    rw [show J = Z \ I from rfl,indep_cross F s f]
    exact (h.side_mass s f g).2
  have u := h.mixed s t ci cj m (trace_ind h.tf i Z) p q
  rw [sym_mass] at m
  have v := h.mixed t s cj ci m (trace_ind h.tf i Z) q p
  have j : T \ I = T ∩ J := by
    ext l
    simp only [J,mem_inter,mem_sdiff]
    exact ⟨fun z => ⟨z.1,tz z.1,z.2⟩,fun z => ⟨z.1,z.2.2⟩⟩
  have c := card_inter_add_card_sdiff T I
  rw [j] at c
  change T.card ≤ 3
  change (T ∩ J).card ≤ 2 ∧ (2 ≤ (T ∩ I).card → (T ∩ J).card ≤ 1) at u
  change (T ∩ I).card ≤ 2 ∧ (2 ≤ (T ∩ J).card → (T ∩ I).card ≤ 1) at v
  omega

lemma Solo.just_two (h : Solo F H C P Z x y) : H.card = 2 := by
  have b := h.range
  by_contra no
  have a : H.card = 3 := by omega
  obtain ⟨I,s,f,ci⟩ : ∃ I ⊆ Z, indep F I ∧ I.card = 5 := by
    by_contra! none
    apply h.not_dense a
    intro I s f
    have := h.zi s f
    have := none I s f
    omega
  have g := h.other_five a s f ci
  have cj : (Z \ I).card = 5 := by
    have := h.za
    rw [card_sdiff_of_subset s,ci]
    omega
  let U := copies F Z C I ∪ copies F Z C (Z \ I)
  have size : U.card ≤ 2 :=
    (card_union_le _ _).trans (Nat.add_le_add (h.overlap a s f ci)
      (h.overlap a sdiff_subset g cj))
  have sub : U ⊆ C := union_subset (filter_subset _ _) (filter_subset _ _)
  have m : mass F U Z ≤ U.card * 5 := by
    apply cap_sum
    intro i _
    have := h.tcap i
    omega
  have n : mass F (C \ U) Z ≤ (C \ U).card * 3 := by
    apply cap_sum
    intro i hi
    obtain ⟨ic,nu⟩ := mem_sdiff.mp hi
    exact h.only_three a s f ci ic
      (fun p => nu (mem_union_left _ (mem_filter.mpr ⟨ic,p⟩)))
      (fun p => nu (mem_union_right _ (mem_filter.mpr ⟨ic,p⟩)))
  have l := msplit F Z sub
  have t := card_split sub
  rw [h.ca] at t
  have := h.tcap x
  have := h.tcap y
  have := h.stats.2.2.2
  omega

/- There are now two high vertices and nineteen edges on eleven
   residual vertices. L and R will be the disjoint traces of x,y. -/
lemma Solo.numbers (h : Solo F H C P Z x y) :
    Z.card = 11 ∧ mass F Z Z = 38 ∧ F.edgeFinset.card = 88 ∧
    mass F C Z + hits F x Z + hits F y Z = 50 := by
  have a := h.just_two
  have b := h.za
  obtain ⟨p,q,d,_⟩ := h.stats
  have m := h.outer_sum
  have e := h.price.2
  rw [h.priceP] at e
  have c := h.lo
  have s : mass F (C ∪ P) Z = mass F C Z + (hits F x Z + hits F y Z) := by
    rw [mass_join F h.cp,h.pp]
    exact congrArg (fun t => mass F C Z + t) (sum_pair h.xy.ne (f := fun i => hits F i Z))
  have z : (∑ j ∈ Z, F.degree j) ≤ Z.card * 8 := cap_sum fun _ hi => h.small_v hi
  omega

lemma Solo.z8 (h : Solo F H C P Z x y) (hi : i ∈ Z) : F.degree i = 8 :=
  h.zfull (by rw [h.numbers.2.1,h.just_two]) hi

lemma Solo.inc (h : Solo F H C P Z x y) (hi : i ∈ Z) :
    hits F i C + hits F i {x} + hits F i {y} + hits F i Z = 8 := by
  have p := h.split_v i
  have v : hits F i P = hits F i {x} + hits F i {y} := by
    have d : Disjoint ({x} : Finset (Fin 23)) {y} := by simp [h.xy.ne]
    rw [← hit_join F i d,h.pp,singleton_union]
  rw [v,h.dep hi,h.z8 hi] at p
  omega

lemma Solo.three_cols (h : Solo F H C P Z x y) (hi : i ∈ Z) :
    3 ≤ hits F i C := by
  have := h.inc hi
  have m : hits F i {x} + hits F i {y} ≤ 1 := by
    have b := triangle_adjust h.tf h.xy i
    have ex : hits F x {i} = hits F i {x} := by
      have q := sym_mass F {x} {i}
      simpa only [mass,sum_singleton] using q
    have ey : hits F y {i} = hits F i {y} := by
      have q := sym_mass F {y} {i}
      simpa only [mass,sum_singleton] using q
    rwa [ex,ey] at b
  have := h.single hi
  omega

lemma Solo.side_row (h : Solo F H C P Z x y) (hi : i ∈ traceOn F x Z) :
    hits F i C + hits F i Z = 7 := by
  obtain ⟨e,iz⟩ := mem_trace.mp hi
  have m := h.inc iz
  have s : hits F i {y} = 0 := (zero_iff F _ _).mpr (by simpa using common_free h.tf e h.xy)
  rw [hit_one e.symm,s] at m
  omega

lemma Solo.positive (h : Solo F H C P Z x y) (hi : i ∈ Z) : 0 < hits F i Z := by
  by_contra! no
  have n := Nat.eq_zero_of_le_zero no
  have a : ∀ j ∈ C, F.Adj i j := by
    intro j hj
    by_contra miss
    obtain ⟨u,hu,e⟩ := h.maximal hj hi (fun e => miss e.symm)
    exact (zero_iff F i _).mp n u (mem_trace.mp hu).2 e
  have b := full_hits.mpr a
  rw [h.ca] at b
  have m := h.split_v i
  rw [b,h.z8 hi] at m
  have p : hits F i P = 0 := by omega
  have ne : i ≠ x := fun e => h.xz (e ▸ hi)
  obtain ⟨j,e,f⟩ := h.sat i x ne ((zero_iff F i P).mp p x h.xp)
  by_cases q : j ∈ C ∪ P
  · rcases mem_union.mp q with c|c
    · exact h.noC c (mem_union_right _ h.xp) f.symm
    exact (zero_iff F i P).mp p j c e
  have r := mem_compl.mpr q
  rw [← h.side] at r
  rcases mem_union.mp r with c|c
  · exact h.noh hi c e
  exact (zero_iff F i Z).mp n j c e

lemma Solo.lower (h : Solo F H C P Z x y) (hi : i ∈ Z) : 2 ≤ hits F i Z := by
  obtain ⟨j,hj,e⟩ := hit_edge F (h.positive hi)
  have p := meet_bound F h.tf C ((F.mem_neighborFinset _ _).mp e)
  change hits F i C + hits F j C ≤ C.card at p
  rw [h.ca] at p
  have c := h.three_cols hj
  have m := h.inc hi
  have b : hits F i {x} + hits F i {y} ≤ 1 := by
    have u := triangle_adjust h.tf h.xy i
    have a := sym_mass F {x} {i}
    have d := sym_mass F {y} {i}
    simp only [mass,sum_singleton] at a d
    rwa [a,d] at u
  omega

variable {L : Finset (Fin 23)}

/- Suppose no six independent vertices can be found in Z. Then x,y
   touch disjoint five-sets L,R and w is the single remaining vertex. -/
structure Five (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H C P Z L R : Finset (Fin 23)) (x y w : Fin 23) : Prop
    extends Solo F H C P Z x y where
  left : L = traceOn F x Z
  rightSide : R = traceOn F y Z
  cl : L.card = 5
  cr : R.card = 5
  d : Disjoint L R
  all5 : ∀ i ∈ C, hits F i Z = 5
  wr : w ∈ Z
  out : w ∉ L ∪ R
  cover : L ∪ R ∪ {w} = Z

lemma Solo.make5 (h : Solo F H C P Z x y)
    (a : ∀ I ⊆ Z, indep F I → I.card ≤ 5) :
    ∃ (L R : Finset (Fin 23)) (w : Fin 23), Five F H C P Z L R x y w := by
  let L := traceOn F x Z
  let R := traceOn F y Z
  have t : ∀ i ∈ C ∪ P, hits F i Z = 5 := by
    intro i hi
    have u := h.uniform (fun U s f => by rw [h.just_two]; have := a U s f; omega) hi
    rw [h.just_two] at u
    omega
  have cl : L.card = 5 := t x (mem_union_right _ h.xp)
  have cr : R.card = 5 := t y (mem_union_right _ h.yp)
  have d : Disjoint L R := traces_disjoint h.tf h.xy Z
  have s : L ∪ R ⊆ Z := union_subset inter_subset_right inter_subset_right
  have b : (Z \ (L ∪ R)).card = 1 := by
    rw [card_sdiff_of_subset s,card_union_of_disjoint d,h.numbers.1,cl,cr]
  obtain ⟨w,eq⟩ := card_eq_one.mp b
  have p := mem_sdiff.mp (show w ∈ Z \ (L ∪ R) by rw [eq]; exact mem_singleton_self _)
  exact ⟨L,R,w,h,rfl,rfl,cl,cr,d,(fun _ i => t _ (mem_union_left _ i)),p.1,p.2,
    by rw [← eq,union_sdiff_of_subset s]⟩

lemma Five.rev {w} (h : Five F H C P Z L R x y w) : Five F H C P Z R L y x w :=
  ⟨h.toSolo.rev,h.rightSide,h.left,h.cr,h.cl,h.d.symm,h.all5,h.wr,
    by rw [union_comm]; exact h.out,by rw [union_comm R L]; exact h.cover⟩

lemma Five.lz {w} (h : Five F H C P Z L R x y w) : L ⊆ Z := by
  rw [h.left]
  exact inter_subset_right

lemma Five.li {w} (h : Five F H C P Z L R x y w) : indep F L := by
  rw [h.left]
  exact trace_ind h.tf x Z

lemma Five.notW {w} (h : Five F H C P Z L R x y w) : w ∉ L :=
  fun a => h.out (mem_union_left _ a)

lemma Five.dW {w} (h : Five F H C P Z L R x y w) : Disjoint (L ∪ R) {w} :=
  disjoint_left.mpr fun _ a b => h.out (mem_singleton.mp b ▸ a)

lemma Five.expensive {w} (h : Five F H C P Z L R x y w)
    (s : U ⊆ R) (a : ∀ i ∈ U, hits F i Z = 4) : U.card ≤ 2 := by
  have b : 7 ≤ F.degree x := by
    have c := h.split_v x
    have p : hits F x Z = 5 := (congrArg Finset.card h.left.symm).trans h.cl
    have e := hit_pos h.xy h.yp
    obtain ⟨i,hi,eq⟩ := h.nx
    have m : x ∈ F.neighborFinset i := by rw [eq]; simp
    have g := hit_pos ((F.mem_neighborFinset _ _).mp m).symm hi
    omega
  have c : (∑ i ∈ C, F.degree i) = C.card * 7 := trace_sum fun i hi => by
    rw [h.coldeg hi,h.all5 i hi,h.just_two]
  have pay : 63 ≤ ∑ i ∈ C ∪ {x}, F.degree i := by
    rw [sum_union (by simp [h.xc] : Disjoint C {x}),sum_singleton,c,h.ca]
    omega
  have t : Disjoint (C ∪ {x}) U := by
    refine disjoint_left.mpr fun i hi u => h.inactive (h.rev.lz (s u)) ?_
    exact union_subset_union (Subset.refl C) (singleton_subset_iff.mpr h.xp) hi
  have cost := move_bound F _ (h.high h.nx).2.2 h.cut ∅ U (empty_subset _) t
  simp only [inter_empty,card_empty,mul_zero,add_zero,sum_empty] at cost
  have d : (∑ i ∈ U, F.degree i) = U.card * 8 :=
    trace_sum fun _ m => h.z8 (h.rev.lz (s m))
  have g : mass F U (C ∪ {x}) = U.card * 3 := by
    apply exact_mass
    intro i hi
    have q : i ∈ traceOn F y Z := by rw [← h.rightSide]; exact s hi
    have m := h.toSolo.rev.side_row q
    rw [a i hi] at m
    have e : hits F i {x} = 0 := (zero_iff F _ _).mpr (by
      simpa using common_free h.tf (mem_trace.mp q).1 h.xy.symm)
    rw [hit_join F i (by simp [h.xc] : Disjoint C {x}),e]
    omega
  rw [sum_add_distrib,inside_zero F U (free_part h.rev.li s),← mul_sum,
    h.numbers.2.2.1,d] at cost
  unfold mass hits at g
  omega

lemma Five.maxR {w} (h : Five F H C P Z L R x y w) :
    mass F R Z ≤ 17 ∧ (mass F R Z = 17 → ∀ i ∈ R, 3 ≤ hits F i Z) := by
  let D := R.filter fun i => hits F i Z = 4
  have cap : D.card ≤ 2 := h.expensive (filter_subset _ _) (fun _ q => (mem_filter.mp q).2)
  let f (i : Fin 23) := 3 + if hits F i Z = 4 then 1 else 0
  have b : ∀ i ∈ R, hits F i Z ≤ f i := by
    intro i hi
    have := h.single (h.rev.lz hi)
    unfold f
    split <;> omega
  have t : (∑ i ∈ R, f i) ≤ 17 := by
    unfold f
    rw [sum_add_distrib,sum_const,smul_eq_mul,h.cr,sum_top]
    change 5 * 3 + D.card ≤ 17
    omega
  refine ⟨(sum_le_sum b).trans t,?_⟩
  intro eq i hi
  by_contra! no
  have p : hits F i Z < f i := by unfold f; omega
  have d : mass F R Z < ∑ j ∈ R, f j := sum_lt_sum b ⟨i,hi,p⟩
  omega

lemma Five.seventeen {w} (h : Five F H C P Z L R x y w) :
    mass F L Z = 17 ∧ mass F R Z = 17 ∧ hits F w Z = 4 := by
  have p : mass F (L ∪ R ∪ {w}) Z = 38 := by rw [h.cover,h.numbers.2.1]
  rw [mass_join F h.dW,mass_join F h.d,show mass F {w} Z = hits F w Z from sum_singleton _ _] at p
  have := h.maxR.1
  have := h.rev.maxR.1
  have := h.single h.wr
  omega

lemma Five.opposite {w} (h : Five F H C P Z L R x y w) (hi : i ∈ L) :
    hits F i R + hits F i {w} = hits F i Z ∧ 3 ≤ hits F i Z := by
  have a : hits F i (L ∪ R ∪ {w}) = hits F i Z := by rw [h.cover]
  rw [hit_join F i h.dW,hit_join F i h.d,indep_hits F h.li hi,zero_add] at a
  exact ⟨a,h.rev.maxR.2 h.seventeen.1 i hi⟩

lemma Five.away {w} (h : Five F H C P Z L R x y w) :
    hits F w L = 2 := by
  have p (x : Fin 23) (hx : x ∈ L) := (h.opposite hx).1
  have q : mass F L R + hits F w L = 17 := by
    have a : mass F L R + mass F L {w} = mass F L Z := by
      unfold mass
      rw [← sum_add_distrib]
      exact sum_congr rfl p
    rw [sym_mass F L {w},show mass F {w} L = hits F w L from sum_singleton _ _,h.seventeen.1] at a
    exact a
  have r : mass F R L + hits F w R = 17 := by
    have a : mass F R L + mass F R {w} = mass F R Z := by
      unfold mass
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i hi => (h.rev.opposite hi).1)
    rw [sym_mass F R {w},show mass F {w} R = hits F w R from sum_singleton _ _,h.seventeen.2.1] at a
    exact a
  rw [sym_mass F R L] at r
  have a : hits F w (L ∪ R ∪ {w}) = 4 := by rw [h.cover,h.seventeen.2.2]
  rw [hit_join F w h.dW,hit_join F w h.d,
    show hits F w {w} = 0 from (zero_iff F _ _).mpr (by simp)] at a
  omega

lemma Five.fourCols {w} (h : Five F H C P Z L R x y w) :
    hits F w C = 4 := by
  have p := h.inc h.wr
  have a : ¬ F.Adj w x := fun e => h.notW (by
    rw [h.left]
    exact mem_trace.mpr ⟨e.symm,h.wr⟩)
  have b : ¬ F.Adj w y := fun e => h.rev.notW (by
    rw [h.rightSide]
    exact mem_trace.mpr ⟨e.symm,h.wr⟩)
  rw [show hits F w {x} = 0 from (zero_iff F _ _).mpr (by simpa using a),
    show hits F w {y} = 0 from (zero_iff F _ _).mpr (by simpa using b),h.seventeen.2.2] at p
  omega

/- The two sums of seventeen imply that w sees exactly two vertices
   on each side. Any column through w has two other points on each
   side, so two such columns must coincide. -/
lemma Five.trace_avoid {w} (h : Five F H C P Z L R x y w) (a : F.Adj i w) :
    traceOn F i L ⊆ L \ traceOn F w L := trace_subset a h.tf L

lemma Five.atMost {w} (h : Five F H C P Z L R x y w) (a : F.Adj i w) :
    hits F i L ≤ 3 := by
  have b := card_le_card (h.trace_avoid a)
  rw [card_sdiff_of_subset inter_subset_right] at b
  change hits F i L ≤ L.card - hits F w L at b
  rw [h.cl,h.away] at b
  exact b

lemma Five.large {w} (h : Five F H C P Z L R x y w)
    (a : F.Adj i w) (p : j ∈ traceOn F i L) : 3 ≤ hits F j R := by
  obtain ⟨e,jl⟩ := mem_trace.mp p
  have zero : hits F j {w} = 0 := (zero_iff F _ _).mpr (by simpa using common_free h.tf e a)
  have := h.opposite jl
  omega

lemma Five.each {w} (h : Five F H C P Z L R x y w) (hi : i ∈ C) (a : F.Adj i w) :
    hits F i L = 2 := by
  have t : hits F i (L ∪ R ∪ {w}) = 5 := by rw [h.cover,h.all5 i hi]
  rw [hit_join F i h.dW,hit_join F i h.d,hit_one a] at t
  have := h.atMost a
  have := h.rev.atMost a
  obtain ⟨j,hj,b⟩ := hit_edge F (by omega : 0 < hits F i L)
  obtain ⟨l,hl,c⟩ := hit_edge F (by omega : 0 < hits F i R)
  have p := h.large a (mem_inter.mpr ⟨b,hj⟩)
  have q := h.rev.large a (mem_inter.mpr ⟨c,hl⟩)
  have u := meet_bound F h.tf R ((F.mem_neighborFinset _ _).mp b)
  have v := meet_bound F h.tf L ((F.mem_neighborFinset _ _).mp c)
  change hits F i R + hits F j R ≤ R.card at u
  change hits F i L + hits F l L ≤ L.card at v
  rw [h.cl] at v
  rw [h.cr] at u
  omega

lemma Five.fixed {w} (h : Five F H C P Z L R x y w)
    (hi : i ∈ C) (a : F.Adj i w) (p : j ∈ traceOn F i L) :
    traceOn F i R = R \ traceOn F j R := by
  apply trace_comp h.tf (mem_trace.mp p).1
  have q := meet_bound F h.tf R (mem_trace.mp p).1
  change hits F i R + hits F j R ≤ R.card at q
  rw [h.rev.each hi a,h.cr] at q ⊢
  have := h.large a p
  omega

lemma intersect_of_card (s : X ⊆ U) (t : Y ⊆ U) (lt : U.card < X.card + Y.card) :
    ∃ i ∈ X, i ∈ Y := by
  by_contra! no
  have d := disjoint_left.mpr (show ∀ ⦃i⦄, i ∈ X → i ∈ Y → False from
    fun i a b => no i a b)
  have m := card_le_card (union_subset s t)
  rw [card_union_of_disjoint d] at m
  omega

lemma Five.agree {w} (h : Five F H C P Z L R x y w)
    (hi : i ∈ C) (a : F.Adj i w) (hj : j ∈ C) (b : F.Adj j w) :
    traceOn F i R = traceOn F j R := by
  have e : (L \ traceOn F w L).card = 3 := by
    rw [card_sdiff_of_subset inter_subset_right]
    change L.card - hits F w L = 3
    rw [h.cl,h.away]
  obtain ⟨t,u,v⟩ := intersect_of_card (h.trace_avoid a) (h.trace_avoid b)
    (by change _ < hits F i L + hits F j L; rw [h.each hi a,h.each hj b,e]; decide)
  exact (h.fixed hi a u).trans (h.fixed hj b v).symm

lemma Five.same {w} (h : Five F H C P Z L R x y w)
    (hi : i ∈ C) (a : F.Adj i w) (hj : j ∈ C) (b : F.Adj j w) :
    traceOn F i Z = traceOn F j Z := by
  have q (t : Fin 23) (e : F.Adj t w) : traceOn F t Z =
      traceOn F t L ∪ traceOn F t R ∪ {w} := by
    have d : traceOn F t {w} = {w} :=
      inter_eq_right.mpr (singleton_subset_iff.mpr ((F.mem_neighborFinset _ _).mpr e))
    rw [← h.cover]
    unfold traceOn at d ⊢
    rw [inter_union_distrib_left,inter_union_distrib_left,d]
  rw [q i a,q j b,h.agree hi a hj b,h.rev.agree hi a hj b]

lemma Five.impossible {w} (h : Five F H C P Z L R x y w) : False := by
  let U := traceOn F w C
  have n : U.card = 4 := h.fourCols
  have s : U ⊆ C := inter_subset_right
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < U.card)
  let I := traceOn F i Z
  have c : I.card = 5 := h.all5 i (s hi)
  have f : ∀ j ∈ U, traceOn F j Z = I := fun j hj =>
    h.same (s hj) (mem_trace.mp hj).1.symm (s hi) (mem_trace.mp hi).1.symm
  have q := h.credit (show I ⊆ Z from inter_subset_right) (trace_ind h.tf i Z) s f
  rw [n,c,h.just_two,h.numbers.2.1] at q
  have m : I.card * 3 ≤ mass F I Z := by
    apply floor_sum
    intro j hj
    have jz := (mem_trace.mp hj).2
    rw [← h.cover] at jz
    rcases mem_union.mp jz with a|a
    · rcases mem_union.mp a with b|b
      · exact (h.opposite b).2
      exact (h.rev.opposite b).2
    rw [mem_singleton.mp a,h.seventeen.2.2]
    decide
  omega

lemma Solo.six (h : Solo F H C P Z x y) :
    ∃ I ⊆ Z, indep F I ∧ I.card = 6 := by
  by_contra! no
  obtain ⟨L,R,w,f⟩ := h.make5 (by
    intro I s f
    have q := h.zi s f
    rw [h.just_two] at q
    have := no I s f
    omega)
  exact f.impossible

/- If the two singleton traces cover Z, take one of them as the
   independent six-set. This ensures an independent complement in
   that case without any odd-cycle classification. -/
lemma Solo.choose (h : Solo F H C P Z x y) :
    ∃ I ⊆ Z, indep F I ∧ I.card = 6 ∧
      (hits F x Z + hits F y Z = 11 → indep F (Z \ I)) := by
  by_cases a : hits F x Z + hits F y Z = 11
  · let L := traceOn F x Z
    let R := traceOn F y Z
    have d : Disjoint L R := traces_disjoint h.tf h.xy Z
    have s : L ⊆ Z := inter_subset_right
    have t : R ⊆ Z := inter_subset_right
    change L.card + R.card = 11 at a
    have j := eq_of_subset_of_card_le (union_subset s t)
      (by rw [h.numbers.1,card_union_of_disjoint d,a])
    have b : L.card + H.card ≤ 8 := h.tcap x
    have c : R.card + H.card ≤ 8 := h.tcap y
    rw [h.just_two] at b c
    by_cases q : L.card = 6
    · refine ⟨L,s,trace_ind h.tf x Z,q,fun _ => free_part (trace_ind h.tf y Z) ?_⟩
      intro i hi
      obtain ⟨iz,n⟩ := mem_sdiff.mp hi
      rw [← j] at iz
      exact (mem_union.mp iz).resolve_left n
    refine ⟨R,t,trace_ind h.tf y Z,by omega,fun _ => free_part (trace_ind h.tf x Z) ?_⟩
    intro i hi
    obtain ⟨iz,n⟩ := mem_sdiff.mp hi
    rw [← j] at iz
    exact (mem_union.mp iz).resolve_right n
  obtain ⟨I,s,f,b⟩ := h.six
  exact ⟨I,s,f,b,fun e => False.elim (a e)⟩

structure Six (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H C P Z I J : Finset (Fin 23)) (x y : Fin 23) (f : ℕ) : Prop
    extends Solo F H C P Z x y where
  si : I ⊆ Z
  ci : I.card = 6
  fi : indep F I
  sideJ : J = Z \ I
  cj : J.card = 5
  c : f ≤ 1
  jj : mass F J J = 2 * f
  iz : mass F I Z + f = 19
  jz : mass F J Z = 19 + f
  lowerC : 39 + f ≤ mass F C Z

lemma Solo.make6 (h : Solo F H C P Z x y) :
    ∃ (I J : Finset (Fin 23)) (f : ℕ), Six F H C P Z I J x y f := by
  obtain ⟨I,s,b,n,v⟩ := h.choose
  let J := Z \ I
  have t : J ⊆ Z := sdiff_subset
  have size : J.card = 5 := by
    rw [show J = Z \ I from rfl,card_sdiff_of_subset s,h.numbers.1,n]
  have hi : mass F J Z ≤ J.card * 4 := cap_sum fun _ p => h.single (t p)
  have a : 2 * mass F J Z = mass F Z Z + mass F J J := degree_rest F s b
  have m : mass F J Z + mass F I Z = mass F Z Z := msplit F Z s
  rw [h.numbers.2.1] at a m
  have cap := card_le_card (show traceOn F x Z ∪ traceOn F y Z ⊆ Z from
    union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint (traces_disjoint h.tf h.xy _),h.numbers.1] at cap
  change hits F x Z + hits F y Z ≤ 11 at cap
  have d := h.numbers.2.2.2
  let f := mass F J Z - 19
  refine ⟨I,J,f,h,s,n,b,rfl,size,?_,?_,?_,?_,?_⟩
  · unfold f; omega
  · unfold f; omega
  · unfold f; omega
  · unfold f; omega
  by_cases eq : hits F x Z + hits F y Z = 11
  · have z : mass F J J = 0 := mass_zero F (v eq)
    unfold f
    omega
  unfold f
  omega

variable {f : ℕ}

lemma Six.sj (h : Six F H C P Z I J x y f) : J ⊆ Z := by
  rw [h.sideJ]; exact sdiff_subset

lemma Six.dis (h : Six F H C P Z I J x y f) : Disjoint I J := by
  rw [h.sideJ]; exact disjoint_complement _ _

lemma Six.all (h : Six F H C P Z I J x y f) : I ∪ J = Z := by
  rw [h.sideJ,union_sdiff_of_subset h.si]

lemma Six.row (h : Six F H C P Z I J x y f) (hi : i ∈ I) :
    hits F i J = hits F i Z := by
  have a : hits F i (I ∪ J) = hits F i Z := by rw [h.all]
  rwa [hit_join F i h.dis,indep_hits F h.fi hi,zero_add] at a

lemma Six.lowJ (h : Six F H C P Z I J x y f) (s : U ⊆ J) :
    4 * U.card + f ≤ mass F U Z + 1 := by
  have u : mass F (J \ U) Z ≤ (J \ U).card * 4 :=
    cap_sum fun _ p => h.single (h.sj (mem_sdiff.mp p).1)
  have := msplit F Z s
  have := card_split s
  have := h.jz
  have := h.cj
  omega

lemma Six.massI (h : Six F H C P Z I J x y f)
    (s : U ⊆ J) (a : indep F U) : 4 * U.card ≤ mass F U I + 1 := by
  have u := h.lowJ s
  have b := ind_account F s a
  rw [h.jj] at b
  have e : mass F U Z = mass F U I + mass F U J := by
    conv => lhs; rw [← h.all]
    exact mass_join' F _ h.dis
  omega

lemma Six.toI (h : Six F H C P Z I J x y f) (hj : j ∈ J) : 3 ≤ hits F j I := by
  have m := h.massI (singleton_subset_iff.mpr hj) (by simp [indep])
  rw [card_singleton,show mass F {j} I = hits F j I from sum_singleton _ _] at m
  omega

lemma Six.fourI (h : Six F H C P Z I J x y f) (s : U ⊆ J)
    (a : indep F U) (n : 2 ≤ U.card) : ∃ i ∈ U, hits F i I = 4 := by
  by_contra! no
  have m : mass F U I ≤ U.card * 3 := by
    apply cap_sum
    intro i hi
    have d := (hit_mono F (x := i) h.si).trans (h.single (h.sj (s hi)))
    have := no i hi
    omega
  have := h.massI s a
  omega

lemma Six.norm (h : Six F H C P Z I J x y f) :
    (copies F Z C I).card ≤ 2 + f := by
  let U := copies F Z C I
  have p := h.credit h.si h.fi (show U ⊆ C from filter_subset _ _)
    (fun _ q => (mem_filter.mp q).2)
  rw [h.just_two,h.ci,h.numbers.2.1] at p
  have := h.iz
  have := h.c
  change U.card ≤ 2 + f
  omega

lemma Six.notJ (h : Six F H C P Z I J x y f) (hi : i ∈ C)
    (eq : traceOn F i Z = J) : False := by
  have a : indep F J := by rw [← eq]; exact trace_ind h.tf i Z
  have p := h.credit h.sj a (singleton_subset_iff.mpr hi) (by simpa using eq)
  rw [h.just_two,h.cj,h.numbers.2.1,h.jz,card_singleton] at p
  omega

/- A column of size at least five other than I itself is determined
   by two rows of degree two on I and three rows on J. -/
structure Shape (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (I J A B : Finset (Fin 23)) : Prop where
  sa : A ⊆ I
  sb : B ⊆ J
  ca : A.card = 2
  cb : B.card = 3
  free : indep F (A ∪ B)

lemma forbidden (a : indep F (A ∪ B)) (hi : i ∈ A) :
    traceOn F i J ⊆ J \ B := by
  intro j hj
  obtain ⟨e,jj⟩ := mem_trace.mp hj
  exact mem_sdiff.mpr ⟨jj,fun b => a i (mem_union_left _ hi) j (mem_union_right _ b) e⟩

lemma Six.shape (h : Six F H C P Z I J x y f) (hi : i ∈ C)
    (l : 5 ≤ hits F i Z) (n : traceOn F i Z ≠ I) :
    ∃ A B, Shape F I J A B ∧ traceOn F i Z = A ∪ B := by
  let A := traceOn F i I
  let B := traceOn F i J
  have sa : A ⊆ I := inter_subset_right
  have sb : B ⊆ J := inter_subset_right
  have e : traceOn F i Z = A ∪ B := by
    rw [← h.all]
    exact inter_union_distrib_left _ _ _
  have g : indep F (A ∪ B) := by rw [← e]; exact trace_ind h.tf i Z
  have t : indep F (B ∪ A) := by rw [union_comm]; exact g
  change 5 ≤ (traceOn F i Z).card at l
  rw [e,card_union_of_disjoint (h.dis.mono sa sb)] at l
  have pa : A.Nonempty := by
    by_contra q
    have r := not_nonempty_iff_eq_empty.mp q
    rw [r,empty_union] at e
    rw [r,card_empty] at l
    exact h.notJ hi (e.trans (eq_of_subset_of_card_le sb (by rw [h.cj]; omega)))
  have pb : B.Nonempty := by
    by_contra q
    rw [not_nonempty_iff_eq_empty.mp q,union_empty] at e
    exact n (h.pure hi h.si h.fi (e.subset.trans sa))
  obtain ⟨u,hu⟩ := pa
  obtain ⟨v,hv⟩ := pb
  have b : B.card ≤ 3 := by
    have r : hits F u J ≤ (J \ B).card := card_le_card (forbidden g hu)
    rw [h.row (sa hu),card_sdiff_of_subset sb,h.cj] at r
    have := h.lower (h.si (sa hu))
    omega
  have a : A.card ≤ 3 := by
    have r : hits F v I ≤ (I \ A).card := card_le_card (forbidden t hv)
    rw [card_sdiff_of_subset sa,h.ci] at r
    have := h.toI (sb hv)
    omega
  obtain ⟨z,hz,d⟩ := h.fourI sb (free_part g subset_union_right) (by omega)
  have r : hits F z I ≤ (I \ A).card := card_le_card (forbidden t hz)
  rw [d,card_sdiff_of_subset sa,h.ci] at r
  exact ⟨A,B,⟨sa,sb,by omega,by omega,g⟩,e⟩

lemma Six.lowPair (h : Six F H C P Z I J x y f) (s : Shape F I J A B)
    (hi : i ∈ A) : hits F i Z = 2 ∧ traceOn F i J = J \ B := by
  have t := forbidden (J := J) s.free hi
  have d : hits F i J ≤ (J \ B).card := card_le_card t
  have c : (J \ B).card = 2 := by rw [card_sdiff_of_subset s.sb,h.cj,s.cb]
  have z := h.lower (h.si (s.sa hi))
  rw [h.row (s.sa hi)] at d
  exact ⟨by omega,eq_of_subset_of_card_le t (by
    change _ ≤ hits F i J
    rw [h.row (s.sa hi)]
    omega)⟩

lemma cancel_sdiff (sa : A ⊆ I) (sb : B ⊆ I) (e : I \ A = I \ B) : A = B := by
  ext i
  constructor
  · intro p
    by_contra n
    have q := mem_sdiff.mpr ⟨sa p,n⟩
    rw [← e] at q
    exact (mem_sdiff.mp q).2 p
  intro p
  by_contra n
  have q := mem_sdiff.mpr ⟨sb p,n⟩
  rw [e] at q
  exact (mem_sdiff.mp q).2 p

lemma Six.same (h : Six F H C P Z I J x y f) (s : Shape F I J A B)
    (t : Shape F I J U V) : A ∪ B = U ∪ V := by
  have q : ∃ i ∈ A, i ∈ U := by
    by_contra! n
    have d : Disjoint A U := disjoint_left.mpr (fun _ p => n _ p)
    have a := union_subset s.sa t.sa
    have r : mass F (A ∪ U) Z = (A ∪ U).card * 2 := by
      apply exact_mass
      intro i hi
      rcases mem_union.mp hi with p|p
      · exact (h.lowPair s p).1
      · exact (h.lowPair t p).1
    have b : mass F (I \ (A ∪ U)) Z ≤ (I \ (A ∪ U)).card * 4 :=
      cap_sum fun _ p => h.single (h.si (mem_sdiff.mp p).1)
    have := msplit F Z a
    have := card_split a
    have := card_union_of_disjoint d
    have := s.ca
    have := t.ca
    have := h.iz
    have := h.ci
    have := h.c
    omega
  obtain ⟨i,p,r⟩ := q
  have a := cancel_sdiff s.sb t.sb ((h.lowPair s p).2.symm.trans (h.lowPair t r).2)
  subst V
  obtain ⟨j,hj,b⟩ := h.fourI s.sb (free_part s.free subset_union_right) (by rw [s.cb];decide)
  have pick : ∀ D, Shape F I J D B → traceOn F j I = I \ D := by
    intro D m
    have g : indep F (B ∪ D) := by rw [union_comm]; exact m.free
    apply eq_of_subset_of_card_le (forbidden g hj)
    change _ ≤ hits F j I
    rw [card_sdiff_of_subset m.sa,h.ci,m.ca,b]
  rw [cancel_sdiff s.sa t.sa ((pick _ s).symm.trans (pick _ t))]

lemma Six.bundle (h : Six F H C P Z I J x y f) (s : Shape F I J A B)
    (sub : V ⊆ C) (eq : ∀ i ∈ V, traceOn F i Z = A ∪ B) : V.card + f ≤ 3 := by
  have d := h.dis.mono s.sa s.sb
  have p := h.credit (union_subset (s.sa.trans h.si) (s.sb.trans h.sj)) s.free sub eq
  have e : mass F A Z = A.card * 2 := exact_mass fun _ q => (h.lowPair s q).1
  have t := h.lowJ s.sb
  rw [h.numbers.2.1,h.just_two,mass_join F d,card_union_of_disjoint d,e,s.ca,s.cb] at p
  rw [s.cb] at t
  have := h.c
  omega

structure Pack (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C Z I J A B U V R : Finset (Fin 23)) (f : ℕ) : Prop
    extends Shape F I J A B where
  cu : U.card = 2 + f
  cv : V.card + f = 3
  cr : R.card = 3
  whole : C = U ∪ V ∪ R
  pureU : ∀ i ∈ U, traceOn F i Z = I
  mixedV : ∀ i ∈ V, traceOn F i Z = A ∪ B

lemma Six.pack (h : Six F H C P Z I J x y f) :
    ∃ A B U V R, Pack F C Z I J A B U V R f := by
  let U := copies F Z C I
  let V := (C \ U).filter fun i => 5 ≤ hits F i Z
  let R := (C \ U) \ V
  have su : U ⊆ C := filter_subset _ _
  have sv : V ⊆ C \ U := filter_subset _ _
  have eu : ∀ i ∈ U, traceOn F i Z = I := fun _ p => (mem_filter.mp p).2
  have rv : ∀ i ∈ V, ∃ A B, Shape F I J A B ∧ traceOn F i Z = A ∪ B := by
    intro i p
    obtain ⟨q,r⟩ := mem_filter.mp p
    obtain ⟨a,b⟩ := mem_sdiff.mp q
    exact h.shape a r fun e => b (mem_filter.mpr ⟨a,e⟩)
  have e : (C \ U).card + U.card = 8 := (card_split su).trans h.ca
  have d : R.card + V.card = (C \ U).card := card_split sv
  have a : mass F U Z = U.card * 6 := by
    apply exact_mass
    intro i p
    exact (congrArg card (eu i p)).trans h.ci
  have b : mass F R Z ≤ R.card * 4 := by
    apply cap_sum
    intro i p
    obtain ⟨s,t⟩ := mem_sdiff.mp p
    exact Nat.le_of_not_gt fun q => t (mem_filter.mpr ⟨s,q⟩)
  have r : mass F R Z + mass F V Z = mass F (C \ U) Z := msplit F Z sv
  have t := msplit F Z su
  have c := h.lowerC
  have u : U.card ≤ 2 + f := h.norm
  have w := h.c
  have vne : V.Nonempty := by
    by_contra n
    have vz : mass F V Z = 0 := by rw [not_nonempty_iff_eq_empty.mp n]; simp [mass]
    have vc : V.card = 0 := by rw [not_nonempty_iff_eq_empty.mp n,card_empty]
    omega
  obtain ⟨i,p⟩ := vne
  obtain ⟨A,B,g,_⟩ := rv i p
  have ev : ∀ i ∈ V, traceOn F i Z = A ∪ B := by
    intro j q
    obtain ⟨D,E,m,n⟩ := rv j q
    exact n.trans (h.same m g)
  have v := h.bundle g (sv.trans sdiff_subset) ev
  have j : mass F V Z = V.card * 5 := by
    apply exact_mass
    intro i p
    change (traceOn F i Z).card = 5
    rw [ev i p,card_union_of_disjoint (h.dis.mono g.sa g.sb),g.ca,g.cb]
  refine ⟨A,B,U,V,R,g,by omega,by omega,by omega,?_,eu,ev⟩
  rw [union_assoc,show R = (C \ U) \ V from rfl,union_sdiff_of_subset sv,union_sdiff_of_subset su]

lemma Six.blocked (h : Six F H C P Z I J x y f)
    (p : Pack F C Z I J A B U V R f)
    (hj : j ∈ J \ B) : traceOn F j C = R := by
  obtain ⟨sj,b⟩ := mem_sdiff.mp hj
  have n : j ∉ I := disjoint_right.mp h.dis sj
  apply eq_of_subset_of_card_le _ (p.cr.le.trans (h.three_cols (h.sj sj)))
  intro z hz
  obtain ⟨e,zc⟩ := mem_trace.mp hz
  have t := mem_trace.mpr ⟨e.symm,h.sj sj⟩
  rw [p.whole] at zc
  rcases mem_union.mp zc with g|g
  · rcases mem_union.mp g with q|q
    · rw [p.pureU z q] at t
      exact False.elim (n t)
    rw [p.mixedV z q] at t
    exact False.elim (b ((mem_union.mp t).resolve_left fun a => n (p.sa a)))
  exact g

lemma Six.avoid (h : Six F H C P Z I J x y f)
    (p : Pack F C Z I J A B U V R f)
    (hi : i ∈ Z) (hj : j ∈ J \ B) (e : F.Adj i j)
    (hz : z ∈ traceOn F i C) :
    (z ∈ U ∧ i ∈ I) ∨ (z ∈ V ∧ i ∈ A ∪ B) := by
  obtain ⟨a,zc⟩ := mem_trace.mp hz
  have t := mem_trace.mpr ⟨a.symm,hi⟩
  have r : z ∉ R := by
    rw [← h.blocked p hj]
    exact fun q => common_free h.tf a.symm (mem_trace.mp q).1.symm e
  rw [p.whole] at zc
  rcases mem_union.mp ((mem_union.mp zc).resolve_right r) with q|q
  · rw [p.pureU z q] at t
    exact Or.inl ⟨q,t⟩
  rw [p.mixedV z q] at t
  exact Or.inr ⟨q,t⟩

lemma Six.final_zero (h : Six F H C P Z I J x y f)
    (p : Pack F C Z I J A B U V R f) (zero : f = 0) : False := by
  have g : ∃ i ∈ I, hits F i Z = 4 := by
    by_contra! n
    have d : mass F I Z ≤ I.card * 3 := by
      apply cap_sum
      intro i q
      have := n i q
      have := h.single (h.si q)
      omega
    rw [h.ci] at d
    have := h.iz
    omega
  obtain ⟨i,hi,t⟩ := g
  have q : 0 < hits F i (J \ B) := by
    have a := intersect_add F i p.sb
    rw [h.row hi,t] at a
    have e := hits_le F i B
    rw [p.cb] at e
    omega
  obtain ⟨j,hj,e⟩ := hit_edge F q
  have s : traceOn F i C ⊆ U := by
    intro z hz
    rcases h.avoid p (h.si hi) hj ((F.mem_neighborFinset _ _).mp e) hz with g|g
    · exact g.1
    have n : i ∉ B := fun b => disjoint_left.mp h.dis hi (p.sb b)
    have := (h.lowPair p.toShape ((mem_union.mp g.2).resolve_right n)).1
    omega
  have d : hits F i C ≤ U.card := card_le_card s
  rw [p.cu,zero] at d
  have := h.three_cols (h.si hi)
  omega

lemma Six.impossible (h : Six F H C P Z I J x y f) : False := by
  obtain ⟨A,B,U,V,R,p⟩ := h.pack
  by_cases zero : f = 0
  · exact h.final_zero p zero
  have n : ∀ i ∈ J, ∀ j ∈ J \ B, ¬ F.Adj i j := by
    intro i hi j hj e
    have d : traceOn F i C ⊆ V := by
      intro z hz
      rcases h.avoid p (h.sj hi) hj e hz with g|g
      · exact False.elim (disjoint_right.mp h.dis hi g.2)
      exact g.1
    have a : hits F i C ≤ V.card := card_le_card d
    have := p.cv
    have := h.three_cols (h.sj hi)
    omega
  obtain ⟨i,hi,j,hj,e⟩ := edge_exists (F := F) (S := J) (by rw [h.jj];omega)
  have a : i ∈ B := by
    by_contra q
    exact n j hj i (mem_sdiff.mpr ⟨hi,q⟩) e.symm
  have b : j ∈ B := by
    by_contra q
    exact n i hi j (mem_sdiff.mpr ⟨hj,q⟩) e
  exact p.free i (mem_union_right _ a) j (mem_union_right _ b) e

lemma solve : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro F inst H u v ind excl k tf lo _ sat _ cut alpha _ hi ih top pay _ _ _ more twins cap hu hv _ far _ links _ pos sep
  have w : World F H k := ⟨tf,lo,sat,cut,alpha,hi,ih,top,pay,more,twins,cap,far,links,pos,sep⟩
  have p : nine F H (F.neighborFinset u) := ⟨u,hu,rfl⟩
  have q : nine F H (F.neighborFinset v) := ⟨v,hv,rfl⟩
  obtain ⟨P,Z,b⟩ := w.board p q rfl
  obtain ⟨x,y,h⟩ := (b.create p q rfl).solo
  obtain ⟨I,J,f,a⟩ := h.make6
  exact a.impossible

end NearCase

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := NearCase.solve
