import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382630
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381822

/- A maximal-class argument bounds the number of active rows. The last edge partitions six active columns into two triples, putting incompatible bounds on the sum of the missing degrees. -/
open Finset
namespace BridgeCase

open SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1
variable {F : SimpleGraph (Fin 23)} [DecidableRel F.Adj] {A C B H S T U V X Y R K P Q D W I J Z E N L M O : Finset (Fin 23)} {k a b : ℕ} {u v x y z i j w : Fin 23}

/- The two independent sides A,B have size eight and seven or eight.
   R consists of the remaining vertices. For a set T of residual vertices,
   front F A T records its neighbors on side A. -/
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

abbrev front (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A T : Finset (Fin 23)) := A.filter fun u => 0 < hits F u T

abbrev miss (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (u : Fin 23) (B : Finset (Fin 23)) := B.card - hits F u B

abbrev gaps (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A B : Finset (Fin 23)) := ∑ x ∈ A, miss F x B

abbrev normal (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) := A.filter fun u => F.degree u = 8

structure Basic (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] : Prop where
  tf : F.CliqueFree 3
  sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z
  top : ∀ x, F.degree x ≤ 8
  cut : ∀ S : Finset (Fin 23), mass F S Sᶜ + 20 ≤ F.edgeFinset.card
  width : ∀ I, indep F I → I.card ≤ 8
  size : F.edgeFinset.card = 88

structure Side (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A B R : Finset (Fin 23)) : Prop extends Basic F where
  ca : A.card = 8
  cb : 7 ≤ B.card ∧ B.card ≤ 8
  da : Disjoint A B
  fa : indep F A
  fb : indep F B
  rest : R = (A ∪ B)ᶜ
  low : ∀ i ∈ R, F.degree i ≤ 7
  cover : B.card = 7 → ∀ i ∈ R, 0 < hits F i B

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

lemma Side.rev (h : Side F A B R) (c : B.card = 8) : Side F B A R := by
  refine ⟨h.toBasic,c,by rw [h.ca];decide,h.da.symm,h.fb,h.fa,?_,h.low,?_⟩
  · rw [union_comm,h.rest]
  intro e; have := h.ca; omega

lemma Side.ar (h : Side F A B R) : Disjoint A R := by
  rw [h.rest]; exact disjoint_left.mpr fun _ p q => mem_compl.mp q (mem_union_left _ p)

lemma Side.br (h : Side F A B R) : Disjoint B R := by
  rw [h.rest]; exact disjoint_left.mpr fun _ p q => mem_compl.mp q (mem_union_right _ p)

lemma Side.sizes (h : Side F A B R) : R.card + B.card = 15 := by
  rw [h.rest,card_compl,card_union_of_disjoint h.da,h.ca,Fintype.card_fin]
  have := h.cb
  omega

lemma Side.cr (h : Side F A B R) : 7 ≤ R.card ∧ R.card ≤ 8 := by
  have := h.sizes
  have := h.cb
  omega

lemma Side.degree (h : Side F A B R) (x : Fin 23) :
    hits F x A + hits F x B + hits F x R = F.degree x := by
  rw [← hit_join F x h.da,h.rest]
  exact splits F x _

lemma Side.row (h : Side F A B R) (hu : u ∈ A) :
    hits F u B + hits F u R = F.degree u := by
  have p := h.degree u
  rwa [indep_hits F h.fa hu,zero_add] at p

lemma Side.col (h : Side F A B R) (hv : v ∈ B) :
    hits F v A + hits F v R = F.degree v := by
  have p := h.degree v
  rwa [indep_hits F h.fb hv,add_zero] at p

lemma miss_sum (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (u : Fin 23) (T : Finset (Fin 23)) :
    miss F u T + hits F u T = T.card := Nat.sub_add_cancel (hits_le F u T)

lemma gaps_sum (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S T : Finset (Fin 23)) :
    gaps F S T + mass F S T = S.card * T.card := by
  rw [gaps,mass,← sum_add_distrib]
  exact trace_sum fun _ _ => miss_sum F _ _

lemma gaps_sym (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S T : Finset (Fin 23)) :
    gaps F S T = gaps F T S := by
  have a := gaps_sum F S T
  have b := gaps_sum F T S
  rw [sym_mass F T,mul_comm] at b
  omega

lemma Side.deficits (h : Side F A B R) :
    loss F A + loss F B + loss F R = 8 := by
  have e := deficit_sum F h.top
  rw [h.size] at e
  have r : loss F (A ∪ B) + loss F R = loss F univ := by
    rw [h.rest]
    exact sum_add_sum_compl _ _
  rw [loss,sum_union h.da] at r
  change loss F A + loss F B + loss F R = loss F univ at r
  rw [r]
  change loss F univ + _ = _ at e
  omega

lemma Side.bound (h : Side F A B R) (s : T ⊆ R) :
    loss F A + loss F B + loss F T + (R.card - T.card) ≤ 8 := by
  have a : loss F (R \ T) + loss F T = loss F R := sum_sdiff s
  have b : (R \ T).card * 1 ≤ loss F (R \ T) := by
    apply floor_sum
    intro i p
    have := h.low i (mem_sdiff.mp p).1
    omega
  rw [card_sdiff_of_subset s] at b
  have := h.deficits
  omega

lemma Side.cost (h : Side F A B R) : loss F A + loss F B + R.card ≤ 8 := by
  simpa [loss] using h.bound (empty_subset _)

lemma Side.charge (h : Side F A B R) (hi : i ∈ R) :
    loss F A + loss F B + R.card ≤ F.degree i + 1 := by
  have p := h.bound (singleton_subset_iff.mpr hi)
  rw [show loss F {i} = 8 - F.degree i from sum_singleton _ _,card_singleton] at p
  have := h.cr
  omega

lemma Side.low_pair (h : Side F A B R) (hi : i ∈ R) (hj : j ∈ R) (ne : j ≠ i) :
    13 ≤ F.degree i + F.degree j := by
  have s : insert j {i} ⊆ R := insert_subset hj (singleton_subset_iff.mpr hi)
  have p := h.bound s
  have n : j ∉ ({i} : Finset _) := by simpa using ne
  rw [show loss F (insert j {i}) = 8 - F.degree j + (8 - F.degree i) by
        unfold loss; rw [sum_insert n,sum_singleton],card_insert_of_notMem n,card_singleton] at p
  have := h.cr
  omega

lemma pay (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (hu : u ∈ S) :
    8 - F.degree u ≤ loss F S := term_le_sum (f := fun z => 8 - F.degree z) hu

lemma Side.one (h : Side F A B R) : loss F A + loss F B ≤ 1 := by
  have := h.cost
  have := h.cr
  omega

lemma Side.left (h : Side F A B R) (hu : u ∈ A) :
    miss F u B + (8 - B.card) = hits F u R + (8 - F.degree u) := by
  have := h.row hu
  have := h.top u
  have := miss_sum F u B
  have := h.cb
  omega

lemma Side.right (h : Side F A B R) (hv : v ∈ B) :
    miss F v A = hits F v R + (8 - F.degree v) := by
  have := h.col hv
  have := h.top v
  have := miss_sum F v A
  have := h.ca
  omega

lemma Side.first (h : Side F A B R) :
    gaps F A B + A.card * (8 - B.card) = mass F A R + loss F A := by
  rw [← trace_sum (S := A) (h := fun _ => 8 - B.card) (fun _ _ => rfl)]
  unfold gaps mass loss
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ p => h.left p

lemma Side.second (h : Side F A B R) :
    gaps F A B = mass F B R + loss F B := by
  rw [gaps_sym]
  unfold gaps mass loss
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ p => h.right p

lemma Side.total (h : Side F A B R) :
    2 * gaps F A B + mass F R R = 48 + 2 * (loss F A + loss F B) := by
  have a : mass F R A + mass F R B + mass F R R + loss F R = R.card * 8 := by
    unfold mass loss
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply trace_sum
    intro i _
    rw [h.degree i,Nat.add_sub_of_le (h.top i)]
  rw [sym_mass F R A,sym_mass F R B] at a
  have t := h.first
  rw [h.ca] at t
  have := h.second
  have := h.deficits
  have := h.sizes
  have := h.cb
  omega

lemma Basic.move (h : Basic F) (s : indep F A) (t : indep F T)
    (d : Disjoint A T) :
    (∑ i ∈ A, F.degree i) + (∑ i ∈ T, F.degree i) ≤ 68 + 2 * mass F T A := by
  have a := move_bound F A s h.cut ∅ T (empty_subset _) d
  simp only [inter_empty,card_empty,mul_zero,add_zero,sum_empty,h.size,
    sum_add_distrib,← mul_sum,inside_zero F T t] at a
  unfold mass hits
  omega

lemma Basic.fees (h : Basic F) (T : Finset (Fin 23)) :
    (∑ i ∈ T, F.degree i) + loss F T = T.card * 8 := by
  rw [loss,← sum_add_distrib]
  exact trace_sum fun i _ => Nat.add_sub_of_le (h.top i)

/- Vertices of B with five or more nonneighbors can be moved
   simultaneously. The excess over four adds up to at most two. -/
lemma Side.excess (h : Side F A B R) (s : T ⊆ B) :
    gaps F T A ≤ 4 * T.card + 2 := by
  have q := h.move h.fa (free_part h.fb s) (h.da.mono_right s)
  have f := h.fees A
  have g := h.fees T
  have l : loss F T ≤ loss F B := sum_sub_le s
  have e := gaps_sum F T A
  rw [h.ca] at f e
  have := h.one
  omega

lemma Side.six (h : Side F A B R) (hi : i ∈ B) : miss F i A ≤ 6 := by
  have p := h.excess (singleton_subset_iff.mpr hi)
  rwa [gaps,sum_singleton,card_singleton] at p

lemma Side.pair (h : Side F A B R) (hi : i ∈ B) (hj : j ∈ B) (n : j ≠ i) :
    miss F j A + miss F i A ≤ 10 := by
  have s : insert j {i} ⊆ B := insert_subset hj (singleton_subset_iff.mpr hi)
  have p := h.excess s
  have z : j ∉ ({i} : Finset _) := by simpa using n
  rwa [gaps,sum_insert z,sum_singleton,card_insert_of_notMem z,card_singleton] at p

lemma Side.control (h : Side F A B R) (s : T ⊆ R) (g : indep F T) :
    7 * T.card + R.card ≤ 2 * mass F T A + 12 := by
  have a := h.move h.fa g (h.ar.mono_right s)
  have b := h.fees A
  rw [h.ca] at b
  have := h.fees T
  have := h.bound s
  have := h.cr
  omega

lemma Side.pin (h : Side F A B R) (s : X ⊆ R) (t : Y ⊆ R)
    (fx : indep F X) (fy : indep F Y) (d : Disjoint X Y) :
    20 ≤ mass F X A + mass F Y B + (R.card - X.card - Y.card) * 3 := by
  have xa := h.ar.mono_right s
  have yb := h.br.mono_right t
  have e : Disjoint (A ∪ X) (B ∪ Y) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨h.da,h.ar.mono_right t⟩,(h.br.mono_right s).symm,d⟩
  let T := (A ∪ X ∪ (B ∪ Y))ᶜ
  have su : T ⊆ R := by
    rw [h.rest]
    intro i hi
    exact mem_compl.mpr fun p => mem_compl.mp hi (mem_union.mpr ((mem_union.mp p).imp
      (fun a => mem_union_left _ a) (fun b => mem_union_left _ b)))
  have cap : (∑ z ∈ T, F.degree z / 2) ≤ T.card * 3 := by
    apply cap_sum
    intro z hz
    have := h.low z (su hz)
    omega
  have eq : T.card = R.card - X.card - Y.card := by
    unfold T
    rw [card_compl,card_union_of_disjoint e,card_union_of_disjoint xa,
      card_union_of_disjoint yb,Fintype.card_fin,h.ca]
    have := h.sizes
    omega
  have p := pinned F h.cut _ _ e
  change 20 ≤ mass F (A ∪ X) (A ∪ X) / 2 + mass F (B ∪ Y) (B ∪ Y) / 2 +
    (∑ z ∈ T, F.degree z / 2) at p
  rw [edge_split F xa,edge_split F yb,mass_zero F h.fa,mass_zero F h.fb,
    mass_zero F fx,mass_zero F fy,sym_mass F A X,sym_mass F B Y] at p
  omega

lemma Side.two (h : Side F A B R) (hi : i ∈ R) : 2 ≤ hits F i A := by
  by_cases n : R.card = 7
  · have a := h.pin (singleton_subset_iff.mpr hi) (empty_subset _) (by simp [indep])
      (by simp [indep]) (by simp)
    rw [n,card_singleton,card_empty,show mass F {i} A = hits F i A from sum_singleton _ _,
      show mass F ∅ B = 0 from sum_empty] at a
    omega
  have a := h.control (singleton_subset_iff.mpr hi) (by simp [indep])
  rw [card_singleton,show mass F {i} A = hits F i A from sum_singleton _ _] at a
  have := h.cr
  omega

lemma Side.sparse (h : Side F A B R) (hi : i ∈ R) (hj : j ∈ R)
    (p : hits F i A = 2) (q : hits F j A = 2) (ne : j ≠ i) : F.Adj i j := by
  by_contra n
  have s : insert j {i} ⊆ R := insert_subset hj (singleton_subset_iff.mpr hi)
  have f : indep F (insert j {i}) := indep_add (by simp [indep])
    (by simpa using show ¬ F.Adj j i from fun e => n e.symm)
  have a := h.control s f
  have z : j ∉ ({i} : Finset _) := by simpa using ne
  rw [mass_insert F z,show mass F {i} A = hits F i A from sum_singleton _ _,
    card_insert_of_notMem z,card_singleton] at a
  have := h.cr
  omega

lemma Side.cross (h : Side F A B R) (c : B.card = 8) (hi : i ∈ R) (hj : j ∈ R)
    (ne : j ≠ i) : 5 ≤ hits F i A + hits F j B := by
  have d : Disjoint ({i} : Finset _) {j} := by simpa using Ne.symm ne
  have a := h.pin (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr hj)
    (by simp [indep]) (by simp [indep]) d
  rw [card_singleton,card_singleton,show mass F {i} A = hits F i A from sum_singleton _ _,
    show mass F {j} B = hits F j B from sum_singleton _ _] at a
  have := h.sizes
  omega

/- The exceptional labels have two neighbors on at least one side.
   Distinct exceptional labels are adjacent and use the same coordinate. -/
def light (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (A B : Finset (Fin 23))
    (i : Fin 23) := hits F i A = 2 ∨ hits F i B = 2

lemma Side.light_edge (h : Side F A B R) (c : B.card = 8) (hi : i ∈ R) (hj : j ∈ R)
    (p : light F A B i) (q : light F A B j) (ne : j ≠ i) : F.Adj i j := by
  have := h.cross c hi hj ne
  have := h.cross c hj hi ne.symm
  rcases p with p|p <;> rcases q with q|q
  · exact h.sparse hi hj p q ne
  · omega
  · omega
  exact (h.rev c).sparse hi hj p q ne

lemma Side.light_three (h : Side F A B R) (c : B.card = 8) (hi : i ∈ R) :
    hits F i R ≤ 3 := by
  have := h.degree i
  have := h.low i hi
  have := h.two hi
  have := (h.rev c).two hi
  omega

lemma Side.light_two (h : Side F A B R) (c : B.card = 8)
    (hi : i ∈ R) (hj : j ∈ R) (ne : j ≠ i) (q : light F A B j) : hits F i R ≤ 2 := by
  have := h.degree i
  have := h.low i hi
  have := h.two hi
  have := (h.rev c).two hi
  have := h.cross c hi hj ne
  have := h.cross c hj hi ne.symm
  rcases q with q|q <;> omega

lemma Side.heavy (h : Side F A B R) (c : B.card = 8) (hi : i ∈ R)
    (p : ¬light F A B i) :
    3 ≤ hits F i A ∧ 3 ≤ hits F i B ∧ hits F i R ≤ 1 := by
  have := h.degree i
  have := h.low i hi
  have := h.two hi
  have := (h.rev c).two hi
  unfold light at p
  omega

lemma Side.internal (h : Side F A B R) (c : B.card = 8) :
    mass F R R ≤ 9 := by
  have n : R.card = 7 := by have := h.sizes; omega
  by_cases a : ∃ i ∈ R, light F A B i
  · obtain ⟨i,hi,p⟩ := a
    have d := singleton_subset_iff.mpr hi
    have u := msplit F R d
    have v := card_split d
    rw [show mass F {i} R = hits F i R from sum_singleton _ _] at u
    rw [n,card_singleton] at v
    by_cases b : ∃ j ∈ R \ {i}, light F A B j
    · obtain ⟨j,hj,q⟩ := b
      have jr := (mem_sdiff.mp hj).1
      have ne : j ≠ i := fun e => (mem_sdiff.mp hj).2 (mem_singleton.mpr e)
      have e := h.light_edge c hi jr p q ne
      have t := singleton_subset_iff.mpr hj
      have l := msplit F R t
      have m := card_split t
      rw [show mass F {j} R = hits F j R from sum_singleton _ _] at l
      rw [card_singleton] at m
      have k : mass F ((R \ {i}) \ {j}) R ≤ ((R \ {i}) \ {j}).card * 1 := by
        apply cap_sum
        intro z hz
        obtain ⟨r,jz⟩ := mem_sdiff.mp hz
        obtain ⟨zr,iz⟩ := mem_sdiff.mp r
        refine (h.heavy c zr (fun g => ?_)).2.2
        exact common_free h.tf e (h.light_edge c hi zr p g (fun a => iz (mem_singleton.mpr a)))
          (h.light_edge c jr zr q g (fun a => jz (mem_singleton.mpr a)))
      have := h.light_two c hi jr ne q
      have := h.light_two c jr hi ne.symm p
      omega
    push Not at b
    have k : mass F (R \ {i}) R ≤ (R \ {i}).card * 1 :=
      cap_sum fun z hz => (h.heavy c (mem_sdiff.mp hz).1 (b z hz)).2.2
    have := h.light_three c hi
    omega
  push Not at a
  have k : mass F R R ≤ R.card * 1 := cap_sum fun z hz => (h.heavy c hz (a z hz)).2.2
  omega

lemma Side.minimum (h : Side F A B R) (c : B.card = 8) :
    20 ≤ gaps F A B := by
  have := h.internal c
  have := h.total
  omega

lemma front_sub (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S T : Finset (Fin 23)) :
    front F S T ⊆ S := filter_subset _ _

lemma has_hit : 0 < hits F i T ↔ ∃ z ∈ T, F.Adj i z := by
  constructor
  · intro p
    obtain ⟨z,hz,g⟩ := hit_edge F p
    exact ⟨z,hz,(F.mem_neighborFinset _ _).mp g⟩
  rintro ⟨z,hz,g⟩
  exact card_pos.mpr ⟨z,mem_trace.mpr ⟨g,hz⟩⟩

lemma mem_front : u ∈ front F A T ↔ u ∈ A ∧ ∃ i ∈ T, F.Adj u i := by
  rw [front,mem_filter,has_hit]

lemma mem_front_of (hu : u ∈ A) (hi : i ∈ T) (e : F.Adj u i) :
    u ∈ front F A T := mem_front.mpr ⟨hu,i,hi,e⟩

lemma front_mono (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (A : Finset (Fin 23))
    (s : T ⊆ R) : front F A T ⊆ front F A R := by
  intro u hu
  obtain ⟨a,i,t,e⟩ := mem_front.mp hu
  exact mem_front_of a (s t) e

lemma front_trace (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (A : Finset (Fin 23))
    (hi : i ∈ R) : traceOn F i A ⊆ front F A R := by
  intro u hu
  obtain ⟨e,a⟩ := mem_trace.mp hu
  exact mem_front_of a hi e.symm

lemma front_union (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (A S T : Finset (Fin 23)) :
    front F A (S ∪ T) = front F A S ∪ front F A T := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a,i,p,e⟩ := mem_front.mp hx
    rcases mem_union.mp p with q|q
    · exact mem_union_left _ (mem_front_of a q e)
    exact mem_union_right _ (mem_front_of a q e)
  exact union_subset (front_mono _ _ subset_union_left) (front_mono _ _ subset_union_right)

lemma front_mass (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (A R : Finset (Fin 23)) :
    mass F (front F A R) R = mass F A R := by
  have t := msplit F R (front_sub F A R)
  have e : mass F (A \ front F A R) R = 0 := by
    apply no_mass
    intro x hx i hi a
    exact (mem_sdiff.mp hx).2 (mem_front_of (mem_sdiff.mp hx).1 hi a)
  rwa [e,zero_add] at t

lemma no_meet (tf : F.CliqueFree 3) (e : F.Adj x y)
    (t : Finset (Fin 23)) : hits F x t + hits F y t ≤ t.card :=
  by
    have r := card_le_card (show traceOn F x t ∪ traceOn F y t ⊆ t from
      union_subset inter_subset_right inter_subset_right)
    rwa [card_union_of_disjoint (traces_disjoint tf e _)] at r

lemma Basic.block (h : Basic F) (s : indep F A) (t : indep F B)
    (d : Disjoint A B) (r : R = (A ∪ B)ᶜ) (hv : v ∈ B) :
    front F A (traceOn F v R) = A \ traceOn F v A := by
  ext u
  rw [mem_front,mem_sdiff,mem_trace]
  constructor
  · rintro ⟨a,i,p,e⟩
    exact ⟨a,fun q => common_free h.tf e.symm (mem_trace.mp p).1.symm q.1.symm⟩
  rintro ⟨a,n⟩
  have ne : u ≠ v := fun q => disjoint_left.mp d a (q.symm ▸ hv)
  obtain ⟨i,p,q⟩ := h.sat u v ne (fun e => n ⟨e.symm,a⟩)
  have l : i ∈ R := by
    rw [r]
    exact mem_compl.mpr fun w => (mem_union.mp w).elim (fun k => s u a i k p) (fun k => t v hv i k q)
  exact ⟨a,i,mem_trace.mpr ⟨q,l⟩,p⟩

lemma Side.avoidA (h : Side F A B R) (hv : v ∈ B) :
    front F A (traceOn F v R) = A \ traceOn F v A :=
  h.block h.fa h.fb h.da h.rest hv

lemma Side.avoidB (h : Side F A B R) (hu : u ∈ A) :
    front F B (traceOn F u R) = B \ traceOn F u B :=
  h.block h.fb h.fa h.da.symm (by rw [union_comm,h.rest]) hu

lemma Side.frontA (h : Side F A B R) (hv : v ∈ B) :
    (front F A (traceOn F v R)).card = miss F v A := by
  rw [h.avoidA hv,card_sdiff_of_subset inter_subset_right]

lemma Side.frontB (h : Side F A B R) (hu : u ∈ A) :
    (front F B (traceOn F u R)).card = miss F u B := by
  rw [h.avoidB hu,card_sdiff_of_subset inter_subset_right]

lemma Side.meetA (h : Side F A B R) (hv : v ∈ B) (hi : i ∈ R) (e : F.Adj v i) :
    hits F i A ≤ miss F v A := by
  rw [← h.frontA hv]
  exact card_le_card (front_trace _ _ (mem_trace.mpr ⟨e,hi⟩))

lemma Side.meetB (h : Side F A B R) (hu : u ∈ A) (hi : i ∈ R) (e : F.Adj u i) :
    hits F i B ≤ miss F u B := by
  rw [← h.frontB hu]
  exact card_le_card (front_trace _ _ (mem_trace.mpr ⟨e,hi⟩))

lemma cut_front (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S A T : Finset (Fin 23))
    (e : ∀ i ∈ S, (front F A (traceOn F i T)).card = miss F i A) :
    gaps F (front F S T) A = gaps F S A := by
  have p := sum_sdiff (front_sub F S T) (f := fun i => miss F i A)
  have g : gaps F (S \ front F S T) A = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨s,n⟩ := mem_sdiff.mp hi
    rw [← e i s,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨_,j,hj,_⟩ := mem_front.mp hv
    exact n (mem_front_of s (mem_trace.mp hj).2 (mem_trace.mp hj).1)
  change gaps F (S \ front F S T) A + gaps F (front F S T) A = gaps F S A at p
  rwa [g,zero_add] at p

lemma Side.act (h : Side F A B R) : gaps F (front F B R) A = gaps F A B :=
  (cut_front F B A R (fun _ p => h.frontA p)).trans (gaps_sym F B A)

lemma Side.minB (h : Side F A B R) (c : B.card = 8) :
    5 ≤ (front F B R).card := by
  have a := h.excess (front_sub F B R)
  rw [h.act] at a
  have := h.minimum c
  omega

lemma Side.seven (h : Side F A B R) (c : B.card = 7) :
    R.card = 8 ∧ loss F A = 0 ∧ loss F B = 0 ∧ front F A R = A := by
  have a := h.sizes
  have b := h.cost
  refine ⟨by omega,by omega,by omega,Subset.antisymm (front_sub _ _ _) ?_⟩
  intro u hu
  have p := no_loss (by omega : loss F A = 0) h.top hu
  have := h.left hu
  exact mem_filter.mpr ⟨hu,by omega⟩

lemma Basic.rem_normal (h : Basic F) (A : Finset (Fin 23)) :
    (A \ normal F A).card ≤ loss F A := by
  have l : loss F (A \ normal F A) ≤ loss F A := sum_sub_le sdiff_subset
  have b : (A \ normal F A).card * 1 ≤ loss F (A \ normal F A) := by
    apply floor_sum
    intro i p
    have := (mem_sdiff.mp p).1
    have e : F.degree i ≠ 8 := fun d => (mem_sdiff.mp p).2 (mem_filter.mpr ⟨this,d⟩)
    have := h.top i
    omega
  omega

lemma Side.normalB (h : Side F A B R) (hi : i ∈ R) :
    0 < hits F i (normal F B) := by
  have b := intersect_add F i (show normal F B ⊆ B from filter_subset _ _)
  have d := (hits_le F i _).trans (h.rem_normal B)
  by_cases c : B.card = 7
  · have := (h.seven c).2.2.1
    have := h.cover c i hi
    omega
  have := h.cb
  have := (h.rev (by omega)).two hi
  have := h.one
  omega

lemma Side.long (h : Side F A B R) (sv : v ∈ front F B R) (d : F.degree v = 8) :
    3 ≤ hits F v R := by
  obtain ⟨hv,p⟩ := mem_filter.mp sv
  obtain ⟨i,hi,e⟩ := has_hit.mp p
  have n := h.right hv
  have a := h.meetA hv hi e
  have t := h.two hi
  by_contra! r
  let T := traceOn F v R
  have s : T ⊆ R := inter_subset_right
  have g := h.control s (trace_ind h.tf v R)
  have q : mass F T A ≤ T.card * 2 := by
    apply cap_sum
    intro z hz
    obtain ⟨b,y⟩ := mem_trace.mp hz
    have := h.meetA hv y b
    omega
  have : T.card = hits F v R := rfl
  have := h.cr
  omega

/- Expanding a set by any ordinary column cannot decrease its
   size minus the size of its front. Small independent sets satisfy
   the required Hall inequality by exchanging them into A. -/
lemma Side.hall (h : Side F A B R) (s : T ⊆ R) (g : indep F T) :
    T.card ≤ (front F A T).card := by
  let L := A \ front F A T
  have t : L ⊆ A := sdiff_subset
  have f : indep F (L ∪ T) := join_free (free_part h.fa t) g (by
    intro u hu i hi e
    exact (mem_sdiff.mp hu).2 (mem_front_of (mem_sdiff.mp hu).1 hi e))
  have p := h.width _ f
  rw [card_union_of_disjoint (h.ar.mono t s)] at p
  have d : L.card + (front F A T).card = 8 := (card_split (front_sub _ _ _)).trans h.ca
  omega

lemma front_inter (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (A S T : Finset (Fin 23)) :
    front F A (S ∩ T) ⊆ front F A S ∩ front F A T :=
  subset_inter (front_mono _ _ inter_subset_left) (front_mono _ _ inter_subset_right)

lemma front_split (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (A S T : Finset (Fin 23)) :
    (front F A (S ∪ T)).card + (front F A S ∩ front F A T).card =
      (front F A S).card + (front F A T).card := by
  rw [front_union,card_union_add_card_inter]

lemma Side.tight (h : Side F A B R) (hv : v ∈ normal F B) :
    (front F A (traceOn F v R)).card = (traceOn F v R).card := by
  obtain ⟨b,e⟩ := mem_filter.mp hv
  rw [h.frontA b,h.right b,e]
  exact Nat.add_zero _

lemma Side.defect (h : Side F A B R) (s : S ⊆ R) :
    S.card + (front F A R).card ≤ R.card + (front F A S).card := by
  let D := R.powerset.filter fun T => S.card + (front F A T).card ≤ T.card + (front F A S).card
  have p : S ∈ D := mem_filter.mpr ⟨mem_powerset.mpr s,le_rfl⟩
  obtain ⟨T,ht,l⟩ := exists_max_image D card ⟨_,p⟩
  obtain ⟨r,m⟩ := mem_filter.mp ht
  have t := mem_powerset.mp r
  suffices T = R by rwa [this] at m
  refine Subset.antisymm t ?_
  intro i hi
  obtain ⟨v,hv,a⟩ := has_hit.mp (h.normalB hi)
  let W := traceOn F v R
  have w : W ⊆ R := inter_subset_right
  have b : (T ∩ W).card ≤ (front F A (T ∩ W)).card :=
    h.hall (inter_subset_right.trans w) (free_part (trace_ind h.tf v R) inter_subset_right)
  have f : (front F A W).card = W.card := h.tight hv
  have d := card_union_add_card_inter T W
  have n := card_le_card (front_inter F A T W)
  have u := front_split F A T W
  have k : T ∪ W ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (union_subset t w),by omega⟩
  have eq := eq_of_subset_of_card_le (show T ⊆ T ∪ W from subset_union_left) (l _ k)
  rw [eq]
  exact mem_union_right _ (mem_trace.mpr ⟨a.symm,hi⟩)

lemma Side.upper (h : Side F A B R) : (front F A R).card ≤ R.card := by
  simpa [front,hits] using h.defect (empty_subset _)

lemma cap_inter (s : (front F A S).card = S.card)
    (t : (front F A T).card = T.card)
    (u : (S ∪ T).card ≤ (front F A (S ∪ T)).card)
    (v : (S ∩ T).card ≤ (front F A (S ∩ T)).card) :
    (front F A (S ∩ T)).card = (S ∩ T).card ∧
    front F A (S ∩ T) = front F A S ∩ front F A T := by
  have d := card_union_add_card_inter S T
  have n := card_le_card (front_inter F A S T)
  have b := front_split F A S T
  exact ⟨by omega,eq_of_subset_of_card_le (front_inter _ _ _ _) (by omega)⟩

structure Full (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A B R : Finset (Fin 23)) : Prop extends Side F A B R where
  live : (front F A R).card = R.card

lemma Full.grow (h : Full F A B R) (s : T ⊆ R) : T.card ≤ (front F A T).card := by
  have := h.defect s
  rw [h.live] at this
  omega

lemma Full.inter (h : Full F A B R) (s : S ⊆ R) (t : T ⊆ R)
    (a : (front F A S).card = S.card) (b : (front F A T).card = T.card) :
    (front F A (S ∩ T)).card = (S ∩ T).card ∧
    front F A (S ∩ T) = front F A S ∩ front F A T :=
  cap_inter a b (h.grow (union_subset s t)) (h.grow (inter_subset_left.trans s))

lemma Full.separate (h : Full F A B R) (s : S ⊆ R) (t : T ⊆ R)
    (a : (front F A S).card = S.card) (b : (front F A T).card = T.card)
    (d : Disjoint S T) : Disjoint (front F A S) (front F A T) := by
  rw [disjoint_iff_inter_eq_empty,← (h.inter s t a b).2,disjoint_iff_inter_eq_empty.mp d]
  simp [front,hits]

/- We only need inclusion-maximal sets of ordinary neighbors J.
   The corresponding classes C are intersections of tight columns. -/
structure Block (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A B R C J : Finset (Fin 23)) : Prop extends Full F A B R where
  sc : C ⊆ R
  pc : C.Nonempty
  pj : J.Nonempty
  label : ∀ i ∈ C, traceOn F i (normal F B) = J
  upperJ : ∀ i ∈ R, J ⊆ traceOn F i (normal F B) → i ∈ C

lemma Full.pick (h : Full F A B R) (hi : i ∈ R) :
    ∃ C J, Block F A B R C J ∧ traceOn F i (normal F B) ⊆ J := by
  let L := fun z => traceOn F z (normal F B)
  let D := R.filter fun j => L i ⊆ L j
  have p : i ∈ D := mem_filter.mpr ⟨hi,Subset.refl _⟩
  obtain ⟨z,hz,g⟩ := exists_max_image D (fun u => (L u).card) ⟨_,p⟩
  let C := R.filter fun j => L z ⊆ L j
  obtain ⟨r,n⟩ := mem_filter.mp hz
  have e : z ∈ C := mem_filter.mpr ⟨r,Subset.refl _⟩
  refine ⟨C,L z,⟨h,filter_subset _ _,⟨_,e⟩,card_pos.mp (h.normalB r),?_,?_⟩,n⟩
  · intro j hj
    obtain ⟨jr,q⟩ := mem_filter.mp hj
    exact (eq_of_subset_of_card_le q (g j (mem_filter.mpr ⟨jr,n.trans q⟩))).symm
  exact fun _ a b => mem_filter.mpr ⟨a,b⟩

lemma Block.sj (p : Block F A B R C J) : J ⊆ normal F B := by
  obtain ⟨i,hi⟩ := p.pc
  rw [← p.label i hi]
  exact inter_subset_right

lemma Block.sub (p : Block F A B R C J) : J ⊆ B :=
  p.sj.trans (filter_subset _ _)

lemma Block.contact (p : Block F A B R C J) (hi : i ∈ C) (hv : v ∈ J) : F.Adj i v :=
  (mem_trace.mp (show v ∈ traceOn F i (normal F B) by rwa [p.label i hi])).1

lemma Block.subset (p : Block F A B R C J) (hv : v ∈ J) :
    C ⊆ traceOn F v R := fun _ hi => mem_trace.mpr ⟨(p.contact hi hv).symm,p.sc hi⟩

lemma Block.free (p : Block F A B R C J) : indep F C := by
  obtain ⟨v,hv⟩ := p.pj
  exact free_part (trace_ind p.tf v R) (p.subset hv)

lemma Block.exactC (p : Block F A B R C J) : (front F A C).card = C.card := by
  let D := R.powerset.filter fun S => C ⊆ S ∧ (front F A S).card = S.card
  have q : R ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),p.sc,p.live⟩
  obtain ⟨S,hs,l⟩ := exists_min_image D card ⟨_,q⟩
  obtain ⟨r,s,e⟩ := mem_filter.mp hs
  have t := mem_powerset.mp r
  suffices C = S by rwa [this]
  refine Subset.antisymm s ?_
  intro i hi
  apply p.upperJ i (t hi)
  intro v hv
  let T := traceOn F v R
  have u : T ⊆ R := inter_subset_right
  have m : S ∩ T ∈ D :=
    mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_left.trans t),
      subset_inter s (p.subset hv),(p.inter t u e (p.tight (p.sj hv))).1⟩
  have a : S ∩ T = S := eq_of_subset_of_card_le inter_subset_left (l _ m)
  have f : i ∈ T := (mem_inter.mp (show i ∈ S ∩ T by rwa [a])).2
  exact mem_trace.mpr ⟨(mem_trace.mp f).1.symm,p.sj hv⟩

lemma Block.small (p : Block F A B R C J) : 3 ≤ C.card := by
  have a := p.control p.sc p.free
  have b : mass F C A ≤ C.card * C.card := by
    apply cap_sum
    intro i hi
    have d : hits F i A ≤ (front F A C).card := card_le_card (front_trace _ _ hi)
    rwa [p.exactC] at d
  obtain ⟨i,hi⟩ := p.pc
  have d : 2 ≤ C.card := by
    rw [← p.exactC]
    exact (p.two (p.sc hi)).trans (card_le_card (front_trace _ _ hi))
  have := p.cr
  by_contra! n
  have e : C.card * C.card ≤ C.card * 2 := Nat.mul_le_mul_left _ (by omega)
  omega

lemma active_link {i u} (a : u ∈ A) (s : i ∈ S) (e : F.Adj i u) :
    u ∈ front F A S := mem_front_of a s e.symm

lemma Block.narrow (p : Block F A B R C J) (hu : u ∈ front F A C)
    (hi : i ∈ R) (e : F.Adj u i) : traceOn F i (normal F B) ⊆ J := by
  intro v hv
  obtain ⟨a,b⟩ := mem_trace.mp hv
  have t := p.inter p.sc (show traceOn F v R ⊆ R from inter_subset_right)
    p.exactC (p.tight b)
  have f : u ∈ front F A (C ∩ traceOn F v R) := by
    rw [t.2]
    exact mem_inter.mpr ⟨hu,mem_front_of (front_sub _ _ _ hu) (mem_trace.mpr ⟨a.symm,hi⟩) e⟩
  obtain ⟨_,z,hz,_⟩ := mem_front.mp f
  obtain ⟨c,d⟩ := mem_inter.mp hz
  rw [← p.label z c]
  exact mem_trace.mpr ⟨(mem_trace.mp d).1.symm,b⟩

lemma Block.within {t} (p : Block F A B R C J) (hi : i ∈ C)
    (ht : t ∈ R) (q : traceOn F t (normal F B) ⊆ J) : ¬ F.Adj i t := by
  obtain ⟨v,hv,a⟩ := has_hit.mp (p.normalB ht)
  exact common_free p.tf (p.contact hi (q (mem_trace.mpr ⟨a,hv⟩))).symm a.symm

lemma Block.support (p : Block F A B R C J) (hu : u ∈ front F A C) :
    front F B (traceOn F u R) ⊆ J ∪ (B \ normal F B) := by
  intro v hv
  obtain ⟨b,i,r,a⟩ := mem_front.mp hv
  obtain ⟨e,hi⟩ := mem_trace.mp r
  by_cases n : v ∈ normal F B
  · exact mem_union_left _ (p.narrow hu hi e (mem_trace.mpr ⟨a.symm,n⟩))
  exact mem_union_right _ (mem_sdiff.mpr ⟨b,n⟩)

lemma Block.fits (p : Block F A B R C J) (hi : i ∈ C) :
    J ⊆ traceOn F i B ∧ traceOn F i B ⊆ J ∪ (B \ normal F B) := by
  refine ⟨fun _ a => mem_trace.mpr ⟨p.contact hi a,p.sub a⟩,?_⟩
  intro v hv
  obtain ⟨a,b⟩ := mem_trace.mp hv
  by_cases n : v ∈ normal F B
  · rw [← p.label i hi]
    exact mem_union_left _ (mem_trace.mpr ⟨a,n⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨b,n⟩)

lemma Side.force (h : Side F A B R) (hu : u ∈ A) (hi : i ∈ R)
    (q : traceOn F i B ⊆ front F B (traceOn F u R))
    (d : ∀ z ∈ traceOn F u R, ¬ F.Adj z i) : F.Adj u i := by
  by_contra n
  have ne : u ≠ i := fun e => disjoint_left.mp h.ar hu (e.symm ▸ hi)
  obtain ⟨z,e,a⟩ := h.sat u i ne n
  have r : z ∉ R := fun t => d z (mem_trace.mpr ⟨e,t⟩) a.symm
  rw [h.rest,notMem_compl] at r
  rcases mem_union.mp r with b|b
  · exact h.fa u hu z b e
  have w := q (mem_trace.mpr ⟨a,b⟩)
  rw [h.avoidB hu] at w
  exact (mem_sdiff.mp w).2 (mem_trace.mpr ⟨e,b⟩)

lemma Block.spread (p : Block F A B R C J) (hu : u ∈ front F A C)
    (hi : i ∈ C) (q : traceOn F i B ⊆ front F B (traceOn F u R)) : F.Adj u i :=
  p.force (front_sub _ _ _ hu) (p.sc hi) q (fun _ hz e =>
    p.within hi (mem_trace.mp hz).2 (p.narrow hu (mem_trace.mp hz).2 (mem_trace.mp hz).1) e.symm)

lemma Block.compare (p : Block F A B R C J) (hi : i ∈ C) (hj : j ∈ C)
    (le : hits F i B ≤ hits F j B) : traceOn F i B ⊆ traceOn F j B := by
  have g : (J ∪ (B \ normal F B)).card ≤ J.card + 1 := by
    have := card_union_le J (B \ normal F B)
    have := p.rem_normal B
    have := p.one
    omega
  by_cases e : hits F i B ≤ J.card
  · have a := eq_of_subset_of_card_le (p.fits hi).1 e
    rw [← a]; exact (p.fits hj).1
  have a := eq_of_subset_of_card_le (p.fits hj).2
    (by change _ ≤ hits F j B;omega)
  rw [a]
  exact (p.fits hi).2

lemma Block.maximum (p : Block F A B R C J) :
    ∃ u ∈ front F A C, C ⊆ traceOn F u R := by
  obtain ⟨i,hi,k⟩ := exists_max_image C (fun z => hits F z B) p.pc
  obtain ⟨u,hu,e⟩ := has_hit.mp (show 0 < hits F i A by have := p.two (p.sc hi); omega)
  have f := active_link hu hi e
  have g : traceOn F i B ⊆ front F B (traceOn F u R) :=
    front_trace _ _ (mem_trace.mpr ⟨e.symm,p.sc hi⟩)
  exact ⟨u,f,fun j hj => mem_trace.mpr ⟨p.spread f hj ((p.compare hj hi (k j hj)).trans g),p.sc hj⟩⟩

lemma Block.minrow (p : Block F A B R C J) :
    ∃ i ∈ C, hits F i A = C.card ∧ J.card ≤ hits F i B := by
  obtain ⟨i,hi,k⟩ := exists_min_image C (fun z => hits F z B) p.pc
  have s : front F A C ⊆ traceOn F i A := by
    intro u hu
    obtain ⟨a,j,hj,e⟩ := mem_front.mp hu
    have g : traceOn F j B ⊆ front F B (traceOn F u R) :=
      front_trace _ _ (mem_trace.mpr ⟨e,p.sc hj⟩)
    exact mem_trace.mpr ⟨(p.spread hu hi ((p.compare hi hj (k j hj)).trans g)).symm,a⟩
  have t := Subset.antisymm (front_trace F A hi) s
  exact ⟨i,hi,(congrArg card t).trans p.exactC,card_le_card (p.fits hi).1⟩

lemma Block.length (p : Block F A B R C J) (hu : u ∈ front F A C) :
    hits F u R + (8 - F.degree u) ≤ J.card + 1 := by
  have a := card_le_card (p.support hu)
  have b := p.left (front_sub _ _ _ hu)
  rw [p.frontB (front_sub _ _ _ hu)] at a
  have := card_union_le J (B \ normal F B)
  have := p.rem_normal B
  have := p.cost
  have := p.sizes
  have := p.cb
  omega

lemma Block.bounds (p : Block F A B R C J) :
    C.card ≤ J.card + 1 ∧ C.card + J.card ≤ 7 ∧ C.card ≤ 4 := by
  obtain ⟨u,hu,t⟩ := p.maximum
  have e : C.card ≤ hits F u R := card_le_card t
  obtain ⟨i,hi,a,b⟩ := p.minrow
  have := p.length hu
  have := p.degree i
  have := p.low i (p.sc hi)
  omega

lemma Block.distinct (p : Block F A B R C J) (q : Block F A B R E K) (ne : J ≠ K) :
    Disjoint C E ∧ Disjoint (front F A C) (front F A E) := by
  have d : Disjoint C E := disjoint_left.mpr fun i a b =>
    ne ((p.label i a).symm.trans (q.label i b))
  exact ⟨d,p.separate p.sc q.sc p.exactC q.exactC d⟩

lemma Block.overlap (p : Block F A B R C J) (q : Block F A B R E K)
    (ne : J ≠ K) (s : 7 ≤ C.card + E.card) : Disjoint J K := by
  apply Finset.disjoint_left.mpr
  intro v hv he
  have a : (C ∪ E).card ≤ hits F v R := card_le_card (union_subset (p.subset hv) (q.subset he))
  rw [card_union_of_disjoint (p.distinct q ne).1] at a
  have := p.six (p.sub hv)
  have := p.right (p.sub hv)
  omega

lemma Block.allNear (p : Block F A B R C J) (c : B.card = 7) (hi : i ∈ C) :
    traceOn F i A = front F A C ∧ traceOn F i B = J := by
  have b : normal F B = B := filter_true_of_mem fun v hv =>
    no_loss (p.seven c).2.2.1 p.top hv
  have t : traceOn F i B = J := by simpa only [b] using p.label i hi
  refine ⟨Subset.antisymm (front_trace F A hi) ?_,t⟩
  intro u hu
  obtain ⟨a,j,hj,e⟩ := mem_front.mp hu
  have s : traceOn F i B ⊆ front F B (traceOn F u R) := by
    rw [t]
    exact (p.fits hj).1.trans (front_trace _ _ (mem_trace.mpr ⟨e,p.sc hj⟩))
  exact mem_trace.mpr ⟨(p.spread hu hi s).symm,a⟩

lemma Block.alone (p : Block F A B R C J)
    (all : ∀ i ∈ R, traceOn F i (normal F B) ⊆ J) (c : B.card = 8) :
    4 ≤ J.card := by
  have s : front F B R ⊆ J ∪ (B \ normal F B) := by
    intro v hv
    obtain ⟨a,i,hi,e⟩ := mem_front.mp hv
    by_cases q : v ∈ normal F B
    · exact mem_union_left _ (all i hi (mem_trace.mpr ⟨e.symm,q⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨a,q⟩)
  have := card_le_card s
  have := p.minB c
  have := card_union_le J (B \ normal F B)
  have := p.rem_normal B
  have := p.one
  omega

lemma Block.noOther (p : Block F A B R C J) (m : C.card = 4) :
    ∀ x ∈ R, traceOn F x (normal F B) ⊆ J := by
  intro x hx
  obtain ⟨E,K,q,g⟩ := p.pick hx
  by_cases e : J = K
  · rwa [e]
  obtain ⟨i,hi,a,b⟩ := p.minrow
  have n := p.bounds
  have d := p.degree i
  have f := p.low i (p.sc hi)
  have t : hits F i R = 0 := by omega
  have aB := eq_of_subset_of_card_le (p.fits hi).1 (show hits F i B ≤ J.card by omega)
  obtain ⟨j,hj⟩ := q.pc
  have v := p.distinct q e
  have ne : i ≠ j := fun r => disjoint_left.mp v.1 hi (r.symm ▸ hj)
  obtain ⟨u,u1,u2⟩ := p.sat i j ne ((zero_iff _ _ _).mp t j (q.sc hj))
  have r : u ∉ R := fun hu => (zero_iff _ _ _).mp t u hu u1
  rw [p.rest,notMem_compl] at r
  exfalso
  rcases mem_union.mp r with hu|hu
  · exact disjoint_left.mp v.2 (active_link hu hi u1) (active_link hu hj u2)
  have g : u ∈ J := by rw [aB]; exact mem_trace.mpr ⟨u1,hu⟩
  have k : u ∈ K := by rw [← q.label j hj]; exact mem_trace.mpr ⟨u2,p.sj g⟩
  have := q.small
  exact disjoint_left.mp (p.overlap q e (by omega)) g k

lemma Block.triple (p : Block F A B R C J) : C.card = 3 := by
  have := p.small
  have := p.bounds
  by_contra n
  have m : C.card = 4 := by omega
  have all := p.noOther m
  have c : B.card = 7 := by
    by_contra t
    have := p.cb
    have := p.alone all (by omega)
    omega
  obtain ⟨u,hu,s⟩ := p.maximum
  have l := p.length hu
  have q : C = traceOn F u R := eq_of_subset_of_card_le s (show hits F u R ≤ C.card by omega)
  have b : normal F B = B := filter_true_of_mem fun v hv =>
    no_loss (p.seven c).2.2.1 p.top hv
  have g : R ⊆ traceOn F u R := by
    intro i hi
    have a : traceOn F i B ⊆ J := by simpa only [b] using all i hi
    obtain ⟨z,hz⟩ := p.pc
    have d := a.trans ((p.fits hz).1.trans (front_trace _ _ (s hz)))
    refine mem_trace.mpr ⟨p.force (front_sub _ _ _ hu) hi d ?_, hi⟩
    rw [← q]
    exact fun _ w => p.within w hi (all i hi)
  rw [← q] at g
  have := card_le_card g
  have := p.cr
  omega

/- One maximal class. Its three labels share an ordinary neighbor
   with each other label, so no residual edge meets the class. -/
structure UnitBlock (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A B R C J : Finset (Fin 23)) : Prop extends Block F A B R C J where
  allJ : ∀ i ∈ R, traceOn F i (normal F B) ⊆ J

lemma UnitBlock.zero (h : UnitBlock F A B R C J) (hi : i ∈ C) :
    hits F i R = 0 := (zero_iff _ _ _).mpr fun _ r => h.within hi r (h.allJ _ r)

lemma UnitBlock.active (h : UnitBlock F A B R C J) :
    (front F B R).card ≤ J.card + loss F B := by
  have s : front F B R ⊆ J ∪ (B \ normal F B) := by
    intro v hv
    obtain ⟨a,i,hi,e⟩ := mem_front.mp hv
    by_cases q : v ∈ normal F B
    · exact mem_union_left _ (h.allJ i hi (mem_trace.mpr ⟨e.symm,q⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨a,q⟩)
  have := card_le_card s
  have := card_union_le J (B \ normal F B)
  have := h.rem_normal B
  omega

lemma Side.few (h : Side F A B R) (s : T ⊆ R) :
    (T.filter fun z => hits F z A = 2).card ≤ 2 := by
  let L := T.filter fun z => hits F z A = 2
  by_cases a : L.Nonempty
  · obtain ⟨i,hi⟩ := a
    have r := mem_filter.mp hi
    let D := L \ {i}
    have b : D ⊆ F.neighborFinset i := by
      intro j hj
      obtain ⟨l,n⟩ := mem_sdiff.mp hj
      obtain ⟨m,e⟩ := mem_filter.mp l
      exact (F.mem_neighborFinset _ _).mpr (h.sparse (s r.1) (s m) r.2 e
        (fun v => n (mem_singleton.mpr v)))
    have t : D ⊆ R := fun _ p => s (mem_filter.mp (mem_sdiff.mp p).1).1
    have f : indep F D := free_part (independent_neighbors F h.tf i) b
    have d := h.control t f
    have q : mass F D A = D.card * 2 :=
      exact_mass fun _ p => (mem_filter.mp (mem_sdiff.mp p).1).2
    have g : D.card + 1 = L.card := by
      simpa only [card_singleton] using card_split (singleton_subset_iff.mpr hi)
    have := h.cr
    change L.card ≤ 2
    omega
  change L.card ≤ 2
  rw [not_nonempty_iff_eq_empty.mp a,card_empty]
  decide

lemma Side.weight (h : Side F A B R) (s : T ⊆ R) : 3*T.card ≤ mass F T A + 2 := by
  let L := T.filter fun z => hits F z A = 2
  have sub : L ⊆ T := filter_subset _ _
  have g : mass F L A = L.card * 2 := exact_mass fun _ p => (mem_filter.mp p).2
  have b : (T \ L).card * 3 ≤ mass F (T \ L) A := by
    apply floor_sum
    intro i hi
    obtain ⟨r,q⟩ := mem_sdiff.mp hi
    have n : hits F i A ≠ 2 := fun e => q (mem_filter.mpr ⟨r,e⟩)
    have := h.two (s r)
    omega
  have := card_split sub
  have := msplit F A sub
  have : L.card ≤ 2 := h.few s
  omega

lemma UnitBlock.short (h : UnitBlock F A B R C J) (c : B.card = 8) : False := by
  have e := h.active
  have f := h.minB c
  have g := h.bounds
  have d := h.triple
  have l := h.one
  have w : J.card = 4 := by omega
  have t : C.card * 4 ≤ mass F C B := floor_sum fun _ p =>
    w ▸ (show J.card ≤ hits F _ B from card_le_card (h.fits p).1)
  have b := (h.rev c).weight (show R \ C ⊆ R from sdiff_subset)
  have u := card_split h.sc
  have a := msplit F B h.sc
  have n := h.sizes
  have k := h.excess (front_sub F B R)
  rw [h.act,h.second,sym_mass F B R] at k
  omega

lemma force_positive (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (hj : j ∈ S)
    (e : F.Adj i j) : 0 < hits F i S := has_hit.mpr ⟨_,hj,e⟩

lemma le_other (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (hi : i ∈ S) :
    hits F i S < S.card := by
  by_contra! n
  exact F.loopless.irrefl i (full_hits.mp (le_antisymm (hits_le _ _ _) n) i hi)

lemma three_tail (tf : F.CliqueFree 3) (d : D.card = 3) (t : I.card = 2)
    (m : mass F D I ≤ 5) (g : ∀ i ∈ D, 0 < hits F i I) :
    mass F D D + 2 * mass F D I < 12 := by
  by_contra! n
  let a := fun i => hits F i D + 2 * hits F i I
  have high : ∀ i ∈ D, a i ≤ 4 := by
    intro i hi
    have q := hits_le F i I
    have r := le_other F hi
    unfold a
    by_cases b : 0 < hits F i D
    · obtain ⟨j,hj,e⟩ := has_hit.mp b
      have := no_meet tf e I
      have := g j hj
      omega
    omega
  have low : D.card * 4 ≤ ∑ i ∈ D, a i := by
    unfold a
    rw [sum_add_distrib,← mul_sum,d]
    exact n
  have z : ∃ i ∈ D, ∃ j ∈ D, F.Adj i j := by
    by_contra! no
    have w := mass_zero F (show indep F D from no)
    omega
  obtain ⟨i,hi,j,hj,e⟩ := z
  have b := eq_at_bound high low hi
  have c := eq_at_bound high low hj
  unfold a at b c
  have := no_meet tf e D
  have := no_meet tf e I
  omega

lemma UnitBlock.ordinary (h : UnitBlock F A B R C J) (c : B.card = 7) :
    BridgeCase.normal F B = B :=
  filter_true_of_mem fun _ hv => no_loss (h.seven c).2.2.1 h.top hv

lemma UnitBlock.nine (h : UnitBlock F A B R C J) (c : B.card = 7) :
    J.card = 4 ∧ 12 ≤ mass F R R ∧ mass F C A = 9 := by
  have x := h.seven c
  have a : ∀ i ∈ C, hits F i A = 3 := by
    intro i hi
    change (traceOn F i A).card = 3
    rw [(h.allNear c hi).1,h.exactC,h.triple]
  obtain ⟨i,hi⟩ := h.pc
  have d := h.degree i
  have y : hits F i B = J.card := congrArg card (h.allNear c hi).2
  rw [h.zero hi,a i hi,y] at d
  have := h.charge (h.sc hi)
  have := h.low i (h.sc hi)
  have w : J.card = 4 := by omega
  have t := h.excess (front_sub F B R)
  rw [h.act] at t
  have := h.active
  have := h.total
  exact ⟨w,by omega,by rw [exact_mass a,h.triple]⟩

lemma UnitBlock.trace (h : UnitBlock F A B R C J) (c : B.card = 7)
    (hu : u ∈ front F A C) (s : C ⊆ traceOn F u R) :
    hits F u R = 5 ∧ front F B (traceOn F u R) = J := by
  have l := h.support hu
  simp only [h.ordinary c,sdiff_self,bot_eq_empty,union_empty] at l
  obtain ⟨i,hi⟩ := h.pc
  have a := (h.fits hi).1.trans (front_trace _ _ (s hi))
  have b := Subset.antisymm l a
  have g := h.frontB (front_sub _ _ _ hu)
  rw [b,(h.nine c).1] at g
  have := h.left (front_sub _ _ _ hu)
  have := h.length hu
  have := (h.nine c).1
  have := no_loss (h.seven c).2.1 h.top (front_sub _ _ _ hu)
  exact ⟨by omega,b⟩

lemma UnitBlock.impossible (h : UnitBlock F A B R C J) : False := by
  by_cases a : B.card = 8
  · exact h.short a
  have c : B.card = 7 := by have := h.cb;omega
  obtain ⟨u,hu,s⟩ := h.maximum
  let S := traceOn F u R
  let I := S \ C
  let D := R \ S
  obtain ⟨size,e⟩ := h.trace c hu s
  change S.card = 5 at size
  change front F B S = J at e
  change C ⊆ S at s
  have sr : S ⊆ R := inter_subset_right
  have t : D.card = 3 := by rw [show D = R \ S from rfl,card_sdiff_of_subset sr,(h.seven c).1,size]
  have i2 : I.card = 2 := by rw [show I = S \ C from rfl,card_sdiff_of_subset s,size,h.triple]
  have ir : I ⊆ R := sdiff_subset.trans sr
  have g : ∀ i ∈ D, 0 < hits F i I := by
    intro i hi
    obtain ⟨r,n⟩ := mem_sdiff.mp hi
    by_contra! no
    have q : traceOn F i B ⊆ J := by simpa only [h.ordinary c] using h.allJ i r
    rw [← e] at q
    refine n (mem_trace.mpr ⟨h.force (front_sub _ _ _ hu) r q ?_,r⟩)
    intro z hz y
    have nz : z ∉ C := fun a => (zero_iff _ _ _).mp (h.zero a) i r y
    exact (zero_iff _ _ _).mp (Nat.eq_zero_of_le_zero no) z (mem_sdiff.mpr ⟨hz,nz⟩) y.symm
  have m : mass F D I ≤ 5 := by
    have d := h.control sr (trace_ind h.tf u R)
    rw [size,(h.seven c).1,← msplit F A s,(h.nine c).2.2] at d
    change 7 * 5 + 8 ≤ 2 * (mass F I A + 9) + 12 at d
    have x : mass F I B ≥ I.card * 1 := floor_sum fun z p => h.cover c z (ir p)
    have y : mass F I A + mass F I B + mass F I R ≤ I.card * 7 := by
      unfold mass
      rw [← sum_add_distrib,← sum_add_distrib]
      apply cap_sum
      intro z hz
      rw [h.degree]
      exact h.low _ (ir hz)
    have v := msplit' F I sr
    rw [sym_mass F D I]
    change mass F I D + mass F I S = mass F I R at v
    omega
  have b : mass F D S = mass F D I := by
    have z : mass F D C = 0 := by
      rw [sym_mass]
      exact no_mass fun _ p _ r => (zero_iff _ _ _).mp (h.zero p) _ (mem_sdiff.mp r).1
    have v := msplit' F D s
    rw [z,add_zero] at v
    exact v.symm
  have y := edge_split F (disjoint_complement R S)
  rw [union_sdiff_of_subset sr,mass_zero F (show indep F S from trace_ind h.tf u R),
    sym_mass F S] at y
  change mass F R R = 0 + mass F D D + 2 * mass F D S at y
  have := three_tail h.tf t i2 m g
  have := (h.nine c).2.1
  omega

/- Two maximal classes occupy six labels and six active rows.
   The remaining rows see every remaining label. -/
structure Duo (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A B R C J E K Z U : Finset (Fin 23)) : Prop extends Block F A B R C J where
  other : Block F A B R E K
  ne : J ≠ K
  rz : Z = R \ (C ∪ E)
  ru : U = front F A R \ (front F A C ∪ front F A E)

lemma Duo.reverse (h : Duo F A B R C J E K Z U) : Duo F A B R E K C J Z U :=
  ⟨h.other,h.toBlock,h.ne.symm,by rw [union_comm,h.rz],by rw [union_comm,h.ru]⟩

lemma Duo.parts (h : Duo F A B R C J E K Z U) :
    Disjoint C E ∧ Disjoint (front F A C) (front F A E) := h.distinct h.other h.ne

lemma Duo.sz (h : Duo F A B R C J E K Z U) :
    Z.card + 6 = R.card ∧ U.card = Z.card := by
  have a := card_split (union_subset h.sc h.other.sc)
  have b := card_split (union_subset (front_mono F A h.sc) (front_mono F A h.other.sc))
  rw [← h.rz,card_union_of_disjoint h.parts.1,h.triple,h.other.triple] at a
  rw [← h.ru,card_union_of_disjoint h.parts.2,h.exactC,h.other.exactC,h.triple,
    h.other.triple,h.live] at b
  omega

lemma Duo.zr (h : Duo F A B R C J E K Z U) : Z ⊆ R := by rw [h.rz];exact sdiff_subset

lemma Duo.ua (h : Duo F A B R C J E K Z U) : U ⊆ front F A R := by rw [h.ru];exact sdiff_subset

lemma Duo.pickZ (h : Duo F A B R C J E K Z U) : Z.Nonempty ∧ U.Nonempty := by
  have := h.sz
  have := h.cr
  exact ⟨card_pos.mp (by omega),card_pos.mp (by omega)⟩

lemma Duo.out (h : Duo F A B R C J E K Z U) (hu : u ∈ U) :
    traceOn F u R ⊆ Z := by
  have a := front_sub _ _ _ (h.ua hu)
  rw [h.ru,← front_union] at hu
  rw [h.rz]
  intro i hi
  obtain ⟨e,r⟩ := mem_trace.mp hi
  exact mem_sdiff.mpr ⟨r,fun b => (mem_sdiff.mp hu).2 (mem_front_of a b e)⟩

lemma Duo.onU (h : Duo F A B R C J E K Z U) (hu : u ∈ U) :
    traceOn F u R = Z ∧ miss F u B + Z.card = 3 ∧ 8 - F.degree u + Z.card = 2 := by
  have s := h.out hu
  obtain ⟨a,i,hi,e⟩ := mem_front.mp (h.ua hu)
  have b := h.left a
  have p := h.meetB a hi e
  have d : hits F u R ≤ Z.card := card_le_card s
  have k := h.sz
  have l := h.sizes
  have q := pay F a
  have := h.cost
  have t := h.cb
  have r : miss F u B + Z.card ≥ 3 := by
    by_cases c : B.card = 7
    · have := h.cover c i hi
      omega
    have := (h.rev (by omega)).two hi
    omega
  exact ⟨eq_of_subset_of_card_le s (show Z.card ≤ hits F u R by omega),by omega,by omega⟩

lemma Duo.budget (h : Duo F A B R C J E K Z U) :
    loss F A + Z.card = 2 ∧ loss F B = 0 := by
  obtain ⟨u,hu⟩ := h.pickZ.2
  have := h.sz
  have := h.cost
  have := pay F (front_sub _ _ _ (h.ua hu))
  have := h.onU hu
  omega

lemma Duo.high (h : Duo F A B R C J E K Z U) (hi : i ∈ R) :
    F.degree i = 7 := by
  have := h.low _ hi
  have := h.charge hi
  have := h.sz
  have := h.budget
  omega

lemma Duo.regular (h : Duo F A B R C J E K Z U) :
    normal F B = B := filter_true_of_mem fun _ hv => no_loss h.budget.2 h.top hv

lemma Duo.zsize (h : Duo F A B R C J E K Z U) :
    (front F B Z).card + Z.card = 3 := by
  obtain ⟨u,hu⟩ := h.pickZ.2
  have g := h.frontB (front_sub _ _ _ (h.ua hu))
  rw [(h.onU hu).1] at g
  rw [g]
  exact (h.onU hu).2.1

lemma Duo.ztrace (h : Duo F A B R C J E K Z U) (hi : i ∈ Z) :
    traceOn F i B = front F B Z := by
  apply eq_of_subset_of_card_le (front_trace F B hi)
  change _ ≤ hits F i B
  have := h.sizes
  have := h.sz
  have := h.zsize
  have := h.cb
  by_cases c : B.card = 7
  · have := h.cover c i (h.zr hi)
    omega
  have := (h.rev (by omega)).two (h.zr hi)
  omega

lemma Duo.zz (h : Duo F A B R C J E K Z U) : indep F Z := by
  obtain ⟨u,hu⟩ := h.pickZ.2
  rw [← (h.onU hu).1]
  exact trace_ind h.tf u _

lemma Duo.below (h : Duo F A B R C J E K Z U) : front F B Z ⊆ J ∨ front F B Z ⊆ K := by
  obtain ⟨i,hi⟩ := h.pickZ.1
  obtain ⟨T,L,g,s⟩ := h.pick (h.zr hi)
  rw [h.regular,h.ztrace hi] at s
  by_cases a : J = L
  · exact Or.inl (a.symm ▸ s)
  by_cases b : K = L
  · exact Or.inr (b.symm ▸ s)
  have r : T ⊆ Z := by
    rw [h.rz]
    intro t ht
    exact mem_sdiff.mpr ⟨g.sc ht,fun e => (mem_union.mp e).elim
      (disjoint_right.mp (h.distinct g a).1 ht) (disjoint_right.mp (h.other.distinct g b).1 ht)⟩
  have := card_le_card r
  have := h.sz
  have := h.cr
  have := g.triple
  omega

lemma Duo.exclusive (h : Duo F A B R C J E K Z U) (s : front F B Z ⊆ J) :
    Disjoint (front F B Z) K := by
  apply Finset.disjoint_left.mpr
  intro v hv hk
  have t : Z ⊆ traceOn F v R := by
    intro i hi
    have q : v ∈ traceOn F i B := by rw [h.ztrace hi];exact hv
    exact mem_trace.mpr ⟨(mem_trace.mp q).1.symm,h.zr hi⟩
  have g : R ⊆ traceOn F v R := by
    have b := union_subset h.sc h.other.sc
    have a := union_subset (union_subset (h.subset (s hv)) (h.other.subset hk)) t
    rwa [h.rz,union_sdiff_of_subset b] at a
  have d : R.card ≤ hits F v R := card_le_card g
  have := h.cr
  have := h.right (h.sub (s hv))
  have := h.six (h.sub (s hv))
  omega

lemma Duo.labelB (h : Duo F A B R C J E K Z U) (hi : i ∈ C) :
    traceOn F i B = J := by simpa only [h.regular] using h.label i hi

lemma Duo.strict (h : Duo F A B R C J E K Z U) (hu : u ∈ front F A C) :
    C ⊆ traceOn F u R ∧ front F B (traceOn F u R) = J ∧ Disjoint E (traceOn F u R) := by
  obtain ⟨a,i,hi,e⟩ := mem_front.mp hu
  have g := h.support hu
  simp only [h.regular,sdiff_self,bot_eq_empty,union_empty] at g
  have b := (h.fits hi).1.trans (front_trace _ _ (mem_trace.mpr ⟨e,h.sc hi⟩))
  have eq := Subset.antisymm g b
  refine ⟨?_,eq,?_⟩
  · intro j hj
    exact mem_trace.mpr ⟨h.spread hu hj (by rw [eq,h.labelB hj]),h.sc hj⟩
  apply Finset.disjoint_left.mpr
  intro j hj t
  have q : K ⊆ J := by
    rw [← h.other.label j hj]
    exact h.narrow hu (h.other.sc hj) (mem_trace.mp t).1
  exact disjoint_left.mp h.parts.1 hi (h.other.upperJ i (h.sc hi) (by rwa [h.label i hi]))

lemma Duo.leftAll (h : Duo F A B R C J E K Z U) (s : front F B Z ⊆ J)
    (hu : u ∈ front F A C) : Z ⊆ traceOn F u R := by
  obtain ⟨l,e,d⟩ := h.strict hu
  intro i hi
  have g : traceOn F i B ⊆ front F B (traceOn F u R) := by rwa [e,h.ztrace hi]
  refine mem_trace.mpr ⟨h.force (front_sub _ _ _ hu) (h.zr hi) g ?_,h.zr hi⟩
  intro z hz
  by_cases a : z ∈ C
  · exact h.within a (h.zr hi) (by rwa [h.regular,h.ztrace hi])
  have b : z ∈ Z := by
    rw [h.rz]
    exact mem_sdiff.mpr ⟨(mem_trace.mp hz).2,fun q => (mem_union.mp q).elim a (disjoint_right.mp d hz)⟩
  exact h.zz z b i hi

lemma Duo.rightAll (h : Duo F A B R C J E K Z U) (s : front F B Z ⊆ J)
    (hu : u ∈ front F A E) : traceOn F u R = E := by
  obtain ⟨l,e,d⟩ := h.reverse.strict hu
  refine Subset.antisymm ?_ l
  intro i hi
  by_contra n
  have z : i ∈ Z := by
    rw [h.rz]
    exact mem_sdiff.mpr ⟨(mem_trace.mp hi).2,fun q => (mem_union.mp q).elim (disjoint_right.mp d hi) n⟩
  obtain ⟨v,hv,a⟩ := has_hit.mp (h.normalB (h.zr z))
  have b : v ∈ B := (mem_filter.mp hv).1
  have y : v ∈ K := by rw [← e];exact active_link b hi a
  exact disjoint_left.mp (h.exclusive s) (active_link b z a) y

lemma Duo.highRow (h : Duo F A B R C J E K Z U) (hu : u ∈ front F A C) :
    F.degree u = 8 := by
  obtain ⟨v,hv⟩ := h.pickZ.2
  have n : v ≠ u := by
    intro e
    rw [h.ru] at hv
    exact (mem_sdiff.mp hv).2 (mem_union_left _ (e.symm ▸ hu))
  have a : 8 - F.degree u + (8 - F.degree v) ≤ loss F A :=
    pair_sum_le (f := fun z => 8 - F.degree z) (front_sub _ _ _ hu)
      (front_sub _ _ _ (h.ua hv)) n
  have := h.budget
  have := h.onU hv
  have := h.top u
  omega

lemma Duo.kr (h : Duo F A B R C J E K Z U) (s : front F B Z ⊆ J) :
    K.card + Z.card = 4 := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (front F A E).card by rw [h.other.exactC,h.other.triple];decide)
  have f := h.frontB (front_sub _ _ _ hu)
  rw [(h.reverse.strict hu).2.1] at f
  have q : hits F u R = 3 := (congrArg card (h.rightAll s hu)).trans h.other.triple
  have := h.left (front_sub _ _ _ hu)
  have := h.reverse.highRow hu
  have := h.sz
  have := h.sizes
  have := h.cb
  omega

lemma Duo.calm (h : Duo F A B R C J E K Z U) (s : front F B Z ⊆ J)
    (hi : i ∈ C) : hits F i R = 0 := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (front F A C).card by rw [h.exactC,h.triple];decide)
  have f := h.frontB (front_sub _ _ _ hu)
  rw [(h.strict hu).2.1] at f
  have g : (C ∪ Z).card ≤ hits F u R :=
    card_le_card (union_subset (h.strict hu).1 (h.leftAll s hu))
  have d : Disjoint C Z := by
    rw [h.rz]
    exact (disjoint_complement R (C ∪ E)).mono_left subset_union_left
  rw [card_union_of_disjoint d,h.triple] at g
  have a : (front F A C).card ≤ hits F i A := by
    apply card_le_card
    intro v hv
    exact mem_trace.mpr ⟨(mem_trace.mp ((h.strict hv).1 hi)).1.symm,front_sub _ _ _ hv⟩
  rw [h.exactC,h.triple] at a
  have b : hits F i B = J.card := congrArg card (h.labelB hi)
  have := h.left (front_sub _ _ _ hu)
  have := h.highRow hu
  have := h.sz
  have := h.sizes
  have := h.cb
  have := h.degree i
  have := h.low _ (h.sc hi)
  omega

lemma Duo.forced (h : Duo F A B R C J E K Z U) (s : front F B Z ⊆ J)
    (hi : i ∈ E) : traceOn F i R = Z := by
  have d : traceOn F i R ⊆ Z := by
    rw [h.rz]
    intro j hj
    obtain ⟨e,jr⟩ := mem_trace.mp hj
    refine mem_sdiff.mpr ⟨jr,fun q => ?_⟩
    rcases mem_union.mp q with a|a
    · exact (zero_iff _ _ _).mp (h.calm s a) i (h.other.sc hi) e.symm
    exact h.other.free i hi j a e
  apply eq_of_subset_of_card_le d
  change _ ≤ hits F i R
  have b : hits F i B = K.card := congrArg card (h.reverse.labelB hi)
  have a : hits F i A ≤ (front F A E).card := card_le_card (front_trace _ _ hi)
  rw [h.other.exactC,h.other.triple] at a
  have := h.high (h.other.sc hi)
  have := h.degree i
  have := h.kr s
  omega

lemma Duo.finish (h : Duo F A B R C J E K Z U) (s : front F B Z ⊆ J) : False := by
  obtain ⟨i,hi⟩ := h.pickZ.1
  have e : E ⊆ traceOn F i R := by
    intro j hj
    have q : i ∈ traceOn F j R := by rwa [h.forced s hj]
    exact mem_trace.mpr ⟨(mem_trace.mp q).1.symm,h.other.sc hj⟩
  have d : Disjoint (front F A C) U := by
    rw [h.ru]
    exact (disjoint_complement _ _).mono_left subset_union_left
  have r : front F A C ∪ U ⊆ traceOn F i A := by
    intro u hu
    rcases mem_union.mp hu with a|a
    · exact mem_trace.mpr ⟨(mem_trace.mp (h.leftAll s a hi)).1.symm,front_sub _ _ _ a⟩
    have b : i ∈ traceOn F u R := by rwa [(h.onU a).1]
    exact mem_trace.mpr ⟨(mem_trace.mp b).1.symm,front_sub _ _ _ (h.ua a)⟩
  have a : (front F A C ∪ U).card ≤ hits F i A := card_le_card r
  rw [card_union_of_disjoint d,h.exactC,h.triple] at a
  have b : E.card ≤ hits F i R := card_le_card e
  have q : hits F i B = (front F B Z).card := congrArg card (h.ztrace hi)
  have := h.other.triple
  have := h.sz
  have := h.zsize
  have := h.degree i
  have := h.low _ (h.zr hi)
  omega

lemma Full.impossible (h : Full F A B R) : False := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < R.card by have := h.cr;omega)
  obtain ⟨C,J,p,_⟩ := h.pick hi
  by_cases a : ∀ i ∈ R, traceOn F i (normal F B) ⊆ J
  · exact (show UnitBlock F A B R C J from ⟨p,a⟩).impossible
  push Not at a
  obtain ⟨j,hj,b⟩ := a
  obtain ⟨E,K,q,t⟩ := h.pick hj
  have g : Duo F A B R C J E K (R \ (C ∪ E))
      (front F A R \ (front F A C ∪ front F A E)) :=
    ⟨p,q,fun e => b (e.symm ▸ t),rfl,rfl⟩
  rcases g.below with v|v
  · exact g.finish v
  exact g.reverse.finish v

lemma Side.fewer (h : Side F A B R) : B.card = 8 ∧ (front F A R).card ≤ 6 := by
  have t := h.upper
  have n : (front F A R).card ≠ R.card :=
    fun e => (show Full F A B R from ⟨h,e⟩).impossible
  by_cases a : B.card = 7
  · rw [(h.seven a).2.2.2,h.ca] at n
    exact False.elim (n (h.seven a).1.symm)
  have := h.cb
  have := h.sizes
  omega

/- Both sides now have size eight. The seven labels meet only
   five or six vertices of each side. -/
lemma Side.mirror (h : Side F A B R) : Side F B A R := h.rev h.fewer.1

lemma Side.r7 (h : Side F A B R) : R.card = 7 := by
  have := h.fewer
  have := h.sizes
  omega

lemma Side.ax (h : Side F A B R) :
    5 ≤ (front F A R).card ∧ (front F A R).card ≤ 6 :=
  ⟨h.mirror.minB h.ca,h.fewer.2⟩

lemma Side.hall_cap (h : Side F A B R) (s : T ⊆ R) (g : indep F T) :
    T.card ≤ (front F A R).card := (h.hall s g).trans (card_le_card (front_mono _ _ s))

lemma Side.rim (h : Side F A B R) :
    ∃ i ∈ R, ∃ j ∈ R, F.Adj i j := by
  by_contra! no
  have := h.hall_cap (Subset.refl R) no
  have := h.ax
  have := h.r7
  omega

lemma Side.price (h : Side F A B R) (hu : u ∈ A) :
    miss F u B = hits F u R + (8 - F.degree u) := h.mirror.right hu

lemma Side.sixA (h : Side F A B R) (hu : u ∈ A) : miss F u B ≤ 6 :=
  h.mirror.six hu

lemma Side.ordinary (h : Side F A B R) (hu : u ∈ A) (d : F.degree u = 8) :
    miss F u B = hits F u R := by rw [h.price hu,d];omega

lemma Side.active (h : Side F A B R) (hu : u ∈ A) (hi : i ∈ R) (e : F.Adj u i)
    (d : F.degree u = 8) : 3 ≤ hits F u R :=
  h.mirror.long (mem_front_of hu hi e) d

lemma Side.capA (h : Side F A B R) (hi : i ∈ R) (hj : j ∈ R) (e : F.Adj i j) :
    hits F i A + hits F j A ≤ (front F A R).card := by
  have q := card_le_card (union_subset (front_trace F A hi) (front_trace F A hj))
  rwa [card_union_of_disjoint (traces_disjoint h.tf e _)] at q

lemma Side.hits3 (h : Side F A B R) (hi : i ∈ R) (p : ¬light F A B i)
    (d : 0 < hits F i R) : hits F i A = 3 ∧ hits F i B = 3 ∧ hits F i R = 1 := by
  have := h.heavy h.fewer.1 hi p
  have := h.degree i
  have := h.low _ hi
  omega

lemma Side.core (h : Side F A B R) (hi : i ∈ R) (hj : j ∈ R) (e : F.Adj i j)
    (n : hits F i A + hits F j A = 6) :
    traceOn F i A ∪ traceOn F j A = front F A R := by
  apply eq_of_subset_of_card_le (union_subset (front_trace F A hi) (front_trace F A hj))
  rw [card_union_of_disjoint (traces_disjoint h.tf e _)]
  exact h.ax.2.trans n.ge

lemma Side.comp (h : Side F A B R) (hi : i ∈ R) (hj : j ∈ R) (e : F.Adj i j)
    (n : hits F i A + hits F j A = 6) :
    traceOn F j A = front F A R \ traceOn F i A := by
  rw [← h.core hi hj e n]
  ext u
  have d := traces_disjoint h.tf e A
  simp only [mem_sdiff,mem_union]
  exact ⟨fun p => ⟨Or.inr p,disjoint_right.mp d p⟩,fun p => p.1.resolve_left p.2⟩

lemma Side.long_miss (h : Side F A B R) (hu : u ∈ A) (d : 5 ≤ hits F u R)
    (b : loss F B = 0) : (front F B R).card ≤ miss F u B := by
  rw [← h.frontB hu]
  apply card_le_card
  intro v hv
  obtain ⟨t,_⟩ := mem_filter.mp hv
  have r := h.long hv (no_loss b h.top t)
  rw [h.avoidB hu]
  refine mem_sdiff.mpr ⟨t,fun z => ?_⟩
  have := no_meet h.tf (mem_trace.mp z).1 R
  have := h.r7
  omega

lemma Side.six_one (h : Side F A B R) (hu : u ∈ A) (hv : v ∈ A)
    (e : miss F u B = 6) (ne : v ≠ u) : miss F v B ≤ 4 := by
  have := h.mirror.pair hu hv ne
  omega

lemma Side.regular_pair (h : Side F A B R) (hu : u ∈ A) (hv : v ∈ A)
    (d : F.degree u ≠ 8) (ne : v ≠ u) : F.degree v = 8 := by
  have a : 8 - F.degree u + (8 - F.degree v) ≤ loss F A :=
    pair_sum_le (f := fun z => 8 - F.degree z) hu hv ne
  have := h.one
  have := h.top u
  have := h.top v
  omega

/- Suppose no residual edge has two nonexceptional endpoints.
   A label with both coordinates two makes the residual graph a star. -/
def covered (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (A B R : Finset (Fin 23)) :=
  ∀ i ∈ R, ∀ j ∈ R, F.Adj i j → light F A B i ∨ light F A B j

structure Star (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A B R I : Finset (Fin 23)) (x : Fin 23) : Prop extends Side F A B R where
  xr : x ∈ R
  xa : hits F x A = 2
  xb : hits F x B = 2
  ii : I = R \ {x}
  free : indep F I

lemma Star.reverse (h : Star F A B R I x) : Star F B A R I x :=
  ⟨h.mirror,h.xr,h.xb,h.xa,h.ii,h.free⟩

lemma Star.si (h : Star F A B R I x) : I ⊆ R := by rw [h.ii]; exact sdiff_subset

lemma Star.ci (h : Star F A B R I x) : I.card = 6 := by
  rw [h.ii,card_sdiff_of_subset (singleton_subset_iff.mpr h.xr),card_singleton,h.r7]

lemma Star.rows (h : Star F A B R I x) : (front F A R).card = 6 := by
  have := h.ax
  have := h.hall_cap h.si h.free
  have := h.ci
  omega

lemma Star.reg (h : Star F A B R I x) (hi : i ∈ I) :
    3 ≤ hits F i A ∧ 3 ≤ hits F i B ∧ hits F i R ≤ 1 := by
  have e : i ≠ x := by rw [h.ii] at hi;simpa using (mem_sdiff.mp hi).2
  have := h.cross h.fewer.1 h.xr (h.si hi) e
  have := h.cross h.fewer.1 (h.si hi) h.xr e.symm
  have := h.degree i
  have := h.low _ (h.si hi)
  have := h.xa
  have := h.xb
  omega

lemma Star.internal_eq (h : Star F A B R I x) :
    mass F R R = 2 * hits F x R := by
  have b := ind_account F (singleton_subset_iff.mpr h.xr) (by simp [indep])
  rw [← h.ii,mass_zero F h.free,zero_add,show mass F {x} R = hits F x R from sum_singleton _ _] at b
  exact b.symm

lemma Star.xdeg (h : Star F A B R I x) :
    hits F x R = 2 ∨ hits F x R = 3 := by
  have := h.degree x
  have := h.charge h.xr
  have := h.r7
  have := h.low x h.xr
  have := h.xa
  have := h.xb
  omega

lemma Star.two_cost (h : Star F A B R I x) (c : hits F x R = 2) :
    F.degree x = 6 ∧ loss F A = 0 ∧ loss F B = 0 ∧ gaps F A B = 22 := by
  have := h.degree x
  have := h.charge h.xr
  have := h.r7
  have := h.xa
  have := h.xb
  have := h.internal_eq
  have := h.total
  omega

lemma Star.four_bound (h : Star F A B R I x) (c : hits F x R = 2) (hu : u ∈ A) :
    miss F u B ≤ 4 := by
  obtain ⟨dx,l,r,_⟩ := h.two_cost c
  have g := no_loss l h.top hu
  have e := h.ordinary hu g
  by_contra! n
  have t := h.long_miss hu (by omega) r
  rw [h.reverse.rows] at t
  have d : ¬ F.Adj u x := by
    intro a
    have := no_meet h.tf a R
    have := h.r7
    omega
  have ne : u ≠ x := fun a => disjoint_left.mp h.ar hu (a.symm ▸ h.xr)
  have p : u ∉ ({x} : Finset _) := by simpa using ne
  have f : indep F (insert u {x}) := indep_add (by simp [indep]) (by simpa using d)
  have b : Disjoint B (insert u {x}) := by
    apply Finset.disjoint_left.mpr
    intro j hj a
    rcases mem_insert.mp a with a|a
    · exact disjoint_left.mp h.da hu (a ▸ hj)
    exact disjoint_left.mp h.br hj ((mem_singleton.mp a).symm ▸ h.xr)
  have m := h.move h.fb f b
  rw [sum_insert p,sum_singleton,g,dx,mass_insert F p,
    show mass F {x} B = hits F x B from sum_singleton _ _,h.xb] at m
  have z := h.fees B
  rw [h.fewer.1] at z
  have := miss_sum F u B
  have := h.fewer
  omega

abbrev fours (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (A R : Finset (Fin 23)) :=
  A.filter fun u => hits F u R = 4

lemma Star.quad (h : Star F A B R I x) (c : hits F x R = 2) :
    (fours F A R).card = 4 ∧ fours F A R ⊆ front F A R := by
  let S := front F A R
  let U := fours F A R
  have sub : U ⊆ S := by
    intro u hu
    obtain ⟨a,b⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨a,by omega⟩
  have r : mass F U R = U.card * 4 := exact_mass fun _ p => (mem_filter.mp p).2
  obtain ⟨_,l,_,g⟩ := h.two_cost c
  have q : mass F (S \ U) R = (S \ U).card * 3 := by
    apply exact_mass
    intro u p
    obtain ⟨a,b⟩ := mem_sdiff.mp p
    have hu := front_sub _ _ _ a
    have d := no_loss l h.top hu
    have j := h.mirror.long a d
    have k := h.four_bound c hu
    have := h.ordinary hu d
    have n : hits F u R ≠ 4 := fun e => b (mem_filter.mpr ⟨hu,e⟩)
    omega
  have m : mass F S R = mass F A R := front_mass F A R
  have u := h.mirror.second
  rw [gaps_sym,g] at u
  have t := card_split sub
  have e : S.card = 6 := h.rows
  have := msplit F R sub
  exact ⟨show U.card = 4 by omega,sub⟩

lemma Star.noTwo (h : Star F A B R I x) (c : hits F x R = 2) : False := by
  obtain ⟨a,sa⟩ := h.quad c
  obtain ⟨b,sb⟩ := h.reverse.quad c
  have f : ∀ v ∈ fours F B R, front F A (traceOn F v R) = fours F A R := by
    intro v hv
    obtain ⟨y,d⟩ := mem_filter.mp hv
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · rw [h.avoidA y]
      intro u hu
      obtain ⟨w,g⟩ := mem_filter.mp hu
      refine mem_sdiff.mpr ⟨w,fun e => ?_⟩
      have := no_meet h.tf (mem_trace.mp e).1 R
      have := h.r7
      omega
    rw [h.frontA y,a]
    exact h.reverse.four_bound c y
  obtain ⟨u,hu⟩ := card_pos.mp
    (show 0 < (front F A R \ fours F A R).card by rw [card_sdiff_of_subset sa,h.rows,a];decide)
  obtain ⟨p,q⟩ := mem_sdiff.mp hu
  have t := front_sub _ _ _ p
  have s : front F B (traceOn F u R) ⊆ front F B R \ fours F B R := by
    intro v hv
    obtain ⟨y,i,hi,e⟩ := mem_front.mp hv
    obtain ⟨g,r⟩ := mem_trace.mp hi
    refine mem_sdiff.mpr ⟨mem_front_of y r e,fun w => q ?_⟩
    rw [← f _ w]
    exact mem_front_of t (mem_trace.mpr ⟨e,r⟩) g
  have d := card_le_card s
  rw [h.frontB t,card_sdiff_of_subset sb,h.reverse.rows,b] at d
  have := h.mirror.long p (no_loss (h.two_cost c).2.1 h.top t)
  have := h.price t
  omega

structure Claw (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A B R I L : Finset (Fin 23)) (x w : Fin 23) : Prop extends Star F A B R I x where
  three : hits F x R = 3
  sl : L = traceOn F x R
  allA : loss F A = 0
  wi : w ∈ I
  big : 4 ≤ hits F w B

lemma Star.inI (h : Star F A B R I x) : traceOn F x R ⊆ I := by
  rw [h.ii]
  intro j hj
  obtain ⟨e,g⟩ := mem_trace.mp hj
  exact mem_sdiff.mpr ⟨g,fun b => e.ne (mem_singleton.mp b).symm⟩

lemma Star.leaf (h : Star F A B R I x) (hi : i ∈ traceOn F x R) :
    hits F i A = 3 ∧ hits F i B = 3 := by
  have t := h.reg (h.inI hi)
  have := h.degree i
  have := h.low _ (mem_trace.mp hi).2
  have := force_positive F h.xr (mem_trace.mp hi).1.symm
  omega

lemma Star.claw (h : Star F A B R I x) (l : loss F A = 0)
    (n : hits F x R = 3) : ∃ w, Claw F A B R I (traceOn F x R) x w := by
  have g : ∃ w ∈ I, 4 ≤ hits F w B := by
    by_contra! no
    have d : mass F I B ≤ I.card * 3 := cap_sum fun _ p => Nat.le_of_lt_succ (no _ p)
    have a := msplit F B (singleton_subset_iff.mpr h.xr)
    rw [← h.ii,show mass F {x} B = hits F x B from sum_singleton _ _,h.xb,sym_mass F R B] at a
    have := h.ci
    have := h.second
    have := h.total
    have := h.internal_eq
    omega
  obtain ⟨w,hw,q⟩ := g
  exact ⟨w,h,n,rfl,l,hw,q⟩

lemma Claw.li (h : Claw F A B R I L x w) : L ⊆ I := by rw [h.sl];exact h.inI
lemma Claw.cl (h : Claw F A B R I L x w) : L.card = 3 := by rw [h.sl];exact h.three

lemma Claw.notL (h : Claw F A B R I L x w) : w ∉ L := by
  rw [h.sl]
  intro g
  have := h.leaf g
  have := h.big
  omega

lemma Claw.allRows (h : Claw F A B R I L x w) (hu : u ∈ A) :
    miss F u B = hits F u R := h.ordinary hu (no_loss h.allA h.top hu)

lemma Claw.take (h : Claw F A B R I L x w) (hu : u ∈ traceOn F x A)
    (hi : i ∈ I) (ni : i ∉ L) (n : i ≠ w) : F.Adj u i := by
  obtain ⟨e,a⟩ := mem_trace.mp hu
  have t := h.active a h.xr e.symm (no_loss h.allA h.top a)
  have d : traceOn F u R ⊆ R \ L := by rw [h.sl];exact trace_subset e.symm h.tf R
  have c : (R \ L).card = 4 := by
    rw [card_sdiff_of_subset (h.li.trans h.si),h.r7,h.cl]
  have r := mem_sdiff.mpr ⟨h.si hi,ni⟩
  have s := mem_sdiff.mpr ⟨h.si h.wi,h.notL⟩
  by_contra p
  have q : i ∉ traceOn F u R := fun b => p (mem_trace.mp b).1
  have k : insert i (traceOn F u R) ⊆ R \ L := insert_subset r d
  have z : (insert i (traceOn F u R)).card = hits F u R + 1 := card_insert_of_notMem q
  have v := card_le_card k
  have b := eq_of_subset_of_card_le k (by omega)
  rw [← b] at s
  have m := (mem_insert.mp s).resolve_left n.symm
  have j := h.meetB a (h.si h.wi) (mem_trace.mp m).1
  rw [h.allRows a] at j
  have := h.big
  omega

lemma Claw.ideal (h : Claw F A B R I L x w) (hy : y ∈ L) :
    ∃ T ⊆ I, y ∈ T ∧ (front F B T).card = T.card ∧
      ∀ u ∈ traceOn F y A, T ⊆ traceOn F u R := by
  let D := I.powerset.filter fun T => y ∈ T ∧ (front F B T).card = T.card
  have t : ∀ u ∈ traceOn F y A, traceOn F u R ∈ D := by
    intro u hu
    obtain ⟨e,a⟩ := mem_trace.mp hu
    have r : y ∈ traceOn F x R := by rwa [← h.sl]
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,mem_trace.mpr ⟨e.symm,h.si (h.li hy)⟩,?_⟩
    · rw [h.ii]
      intro z hz
      obtain ⟨g,b⟩ := mem_trace.mp hz
      exact mem_sdiff.mpr ⟨b,fun n => common_free h.tf e.symm
        ((mem_singleton.mp n) ▸ g : F.Adj u x) (mem_trace.mp r).1.symm⟩
    rw [h.frontB a,h.allRows a]
  have py : hits F y A = 3 := (h.leaf (by rwa [← h.sl] : y ∈ traceOn F x R)).1
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (traceOn F y A).card by change 0 < hits F y A;omega)
  obtain ⟨T,ht,l⟩ := exists_min_image D card ⟨_,t u hu⟩
  obtain ⟨s,a,b⟩ := mem_filter.mp ht
  have m := mem_powerset.mp s
  refine ⟨T,m,a,b,?_⟩
  intro v hv
  obtain ⟨d,r,e⟩ := mem_filter.mp (t v hv)
  have f : ∀ S ⊆ I, S.card ≤ (front F B S).card :=
    fun _ sub => h.mirror.hall (sub.trans h.si) (free_part h.free sub)
  have q := cap_inter b e (f _ (union_subset m (mem_powerset.mp d))) (f _ (inter_subset_left.trans m))
  have p := l (T ∩ traceOn F v R) (mem_filter.mpr
    ⟨mem_powerset.mpr (inter_subset_left.trans m),mem_inter.mpr ⟨a,r⟩,q.1⟩)
  exact (eq_of_subset_of_card_le inter_subset_left p).symm.subset.trans inter_subset_right

lemma Claw.equal (h : Claw F A B R I L x w) (hy : y ∈ L) (hz : z ∈ L) :
    traceOn F y A ⊆ traceOn F z A := by
  obtain ⟨T,s,a,b,g⟩ := h.ideal hy
  have f : ∀ i ∈ T, traceOn F y A ⊆ traceOn F i A := by
    intro i hi u hu
    exact mem_trace.mpr ⟨(mem_trace.mp (g _ hu hi)).1.symm,(mem_trace.mp hu).2⟩
  have r : y ∈ traceOn F x R := by rwa [← h.sl]
  have p : T ⊆ insert w L := by
    intro i hi
    by_contra n
    have k : i ∉ L := fun e => n (mem_insert_of_mem e)
    have j : i ≠ w := fun e => n (mem_insert.mpr (Or.inl e))
    have l : traceOn F x A ⊆ traceOn F i A := fun _ q =>
      mem_trace.mpr ⟨(h.take q (s hi) k j).symm,(mem_trace.mp q).2⟩
    have q : (traceOn F x A ∪ traceOn F y A).card ≤ hits F i A :=
      card_le_card (union_subset l (f i hi))
    rw [card_union_of_disjoint (traces_disjoint h.tf (mem_trace.mp r).1 _)] at q
    change hits F x A + hits F y A ≤ hits F i A at q
    rw [h.xa,(h.leaf r).1] at q
    have := h.reg (s hi)
    have := h.degree i
    have := h.low _ (h.si (s hi))
    omega
  have d : 3 ≤ T.card := by
    have q : hits F y B ≤ (front F B T).card := card_le_card (front_trace _ _ a)
    rwa [b,(h.leaf r).2] at q
  apply f
  by_cases q : w ∈ T
  · have j : hits F w B ≤ (front F B T).card := card_le_card (front_trace _ _ q)
    rw [b] at j
    have := h.big
    rw [eq_of_subset_of_card_le p (by rw [card_insert_of_notMem h.notL,h.cl];omega)]
    exact mem_insert_of_mem hz
  have l : T ⊆ L := fun _ hi => (mem_insert.mp (p hi)).resolve_left fun e => q (e ▸ hi)
  rwa [eq_of_subset_of_card_le l (by rw [h.cl];exact d)]

lemma Claw.impossible (h : Claw F A B R I L x w) : False := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < L.card by rw [h.cl];decide)
  have yx : y ∈ traceOn F x R := by rwa [← h.sl]
  have sub := union_subset (front_trace F A h.xr) (front_trace F A (h.si (h.li hy)))
  have d : (traceOn F x A ∪ traceOn F y A).card = 5 := by
    rw [card_union_of_disjoint (traces_disjoint h.tf (mem_trace.mp yx).1 _)]
    change hits F x A + hits F y A = 5
    rw [h.xa,(h.leaf yx).1]
  obtain ⟨u,hu⟩ := card_pos.mp
    (show 0 < (front F A R \ (traceOn F x A ∪ traceOn F y A)).card by
      rw [card_sdiff_of_subset sub,h.rows,d];decide)
  obtain ⟨p,q⟩ := mem_sdiff.mp hu
  have a := front_sub _ _ _ p
  have b : traceOn F u R ⊆ I \ L := by
    intro i hi
    obtain ⟨e,r⟩ := mem_trace.mp hi
    refine mem_sdiff.mpr ⟨?_,fun t => q (mem_union_right _ (h.equal t hy (mem_trace.mpr ⟨e.symm,a⟩)))⟩
    rw [h.ii]
    refine mem_sdiff.mpr ⟨r,fun eq => q (mem_union_left _ ?_)⟩
    rw [← mem_singleton.mp eq]
    exact mem_trace.mpr ⟨e.symm,a⟩
  have g : (I \ L).card = 3 := by rw [card_sdiff_of_subset h.li,h.ci,h.cl]
  have k := h.mirror.long p (no_loss h.allA h.top a)
  have j := eq_of_subset_of_card_le b (by rw [g];exact k)
  have e : w ∈ traceOn F u R := by rw [j];exact mem_sdiff.mpr ⟨h.wi,h.notL⟩
  have m := h.meetB a (h.si h.wi) (mem_trace.mp e).1
  have r : hits F u R = 3 := (congrArg card j).trans g
  rw [h.allRows a,r] at m
  have := h.big
  omega

lemma Side.noDouble (h : Side F A B R) (cover : covered F A B R) (hx : x ∈ R)
    (p : hits F x A = 2) (q : hits F x B = 2) : False := by
  let I := R \ {x}
  have d : ∀ i ∈ I, ¬ light F A B i := by
    intro i hi
    obtain ⟨e,n⟩ := mem_sdiff.mp hi
    have ne : i ≠ x := fun a => n (mem_singleton.mpr a)
    have := h.cross h.fewer.1 e hx ne.symm
    have := h.cross h.fewer.1 hx e ne
    unfold light
    omega
  have g : indep F I := fun i hi j hj e =>
    (cover i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1 e).elim (d i hi) (d j hj)
  have a : Star F A B R I x := ⟨h,hx,p,q,rfl,g⟩
  rcases a.xdeg with n|n
  · exact a.noTwo n
  by_cases r : loss F A = 0
  · obtain ⟨w,b⟩ := a.claw r n
    exact b.impossible
  have := h.one
  obtain ⟨w,b⟩ := a.reverse.claw (by omega) n
  exact b.impossible

/- Choose a residual edge that partitions the active columns
   into two triples. If it has an exceptional endpoint, put that
   endpoint first and its smaller coordinate on the A side. -/
structure Span (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A B R : Finset (Fin 23)) (x y : Fin 23) : Prop extends Side F A B R where
  xr : x ∈ R
  yr : y ∈ R
  xy : F.Adj x y
  xp : hits F x B = 3
  yp : hits F y A = 3
  yq : hits F y B = 3
  yt : hits F y R = 1
  cases : (hits F x A = 3 ∧ hits F x R = 1 ∧ loss F A = 0) ∨
    (hits F x A = 2 ∧ covered F A B R)

lemma cover_swap (q : covered F A B R) : covered F B A R := by
  intro i hi j hj e
  exact (q i hi j hj e).imp Or.symm Or.symm

lemma Side.lonely (h : Side F A B R) (q : covered F A B R) (hx : x ∈ R)
    (p : hits F x A = 2) : ∀ i ∈ R, 3 ≤ hits F i B := by
  intro i hi
  by_cases a : i = x
  · subst i
    have := h.mirror.two hx
    by_contra! r
    exact h.noDouble q hx p (by omega)
  have := h.cross h.fewer.1 hx hi a
  omega

lemma Side.leafSpan (h : Side F A B R) (q : covered F A B R)
    (hx : x ∈ R) (hy : y ∈ R) (e : F.Adj x y) (p : hits F x A = 2)
    (r : ¬light F A B y) : Span F A B R x y := by
  obtain ⟨a,b,d⟩ := h.hits3 hy r (force_positive F hx e.symm)
  have := h.lonely q hx p x hx
  have := h.mirror.capA hx hy e
  have := h.mirror.ax
  exact ⟨h,hx,hy,e,by omega,a,b,d,Or.inr ⟨p,q⟩⟩

lemma Side.nearSpan (h : Side F A B R) (q : covered F A B R)
    (hx : x ∈ R) (hy : y ∈ R) (e : F.Adj x y) (p : hits F x A = 2)
    (r : light F A B y) (t : 2 ≤ hits F x R) :
    ∃ z, Span F A B R x z := by
  have b : ∃ z ∈ traceOn F x R, z ≠ y := by
    by_contra! n
    have a : traceOn F x R ⊆ {y} := fun i hi => mem_singleton.mpr (n i hi)
    have d : hits F x R ≤ ({y} : Finset _).card := card_le_card a
    rw [card_singleton] at d
    omega
  obtain ⟨z,hz,n⟩ := b
  obtain ⟨g,u⟩ := mem_trace.mp hz
  exact ⟨z,h.leafSpan q hx u g p fun k =>
    common_free h.tf e g (h.light_edge h.fewer.1 hy u r k n)⟩

lemma Side.pickSpan (h : Side F A B R) (q : covered F A B R)
    (hx : x ∈ R) (hy : y ∈ R) (e : F.Adj x y) (p : hits F x A = 2) :
    ∃ u v, Span F A B R u v := by
  by_cases r : light F A B y
  · have g := h.lonely q hx p
    have a := g x hx
    have b := g y hy
    have k : hits F y A = 2 := Or.resolve_right r (by omega)
    have u := h.mirror.capA hx hy e
    have v := h.mirror.ax
    by_cases t : 2 ≤ hits F x R
    · exact ⟨x,h.nearSpan q hx hy e p r t⟩
    have := h.low_pair hx hy e.ne.symm
    have := h.degree x
    have := h.degree y
    exact ⟨y,h.nearSpan q hy hx e.symm k (Or.inl p) (by omega)⟩
  exact ⟨x,y,h.leafSpan q hx hy e p r⟩

lemma Side.orient (h : Side F A B R) :
    (∃ i j, Span F A B R i j) ∨ (∃ i j, Span F B A R i j) := by
  by_cases q : covered F A B R
  · obtain ⟨i,hi,j,hj,e⟩ := h.rim
    rcases q i hi j hj e with (p|p)|(p|p)
    · exact Or.inl (h.pickSpan q hi hj e p)
    · exact Or.inr (h.mirror.pickSpan (cover_swap q) hi hj e p)
    · exact Or.inl (h.pickSpan q hj hi e.symm p)
    exact Or.inr (h.mirror.pickSpan (cover_swap q) hj hi e.symm p)
  unfold covered at q
  push Not at q
  obtain ⟨x,hx,y,hy,e,a,b⟩ := q
  obtain ⟨p,q,r⟩ := h.hits3 hx a (force_positive F hy e)
  obtain ⟨t,u,v⟩ := h.hits3 hy b (force_positive F hx e.symm)
  by_cases l : loss F A = 0
  · exact Or.inl ⟨x,y,h,hx,hy,e,q,t,u,v,Or.inl ⟨p,r,l⟩⟩
  have := h.one
  exact Or.inr ⟨x,y,h.mirror,hx,hy,e,p,u,t,v,Or.inl ⟨q,r,by omega⟩⟩

lemma Span.q3 (h : Span F A B R x y) (hi : i ∈ R) (n : hits F x A = 2) :
    3 ≤ hits F i B := by
  rcases h.cases with a|a
  · omega
  exact h.lonely a.2 h.xr n i hi

lemma Span.xcount (h : Span F A B R x y) :
    2 ≤ hits F x A ∧ hits F x A ≤ 3 ∧ hits F x R ≤ 2 := by
  have := h.xp
  have := h.degree x
  have := h.low _ h.xr
  rcases h.cases with q|q <;> omega

lemma Span.columns (h : Span F A B R x y) :
    traceOn F x B ∪ traceOn F y B = front F B R :=
  h.mirror.core h.xr h.yr h.xy (by rw [h.xp,h.yq])

lemma Span.sixB (h : Span F A B R x y) : (front F B R).card = 6 := by
  rw [← h.columns,card_union_of_disjoint (traces_disjoint h.tf h.xy _)]
  change hits F x B + hits F y B = 6
  rw [h.xp,h.yq]

lemma Span.tx (h : Span F A B R x y) (d : loss F A ≠ 0) : hits F x R = 2 := by
  have t := h.charge h.xr
  have := h.r7
  have := h.degree x
  have := h.xp
  have := h.xcount
  rcases h.cases with q|q <;> omega

lemma Span.yOnly (h : Span F A B R x y) : traceOn F y R = {x} := by
  exact Eq.symm (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_trace.mpr ⟨h.xy.symm,h.xr⟩))
    (show hits F y R ≤ ({x} : Finset _).card by rw [h.yt,card_singleton]))

lemma Span.around (h : Span F A B R x y) (hi : i ∈ traceOn F x R) :
    traceOn F i B = traceOn F y B := by
  obtain ⟨e,b⟩ := mem_trace.mp hi
  by_cases n : hits F x A = 2
  · have := h.q3 b n
    have := h.mirror.capA h.xr b e
    have := h.mirror.ax
    have := h.xp
    rw [h.mirror.comp h.xr b e (by omega),h.mirror.comp h.xr h.yr h.xy (by rw [h.xp,h.yq])]
  have t : hits F x R = 1 := h.cases.elim (fun a => a.2.1) fun a => False.elim (n a.1)
  have f : ({y} : Finset _) = traceOn F x R :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_trace.mpr ⟨h.xy,h.yr⟩))
      (show hits F x R ≤ ({y} : Finset _).card by rw [t,card_singleton])
  have v : i ∈ traceOn F x R := mem_trace.mpr ⟨e,b⟩
  rw [← f,mem_singleton] at v
  rw [v]

lemma Span.select (h : Span F A B R x y) (s : T ⊆ R) (g : indep F T)
    (n : 1 ≤ T.card) (k : hits F x A = 3 → 2 ≤ T.card) :
    ∃ i ∈ T, 3 ≤ hits F i B := by
  by_contra! no
  have a : mass F T B ≤ T.card * 2 := cap_sum fun _ p => Nat.le_of_lt_succ (no _ p)
  have := h.mirror.control s g
  have := h.r7
  obtain ⟨i,hi⟩ := card_pos.mp n
  have := no i hi
  have := h.q3 (s hi)
  have := h.xcount
  omega

lemma Side.fillB (h : Side F A B R) (hu : u ∈ A) (hi : i ∈ R)
    (e : F.Adj u i) (t : 3 ≤ hits F i B) (m : miss F u B = 3) :
    traceOn F i B = front F B (traceOn F u R) := by
  apply eq_of_subset_of_card_le (front_trace _ _ (mem_trace.mpr ⟨e,hi⟩))
  rw [h.frontB hu,m]
  exact t

lemma Side.completeB (h : Side F A B R) (hu : u ∈ A)
    (s : traceOn F i B ⊆ front F B (traceOn F u R))
    (t : traceOn F j B ⊆ front F B (traceOn F u R))
    (e : F.Adj i j) (n : hits F i B + hits F j B = 6) : miss F u B = 6 := by
  have b := card_le_card (union_subset s t)
  rw [h.frontB hu,card_union_of_disjoint (traces_disjoint h.tf e _)] at b
  change hits F i B + hits F j B ≤ miss F u B at b
  exact le_antisymm (h.sixA hu) (n ▸ b)

lemma Side.across (h : Side F A B R) (hj : j ∈ R) (e : F.Adj i j)
    (n : hits F i B + hits F j B = 6) (hz : z ∈ R)
    (eq : traceOn F z B = traceOn F i B)
    (nz : ¬ F.Adj j z) (ne : j ≠ z)
    (d : ∀ t ∈ traceOn F j R, ¬F.Adj z t) :
    ∃ v ∈ traceOn F j A, miss F v B = 6 := by
  obtain ⟨v,a,b⟩ := h.sat j z ne nz
  have r : v ∉ R := fun p => d v (mem_trace.mpr ⟨a,p⟩) b
  rw [h.rest,notMem_compl] at r
  rcases mem_union.mp r with p|p
  · have w : traceOn F i B ⊆ front F B (traceOn F v R) := by
      rw [← eq]
      exact front_trace _ _ (mem_trace.mpr ⟨b.symm,hz⟩)
    exact ⟨v,mem_trace.mpr ⟨a,p⟩,h.completeB p w
      (front_trace _ _ (mem_trace.mpr ⟨a.symm,hj⟩)) e n⟩
  have c : v ∈ traceOn F i B := by rw [← eq]; exact mem_trace.mpr ⟨b,p⟩
  exact False.elim (common_free h.tf (mem_trace.mp c).1.symm a.symm e)

lemma Span.fromX (h : Span F A B R x y) (hu : u ∈ traceOn F x A)
    (m : miss F u B = 3) : ∃ v ∈ traceOn F y A, miss F v B = 6 := by
  obtain ⟨e,a⟩ := mem_trace.mp hu
  let S := traceOn F u R
  let T := S \ {x}
  have sub : T ⊆ S := sdiff_subset
  have g : indep F S := trace_ind h.tf u R
  have xp : x ∈ S := mem_trace.mpr ⟨e.symm,h.xr⟩
  have p : T.card + 1 = S.card := by
    simpa only [card_singleton] using card_split (singleton_subset_iff.mpr xp)
  have s : hits F u R = S.card := rfl
  have d := h.price a
  have b := pay F a
  have r := h.one
  have k : hits F x A = 3 → 2 ≤ T.card := by
    intro q
    rcases h.cases with w|w <;> omega
  obtain ⟨z,hz,t⟩ := h.select (sub.trans inter_subset_right) (free_part g sub) (by omega) k
  obtain ⟨q,n⟩ := mem_sdiff.mp hz
  obtain ⟨f,w⟩ := mem_trace.mp q
  have j := h.fillB a h.xr e.symm h.xp.ge m
  have l := (h.fillB a w f t m).trans j.symm
  have zne : y ≠ z := fun a => g _ xp _ q (a ▸ h.xy)
  have b : ¬ F.Adj y z := by
    intro o
    have v := mem_trace.mpr ⟨o,w⟩
    rw [h.yOnly] at v
    exact n v
  refine h.across h.yr h.xy (by rw [h.xp,h.yq]) w l b zne ?_
  rw [h.yOnly]
  intro i hi
  rw [mem_singleton.mp hi]
  exact g _ q _ xp

lemma Span.fromY (h : Span F A B R x y) (hu : u ∈ traceOn F y A)
    (m : miss F u B = 3) (o : F.degree u = 8) :
    ∃ v ∈ traceOn F x A, miss F v B = 6 := by
  obtain ⟨e,a⟩ := mem_trace.mp hu
  let S := traceOn F u R
  let T := S \ traceOn F x R
  have sub : T ⊆ S := sdiff_subset
  have g : indep F S := trace_ind h.tf u R
  have yp : y ∈ S := mem_trace.mpr ⟨e.symm,h.yr⟩
  have p : 3 ≤ T.card + hits F x R := by
    have s : S ⊆ T ∪ traceOn F x R := by
      intro i hi
      by_cases q : i ∈ traceOn F x R
      · exact mem_union_right _ q
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,q⟩)
    have b : S.card ≤ T.card + hits F x R := (card_le_card s).trans (card_union_le _ _)
    change hits F u R ≤ _ at b
    rwa [← h.ordinary a o,m] at b
  have b := h.xcount
  have k : hits F x A = 3 → 2 ≤ T.card := by
    intro q
    rcases h.cases with w|w <;> omega
  obtain ⟨z,hz,t⟩ := h.select (sub.trans inter_subset_right) (free_part g sub) (by omega) k
  obtain ⟨q,n⟩ := mem_sdiff.mp hz
  obtain ⟨f,w⟩ := mem_trace.mp q
  have j := h.fillB a h.yr e.symm h.yq.ge m
  have l := (h.fillB a w f t m).trans j.symm
  have zne : x ≠ z := fun a => g _ q _ yp (a ▸ h.xy)
  refine h.across h.xr h.xy.symm (by rw [h.xp,h.yq]) w l
    (fun p => n (mem_trace.mpr ⟨p,w⟩)) zne ?_
  intro i hi
  obtain ⟨v,hv,d⟩ := has_hit.mp (show 0 < hits F y B by rw [h.yq];decide)
  have r : v ∈ traceOn F z B := by rw [l];exact mem_trace.mpr ⟨d,hv⟩
  have m : v ∈ traceOn F i B := by rw [h.around hi];exact mem_trace.mpr ⟨d,hv⟩
  exact common_free h.tf (mem_trace.mp r).1.symm (mem_trace.mp m).1.symm

lemma Side.huge (h : Side F A B R) (hu : u ∈ A) (m : miss F u B = 6) :
    front F B (traceOn F u R) = front F B R := by
  apply eq_of_subset_of_card_le (front_mono _ _ inter_subset_right)
  rw [h.frontB hu,m]
  exact h.mirror.ax.2

lemma Side.noLink (h : Side F A B R) (hu : u ∈ A) (m : miss F u B = 6)
    (hv : v ∈ front F B R) : ¬ F.Adj u v := by
  rw [← h.huge hu m,h.avoidB hu] at hv
  obtain ⟨b,n⟩ := mem_sdiff.mp hv
  exact fun e => n (mem_trace.mpr ⟨e,b⟩)

lemma Span.more (h : Span F A B R x y) (hu : u ∈ traceOn F x A)
    (m : miss F u B = 6) (hv : v ∈ traceOn F y B) : 4 ≤ miss F v A := by
  obtain ⟨e,a⟩ := mem_trace.mp hu
  obtain ⟨g,b⟩ := mem_trace.mp hv
  have n : u ∉ traceOn F y A := disjoint_left.mp (traces_disjoint h.tf h.xy _) hu
  have q : insert u (traceOn F y A) ⊆ front F A (traceOn F v R) := by
    refine insert_subset ?_ (front_trace _ _ (mem_trace.mpr ⟨g.symm,h.yr⟩))
    rw [h.avoidA b]
    exact mem_sdiff.mpr ⟨a,fun w => h.noLink a m (front_trace F B h.yr hv) (mem_trace.mp w).1.symm⟩
  have r := card_le_card q
  rw [card_insert_of_notMem n,h.frontA b] at r
  change hits F y A + 1 ≤ miss F v A at r
  rwa [h.yp] at r

lemma Span.newRow (h : Span F A B R x y) (hu : u ∈ traceOn F x A)
    (m : miss F u B = 6) :
    ∃ v ∈ traceOn F x A, v ≠ u ∧ F.degree v = 8 := by
  have n : 0 < (traceOn F x A \ {u}).card := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hu),card_singleton]
    change 0 < hits F x A - 1
    have := h.xcount
    omega
  obtain ⟨v,hv⟩ := card_pos.mp n
  obtain ⟨a,b⟩ := mem_sdiff.mp hv
  have ne : v ≠ u := fun w => b (mem_singleton.mpr w)
  refine ⟨v,a,ne,?_⟩
  by_cases t : loss F A = 0
  · exact no_loss t h.top (mem_trace.mp a).2
  obtain ⟨e,c⟩ := mem_trace.mp hu
  have d : F.degree u ≠ 8 := by
    intro w
    have := h.ordinary c w
    have := h.tx t
    have := no_meet h.tf e R
    have := h.r7
    omega
  exact h.regular_pair c (mem_trace.mp a).2 d ne

lemma Side.important (h : Side F A B R) (hy : hits F y B = 3) :
    2 ≤ hits F y (normal F B) := by
  have a := intersect_add F y (show normal F B ⊆ B from filter_subset _ _)
  have := (hits_le F y _).trans (h.rem_normal B)
  have := h.one
  omega

lemma Span.noBigX (h : Span F A B R x y) (hu : u ∈ traceOn F x A)
    (m : miss F u B = 6) : False := by
  obtain ⟨v,hv,n,d⟩ := h.newRow hu m
  obtain ⟨e,a⟩ := mem_trace.mp hv
  have f := (mem_trace.mp hu).2
  have g := h.six_one f a m n
  have k := h.active a h.xr e.symm d
  have l := h.ordinary a d
  by_cases q : miss F v B = 3
  · obtain ⟨w,hw,t⟩ := h.fromX hv q
    have p : w ≠ u := fun eq => disjoint_left.mp (traces_disjoint h.tf h.xy _) hu (eq ▸ hw)
    have := h.six_one f (mem_trace.mp hw).2 m p
    omega
  have b : traceOn F y (normal F B) ⊆ front F B (traceOn F v R) := by
    intro z hz
    obtain ⟨j,r⟩ := mem_trace.mp hz
    obtain ⟨zb,o⟩ := mem_filter.mp r
    have w := h.more hu m (mem_trace.mpr ⟨j,zb⟩)
    rw [h.mirror.ordinary zb o] at w
    rw [h.avoidB a]
    refine mem_sdiff.mpr ⟨zb,fun r => ?_⟩
    have := h.r7
    have := no_meet h.tf (mem_trace.mp r).1 R
    omega
  have t : traceOn F y (normal F B) ⊆ traceOn F y B := by
    intro z hz
    obtain ⟨j,r⟩ := mem_trace.mp hz
    exact mem_trace.mpr ⟨j,(mem_filter.mp r).1⟩
  have r := card_le_card (union_subset (front_trace F B (mem_trace.mpr ⟨e.symm,h.xr⟩)) b)
  rw [card_union_of_disjoint ((traces_disjoint h.tf h.xy B).mono_right t),h.frontB a] at r
  change hits F x B + hits F y (normal F B) ≤ miss F v B at r
  have := h.xp
  have := h.important h.yq
  omega

lemma Span.largeY (h : Span F A B R x y) (hu : u ∈ traceOn F y A)
    (d : F.degree u = 8) : 4 ≤ hits F u R := by
  obtain ⟨e,a⟩ := mem_trace.mp hu
  have t := h.active a h.yr e.symm d
  by_contra! n
  obtain ⟨v,hv,b⟩ := h.fromY hu (by rw [h.ordinary a d];omega) d
  exact h.noBigX hv b

lemma Span.poor (h : Span F A B R x y) (a : hits F x A = 2) : covered F A B R :=
  h.cases.elim (fun q => False.elim (by omega)) And.right

lemma Span.noOther (h : Span F A B R x y) (a : hits F x A = 2) (hi : i ∈ R)
    (hj : j ∈ R) (n : i ≠ x) (m : j ≠ x) (p : light F A B i)
    (q : light F A B j) : i = j := by
  by_contra v
  have t := h.light_edge h.fewer.1 h.xr hi (Or.inl a) p n
  have b := h.light_edge h.fewer.1 h.xr hj (Or.inl a) q m
  exact common_free h.tf t b (h.light_edge h.fewer.1 hi hj p q (Ne.symm v))

lemma Span.equalOutside (h : Span F A B R x y) (a : hits F x A = 2)
    (hi : i ∈ R) (hj : j ∈ R) (n : i ≠ x) (m : j ≠ x)
    (p : ¬ F.Adj i x) (q : ¬ F.Adj j x)
    (t : 0 < hits F i R) (r : 0 < hits F j R) : i = j := by
  obtain ⟨u,hu,e⟩ := has_hit.mp t
  obtain ⟨v,hv,f⟩ := has_hit.mp r
  have d : light F A B u := (h.poor a i hi u hu e).resolve_left fun b =>
    p (h.light_edge h.fewer.1 hi h.xr b (Or.inl a) n.symm)
  have g : light F A B v := (h.poor a j hj v hv f).resolve_left fun b =>
    q (h.light_edge h.fewer.1 hj h.xr b (Or.inl a) m.symm)
  have u' : u ≠ x := fun y => p (y ▸ e)
  have eq := h.noOther a hu hv u' (fun y => q (y ▸ f)) d g
  subst v
  have xg := h.light_edge h.fewer.1 h.xr hu (Or.inl a) d u'
  have k := h.light_two h.fewer.1 hu h.xr u'.symm (Or.inl a)
  by_contra w
  have s : insert i (insert j {x}) ⊆ traceOn F u R :=
    insert_subset (mem_trace.mpr ⟨e.symm,hi⟩) (insert_subset (mem_trace.mpr ⟨f.symm,hj⟩)
      (singleton_subset_iff.mpr (mem_trace.mpr ⟨xg.symm,h.xr⟩)))
  have l : (insert i (insert j {x}) : Finset _).card ≤ hits F u R := card_le_card s
  rw [card_insert_of_notMem (by simp [w,n]),card_insert_of_notMem (by simp [m]),card_singleton] at l
  omega

lemma obtain_two (g : 2 ≤ S.card) : ∃ i ∈ S, ∃ j ∈ S, j ≠ i := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
  have n : 0 < (S \ {i}).card := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hi),card_singleton]
    omega
  obtain ⟨j,hj⟩ := card_pos.mp n
  exact ⟨i,hi,j,(mem_sdiff.mp hj).1,fun e => (mem_sdiff.mp hj).2 (mem_singleton.mpr e)⟩

lemma Span.clean (h : Span F A B R x y) (a : hits F x A = 2)
    (s : T ⊆ R) (n : 2 ≤ T.card) (e : ∀ i ∈ T, i ≠ x ∧ ¬ F.Adj i x)
    (hv : v ∈ traceOn F y A) (m : miss F v B = 6) :
    ∃ i ∈ T, F.degree i = 7 ∧ hits F i R = 0 := by
  obtain ⟨i,hi,j,hj,d⟩ := obtain_two n
  by_cases b : F.degree v = 8
  · have g := h.ordinary (mem_trace.mp hv).2 b
    have r : x ∉ traceOn F v R := fun q =>
      common_free h.tf (mem_trace.mp q).1 (mem_trace.mp hv).1.symm h.xy
    have k : traceOn F v R = R \ {x} := by
      apply eq_of_subset_of_card_le
      · intro w hw
        exact mem_sdiff.mpr ⟨(mem_trace.mp hw).2,fun p => r ((mem_singleton.mp p) ▸ hw)⟩
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr h.xr),card_singleton,h.r7]
      change 7 - 1 ≤ hits F v R
      omega
    have z : ∀ i ∈ T, hits F i R = 0 := by
      intro w hw
      obtain ⟨neq,p⟩ := e w hw
      apply (zero_iff _ _ _).mpr
      intro t ht f
      have g : indep F (R \ {x}) := by rw [← k];exact trace_ind h.tf v R
      exact g w (mem_sdiff.mpr ⟨s hw,by simpa using neq⟩) t
        (mem_sdiff.mpr ⟨ht,fun a => p ((mem_singleton.mp a) ▸ f)⟩) f
    have := h.low_pair (s hi) (s hj) d
    have := h.low _ (s hi)
    have := h.low _ (s hj)
    by_cases q : F.degree i = 7
    · exact ⟨i,hi,q,z i hi⟩
    exact ⟨j,hj,by omega,z j hj⟩
  have g : ∀ u ∈ T, F.degree u = 7 := by
    intro u hu
    have := pay F (mem_trace.mp hv).2
    have := h.top v
    have := h.charge (s hu)
    have := h.low _ (s hu)
    have := h.r7
    omega
  by_cases w : hits F i R = 0
  · exact ⟨i,hi,g i hi,w⟩
  refine ⟨j,hj,g j hj,?_⟩
  by_contra q
  exact d (h.equalOutside a (s hj) (s hi) (e j hj).1 (e i hi).1
    (e j hj).2 (e i hi).2 (by omega) (by omega))

lemma Span.must (h : Span F A B R x y) (hi : i ∈ R)
    (e : traceOn F i B = traceOn F x B)
    (hu : u ∈ traceOn F i A \ traceOn F x A) : miss F u B = 6 := by
  obtain ⟨p,q⟩ := mem_sdiff.mp hu
  obtain ⟨g,b⟩ := mem_trace.mp p
  have t : traceOn F x B ⊆ front F B (traceOn F u R) := by
    rw [← e]
    exact front_trace _ _ (mem_trace.mpr ⟨g.symm,hi⟩)
  have f : ∃ w ∈ traceOn F u R, F.Adj w x := by
    by_contra! no
    exact q (mem_trace.mpr ⟨(h.force b h.xr t no).symm,b⟩)
  obtain ⟨w,hw,a⟩ := f
  have r : w ∈ traceOn F x R := mem_trace.mpr ⟨a.symm,(mem_trace.mp hw).2⟩
  have k : traceOn F y B ⊆ front F B (traceOn F u R) := by
    rw [← h.around r]
    exact front_trace F B hw
  exact h.completeB b t k h.xy (by rw [h.xp,h.yq])

lemma Span.largeX (h : Span F A B R x y) (hu : u ∈ traceOn F x A)
    (d : F.degree u = 8) : 4 ≤ hits F u R := by
  obtain ⟨e,b⟩ := mem_trace.mp hu
  rcases h.cases with g|g
  · have a : Span F A B R y x :=
      ⟨h.toSide,h.yr,h.xr,h.xy.symm,h.yq,g.1,h.xp,g.2.1,Or.inl ⟨h.yp,h.yt,g.2.2⟩⟩
    exact a.largeY hu d
  by_contra! no
  have t := h.active b h.xr e.symm d
  have m : miss F u B = 3 := by rw [h.ordinary b d];omega
  obtain ⟨v,hv,r⟩ := h.fromX hu m
  let T := traceOn F u R \ {x}
  have sub : T ⊆ R := sdiff_subset.trans inter_subset_right
  have hx : x ∈ traceOn F u R := mem_trace.mpr ⟨e.symm,h.xr⟩
  have n : 2 ≤ T.card := by
    rw [show T = traceOn F u R \ {x} from rfl,card_sdiff_of_subset (singleton_subset_iff.mpr hx),
      card_singleton]
    change 2 ≤ hits F u R - 1
    omega
  have k : ∀ i ∈ T, i ≠ x ∧ ¬ F.Adj i x := by
    intro i hi
    obtain ⟨p,q⟩ := mem_sdiff.mp hi
    exact ⟨fun z => q (mem_singleton.mpr z),trace_ind h.tf u R i p x hx⟩
  obtain ⟨i,hi,w,z⟩ := h.clean g.1 sub n k hv r
  have a := (h.fillB b (sub hi) (mem_trace.mp (mem_sdiff.mp hi).1).1 (h.q3 (sub hi) g.1) m).trans
    (h.fillB b h.xr e.symm h.xp.ge m).symm
  have y : hits F i B = 3 := (congrArg card a).trans h.xp
  have l := h.degree i
  have j : 2 ≤ (traceOn F i A \ traceOn F x A).card := by
    have q : traceOn F i A ⊆ (traceOn F i A \ traceOn F x A) ∪ traceOn F x A := by
      intro v p
      by_cases f : v ∈ traceOn F x A
      · exact mem_union_right _ f
      exact mem_union_left _ (mem_sdiff.mpr ⟨p,f⟩)
    have b : hits F i A ≤ (traceOn F i A \ traceOn F x A).card + hits F x A :=
      (card_le_card q).trans (card_union_le _ _)
    omega
  obtain ⟨u,hu,v,hv,f⟩ := obtain_two j
  have := h.must (sub hi) a hv
  have := h.six_one (mem_trace.mp (mem_sdiff.mp hu).1).2 (mem_trace.mp (mem_sdiff.mp hv).1).2
    (h.must (sub hi) a hu) f
  omega

lemma intersect_of_card (s : X ⊆ U) (t : Y ⊆ U) (lt : U.card < X.card + Y.card) :
    ∃ i ∈ X, i ∈ Y := by
  by_contra! no
  have d := disjoint_left.mpr (show ∀ ⦃i⦄, i ∈ X → i ∈ Y → False from
    fun i a b => no i a b)
  have m := card_le_card (union_subset s t)
  rw [card_union_of_disjoint d] at m
  omega

lemma Span.otherEdge (h : Span F A B R x y) (a : hits F x A = 2)
    (s : (front F A R).card = 5) :
    ∃ z ∈ R, ∃ w ∈ R, z ≠ x ∧ w ≠ x ∧ light F A B z ∧ F.Adj z w := by
  let T := R \ {x}
  have t : ∃ z ∈ T, ∃ w ∈ T, F.Adj z w := by
    by_contra! no
    have d := h.hall_cap (show T ⊆ R from sdiff_subset) no
    unfold T at d
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr h.xr),h.r7,card_singleton,s] at d
    omega
  obtain ⟨z,hz,w,hw,e⟩ := t
  obtain ⟨g,b⟩ := mem_sdiff.mp hz
  obtain ⟨l,c⟩ := mem_sdiff.mp hw
  have n : z ≠ x := fun v => b (mem_singleton.mpr v)
  have m : w ≠ x := fun v => c (mem_singleton.mpr v)
  rcases h.poor a z g w l e with d|d
  · exact ⟨z,g,w,l,n,m,d,e⟩
  exact ⟨w,l,z,g,m,n,d,e.symm⟩

lemma Span.five (h : Span F A B R x y) (s : (front F A R).card = 5) :
    ∃ u ∈ traceOn F y A, miss F u B = 6 ∧ F.degree u ≠ 8 := by
  have a : hits F x A = 2 := by
    have := h.capA h.xr h.yr h.xy
    have := h.yp
    have := h.xcount
    omega
  obtain ⟨z,hz,w,hw,n,m,l,e⟩ := h.otherEdge a s
  have p := h.light_edge h.fewer.1 h.xr hz (Or.inl a) l n
  have b : ¬light F A B w := fun q => e.ne (h.noOther a hz hw n m l q)
  obtain ⟨t,r,_⟩ := h.hits3 hw b (force_positive F hz e.symm)
  have qz := h.around (mem_trace.mpr ⟨p,hz⟩)
  have q : hits F z B = 3 := (congrArg card qz).trans h.yq
  have f : traceOn F w B = traceOn F x B := by
    rw [h.mirror.comp hz hw e (by omega),h.mirror.comp h.yr h.xr h.xy.symm (by rw [h.yq,h.xp]),qz]
  obtain ⟨u,hu,g⟩ := intersect_of_card (front_trace F A h.yr) (front_trace F A hw)
    (by change _ < hits F y A + hits F w A;rw [h.yp,t,s]; decide)
  obtain ⟨d,k⟩ := mem_trace.mp hu
  have xg : traceOn F x B ⊆ front F B (traceOn F u R) := by
    rw [← f]
    exact front_trace _ _ (mem_trace.mpr ⟨(mem_trace.mp g).1.symm,hw⟩)
  have big := h.completeB k xg (front_trace _ _ (mem_trace.mpr ⟨d.symm,h.yr⟩)) h.xy
    (by rw [h.xp,h.yq])
  refine ⟨u,hu,big,fun o => ?_⟩
  have v : hits F u R ≤ (front F A R).card :=
    h.hall_cap inter_subset_right (trace_ind h.tf u R)
  have := h.ordinary k o
  omega

lemma Span.thick (h : Span F A B R x y) (l : loss F A = 0) : (front F A R).card = 6 := by
  by_contra n
  have := h.ax
  obtain ⟨u,p,_,g⟩ := h.five (by omega)
  exact g (no_loss l h.top (mem_trace.mp p).2)

lemma Span.wideX (h : Span F A B R x y)
    (hu : u ∈ traceOn F x A ∪ traceOn F y A) (d : F.degree u = 8) : 4 ≤ hits F u R :=
  (mem_union.mp hu).elim (fun p => h.largeX p d) (fun p => h.largeY p d)

/- A column with four residual neighbors would miss all ordinary
   rows that see the chosen edge. Any exceptional row it meets
   forces a second row to meet one of the endpoints. -/
lemma Span.noFour (h : Span F A B R x y) (hv : v ∈ B) (o : F.degree v = 8) :
    miss F v A ≠ 4 := by
  intro m
  have t := h.mirror.ordinary hv o
  let W := traceOn F x A ∪ traceOn F y A
  have s : W ⊆ front F A R := union_subset (front_trace _ _ h.xr) (front_trace _ _ h.yr)
  have w : 5 ≤ W.card := by
    unfold W
    rw [card_union_of_disjoint (traces_disjoint h.tf h.xy A)]
    change 5 ≤ hits F x A + hits F y A
    have := h.yp
    have := h.xcount
    omega
  have existsU : ∃ u ∈ W, F.Adj u v := by
    by_contra! no
    have r : W ⊆ front F A (traceOn F v R) := by
      rw [h.avoidA hv]
      exact fun _ a => mem_sdiff.mpr ⟨front_sub _ _ _ (s a),fun b => no _ a (mem_trace.mp b).1.symm⟩
    have b := card_le_card r
    rw [h.frontA hv] at b
    omega
  obtain ⟨u,hu,e⟩ := existsU
  have a := front_sub _ _ _ (s hu)
  have n : F.degree u ≠ 8 := by
    intro b
    have := h.wideX hu b
    have := no_meet h.tf e R
    have := h.r7
    omega
  by_cases q : (front F A R).card = 5
  · obtain ⟨i,hi,g,d⟩ := h.five q
    have b := (mem_trace.mp hi).2
    have r : i = u := by
      by_contra j
      exact d (h.regular_pair a b n j)
    subst i
    exact h.noLink b g (mem_filter.mpr ⟨hv,by omega⟩) e
  have d : 2 ≤ (front F A R \ front F A (traceOn F v R)).card := by
    rw [card_sdiff_of_subset (front_mono _ _ inter_subset_right),h.frontA hv,m]
    have := h.ax
    omega
  obtain ⟨i,hi,j,hj,g⟩ := obtain_two d
  have k : ∃ z ∈ front F A R \ front F A (traceOn F v R), z ≠ u := by
    by_cases b : i = u
    · exact ⟨j,hj,b ▸ g⟩
    exact ⟨i,hi,b⟩
  obtain ⟨z,hz,b⟩ := k
  obtain ⟨p,r⟩ := mem_sdiff.mp hz
  have za := front_sub _ _ _ p
  have f : F.Adj z v := by
    by_contra y
    rw [h.avoidA hv] at r
    exact r (mem_sdiff.mpr ⟨za,fun q => y (mem_trace.mp q).1.symm⟩)
  have c := h.regular_pair a za n b
  have l := no_meet h.tf f R
  have := h.mirror.long p c
  have := h.r7
  have sub : traceOn F u R ⊆ traceOn F z R := by
    rw [trace_comp h.tf f (by omega : hits F z R + hits F v R = R.card)]
    exact trace_subset e h.tf R
  have pz : z ∈ W := by
    rcases mem_union.mp hu with g|g
    · exact mem_union_left _ (mem_trace.mpr
        ⟨(mem_trace.mp (sub (mem_trace.mpr ⟨(mem_trace.mp g).1.symm,h.xr⟩))).1.symm,za⟩)
    exact mem_union_right _ (mem_trace.mpr
      ⟨(mem_trace.mp (sub (mem_trace.mpr ⟨(mem_trace.mp g).1.symm,h.yr⟩))).1.symm,za⟩)
  have := h.wideX pz c
  omega

lemma Span.ceiling (h : Span F A B R x y) : gaps F A B ≤ 22 := by
  let S := front F B R
  let T := S.filter fun v => 5 ≤ miss F v A
  have t : T ⊆ S := filter_subset _ _
  have s : S ⊆ B := front_sub _ _ _
  have n : S.card = 6 := h.sixB
  have l := h.excess (t.trans s)
  have k : T.card + loss F B ≤ 2 := by
    by_cases b : loss F B = 0
    · have a : T.card * 5 ≤ gaps F T A := floor_sum fun _ p => (mem_filter.mp p).2
      omega
    have := h.one
    have r : loss F A = 0 := by omega
    have a : T.card * 6 ≤ gaps F T A + loss F T := by
      unfold gaps loss
      rw [← sum_add_distrib]
      apply floor_sum
      intro v hv
      have g := (mem_filter.mp hv).2
      have c := (t.trans s) hv
      have := h.top v
      by_cases d : F.degree v = 8
      · have w := h.mirror.ordinary c d
        have := h.mirror.long_miss c (by omega) r
        rw [h.thick r] at this
        omega
      omega
    have : loss F T ≤ loss F B := sum_sub_le (t.trans s)
    omega
  have u : gaps F (S \ T) A ≤ (S \ T).card * 3 + loss F (S \ T) := by
    unfold gaps loss
    rw [← trace_sum (S := S \ T) (h := fun _ => 3) (fun _ _ => rfl),← sum_add_distrib]
    apply sum_le_sum
    intro v hv
    obtain ⟨p,q⟩ := mem_sdiff.mp hv
    have e : miss F v A < 5 := Nat.lt_of_not_ge (fun w => q (mem_filter.mpr ⟨p,w⟩))
    have y := h.noFour (s p)
    have := h.top v
    by_cases d : F.degree v = 8
    · have := y d
      omega
    omega
  have d : loss F (S \ T) ≤ loss F B := sum_sub_le (sdiff_subset.trans s)
  have c := card_split t
  have g : gaps F (S \ T) A + gaps F T A = gaps F A B :=
    (sum_sdiff t (f := fun i => miss F i A)).trans h.act
  omega

lemma Span.someLoss (h : Span F A B R x y) : loss F A ≠ 0 := by
  intro l
  let W := traceOn F x A ∪ traceOn F y A
  let S := front F A R
  have sub : W ⊆ S := union_subset (front_trace _ _ h.xr) (front_trace _ _ h.yr)
  have g : 5 ≤ W.card := by
    unfold W
    rw [card_union_of_disjoint (traces_disjoint h.tf h.xy _)]
    change 5 ≤ hits F x A + hits F y A
    have := h.xcount
    have := h.yp
    omega
  have d : W.card * 4 ≤ mass F W R :=
    floor_sum fun _ p => h.wideX p (no_loss l h.top (front_sub _ _ _ (sub p)))
  have f : (S \ W).card * 3 ≤ mass F (S \ W) R := by
    apply floor_sum
    intro u hu
    have p := (mem_sdiff.mp hu).1
    exact h.mirror.long p (no_loss l h.top (front_sub _ _ _ p))
  have p := msplit F R sub
  have a : mass F S R = mass F A R := front_mass F A R
  have b : S.card = 6 := h.thick l
  have := card_split sub
  have e := h.mirror.second
  rw [gaps_sym] at e
  have := h.ceiling
  omega

lemma Span.rightFree (h : Span F A B R x y) : loss F B = 0 := by
  have := h.one
  have := h.someLoss
  omega

lemma Span.leftSmall (h : Span F A B R x y) : hits F x A = 2 := by
  have := h.someLoss
  rcases h.cases with d|d <;> omega

lemma Span.atMost (h : Span F A B R x y) (hi : i ∈ R) : hits F i A ≤ 3 := by
  by_contra! no
  let S := traceOn F i B
  have t : S ⊆ B := inter_subset_right
  have d := h.excess t
  have g : S.card * 5 ≤ gaps F S A := by
    apply floor_sum
    intro v hv
    have a := h.meetA (t hv) hi (mem_trace.mp hv).1.symm
    have b := h.noFour (t hv) (no_loss h.rightFree h.top (t hv))
    omega
  have : 3 ≤ S.card := h.q3 hi h.leftSmall
  omega

/- The two sums in the last case have a short joint bound.
   Each label contributes at most seven to 2p+t, with at most
   six for x. Equality forces all other labels to be nonexceptional. -/
lemma Span.impossible (h : Span F A B R x y) : False := by
  let T := R \ {x}
  let g := fun i => 2 * hits F i A + hits F i R
  have n : T.card = 6 := by
    unfold T
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr h.xr),card_singleton,h.r7]
  have small : ∀ i ∈ T, g i ≤ 7 := by
    intro i hi
    have r := (mem_sdiff.mp hi).1
    have := h.atMost r
    have := h.q3 r h.leftSmall
    have := h.low _ r
    have := h.degree i
    unfold g
    omega
  have t := h.tx h.someLoss
  have s := h.leftSmall
  have tall : T.card * 7 ≤ ∑ i ∈ T, g i := by
    have f : (∑ i ∈ T, g i) + g x = ∑ i ∈ R, g i := by
      simpa only [sum_singleton] using sum_sdiff (singleton_subset_iff.mpr h.xr) (f := g)
    have p : (∑ i ∈ R, g i) = 2 * mass F R A + mass F R R := by
      unfold g mass
      rw [sum_add_distrib,← mul_sum]
    rw [p,sym_mass F R A,show g x = 6 by unfold g;omega] at f
    have a := h.mirror.second
    rw [gaps_sym] at a
    have := h.total
    have := h.rightFree
    omega
  have v : ∀ i ∈ T, ¬ light F A B i := by
    intro i hi
    have r := (mem_sdiff.mp hi).1
    have a := eq_at_bound small tall hi
    unfold g at a
    have := h.atMost r
    have := h.q3 r s
    have := h.low _ r
    have := h.degree i
    unfold light
    omega
  have f : indep F T := fun i hi j hj e =>
    (h.poor s i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1 e).elim (v _ hi) (v _ hj)
  have a := ind_account F (singleton_subset_iff.mpr h.xr) (by simp [indep])
  change mass F T T + 2 * mass F {x} R = mass F R R at a
  rw [mass_zero F f,show mass F {x} R = hits F x R from sum_singleton _ _] at a
  have p := h.total
  have := h.someLoss
  have := h.ceiling
  omega

lemma Side.impossible (h : Side F A B R) : False := by
  rcases h.orient with ⟨i,j,g⟩|⟨i,j,g⟩
  · exact g.impossible
  exact g.impossible

/- If the seven-vertex side can be enlarged to an independent
   eight-set, enlarge it first. The deficit bound then automatically
   allows for a single vertex of degree seven on that side. -/
lemma solve : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro F inst U V R ind tf sat top cut width size d cu cv fu fv high _ _ _ _ _
  have g : Basic F := ⟨tf,sat,top,cut,width,size⟩
  have r : ∀ i ∈ R, F.degree i ≤ 7 := by
    intro i hi
    have n : F.degree i ≠ 8 := fun e => mem_compl.mp hi ((high i).mpr e)
    have := top i
    omega
  by_cases q : V.card = 7 → ∀ i ∈ R, 0 < hits F i V
  · exact (show Side F U V R from ⟨g,cu,cv,d,fu,fv,rfl,r,q⟩).impossible
  push Not at q
  obtain ⟨c,x,hx,z⟩ := q
  have w := mem_compl.mp hx
  have b : x ∉ V := fun p => w (mem_union_right _ p)
  have f : indep F (insert x V) := indep_add fv ((zero_iff _ _ _).mp (Nat.eq_zero_of_le_zero z))
  have a : (insert x V).card = 8 := by rw [card_insert_of_notMem b,c]
  have e : Disjoint U (insert x V) := by
    apply Finset.disjoint_left.mpr
    intro y hy p
    rcases mem_insert.mp p with u|u
    · exact w (mem_union_left _ (u ▸ hy))
    exact disjoint_left.mp d hy u
  have l : (U ∪ insert x V)ᶜ ⊆ R := by
    intro i hi
    exact mem_compl.mpr fun p => mem_compl.mp hi (mem_union.mpr ((mem_union.mp p).imp_right
      (fun v => mem_insert_of_mem v)))
  have h : Side F U (insert x V) (U ∪ insert x V)ᶜ :=
    ⟨g,cu,by omega,e,fu,f,rfl,fun _ p => r _ (l p),by intro n;omega⟩
  exact h.impossible

end BridgeCase

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := BridgeCase.solve
