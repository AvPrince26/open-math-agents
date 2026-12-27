import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382630
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381822
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384559

/- Take an extremal five-cycle of degree-eight vertices and split
   the other vertices according to their traces on the cycle. With
   one or two uncovered vertices, bound individual incidences and
   rule out all thirteen profiles by checked weighted inequalities
   and interval covers. For three uncovered vertices, use the exact
   intersection rule on their neighbor masks. Adjacent products on
   the cycle and two cut estimates leave small arithmetic tests.
   The cycle and exchange lemmas also occur in the companion H4 proof. -/
open Finset
namespace ArcCase

open SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1
variable {F : SimpleGraph (Fin 23)} [DecidableRel F.Adj] {A C B H S T U V X Y R K P Q D W I J Z E N L M O : Finset (Fin 23)} {k a b : ℕ} {u v x y z r s t w : Fin 23} {i j l : Fin 5} {c : Fin 5 → Fin 23}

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

abbrev pent (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23)) :=
  U.card = 5 ∧ (∀ x ∈ U, F.degree x = 8 ∧ hits F x U = 2) ∧ ∀ x, hits F x U ≤ 2

abbrev noneOn (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23)) :=
  univ.filter fun x => hits F x U = 0

abbrev onceOn (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23)) :=
  univ.filter fun x => hits F x U = 1

abbrev square (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23)) :=
  ∑ x ∈ U, (hits F x (onceOn F U))^2

structure Base (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23)) : Prop where
  tf : F.CliqueFree 3
  sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z
  top : ∀ x, F.degree x ≤ 8
  cut : ∀ S : Finset (Fin 23), mass F S Sᶜ + 20 ≤ F.edgeFinset.card
  width : ∀ I, indep F I → I.card ≤ 8
  size : 88 ≤ F.edgeFinset.card
  low : ∀ x, 3 ≤ F.degree x ∧ 22 ≤ ∑ y ∈ F.neighborFinset x, F.degree y
  cy : pent F U
  best : ∀ V, pent F V → (noneOn F V).card ≤ (noneOn F U).card ∧
    ((noneOn F V).card = (noneOn F U).card → square F U ≤ square F V)
  six : 2 * (noneOn F U).card + (onceOn F U).card = 6
  rule : ∀ x y, hits F x U = 2 → hits F y U = 2 →
    (F.Adj x y ↔ Disjoint (traceOn F x U) (traceOn F y U) ∧
      ∀ z, hits F z U ≤ 1 → F.Adj x z → ¬ F.Adj y z)

structure Rim (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U : Finset (Fin 23)) (c : Fin 5 → Fin 23) : Prop extends Base F U where
  mem : ∀ i, c i ∈ U
  inj : Function.Injective c
  step : ∀ i, F.Adj (c i) (c (i+1))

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

lemma has_hit : 0 < hits F u T ↔ ∃ z ∈ T, F.Adj u z := by
  constructor
  · intro p
    obtain ⟨z,hz,g⟩ := hit_edge F p
    exact ⟨z,hz,(F.mem_neighborFinset _ _).mp g⟩
  rintro ⟨z,hz,g⟩
  exact card_pos.mpr ⟨z,mem_trace.mpr ⟨g,hz⟩⟩

lemma no_meet (tf : F.CliqueFree 3) (e : F.Adj x y)
    (t : Finset (Fin 23)) : hits F x t + hits F y t ≤ t.card :=
  by
    have r := card_le_card (show traceOn F x t ∪ traceOn F y t ⊆ t from
      union_subset inter_subset_right inter_subset_right)
    rwa [card_union_of_disjoint (traces_disjoint tf e _)] at r

lemma force_positive (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (hj : v ∈ S)
    (e : F.Adj u v) : 0 < hits F u S := has_hit.mpr ⟨_,hj,e⟩

lemma le_other (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (hi : u ∈ S) :
    hits F u S < S.card := by
  by_contra! n
  exact F.loopless.irrefl u (full_hits.mp (le_antisymm (hits_le _ _ _) n) u hi)

lemma obtain_two (g : 2 ≤ S.card) : ∃ i ∈ S, ∃ j ∈ S, j ≠ i := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
  have n : 0 < (S \ {i}).card := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hi),card_singleton]
    omega
  obtain ⟨j,hj⟩ := card_pos.mp n
  exact ⟨i,hi,j,(mem_sdiff.mp hj).1,fun e => (mem_sdiff.mp hj).2 (mem_singleton.mpr e)⟩

/- Indices in Fin 5 are cyclic. No injectivity assumption is
   needed for a closed walk of length five in a triangle-free graph. -/
lemma fives (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  revert i
  decide

lemma apart (i j : Fin 5) : j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i-2 ∨ j = i-1 := by
  revert i j
  decide

lemma walk_inj (tf : F.CliqueFree 3) (step : ∀ i, F.Adj (c i) (c (i+1))) :
    Function.Injective c := by
  have far (i : Fin 5) : c i ≠ c (i+2) := by
    intro e
    have d := step (i+2)
    rw [← e] at d
    have p : F.Adj (c (i+2+1)) (c (i-1)) := by
      rw [← (show ∀ j : Fin 5, j+2+1+1 = j-1 by decide) i]
      exact step _
    have q : F.Adj (c i) (c (i-1)) := by
      have r := step (i-1)
      rw [(show ∀ j : Fin 5, j-1+1 = j by decide) i] at r
      exact r.symm
    exact common_free tf d q p
  intro i j e
  rcases apart i j with g|g|g|g|g
  · exact g.symm
  · rw [g] at e; exact False.elim ((step i).ne e)
  · rw [g] at e; exact False.elim (far i e)
  · have t := far (i-2)
    rw [(show ∀ k : Fin 5, k-2+2 = k by decide) i,← g] at t
    exact False.elim (t e.symm)
  have t := (step (i-1)).ne
  rw [(show ∀ k : Fin 5, k-1+1 = k by decide) i,← g] at t
  exact False.elim (t e.symm)

lemma other_hit (_hy : y ∈ traceOn F x T) (n : hits F x T = 2) :
    ∃ z ∈ T, F.Adj x z ∧ z ≠ y := by
  obtain ⟨u,hu,v,hv,e⟩ := obtain_two (S := traceOn F x T) n.ge
  by_cases a : u = y
  · exact ⟨v,(mem_trace.mp hv).2,(mem_trace.mp hv).1,a ▸ e⟩
  exact ⟨u,(mem_trace.mp hu).2,(mem_trace.mp hu).1,a⟩

lemma Base.order (h : Base F U) : ∃ c, Rim F U c := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by rw [h.cy.1];decide)
  obtain ⟨y,hy,e⟩ := has_hit.mp (show 0 < hits F x U by rw [(h.cy.2.1 _ hx).2];decide)
  obtain ⟨z,hz,g,zx⟩ := other_hit (mem_trace.mpr ⟨e.symm,hx⟩) (h.cy.2.1 _ hy).2
  obtain ⟨w,hw,q,wy⟩ := other_hit (mem_trace.mpr ⟨e,hy⟩) (h.cy.2.1 _ hx).2
  let T := traceOn F x U ∪ traceOn F y U
  have s : T ⊆ U := union_subset inter_subset_right inter_subset_right
  have t : T.card = 4 := by
    unfold T
    rw [card_union_of_disjoint (traces_disjoint h.tf e U)]
    change hits F x U + hits F y U = 4
    rw [(h.cy.2.1 _ hx).2,(h.cy.2.1 _ hy).2]
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (U \ T).card by rw [card_sdiff_of_subset s,h.cy.1,t];decide)
  obtain ⟨a,b⟩ := mem_sdiff.mp hr
  have ir : traceOn F r U = U \ ({x,y} ∪ {r}) := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨f,k⟩ := mem_trace.mp hu
      refine mem_sdiff.mpr ⟨k,fun m => ?_⟩
      simp only [mem_union,mem_insert,mem_singleton] at m
      rcases m with (v|v)|v
      · exact b (mem_union_left _ (mem_trace.mpr ⟨v ▸ f.symm,a⟩))
      · exact b (mem_union_right _ (mem_trace.mpr ⟨v ▸ f.symm,a⟩))
      exact f.ne v.symm
    have n : r ≠ x := fun v => b (mem_union_right _ (mem_trace.mpr ⟨v.symm ▸ e.symm,a⟩))
    have m : r ≠ y := fun v => b (mem_union_left _ (mem_trace.mpr ⟨v.symm ▸ e,a⟩))
    have d : Disjoint ({x,y} : Finset _) {r} := by simp [n,m]
    have p : ({x,y} : Finset _) ∪ {r} ⊆ U := union_subset
      (insert_subset hx (singleton_subset_iff.mpr hy)) (singleton_subset_iff.mpr a)
    change _ ≤ hits F r U
    rw [card_sdiff_of_subset p,h.cy.1,card_union_of_disjoint d,card_pair e.ne,
      card_singleton,(h.cy.2.1 _ a).2]
  have rz : r ≠ z := fun v => b (mem_union_right _ (mem_trace.mpr ⟨v.symm ▸ g,a⟩))
  have rw' : r ≠ w := fun v => b (mem_union_left _ (mem_trace.mpr ⟨v.symm ▸ q,a⟩))
  have v : z ∈ traceOn F r U := by
    rw [ir]
    simp [hz,zx,g.ne.symm,rz.symm]
  have u : w ∈ traceOn F r U := by
    rw [ir]
    simp [hw,wy,q.ne.symm,rw'.symm]
  let c := fun i : Fin 5 => if i = 0 then x else if i = 1 then y else if i = 2 then z
    else if i = 3 then r else w
  have p : ∀ i, F.Adj (c i) (c (i+1)) := by
    intro i
    rcases fives i with rfl|rfl|rfl|rfl|rfl
    · exact e
    · exact g
    · exact (mem_trace.mp v).1.symm
    · exact (mem_trace.mp u).1
    exact q.symm
  refine ⟨c,h,?_,walk_inj h.tf p,p⟩
  intro i
  rcases fives i with rfl|rfl|rfl|rfl|rfl
  · exact hx
  · exact hy
  · exact hz
  · exact a
  exact hw

lemma turn (i : Fin 5) :
    i+1+1 = i+2 ∧ i+1+2 = i-2 ∧ i+1-1 = i ∧ i+1-2 = i-1 ∧
    i+2+1 = i-2 ∧ i+2+2 = i-1 ∧ i+2-1 = i+1 ∧ i+2-2 = i ∧
    i-1+1 = i ∧ i-1+2 = i+1 ∧ i-1-1 = i-2 ∧ i-1-2 = i+2 ∧
    i-2+1 = i-1 ∧ i-2+2 = i ∧ i-2-1 = i+2 ∧ i-2-2 = i+1 := by
  revert i
  decide

lemma apart5 (i : Fin 5) :
    i ≠ i+1 ∧ i ≠ i+2 ∧ i ≠ i-1 ∧ i ≠ i-2 ∧
    i+1 ≠ i+2 ∧ i+1 ≠ i-1 ∧ i+1 ≠ i-2 ∧
    i+2 ≠ i-1 ∧ i+2 ≠ i-2 ∧ i-1 ≠ i-2 := by
  revert i
  decide

abbrev twins (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (c : Fin 5 → Fin 23) (i : Fin 5) :=
  F.neighborFinset (c (i-1)) ∩ F.neighborFinset (c (i+1))

abbrev singles (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U : Finset (Fin 23)) (c : Fin 5 → Fin 23) (i : Fin 5) :=
  traceOn F (c i) (onceOn F U)

abbrev twinCount (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (c : Fin 5 → Fin 23) (i : Fin 5) := (twins F c i).card

abbrev singleCount (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U : Finset (Fin 23)) (c : Fin 5 → Fin 23) (i : Fin 5) := (singles F U c i).card

lemma mem_twins : x ∈ twins F c i ↔ F.Adj x (c (i-1)) ∧ F.Adj x (c (i+1)) := by
  rw [twins,mem_inter,mem_neighborFinset,mem_neighborFinset]
  exact ⟨fun p => ⟨p.1.symm,p.2.symm⟩,fun p => ⟨p.1.symm,p.2.symm⟩⟩

lemma mem_single : x ∈ singles F U c i ↔ F.Adj x (c i) ∧ hits F x U = 1 := by
  rw [singles,mem_trace,onceOn,mem_filter]
  exact ⟨fun p => ⟨p.1.symm,p.2.2⟩,fun p => ⟨p.1.symm,mem_univ _,p.2⟩⟩

lemma Rim.anchor (h : Rim F U c) (i : Fin 5) : c i ∈ twins F c i := by
  have t := h.step (i-1)
  simp only [turn i] at t
  exact mem_twins.mpr ⟨t.symm,h.step i⟩

lemma Rim.deg (h : Rim F U c) (i : Fin 5) : F.degree (c i) = 8 :=
  (h.cy.2.1 _ (h.mem i)).1

lemma Rim.cover (h : Rim F U c) : univ.image c = U := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h.mem i
  rw [card_image_of_injective _ h.inj,card_univ,Fintype.card_fin,h.cy.1]

lemma Rim.position (h : Rim F U c) (hx : x ∈ U) : ∃ i, c i = x := by
  rw [← h.cover] at hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ⟨_,rfl⟩

lemma Rim.unique (h : Rim F U c) (hx : x ∈ singles F U c i) :
    traceOn F x U = {c i} := by
  obtain ⟨a,b⟩ := mem_single.mp hx
  apply Eq.symm
  apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_trace.mpr ⟨a,h.mem i⟩))
  change hits F x U ≤ _
  rw [b,card_singleton]

lemma Rim.arcs (h : Rim F U c) (hx : x ∈ twins F c i) :
    traceOn F x U = {c (i-1),c (i+1)} := by
  obtain ⟨a,b⟩ := mem_twins.mp hx
  apply Eq.symm
  apply eq_of_subset_of_card_le (insert_subset (mem_trace.mpr ⟨a,h.mem _⟩)
    (singleton_subset_iff.mpr (mem_trace.mpr ⟨b,h.mem _⟩)))
  have d : c (i-1) ≠ c (i+1) := fun e => (show ∀ j : Fin 5, j-1 ≠ j+1 by decide) i (h.inj e)
  rw [card_pair d]
  exact h.cy.2.2 x

lemma Rim.hit (h : Rim F U c) (hx : x ∈ twins F c i) : hits F x U = 2 := by
  change (traceOn F x U).card = 2
  rw [h.arcs hx,card_pair (fun e => (show ∀ j : Fin 5, j-1 ≠ j+1 by decide) i (h.inj e))]

lemma Rim.adj (h : Rim F U c) (hx : x ∈ twins F c i) :
    F.Adj x (c j) ↔ j = i-1 ∨ j = i+1 := by
  have a : F.Adj x (c j) ↔ c j ∈ traceOn F x U := by simp [h.mem j]
  rw [a,h.arcs hx,mem_insert,mem_singleton,h.inj.eq_iff,h.inj.eq_iff]

lemma Rim.only (h : Rim F U c) (hx : x ∈ singles F U c i) :
    F.Adj x (c j) ↔ j = i := by
  have a : F.Adj x (c j) ↔ c j ∈ traceOn F x U := by simp [h.mem j]
  rw [a,h.unique hx,mem_singleton,h.inj.eq_iff]

lemma Rim.positionTwo (h : Rim F U c) (a : hits F x U = 2) :
    ∃ i, x ∈ twins F c i := by
  obtain ⟨y,hy,z,hz,n⟩ := obtain_two (S := traceOn F x U) a.ge
  obtain ⟨e,b⟩ := mem_trace.mp hy
  obtain ⟨g,d⟩ := mem_trace.mp hz
  obtain ⟨i,rfl⟩ := h.position b
  obtain ⟨j,rfl⟩ := h.position d
  have f := common_free h.tf e g
  rcases apart i j with q|q|q|q|q <;> subst j
  · exact False.elim (n rfl)
  · exact False.elim (f (h.step i))
  · exact ⟨i+1,mem_twins.mpr (by simp only [turn i];exact ⟨e,g⟩)⟩
  · exact ⟨i-1,mem_twins.mpr (by simp only [turn i];exact ⟨g,e⟩)⟩
  have q := h.step (i-1)
  simp only [turn i] at q
  exact False.elim (f q.symm)

lemma Rim.positionOne (h : Rim F U c) (a : hits F x U = 1) :
    ∃ i, x ∈ singles F U c i := by
  obtain ⟨y,hy,e⟩ := has_hit.mp (show 0 < hits F x U by omega)
  obtain ⟨i,rfl⟩ := h.position hy
  exact ⟨i,mem_single.mpr ⟨e,a⟩⟩

lemma Rim.split (h : Rim F U c) (x : Fin 23) :
    (∃ i, x ∈ twins F c i) ∨ (∃ i, x ∈ singles F U c i) ∨ x ∈ noneOn F U := by
  have d := h.cy.2.2 x
  by_cases a : hits F x U = 2
  · exact Or.inl (h.positionTwo a)
  by_cases b : hits F x U = 1
  · exact Or.inr (Or.inl (h.positionOne b))
  exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _,by omega⟩))

lemma Rim.dd (h : Rim F U c) (n : i ≠ j) : Disjoint (twins F c i) (twins F c j) := by
  apply Finset.disjoint_left.mpr
  intro x p q
  have a := (h.adj p).mp (mem_twins.mp q).1
  have b := (h.adj p).mp (mem_twins.mp q).2
  exact n ((show ∀ u v : Fin 5, (v-1 = u-1 ∨ v-1 = u+1) →
    (v+1 = u-1 ∨ v+1 = u+1) → u = v by decide) i j a b)

lemma Rim.ss (h : Rim F U c) (n : i ≠ j) :
    Disjoint (singles F U c i) (singles F U c j) :=
  Finset.disjoint_left.mpr fun _ p q => n ((h.only q).mp (mem_single.mp p).1)

lemma Rim.ds (h : Rim F U c) (i j : Fin 5) : Disjoint (twins F c i) (singles F U c j) :=
  Finset.disjoint_left.mpr fun _ p q => by have := h.hit p;have := (mem_single.mp q).2;omega

lemma Rim.dz (h : Rim F U c) (i : Fin 5) : Disjoint (twins F c i) (noneOn F U) :=
  Finset.disjoint_left.mpr fun _ p q => by have := h.hit p;have := (mem_filter.mp q).2;omega

lemma sz (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (i : Fin 5) : Disjoint (singles F U c i) (noneOn F U) :=
  Finset.disjoint_left.mpr fun _ p q => by
    have := (mem_single.mp p).2
    have := (mem_filter.mp q).2
    omega

lemma Base.dfree (h : Base F U) (c : Fin 5 → Fin 23) (i : Fin 5) :
    indep F (twins F c i) := free_part (independent_neighbors F h.tf _) inter_subset_left

lemma Base.sfree (h : Base F U) (c : Fin 5 → Fin 23) (i : Fin 5) :
    indep F (singles F U c i) := trace_ind h.tf _ _

lemma Rim.dd_edge (h : Rim F U c) (hx : x ∈ twins F c i) (hy : y ∈ twins F c j)
    (e : F.Adj x y) : j = i-1 ∨ j = i+1 := by
  have a : ∀ l, (l = i-1 ∨ l = i+1) → (l = j-1 ∨ l = j+1) → False :=
    fun l p q => common_free h.tf ((h.adj hx).mpr p).symm ((h.adj hy).mpr q).symm e
  exact (show ∀ s t : Fin 5, (∀ l, (l = s-1 ∨ l = s+1) → (l = t-1 ∨ l = t+1) → False) →
    t = s-1 ∨ t = s+1 by decide) i j a

lemma Rim.ds_edge (h : Rim F U c) (hx : x ∈ twins F c i) (hy : y ∈ singles F U c j)
    (e : F.Adj x y) : j = i ∨ j = i+2 ∨ j = i-2 := by
  have a : ¬(j = i-1 ∨ j = i+1) := fun p =>
    common_free h.tf ((h.adj hx).mpr p).symm (mem_single.mp hy).1.symm e
  rcases apart i j with q|q|q|q|q
  · exact Or.inl q
  · exact False.elim (a (Or.inr q))
  · exact Or.inr (Or.inl q)
  · exact Or.inr (Or.inr q)
  exact False.elim (a (Or.inl q))

lemma sum5 {G : Type*} [AddCommMonoid G] (f : Fin 5 → G) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  rw [show (univ : Finset (Fin 5)) = {0,1,2,3,4} by decide]
  simp

lemma enum5 (i : Fin 5) : (univ : Finset (Fin 5)) = {i,i-1,i+1,i+2,i-2} := by
  revert i
  decide

lemma ring5 {G : Type*} [AddCommMonoid G] (f : Fin 5 → G) (i : Fin 5) :
    (∑ j, f j) = f i + (f (i-1) + (f (i+1) + (f (i+2) + f (i-2)))) := by
  rw [enum5 i]
  obtain ⟨a,b,c,d,e,g,k,l,m,n⟩ := apart5 i
  simp [a,b,c,d,e,g.symm,k,l.symm,m,n]

abbrev doubles (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23)) :=
  univ.filter fun x => hits F x U = 2

lemma Rim.sumD (h : Rim F U c) {G : Type*} [AddCommMonoid G] (f : Fin 23 → G) :
    (∑ x ∈ doubles F U, f x) = ∑ i, ∑ x ∈ twins F c i, f x := by
  have e : doubles F U = univ.biUnion (twins F c) := by
    ext x
    rw [doubles,mem_filter,mem_biUnion]
    exact ⟨fun p => (h.positionTwo p.2).imp fun _ q => ⟨mem_univ _,q⟩,
      by rintro ⟨i,_,q⟩;exact ⟨mem_univ _,h.hit q⟩⟩
  rw [e,sum_biUnion (fun _ _ _ _ n => h.dd n)]

lemma Rim.sumS (h : Rim F U c) {G : Type*} [AddCommMonoid G] (f : Fin 23 → G) :
    (∑ x ∈ onceOn F U, f x) = ∑ i, ∑ x ∈ singles F U c i, f x := by
  have e : onceOn F U = univ.biUnion (singles F U c) := by
    ext x
    rw [onceOn,mem_filter,mem_biUnion]
    exact ⟨fun p => (h.positionOne p.2).imp fun _ q => ⟨mem_univ _,q⟩,
      by rintro ⟨i,_,q⟩;exact ⟨mem_univ _,(mem_single.mp q).2⟩⟩
  rw [e,sum_biUnion (fun _ _ _ _ n => h.ss n)]

lemma Base.partition (h : Base F U) {G : Type*} [AddCommMonoid G] (f : Fin 23 → G) :
    (∑ x, f x) = (∑ x ∈ doubles F U, f x) + (∑ x ∈ onceOn F U, f x) +
      ∑ x ∈ noneOn F U, f x := by
  have a : Disjoint (doubles F U) (onceOn F U) := Finset.disjoint_left.mpr fun _ p q => by
    have := (mem_filter.mp p).2
    have := (mem_filter.mp q).2
    omega
  have b : Disjoint (doubles F U ∪ onceOn F U) (noneOn F U) := by
    apply Finset.disjoint_left.mpr
    intro x p q
    have := (mem_filter.mp q).2
    rcases mem_union.mp p with r|r <;> have := (mem_filter.mp r).2 <;> omega
  have e : doubles F U ∪ onceOn F U ∪ noneOn F U = univ := by
    ext x
    simp only [doubles,onceOn,noneOn,mem_union,mem_filter,mem_univ,true_and,iff_true]
    have := h.cy.2.2 x
    omega
  rw [← sum_union a,← sum_union b,e]

lemma Rim.decomposition (h : Rim F U c) {G : Type*} [AddCommMonoid G] (f : Fin 23 → G) :
    (∑ x, f x) = (∑ i, ∑ x ∈ twins F c i, f x) + (∑ i, ∑ x ∈ singles F U c i, f x) +
      ∑ x ∈ noneOn F U, f x := by
  rw [h.partition f,h.sumD,h.sumS]

lemma Rim.widthS (h : Rim F U c) :
    (∑ i, singleCount F U c i) + 2 * (noneOn F U).card = 6 := by
  have a := h.sumS (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at a
  unfold singleCount
  rw [← a,add_comm]
  exact h.six

lemma Rim.widthD (h : Rim F U c) :
    (∑ i, twinCount F c i) = 17 + (noneOn F U).card := by
  have a := h.decomposition (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin] at a
  have t := h.widthS
  unfold singleCount at t
  unfold twinCount
  omega

lemma Rim.neighbors (h : Rim F U c) (i : Fin 5) :
    F.neighborFinset (c i) = twins F c (i-1) ∪ twins F c (i+1) ∪ singles F U c i := by
  ext x
  rw [mem_neighborFinset,mem_union,mem_union]
  constructor
  · intro e
    rcases h.split x with ⟨j,hj⟩|⟨j,hj⟩|hz
    · have a := (h.adj hj).mp e.symm
      have n := (show ∀ i j : Fin 5, (i = j-1 ∨ i = j+1) → j = i-1 ∨ j = i+1 by decide) i j a
      rcases n with q|q
      · exact Or.inl (Or.inl (q ▸ hj))
      exact Or.inl (Or.inr (q ▸ hj))
    · have a := (h.only hj).mp e.symm
      exact Or.inr (a.symm ▸ hj)
    exact False.elim ((zero_iff _ _ _).mp (mem_filter.mp hz).2 _ (h.mem i) e.symm)
  rintro ((a|a)|a)
  · have b := (mem_twins.mp a).2
    simp only [turn i] at b
    exact b.symm
  · have b := (mem_twins.mp a).1
    simp only [turn i] at b
    exact b.symm
  exact (mem_single.mp a).1.symm

lemma Rim.balance (h : Rim F U c) (i : Fin 5) :
    twinCount F c (i-1) + twinCount F c (i+1) + singleCount F U c i = 8 := by
  have t := h.deg i
  rw [← card_neighborFinset_eq_degree,h.neighbors i,
    card_union_of_disjoint (disjoint_union_left.mpr ⟨h.ds _ _,h.ds _ _⟩),
    card_union_of_disjoint (h.dd ((show ∀ j : Fin 5, j-1 ≠ j+1 by decide) i))] at t
  exact t

lemma Rim.count (h : Rim F U c) (i : Fin 5) :
    twinCount F c i = 1 + (noneOn F U).card + singleCount F U c (i+2) + singleCount F U c (i-2) := by
  have a := h.balance (i+2)
  have b := h.balance (i-2)
  simp only [turn i] at a b
  have := h.widthD
  rw [ring5 _ i] at this
  omega

/- The row of a vertex in class i only uses double classes at
   i-1 and i+1, the three permitted single classes, and the zero class. -/
abbrev missing (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (x : Fin 23) (T : Finset (Fin 23)) :=
  T.card - hits F x T

lemma missing_sum (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (x : Fin 23) (T : Finset (Fin 23)) :
    missing F x T + hits F x T = T.card := Nat.sub_add_cancel (hits_le _ _ _)

lemma missing_card (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (x : Fin 23) (T : Finset (Fin 23)) :
    (T \ traceOn F x T).card = missing F x T := by rw [card_sdiff_of_subset inter_subset_right]

lemma Rim.single_at (h : Rim F U c) (i j : Fin 5) :
    hits F (c i) (singles F U c j) = if i = j then singleCount F U c j else 0 := by
  by_cases a : i = j
  · subst i
    rw [if_pos rfl]
    exact full_hits.mpr fun _ p => (mem_single.mp p).1.symm
  rw [if_neg a]
  exact (zero_iff _ _ _).mpr fun _ p e => a ((h.only p).mp e.symm)

lemma Rim.double_at (h : Rim F U c) (i j : Fin 5) :
    hits F (c i) (twins F c j) = if i = j-1 ∨ i = j+1 then twinCount F c j else 0 := by
  split
  next a => exact full_hits.mpr (fun _ p => ((h.adj p).mpr a).symm)
  next a => exact (zero_iff _ _ _).mpr (fun _ p e => a ((h.adj p).mp e.symm))

lemma Rim.zero_at (h : Rim F U c) (i : Fin 5) : hits F (c i) (noneOn F U) = 0 :=
  (zero_iff _ _ _).mpr fun _ p e => (zero_iff _ _ _).mp (mem_filter.mp p).2 _ (h.mem i) e.symm

lemma Rim.div (h : Rim F U c) (x : Fin 23) :
    F.degree x = (∑ i, hits F x (twins F c i)) + (∑ i, hits F x (singles F U c i)) +
      hits F x (noneOn F U) := by
  have b := h.decomposition (fun y => hits F y {x})
  have a (T : Finset (Fin 23)) : (∑ y ∈ T, hits F y {x}) = hits F x T :=
    (sym_mass F T {x}).trans (sum_singleton _ _)
  simp_rw [a] at b
  rw [← card_neighborFinset_eq_degree]
  simpa only [hits,inter_univ] using b

lemma Rim.dzero (h : Rim F U c) (hx : x ∈ twins F c i)
    (n : j ≠ i-1) (m : j ≠ i+1) : hits F x (twins F c j) = 0 :=
  (zero_iff _ _ _).mpr fun _ p e => (h.dd_edge hx p e).elim n m

lemma Rim.szero (h : Rim F U c) (hx : x ∈ twins F c i)
    (n : j ≠ i) (m : j ≠ i+2) (l : j ≠ i-2) : hits F x (singles F U c j) = 0 :=
  (zero_iff _ _ _).mpr fun _ p e => (h.ds_edge hx p e).elim n (fun v => v.elim m l)

lemma Rim.row (h : Rim F U c) (hx : x ∈ twins F c i) :
    F.degree x = hits F x (twins F c (i-1)) + hits F x (twins F c (i+1)) +
      hits F x (singles F U c i) + hits F x (singles F U c (i+2)) +
      hits F x (singles F U c (i-2)) + hits F x (noneOn F U) := by
  have d := h.div x
  rw [ring5 _ i,ring5 _ i] at d
  obtain ⟨a,b,t,z,e,g,k,l,m,n⟩ := apart5 i
  rw [h.dzero hx t a,h.dzero hx l e.symm,h.dzero hx n.symm k.symm,
    h.szero hx t.symm l.symm n,h.szero hx a.symm e k] at d
  omega

lemma Rim.identity (h : Rim F U c) (hx : x ∈ twins F c i) :
    missing F x (twins F c (i-1)) + missing F x (twins F c (i+1)) +
      missing F x (singles F U c i) = (8 - F.degree x) +
        hits F x (singles F U c (i+2)) + hits F x (singles F U c (i-2)) +
        hits F x (noneOn F U) := by
  have a := h.balance i
  unfold twinCount singleCount at a
  have := h.row hx
  have := missing_sum F x (twins F c (i-1))
  have := missing_sum F x (twins F c (i+1))
  have := missing_sum F x (singles F U c i)
  have := h.top x
  omega

lemma Rim.hasLeft (h : Rim F U c) (hx : x ∈ twins F c i) :
    missing F x (twins F c (i-1)) < twinCount F c (i-1) := by
  have := force_positive F (h.anchor _) (mem_twins.mp hx).1
  have := missing_sum F x (twins F c (i-1))
  unfold twinCount
  omega

lemma Rim.hasRight (h : Rim F U c) (hx : x ∈ twins F c i) :
    missing F x (twins F c (i+1)) < twinCount F c (i+1) := by
  have := force_positive F (h.anchor _) (mem_twins.mp hx).2
  have := missing_sum F x (twins F c (i+1))
  unfold twinCount
  omega

/- Add the single neighbors of x from one side to the independent
   neighborhood of its anchor. On the other side the whole double
   class can be retained. -/
lemma Rim.extend {k : Fin 5} (h : Rim F U c) (_hx : x ∈ twins F c i)
    (n : j ≠ l) (d : l = i-1 ∨ l = i+1) (g : j = i-1 ∨ j = i+1)
    (a : k = l-1 ∨ k = l+1) (b : k ≠ i) :
    hits F x (twins F c j) + hits F x (singles F U c i) + twinCount F c l +
      hits F x (singles F U c k) ≤ 8 := by
  let T := traceOn F x (twins F c j) ∪ traceOn F x (singles F U c i)
  let Y := twins F c l
  let P := traceOn F x (singles F U c k)
  have st : T ⊆ F.neighborFinset x := union_subset inter_subset_left inter_subset_left
  have sp : P ⊆ F.neighborFinset x := inter_subset_left
  have t : T ⊆ F.neighborFinset (c i) := by
    intro w hw
    rw [mem_neighborFinset]
    rcases mem_union.mp hw with e|e
    · have r := (show ∀ i j : Fin 5, (j = i-1 ∨ j = i+1) → i = j-1 ∨ i = j+1 by decide) i j g
      exact ((h.adj (mem_trace.mp e).2).mpr r).symm
    exact (mem_single.mp (mem_trace.mp e).2).1.symm
  have y : Y ⊆ F.neighborFinset (c i) := by
    intro w hw
    have r := (show ∀ i j : Fin 5, (j = i-1 ∨ j = i+1) → i = j-1 ∨ i = j+1 by decide) i l d
    exact (F.mem_neighborFinset _ _).mpr ((h.adj hw).mpr r).symm
  have f : indep F (T ∪ Y ∪ P) := by
    apply join_free (free_part (independent_neighbors F h.tf (c i)) (union_subset t y))
      (free_part (independent_neighbors F h.tf x) sp)
    intro u hu v hv
    rcases mem_union.mp hu with q|q
    · exact independent_neighbors F h.tf x u (st q) v (sp hv)
    exact common_free h.tf ((h.adj q).mpr a).symm (mem_single.mp (mem_trace.mp hv).2).1.symm
  have dt : Disjoint T Y := disjoint_union_left.mpr
    ⟨(h.dd n).mono_left inter_subset_right,(h.ds _ _).symm.mono_left inter_subset_right⟩
  have dp : Disjoint (T ∪ Y) P := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨(h.ds _ _).mono inter_subset_right inter_subset_right,
      (h.ss b.symm).mono inter_subset_right inter_subset_right⟩,
        (h.ds _ _).mono_right inter_subset_right⟩
  have e := h.width _ f
  rw [card_union_of_disjoint dp,card_union_of_disjoint dt] at e
  unfold T at e
  rw [card_union_of_disjoint ((h.ds _ _).mono inter_subset_right inter_subset_right)] at e
  exact e

lemma Rim.hallL (h : Rim F U c) (hx : x ∈ twins F c i) :
    hits F x (singles F U c (i+2)) ≤
      missing F x (twins F c (i-1)) + missing F x (singles F U c i) := by
  have b := h.extend hx ((show ∀ j : Fin 5, j-1 ≠ j+1 by decide) i)
    (Or.inr rfl) (Or.inl rfl) (Or.inr (show i+2 = i+1+1 by simp only [turn i]))
    (by exact (show ∀ j : Fin 5, j+2 ≠ j by decide) i)
  have a := h.balance i
  unfold twinCount at a b
  unfold singleCount at a
  have := missing_sum F x (twins F c (i-1))
  have := missing_sum F x (singles F U c i)
  omega

lemma Rim.hallR (h : Rim F U c) (hx : x ∈ twins F c i) :
    hits F x (singles F U c (i-2)) ≤
      missing F x (twins F c (i+1)) + missing F x (singles F U c i) := by
  have b := h.extend hx ((show ∀ j : Fin 5, j+1 ≠ j-1 by decide) i)
    (Or.inl rfl) (Or.inr rfl) (Or.inl (show i-2 = i-1-1 by simp only [turn i]))
    (by exact (show ∀ j : Fin 5, j-2 ≠ j by decide) i)
  have a := h.balance i
  unfold twinCount at a b
  unfold singleCount at a
  have := missing_sum F x (twins F c (i+1))
  have := missing_sum F x (singles F U c i)
  omega

lemma Rim.common (h : Rim F U c) (hx : x ∈ twins F c i)
    (hy : y ∈ twins F c j) (e : j = i-1 ∨ j = i+1) (n : ¬ F.Adj x y) :
    ∃ z, F.Adj x z ∧ F.Adj y z ∧
      (z ∈ noneOn F U ∨ z ∈ singles F U c (if j = i-1 then i+2 else i-2)) := by
  have d : Disjoint (traceOn F x U) (traceOn F y U) := by
    rw [h.arcs hx,h.arcs hy]
    apply Finset.disjoint_left.mpr
    intro w a b
    simp only [mem_insert,mem_singleton] at a b
    have r := (show ∀ i j : Fin 5, (j = i-1 ∨ j = i+1) →
      i-1 ≠ j-1 ∧ i-1 ≠ j+1 ∧ i+1 ≠ j-1 ∧ i+1 ≠ j+1 by decide) i j e
    rcases a with a|a <;> rcases b with b|b <;> have := h.inj (a.symm.trans b) <;> tauto
  have r : ¬ ∀ z, hits F z U ≤ 1 → F.Adj x z → ¬ F.Adj y z :=
    fun p => n ((h.rule x y (h.hit hx) (h.hit hy)).mpr ⟨d,p⟩)
  push Not at r
  obtain ⟨z,a,b,t⟩ := r
  refine ⟨z,b,t,?_⟩
  by_cases k : hits F z U = 0
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,k⟩)
  obtain ⟨l,p⟩ := h.positionOne (by omega : hits F z U = 1)
  have f := (show ∀ i j l : Fin 5, (j = i-1 ∨ j = i+1) →
    (l = i ∨ l = i+2 ∨ l = i-2) → (l = j ∨ l = j+2 ∨ l = j-2) →
    l = if j = i-1 then i+2 else i-2 by decide) i j l e (h.ds_edge hx p b) (h.ds_edge hy p t)
  exact Or.inr (f ▸ p)

lemma Rim.shared (h : Rim F U c) (hx : x ∈ twins F c i)
    (hy : y ∈ singles F U c i) (n : ¬ F.Adj x y) :
    ∃ z, F.Adj x z ∧ F.Adj y z ∧
      (z ∈ noneOn F U ∨ z ∈ singles F U c (i+2) ∨ z ∈ singles F U c (i-2)) := by
  have ne : x ≠ y := fun v => disjoint_left.mp (h.ds _ _) hx (v.symm ▸ hy)
  obtain ⟨z,e,a⟩ := h.sat x y ne n
  refine ⟨z,e,a,?_⟩
  rcases h.split z with ⟨j,p⟩|⟨j,p⟩|p
  · have w := (h.adj p).mpr (show i = j-1 ∨ i = j+1 from
      (show ∀ u v : Fin 5, (v = u-1 ∨ v = u+1) → u = v-1 ∨ u = v+1 by decide) i j
        (h.dd_edge hx p e))
    exact False.elim (common_free h.tf (mem_single.mp hy).1.symm w.symm a)
  · rcases h.ds_edge hx p e with q|q|q <;> subst j
    · exact False.elim (h.sfree c i y hy z p a)
    · exact Or.inr (Or.inl p)
    exact Or.inr (Or.inr p)
  exact Or.inl p

lemma Base.subMissing (h : Base F U) (e : F.Adj x y) (S : Finset (Fin 23)) :
    hits F y S ≤ missing F x S := by
  have := no_meet h.tf e S
  unfold missing
  omega

lemma Rim.supply (h : Rim F U c) (hx : x ∈ twins F c i)
    (e : j = i-1 ∨ j = i+1)
    (b : hits F x (singles F U c (if j = i-1 then i+2 else i-2)) = 0) :
    missing F x (twins F c j) ≤ mass F (traceOn F x (noneOn F U)) (twins F c j) := by
  let T := twins F c j
  let S := traceOn F x (noneOn F U)
  have k : (T \ traceOn F x T).card * 1 ≤ mass F (T \ traceOn F x T) S := by
    apply floor_sum
    intro y hy
    obtain ⟨a,t⟩ := mem_sdiff.mp hy
    obtain ⟨z,g,q,d⟩ := h.common hx a e (fun f => t (mem_trace.mpr ⟨f,a⟩))
    exact force_positive F (mem_trace.mpr ⟨g,d.resolve_right fun p => (zero_iff _ _ _).mp b z p g⟩) q
  rw [missing_card,mul_one] at k
  rw [sym_mass]
  exact k.trans (sum_sub_le sdiff_subset)

lemma hit_cover (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S A B C : Finset (Fin 23))
    (p : ∀ x ∈ S, ∃ y, F.Adj x y ∧ (y ∈ A ∨ y ∈ B ∨ y ∈ C)) :
    S.card ≤ mass F S A + mass F S B + mass F S C := by
  have g : S.card * 1 ≤ mass F S A + mass F S B + mass F S C := by
    unfold mass
    rw [← sum_add_distrib,← sum_add_distrib]
    apply floor_sum
    intro x hx
    obtain ⟨y,e,b⟩ := p _ hx
    rcases b with b|b|b <;> have := force_positive F b e <;> omega
  simpa only [mul_one] using g

lemma mass_select (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (x : Fin 23)
    (s : T ⊆ S) (A : Finset (Fin 23)) :
    mass F T (traceOn F x A) ≤ (if hits F x A = 0 then 0 else mass F S A) := by
  split
  next e =>
    have p : traceOn F x A = ∅ := card_eq_zero.mp e
    simp [p,mass,hits]
  next =>
    exact (sum_sub_le s).trans (sum_le_sum fun _ _ => hit_mono _ inter_subset_right)

lemma Rim.crossBound (h : Rim F U c) (hx : x ∈ twins F c i) :
    missing F x (singles F U c i) ≤
      (if hits F x (singles F U c (i+2)) = 0 then 0
        else mass F (singles F U c i) (singles F U c (i+2))) +
      (if hits F x (singles F U c (i-2)) = 0 then 0
        else mass F (singles F U c i) (singles F U c (i-2))) +
      mass F (traceOn F x (noneOn F U)) (singles F U c i) := by
  let S := singles F U c i
  let D := S \ traceOn F x S
  have d : D ⊆ S := sdiff_subset
  have p := hit_cover F D (traceOn F x (singles F U c (i+2)))
    (traceOn F x (singles F U c (i-2))) (traceOn F x (noneOn F U)) (by
      intro y hy
      obtain ⟨a,n⟩ := mem_sdiff.mp hy
      obtain ⟨z,e,t,g⟩ := h.shared hx a (fun b => n (mem_trace.mpr ⟨b,a⟩))
      refine ⟨z,t,?_⟩
      rcases g with b|b|b
      · exact Or.inr (Or.inr (mem_trace.mpr ⟨e,b⟩))
      · exact Or.inl (mem_trace.mpr ⟨e,b⟩)
      exact Or.inr (Or.inl (mem_trace.mpr ⟨e,b⟩)))
  rw [← missing_card,sym_mass F (traceOn F x (noneOn F U))]
  exact p.trans (Nat.add_le_add (Nat.add_le_add (mass_select F x d _) (mass_select F x d _))
    (sum_sub_le d))

lemma Base.product_bound (h : Base F U) (x : Fin 23) (S T : Finset (Fin 23)) :
    hits F x S * hits F x T + mass F S T ≤ S.card * T.card := by
  let D := traceOn F x S
  have s : D ⊆ S := inter_subset_right
  have a : D.card * hits F x T + mass F D T ≤ D.card * T.card := by
    have e : (∑ _y ∈ D, hits F x T) = D.card * hits F x T := trace_sum fun _ _ => rfl
    rw [← e,mass,← sum_add_distrib]
    exact cap_sum fun _ p => no_meet h.tf (mem_trace.mp p).1 T
  have e := card_split s
  have p := congrArg (fun b => b*T.card) e
  rw [add_mul] at p
  have := mass_le F (S \ D) T
  have := msplit F T s
  change D.card * hits F x T + mass F S T ≤ S.card * T.card
  omega

lemma Base.triples (h : Base F U) (S T D : Finset (Fin 23)) :
    D.card * mass F S T + T.card * mass F S D + S.card * mass F T D ≤
      2 * S.card * T.card * D.card := by
  have lim : D.card * mass F S T + T.card * mass F S D + S.card * mass F T D ≤
      S.card * (T.card * (2 * D.card)) := by
    unfold mass
    rw [mul_sum,mul_sum,← sum_add_distrib,← smul_eq_mul,← sum_const,← sum_add_distrib]
    apply cap_sum
    intro x _
    have hit : hits F x T = ∑ y ∈ T, if F.Adj x y then 1 else 0 := by
      rw [sum_top]
      unfold hits
      congr 1
      ext y
      simp [and_comm]
    rw [hit,mul_sum,← smul_eq_mul,← sum_const,← sum_add_distrib,← sum_add_distrib]
    apply cap_sum
    intro y _
    have := hits_le F x D
    have := hits_le F y D
    split
    next e =>
      have := no_meet h.tf e D
      omega
    next => omega
  exact lim.trans_eq (by ac_rfl)

/- A degree-eight closed walk of length five is admissible in the
   extremality condition. This will also be used for walks containing
   a single neighbor of the old cycle. -/
lemma sum_walk {G : Type*} [AddCommMonoid G] (f : Fin 23 → G)
    (inj : Function.Injective c) : (∑ x ∈ univ.image c, f x) = ∑ i, f (c i) :=
  sum_image (fun _ _ _ _ e => inj e)

lemma walk_high (tf : F.CliqueFree 3) (step : ∀ i, F.Adj (c i) (c (i+1)))
    (high : ∀ i, F.degree (c i) = 8) : pent F (univ.image c) := by
  have inj := walk_inj tf step
  have cap (x : Fin 23) : hits F x (univ.image c) ≤ 2 := by
    let d := fun i => if F.Adj x (c i) then 1 else 0
    have e : hits F x (univ.image c) = ∑ i, d i := by
      have q : ∑ i, d i = ∑ y ∈ univ.image c, if F.Adj x y then 1 else 0 :=
        (sum_walk (fun y => if F.Adj x y then 1 else 0) inj).symm
      rw [q,sum_top]
      unfold hits
      congr 1
      ext y
      simp [and_comm]
    have b (i : Fin 5) : d i + d (i+1) ≤ 1 := by
      simp only [d]
      split_ifs with a g
      · exact False.elim (common_free tf a g (step i))
      all_goals decide
    rw [e,sum5]
    have b0 : d 0 + d 1 ≤ 1 := b 0
    have b1 : d 1 + d 2 ≤ 1 := b 1
    have b2 : d 2 + d 3 ≤ 1 := b 2
    have b3 : d 3 + d 4 ≤ 1 := b 3
    have b4 : d 4 + d 0 ≤ 1 := b 4
    omega
  refine ⟨by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_,cap⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  refine ⟨high i,le_antisymm (cap _) ?_⟩
  have p := step (i-1)
  simp only [turn i] at p
  have d : ({c (i-1),c (i+1)} : Finset _) ⊆ traceOn F (c i) (univ.image c) :=
    insert_subset (mem_trace.mpr ⟨p.symm,mem_image_of_mem c (mem_univ _)⟩)
      (singleton_subset_iff.mpr (mem_trace.mpr ⟨step i,mem_image_of_mem c (mem_univ _)⟩))
  have g := card_le_card d
  rwa [card_pair (fun e => (show ∀ j : Fin 5, j-1 ≠ j+1 by decide) i (inj e))] at g

abbrev replaceAt (c : Fin 5 → Fin 23) (i : Fin 5) (x : Fin 23) (j : Fin 5) :=
  if j = i then x else c j

abbrev swapped (c : Fin 5 → Fin 23) (i : Fin 5) (x : Fin 23) :=
  univ.image (replaceAt c i x)

lemma Rim.swapStep (h : Rim F U c) (hx : x ∈ twins F c i) :
    ∀ j, F.Adj (replaceAt c i x j) (replaceAt c i x (j+1)) := by
  intro j
  by_cases a : j = i
  · subst j
    rw [replaceAt,if_pos rfl,replaceAt,if_neg ((show ∀ j : Fin 5, j+1 ≠ j by decide) i)]
    exact (mem_twins.mp hx).2
  rw [replaceAt,if_neg a,replaceAt]
  split
  next b =>
    have v := (show ∀ i j : Fin 5, j+1 = i → j = i-1 by decide) i j b
    rw [v]
    exact (mem_twins.mp hx).1.symm
  next => exact h.step j

lemma Rim.swapHigh (h : Rim F U c) (hx : x ∈ twins F c i) (d : F.degree x = 8) :
    pent F (swapped c i x) := by
  apply walk_high h.tf (h.swapStep hx)
  intro j
  by_cases a : j = i
  · rw [replaceAt,if_pos a,d]
  rw [replaceAt,if_neg a,h.deg]

lemma Rim.swapSquare (h : Rim F U c) (hx : x ∈ twins F c i)
    (d : F.degree x = 8) (eq : (noneOn F U).card ≤ (noneOn F (swapped c i x)).card) :
    (∑ j, singleCount F U c j ^ 2) ≤
      ∑ j, singleCount F (swapped c i x) (replaceAt c i x) j ^ 2 := by
  have a := h.best _ (h.swapHigh hx d)
  have p := a.2 (le_antisymm a.1 eq)
  unfold square at p
  rw [← h.cover] at p
  rw [sum_walk _ h.inj,sum_walk _ (walk_inj h.tf (h.swapStep hx)),h.cover] at p
  exact p

lemma hit_walk (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (x : Fin 23)
    (inj : Function.Injective c) :
    hits F x (univ.image c) = ∑ i, if F.Adj x (c i) then 1 else 0 := by
  rw [← sum_walk (fun y => if F.Adj x y then 1 else (0 : ℕ)) inj,sum_top]
  unfold hits
  congr 1
  ext y
  simp [and_comm]

lemma Rim.change (h : Rim F U c) (hx : x ∈ twins F c i) (t : Fin 23) :
    hits F t (swapped c i x) + (if F.Adj t (c i) then 1 else 0) =
      hits F t U + (if F.Adj t x then 1 else 0) := by
  have a : hits F t U = ∑ j, if F.Adj t (c j) then 1 else 0 := by
    conv => lhs;rw [← h.cover]
    exact hit_walk _ _ h.inj
  rw [swapped,hit_walk _ _ (walk_inj h.tf (h.swapStep hx)),a,
    ← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => if F.Adj t (c j) then 1 else 0)
      (mem_univ i)]
  have g : (∑ j ∈ univ.erase i, if F.Adj t (replaceAt c i x j) then 1 else 0) =
      ∑ j ∈ univ.erase i, if F.Adj t (c j) then 1 else 0 := by
    exact sum_congr rfl fun j hj => by rw [replaceAt,if_neg (mem_erase.mp hj).1]
  rw [g,replaceAt,if_pos rfl]
  omega

lemma Rim.zero_swap (h : Rim F U c) (hx : x ∈ twins F c i) :
    (noneOn F U).card + missing F x (singles F U c i) ≤
      (noneOn F (swapped c i x)).card + hits F x (noneOn F U) := by
  let Z := noneOn F U
  let S := singles F U c i
  have d := (sz F U c i).symm.mono (show Z \ traceOn F x Z ⊆ Z from sdiff_subset)
    (show S \ traceOn F x S ⊆ S from sdiff_subset)
  have p : (Z \ traceOn F x Z) ∪ (S \ traceOn F x S) ⊆ noneOn F (swapped c i x) := by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have q := h.change hx y
    rcases mem_union.mp hy with r|r
    · obtain ⟨a,b⟩ := mem_sdiff.mp r
      have n : ¬F.Adj y x := fun p => b (mem_trace.mpr ⟨p.symm,a⟩)
      rw [if_neg n,(mem_filter.mp a).2] at q
      omega
    obtain ⟨a,b⟩ := mem_sdiff.mp r
    have n : ¬F.Adj y x := fun p => b (mem_trace.mpr ⟨p.symm,a⟩)
    rw [if_neg n,(mem_single.mp a).2,if_pos (mem_single.mp a).1] at q
    omega
  have r := card_le_card p
  rw [card_union_of_disjoint d,missing_card,missing_card] at r
  have := missing_sum F x Z
  change Z.card + missing F x S ≤ _ + hits F x Z
  omega

lemma Rim.replace_bound (h : Rim F U c) (hx : x ∈ twins F c i) (d : F.degree x = 8) :
    missing F x (singles F U c i) ≤ hits F x (noneOn F U) := by
  have := h.zero_swap hx
  have := (h.best _ (h.swapHigh hx d)).1
  omega

abbrev newSingle (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (i : Fin 5) (x : Fin 23) (j : Fin 5) :=
  singles F (swapped c i x) (replaceAt c i x) j

lemma Rim.mid (h : Rim F U c) (hx : x ∈ twins F c i)
    (d : F.degree x = 8) : singleCount F U c i ≤ (newSingle F c i x i).card := by
  let S := singles F U c i
  let Z := noneOn F U
  have p : traceOn F x S ∪ traceOn F x Z ⊆ newSingle F c i x i := by
    intro y hy
    rw [newSingle,mem_single,replaceAt,if_pos rfl]
    have q := h.change hx y
    rcases mem_union.mp hy with a|a
    · obtain ⟨e,b⟩ := mem_trace.mp a
      rw [if_pos e.symm,if_pos (mem_single.mp b).1,(mem_single.mp b).2] at q
      exact ⟨e.symm,by omega⟩
    obtain ⟨e,b⟩ := mem_trace.mp a
    have k := (mem_filter.mp b).2
    rw [if_pos e.symm,if_neg ((zero_iff _ _ _).mp k _ (h.mem i)),k] at q
    exact ⟨e.symm,by omega⟩
  have q := card_le_card p
  rw [card_union_of_disjoint ((sz F U c i).mono inter_subset_right inter_subset_right)] at q
  change hits F x S + hits F x Z ≤ _ at q
  have t : missing F x S ≤ hits F x Z := h.replace_bound hx d
  have := missing_sum F x S
  change S.card ≤ _
  omega

lemma Rim.still (h : Rim F U c) (hx : x ∈ twins F c i) (n : j ≠ i)
    (hy : y ∈ singles F U c j) (q : ¬ F.Adj x y) : y ∈ newSingle F c i x j := by
  rw [newSingle,mem_single,replaceAt,if_neg n]
  have g : ¬ F.Adj y (c i) := fun e => n ((h.only hy).mp e).symm
  have a := h.change hx y
  rw [if_neg g,if_neg (fun e => q e.symm),(mem_single.mp hy).2] at a
  exact ⟨(mem_single.mp hy).1,by omega⟩

lemma Rim.nextUp (h : Rim F U c) (hx : x ∈ twins F c i) (e : j = i-1 ∨ j = i+1) :
    singleCount F U c j ≤ (newSingle F c i x j).card := by
  apply card_le_card
  intro y hy
  have d : j ≠ i := fun t => by
    have := (h.adj hx).mpr e
    rw [t] at this
    have := (h.adj hx).mp this
    have := apart5 i
    tauto
  exact h.still hx d hy (common_free h.tf ((h.adj hx).mpr e).symm (mem_single.mp hy).1.symm)

lemma Rim.acrossUp (h : Rim F U c) (hx : x ∈ twins F c i)
    (j l : Fin 5) (n : j ≠ i) (u : i = l-1 ∨ i = l+1) (v : j = l-1 ∨ j = l+1) :
    missing F x (singles F U c j) + missing F x (twins F c l) ≤
      (newSingle F c i x j).card := by
  let S := singles F U c j
  let T := twins F c l
  have p : (S \ traceOn F x S) ∪ (T \ traceOn F x T) ⊆ newSingle F c i x j := by
    intro y hy
    rcases mem_union.mp hy with a|a
    · obtain ⟨b,t⟩ := mem_sdiff.mp a
      exact h.still hx n b fun e => t (mem_trace.mpr ⟨e,b⟩)
    obtain ⟨b,t⟩ := mem_sdiff.mp a
    rw [newSingle,mem_single,replaceAt,if_neg n]
    have q := h.change hx y
    have g : ¬ F.Adj y x := fun e => t (mem_trace.mpr ⟨e.symm,b⟩)
    rw [if_neg g,if_pos ((h.adj b).mpr u),h.hit b] at q
    exact ⟨(h.adj b).mpr v,by omega⟩
  have a := card_le_card p
  rw [card_union_of_disjoint ((h.ds l j).symm.mono sdiff_subset sdiff_subset),
    missing_card,missing_card] at a
  exact a

lemma Rim.sumNew (h : Rim F U c) (hx : x ∈ twins F c i) (d : F.degree x = 8) :
    (∑ j, (newSingle F c i x j).card) + 2 * (noneOn F (swapped c i x)).card = 6 := by
  let V := swapped c i x
  let p := replaceAt c i x
  have a := h.swapHigh hx d
  have b := six_exceptions F V a.1 a.2.1 a.2.2
  have e : (∑ j, (newSingle F c i x j).card) = (onceOn F V).card := by
    rw [← sum_walk (fun y => hits F y (onceOn F V)) (walk_inj h.tf (h.swapStep hx))]
    change mass F V (onceOn F V) = _
    rw [sym_mass,exact_mass (fun _ q => (mem_filter.mp q).2 : ∀ y ∈ onceOn F V, hits F y V = 1),mul_one]
  rw [e,add_comm]
  exact b

lemma Rim.optimal (h : Rim F U c) (hx : x ∈ twins F c i) (d : F.degree x = 8)
    (eq : missing F x (singles F U c i) = hits F x (noneOn F U)) :
    singleCount F U c (i+2)^2 + singleCount F U c (i-2)^2 ≤
      (missing F x (singles F U c (i+2)) + missing F x (twins F c (i+1)))^2 +
      (missing F x (singles F U c (i-2)) + missing F x (twins F c (i-1)))^2 := by
  have a := h.zero_swap hx
  have z : (noneOn F U).card ≤ (noneOn F (swapped c i x)).card := by omega
  have g := h.swapSquare hx d z
  change _ ≤ ∑ j, (newSingle F c i x j).card ^ 2 at g
  have n := h.sumNew hx d
  have w := h.widthS
  rw [ring5 _ i,ring5 _ i] at g
  rw [ring5 _ i] at n w
  have u := h.acrossUp hx (i+2) (i+1) ((show ∀ i : Fin 5, i+2 ≠ i by decide) i)
    (Or.inl (by simp only [turn i])) (Or.inr (by simp only [turn i]))
  have v := h.acrossUp hx (i-2) (i-1) ((show ∀ i : Fin 5, i-2 ≠ i by decide) i)
    (Or.inr (by simp only [turn i])) (Or.inl (by simp only [turn i]))
  have t := h.identity hx
  rw [d] at t
  have l : missing F x (singles F U c (i+2)) + hits F x (singles F U c (i+2)) =
      singleCount F U c (i+2) := missing_sum _ _ _
  have r : missing F x (singles F U c (i-2)) + hits F x (singles F U c (i-2)) =
      singleCount F U c (i-2) := missing_sum _ _ _
  have b := h.mid hx d
  have p := h.nextUp hx (Or.inl rfl)
  have q := h.nextUp hx (Or.inr rfl)
  rw [show (newSingle F c i x i).card = singleCount F U c i by omega,
    show (newSingle F c i x (i-1)).card = singleCount F U c (i-1) by omega,
    show (newSingle F c i x (i+1)).card = singleCount F U c (i+1) by omega,
    show (newSingle F c i x (i+2)).card =
      missing F x (singles F U c (i+2)) + missing F x (twins F c (i+1)) by omega,
    show (newSingle F c i x (i-2)).card =
      missing F x (singles F U c (i-2)) + missing F x (twins F c (i-1)) by omega] at g
  omega

/- A high edge from a single class to a double class two steps
   away permits a second five-cycle, passing through both ends. -/
lemma five_high (tf : F.CliqueFree 3)
    (dx : F.degree x = 8) (dy : F.degree y = 8) (dz : F.degree z = 8)
    (du : F.degree u = 8) (dv : F.degree v = 8)
    (a : F.Adj x y) (b : F.Adj y z) (g : F.Adj z u) (d : F.Adj u v) (e : F.Adj v x) :
    pent F {x,y,z,u,v} := by
  let c := fun i : Fin 5 => if i = 0 then x else if i = 1 then y else if i = 2 then z
    else if i = 3 then u else v
  have t : univ.image c = ({x,y,z,u,v} : Finset _) := by
    ext w
    simp only [mem_image,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩
      rcases fives i with rfl|rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rintro (rfl|rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    exact ⟨4,rfl⟩
  rw [← t]
  apply walk_high tf
  · intro i
    rcases fives i with rfl|rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact g
    · exact d
    exact e
  intro i
  rcases fives i with rfl|rfl|rfl|rfl|rfl
  · exact dx
  · exact dy
  · exact dz
  · exact du
  exact dv

lemma cardinal_gaps (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S : Finset (Fin 23)) (x y) :
    S.card ≤ (S \ (traceOn F x S ∪ traceOn F y S)).card + hits F x S + hits F y S := by
  have d := card_split (show traceOn F x S ∪ traceOn F y S ⊆ S from
    union_subset inter_subset_right inter_subset_right)
  have p := card_union_le (traceOn F x S) (traceOn F y S)
  change _ ≤ (traceOn F x S).card + (traceOn F y S).card at p
  unfold hits
  unfold traceOn at *
  omega

lemma Rim.detour {k m : Fin 5} (h : Rim F U c)
    (hy : y ∈ singles F U c j) (hx : x ∈ twins F c i)
    (e : F.Adj y x) (dx : F.degree x = 8) (dy : F.degree y = 8)
    (g : l = i-1 ∨ l = i+1) (a : k = i-1 ∨ k = i+1)
    (b : m = k-1 ∨ m = k+1) (n : j = m-1 ∨ j = m+1)
    (sj : j ≠ l) (sk : k ≠ l) (sm : m ≠ l) :
    singleCount F U c l ≤ hits F x (noneOn F U) +
      hits F y (singles F U c l) + hits F y (noneOn F U) := by
  let V : Finset (Fin 23) := {c j,y,x,c k,c m}
  have t : pent F V := five_high h.tf (h.deg _) dy dx (h.deg _) (h.deg _)
    (mem_single.mp hy).1.symm e ((h.adj hx).mpr a)
    ((h.adj (h.anchor k)).mpr b) ((h.adj (h.anchor m)).mpr n)
  let Z := noneOn F U
  let S := singles F U c l
  let D := Z \ (traceOn F x Z ∪ traceOn F y Z)
  let P := S \ traceOn F y S
  have p : D ∪ P ⊆ noneOn F V := by
    intro w hw
    refine mem_filter.mpr ⟨mem_univ _,(zero_iff _ _ _).mpr ?_⟩
    intro r hr
    simp only [V,mem_insert,mem_singleton] at hr
    rcases mem_union.mp hw with f|f
    · obtain ⟨q,o⟩ := mem_sdiff.mp f
      have z := (zero_iff _ _ _).mp (mem_filter.mp q).2
      rcases hr with rfl|rfl|rfl|rfl|rfl
      · exact z _ (h.mem j)
      · exact fun v => o (mem_union_right _ (mem_trace.mpr ⟨v.symm,q⟩))
      · exact fun v => o (mem_union_left _ (mem_trace.mpr ⟨v.symm,q⟩))
      · exact z _ (h.mem k)
      exact z _ (h.mem m)
    obtain ⟨q,o⟩ := mem_sdiff.mp f
    rcases hr with rfl|rfl|rfl|rfl|rfl
    · exact fun v => sj ((h.only q).mp v)
    · exact fun v => o (mem_trace.mpr ⟨v.symm,q⟩)
    · exact common_free h.tf (mem_single.mp q).1.symm ((h.adj hx).mpr g).symm
    · exact fun v => sk ((h.only q).mp v)
    exact fun v => sm ((h.only q).mp v)
  have r := (card_le_card p).trans (h.best V t).1
  have d : Disjoint D P := (sz F U c l).symm.mono sdiff_subset sdiff_subset
  rw [card_union_of_disjoint d] at r
  have f : P.card + hits F y S = S.card := card_split inter_subset_right
  have z : Z.card ≤ D.card + hits F x Z + hits F y Z := cardinal_gaps _ _ _ _
  change D.card + P.card ≤ Z.card at r
  change S.card ≤ hits F x Z + hits F y S + hits F y Z
  omega

lemma omit_anchor (h : Rim F U c) (i : Fin 5) {g : Fin 23 → ℕ} {a : ℕ}
    (zero : g (c i) = 0) (bound : ∀ x ∈ twins F c i, g x ≤ a) :
    (∑ x ∈ twins F c i, g x) ≤ (twinCount F c i - 1) * a := by
  have t := h.anchor i
  rw [← add_sum_erase _ _ t,zero,zero_add]
  have k : (twins F c i).erase (c i) ⊆ twins F c i := erase_subset _ _
  have b := cap_sum (f := g) (fun _ hx => bound _ (k hx))
  rwa [card_erase_of_mem t] at b

lemma Rim.detour_all (h : Rim F U c)
    (side : (l = j+1 ∧ i = j+2) ∨ (l = j-1 ∧ i = j-2))
    (hy : y ∈ singles F U c j) (hx : x ∈ twins F c i)
    (e : F.Adj y x) (dx : F.degree x = 8) (dy : F.degree y = 8) :
    singleCount F U c l ≤ hits F x (noneOn F U) +
      hits F y (singles F U c l) + hits F y (noneOn F U) := by
  obtain ⟨a,b,t,z,g,p,q,r,v,w⟩ := apart5 j
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.detour (k := j-2) (m := j-1) hy hx e dx dy
      (Or.inl (by simp only [turn j])) (Or.inr (by simp only [turn j]))
      (Or.inr (by simp only [turn j])) (Or.inr (by simp only [turn j])) a q.symm p.symm
  exact h.detour (k := j+2) (m := j+1) hy hx e dx dy
    (Or.inr (by simp only [turn j])) (Or.inl (by simp only [turn j]))
    (Or.inl (by simp only [turn j])) (Or.inl (by simp only [turn j])) t r p

abbrev highTerm (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (S T Z : Finset (Fin 23)) :=
  if F.degree x = 8 then hits F x S * (T.card - hits F x Z) else 0

lemma Rim.high_bound (h : Rim F U c)
    (side : (l = j+1 ∧ i = j+2) ∨ (l = j-1 ∧ i = j-2)) :
    (∑ x ∈ twins F c i, highTerm F x (singles F U c j) (singles F U c l) (noneOn F U)) ≤
      (twinCount F c i - 1) * (singleCount F U c l * loss F (singles F U c j) +
        mass F (singles F U c j) (singles F U c l) + mass F (singles F U c j) (noneOn F U)) := by
  apply omit_anchor h i
  · have ne : i ≠ j := by
      obtain ⟨_,b,_,t,_⟩ := apart5 j
      rcases side with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact b.symm
      exact t.symm
    rw [highTerm,h.single_at,if_neg ne,zero_mul,ite_self]
  intro x hx
  rw [highTerm]
  split
  next dx =>
    let S := singles F U c j
    let T := singles F U c l
    let Z := noneOn F U
    let cost := fun y => T.card * (8 - F.degree y) + hits F y T + hits F y Z
    have d : (∑ y ∈ S, cost y) = T.card * loss F S + mass F S T + mass F S Z := by
      unfold cost
      rw [sum_add_distrib,sum_add_distrib,← mul_sum]
    have b : ∀ y ∈ traceOn F x S, T.card - hits F x Z ≤ cost y := by
      intro y hy
      obtain ⟨e,q⟩ := mem_trace.mp hy
      unfold cost
      by_cases dy : F.degree y = 8
      · have p : T.card ≤ hits F x Z + hits F y T + hits F y Z :=
          h.detour_all side q hx e.symm dx dy
        omega
      have := h.top y
      have a : T.card * 1 ≤ T.card * (8 - F.degree y) := Nat.mul_le_mul_left _ (by omega)
      omega
    exact (floor_sum b).trans ((sum_sub_le inter_subset_right).trans d.le)
  next => exact Nat.zero_le _

lemma Rim.off (h : Rim F U c) (i : Fin 5) {y : Fin 23}
    (hy : y ∈ (twins F c (i+2) ∪ twins F c (i-2)) ∪
      (singles F U c (i-1) ∪ singles F U c (i+1))) (hx : x ∈ twins F c i) :
    ¬ F.Adj x y := by
  intro e
  rcases mem_union.mp hy with p|p
  · rcases mem_union.mp p with q|q
    · have a := h.dd_edge hx q e
      exact (show ∀ j : Fin 5, ¬(j+2 = j-1 ∨ j+2 = j+1) by decide) i a
    · have := h.dd_edge hx q e
      exact (show ∀ j : Fin 5, ¬(j-2 = j-1 ∨ j-2 = j+1) by decide) i this
  rcases mem_union.mp p with q|q
  · exact (show ∀ j : Fin 5, ¬(j-1 = j ∨ j-1 = j+2 ∨ j-1 = j-2) by decide) i (h.ds_edge hx q e)
  exact (show ∀ j : Fin 5, ¬(j+1 = j ∨ j+1 = j+2 ∨ j+1 = j-2) by decide) i (h.ds_edge hx q e)

lemma Rim.off_bound (h : Rim F U c) (i : Fin 5) (z : Fin 23) :
    twinCount F c i + hits F z (twins F c (i+2)) + hits F z (twins F c (i-2)) +
      hits F z (singles F U c (i-1)) + hits F z (singles F U c (i+1)) ≤ 8 := by
  let D := twins F c (i+2) ∪ twins F c (i-2)
  let W := singles F U c (i-1) ∪ singles F U c (i+1)
  have f : indep F (twins F c i ∪ traceOn F z (D ∪ W)) :=
    join_free (h.dfree c i) (trace_ind h.tf _ _) fun _ hx _ hy => h.off i (mem_trace.mp hy).2 hx
  obtain ⟨_,b,_,t,_,e,_,_,n,_⟩ := apart5 i
  have d : Disjoint (twins F c i) (D ∪ W) := by
    unfold D W
    rw [disjoint_union_right,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨h.dd b,h.dd t⟩,h.ds _ _,h.ds _ _⟩
  have g : Disjoint D W := by
    unfold D W
    simp only [disjoint_union_left,disjoint_union_right]
    exact ⟨⟨h.ds _ _,h.ds _ _⟩,h.ds _ _,h.ds _ _⟩
  have a := h.width _ f
  rw [card_union_of_disjoint (d.mono_right inter_subset_right)] at a
  change twinCount F c i + hits F z (D ∪ W) ≤ 8 at a
  rw [hit_join F z g] at a
  unfold D W at a
  rw [hit_join F z (h.dd n),hit_join F z (h.ss e.symm)] at a
  omega

lemma Rim.off_total (h : Rim F U c) (i : Fin 5) (S : Finset (Fin 23)) :
    S.card * twinCount F c i + mass F S (twins F c (i+2)) + mass F S (twins F c (i-2)) +
      mass F S (singles F U c (i-1)) + mass F S (singles F U c (i+1)) ≤ S.card * 8 := by
  unfold mass
  rw [← trace_sum (S := S) (h := fun _ => twinCount F c i) (fun _ _ => rfl),
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  exact cap_sum fun _ _ => h.off_bound _ _

lemma Base.fee (h : Base F U) (S : Finset (Fin 23)) :
    (∑ x ∈ S, F.degree x) + loss F S = S.card * 8 := by
  rw [loss,← sum_add_distrib]
  exact trace_sum fun x _ => Nat.add_sub_of_le (h.top x)

lemma Rim.budget (h : Rim F U c) (S : Finset (Fin 23)) :
    (∑ i, mass F (twins F c i) S) + (∑ i, mass F (singles F U c i) S) +
      mass F (noneOn F U) S + loss F S = S.card * 8 := by
  have e := h.decomposition (fun y => hits F y S)
  change mass F univ S = _ at e
  rw [sym_mass] at e
  rw [← h.fee S,← e]
  simp [mass,hits]

lemma Rim.product (h : Rim F U c) (i j l : Fin 5) (n : j ≠ l) :
    (∑ x ∈ twins F c i, hits F x (singles F U c j) * hits F x (singles F U c l)) ≤
      (twinCount F c i - 1) *
        (singleCount F U c j * singleCount F U c l - mass F (singles F U c j) (singles F U c l)) := by
  apply omit_anchor h i
  · rw [h.single_at,h.single_at]
    by_cases q : i = j
    · rw [if_neg (show i ≠ l from q.symm ▸ n),mul_zero]
    rw [if_neg q,zero_mul]
  intro x _
  exact Nat.le_sub_of_add_le (h.product_bound _ _ _)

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

lemma Base.min_cost (w : Base F H) (s : Sᶜ = T) :
    40 ≤ mass F S S + mass F T T := by
  have q := whole_graph F S
  have u := w.cut S
  rw [s] at q u
  omega

lemma change_sides (e : Aᶜ = B) (s : U ⊆ A) (t : I ⊆ B) :
    ((A \ U) ∪ I)ᶜ = (B \ I) ∪ U := by
  subst B
  ext i
  have a : i ∈ U → i ∈ A := fun u => s u
  have b : i ∈ I → i ∉ A := fun u => mem_compl.mp (t u)
  simp only [mem_compl,mem_union,mem_sdiff]
  tauto

lemma Base.exchange (w : Base F H) (s : U ⊆ A) (t : I ⊆ B) (e : Aᶜ = B)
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

abbrev saved (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S : Finset (Fin 23)) (x : Fin 23) :=
  2 * hits F x S - F.degree x

lemma gain_sum (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (T A : Finset (Fin 23)) :
    ∃ V ⊆ T, (∑ x ∈ T, saved F A x) + (∑ x ∈ V, F.degree x) = 2 * mass F V A := by
  let V := T.filter fun x => F.degree x ≤ 2 * hits F x A
  have b : V ⊆ T := filter_subset _ _
  have g : (∑ x ∈ T \ V, saved F A x) = 0 := by
    apply sum_eq_zero
    intro x hx
    obtain ⟨t,n⟩ := mem_sdiff.mp hx
    have d : ¬ F.degree x ≤ 2 * hits F x A := fun e => n (mem_filter.mpr ⟨t,e⟩)
    unfold saved
    omega
  refine ⟨V,b,?_⟩
  rw [← sum_sdiff b (f := saved F A),g,zero_add,← sum_add_distrib,mass,mul_sum]
  exact sum_congr rfl fun _ hx => Nat.sub_add_cancel (mem_filter.mp hx).2

lemma Base.save (h : Base F U) (e : Aᶜ = B) (s : X ⊆ A) (t : Y ⊆ B)
    (g : indep F (X ∪ Y)) :
    40 + 2 * ((∑ x ∈ X, saved F A x) + (∑ x ∈ Y, saved F B x)) ≤ mass F A A + mass F B B := by
  obtain ⟨I,p,u⟩ := gain_sum F X A
  obtain ⟨J,q,v⟩ := gain_sum F Y B
  have a := h.exchange (p.trans s) (q.trans t) e
    (free_part g (p.trans subset_union_left)) (free_part g (q.trans subset_union_right))
  omega

lemma Base.save_left (h : Base F U) (e : Aᶜ = B) (s : X ⊆ A) (g : indep F X) :
    40 + 2 * (∑ x ∈ X, saved F A x) ≤ mass F A A + mass F B B := by
  simpa only [sum_empty,add_zero] using h.save e s (empty_subset B) (by rwa [union_empty])

/- Put the three double classes centered at j, j+2, j-2 on the
   first side and the other two on the second side. Single classes
   receive the opposite colors. -/
abbrev threeOf (f : Fin 5 → Finset (Fin 23)) (j : Fin 5) :=
  f j ∪ (f (j+2) ∪ f (j-2))

abbrev twoOf (f : Fin 5 → Finset (Fin 23)) (j : Fin 5) :=
  f (j-1) ∪ f (j+1)

abbrev leaves (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23)) :=
  onceOn F U ∪ noneOn F U

abbrev bright (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (j : Fin 5) (Z : Finset (Fin 23)) :=
  twoOf (singles F U c) j ∪ Z

lemma color_split (f : Fin 5 → Finset (Fin 23)) (j : Fin 5) :
    threeOf f j ∪ twoOf f j = univ.biUnion f := by
  ext x
  rw [mem_biUnion]
  constructor
  · intro p
    simp only [threeOf,twoOf,mem_union] at p
    rcases p with (p|p|p)|(p|p) <;> exact ⟨_,mem_univ _,p⟩
  rintro ⟨i,_,p⟩
  simp only [threeOf,twoOf,mem_union]
  rcases apart j i with rfl|e|e|e|e
  · exact Or.inl (Or.inl p)
  · exact Or.inr (Or.inr (e ▸ p))
  · exact Or.inl (Or.inr (Or.inl (e ▸ p)))
  · exact Or.inl (Or.inr (Or.inr (e ▸ p)))
  exact Or.inr (Or.inl (e ▸ p))

lemma color_dis {f : Fin 5 → Finset (Fin 23)}
    (d : ∀ {i j}, i ≠ j → Disjoint (f i) (f j)) (j : Fin 5) :
    Disjoint (threeOf f j) (twoOf f j) := by
  obtain ⟨a,_,t,_,e,_,k,l,_,n⟩ := apart5 j
  simp only [threeOf,twoOf,disjoint_union_left,disjoint_union_right]
  exact ⟨⟨d t,d l,d n.symm⟩,d a,d e.symm,d k.symm⟩

lemma color_sum {f : Fin 5 → Finset (Fin 23)}
    (d : ∀ {i j}, i ≠ j → Disjoint (f i) (f j))
    (j : Fin 5) (g v : Fin 23 → ℕ) :
    (∑ i, ∑ x ∈ f i, if i = j-1 ∨ i = j+1 then v x else g x) =
      (∑ x ∈ threeOf f j, g x) + (∑ x ∈ twoOf f j, v x) := by
  obtain ⟨a,b,t,z,e,p,k,l,m,n⟩ := apart5 j
  rw [ring5 _ j,threeOf,twoOf,sum_union (disjoint_union_right.mpr ⟨d b,d z⟩),
    sum_union (d m),sum_union (d p.symm)]
  simp only [a,t,l,e.symm,n.symm,k.symm,or_self,if_true,if_false,true_or,or_true]
  omega

lemma Rim.doublesAll (h : Rim F U c) (j : Fin 5) :
    threeOf (twins F c) j ∪ twoOf (twins F c) j = doubles F U := by
  rw [color_split]
  ext x
  rw [mem_biUnion,doubles,mem_filter]
  exact ⟨by rintro ⟨i,_,p⟩; exact ⟨mem_univ _,h.hit p⟩,
    fun p => (h.positionTwo p.2).imp fun _ q => ⟨mem_univ _,q⟩⟩

lemma Rim.brightSub (_h : Rim F U c) (j : Fin 5) (s : Z ⊆ noneOn F U) :
    bright F U c j Z ⊆ leaves F U := by
  intro x hx
  rcases mem_union.mp hx with a|a
  · rcases mem_union.mp a with e|e
    · exact mem_union_left _ (mem_trace.mp e).2
    exact mem_union_left _ (mem_trace.mp e).2
  exact mem_union_right _ (s a)

lemma Base.separation (h : Base F U) : (doubles F U)ᶜ = leaves F U := by
  ext x
  have := h.cy.2.2 x
  simp only [mem_compl,doubles,leaves,mem_union,onceOn,noneOn,mem_filter,mem_univ,true_and]
  omega

lemma complements (f : A ∪ B = D) (d : Disjoint A B) (e : Dᶜ = E) (s : S ⊆ E) :
    (A ∪ S)ᶜ = B ∪ (E \ S) := by
  subst E
  subst D
  ext x
  have a : x ∈ S → x ∉ A ∪ B := fun p => mem_compl.mp (s p)
  have b : x ∈ A → x ∉ B := fun p => disjoint_left.mp d p
  simp only [mem_union,mem_compl,mem_sdiff] at *
  tauto

lemma Rim.darkMass (h : Rim F U c) (j : Fin 5) :
    mass F (twoOf (twins F c) j) (twoOf (twins F c) j) = 0 := by
  obtain ⟨_,_,_,_,_,p,_⟩ := apart5 j
  have g : mass F (twins F c (j-1)) (twins F c (j+1)) = 0 := by
    apply no_mass
    intro x hx y hy e
    exact (show ∀ i : Fin 5, ¬(i+1 = i-1-1 ∨ i+1 = i-1+1) by decide) j (h.dd_edge hx hy e)
  rw [twoOf,edge_split F (h.dd p.symm),g,mass_zero F (h.dfree _ _),mass_zero F (h.dfree _ _)]

lemma Rim.brightMass (h : Rim F U c) (j : Fin 5) :
    mass F (threeOf (twins F c) j) (threeOf (twins F c) j) =
      2 * mass F (twins F c (j+2)) (twins F c (j-2)) := by
  obtain ⟨_,b,_,z,_,_,_,_,m,_⟩ := apart5 j
  have g : mass F (twins F c j) (twins F c (j+2) ∪ twins F c (j-2)) = 0 := by
    apply no_mass
    intro x hx y hy e
    rcases mem_union.mp hy with p|p
    · exact (show ∀ i : Fin 5, ¬(i+2 = i-1 ∨ i+2 = i+1) by decide) j (h.dd_edge hx p e)
    exact (show ∀ i : Fin 5, ¬(i-2 = i-1 ∨ i-2 = i+1) by decide) j (h.dd_edge hx p e)
  rw [threeOf,edge_split F (disjoint_union_right.mpr ⟨h.dd b,h.dd z⟩),g,edge_split F (h.dd m)]
  simp only [mass_zero F (h.dfree c _),zero_add,add_zero,mul_zero]

abbrev here (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U S : Finset (Fin 23))
    (j i : Fin 5) (x : Fin 23) :=
  if i = j-1 ∨ i = j+1 then hits F x (leaves F U \ S) else hits F x S

abbrev sideOne (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (j : Fin 5) (S : Finset (Fin 23)) := threeOf (twins F c) j ∪ S

abbrev sideTwo (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (j : Fin 5) (S : Finset (Fin 23)) :=
  twoOf (twins F c) j ∪ (leaves F U \ S)

lemma Rim.complement (h : Rim F U c) (j : Fin 5) (s : S ⊆ leaves F U) :
    (sideOne F c j S)ᶜ = sideTwo F U c j S :=
  complements (h.doublesAll j) (color_dis (fun n => h.dd n) _) h.separation s

lemma Base.apartSets (h : Base F U) (s : D ⊆ doubles F U) (t : S ⊆ leaves F U) :
    Disjoint D S := by
  have p := t.trans h.separation.ge
  exact (column_side p).mono_left s

lemma Rim.lightPart (h : Rim F U c) (j : Fin 5) :
    threeOf (twins F c) j ⊆ doubles F U := by
  rw [← h.doublesAll j];exact subset_union_left

lemma Rim.darkPart (h : Rim F U c) (j : Fin 5) :
    twoOf (twins F c) j ⊆ doubles F U := by
  rw [← h.doublesAll j];exact subset_union_right

lemma Rim.cost (h : Rim F U c) (j : Fin 5) (s : S ⊆ leaves F U) :
    mass F (sideOne F c j S) (sideOne F c j S) +
      mass F (sideTwo F U c j S) (sideTwo F U c j S) =
    2 * mass F (twins F c (j+2)) (twins F c (j-2)) +
      mass F S S + mass F (leaves F U \ S) (leaves F U \ S) +
      2 * (∑ i, ∑ x ∈ twins F c i, here F U S j i x) := by
  unfold sideOne sideTwo here
  rw [edge_split F (h.apartSets (h.lightPart j) s),
    edge_split F (h.apartSets (h.darkPart j) sdiff_subset),h.darkMass,h.brightMass,
    color_sum (f := twins F c) (fun n => h.dd n) j (fun x => hits F x S)
      (fun x => hits F x (leaves F U \ S))]
  unfold mass
  omega

abbrev saving (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S A : Finset (Fin 23))
    (x : Fin 23) := 2 * (hits F x S + hits F x A) - F.degree x

lemma Rim.savings (h : Rim F U c) (j : Fin 5) (s : S ⊆ leaves F U)
    (side : i = j+2 ∧ l = j-2 ∨ i = j-2 ∧ l = j+2) :
    40 + 2 * (∑ x ∈ twins F c i, saving F S (twins F c l) x) ≤
    2 * mass F (twins F c (j+2)) (twins F c (j-2)) +
      mass F S S + mass F (leaves F U \ S) (leaves F U \ S) +
      2 * (∑ k, ∑ x ∈ twins F c k, here F U S j k x) := by
  have t : twins F c i ⊆ sideOne F c j S := by
    refine Subset.trans ?_ subset_union_left
    refine Subset.trans ?_ subset_union_right
    rcases side with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact subset_union_left
    exact subset_union_right
  have u := h.save_left (h.complement j s) t (h.dfree _ _)
  rw [h.cost j s] at u
  suffices v : (∑ x ∈ twins F c i, saving F S (twins F c l) x) =
      ∑ x ∈ twins F c i, saved F (sideOne F c j S) x by rwa [v]
  apply sum_congr rfl
  intro x hx
  obtain ⟨a,b,t,z,_,_,_,_,m,_⟩ := apart5 j
  have e : hits F x (twins F c j) = 0 := by
    rcases side with ⟨rfl,_⟩|⟨rfl,_⟩
    · apply h.dzero hx <;> simp only [turn j] <;> assumption
    apply h.dzero hx <;> simp only [turn j] <;> assumption
  have q := indep_hits F (h.dfree _ _) hx
  unfold saved sideOne saving
  rw [hit_join F x (h.apartSets (h.lightPart j) s),threeOf,
    hit_join F x (disjoint_union_right.mpr ⟨h.dd b,h.dd z⟩),hit_join F x (h.dd m),e]
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

lemma gaps_sum (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S T : Finset (Fin 23)) :
    (∑ x ∈ S, missing F x T) + mass F S T = S.card * T.card := by
  rw [mass,← sum_add_distrib]
  exact trace_sum (fun x _ => missing_sum F x _)

lemma gaps_equal (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S T : Finset (Fin 23)) :
    (∑ x ∈ S, missing F x T) = ∑ x ∈ T, missing F x S := by
  have a := gaps_sum F S T
  have b := gaps_sum F T S
  rw [sym_mass, Nat.mul_comm] at b
  omega

lemma Rim.singlesAll (h : Rim F U c) (j : Fin 5) :
    threeOf (singles F U c) j ∪ twoOf (singles F U c) j = onceOn F U := by
  rw [color_split]
  ext x
  rw [mem_biUnion,onceOn,mem_filter]
  exact ⟨by rintro ⟨i,_,p⟩; exact ⟨mem_univ _,(mem_single.mp p).2⟩,
    fun p => (h.positionOne p.2).imp fun _ q => ⟨mem_univ _,q⟩⟩

abbrev edges (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (i j : Fin 5) := mass F (singles F U c i) (singles F U c j)

abbrev likeColor {R : Type*} [Add R] (f : Fin 5 → Fin 5 → R) (j : Fin 5) :=
  f (j-1) (j+1) + f j (j+2) + f j (j-2) + f (j+2) (j-2)

lemma Rim.sameColors (h : Rim F U c) (j : Fin 5) :
    mass F (twoOf (singles F U c) j) (twoOf (singles F U c) j) +
      mass F (threeOf (singles F U c) j) (threeOf (singles F U c) j) =
    2 * likeColor (edges F U c) j := by
  obtain ⟨_,b,_,z,_,p,_,_,m,_⟩ := apart5 j
  rw [twoOf,threeOf,edge_split F (h.ss p.symm),
    edge_split F (disjoint_union_right.mpr ⟨h.ss b,h.ss z⟩),edge_split F (h.ss m),
    mass_join' F _ (h.ss m)]
  simp only [likeColor,edges,mass_zero F (h.sfree c _)]
  omega

lemma Rim.sum_hits (h : Rim F U c) (x : Fin 23) :
    hits F x (onceOn F U) = ∑ j, hits F x (singles F U c j) := by
  rw [← h.singlesAll 0,hit_join F x (color_dis (fun n => h.ss n) _)]
  obtain ⟨_,b,_,z,_,p,_,_,m,_⟩ := apart5 0
  rw [twoOf,threeOf,hit_join F x (h.ss p.symm),hit_join F x (disjoint_union_right.mpr ⟨h.ss b,h.ss z⟩),
    hit_join F x (h.ss m),ring5 _ 0]
  omega

/- When there are at most two uncovered vertices, use two
   singleton slots, one of which may be empty. -/
structure Marked (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U : Finset (Fin 23)) (c : Fin 5 → Fin 23) (P Q : Finset (Fin 23)) : Prop
    extends Rim F U c where
  coverZ : P ∪ Q = noneOn F U
  dis : Disjoint P Q
  pCard : P.card ≤ 1
  qCard : Q.card ≤ 1

def lift5 (j : Fin 5) : Fin 7 := ⟨j.val,by omega⟩

def seven {α : Type} (f : Fin 5 → α) (a b : α) (j : Fin 7) :=
  if t : j.val < 5 then f ⟨j.val,t⟩ else if j = 5 then a else b

lemma seven_at {α : Type} (f : Fin 5 → α) (x y : α) (j : Fin 5) :
    seven f x y (lift5 j) = f j := dif_pos j.isLt

lemma cases7 (j : Fin 7) : (∃ i, j = lift5 i) ∨ j = 5 ∨ j = 6 := by revert j; decide

lemma lift_ne (i : Fin 5) : lift5 i ≠ 5 ∧ lift5 i ≠ 6 := by revert i; decide

lemma lift_inj {i j : Fin 5} (a : lift5 i = lift5 j) : i = j :=
  Fin.ext (congrArg (fun k : Fin 7 => k.val) a)

lemma sum7 {G : Type*} [AddCommMonoid G] (f : Fin 7 → G) :
    (∑ j, f j) = (∑ i, f (lift5 i)) + f 5 + f 6 := by
  rw [sum5,show (univ : Finset (Fin 7)) = {0,1,2,3,4,5,6} by decide]
  simp [lift5,add_assoc]

abbrev box (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (P Q : Finset (Fin 23)) := seven (singles F U c) P Q

abbrev sizes (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (P Q : Finset (Fin 23)) (j : Fin 7) :=
  (box F U c P Q j).card

def width (B : Fin 7 → ℕ) (i : Fin 5) :=
  1 + (B 5 + B 6) + B (lift5 (i+2)) + B (lift5 (i-2))

lemma Marked.pSub (h : Marked F U c P Q) : P ⊆ noneOn F U := by
  rw [← h.coverZ]; exact subset_union_left

lemma Marked.qSub (h : Marked F U c P Q) : Q ⊆ noneOn F U := by
  rw [← h.coverZ]; exact subset_union_right

lemma Marked.sizeZ (h : Marked F U c P Q) : P.card + Q.card = (noneOn F U).card :=
  (card_union_of_disjoint h.dis).symm.trans (congrArg card h.coverZ)

lemma Marked.width_eq (h : Marked F U c P Q) (i : Fin 5) :
    width (sizes F U c P Q) i = twinCount F c i := by
  rw [width,sizes,sizes,sizes,sizes,box,seven_at,seven_at,h.count,← h.sizeZ]
  rfl

lemma Marked.within (h : Marked F U c P Q) {j : Fin 7} (p : j = 5 ∨ j = 6) :
    box F U c P Q j ⊆ noneOn F U ∧ (box F U c P Q j).card ≤ 1 := by
  rcases p with rfl|rfl
  · exact ⟨h.pSub,h.pCard⟩
  exact ⟨h.qSub,h.qCard⟩

lemma tiny_free (F : SimpleGraph (Fin 23)) (p : P.card ≤ 1) : indep F P := by
  intro x hx y hy d
  exact d.ne (card_le_one.mp p x hx y hy)

lemma Marked.free (h : Marked F U c P Q) (j : Fin 7) : indep F (box F U c P Q j) := by
  rcases cases7 j with ⟨i,rfl⟩|p
  · rw [box,seven_at]
    exact h.sfree _ _
  exact tiny_free F (h.within p).2

lemma Marked.sumBox (h : Marked F U c P Q) {G : Type*} [AddCommMonoid G] (f : Fin 23 → G) :
    (∑ x ∈ leaves F U, f x) = ∑ j, ∑ x ∈ box F U c P Q j, f x := by
  have d : Disjoint (onceOn F U) (noneOn F U) := by
    refine disjoint_left.mpr fun x a b => ?_
    have := (mem_filter.mp a).2
    have := (mem_filter.mp b).2
    omega
  rw [leaves,sum_union d,← h.coverZ,sum_union h.dis,h.sumS,sum7,← add_assoc]
  simp only [box,seven_at]
  rfl

lemma Marked.massBox (h : Marked F U c P Q) (S : Finset (Fin 23)) :
    mass F S (leaves F U) = ∑ j, mass F S (box F U c P Q j) := by
  simp only [sym_mass F S]
  exact h.sumBox _

lemma Marked.degreeBox (h : Marked F U c P Q) (S : Finset (Fin 23)) :
    (∑ i, mass F (twins F c i) S) + (∑ j, mass F (box F U c P Q j) S) +
      loss F S = S.card * 8 := by
  have a := total_degree F S (doubles F U)
  rw [h.separation,sym_mass F S (doubles F U),h.massBox] at a
  rw [← h.fee,← a]
  simp only [sym_mass F S]
  rw [← h.sumD (fun x => hits F x S)]

lemma Marked.feeTotal (h : Marked F U c P Q) :
    176 + (∑ i, loss F (twins F c i)) ≤
      8 * (17 + (noneOn F U).card) + (∑ i, ∑ x ∈ twins F c i, hits F x (leaves F U)) +
      ∑ j, ∑ k, mass F (box F U c P Q j) (box F U c P Q k) := by
  have a := F.sum_degrees_eq_twice_card_edges
  rw [← sum_add_sum_compl (doubles F U),h.separation] at a
  have d := h.fee (doubles F U)
  have g : (doubles F U).card = 17 + (noneOn F U).card := by
    have v := h.sumD (fun _ => (1 : ℕ))
    simp only [sum_const,smul_eq_mul,mul_one] at v
    exact v.trans h.widthD
  have b := total_degree F (leaves F U) (doubles F U)
  rw [h.separation,sym_mass F (leaves F U) (doubles F U)] at b
  have m : (∑ j, ∑ k, mass F (box F U c P Q j) (box F U c P Q k)) =
      mass F (leaves F U) (leaves F U) := by
    unfold mass
    rw [h.sumBox]
    exact sum_congr rfl fun j _ => (h.massBox _).symm
  have e : (∑ i, loss F (twins F c i)) = loss F (doubles F U) := (h.sumD _).symm
  rw [m,e,← h.sumD (fun x => hits F x (leaves F U))]
  change 176 + _ ≤ _ + mass F (doubles F U) (leaves F U) + _
  have := h.size
  omega

lemma Marked.anchor_empty (h : Marked F U c P Q) (i : Fin 5) {j : Fin 7} (d : j ≠ lift5 i) :
    hits F (c i) (box F U c P Q j) = 0 := by
  rcases cases7 j with ⟨k,rfl⟩|t
  · rw [box,seven_at,h.single_at,if_neg (fun p => d (congrArg lift5 p.symm))]
  exact Nat.eq_zero_of_le_zero ((hit_mono F (h.within t).1).trans_eq (h.zero_at i))

lemma Marked.product7 (h : Marked F U c P Q) (i : Fin 5) (j k : Fin 7) (n : j ≠ k) :
    (∑ x ∈ twins F c i, hits F x (box F U c P Q j) * hits F x (box F U c P Q k)) ≤
      (twinCount F c i - 1) * (sizes F U c P Q j * sizes F U c P Q k -
        mass F (box F U c P Q j) (box F U c P Q k)) := by
  apply omit_anchor h.toRim i
  · by_cases p : j = lift5 i
    · rw [h.anchor_empty i (show k ≠ lift5 i from p ▸ n.symm),mul_zero]
    rw [h.anchor_empty i p,zero_mul]
  intro x _
  exact Nat.le_sub_of_add_le (h.product_bound _ _ _)

/- Each edge between two classes has two disjoint sets of
   neighbors in a third group. Weight the endpoints by the
   number of incident edges after discarding the two anchors. -/
lemma sum_indicators (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (x : Fin 23)
    (S : Finset (Fin 23)) : hits F x S = ∑ y ∈ S, if F.Adj x y then 1 else 0 := by
  simp only [hits,inter_comm (F.neighborFinset _),← filter_mem_eq_inter,card_filter,
    mem_neighborFinset]

lemma Base.edgeWeights (h : Base F U) (A B T : Finset (Fin 23)) :
    (∑ x ∈ A, hits F x T * hits F x B) + (∑ y ∈ B, hits F y T * hits F y A) ≤
      T.card * mass F A B := by
  simp only [mass,sum_indicators F _ A,sum_indicators F _ B,mul_sum]
  rw [sum_comm (s := B),← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  simp only [adj_comm F y x]
  split
  · rename_i e
    simpa only [mul_one] using no_meet h.tf e T
  simp

lemma remove_hit (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (hv : v ∈ B) (e : F.Adj x v) :
    hits F x (B.erase v) + 1 = hits F x B := by
  have t := hits_insert F (notMem_erase v B) x
  rwa [insert_erase hv,if_pos e,eq_comm] at t

lemma trim_side (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (hu : u ∈ A) (hv : v ∈ B) (p : ∀ x ∈ A, F.Adj x v) (q : hits F u T = 0) :
    (∑ x ∈ A, hits F x T * (B.card-1-missing F x B)) =
      ∑ x ∈ A.erase u, hits F x T * hits F x (B.erase v) := by
  rw [← add_sum_erase _ _ hu,q,zero_mul,zero_add]
  apply sum_congr rfl
  intro x hx
  have a := remove_hit F hv (p _ (mem_erase.mp hx).2)
  have := missing_sum F x B
  rw [show B.card-1-missing F x B = hits F x (B.erase v) by omega]

lemma trim_missing (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (hu : u ∈ A) (hv : v ∈ B) (p : ∀ x ∈ A, F.Adj x v) (q : ∀ y ∈ B, F.Adj u y) :
    mass F (A.erase u) (B.erase v) + (∑ x ∈ A, missing F x B) = (A.card-1)*(B.card-1) := by
  have g : missing F u B = 0 := by rw [missing,full_hits.mpr q,Nat.sub_self]
  rw [← add_sum_erase _ (fun x => missing F x B) hu,g,zero_add,mass,← sum_add_distrib,
    ← card_erase_of_mem hu]
  apply trace_sum
  intro x hx
  have := remove_hit F hv (p _ (mem_erase.mp hx).2)
  have := missing_sum F x B
  omega

lemma Base.trim (h : Base F U)
    (hu : u ∈ A) (hv : v ∈ B) (p : ∀ x ∈ A, F.Adj x v) (q : ∀ y ∈ B, F.Adj u y)
    (tu : hits F u T = 0) (tv : hits F v T = 0) :
    (∑ x ∈ A, hits F x T * (B.card-1-missing F x B)) +
      (∑ y ∈ B, hits F y T * (A.card-1-missing F y A)) +
      T.card * (∑ x ∈ A, missing F x B) ≤ T.card * ((A.card-1)*(B.card-1)) := by
  rw [trim_side F hu hv p tu,trim_side F hv hu (fun y hy => (q y hy).symm) tv,
    ← trim_missing F hu hv p q,Nat.mul_add]
  exact Nat.add_le_add_right (h.edgeWeights _ _ _) _

lemma Marked.coverSlot (h : Marked F U c P Q) (i : Fin 5) {j : Fin 7} (p : j = 5 ∨ j = 6) :
    (box F U c P Q j).card ≤ mass F (twins F c (i-1)) (box F U c P Q j) +
      mass F (twins F c (i+1)) (box F U c P Q j) +
      mass F (box F U c P Q j) (singles F U c i) := by
  rw [sym_mass F (twins F c (i-1)),sym_mass F (twins F c (i+1))]
  apply hit_cover
  intro x hx
  have a : hits F x U = 0 := (mem_filter.mp ((h.within p).1 hx)).2
  have n : x ≠ c i := fun e => by rw [e,(h.cy.2.1 _ (h.mem i)).2] at a; omega
  obtain ⟨y,d,g⟩ := h.sat x (c i) n ((zero_iff _ _ _).mp a _ (h.mem _))
  have b := (F.mem_neighborFinset _ _).mpr g
  rw [h.neighbors,mem_union,mem_union,or_assoc] at b
  exact ⟨_,d,b⟩

abbrev slotTotal (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (P Q : Finset (Fin 23)) (i : Fin 5) (j : Fin 7) :=
  mass F (twins F c i) (box F U c P Q j)

lemma Marked.slot_le (h : Marked F U c P Q) (i : Fin 5) {j : Fin 7} (p : j = 5 ∨ j = 6) :
    slotTotal F U c P Q i j ≤ twinCount F c i - 1 := by
  rw [← mul_one (twinCount F c i - 1)]
  refine omit_anchor h.toRim i ?_ (fun _ _ => (hits_le _ _ _).trans (h.within p).2)
  exact h.anchor_empty _ (by rcases p with rfl|rfl; exact (lift_ne i).1.symm; exact (lift_ne i).2.symm)

lemma Marked.slot_one (h : Marked F U c P Q) {j : Fin 7} (p : j = 5 ∨ j = 6)
    (hx : x ∈ twins F c i) (n : x ≠ c i)
    (full : twinCount F c i - 1 ≤ slotTotal F U c P Q i j) :
    hits F x (box F U c P Q j) = 1 := by
  have z : j ≠ lift5 i := by
    rcases p with rfl|rfl
    · exact (lift_ne i).1.symm
    exact (lift_ne i).2.symm
  rw [slotTotal,mass,← add_sum_erase _ _ (h.anchor i),h.anchor_empty _ z,zero_add] at full
  refine eq_at_bound (S := (twins F c i).erase (c i)) (f := fun x => hits F x (box F U c P Q j))
    (fun _ _ => (hits_le F _ _).trans (h.within p).2) ?_ (mem_erase.mpr ⟨n,hx⟩)
  rwa [card_erase_of_mem (h.anchor i),mul_one]

lemma from_slot (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (x : Fin 23)
    (e : hits F x S > 0) (p : S.card ≤ 1) (T : Finset (Fin 23)) (tf : F.CliqueFree 3) :
    mass F T S ≤ missing F x T := by
  obtain ⟨y,hy,a⟩ := has_hit.mp e
  have b := eq_of_subset_of_card_le (singleton_subset_iff.mpr hy) (p.trans_eq (card_singleton y).symm)
  rw [sym_mass F T,← b,mass,sum_singleton]
  have g := no_meet tf a T
  unfold missing
  omega

lemma to_trace (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (x : Fin 23)
    (S T : Finset (Fin 23)) :
    mass F (traceOn F x S) T ≤ (if hits F x S = 0 then 0 else mass F T S) := by
  split
  · rename_i e
    have d : traceOn F x S = ∅ := card_eq_zero.mp e
    simp [d,mass]
  rw [sym_mass F T S]
  exact sum_sub_le inter_subset_right

lemma Marked.picked (h : Marked F U c P Q) (x : Fin 23) (T : Finset (Fin 23)) :
    mass F (traceOn F x (noneOn F U)) T ≤
    (if hits F x P = 0 then 0 else mass F T P) + (if hits F x Q = 0 then 0 else mass F T Q) := by
  have s : traceOn F x (noneOn F U) = traceOn F x P ∪ traceOn F x Q := by
    rw [← h.coverZ,traceOn,inter_union_distrib_left]
  rw [s,mass_join F (h.dis.mono inter_subset_right inter_subset_right)]
  exact Nat.add_le_add (to_trace F _ _ _) (to_trace F _ _ _)

lemma Marked.disjoint7 (h : Marked F U c P Q) {i j : Fin 7} (d : i ≠ j) :
    Disjoint (box F U c P Q i) (box F U c P Q j) := by
  rcases cases7 i with ⟨k,rfl⟩|u
  · rw [box,seven_at]
    rcases cases7 j with ⟨l,rfl⟩|v
    · rw [seven_at]
      exact h.ss (fun t => d (congrArg lift5 t))
    exact (sz F U c k).mono_right (h.within v).1
  rcases cases7 j with ⟨l,rfl⟩|v
  · rw [box,seven_at]
    exact (sz F U c l).symm.mono_left (h.within u).1
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · exact False.elim (d rfl)
  · exact h.dis
  · exact h.dis.symm
  exact False.elim (d rfl)

def lightTag (j : Fin 5) (g v : Bool) : Fin 7 → Bool :=
  seven (fun i => decide (i = j-1 ∨ i = j+1)) g v

def colored (D : Fin 7 → Finset (Fin 23)) (f : Fin 7 → Bool) (a : Bool) :=
  (univ.filter (fun i => f i = a)).biUnion D

lemma in_color {D : Fin 7 → Finset (Fin 23)} {f : Fin 7 → Bool} {a : Bool} :
    x ∈ colored D f a ↔ ∃ j, f j = a ∧ x ∈ D j := by
  simp only [colored,mem_biUnion,mem_filter,mem_univ,true_and]

lemma Marked.box_mem (h : Marked F U c P Q) :
    x ∈ leaves F U ↔ ∃ j, x ∈ box F U c P Q j := by
  constructor
  · rw [leaves,← h.coverZ,mem_union,mem_union]
    rintro (a|a|a)
    · obtain ⟨i,g⟩ := h.positionOne (mem_filter.mp a).2
      exact ⟨lift5 i,by rwa [box,seven_at]⟩
    · exact ⟨5,a⟩
    exact ⟨6,a⟩
  rintro ⟨j,hj⟩
  rcases cases7 j with ⟨i,rfl⟩|u
  · rw [box,seven_at] at hj
    exact mem_union_left _ (mem_trace.mp hj).2
  exact mem_union_right _ ((h.within u).1 hj)

lemma Marked.color_sub (h : Marked F U c P Q) (f : Fin 7 → Bool) :
    colored (box F U c P Q) f true ⊆ leaves F U := by
  intro x hx
  obtain ⟨i,_,t⟩ := in_color.mp hx
  exact h.box_mem.mpr ⟨i,t⟩

lemma Marked.color_rest (h : Marked F U c P Q) (f : Fin 7 → Bool) :
    leaves F U \ colored (box F U c P Q) f true = colored (box F U c P Q) f false := by
  ext x
  rw [mem_sdiff,in_color,in_color,h.box_mem]
  constructor
  · rintro ⟨⟨j,b⟩,n⟩
    exact ⟨j,Bool.eq_false_iff.mpr (fun e => n ⟨j,e,b⟩),b⟩
  rintro ⟨i,g,b⟩
  refine ⟨⟨i,b⟩,?_⟩
  rintro ⟨j,t,d⟩
  by_cases n : i = j
  · rw [n,t] at g; contradiction
  exact disjoint_left.mp (h.disjoint7 n) b d

lemma Marked.sum_color (h : Marked F U c P Q) (f : Fin 7 → Bool) (a : Bool) (g : Fin 23 → ℕ) :
    (∑ x ∈ colored (box F U c P Q) f a, g x) =
    ∑ i, if f i = a then ∑ x ∈ box F U c P Q i, g x else 0 := by
  rw [colored,sum_biUnion (fun _ _ _ _ n => h.disjoint7 n),sum_filter]

lemma Marked.hits_color (h : Marked F U c P Q) (f : Fin 7 → Bool) (a : Bool) (x : Fin 23) :
    hits F x (colored (box F U c P Q) f a) =
      ∑ i, if f i = a then hits F x (box F U c P Q i) else 0 := by
  simp only [sum_indicators]
  exact h.sum_color _ _ _

lemma Marked.mass_color (h : Marked F U c P Q) (f : Fin 7 → Bool) (a : Bool)
    (T : Finset (Fin 23)) :
    mass F T (colored (box F U c P Q) f a) =
      ∑ i, if f i = a then mass F T (box F U c P Q i) else 0 := by
  simp only [sym_mass F T]
  exact h.sum_color _ _ _

def colorCost (f : Fin 7 → Bool) (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (D : Fin 7 → Finset (Fin 23)) :=
  ∑ j, ∑ k, if f j = f k then mass F (D j) (D k) else 0

lemma Marked.palette (h : Marked F U c P Q) (f : Fin 7 → Bool) :
    mass F (colored (box F U c P Q) f true) (colored (box F U c P Q) f true) +
    mass F (colored (box F U c P Q) f false) (colored (box F U c P Q) f false) =
    colorCost f F (box F U c P Q) := by
  rw [h.mass_color,h.mass_color,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  cases g : f j
  · simp only [Bool.false_eq_true,if_false,if_true,zero_add]
    rw [sym_mass,h.mass_color]
    exact sum_congr rfl fun i _ => by cases f i <;> rfl
  simp only [Bool.true_eq_false,if_false,if_true,add_zero]
  rw [sym_mass,h.mass_color]
  exact sum_congr rfl fun i _ => by cases f i <;> rfl

lemma Base.save_both (h : Base F U) (e : Aᶜ = B) (g : indep F T) :
    40 + 2 * (∑ x ∈ T, if x ∈ A then saved F A x else saved F B x) ≤
      mass F A A + mass F B B := by
  let X := T.filter (fun x => x ∈ A)
  let Y := T.filter (fun x => x ∉ A)
  have s : X ⊆ A := fun _ p => (mem_filter.mp p).2
  have t : Y ⊆ B := by rw [← e]; exact fun _ p => mem_compl.mpr (mem_filter.mp p).2
  have a := h.save e s t (free_part g (union_subset (filter_subset _ _) (filter_subset _ _)))
  unfold X Y at a
  rw [sum_filter,sum_filter,← sum_add_distrib] at a
  simpa only [ite_not,ite_add_ite,add_zero,zero_add] using a

lemma Base.support_free (h : Base F U) (small : S.card ≤ 1) (A : Finset (Fin 23)) :
    indep F (A.filter (fun x => 0 < hits F x S)) := by
  intro x hx y hy
  obtain ⟨i,a,b⟩ := has_hit.mp (mem_filter.mp hx).2
  obtain ⟨j,d,e⟩ := has_hit.mp (mem_filter.mp hy).2
  obtain rfl := card_le_one.mp small _ a _ d
  exact common_free h.tf b.symm e.symm

def sameSavings (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (S : Finset (Fin 23)) (j : Fin 5) (x : Fin 23) :=
  if x ∈ sideOne F c j S then saved F (sideOne F c j S) x else saved F (sideTwo F U c j S) x

lemma Rim.darkSaving (h : Rim F U c) (s : S ⊆ leaves F U)
    (hx : x ∈ twoOf (twins F c) j) :
    sameSavings F U c S j x = 2 * hits F x (leaves F U \ S) - F.degree x := by
  have n : x ∉ sideOne F c j S := by
    apply mem_compl.mp
    rw [h.complement j s]
    exact mem_union_left _ hx
  have a : hits F x (twoOf (twins F c) j) = 0 :=
    Nat.eq_zero_of_le_zero ((term_le_sum (f := fun y => hits F y (twoOf (twins F c) j))
      hx).trans_eq (h.darkMass j))
  rw [sameSavings,if_neg n,saved,sideTwo,hit_join F x (h.apartSets (h.darkPart j) sdiff_subset),
    a,zero_add]

lemma Rim.lightSaving (h : Rim F U c) (s : S ⊆ leaves F U) (hx : x ∈ twins F c i)
    (side : i = j+2 ∧ l = j-2 ∨ i = j-2 ∧ l = j+2) :
    sameSavings F U c S j x = saving F S (twins F c l) x := by
  have t : x ∈ sideOne F c j S := by
    apply mem_union_left
    apply mem_union_right
    rcases side with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact mem_union_left _ hx
    exact mem_union_right _ hx
  obtain ⟨a,b,t',z,_,_,_,_,m,_⟩ := apart5 j
  have e : hits F x (twins F c j) = 0 := by
    rcases side with ⟨rfl,_⟩|⟨rfl,_⟩
    · apply h.dzero hx <;> simp only [turn j] <;> assumption
    apply h.dzero hx <;> simp only [turn j] <;> assumption
  have q := indep_hits F (h.dfree _ _) hx
  rw [sameSavings,if_pos t,saved,sideOne,hit_join F x (h.apartSets (h.lightPart j) s),
    threeOf,hit_join F x (disjoint_union_right.mpr ⟨h.dd b,h.dd z⟩),hit_join F x (h.dd m),e,saving]
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

lemma Rim.atCenter (h : Rim F U c) (s : S ⊆ leaves F U) (hx : x ∈ twins F c j) :
    sameSavings F U c S j x = 2 * hits F x S - F.degree x := by
  have t : x ∈ sideOne F c j S := mem_union_left _ (mem_union_left _ hx)
  obtain ⟨a,b,g,z,e,_,k,l,m,n⟩ := apart5 j
  rw [sameSavings,if_pos t,saved,sideOne,hit_join F x (h.apartSets (h.lightPart j) s),
    threeOf,hit_join F x (disjoint_union_right.mpr ⟨h.dd b,h.dd z⟩),hit_join F x (h.dd m),
    h.dzero hx l e.symm,h.dzero hx n.symm k.symm,h.dzero hx g a,zero_add,zero_add,zero_add]

structure Row where
  t : Fin 7 → ℕ
  m : ℕ
  n : ℕ
  d : ℕ

def report (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (P Q : Finset (Fin 23)) (i : Fin 5) (x : Fin 23) : Row :=
  ⟨fun j => hits F x (box F U c P Q j), missing F x (twins F c (i-1)),
    missing F x (twins F c (i+1)), 8 - F.degree x⟩

def variablesAt (i : Fin 5) (o p q : ℕ) (j : Fin 5) :=
  if j = i then o else if j = i+2 then p else if j = i-2 then q else 0

def firstRow (B : Fin 7 → ℕ) (i : Fin 5) : Row :=
  ⟨seven (variablesAt i (B (lift5 i)) 0 0) 0 0,0,0,0⟩

lemma Marked.first (h : Marked F U c P Q) (i : Fin 5) :
    report F U c P Q i (c i) = firstRow (sizes F U c P Q) i := by
  have g : (fun j => hits F (c i) (box F U c P Q j)) =
      seven (variablesAt i (sizes F U c P Q (lift5 i)) 0 0) 0 0 := by
    funext j
    rcases cases7 j with ⟨k,rfl⟩|rfl|rfl
    · simp only [sizes,box,seven_at,h.single_at,variablesAt,singleCount]
      by_cases v : k = i
      · simp [v]
      simp [v, Ne.symm v]
    · exact h.anchor_empty _ (lift_ne i).1.symm
    exact h.anchor_empty _ (lift_ne i).2.symm
  have u : missing F (c i) (twins F c (i-1)) = 0 := by
    rw [missing,h.double_at,if_pos (Or.inr (by simp only [turn i]))]
    exact Nat.sub_self _
  have v : missing F (c i) (twins F c (i+1)) = 0 := by
    rw [missing,h.double_at,if_pos (Or.inl (by simp only [turn i]))]
    exact Nat.sub_self _
  rw [report,firstRow,g,u,v,h.deg,Nat.sub_self]

lemma Marked.variables (h : Marked F U c P Q) (hx : x ∈ twins F c i) :
    (report F U c P Q i x).t = seven (variablesAt i (hits F x (singles F U c i))
      (hits F x (singles F U c (i+2))) (hits F x (singles F U c (i-2)))) (hits F x P) (hits F x Q) := by
  funext j
  rcases cases7 j with ⟨j,rfl⟩|rfl|rfl
  · simp only [variablesAt,report,box,seven_at]
    split
    · subst j; rfl
    split
    · subst j; rfl
    split
    · subst j; rfl
    apply h.szero hx <;> assumption
  · rfl
  rfl

def Row.total (r : Row) : ℕ := r.t 0 + (r.t 1 + (r.t 2 + (r.t 3 + r.t 4))) + r.t 5 + r.t 6

lemma Marked.letters (h : Marked F U c P Q) (i : Fin 5) (x : Fin 23) :
    (report F U c P Q i x).total = hits F x (leaves F U) := by
  have e : hits F x (leaves F U) = ∑ j, hits F x (box F U c P Q j) := by
    simp only [sum_indicators]
    exact h.sumBox _
  rw [e,sum7,sum5]
  rfl

def Row.same (r : Row) (j i : Fin 5) (g v : Bool) :=
  if i = j-1 ∨ i = j+1 then
    r.t (lift5 j) + (r.t (lift5 (j+2)) + r.t (lift5 (j-2))) +
      (if g then 0 else r.t 5) + (if v then 0 else r.t 6)
  else
    r.t (lift5 (j-1)) + r.t (lift5 (j+1)) +
      (if g then r.t 5 else 0) + (if v then r.t 6 else 0)

lemma Marked.same (h : Marked F U c P Q) (j i : Fin 5) (g v : Bool) (x : Fin 23) :
    (report F U c P Q i x).same j i g v =
    here F U (colored (box F U c P Q) (lightTag j g v) true) j i x := by
  obtain ⟨a,_,t,_,e,_,k,l,_,n⟩ := apart5 j
  rw [Row.same,here,h.color_rest,h.hits_color,h.hits_color,sum7,sum7,
    ring5 _ j,ring5 _ j]
  have gg : lightTag j g v 5 = g := rfl
  have vv : lightTag j g v 6 = v := rfl
  have u (r : Fin 5) : lightTag j g v (lift5 r) = decide (r = j-1 ∨ r = j+1) :=
    seven_at _ _ _ _
  simp only [gg,vv,u,a,t,e.symm,l,n.symm,k.symm,or_true,true_or,or_self,
    decide_true,decide_false,Bool.true_eq_false,Bool.false_eq_true,if_false,if_true,
    add_zero,zero_add]
  cases g <;> cases v <;> rfl

def rebate (B : Fin 7 → ℕ) (j i : Fin 5) (g v : Bool) (r : Row) : ℕ :=
  2 * (r.same j i g v + (if i = j+2 then width B (j-2) - r.n else
        if i = j-2 then width B (j+2) - r.m else 0)) - (8 - r.d)

lemma Marked.rebate_eq (h : Marked F U c P Q) (j : Fin 5) (g v : Bool)
    (hx : x ∈ twins F c i) :
    rebate (sizes F U c P Q) j i g v (report F U c P Q i x) =
    sameSavings F U c (colored (box F U c P Q) (lightTag j g v) true) j x := by
  let S := colored (box F U c P Q) (lightTag j g v) true
  have s : S ⊆ leaves F U := h.color_sub _
  have u : 8 - (8 - F.degree x) = F.degree x := by have := h.top x; omega
  have z (k) : twinCount F c k - missing F x (twins F c k) = hits F x (twins F c k) := by
    exact Nat.sub_eq_of_eq_add (by rw [add_comm]; exact (missing_sum F _ _).symm)
  obtain ⟨a,b,t,y,e,_,k,l,m,n⟩ := apart5 j
  rw [rebate,h.same,h.width_eq,h.width_eq]
  rcases apart j i with rfl|rfl'|rfl'|rfl'|rfl'
  · rw [h.atCenter s hx]
    simp only [S,here,a,t,or_self,b,y,if_false,add_zero,report,u]
  · subst i
    rw [h.darkSaving s (mem_union_right _ hx)]
    simp only [S,here,or_true,e,k,if_true,if_false,add_zero,report,u]
  · subst i
    rw [h.lightSaving s hx (l := j-2) (Or.inl ⟨rfl,rfl⟩)]
    simp only [S,here,l,e.symm,or_self,if_true,if_false,report,turn j,u,z,saving]
  · subst i
    rw [h.lightSaving s hx (l := j+2) (Or.inr ⟨rfl,rfl⟩)]
    simp only [S,here,n.symm,k.symm,m.symm,or_self,if_true,if_false,report,turn j,u,z,saving]
  subst i
  rw [h.darkSaving s (mem_union_left _ hx)]
  simp only [S,here,true_or,l.symm,n,if_true,if_false,add_zero,report,u]

inductive Change where
  | left
  | right
  | first
  | second

def eligible (p : Change) (j i : Fin 5) (r : Row) : Bool :=
  match p with
  | .left => decide (i = j+2)
  | .right => decide (i = j-2)
  | .first => decide (0 < r.t 5)
  | .second => decide (0 < r.t 6)

lemma Rim.identify (h : Rim F U c) (hx : x ∈ twins F c i) :
    x ∈ twins F c j ↔ i = j := by
  exact ⟨fun p => by_contra fun n => disjoint_left.mp (h.dd n) hx p,fun e => e ▸ hx⟩

lemma Marked.movers (h : Marked F U c P Q) (j : Fin 5) (v : Change) :
    ∃ S, indep F S ∧ ∀ i, ∀ x ∈ twins F c i,
       (x ∈ S ↔ eligible v j i (report F U c P Q i x) = true) := by
  cases v
  · exact ⟨twins F c (j+2),h.dfree _ _,fun _ _ hx => by rw [eligible,decide_eq_true_eq]; exact h.identify hx⟩
  · exact ⟨twins F c (j-2),h.dfree _ _,fun _ _ hx => by rw [eligible,decide_eq_true_eq]; exact h.identify hx⟩
  · refine ⟨_,h.support_free h.pCard univ,?_⟩
    intro i x _
    simp only [mem_filter,mem_univ,true_and,eligible,decide_eq_true_eq]; rfl
  refine ⟨_,h.support_free h.qCard univ,?_⟩
  intro i x _
  simp only [mem_filter,mem_univ,true_and,eligible,decide_eq_true_eq]; rfl

def refund (B : Fin 7 → ℕ) (j i : Fin 5) (g v : Bool) (p : Change) (r : Row) :=
  if eligible p j i r then rebate B j i g v r else 0

lemma Marked.refunds (h : Marked F U c P Q) (j : Fin 5) (g v : Bool) (p : Change)
    (a : ∀ i, ∀ x ∈ twins F c i,
       (x ∈ T ↔ eligible p j i (report F U c P Q i x) = true)) :
    (∑ i, ∑ x ∈ twins F c i, refund (sizes F U c P Q) j i g v p (report F U c P Q i x)) ≤
      ∑ x ∈ T, sameSavings F U c (colored (box F U c P Q) (lightTag j g v) true) j x := by
  let S := colored (box F U c P Q) (lightTag j g v) true
  let f := sameSavings F U c S j
  have b : ((doubles F U).filter fun x => x ∈ T) ⊆ T := fun _ hx => (mem_filter.mp hx).2
  have t := sum_sub_le (f := f) b
  rw [sum_filter,h.sumD] at t
  refine le_trans (le_of_eq ?_) t
  refine sum_congr rfl fun i _ => sum_congr rfl fun x hx => ?_
  simp only [refund,h.rebate_eq _ _ _ hx,a i x hx,f,S]

lemma Marked.cut_bound (h : Marked F U c P Q) (j : Fin 5) (g v : Bool) (p : Change) :
    40 + 2 * (∑ i, ∑ x ∈ twins F c i,
        refund (sizes F U c P Q) j i g v p (report F U c P Q i x)) +
      (∑ x ∈ twins F c (j+2), (report F U c P Q (j+2) x).n) +
      (∑ x ∈ twins F c (j-2), (report F U c P Q (j-2) x).m) ≤
    2 * (twinCount F c (j+2) * twinCount F c (j-2)) +
      colorCost (lightTag j g v) F (box F U c P Q) +
      2 * (∑ i, ∑ x ∈ twins F c i, (report F U c P Q i x).same j i g v) := by
  obtain ⟨T,k,d⟩ := h.movers j p
  have s := h.color_sub (lightTag j g v)
  have a := h.save_both (h.complement j s) k
  rw [h.cost j s,h.color_rest,add_assoc (2*_ : ℕ) (mass _ _ _) (mass _ _ _),h.palette] at a
  have b := gaps_sum F (twins F c (j+2)) (twins F c (j-2))
  have r := gaps_equal F (twins F c (j+2)) (twins F c (j-2))
  have e := h.refunds j g v p d
  unfold sameSavings at e
  simp only [h.same]
  simp only [report,turn j,twinCount] at e ⊢
  omega

lemma gaps (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (P Q : Finset (Fin 23)) (j : Fin 5) :
    (∑ x ∈ twins F c (j+2), (report F U c P Q (j+2) x).n) =
      ∑ x ∈ twins F c (j-2), (report F U c P Q (j-2) x).m := by
  simp only [report,turn j]
  exact gaps_equal F _ _

/- Integer linear combinations. Only the dependence on the number
   of edges between two single classes must be linear. The function
   on each row may use the cut saving or any of the local tests. -/
abbrev matrix (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (P Q : Finset (Fin 23)) (i j : Fin 7) :=
  mass F (box F U c P Q i) (box F U c P Q j)

structure Bill where
  fixed : ℤ
  coef : Fin 7 → Fin 7 → ℤ
  score : Fin 5 → Row → ℤ

def Bill.value (p : Bill) (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U : Finset (Fin 23)) (c : Fin 5 → Fin 23) (P Q : Finset (Fin 23)) : ℤ :=
  p.fixed + (∑ j, ∑ k, p.coef j k * matrix F U c P Q j k) +
    ∑ i, ∑ x ∈ twins F c i, p.score i (report F U c P Q i x)

instance : Add Bill := ⟨fun p q =>
  ⟨p.fixed + q.fixed,fun j k => p.coef j k + q.coef j k,fun i r => p.score i r + q.score i r⟩⟩

instance : Sub Bill := ⟨fun p q =>
  ⟨p.fixed - q.fixed,fun j k => p.coef j k - q.coef j k,fun i r => p.score i r - q.score i r⟩⟩

def times (w : ℤ) (p : Bill) : Bill :=
  ⟨w * p.fixed,fun j k => w * p.coef j k,fun i r => w * p.score i r⟩

def fixed (w : ℤ) : Bill := ⟨w,fun _ _ => 0,fun _ _ => 0⟩
def arrow (j k : Fin 7) : Bill :=
  ⟨0,fun u v => if u = j then if v = k then 1 else 0 else 0,fun _ _ => 0⟩
def link (j k : Fin 7) : Bill := if j ≤ k then arrow j k else arrow k j
def localAt (i : Fin 5) (g : Row → ℤ) : Bill :=
  ⟨0,fun _ _ => 0,fun j r => if j = i then g r else 0⟩
def allRows (f : Fin 5 → Row → ℤ) : Bill := ⟨0,fun _ _ => 0,f⟩
def allFive (f : Fin 5 → Bill) : Bill := f 0 + (f 1 + (f 2 + (f 3 + f 4)))

lemma value_add (p q : Bill) :
    (p+q).value F U c P Q = p.value F U c P Q + q.value F U c P Q := by
  change Bill.value ⟨_,_,_⟩ _ _ _ _ _ = _
  simp only [Bill.value,add_mul,sum_add_distrib]
  ring

lemma value_sub (p q : Bill) :
    (p-q).value F U c P Q = p.value F U c P Q - q.value F U c P Q := by
  change Bill.value ⟨_,_,_⟩ _ _ _ _ _ = _
  simp only [Bill.value,sub_mul,sum_sub_distrib]
  ring

lemma value_times (w : ℤ) (p : Bill) :
    (times w p).value F U c P Q = w * p.value F U c P Q := by
  simp only [times,Bill.value,mul_add,mul_sum,mul_assoc]

lemma value_fixed (w : ℤ) : (fixed w).value F U c P Q = w := by simp [fixed,Bill.value]

lemma value_arrow (j k : Fin 7) : (arrow j k).value F U c P Q = matrix F U c P Q j k := by
  simp [arrow,Bill.value,ite_mul]

lemma value_link (j k : Fin 7) : (link j k).value F U c P Q = matrix F U c P Q j k := by
  unfold link
  split
  · exact value_arrow _ _
  rw [value_arrow,matrix,matrix,sym_mass F (box F U c P Q k)]

lemma value_at (i : Fin 5) (g : Row → ℤ) :
    (localAt i g).value F U c P Q = ∑ x ∈ twins F c i, g (report F U c P Q i x) := by
  simp [Bill.value,localAt]

lemma value_rows (g : Fin 5 → Row → ℤ) :
    (allRows g).value F U c P Q = ∑ i, ∑ x ∈ twins F c i, g i (report F U c P Q i x) := by
  simp [Bill.value,allRows]

lemma value_all (f : Fin 5 → Bill) :
    (allFive f).value F U c P Q = ∑ i, (f i).value F U c P Q := by
  rw [sum5]
  simp only [allFive,value_add]

def allSeven (f : Fin 7 → Bill) : Bill := allFive (fun i => f (lift5 i)) + f 5 + f 6

lemma value_seven (f : Fin 7 → Bill) :
    (allSeven f).value F U c P Q = ∑ i, (f i).value F U c P Q := by
  rw [allSeven,value_add,value_add,value_all,sum7]

def sameTerm (f : Fin 7 → Bool) (j k : Fin 7) : ℤ :=
  if f j = f k then 1 else 0

def samePairs (f : Fin 7 → Bool) : Bill :=
  ⟨0,fun j k => if j < k then 2 * sameTerm f j k else if j = k then 1 else 0,fun _ _ => 0⟩

lemma pair_terms (f : Fin 7 → Bool) (j k : Fin 7) :
    (samePairs f).coef j k + (samePairs f).coef k j =
    sameTerm f j k + sameTerm f k j := by
  rcases lt_trichotomy j k with p|rfl|p
  · have a : sameTerm f k j = sameTerm f j k := by
      unfold sameTerm; cases f k <;> cases f j <;> rfl
    simp only [samePairs,if_pos p,if_neg p.asymm,if_neg p.ne',two_mul,add_zero,a]
  · simp [samePairs,sameTerm]
  have a : sameTerm f j k = sameTerm f k j := by
    unfold sameTerm; cases f k <;> cases f j <;> rfl
  simp only [samePairs,if_pos p,if_neg p.asymm,if_neg p.ne',two_mul,zero_add,a]

lemma weighted_sum {a b : Fin 7 → Fin 7 → ℤ}
    (m : Fin 7 → Fin 7 → ℕ) (s : ∀ i j, m i j = m j i)
    (e : ∀ i j, a i j + a j i = b i j + b j i) :
    (∑ i, ∑ j, a i j * m i j) = ∑ i, ∑ j, b i j * m i j := by
  have t (r : Fin 7 → Fin 7 → ℤ) :
      2 * (∑ i, ∑ j, r i j * m i j) = ∑ i, ∑ j, (r i j + r j i) * m i j := by
    simp only [two_mul,add_mul,sum_add_distrib]
    apply congrArg (_ + ·)
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [s]
  have d := t a
  simp only [e,← t b] at d
  omega

lemma value_same (f : Fin 7 → Bool) :
    (samePairs f).value F U c P Q = colorCost f F (box F U c P Q) := by
  have e := weighted_sum (matrix F U c P Q) (fun _ _ => sym_mass F _ _) (pair_terms f)
  rw [Bill.value,e]
  simp [samePairs,sameTerm,colorCost,matrix,ite_mul]

def volume (B : Fin 7 → ℕ) : Bill :=
  fixed (8 * (17 + (B 5 + B 6)) : ℕ) - fixed 176 + samePairs (fun _ => true) +
  allRows (fun _ r => (r.total : ℤ) - r.d)

lemma Marked.volume_ok (h : Marked F U c P Q) :
    0 ≤ (volume (sizes F U c P Q)).value F U c P Q := by
  have a : sizes F U c P Q 5 + sizes F U c P Q 6 = (noneOn F U).card := h.sizeZ
  simp only [volume,value_add,value_sub,value_fixed,value_same,colorCost,if_true,value_rows,
    sum_sub_distrib,← Nat.cast_sum,h.letters,a]
  simp only [report]
  have t := h.feeTotal
  unfold loss at t
  omega

def gapBill (j : Fin 5) : Bill :=
  localAt (j+2) (fun r => r.n) - localAt (j-2) (fun r => r.m)

def feeBill (B : Fin 7 → ℕ) (j : Fin 7) : Bill :=
  fixed (B j * 8 : ℕ) - allSeven (fun k => link k j) - allRows (fun _ r => r.t j)

def offBill (B : Fin 7 → ℕ) (j : Fin 5) (k : Fin 7) : Bill :=
  fixed (B k * 8 : ℕ) - fixed (B k * width B j : ℕ) -
    localAt (j+2) (fun r => r.t k) - localAt (j-2) (fun r => r.t k) -
    link k (lift5 (j-1)) - link k (lift5 (j+1))

def coverBill (B : Fin 7 → ℕ) (j : Fin 5) (k : Fin 7) : Bill :=
  localAt (j-1) (fun r => r.t k) + localAt (j+1) (fun r => r.t k) +
    link k (lift5 j) - fixed (B k)

lemma gap_ok (j : Fin 5) : (gapBill j).value F U c P Q = 0 := by
  simp only [gapBill,value_sub,value_at,← Nat.cast_sum,gaps,sub_self]

lemma Marked.fee_value (h : Marked F U c P Q) (j : Fin 7) :
    (feeBill (sizes F U c P Q) j).value F U c P Q = loss F (box F U c P Q j) := by
  simp only [feeBill,value_sub,value_fixed,value_seven,value_link,value_rows,← Nat.cast_sum,
    report,sizes,matrix,mass]
  have a := h.degreeBox (box F U c P Q j)
  unfold mass at a
  omega

lemma Marked.off_ok (h : Marked F U c P Q) (j : Fin 5) (k : Fin 7) :
    0 ≤ (offBill (sizes F U c P Q) j k).value F U c P Q := by
  simp only [offBill,value_sub,value_fixed,value_link,value_at,h.width_eq,← Nat.cast_sum,
    report,matrix,sizes,box,seven_at]
  have a := h.off_total j (box F U c P Q k)
  rw [sym_mass F _ (twins F c (j+2)),sym_mass F _ (twins F c (j-2))] at a
  unfold box at a
  unfold mass at *
  omega

lemma Marked.cover_ok (h : Marked F U c P Q) (j : Fin 5) {k : Fin 7} (p : k = 5 ∨ k = 6) :
    0 ≤ (coverBill (sizes F U c P Q) j k).value F U c P Q := by
  simp only [coverBill,value_sub,value_add,value_fixed,value_link,value_at,
    ← Nat.cast_sum,report,matrix,sizes,box,seven_at]
  have a := h.coverSlot j p
  unfold box mass at a
  unfold mass
  omega

def jointBill (B : Fin 7 → ℕ) (i : Fin 5) (j k : Fin 7) : Bill :=
  times (width B i - 1 : ℕ) (fixed (B j * B k : ℕ) - link j k) -
    localAt i (fun r => (r.t j * r.t k : ℕ))

def triBill (B : Fin 7 → ℕ) (i j k : Fin 7) : Bill :=
  fixed (2 * B i * B j * B k : ℕ) - times (B k) (link i j) - times (B j) (link i k) -
    times (B i) (link j k)

lemma Marked.joint_ok (h : Marked F U c P Q) (i : Fin 5) (j k : Fin 7) (n : j ≠ k) :
    0 ≤ (jointBill (sizes F U c P Q) i j k).value F U c P Q := by
  simp only [jointBill,value_sub,value_times,value_fixed,value_link,value_at,h.width_eq,
    ← Nat.cast_sum,report,matrix,sub_nonneg]
  have b := Int.ofNat_le.mpr (h.product7 i j k n)
  rw [Nat.cast_mul,Nat.cast_sub (mass_le F _ _)] at b
  exact b

lemma Marked.tri_ok (h : Marked F U c P Q) (i j k : Fin 7) :
    0 ≤ (triBill (sizes F U c P Q) i j k).value F U c P Q := by
  have a := h.triples (box F U c P Q i) (box F U c P Q j) (box F U c P Q k)
  have b := Int.ofNat_le.mpr a
  simp only [Nat.cast_add,Nat.cast_mul] at b
  simp only [triBill,value_sub,value_times,value_fixed,value_link,sizes,matrix,Nat.cast_mul]
  omega

def trimBill (B : Fin 7 → ℕ) (j : Fin 5) (k : Fin 7) : Bill :=
  fixed (B k * ((width B (j+2)-1) * (width B (j-2)-1)) : ℕ) -
    localAt (j+2) (fun r => (r.t k * (width B (j-2)-1-r.n) : ℕ)) -
    localAt (j-2) (fun r => (r.t k * (width B (j+2)-1-r.m) : ℕ)) -
    times (B k) (localAt (j+2) (fun r => r.n))

lemma Marked.trim_ok (h : Marked F U c P Q) (j : Fin 5) (k : Fin 7)
    (p : k ≠ lift5 (j+2)) (q : k ≠ lift5 (j-2)) :
    0 ≤ (trimBill (sizes F U c P Q) j k).value F U c P Q := by
  have a := h.trim (h.anchor (j+2)) (h.anchor (j-2))
    (fun x hx => (h.adj hx).mpr (Or.inr (by simp only [turn j])))
    (fun y hy => ((h.adj hy).mpr (Or.inl (by simp only [turn j]))).symm)
    (h.anchor_empty _ p) (h.anchor_empty _ q)
  simp only [trimBill,value_sub,value_times,value_fixed,value_at,h.width_eq,
    ← Nat.cast_sum,report,twinCount,turn j,sizes]
  have b := Int.ofNat_le.mpr a
  simp only [Nat.cast_add,Nat.cast_mul] at b ⊢
  omega

def cutBill (B : Fin 7 → ℕ) (j : Fin 5) (g v : Bool) (p : Change) : Bill :=
  fixed (2 * (width B (j+2) * width B (j-2)) : ℕ) - fixed 40 +
  samePairs (lightTag j g v) + times 2 (allRows (fun i r => r.same j i g v)) -
  localAt (j+2) (fun r => r.n) - localAt (j-2) (fun r => r.m) -
  times 2 (allRows (fun i r => refund B j i g v p r))

lemma Marked.cut_ok (h : Marked F U c P Q) (j : Fin 5) (g v : Bool) (p : Change) :
    0 ≤ (cutBill (sizes F U c P Q) j g v p).value F U c P Q := by
  simp only [cutBill,value_sub,value_add,value_fixed,value_times,value_same,value_rows,value_at,
    h.width_eq,← Nat.cast_sum]
  have := h.cut_bound j g v p
  omega

def nearSide (j : Fin 5) (m : Bool) := if m then j+2 else j-2
def nextTo (j : Fin 5) (m : Bool) := if m then j+1 else j-1

def Row.extra (r : Row) := r.t 5 + r.t 6

lemma Marked.extra (h : Marked F U c P Q) (i : Fin 5) (x : Fin 23) :
    (report F U c P Q i x).extra = hits F x (noneOn F U) := by
  rw [← h.coverZ,hit_join F x h.dis]
  rfl

def highBill (B : Fin 7 → ℕ) (j : Fin 5) (m : Bool) : Bill :=
  times (width B (nearSide j m) - 1 : ℕ)
    (times (B (lift5 (nextTo j m))) (feeBill B (lift5 j)) +
      link (lift5 j) (lift5 (nextTo j m)) + (link (lift5 j) 5 + link (lift5 j) 6)) -
    localAt (nearSide j m) (fun r => ((if r.d = 0 then r.t (lift5 j) *
      (B (lift5 (nextTo j m)) - r.extra) else 0 : ℕ) : ℤ))

lemma Marked.high_ok (h : Marked F U c P Q) (j : Fin 5) (m : Bool) :
    0 ≤ (highBill (sizes F U c P Q) j m).value F U c P Q := by
  have a := h.high_bound (j := j) (l := nextTo j m) (i := nearSide j m)
    (by cases m <;> simp [nearSide,nextTo])
  have g : ∀ x, 8 - F.degree x = 0 ↔ F.degree x = 8 := by
    intro x; have := h.top x; omega
  have t := mass_join' F (singles F U c j) h.dis
  rw [h.coverZ] at t
  rw [t] at a
  simp only [highBill,value_sub,value_times,value_add,value_link,value_at,h.width_eq,h.fee_value,
    ← Nat.cast_sum,h.extra,sub_nonneg]
  simp only [report,matrix,sizes,box,seven_at,g]
  unfold highTerm singleCount at a
  exact_mod_cast a

/- Entries above the diagonal are edge counts. The lower left
   rectangle records incidences of one of the two slots with a
   double class. All remaining entries can be fixed at zero. -/
abbrev Limits := List (Fin 7 × Fin 7 × ℕ × ℕ)
abbrev Data := Fin 7 → Fin 7 → ℕ
abbrev Region := Fin 7 → Fin 7 → ℕ × ℕ

def down (k : Fin 7) : Fin 5 := ⟨k.val % 5,by omega⟩

lemma down_lift (i : Fin 5) : down (lift5 i) = i := by revert i; decide

def height (B : Fin 7 → ℕ) (j k : Fin 7) : ℕ :=
  if j < k then B j * B k else if 5 ≤ j ∧ k < 5 then width B (down k) - 1 else 0

def raw (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (P Q : Finset (Fin 23)) (j k : Fin 7) : ℕ :=
  if j < k then matrix F U c P Q j k else if 5 ≤ j ∧ k < 5 then
    slotTotal F U c P Q (down k) j else 0

def initial (B : Fin 7 → ℕ) : Region := fun j k => (0,height B j k)

def patch (Z : Region) (j k : Fin 7) (a b : ℕ) : Region :=
  fun i l => if i = j ∧ l = k then (a,b) else Z i l

def withinBox (f : Data) (z : Limits) :=
  ∀ j k a b, (j,k,a,b) ∈ z → a ≤ f j k ∧ f j k ≤ b

def inside (f : Data) (Z : Region) := ∀ j k, (Z j k).1 ≤ f j k ∧ f j k ≤ (Z j k).2

def ranges (B : Fin 7 → ℕ) : Limits → Region
  | [] => initial B
  | (j,k,a,b) :: z => patch (ranges B z) j k a b

def interval (Z : Region) (j k : Fin 7) :=
  if j ≤ k then Z j k else Z k j

lemma Marked.initial_ok (h : Marked F U c P Q) :
    inside (raw F U c P Q) (initial (sizes F U c P Q)) := by
  intro j k
  refine ⟨Nat.zero_le _,?_⟩
  simp only [initial,raw,height]
  split
  · exact mass_le F _ _
  split
  · rename_i e
    rw [h.width_eq]
    exact h.slot_le _ ((show ∀ j : Fin 7, 5 ≤ j → j = 5 ∨ j = 6 by decide) j e.1)
  exact le_rfl

lemma ranges_ok {f : Data} {B : Fin 7 → ℕ} (a : inside f (initial B)) {z : Limits}
    (b : withinBox f z) : inside f (ranges B z) := by
  induction z with
  | nil => exact a
  | cons p tail ih =>
    obtain ⟨i,l,u,v⟩ := p
    have d := ih (fun j k x y h => b j k x y (List.mem_cons_of_mem _ h))
    intro j k
    simp only [ranges,patch]
    split
    · rename_i e
      obtain ⟨rfl,rfl⟩ := e
      exact b _ _ _ _ List.mem_cons_self
    exact d _ _

lemma Marked.edge_range (h : Marked F U c P Q) {Z : Region}
    (a : inside (raw F U c P Q) Z) (j k : Fin 7) :
    (interval Z j k).1 ≤ matrix F U c P Q j k ∧ matrix F U c P Q j k ≤ (interval Z j k).2 := by
  rcases lt_trichotomy j k with p|rfl|p
  · rw [interval,if_pos p.le]
    have b := a j k
    rwa [raw,if_pos p] at b
  · have b := a j j
    rw [interval,if_pos le_rfl,matrix,mass_zero F (h.free j)]
    have n : ¬ (5 ≤ j ∧ j < 5) := by omega
    rwa [raw,if_neg (lt_irrefl _),if_neg n] at b
  rw [interval,if_neg p.not_ge,matrix,sym_mass F (box F U c P Q j)]
  have b := a k j
  rw [raw,if_pos p] at b
  exact b

lemma slot_range {Z : Region} (a : inside (raw F U c P Q) Z) (i : Fin 5)
    {j : Fin 7} (p : j = 5 ∨ j = 6) :
    (Z j (lift5 i)).1 ≤ slotTotal F U c P Q i j ∧
    slotTotal F U c P Q i j ≤ (Z j (lift5 i)).2 := by
  have b := a j (lift5 i)
  have f : lift5 i < 5 := i.isLt
  have e : 5 ≤ j := by omega
  rwa [raw,if_neg (not_lt.mpr (f.le.trans e)),if_pos ⟨e,f⟩,down_lift] at b

def slotBill (Z : Region) (i : Fin 5) (k : Fin 7) (w : ℤ) : Bill :=
  times w (localAt i (fun r => r.t k) -
    fixed (if w < 0 then (Z k (lift5 i)).2 else (Z k (lift5 i)).1 : ℕ))

lemma slot_ok {Z : Region} (a : inside (raw F U c P Q) Z) (i : Fin 5)
    {k : Fin 7} (p : k = 5 ∨ k = 6) (w : ℤ) :
    0 ≤ (slotBill Z i k w).value F U c P Q := by
  obtain ⟨d,e⟩ := slot_range a i p
  simp only [slotBill,value_times,value_sub,value_at,value_fixed,← Nat.cast_sum,report]
  split
  · rename_i b
    exact mul_nonneg_of_nonpos_of_nonpos b.le (sub_nonpos.mpr (Int.ofNat_le.mpr e))
  rename_i b
  exact mul_nonneg (not_lt.mp b) (sub_nonneg.mpr (Int.ofNat_le.mpr d))

inductive Rule where
  | M
  | E (j : Fin 5) (w : ℤ)
  | D (j : Fin 7)
  | N (j : Fin 5)
  | Z (j : Fin 5) (k : Fin 7)
  | T (i j k : Fin 7)
  | J (i : Fin 5) (j k : Fin 7)
  | H (j : Fin 5)
  | G (j : Fin 5)
  | A (i : Fin 5) (k : Fin 7)
  | V (i : Fin 5) (k : Fin 7) (w : ℤ)
  | P (j : Fin 5)
  | Q (j : Fin 5) (k : Fin 7)
  | L (j : Fin 5) (x y : ℕ)
  | R (j : Fin 5) (x y : ℕ)
  | S (j : Fin 5) (x y : ℕ)
  | U (j : Fin 5) (x y : ℕ)

def Rule.bill (B : Fin 7 → ℕ) (Z : Region) : Rule → Bill
  | .M => volume B
  | .E j w => times w (gapBill j)
  | .D j => feeBill B j
  | .N j => offBill B j (lift5 j)
  | .Z j k => offBill B j k
  | .T i j k => triBill B i j k
  | .J i j k => if j = k then fixed 0 else jointBill B i j k
  | .H j => highBill B j true
  | .G j => highBill B j false
  | .A i k => if k = 5 ∨ k = 6 then coverBill B i k else fixed 0
  | .V i k w => if k = 5 ∨ k = 6 then slotBill Z i k w else fixed 0
  | .P j => trimBill B j (lift5 j)
  | .Q j k => if k ≠ lift5 (j+2) ∧ k ≠ lift5 (j-2) then trimBill B j k else fixed 0
  | .L j x y => cutBill B j (x == 1) (y == 1) .left
  | .R j x y => cutBill B j (x == 1) (y == 1) .right
  | .S j x y => cutBill B j (x == 1) (y == 1) .first
  | .U j x y => cutBill B j (x == 1) (y == 1) .second

abbrev Weights := List (ℕ × Rule)

def combine (B : Fin 7 → ℕ) (Z : Region) : Weights → Bill
  | [] => fixed 0
  | (n,r) :: rest => times n (r.bill B Z) + combine B Z rest

lemma Marked.nonneg (h : Marked F U c P Q) {Z : Region} (a : inside (raw F U c P Q) Z)
    (r : Rule) : 0 ≤ (r.bill (sizes F U c P Q) Z).value F U c P Q := by
  cases r with
  | M => exact h.volume_ok
  | E j w => rw [Rule.bill,value_times,gap_ok,mul_zero]
  | D j => rw [Rule.bill,h.fee_value]; exact Nat.cast_nonneg _
  | N j => exact h.off_ok _ _
  | Z j k => exact h.off_ok _ _
  | T i j k => exact h.tri_ok _ _ _
  | J i j k =>
    rw [Rule.bill]
    split
    · rw [value_fixed]
    exact h.joint_ok _ _ _ (by assumption)
  | H j => exact h.high_ok _ _
  | G j => exact h.high_ok _ _
  | A i k =>
    rw [Rule.bill]
    split
    · exact h.cover_ok _ (by assumption)
    rw [value_fixed]
  | V i k w =>
    rw [Rule.bill]
    split
    · exact slot_ok a _ (by assumption) _
    rw [value_fixed]
  | P j =>
    exact h.trim_ok _ _ (fun n => (apart5 j).2.1 (lift_inj n))
      (fun n => (apart5 j).2.2.2.1 (lift_inj n))
  | Q j k =>
    rw [Rule.bill]
    split
    · rename_i t; exact h.trim_ok _ _ t.1 t.2
    rw [value_fixed]
  | L j x y => exact h.cut_ok _ _ _ _
  | R j x y => exact h.cut_ok _ _ _ _
  | S j x y => exact h.cut_ok _ _ _ _
  | U j x y => exact h.cut_ok _ _ _ _

lemma Marked.weighted (h : Marked F U c P Q) {Z : Region} (a : inside (raw F U c P Q) Z)
    (s : Weights) : 0 ≤ (combine (sizes F U c P Q) Z s).value F U c P Q := by
  induction s with
  | nil => rw [combine,value_fixed]
  | cons p l u =>
    obtain ⟨n,r⟩ := p
    rw [combine,value_add,value_times]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (h.nonneg a _)) u

def fitsPair (B : Fin 7 → ℕ) (Z : Region) (j k : Fin 7) (a b : ℕ) : Bool :=
  if a = 0 ∨ b = 0 then true else decide (a*b + (interval Z j k).1 ≤ B j * B k)

def sourceCap (Z : Region) (j k : Fin 7) (p : ℕ) :=
  if p = 0 then 0 else (interval Z j k).2

def localPairs (B : Fin 7 → ℕ) (Z : Region) (i : Fin 5) (o p q u v : ℕ) : Bool :=
  let j := lift5 i
  let l := lift5 (i+2)
  let r := lift5 (i-2)
  decide (B j - o ≤ (sourceCap Z j l p + sourceCap Z j r q) +
    (sourceCap Z j 5 u + sourceCap Z j 6 v)) &&
    fitsPair B Z j l o p && fitsPair B Z j r o q && fitsPair B Z l r p q &&
    fitsPair B Z j 5 o u && fitsPair B Z j 6 o v && fitsPair B Z l 5 p u &&
    fitsPair B Z l 6 p v && fitsPair B Z r 5 q u && fitsPair B Z r 6 q v &&
    fitsPair B Z 5 6 u v

lemma Marked.match_ok (h : Marked F U c P Q) {Z : Region}
    (a : inside (raw F U c P Q) Z) (j k : Fin 7) (x : Fin 23) :
    fitsPair (sizes F U c P Q) Z j k (hits F x (box F U c P Q j)) (hits F x (box F U c P Q k)) =
    true := by
  rw [fitsPair]
  split
  · rfl
  exact decide_eq_true (le_trans (Nat.add_le_add_left (h.edge_range a j k).1 _)
    (h.product_bound _ _ _))

lemma Marked.source_ok (h : Marked F U c P Q) {Z : Region}
    (a : inside (raw F U c P Q) Z) (j k : Fin 7) (p : ℕ) :
    (if p = 0 then 0 else matrix F U c P Q j k) ≤ sourceCap Z j k p := by
  rw [sourceCap]
  split
  · exact le_rfl
  exact (h.edge_range a _ _).2

lemma Marked.pairs_ok (h : Marked F U c P Q) {Z : Region} (a : inside (raw F U c P Q) Z)
    (hx : x ∈ twins F c i) :
    localPairs (sizes F U c P Q) Z i (hits F x (singles F U c i))
      (hits F x (singles F U c (i+2))) (hits F x (singles F U c (i-2))) (hits F x P)
      (hits F x Q) = true := by
  have u := h.crossBound hx
  have d := h.picked x (singles F U c i)
  have f (j : Fin 5) : box F U c P Q (lift5 j) = singles F U c j := seven_at _ _ _ _
  have g : box F U c P Q 5 = P := rfl
  have t : box F U c P Q 6 = Q := rfl
  have ok := h.match_ok a
  have b := h.source_ok a (lift5 i)
  simp only [localPairs,Bool.and_eq_true,decide_eq_true_eq]
  have z := b (lift5 (i+2)) (hits F x (singles F U c (i+2)))
  have y := b (lift5 (i-2)) (hits F x (singles F U c (i-2)))
  have l := b 5 (hits F x P)
  have r := b 6 (hits F x Q)
  simp only [matrix,f,g,t] at z y l r
  have w := le_trans u (Nat.add_le_add (Nat.add_le_add z y) (le_trans d (Nat.add_le_add l r)))
  have v := congrArg card (f i)
  have m : sizes F U c P Q (lift5 i) = (singles F U c i).card := v
  rw [m]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · simpa only [f] using ok (lift5 i) (lift5 (i+2)) x
  · simpa only [f] using ok (lift5 i) (lift5 (i-2)) x
  · simpa only [f] using ok (lift5 (i+2)) (lift5 (i-2)) x
  · simpa only [f,g] using ok (lift5 i) 5 x
  · simpa only [f,t] using ok (lift5 i) 6 x
  · simpa only [f,g] using ok (lift5 (i+2)) 5 x
  · simpa only [f,t] using ok (lift5 (i+2)) 6 x
  · simpa only [f,g] using ok (lift5 (i-2)) 5 x
  · simpa only [f,t] using ok (lift5 (i-2)) 6 x
  · simpa only [g,t] using ok 5 6 x

def defic (B : Fin 7 → ℕ) (i : Fin 5) (o p q u v m n : ℕ) :=
  m + n + (B (lift5 i) - o) - (p + q + (u + v))

def feasible (B : Fin 7 → ℕ) (i : Fin 5) (o p q u v m n : ℕ) : Bool :=
  let w := B (lift5 i) - o
  let d := defic B i o p q u v m n
  let l := B (lift5 (i+2))
  let r := B (lift5 (i-2))
  decide (p ≤ m+w ∧ q ≤ n+w ∧ p+q+(u+v) ≤ m+n+w ∧ d ≤ 5 ∧
    (d = 0 → w ≤ u+v ∧ (w = u+v → l^2 + r^2 ≤ (l-p+n)^2 + (r-q+m)^2)))

def makeRow (B : Fin 7 → ℕ) (i : Fin 5) (o p q u v m n : ℕ) : Row :=
  ⟨seven (variablesAt i o p q) u v,m,n,defic B i o p q u v m n⟩

lemma Marked.defic_eq (h : Marked F U c P Q) (hx : x ∈ twins F c i) :
    defic (sizes F U c P Q) i (hits F x (singles F U c i))
      (hits F x (singles F U c (i+2))) (hits F x (singles F U c (i-2)))
      (hits F x P) (hits F x Q)
      (missing F x (twins F c (i-1))) (missing F x (twins F c (i+1))) = 8 - F.degree x := by
  have a := h.identity hx
  rw [← h.coverZ,hit_join F x h.dis] at a
  rw [defic,sizes,box,seven_at]
  unfold missing at a ⊢
  omega

lemma Marked.feasible_ok (h : Marked F U c P Q) (hx : x ∈ twins F c i) :
    feasible (sizes F U c P Q) i (hits F x (singles F U c i))
      (hits F x (singles F U c (i+2))) (hits F x (singles F U c (i-2)))
      (hits F x P) (hits F x Q)
      (missing F x (twins F c (i-1))) (missing F x (twins F c (i+1))) = true := by
  have a := h.identity hx
  have b : hits F x (noneOn F U) = hits F x P + hits F x Q := by
    rw [← h.coverZ,hit_join F x h.dis]
  simp only [feasible,h.defic_eq hx,sizes,box,seven_at,← b,decide_eq_true_eq]
  refine ⟨h.hallL hx,h.hallR hx,?_,?_,?_⟩
  · rw [a]; omega
  · have := (h.low x).1
    omega
  intro p
  have d : F.degree x = 8 := by have := h.top x; omega
  exact ⟨h.replace_bound hx d,h.optimal hx d⟩

def validSlot (B : Fin 7 → ℕ) (Z : Region) (i : Fin 5) (k : Fin 7) (u : ℕ) :=
  if u = 0 then decide ((Z k (lift5 i)).1 < width B i - 1)
  else decide (0 < (Z k (lift5 i)).2)

lemma Marked.slot_ok (h : Marked F U c P Q) {Z : Region} (b : inside (raw F U c P Q) Z)
    (hx : x ∈ twins F c i) (n : x ≠ c i) {k : Fin 7} (p : k = 5 ∨ k = 6) :
    validSlot (sizes F U c P Q) Z i k (hits F x (box F U c P Q k)) = true := by
  obtain ⟨d,e⟩ := slot_range b i p
  rw [validSlot,h.width_eq]
  split
  · rename_i z
    apply decide_eq_true
    by_contra! u
    have := h.slot_one p hx n (u.trans d)
    omega
  rename_i g
  exact decide_eq_true (lt_of_lt_of_le (Nat.pos_of_ne_zero g)
    ((term_le_sum (f := fun y => hits F y (box F U c P Q k)) hx).trans e))

def minMiss (Z : Region) (j : Fin 5) (u v : ℕ) :=
  max (if u = 0 then 0 else (Z 5 (lift5 j)).1) (if v = 0 then 0 else (Z 6 (lift5 j)).1)

def maxMiss (B : Fin 7 → ℕ) (Z : Region) (j : Fin 5) (u v p : ℕ) :=
  if p = 0 then min (width B j - 1)
    ((if u = 0 then 0 else (Z 5 (lift5 j)).2) + (if v = 0 then 0 else (Z 6 (lift5 j)).2))
  else width B j - 1

lemma Marked.lo_miss (h : Marked F U c P Q) {Z : Region} (b : inside (raw F U c P Q) Z)
    (x : Fin 23) (j : Fin 5) :
    minMiss Z j (hits F x P) (hits F x Q) ≤ missing F x (twins F c j) := by
  rw [minMiss]
  apply max_le
  · split
    · exact Nat.zero_le _
    rename_i d
    exact (slot_range b j (Or.inl rfl)).1.trans (from_slot F x (Nat.pos_of_ne_zero d)
      h.pCard _ h.tf)
  split
  · exact Nat.zero_le _
  rename_i d
  exact (slot_range b j (Or.inr rfl)).1.trans (from_slot F x (Nat.pos_of_ne_zero d)
    h.qCard _ h.tf)

lemma Marked.hi_miss (h : Marked F U c P Q) {Z : Region} (b : inside (raw F U c P Q) Z)
    (hx : x ∈ twins F c i) (e : j = i-1 ∨ j = i+1)
    (d : missing F x (twins F c j) < twinCount F c j) :
    missing F x (twins F c j) ≤ maxMiss (sizes F U c P Q) Z j (hits F x P) (hits F x Q)
      (hits F x (singles F U c (if j = i-1 then i+2 else i-2))) := by
  rw [maxMiss,h.width_eq]
  by_cases k : hits F x (singles F U c (if j = i-1 then i+2 else i-2)) = 0
  · rw [if_pos k]
    refine le_min (Nat.le_sub_one_of_lt d) ((h.supply hx e k).trans
      ((h.picked x _).trans (Nat.add_le_add ?_ ?_)))
    · split
      · exact le_rfl
      exact (slot_range b j (Or.inl rfl)).2
    split
    · exact le_rfl
    exact (slot_range b j (Or.inr rfl)).2
  rw [if_neg k]
  exact Nat.le_sub_one_of_lt d

/- These bounded tests use only natural numbers and integers.
   A supplied upper bound is checked on every allowable row. -/
def through (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => f (n+1) && through f n

lemma through_le {f : ℕ → Bool} {a b : ℕ} (p : through f b = true) (g : a ≤ b) : f a = true := by
  induction b with
  | zero => rw [Nat.eq_zero_of_le_zero g]; exact p
  | succ b ih =>
    rw [through,Bool.and_eq_true] at p
    rcases Nat.eq_or_lt_of_le g with a|a
    · rw [a,p.1]
    exact ih p.2 (Nat.le_of_lt_succ a)

def between (lo hi : ℕ) (g : ℕ → Bool) :=
  if lo ≤ hi then through (fun i => g (lo+i)) (hi-lo) else true

lemma between_ok {f : ℕ → Bool} {a b k : ℕ} (p : between a b f = true)
    (u : a ≤ k) (v : k ≤ b) : f k = true := by
  rw [between,if_pos (u.trans v)] at p
  have t := through_le (a := k-a) p (by omega)
  rwa [Nat.add_sub_of_le u] at t

def testRow (B : Fin 7 → ℕ) (Z : Region) (i : Fin 5) (g : Row → ℤ) (bound : ℤ) : Bool :=
  through (fun u => if validSlot B Z i 5 u then
    through (fun v => if validSlot B Z i 6 v then
      through (fun o => through (fun p => through (fun q =>
        if localPairs B Z i o p q u v then
          between (minMiss Z (i-1) u v) (maxMiss B Z (i-1) u v p) (fun m =>
          between (minMiss Z (i+1) u v) (maxMiss B Z (i+1) u v q) (fun n =>
            if feasible B i o p q u v m n then decide (g (makeRow B i o p q u v m n) ≤ bound)
            else true))
        else true) (B (lift5 (i-2)))) (B (lift5 (i+2)))) (B (lift5 i))
    else true) (B 6)
  else true) (B 5)

lemma Marked.row_checked (h : Marked F U c P Q) {Z : Region} (b : inside (raw F U c P Q) Z)
    (hx : x ∈ twins F c i) (ne : x ≠ c i) {g : Row → ℤ} {bound : ℤ}
    (t : testRow (sizes F U c P Q) Z i g bound = true) :
    g (report F U c P Q i x) ≤ bound := by
  have l := h.hi_miss b hx (Or.inl rfl) (h.hasLeft hx)
  have r := h.hi_miss b hx (Or.inr rfl) (h.hasRight hx)
  rw [if_pos rfl] at l
  rw [if_neg (apart5 i).2.2.2.2.2.1] at r
  have p := h.slot_ok b hx ne (k := 5) (Or.inl rfl)
  have q := h.slot_ok b hx ne (k := 6) (Or.inr rfl)
  rw [show box F U c P Q 5 = P by rfl] at p
  rw [show box F U c P Q 6 = Q by rfl] at q
  rw [testRow] at t
  have e := through_le t (hits_le F x P)
  rw [if_pos p] at e
  have f := through_le e (hits_le F x Q)
  rw [if_pos q] at f
  have z (j : Fin 5) : hits F x (singles F U c j) ≤ sizes F U c P Q (lift5 j) := by
    rw [sizes,box,seven_at]; exact hits_le F _ _
  have g₀ := through_le f (z i)
  have g₁ := through_le g₀ (z (i+2))
  have g₂ := through_le g₁ (z (i-2))
  rw [if_pos (h.pairs_ok b hx)] at g₂
  have g₃ := between_ok g₂ (h.lo_miss b x (i-1)) l
  have g₄ := between_ok g₃ (h.lo_miss b x (i+1)) r
  rw [if_pos (h.feasible_ok hx),decide_eq_true_eq,makeRow,h.defic_eq hx,← h.variables hx] at g₄
  exact g₄

def addFive (f : Fin 5 → ℤ) := f 0 + (f 1 + (f 2 + (f 3 + f 4)))

lemma addFive_eq (f : Fin 5 → ℤ) : addFive f = ∑ i, f i := (sum5 f).symm

def testAll (f : Fin 5 → Bool) := f 0 && f 1 && f 2 && f 3 && f 4

lemma testAll_ok {f : Fin 5 → Bool} (g : testAll f = true) (i : Fin 5) : f i = true := by
  simp only [testAll,Bool.and_eq_true] at g
  obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := g
  fin_cases i <;> assumption

def rowCap (B : Fin 7 → ℕ) (p : Bill) (bounds : Fin 5 → ℤ) (i : Fin 5) :=
  p.score i (firstRow B i) + ((width B i - 1 : ℕ) : ℤ) * bounds i

def crossCap (_B : Fin 7 → ℕ) (z : Region) (p : Bill) (j k : Fin 7) :=
  let w := p.coef j k
  let e := interval z j k
  max (w * (e.1 : ℤ)) (w * (e.2 : ℤ))

def addSeven (g : Fin 7 → ℤ) := addFive (fun i => g (lift5 i)) + g 5 + g 6

lemma addSeven_eq (g : Fin 7 → ℤ) : addSeven g = ∑ i, g i := by
  rw [addSeven,addFive_eq,sum7]

def upper (B : Fin 7 → ℕ) (z : Region) (p : Bill) (bounds : Fin 5 → ℤ) :=
  p.fixed + addSeven (fun j => addSeven (crossCap B z p j)) + addFive (rowCap B p bounds)

def checked (B : Fin 7 → ℕ) (z : Region) (s : Weights) (bounds : Fin 5 → ℤ) :=
  let p := combine B z s
  decide (upper B z p bounds < 0) && testAll (fun i => testRow B z i (p.score i) (bounds i))

lemma Marked.row_cap (h : Marked F U c P Q) {z : Region} (b : inside (raw F U c P Q) z)
    (p : Bill) (bounds : Fin 5 → ℤ) (i : Fin 5)
    (test : testRow (sizes F U c P Q) z i (p.score i) (bounds i) = true) :
    (∑ x ∈ twins F c i, p.score i (report F U c P Q i x)) ≤ rowCap (sizes F U c P Q) p bounds i := by
  rw [rowCap,h.width_eq,← h.first,← add_sum_erase _ _ (h.anchor i)]
  refine add_le_add_right ?_ _
  have g : (∑ x ∈ (twins F c i).erase (c i), p.score i (report F U c P Q i x)) ≤
      ∑ _x ∈ (twins F c i).erase (c i), bounds i := by
    refine sum_le_sum fun x hx => ?_
    exact h.row_checked b (mem_erase.mp hx).2 (mem_erase.mp hx).1 test
  rw [sum_const,card_erase_of_mem (h.anchor i),nsmul_eq_mul] at g
  exact g

lemma Marked.cross_cap (h : Marked F U c P Q) {z : Region} (b : inside (raw F U c P Q) z) (p : Bill) (j k : Fin 7) :
    p.coef j k * matrix F U c P Q j k ≤ crossCap (sizes F U c P Q) z p j k := by
  obtain ⟨u,v⟩ := h.edge_range b j k
  rcases le_total (p.coef j k) 0 with n|n
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr u) n)
  exact le_max_of_le_right (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr v) n)

lemma Marked.refute (h : Marked F U c P Q) {B : Fin 7 → ℕ} (e : sizes F U c P Q = B)
    {l : Limits} (k : withinBox (raw F U c P Q) l) {s : Weights} {bounds : Fin 5 → ℤ}
    (t : checked B (ranges B l) s bounds = true) : False := by
  subst B
  have b := ranges_ok h.initial_ok k
  let p := combine (sizes F U c P Q) (ranges (sizes F U c P Q) l) s
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at t
  apply (not_lt_of_ge (le_trans (h.weighted b s) ?_)) t.1
  simp only [Bill.value,upper,addSeven_eq,addFive_eq]
  refine add_le_add (add_le_add le_rfl (sum_le_sum fun j _ => sum_le_sum fun k _ => ?_))
    (sum_le_sum fun i _ => ?_)
  · exact h.cross_cap b p j k
  exact h.row_cap b p bounds i (testAll_ok t.2 i)

def vec {α : Type} (a b d e f : α) (i : Fin 5) : α :=
  if i = 0 then a else if i = 1 then b else if i = 2 then d else if i = 3 then e else f

lemma vec_eq {α : Type} (B : Fin 5 → α) :
    B = vec (B 0) (B 1) (B 2) (B 3) (B 4) := by
  funext i
  fin_cases i <;> rfl

def shape (a b d e f g h : ℕ) := seven (vec a b d e f) g h

def certTest (B : Fin 7 → ℕ) (l : Limits) (s : Weights) (caps : Fin 5 → ℤ) :=
  checked B (ranges B l) s caps

set_option maxHeartbeats 4000000 in
lemma cert0 : certTest (shape 1 1 1 1 0 1 0) [(1,5,1,1),(3,5,1,1),(5,1,1,2)]
    [(1,.M),(1,.E 0 (-23)),(1,.E 2 11),(1,.E 3 12),(1,.E 4 45),(34,.D 2),
     (12,.D 5),(11,.J 3 0 1),(9,.J 0 0 2),(15,.J 3 0 3),(4,.J 0 2 5),(48,.T 0 3 5),
     (57,.T 1 3 5),(16,.S 0 1 0),(7,.L 1 1 0),(6,.S 1 1 0),(15,.S 3 1 0),(16,.R 4 1 0),
     (8,.P 0),(9,.P 1),(8,.P 2),(11,.Q 2 5),(9,.P 3)]
    (vec 7 21 (-33) 26 1) = true := by decide +kernel

def Blocked (B : Fin 7 → ℕ) (l : Limits) :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (P Q : Finset (Fin 23)), Marked F U c P Q →
    sizes F U c P Q = B → withinBox (raw F U c P Q) l → False

abbrev Book (B : Fin 7 → ℕ) := List {l : Limits // Blocked B l}

def verified (B : Fin 7 → ℕ) (l : Limits) (s : Weights) (bounds : Fin 5 → ℤ)
    (test : certTest B l s bounds = true) : {v : Limits // Blocked B v} :=
  ⟨l,fun _ _ _ _ _ _ h e k => h.refute e k test⟩

/- Rotations and reversals preserve the class construction.
   The maximum is taken only among labelings of this same cycle. -/
def orient (j : Fin 5) (m : Bool) (i : Fin 5) := if m then j+i else j-i

lemma orient_inj (j : Fin 5) (m : Bool) : Function.Injective (orient j m) := by
  intro i k
  cases m <;> simp [orient]

lemma Rim.renumber (h : Rim F U c) (j : Fin 5) (m : Bool) : Rim F U (c ∘ orient j m) where
  toBase := h.toBase
  mem _ := h.mem _
  inj := h.inj.comp (orient_inj _ _)
  step i := by
    cases m
    · have a := (h.step (j-(i+1))).symm
      rw [(show ∀ u v : Fin 5, u-(v+1)+1 = u-v by decide) j i] at a
      exact a
    have a := h.step (j+i)
    rw [add_assoc] at a
    exact a

def rank5 (b : Fin 5 → ℕ) :=
  (((b 0 * 7 + b 1) * 7 + b 2) * 7 + b 3) * 7 + b 4

def largest (b : Fin 5 → ℕ) : Bool :=
  testAll fun j => decide (rank5 (b ∘ orient j true) ≤ rank5 b ∧
    rank5 (b ∘ orient j false) ≤ rank5 b)

lemma all_ok {g : Fin 5 → Bool} (h : ∀ i, g i = true) : testAll g = true := by
  simp only [testAll,h,Bool.and_self]

lemma Rim.maximal (h : Rim F U c) :
    ∃ k, Rim F U k ∧ largest (singleCount F U k) = true := by
  let L := univ.filter (fun k : Fin 5 → Fin 23 => Rim F U k)
  have p : c ∈ L := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨k,s,t⟩ := exists_max_image L (fun k => rank5 (singleCount F U k)) ⟨_,p⟩
  have a : Rim F U k := (mem_filter.mp s).2
  refine ⟨k,a,all_ok (fun i => decide_eq_true ?_)⟩
  exact ⟨t _ (mem_filter.mpr ⟨mem_univ _,a.renumber i true⟩),
    t _ (mem_filter.mpr ⟨mem_univ _,a.renumber i false⟩)⟩

def profiles (n : ℕ) (g : (Fin 5 → ℕ) → Bool) : Bool :=
  through (fun i => through (fun j => through (fun k => through (fun l =>
    g (vec i j k l (n-i-j-k-l))) (n-i-j-k)) (n-i-j)) (n-i)) n

lemma profiles_ok {n : ℕ} {g : (Fin 5 → ℕ) → Bool} (test : profiles n g = true)
    (b : Fin 5 → ℕ) (s : (∑ i, b i) = n) : g b = true := by
  rw [sum5] at s
  rw [profiles] at test
  have a := through_le (a := b 0) test (by omega)
  have d := through_le (a := b 1) a (by omega)
  have e := through_le (a := b 2) d (by omega)
  have f := through_le (a := b 3) e (by omega)
  rw [show n-b 0-b 1-b 2-b 3 = b 4 by omega,← vec_eq] at f
  exact f

/- The two slots can be exchanged independently of the dihedral
   action. The index map here goes from the certificate to the graph. -/
def perm7 (j : Fin 5) (m r : Bool) :=
  seven (lift5 ∘ orient j m) (if r then 6 else 5) (if r then 5 else 6)

def flipSlot (P Q : Finset (Fin 23)) (r : Bool) := if r then Q else P

lemma Marked.relabeled (h : Marked F U c P Q) (j : Fin 5) (m r : Bool) :
    Marked F U (c ∘ orient j m) (flipSlot P Q r) (flipSlot Q P r) := by
  cases r
  · exact ⟨h.renumber _ _,h.coverZ,h.dis,h.pCard,h.qCard⟩
  exact ⟨h.renumber _ _,(union_comm _ _).trans h.coverZ,h.dis.symm,h.qCard,h.pCard⟩

lemma twin_rotate (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (j : Fin 5) (m : Bool) (i : Fin 5) :
    twins F (c ∘ orient j m) i = twins F c (orient j m i) := by
  ext x
  simp only [mem_twins,Function.comp_apply]
  cases m
  · rw [(show ∀ j i : Fin 5, orient j false (i-1) = orient j false i + 1 by decide) j i,
        (show ∀ j i : Fin 5, orient j false (i+1) = orient j false i - 1 by decide) j i,and_comm]
  rw [(show ∀ j i : Fin 5, orient j true (i-1) = orient j true i - 1 by decide) j i,
      (show ∀ j i : Fin 5, orient j true (i+1) = orient j true i + 1 by decide) j i]

lemma box_rotate (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (P Q : Finset (Fin 23)) (j : Fin 5) (m r : Bool) (k : Fin 7) :
    box F U (c ∘ orient j m) (flipSlot P Q r) (flipSlot Q P r) k =
      box F U c P Q (perm7 j m r k) := by
  rcases cases7 k with ⟨i,rfl⟩|rfl|rfl
  · simp only [perm7,box,seven_at,Function.comp_apply]
    rfl
  · cases r <;> rfl
  cases r <;> rfl

lemma slot_perm (j : Fin 5) (m r : Bool) {k : Fin 7} (a : 5 ≤ k) :
    perm7 j m r k = 5 ∨ perm7 j m r k = 6 := by
  rcases (show ∀ k : Fin 7, 5 ≤ k → k = 5 ∨ k = 6 by decide) _ a with rfl|rfl <;>
    cases r <;> first | exact Or.inl rfl | exact Or.inr rfl

def permInterval (Z : Region) (j : Fin 5) (m r : Bool) (u v : Fin 7) : ℕ × ℕ :=
  if u < v then interval Z (perm7 j m r u) (perm7 j m r v)
  else if 5 ≤ u ∧ v < 5 then Z (perm7 j m r u) (lift5 (orient j m (down v))) else (0,0)

lemma Marked.moved (h : Marked F U c P Q) {Z : Region} (b : inside (raw F U c P Q) Z)
    (j : Fin 5) (m r : Bool) :
    inside (raw F U (c ∘ orient j m) (flipSlot P Q r) (flipSlot Q P r)) (permInterval Z j m r) := by
  intro u v
  simp only [raw,permInterval]
  split
  · simp only [matrix,box_rotate]
    exact h.edge_range b _ _
  split
  · rename_i e
    simp only [slotTotal,twin_rotate,box_rotate]
    exact slot_range b _ (slot_perm j m r e.1)
  exact ⟨le_rfl,le_rfl⟩

/- Cover all possible integral edge tables by bisections. At each
   leaf check that the indicated certificate applies to the whole
   region, after a symmetry that preserves the seven cardinalities. -/
inductive Tree where
  | leaf (n : ℕ) (j : Fin 5) (m r : Bool)
  | cut (u v : Fin 7) (t : ℕ) (l r : Tree)

def kept (B : Fin 7 → ℕ) (j : Fin 5) (m r : Bool) :=
  let check := fun i => decide (B (perm7 j m r i) = B i)
  testAll (check ∘ lift5) && check 5 && check 6

lemma keep_sizes {B : Fin 7 → ℕ} (a : sizes F U c P Q = B)
    {j : Fin 5} {m r : Bool} (k : kept B j m r = true) :
    sizes F U (c ∘ orient j m) (flipSlot P Q r) (flipSlot Q P r) = B := by
  simp only [kept,Bool.and_eq_true,decide_eq_true_eq] at k
  funext i
  rw [sizes,box_rotate]
  change sizes F U c P Q (perm7 j m r i) = _
  rw [a]
  rcases cases7 i with ⟨i,rfl⟩|rfl|rfl
  · exact of_decide_eq_true (testAll_ok k.1.1 i)
  · exact k.1.2
  exact k.2

def contained (Z : Region) (l : Limits) :=
  l.all fun p => decide (p.2.2.1 ≤ (Z p.1 p.2.1).1 ∧ (Z p.1 p.2.1).2 ≤ p.2.2.2)

lemma contained_ok {Z : Region} {f : Data} {l : Limits} (a : inside f Z) (t : contained Z l = true) :
    withinBox f l := by
  intro j k u v b
  rw [contained,List.all_eq_true] at t
  have e : u ≤ (Z j k).1 ∧ (Z j k).2 ≤ v := of_decide_eq_true (t _ b)
  exact ⟨e.1.trans (a j k).1,(a j k).2.trans e.2⟩

def covers {B : Fin 7 → ℕ} (book : Book B) (Z : Region) : Tree → Bool
  | .leaf n j m r =>
    match book[n]? with
    | none => false
    | some p => kept B j m r && contained (permInterval Z j m r) p.val
  | .cut u v t l r =>
    covers book (patch Z u v (Z u v).1 t) l &&
    covers book (patch Z u v (t+1) (Z u v).2) r

lemma branch {f : Data} {Z : Region} (b : inside f Z) (u v : Fin 7) (t : ℕ) :
    inside f (patch Z u v (Z u v).1 t) ∨ inside f (patch Z u v (t+1) (Z u v).2) := by
  rcases le_or_gt (f u v) t with a|a
  · left
    intro j k
    simp only [patch]
    split
    · rename_i e; obtain ⟨rfl,rfl⟩ := e
      exact ⟨(b _ _).1,a⟩
    exact b _ _
  right
  intro j k
  simp only [patch]
  split
  · rename_i e; obtain ⟨rfl,rfl⟩ := e
    exact ⟨a,(b _ _).2⟩
  exact b _ _

lemma Marked.covered (h : Marked F U c P Q) {B : Fin 7 → ℕ} (a : sizes F U c P Q = B)
    {book : Book B} {Z : Region} (b : inside (raw F U c P Q) Z)
    {t : Tree} (p : covers book Z t = true) : False := by
  induction t generalizing Z with
  | leaf n j m r =>
    rw [covers] at p
    split at p
    · contradiction
    rename_i entry _
    rw [Bool.and_eq_true] at p
    exact entry.property _ _ _ _ _ (h.relabeled j m r) (keep_sizes a p.1)
      (contained_ok (h.moved b j m r) p.2)
  | cut u v q l r ihl ihr =>
    rw [covers,Bool.and_eq_true] at p
    exact (branch b u v q).elim (fun k => ihl k p.1) (fun k => ihr k p.2)

lemma exclusion {B : Fin 7 → ℕ} {book : Book B} {t : Tree}
    (p : covers book (initial B) t = true) : Blocked B [] := by
  intro F inst U c P Q h a _
  exact h.covered a (a ▸ h.initial_ok) p

set_option maxHeartbeats 32000000 in
def vol0 : Book (shape 1 1 1 1 0 1 0) :=
  [verified (shape 1 1 1 1 0 1 0) [(1,5,1,1),(3,5,1,1),(5,1,1,2)]
    [(1,.M),(1,.E 0 (-23)),(1,.E 2 11),(1,.E 3 12),(1,.E 4 45),(34,.D 2),
     (12,.D 5),(11,.J 3 0 1),(9,.J 0 0 2),(15,.J 3 0 3),(4,.J 0 2 5),(48,.T 0 3 5),
     (57,.T 1 3 5),(16,.S 0 1 0),(7,.L 1 1 0),(6,.S 1 1 0),(15,.S 3 1 0),(16,.R 4 1 0),
     (8,.P 0),(9,.P 1),(8,.P 2),(11,.Q 2 5),(9,.P 3)]
    (vec 7 21 (-33) 26 1) cert0,
   verified (shape 1 1 1 1 0 1 0) [(0,3,0,0),(1,3,1,1),(2,5,0,0),(5,2,1,2)]
    [(8,.M),(1,.E 0 34),(1,.E 2 16),(1,.E 4 (-46)),(74,.D 5),(1,.V 2 5 22),
     (18,.N 1),(38,.N 2),(20,.J 0 0 2),(16,.J 2 0 2),(11,.J 0 0 5),(7,.J 3 1 5),
     (10,.T 0 1 2),(31,.T 1 2 3),(27,.R 0 0 0),(8,.S 1 1 0),(8,.S 2 1 0),(9,.S 3 1 0),
     (31,.L 4 0 0),(10,.L 4 1 0),(33,.P 0),(16,.P 1),(16,.P 2),(18,.P 3)]
    (vec 8 9 8 8 0) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,0,0),(0,3,0,0),(0,5,0,0),(2,5,1,1)]
    [(1,.E 0 10),(1,.E 3 4),(28,.D 5),(3,.J 3 0 1),(8,.J 1 1 3),(8,.J 3 1 3),
     (32,.T 1 2 5),(30,.T 2 3 5),(4,.R 0 0 0),(12,.S 0 1 0),(2,.R 1 0 0),(2,.R 1 1 0),
     (4,.S 1 1 0),(7,.L 2 1 0),(1,.S 2 1 0),(4,.R 3 0 0),(4,.L 4 0 0),(12,.S 4 1 0),
     (11,.P 0),(16,.P 1),(8,.P 2),(16,.P 3)]
    (vec 16 16 1 0 0) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,0,0),(1,3,0,0),(1,5,0,0),(3,5,1,1),(5,1,1,2)]
    [(1,.E 1 6),(1,.E 2 5),(1,.E 3 (-5)),(1,.E 4 15),(10,.D 2),(22,.D 5),
     (1,.V 1 5 28),(9,.J 3 0 1),(16,.T 0 3 5),(10,.T 2 3 5),(10,.S 0 1 0),(3,.L 1 1 0),
     (7,.S 1 1 0),(5,.S 2 1 0),(9,.L 3 0 0),(4,.R 3 1 0),(7,.L 4 0 0),(11,.P 0),
     (10,.P 1),(10,.P 2)]
    (vec 12 26 (-9) 0 0) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol4 : Book (shape 1 1 1 1 0 1 0) :=
  [verified (shape 1 1 1 1 0 1 0) [(0,5,0,0),(1,5,1,1),(2,5,0,0),(5,2,1,2)]
    [(8,.M),(1,.E 0 66),(1,.E 2 81),(1,.E 4 16),(59,.D 3),(20,.J 0 0 2),
     (52,.J 2 0 2),(40,.J 0 0 3),(32,.J 4 1 2),(32,.T 0 1 2),(88,.T 0 1 3),(109,.T 1 3 5),
     (22,.R 0 0 0),(14,.L 1 1 0),(27,.S 1 1 0),(11,.L 2 0 0),(16,.S 2 1 0),(52,.S 3 1 0),
     (18,.R 4 0 0),(38,.S 4 1 0),(71,.P 0),(41,.P 1),(51,.P 2),(46,.Q 2 5),
     (32,.P 3),(44,.Q 4 5)]
    (vec 8 9 11 (-51) 0) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,0,0),(0,5,1,1),(1,3,1,1),(2,5,0,0),(5,2,1,2)]
    [(1,.E 0 31),(1,.E 1 13),(1,.E 2 14),(1,.E 4 (-57)),(41,.D 5),(14,.J 4 1 5),
     (41,.T 0 1 3),(58,.T 0 3 5),(61,.T 1 2 3),(18,.R 0 0 0),(13,.S 0 1 0),(13,.S 1 1 0),
     (15,.S 2 1 0),(21,.S 3 1 0),(14,.L 4 0 0),(17,.L 4 1 0),(27,.P 0),(30,.P 1),
     (31,.P 2),(23,.P 3)]
    (vec 27 0 23 1 1) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,0,0),(0,3,1,1),(0,5,0,0),(2,5,1,1),(5,1,0,0)]
    [(18,.M),(1,.E 0 284),(1,.E 1 (-9)),(1,.E 2 86),(1,.E 3 88),(12,.J 4 1 2),
     (121,.J 1 1 3),(44,.J 3 1 3),(22,.J 0 3 5),(42,.J 3 3 5),(36,.T 0 1 3),(285,.T 1 2 5),
     (214,.T 2 3 5),(5,.R 0 0 0),(84,.S 0 1 0),(61,.S 1 1 0),(90,.R 2 0 0),(19,.L 2 1 0),
     (22,.S 2 1 0),(43,.L 4 1 0),(101,.R 4 1 0),(144,.P 0),(67,.Q 0 5),(108,.P 1),
     (44,.Q 1 5),(19,.P 2),(137,.P 3)]
    (vec 69 19 20 20 216) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,1,1),(1,3,1,1),(3,5,1,1),(5,1,1,2)]
    [(18,.M),(1,.E 0 67),(1,.E 1 10),(1,.E 2 26),(1,.E 3 (-17)),(1,.E 4 42),
     (65,.D 5),(1,.V 1 5 54),(34,.J 4 1 2),(11,.J 0 2 5),(15,.T 0 1 2),(59,.T 0 1 3),
     (92,.T 0 2 3),(65,.T 0 3 5),(127,.T 1 3 5),(19,.R 0 1 0),(9,.S 0 1 0),(8,.S 1 1 0),
     (8,.S 2 1 0),(19,.L 3 0 0),(23,.L 4 0 0),(20,.R 4 1 0),(35,.P 0),(27,.P 1),
     (7,.Q 1 5),(36,.P 2),(7,.P 3)]
    (vec 19 80 19 19 1) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,0,0),(0,5,1,1),(5,1,0,0),(5,2,0,0)]
    [(1,.E 0 (-12)),(1,.E 2 8),(1,.E 3 3),(54,.D 2),(12,.J 3 0 3),(35,.J 1 1 3),
     (14,.J 4 1 5),(26,.T 0 1 5),(93,.T 0 3 5),(6,.L 0 0 0),(20,.R 0 1 0),(6,.L 1 0 0),
     (8,.S 1 1 0),(8,.S 2 1 0),(13,.L 3 1 0),(27,.L 4 1 0),(14,.P 0),(14,.P 1),
     (5,.P 2),(21,.Q 2 5),(27,.P 3)]
    (vec 0 1 (-54) 54 0) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,0,0),(0,5,0,0),(2,5,1,1),(5,1,1,2),(5,2,1,2)]
    [(4,.M),(1,.E 0 38),(1,.E 2 25),(1,.E 3 (-2)),(2,.D 1),(14,.D 5),
     (3,.J 3 0 1),(18,.J 0 0 3),(28,.J 3 0 3),(38,.J 1 1 3),(8,.J 3 1 3),(3,.J 1 1 5),
     (10,.J 3 1 5),(31,.J 1 3 5),(91,.T 1 2 5),(50,.T 2 3 5),(21,.L 0 1 0),(2,.L 1 0 0),
     (8,.R 1 0 0),(14,.S 1 1 0),(5,.R 2 1 0),(16,.S 2 1 0),(2,.R 3 1 0),(16,.L 4 0 0),
     (11,.R 4 1 0),(17,.S 4 1 0),(38,.P 0),(28,.P 1),(14,.Q 1 5),(22,.P 2),
     (36,.P 3)]
    (vec 10 26 4 6 0) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,0,0),(0,5,1,1),(1,5,0,0),(5,1,1,2),(5,2,0,0)]
    [(1,.E 0 1),(1,.E 1 2),(2,.D 2),(2,.J 1 1 3),(1,.J 0 2 3),(2,.T 0 1 3),
     (6,.T 0 3 5),(2,.R 0 1 0),(2,.S 2 1 0),(1,.L 3 1 0),(1,.L 4 1 0),(1,.P 0),
     (2,.P 1),(2,.Q 1 5),(1,.P 3),(1,.Q 3 5)]
    (vec 0 1 (-2) 0 0) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,0,0),(0,5,0,0),(1,3,1,1),(1,5,0,0),(2,5,0,0),(5,1,1,2),(5,2,1,2)]
    [(33,.M),(1,.E 0 90),(1,.E 1 (-6)),(1,.E 2 79),(1,.E 3 (-48)),(1,.E 4 (-86)),
     (36,.D 0),(107,.D 5),(98,.J 0 0 3),(46,.J 4 1 2),(85,.J 1 3 5),(38,.T 0 1 3),
     (144,.T 1 2 3),(39,.R 0 0 0),(1,.L 1 1 0),(38,.S 1 1 0),(30,.S 2 1 0),(4,.S 3 1 0),
     (72,.L 4 0 0),(27,.L 4 1 0),(9,.S 4 1 0),(90,.P 0),(13,.Q 0 5),(44,.P 1),
     (6,.Q 1 5),(74,.P 2),(16,.Q 2 5),(54,.P 3)]
    (vec (-3) 34 33 35 1) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,0,0),(1,3,1,1),(1,5,1,1),(5,2,0,0)]
    [(1,.E 0 9),(1,.E 2 16),(28,.D 2),(24,.J 0 0 3),(16,.T 0 1 3),(16,.T 1 2 3),
     (79,.T 1 3 5),(22,.R 0 1 0),(6,.L 1 0 0),(6,.S 1 1 0),(4,.S 2 1 0),(8,.S 3 1 0),
     (30,.L 4 1 0),(21,.P 0),(14,.P 2),(14,.Q 2 5),(14,.P 3),(16,.Q 3 5)]
    (vec 0 8 (-28) 60 12) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,0,0),(0,3,1,1),(0,5,0,0),(1,3,1,1),(1,5,0,0),(2,5,0,0),(5,1,0,0)]
    [(75,.M),(1,.E 0 62),(1,.E 1 104),(1,.E 2 195),(1,.E 3 18),(68,.J 4 1 2),
     (190,.J 0 3 5),(282,.T 0 1 3),(304,.T 1 2 3),(10,.L 0 0 0),(67,.R 0 1 0),(31,.L 1 1 0),
     (73,.S 1 1 0),(26,.S 2 1 0),(66,.L 3 1 0),(5,.L 4 0 0),(104,.L 4 1 0),(72,.R 4 1 0),
     (133,.P 0),(155,.Q 0 5),(127,.P 1),(62,.Q 1 5),(174,.P 2),(91,.Q 2 5),
     (69,.P 3)]
    (vec 76 76 75 75 0) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,1,1),(1,3,1,1),(5,1,0,0),(5,4,2,3)]
    [(14,.M),(1,.E 0 16),(1,.E 2 14),(61,.D 5),(26,.J 4 1 2),(6,.J 3 1 5),
     (9,.J 0 2 5),(68,.T 0 1 3),(62,.T 0 2 3),(17,.R 0 1 0),(20,.L 3 1 0),(9,.L 4 0 0),
     (16,.R 4 1 0),(13,.P 0),(14,.P 1),(12,.P 2),(16,.P 3)]
    (vec 14 14 19 15 26) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,0,0),(0,3,0,0),(0,5,0,0),(1,3,0,0),(1,5,0,0),(2,5,0,0),(3,5,0,0)]
    [(1,.E 0 12),(1,.E 2 13),(1,.E 3 9),(23,.D 1),(21,.D 2),(38,.D 5),
     (12,.R 0 0 0),(12,.S 1 1 0),(11,.S 2 1 0),(13,.L 3 0 0),(15,.L 4 0 0),(5,.S 4 1 0),
     (22,.P 0),(10,.P 1),(10,.P 2),(21,.P 3)]
    (vec 1 (-23) (-21) 3 14) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,1,1),(1,3,1,1),(2,5,1,1),(5,1,1,2)]
    [(24,.M),(1,.E 0 59),(1,.E 2 11),(1,.E 3 (-16)),(1,.E 4 42),(20,.D 5),
     (4,.J 0 0 3),(59,.J 1 3 5),(64,.T 0 1 3),(90,.T 0 2 3),(100,.T 0 2 5),(115,.T 1 2 5),
     (21,.S 0 1 0),(9,.S 2 1 0),(8,.L 3 0 0),(6,.L 4 0 0),(24,.R 4 1 0),(4,.S 4 1 0),
     (16,.P 0),(24,.P 1),(14,.Q 1 5),(12,.P 2),(17,.P 3),(10,.Q 4 5)]
    (vec 24 73 26 24 42) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,1,1),(0,5,0,0),(1,3,1,1),(1,5,0,0),(3,5,0,0),(5,1,1,2),(5,4,0,1)]
    [(6,.M),(1,.E 0 12),(1,.E 2 4),(1,.E 4 11),(1,.V 4 5 (-30)),(8,.J 4 1 2),
     (4,.J 0 2 5),(20,.T 0 1 3),(16,.T 0 2 3),(2,.S 0 1 0),(4,.L 3 0 0),(6,.R 4 1 0),
     (3,.P 0),(4,.Q 0 5),(3,.P 1),(2,.P 2),(4,.P 3),(6,.Q 3 5),
     (4,.Q 4 5)]
    (vec 6 8 6 8 8) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol18 : Book (shape 1 1 1 1 0 1 0) :=
  [verified (shape 1 1 1 1 0 1 0) [(0,2,1,1),(0,5,0,0),(1,3,1,1),(1,5,0,0),(3,5,0,0),(5,1,1,2),(5,4,2,3)]
    [(8,.M),(1,.E 0 6),(1,.E 2 4),(1,.E 4 10),(14,.D 2),(6,.J 4 1 2),
     (6,.J 4 2 5),(15,.T 0 1 3),(10,.T 0 2 3),(4,.S 0 1 0),(2,.S 2 1 0),(7,.L 4 0 0),
     (4,.L 4 1 0),(10,.P 0),(5,.P 1),(7,.Q 1 5),(15,.Q 3 5)]
    (vec 8 8 (-5) 8 4) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,0,0),(0,3,1,1),(0,5,0,0),(1,3,0,0),(1,5,0,0),(5,2,0,0)]
    [(1,.E 0 10),(1,.E 1 16),(1,.E 2 13),(1,.E 3 18),(21,.D 2),(7,.J 3 0 1),
     (21,.J 0 3 5),(11,.R 0 1 0),(5,.L 1 0 0),(8,.S 1 1 0),(6,.R 2 0 0),(7,.S 2 1 0),
     (10,.L 3 0 0),(11,.L 4 1 0),(14,.P 0),(11,.P 1),(14,.Q 1 5),(11,.P 2),
     (7,.P 3),(10,.Q 3 5)]
    (vec 1 2 (-21) 0 1) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,1,1),(1,3,1,1),(2,5,1,1),(5,4,0,1)]
    [(75,.M),(1,.E 0 167),(1,.E 2 89),(1,.E 3 (-51)),(1,.E 4 181),(18,.D 2),
     (1,.V 4 5 (-420)),(33,.J 4 1 2),(240,.J 1 3 5),(222,.T 0 1 3),(156,.T 0 2 3),(458,.T 0 2 5),
     (302,.T 1 2 5),(12,.S 0 1 0),(6,.R 1 0 0),(5,.S 2 1 0),(36,.L 3 0 0),(17,.L 4 0 0),
     (113,.R 4 1 0),(5,.S 4 1 0),(45,.P 0),(80,.Q 0 5),(71,.P 1),(48,.P 2),
     (18,.P 3),(31,.Q 3 5),(50,.Q 4 5)]
    (vec 77 239 57 76 9) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,0,0),(1,3,1,1),(3,5,1,1),(5,2,0,0)]
    [(1,.E 0 6),(1,.E 1 7),(1,.E 2 3),(12,.D 2),(7,.T 0 1 3),(23,.T 0 3 5),
     (20,.T 1 3 5),(6,.R 0 1 0),(3,.S 1 1 0),(1,.S 2 1 0),(3,.L 3 0 0),(1,.S 3 1 0),
     (6,.L 4 1 0),(7,.P 0),(5,.P 1),(3,.Q 1 5),(2,.P 2),(2,.Q 2 5),
     (4,.Q 3 5)]
    (vec 0 8 (-12) 1 0) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,0,0),(0,5,0,0),(1,3,1,1),(3,5,0,0),(5,2,0,0)]
    [(5,.M),(1,.E 0 9),(1,.E 1 13),(1,.E 2 5),(1,.E 3 9),(46,.D 2),
     (9,.J 0 0 3),(16,.J 3 1 5),(20,.T 0 1 3),(4,.R 0 0 0),(14,.R 0 1 0),(5,.R 3 0 0),
     (18,.L 4 1 0),(14,.P 0),(7,.P 1),(11,.Q 1 5),(10,.Q 2 5),(9,.Q 3 5)]
    (vec 5 22 (-41) 17 1) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,0,0),(0,3,1,1),(0,5,0,0),(1,3,0,0),(1,5,0,0),(2,5,0,0),(3,5,0,0),(5,1,1,2),(5,2,1,2)]
    [(1,.E 0 28),(1,.E 1 (-8)),(1,.E 2 23),(1,.E 3 9),(13,.D 5),(18,.J 4 1 2),
     (7,.L 1 0 0),(15,.S 1 1 0),(7,.R 2 0 0),(15,.S 2 1 0),(7,.L 4 0 0),(7,.R 4 0 0),
     (15,.S 4 1 0),(26,.P 0),(13,.Q 0 5),(15,.P 1),(15,.P 2),(26,.P 3),
     (13,.Q 3 5)]
    (vec 1 4 1 3 3) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,1,1),(1,3,1,1),(2,5,0,0),(3,5,1,1),(5,1,0,0)]
    [(13,.M),(1,.E 0 15),(1,.E 1 13),(1,.E 2 15),(18,.N 1),(10,.J 4 1 2),
     (42,.T 0 1 3),(55,.T 0 3 5),(26,.T 1 2 3),(44,.T 1 3 5),(17,.L 3 1 0),(9,.L 4 0 0),
     (15,.R 4 1 0),(13,.P 0),(15,.Q 0 5),(8,.P 1),(18,.Q 1 5),(7,.P 2),
     (7,.Q 2 5)]
    (vec 49 13 13 13 0) (by decide +kernel),
   verified (shape 1 1 1 1 0 1 0) [(0,2,1,1),(0,5,0,0),(1,3,1,1),(1,5,0,0),(2,5,0,0),(5,2,0,0)]
    [(17,.M),(1,.E 0 46),(1,.E 1 34),(1,.E 2 25),(1,.E 3 27),(14,.J 0 0 3),
     (37,.J 4 1 2),(48,.J 0 3 5),(62,.T 0 1 3),(92,.T 0 2 3),(29,.R 0 1 0),(7,.S 1 1 0),
     (8,.S 2 1 0),(9,.L 3 0 0),(5,.L 3 1 0),(39,.L 4 1 0),(35,.P 0),(16,.P 1),
     (41,.Q 1 5),(35,.P 2),(39,.Q 3 5)]
    (vec 24 17 18 17 2) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol26 : Book (shape 2 0 1 1 0 1 0) :=
  [verified (shape 2 0 1 1 0 1 0) [(0,2,0,0),(0,3,1,2)]
    [(1,.M),(1,.E 1 (-21)),(1,.E 2 12),(1,.E 3 3),(1,.E 4 7),(2,.D 3),
     (38,.D 5),(4,.J 0 0 3),(10,.L 1 0 0),(10,.L 1 1 0),(5,.R 2 0 0),(6,.R 2 1 0),
     (3,.R 4 0 0),(3,.R 4 1 0),(14,.P 2),(4,.P 3)]
    (vec 30 0 3 22 2) (by decide +kernel),
   verified (shape 2 0 1 1 0 1 0) [(0,3,1,2),(0,5,1,2),(3,5,1,1)]
    [(6,.M),(1,.E 1 (-26)),(1,.E 2 12),(1,.E 3 6),(1,.E 4 12),(4,.D 2),
     (34,.D 5),(12,.J 0 0 2),(12,.J 2 0 2),(57,.T 0 3 5),(20,.T 2 3 5),(6,.S 0 1 0),
     (15,.L 1 0 0),(5,.L 1 1 0),(6,.R 2 0 0),(10,.L 4 0 0),(2,.R 4 0 0),(6,.R 4 1 0),
     (4,.Q 0 5),(20,.P 2),(4,.P 3)]
    (vec 44 0 10 6 0) (by decide +kernel),
   verified (shape 2 0 1 1 0 1 0) [(0,2,0,0),(0,3,0,0)]
    [(1,.E 1 (-4)),(1,.E 2 3),(4,.D 2),(22,.D 5),(5,.L 0 0 0),(3,.S 0 1 0),
     (3,.L 1 0 0),(3,.L 2 0 0),(2,.L 4 0 0),(3,.R 4 0 0),(2,.L 4 1 0),(1,.R 4 1 0),
     (6,.P 2),(6,.P 3)]
    (vec 0 4 (-4) 1 0) (by decide +kernel),
   verified (shape 2 0 1 1 0 1 0) [(0,5,0,0),(5,1,0,0)]
    [(19,.M),(1,.E 1 (-24)),(1,.E 2 30),(22,.D 2),(16,.D 3),(17,.J 0 0 2),
     (16,.J 2 0 2),(9,.J 0 0 3),(29,.J 3 0 3),(14,.J 0 2 5),(35,.J 4 2 5),(33,.J 0 3 5),
     (6,.L 1 0 0),(26,.L 1 1 0),(9,.R 2 0 0),(15,.L 3 1 0),(32,.R 4 1 0),(32,.Q 0 5),
     (27,.Q 1 5),(17,.P 2),(21,.Q 2 5),(26,.P 3)]
    (vec 39 0 (-1) 20 10) (by decide +kernel),
   verified (shape 2 0 1 1 0 1 0) [(0,3,1,2),(0,5,0,0),(2,5,1,1),(5,3,1,3),(5,4,1,2)]
    [(33,.M),(1,.E 0 (-12)),(1,.E 1 (-46)),(1,.E 2 33),(1,.E 4 77),(31,.D 2),
     (22,.D 3),(66,.D 5),(18,.J 0 0 2),(21,.J 2 0 2),(17,.J 0 0 3),(23,.J 3 0 3),
     (71,.J 1 3 5),(7,.T 0 2 3),(40,.L 1 0 0),(6,.L 1 1 0),(44,.R 4 1 0),(20,.P 2),
     (20,.P 3),(13,.Q 3 5)]
    (vec 67 62 2 12 67) (by decide +kernel),
   verified (shape 2 0 1 1 0 1 0) [(0,5,2,2)]
    [(1,.E 2 2),(4,.D 5),(2,.J 2 0 2),(2,.J 3 0 3),(2,.T 0 2 5),(2,.T 0 3 5),
     (2,.L 1 0 0),(2,.R 2 1 0),(2,.L 3 1 0),(2,.R 4 0 0),(1,.P 2),(1,.P 3)]
    (vec 11 0 4 4 1) (by decide +kernel),
   verified (shape 2 0 1 1 0 1 0) [(0,2,1,2),(0,3,1,2),(0,5,0,1),(5,2,0,0),(5,4,1,2)]
    [(23,.M),(1,.E 1 (-51)),(1,.E 2 33),(1,.E 3 21),(19,.D 2),(27,.D 3),
     (29,.D 5),(33,.J 0 0 2),(24,.J 0 0 3),(4,.J 4 2 5),(35,.J 0 3 5),(31,.L 1 0 0),
     (3,.S 1 1 0),(4,.R 2 1 0),(9,.L 3 0 0),(2,.R 4 0 0),(15,.R 4 1 0),(3,.P 0),
     (28,.P 2),(24,.Q 2 5)]
    (vec 53 0 7 9 2) (by decide +kernel),
   verified (shape 2 0 1 1 0 1 0) [(0,3,1,2),(0,5,1,1),(3,5,0,0),(5,4,0,0)]
    [(9,.M),(1,.E 0 39),(1,.E 2 33),(1,.E 3 21),(1,.E 4 26),(23,.D 2),
     (3,.J 0 0 2),(24,.J 2 0 2),(27,.J 0 0 3),(21,.J 0 2 5),(19,.L 1 1 0),(8,.R 2 0 0),
     (16,.R 2 1 0),(3,.L 3 0 0),(8,.R 4 0 0),(15,.R 4 1 0),(6,.S 4 1 0),(20,.Q 0 5),
     (11,.P 2),(21,.P 3),(24,.Q 3 5),(10,.Q 4 5)]
    (vec 20 1 38 9 0) (by decide +kernel),
   verified (shape 2 0 1 1 0 1 0) [(0,5,0,0),(2,5,0,0),(3,5,0,0),(5,0,1,3)]
    [(9,.M),(1,.E 0 25),(1,.E 1 (-13)),(1,.E 2 42),(1,.E 3 7),(1,.E 4 13),
     (9,.J 0 0 2),(25,.J 2 0 2),(8,.J 0 0 3),(26,.J 3 0 3),(6,.J 0 2 3),(10,.L 1 0 0),
     (8,.L 1 1 0),(14,.S 1 1 0),(11,.R 2 0 0),(11,.L 3 0 0),(10,.R 4 0 0),(8,.R 4 1 0),
     (14,.S 4 1 0),(7,.P 0),(39,.Q 0 5),(27,.P 2),(22,.Q 2 5),(27,.P 3),
     (22,.Q 3 5)]
    (vec 21 1 9 11 1) (by decide +kernel),
   verified (shape 2 0 1 1 0 1 0) [(0,5,0,0),(2,5,0,0),(5,0,0,0)]
    [(11,.M),(1,.E 0 21),(1,.E 1 (-23)),(1,.E 2 33),(1,.E 4 38),(29,.D 2),
     (13,.D 3),(40,.J 2 0 2),(16,.J 0 0 3),(30,.J 3 0 3),(35,.J 3 3 5),(10,.S 0 1 0),
     (27,.L 1 0 0),(11,.R 1 0 0),(17,.S 1 1 0),(13,.L 4 0 0),(29,.R 4 0 0),(13,.S 4 1 0),
     (13,.P 0),(27,.Q 0 5),(17,.Q 1 5),(32,.P 2),(37,.P 3),(18,.Q 4 5)]
    (vec 51 2 (-16) (-1) 5) (by decide +kernel),
   verified (shape 2 0 1 1 0 1 0) [(0,3,2,2),(0,5,1,2),(5,1,1,2),(5,3,1,3)]
    [(27,.M),(1,.E 0 (-23)),(1,.E 1 (-48)),(1,.E 2 41),(1,.E 3 (-10)),(1,.E 4 47),
     (81,.D 5),(51,.J 2 0 2),(9,.J 0 2 5),(29,.J 1 3 5),(27,.T 0 2 3),(13,.T 0 3 5),
     (38,.L 1 0 0),(6,.L 1 1 0),(19,.R 2 1 0),(15,.S 3 1 0),(6,.R 4 0 0),(46,.P 2),
     (17,.P 3)]
    (vec 55 0 29 61 0) (by decide +kernel),
   verified (shape 2 0 1 1 0 1 0) [(0,2,1,1),(0,3,1,1),(0,5,1,2),(5,4,1,2)]
    [(26,.M),(1,.E 0 19),(1,.E 1 (-107)),(1,.E 2 106),(1,.E 3 (-26)),(1,.E 4 32),
     (26,.D 2),(16,.D 3),(240,.D 5),(1,.V 4 5 125),(10,.N 3),(11,.J 0 0 5),
     (3,.J 0 2 3),(7,.J 0 3 5),(5,.L 0 0 0),(81,.L 1 0 0),(80,.R 2 0 0),(11,.L 4 0 0),
     (11,.R 4 0 0),(6,.L 4 1 0),(16,.R 4 1 0),(4,.S 4 1 0),(14,.P 0),(66,.P 2),
     (42,.P 3)]
    (vec 53 0 0 108 0) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol38 : Book (shape 2 0 2 0 0 1 0) :=
  [verified (shape 2 0 2 0 0 1 0) [(0,2,0,1)]
    [(1,.E 2 38),(1,.E 3 (-57)),(28,.D 2),(88,.D 5),(56,.N 0),(17,.N 2),
     (5,.L 0 0 0),(15,.S 0 1 0),(6,.S 1 1 0),(9,.R 2 0 0),(29,.S 2 1 0),(19,.S 3 1 0),
     (19,.R 4 0 0),(23,.S 4 1 0),(11,.P 0)]
    (vec 2 0 (-26) 8 15) (by decide +kernel),
   verified (shape 2 0 2 0 0 1 0) [(0,2,2,4),(0,5,1,2),(2,5,1,2)]
    [(1,.E 2 4),(50,.Z 1 5),(3,.S 0 1 0),(2,.S 2 1 0),(18,.L 3 0 0),(5,.L 3 1 0),
     (19,.R 4 0 0),(7,.R 4 1 0),(2,.P 0),(3,.P 2)]
    (vec 132 1 129 1 0) (by decide +kernel),
   verified (shape 2 0 2 0 0 1 0) [(0,2,2,4),(0,5,0,0),(2,5,1,2)]
    [(11,.M),(1,.E 1 3),(1,.E 2 25),(1,.E 4 34),(7,.J 0 0 2),(6,.J 2 0 2),
     (7,.J 2 2 5),(8,.L 0 1 0),(23,.R 4 1 0),(3,.P 0),(10,.Q 1 5),(14,.P 2),
     (9,.Q 2 5),(22,.Q 4 5)]
    (vec 22 2 31 0 7) (by decide +kernel),
   verified (shape 2 0 2 0 0 1 0) [(0,5,0,0),(2,5,0,0)]
    [(9,.M),(1,.E 0 (-8)),(1,.E 1 7),(1,.E 2 22),(1,.E 3 (-13)),(1,.E 4 26),
     (25,.N 0),(28,.N 2),(9,.J 0 0 2),(9,.J 2 0 2),(6,.L 0 0 0),(2,.S 0 1 0),
     (3,.S 1 1 0),(5,.R 2 0 0),(2,.S 2 1 0),(7,.L 3 0 0),(8,.L 3 1 0),(2,.S 3 1 0),
     (8,.R 4 0 0),(8,.R 4 1 0),(2,.S 4 1 0),(4,.P 0),(7,.Q 0 5),(13,.Q 1 5),
     (3,.P 2),(7,.Q 2 5),(14,.Q 3 5),(12,.Q 4 5)]
    (vec 23 1 21 1 4) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol42 : Book (shape 2 1 0 0 1 1 0) :=
  [verified (shape 2 1 0 0 1 1 0) [(4,5,1,1)]
    [(1,.E 0 13),(1,.E 4 11),(79,.D 0),(24,.D 5),(6,.J 3 0 1),(80,.T 1 4 5),
     (7,.L 0 0 0),(4,.L 1 1 0),(11,.R 1 1 0),(7,.S 1 1 0),(40,.S 2 1 0),(12,.L 3 0 0),
     (40,.L 3 1 0),(4,.L 4 1 0),(7,.S 4 1 0),(8,.P 0),(26,.Q 0 5),(22,.P 1),
     (87,.Q 2 5),(16,.Q 3 5),(36,.P 4)]
    (vec (-149) 40 (-10) 2 97) (by decide +kernel),
   verified (shape 2 1 0 0 1 1 0) [(1,5,0,0),(4,5,0,0),(5,4,1,2)]
    [(1,.E 4 7),(77,.D 5),(82,.N 0),(4,.J 1 1 4),(12,.J 4 1 4),(2,.L 0 1 0),
     (4,.R 1 0 0),(3,.L 1 1 0),(17,.L 2 0 0),(24,.S 2 1 0),(17,.L 3 0 0),(24,.S 3 1 0),
     (6,.L 4 0 0),(1,.S 4 1 0),(4,.P 0),(20,.P 1),(12,.P 4),(4,.Q 4 5)]
    (vec 2 109 (-7) 0 111) (by decide +kernel),
   verified (shape 2 1 0 0 1 1 0) [(1,5,0,0),(4,5,0,0),(5,1,0,0)]
    [(1,.M),(1,.E 0 2),(1,.E 1 1),(1,.E 4 1),(14,.D 0),(2,.J 1 1 4),
     (1,.L 0 0 0),(3,.S 2 0 0),(3,.S 2 1 0),(2,.R 3 0 0),(4,.S 3 1 0),(4,.Q 0 5),
     (2,.P 1),(14,.Q 2 5),(2,.P 4)]
    (vec (-23) 17 (-4) 0 19) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol45 : Book (shape 2 1 0 1 0 1 0) :=
  [verified (shape 2 1 0 1 0 1 0) [(5,3,3,4)]
    [(1,.E 2 (-14)),(1,.E 3 7),(4,.D 0),(36,.D 5),(1,.V 3 5 36),(18,.T 0 1 3),
     (18,.T 0 3 5),(17,.T 1 3 5),(18,.L 0 0 0),(15,.L 2 1 0),(1,.R 2 1 0),(11,.S 3 0 0),
     (9,.P 0),(18,.P 1),(18,.P 3)]
    (vec (-6) 0 (-72) 2 0) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,5,2,2)]
    [(1,.E 0 9),(1,.E 3 11),(28,.J 4 1 5),(32,.T 0 1 3),(19,.T 0 3 5),(3,.S 0 1 0),
     (5,.L 2 1 0),(14,.R 2 1 0),(16,.S 3 1 0),(7,.R 4 0 0),(6,.P 0),(10,.P 1),
     (8,.P 3),(16,.Q 3 5)]
    (vec 1 1 28 40 40) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,3,0,1),(0,5,1,2),(5,1,1,2)]
    [(1,.E 0 1),(1,.E 2 3),(1,.E 3 (-12)),(1,.E 4 (-4)),(14,.D 0),(2,.D 1),
     (24,.D 5),(6,.J 1 1 3),(4,.J 0 3 5),(2,.L 0 0 0),(5,.L 0 1 0),(2,.L 2 0 0),
     (3,.L 2 1 0),(6,.R 2 1 0),(2,.S 2 1 0),(8,.L 3 1 0),(4,.L 4 1 0),(4,.P 0),
     (2,.Q 0 5),(10,.P 1),(4,.P 3)]
    (vec (-28) (-2) (-28) 0 10) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,3,0,1),(0,5,0,0),(5,3,0,1)]
    [(1,.E 3 6),(5,.D 0),(1,.V 3 5 (-34)),(5,.N 0),(8,.J 1 1 3),(2,.J 4 1 5),
     (8,.T 1 3 5),(4,.L 0 1 0),(4,.L 2 0 0),(3,.R 2 0 0),(1,.S 2 1 0),(5,.S 3 1 0),
     (1,.L 4 0 0),(3,.S 4 1 0),(2,.P 0),(8,.P 1),(5,.Q 2 5),(2,.P 3),
     (13,.Q 3 5)]
    (vec (-10) 0 (-8) 0 2) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,3,0,1),(0,5,1,1),(5,1,0,0)]
    [(1,.E 0 38),(1,.E 1 18),(1,.E 2 1),(1,.E 3 170),(24,.D 0),(54,.D 1),
     (17,.J 0 0 3),(18,.J 3 1 3),(125,.J 0 3 5),(101,.T 0 1 3),(76,.T 1 3 5),(103,.L 0 0 0),
     (9,.S 0 1 0),(16,.L 2 0 0),(41,.R 2 0 0),(15,.L 2 1 0),(41,.S 2 1 0),(90,.L 3 1 0),
     (4,.L 4 1 0),(52,.P 0),(80,.Q 0 5),(80,.P 1),(50,.Q 1 5),(32,.Q 2 5)]
    (vec 224 (-52) (-396) 0 94) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,3,2,2),(0,5,0,0),(1,5,1,1)]
    [(27,.M),(1,.E 0 62),(1,.E 1 (-55)),(1,.E 2 71),(1,.E 3 (-8)),(1,.E 4 (-1)),
     (45,.N 0),(29,.T 0 1 3),(179,.T 1 3 5),(8,.H 0),(8,.R 1 0 0),(21,.L 1 1 0),
     (42,.R 2 0 0),(7,.R 2 1 0),(4,.S 2 1 0),(10,.S 3 0 0),(16,.L 4 1 0),(8,.R 4 1 0),
     (10,.S 4 1 0),(12,.P 0),(36,.Q 0 5),(9,.Q 1 5),(30,.P 3),(8,.Q 3 5),
     (24,.Q 4 5)]
    (vec 7 29 0 29 179) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,3,2,2),(0,5,1,2),(5,1,1,2),(5,4,1,2)]
    [(5,.M),(1,.E 0 6),(1,.E 1 (-7)),(1,.E 2 24),(1,.E 4 8),(56,.D 5),
     (6,.J 1 1 5),(16,.J 4 1 5),(57,.T 0 1 3),(5,.T 0 3 5),(20,.T 1 3 5),(17,.L 0 1 0),
     (12,.L 1 0 0),(12,.L 2 1 0),(15,.R 2 1 0),(24,.R 3 1 0),(19,.P 0),(34,.P 1),
     (19,.P 3)]
    (vec 10 6 (-68) 5 0) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,3,0,1),(0,5,0,0),(1,5,1,1)]
    [(1,.E 0 6),(1,.E 2 12),(11,.D 0),(5,.N 0),(32,.T 1 3 5),(2,.L 0 0 0),
     (4,.S 1 1 0),(6,.R 2 0 0),(3,.S 2 1 0),(7,.L 3 0 0),(2,.R 3 1 0),(4,.S 4 1 0),
     (2,.P 0),(8,.Q 0 5),(4,.P 1),(4,.P 3),(9,.Q 3 5)]
    (vec (-22) 2 (-4) 0 20) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,3,2,2),(0,5,1,1),(5,1,0,0)]
    [(17,.M),(1,.E 0 21),(1,.E 1 (-7)),(1,.E 2 24),(1,.E 3 36),(23,.D 1),
     (11,.J 1 1 3),(19,.T 0 1 3),(24,.T 0 3 5),(34,.T 1 3 5),(15,.L 0 0 0),(3,.S 0 1 0),
     (9,.L 1 1 0),(20,.R 2 0 0),(9,.S 2 1 0),(4,.L 3 1 0),(10,.P 0),(18,.Q 0 5),
     (19,.P 1),(17,.Q 1 5),(15,.Q 2 5)]
    (vec 36 (-4) (-60) 17 1) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,5,0,0),(1,5,0,0),(5,2,0,1),(5,4,0,0)]
    [(1,.V 2 5 (-16)),(8,.J 1 3 5),(6,.T 0 1 3),(4,.L 0 0 0),(2,.L 2 1 0),(1,.R 2 1 0),
     (3,.R 3 0 0),(2,.P 0),(4,.P 1)]
    (vec 5 8 (-12) 0 0) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,5,0,0),(1,5,0,0),(5,2,2,3),(5,4,0,0)]
    [(4,.M),(1,.E 0 13),(1,.E 1 (-16)),(5,.D 1),(34,.D 3),(10,.T 0 1 3),
     (14,.L 0 0 0),(16,.L 1 1 0),(5,.R 1 1 0),(5,.L 3 0 0),(9,.P 0),(5,.Q 0 5),
     (8,.P 1),(7,.Q 3 5),(18,.Q 4 5)]
    (vec 8 1 (-56) (-29) (-20)) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,3,2,2),(0,5,1,2),(5,1,1,2),(5,4,0,0)]
    [(18,.M),(1,.E 0 39),(1,.E 1 (-17)),(1,.E 4 12),(14,.J 2 0 5),(20,.J 1 1 3),
     (44,.J 1 1 5),(36,.T 0 1 3),(47,.T 0 3 5),(32,.T 1 3 5),(5,.L 0 1 0),(15,.R 1 0 0),
     (20,.L 1 1 0),(24,.R 2 1 0),(6,.S 4 1 0),(14,.P 0),(17,.Q 0 5),(36,.P 1),
     (21,.P 3),(10,.Q 4 5)]
    (vec 38 20 (-18) 18 (-60)) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,3,2,2),(0,5,0,0),(1,5,0,0),(5,0,0,0),(5,3,0,1),(5,4,1,2)]
    [(1,.E 0 2),(1,.E 3 9),(1,.E 4 5),(1,.V 3 5 (-20)),(6,.T 0 1 3),(4,.L 0 1 0),
     (3,.R 2 0 0),(2,.L 2 1 0),(3,.S 3 1 0),(3,.P 0),(4,.P 1),(2,.P 3),
     (7,.Q 4 5)]
    (vec 0 0 (-16) 2 4) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,3,2,2),(0,5,0,0),(1,5,0,0),(5,0,1,2),(5,3,0,1),(5,4,1,2)]
    [(15,.M),(1,.E 0 13),(1,.E 3 18),(1,.V 3 5 (-78)),(28,.N 0),(15,.J 1 1 3),
     (15,.J 0 3 5),(2,.T 0 1 3),(3,.L 1 1 0),(21,.R 2 0 0),(18,.P 1),(15,.Q 4 5)]
    (vec 30 15 0 15 0) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol59 : Book (shape 2 1 0 1 0 1 0) :=
  [verified (shape 2 1 0 1 0 1 0) [(0,3,0,0),(0,5,0,0)]
    [(1,.E 0 (-23)),(82,.D 0),(83,.D 5),(7,.J 3 1 3),(51,.T 1 3 5),(13,.L 0 0 0),
     (18,.L 0 1 0),(4,.R 1 0 0),(4,.S 1 1 0),(17,.L 2 0 0),(20,.S 2 1 0),(22,.L 3 0 0),
     (15,.R 3 1 0),(3,.R 4 0 0),(8,.S 4 1 0),(15,.Q 0 5),(38,.P 1),(26,.P 3)]
    (vec (-163) 21 (-122) 1 27) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,5,0,0),(5,1,0,0),(5,3,2,4)]
    [(1,.E 0 27),(1,.E 3 52),(36,.D 1),(17,.D 3),(6,.D 5),(32,.J 0 0 3),
     (35,.J 0 3 5),(27,.L 0 0 0),(16,.R 2 0 0),(4,.L 2 1 0),(12,.S 2 1 0),(5,.R 3 0 0),
     (13,.L 3 1 0),(18,.P 0),(18,.Q 0 5),(9,.P 1),(16,.Q 1 5)]
    (vec 20 (-33) (-108) (-14) 40) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(1,5,0,0),(5,1,2,2),(5,3,2,2)]
    [(15,.M),(1,.E 4 36),(11,.D 0),(40,.D 5),(1,.V 3 5 (-44)),(39,.N 0),
     (30,.J 0 0 3),(26,.J 1 1 3),(12,.J 3 1 3),(30,.J 1 3 5),(15,.L 0 1 0),(15,.R 1 0 0),
     (10,.S 2 1 0),(10,.S 3 0 0),(21,.R 4 0 0),(30,.P 1),(21,.P 3)]
    (vec 8 5 (-60) 15 (-50)) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,3,0,1),(0,5,0,0),(1,5,0,0),(5,2,0,1)]
    [(1,.E 2 (-18)),(1,.E 3 13),(1,.E 4 29),(1,.V 2 5 (-156)),(72,.N 0),(47,.J 0 3 5),
     (31,.J 1 3 5),(9,.R 2 0 0),(27,.L 2 1 0),(36,.R 3 0 0),(15,.R 4 0 0),(15,.R 4 1 0),
     (30,.P 1),(24,.Q 1 5),(15,.Q 2 5),(11,.P 3),(27,.Q 3 5)]
    (vec 0 0 1 0 54) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,3,2,2),(0,5,0,0),(1,5,0,0),(5,0,1,2),(5,3,2,4),(5,4,1,2)]
    [(17,.M),(1,.E 0 62),(1,.E 1 39),(1,.E 2 (-52)),(1,.E 3 81),(30,.D 1),
     (120,.D 5),(1,.V 0 5 43),(38,.J 1 1 3),(82,.J 0 3 5),(16,.J 1 3 5),(96,.T 0 1 3),
     (47,.L 0 0 0),(22,.R 1 0 0),(55,.R 2 0 0),(9,.S 2 1 0),(46,.L 3 0 0),(17,.S 4 1 0),
     (63,.P 0),(78,.P 1),(14,.P 3)]
    (vec 34 (-13) (-188) 17 (-87)) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,5,0,0),(1,5,0,0),(3,5,0,0),(5,0,0,0),(5,3,2,4)]
    [(7,.M),(1,.E 0 21),(1,.E 3 13),(1,.E 4 14),(6,.N 0),(14,.J 0 0 3),
     (15,.J 1 1 3),(19,.T 0 1 3),(15,.L 0 0 0),(7,.R 1 0 0),(16,.L 2 1 0),(6,.R 3 1 0),
     (10,.P 0),(9,.Q 0 5),(13,.P 1),(3,.Q 1 5),(16,.P 3),(21,.Q 4 5)]
    (vec 14 8 (-60) 10 10) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,3,2,2),(3,5,1,1),(5,0,0,0),(5,1,1,1),(5,3,0,2)]
    [(2,.M),(1,.E 0 14),(1,.E 1 2),(1,.E 3 45),(1,.E 4 34),(4,.D 3),
     (1,.V 1 5 (-111)),(1,.V 3 5 (-88)),(7,.J 4 1 5),(18,.T 0 1 3),(48,.T 0 3 5),(4,.T 1 3 5),
     (9,.G 1),(6,.L 0 0 0),(10,.L 0 1 0),(16,.R 2 0 0),(6,.L 2 1 0),(16,.S 3 1 0),
     (16,.P 0)]
    (vec 8 (-33) (-64) (-2) 24) (by decide +kernel),
   verified (shape 2 1 0 1 0 1 0) [(0,3,1,1),(0,5,0,0),(5,1,1,2),(5,2,2,3),(5,4,1,2)]
    [(19,.M),(1,.E 0 138),(1,.E 1 (-42)),(1,.E 2 85),(1,.E 3 37),(64,.D 1),
     (174,.D 5),(88,.N 0),(30,.J 1 1 3),(34,.J 3 1 3),(37,.J 1 3 5),(37,.T 1 3 5),
     (25,.L 0 1 0),(16,.L 1 1 0),(45,.S 1 1 0),(49,.R 2 0 0),(27,.L 2 1 0),(45,.S 2 1 0),
     (57,.S 3 1 0),(6,.L 4 0 0),(17,.R 4 0 0),(24,.R 4 1 0),(28,.S 4 1 0),(66,.P 0),
     (12,.Q 0 5),(92,.P 1),(114,.P 3)]
    (vec 38 (-43) (-100) 19 16) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol67 : Book (shape 2 1 1 0 0 1 0) :=
  [verified (shape 2 1 1 0 0 1 0) [(0,5,1,2),(5,1,1,1)]
    [(10,.M),(1,.E 0 11),(1,.E 1 30),(1,.E 2 59),(1,.E 3 (-71)),(1,.E 4 50),
     (20,.D 0),(20,.D 1),(78,.D 5),(34,.N 0),(68,.N 1),(52,.J 2 0 2),
     (5,.J 4 1 2),(8,.J 3 1 5),(83,.J 4 1 5),(21,.T 0 2 5),(22,.L 0 1 0),(10,.S 0 1 0),
     (53,.R 2 1 0),(4,.S 2 1 0),(50,.L 3 0 0),(11,.S 3 1 0),(42,.R 4 0 0),(33,.P 0),
     (26,.P 1),(22,.Q 1 5),(43,.P 2)]
    (vec (-5) (-46) (-76) 1 50) (by decide +kernel),
   verified (shape 2 1 1 0 0 1 0) [(0,2,1,2),(0,5,0,0),(5,1,1,1)]
    [(4,.M),(1,.E 0 (-6)),(1,.E 1 4),(1,.E 4 11),(14,.D 1),(8,.D 5),
     (8,.N 0),(6,.J 0 0 2),(2,.L 0 1 0),(5,.L 3 0 0),(2,.S 3 1 0),(3,.R 4 1 0),
     (4,.Q 1 5),(4,.P 2)]
    (vec 10 6 6 0 0) (by decide +kernel),
   verified (shape 2 1 1 0 0 1 0) [(0,2,0,0),(0,5,0,0),(5,1,1,1)]
    [(1,.E 0 (-24)),(1,.E 1 7),(1,.E 3 (-6)),(1,.E 4 36),(39,.D 0),(24,.D 1),
     (62,.D 5),(10,.J 4 1 5),(18,.J 4 2 5),(9,.H 0),(19,.L 0 0 0),(7,.S 0 1 0),
     (7,.S 1 1 0),(8,.L 2 0 0),(19,.L 2 1 0),(20,.L 3 0 0),(12,.R 3 1 0),(12,.L 4 0 0),
     (18,.P 1),(27,.P 2)]
    (vec (-125) 30 (-74) 0 27) (by decide +kernel),
   verified (shape 2 1 1 0 0 1 0) [(0,5,1,2),(5,1,0,0),(5,4,2,3)]
    [(1,.E 0 20),(1,.E 2 28),(68,.D 1),(54,.D 5),(29,.J 2 0 2),(32,.J 0 2 5),
     (4,.S 0 1 0),(9,.L 1 0 0),(6,.S 1 1 0),(9,.L 2 1 0),(16,.R 2 1 0),(35,.L 3 1 0),
     (19,.R 4 0 0),(15,.R 4 1 0),(28,.P 0),(12,.P 1),(26,.P 2)]
    (vec 34 (-68) 26 0 1) (by decide +kernel),
   verified (shape 2 1 1 0 0 1 0) [(0,5,1,2),(5,1,0,0),(5,4,0,1)]
    [(6,.M),(1,.E 0 (-3)),(1,.E 1 6),(1,.E 2 36),(180,.D 1),(1,.V 4 5 (-407)),
     (12,.J 0 0 2),(65,.J 2 0 2),(156,.J 0 0 5),(8,.J 2 0 5),(24,.J 0 2 5),(57,.J 2 2 5),
     (61,.L 0 0 0),(6,.L 2 1 0),(36,.R 2 1 0),(42,.R 3 0 0),(42,.L 3 1 0),(59,.R 4 1 0),
     (32,.P 0),(32,.Q 0 5),(24,.P 1),(73,.P 2)]
    (vec 56 (-174) 12 0 1) (by decide +kernel),
   verified (shape 2 1 1 0 0 1 0) [(0,2,1,2),(0,5,0,0),(5,1,0,0)]
    [(6,.D 1),(1,.D 5),(3,.Z 1 5),(1,.S 3 0 0),(2,.S 3 1 0),(3,.R 4 1 0),
     (2,.Q 2 5)]
    (vec 12 (-6) 19 0 0) (by decide +kernel),
   verified (shape 2 1 1 0 0 1 0) [(0,2,0,0),(0,5,0,0),(5,1,0,0)]
    [(1,.E 2 12),(33,.D 1),(22,.J 4 2 5),(16,.L 0 0 0),(6,.S 1 1 0),(6,.S 2 1 0),
     (7,.L 3 0 0),(10,.S 3 1 0),(4,.S 4 1 0),(8,.P 0),(9,.Q 0 5),(12,.P 2),
     (25,.Q 2 5)]
    (vec 1 (-33) (-30) 1 9) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol74 : Book (shape 2 2 0 0 0 1 0) :=
  [verified (shape 2 2 0 0 0 1 0) [(1,5,1,2),(5,3,3,5)]
    [(1,.E 1 27),(1,.E 4 (-25)),(72,.D 0),(57,.D 1),(111,.D 5),(1,.V 3 5 84),
     (5,.H 0),(45,.L 0 0 0),(3,.S 0 1 0),(6,.S 1 1 0),(35,.L 2 1 0),(46,.S 2 1 0),
     (72,.S 3 1 0),(48,.S 4 1 0),(24,.P 0),(45,.P 1),(21,.Q 1 5),(131,.Q 3 5)]
    (vec (-194) (-103) (-80) 0 162) (by decide +kernel),
   verified (shape 2 2 0 0 0 1 0) [(0,5,0,0),(1,5,1,2),(5,3,0,2)]
    [(1,.E 0 8),(1,.E 1 8),(1,.E 4 (-13)),(18,.D 0),(6,.D 1),(1,.V 3 5 (-42)),
     (20,.J 1 1 5),(2,.H 0),(8,.L 0 1 0),(4,.S 1 1 0),(18,.L 2 0 0),(5,.S 2 1 0),
     (15,.L 3 1 0),(13,.S 4 1 0),(8,.P 0),(8,.Q 0 5),(14,.P 1),(32,.Q 3 5)]
    (vec (-59) (-10) (-52) 0 32) (by decide +kernel),
   verified (shape 2 2 0 0 0 1 0) [(0,5,1,2),(1,5,1,2)]
    [(1,.E 0 8),(1,.E 1 4),(1,.E 2 11),(1,.E 4 (-11)),(18,.D 0),(18,.D 1),
     (12,.D 5),(2,.L 2 1 0),(13,.R 2 1 0),(18,.L 3 1 0),(13,.L 4 1 0),(2,.R 4 1 0),
     (4,.P 0),(4,.Q 0 5),(4,.P 1),(4,.Q 1 5),(17,.Q 3 5)]
    (vec (-33) (-33) 64 0 64) (by decide +kernel),
   verified (shape 2 2 0 0 0 1 0) [(0,5,0,0),(1,5,0,0),(5,0,1,1),(5,1,1,1)]
    [(1,.E 4 1),(8,.D 5),(1,.H 0),(1,.G 1),(2,.L 2 0 0),(1,.S 2 1 0),
     (3,.L 3 0 0),(2,.R 4 0 0),(1,.S 4 1 0),(1,.Q 2 5)]
    (vec (-24) (-21) 8 0 8) (by decide +kernel),
   verified (shape 2 2 0 0 0 1 0) [(0,5,0,0),(5,1,0,0),(5,3,3,5)]
    [(1,.E 1 6),(10,.D 5),(2,.H 0),(2,.G 1),(6,.R 1 0 0),(1,.S 3 0 0),
     (5,.R 3 1 0),(6,.R 4 1 0)]
    (vec (-12) (-24) 16 0 (-32)) (by decide +kernel),
   verified (shape 2 2 0 0 0 1 0) [(0,5,0,0),(5,1,0,0),(5,3,0,2)]
    [(10,.D 1),(1,.V 3 5 (-29)),(2,.H 0),(6,.L 2 0 0),(8,.L 3 1 0),(1,.L 4 0 0),
     (4,.R 4 1 0),(6,.Q 2 5)]
    (vec (-24) (-20) 20 1 38) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol80 : Book (shape 3 0 1 0 0 1 0) :=
  [verified (shape 3 0 1 0 0 1 0) [(0,2,0,1)]
    [(1,.E 2 3),(18,.D 5),(15,.N 0),(2,.R 0 0 0),(3,.L 2 0 0),(5,.L 2 1 0),
     (4,.L 3 0 0),(5,.L 3 1 0),(2,.Q 2 5)]
    (vec 7 2 3 (-3) 0) (by decide +kernel),
   verified (shape 3 0 1 0 0 1 0) [(0,2,2,3)]
    [(6,.D 5),(2,.Z 1 5),(2,.S 3 1 0),(2,.R 4 0 0),(1,.L 4 1 0),(3,.R 4 1 0)]
    (vec 16 (-4) 22 0 0) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol82 : Book (shape 3 1 0 0 0 1 0) :=
  [verified (shape 3 1 0 0 0 1 0) [(5,3,0,2)]
    [(2,.D 5),(1,.V 3 5 (-4)),(4,.N 0),(1,.S 2 0 0),(1,.S 2 1 0),(2,.L 3 1 0),
     (1,.Q 3 5)]
    (vec 3 3 0 0 8) (by decide +kernel),
   verified (shape 3 1 0 0 0 1 0) [(5,3,3,5)]
    [(1,.E 0 (-1)),(1,.E 1 1),(2,.D 5),(2,.N 0),(1,.L 0 0 0),(1,.R 1 0 0),
     (1,.L 3 1 0),(1,.P 1)]
    (vec 2 2 (-6) 0 (-6)) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol84 : Book (shape 4 0 0 0 0 1 0) :=
  [verified (shape 4 0 0 0 0 1 0) []
    [(1,.E 2 2),(4,.D 5),(6,.N 0),(1,.L 0 0 0),(1,.R 0 0 0),(3,.R 2 1 0),
     (4,.L 3 1 0),(2,.Q 0 5),(5,.Q 2 5)]
    (vec 5 8 (-8) (-6) 1) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol85 : Book (shape 1 0 1 0 0 1 1) :=
  [verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,6,1,1),(2,6,1,1)]
    [(1,.T 0 2 6)]
    (vec 0 0 0 0 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(2,6,1,1),(5,6,1,1),(5,2,1,3),(6,3,1,3)]
    [(4,.M),(1,.E 0 6),(1,.E 2 9),(1,.E 3 (-4)),(1,.E 4 (-10)),(14,.D 5),
     (8,.D 6),(1,.V 2 5 12),(30,.T 0 5 6),(57,.T 2 5 6),(10,.U 0 0 1),(4,.S 1 1 0),
     (4,.U 2 0 1),(1,.S 2 1 0),(14,.U 4 0 1),(9,.P 0),(8,.P 2)]
    (vec 22 2 5 2 12) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(2,6,1,1),(5,6,1,1),(5,1,1,2),(5,4,1,3),(6,1,1,2),(6,3,1,3)]
    [(101,.M),(1,.E 0 (-27)),(1,.E 1 (-64)),(1,.E 2 435),(1,.E 3 (-727)),(1,.E 4 101),
     (332,.D 5),(1,.V 1 6 132),(202,.J 0 0 2),(156,.J 2 0 2),(138,.J 2 0 5),(283,.T 0 2 6),
     (854,.T 0 5 6),(1268,.T 2 5 6),(88,.U 0 0 1),(8,.S 0 1 0),(20,.S 0 1 1),(147,.U 1 0 1),
     (87,.S 1 1 0),(212,.U 2 0 1),(17,.L 2 1 1),(313,.U 4 0 1),(313,.L 4 1 0),(351,.P 0),
     (26,.Q 1 5),(243,.P 2),(26,.Q 2 5)]
    (vec 102 644 102 561 411) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(2,5,1,1),(2,6,1,1),(5,1,1,2),(6,1,1,2)]
    [(1,.E 1 (-39)),(1,.E 2 15),(1,.E 3 (-34)),(40,.D 0),(50,.D 5),(62,.D 6),
     (90,.T 2 5 6),(37,.L 0 1 1),(3,.S 0 1 1),(6,.S 1 1 1),(3,.U 1 1 1),(4,.U 2 0 1),
     (7,.S 2 1 0),(13,.S 2 1 1),(13,.U 2 1 1),(8,.U 4 0 1),(5,.S 4 1 0),(15,.S 4 1 1),
     (12,.U 4 1 1),(9,.P 2)]
    (vec (-30) 0 0 12 50) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(2,6,1,1),(5,6,1,1),(6,3,1,3)]
    [(1,.E 0 37),(1,.E 1 (-20)),(1,.E 2 140),(1,.E 3 (-87)),(21,.D 0),(33,.D 5),
     (72,.D 6),(95,.J 0 0 6),(18,.J 2 0 6),(591,.T 2 5 6),(28,.U 0 0 1),(28,.S 0 1 0),
     (39,.U 1 0 1),(59,.S 1 1 0),(92,.U 2 0 1),(20,.L 2 1 0),(47,.R 3 0 1),(133,.U 4 0 1),
     (77,.S 4 1 0),(131,.P 0),(80,.Q 0 5),(60,.P 2),(57,.Q 2 5),(57,.Q 3 5),
     (17,.Q 4 5)]
    (vec 166 47 3 121 100) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(5,1,0,0),(5,3,0,0),(6,3,2,3)]
    [(3,.M),(1,.E 0 (-2)),(1,.E 2 (-12)),(1,.E 3 (-24)),(1,.E 4 14),(34,.D 6),
     (405,.A 2 5),(1,.V 3 6 16),(12,.J 3 0 6),(32,.J 0 2 5),(40,.J 2 2 5),(76,.J 4 2 5),
     (81,.T 0 2 5),(8,.T 2 5 6),(5,.L 0 1 0),(7,.L 1 1 0),(4,.U 1 1 1),(23,.U 2 0 1),
     (6,.L 3 1 0),(9,.U 3 1 1),(12,.U 4 0 1),(5,.R 4 1 1),(20,.P 0)]
    (vec 67 0 3 0 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,6,1,1),(2,5,1,1),(2,6,1,1),(6,1,0,0)]
    [(1,.E 0 204),(1,.E 1 (-178)),(1,.E 2 (-33)),(1,.E 3 175),(1,.E 4 (-23)),(447,.D 5),
     (29,.J 2 0 5),(1010,.T 0 2 6),(909,.T 2 5 6),(14,.U 0 0 1),(154,.L 0 1 1),(63,.U 0 1 1),
     (19,.R 1 0 1),(10,.U 1 0 1),(13,.U 1 1 1),(51,.U 2 0 1),(11,.S 2 1 0),(57,.S 2 1 1),
     (113,.U 2 1 1),(76,.L 3 1 1),(13,.S 3 1 1),(189,.R 4 1 1),(57,.P 0),(73,.Q 1 6),
     (14,.Q 2 5),(23,.Q 2 6)]
    (vec 358 1 359 0 171) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(2,5,1,1),(2,6,1,1),(5,1,1,2),(5,2,1,3),(6,0,1,3),(6,3,1,3),(6,4,2,3)]
    [(45,.M),(1,.E 0 34),(1,.E 1 (-42)),(1,.E 2 25),(1,.E 3 (-31)),(1,.E 4 (-38)),
     (64,.D 0),(174,.D 5),(20,.D 6),(1,.V 1 5 13),(26,.J 0 0 2),(120,.T 0 2 5),
     (274,.T 0 2 6),(544,.T 2 5 6),(31,.L 0 1 1),(18,.S 0 1 1),(38,.U 0 1 1),(12,.S 1 1 1),
     (9,.U 1 1 1),(27,.L 2 0 0),(32,.S 2 1 1),(57,.U 2 1 1),(14,.S 3 1 1),(86,.U 4 1 1),
     (96,.P 0)]
    (vec 59 0 45 0 170) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,6,1,1),(2,5,1,1),(5,3,1,3),(6,0,0,1),(6,1,1,2),(6,4,1,3)]
    [(13,.M),(1,.E 0 24),(1,.E 1 1),(1,.E 2 45),(1,.E 4 108),(122,.D 5),
     (1,.V 3 5 24),(1,.V 0 6 (-362)),(32,.J 1 5 6),(96,.T 0 2 5),(203,.T 0 2 6),(37,.U 0 1 1),
     (11,.L 1 0 0),(1,.L 1 1 0),(6,.S 1 1 0),(5,.L 2 1 1),(27,.S 2 1 1),(5,.L 3 1 0),
     (8,.R 3 1 0),(89,.R 4 1 0),(32,.Q 1 6),(52,.P 2),(32,.Q 4 5)]
    (vec 13 0 13 4 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,5,0,0),(0,6,1,1),(2,6,1,1),(5,1,0,0),(5,4,0,1)]
    [(1,.E 0 19),(1,.E 1 (-6)),(1,.E 4 (-19)),(24,.D 6),(1,.V 4 5 (-104)),(117,.T 0 2 6),
     (80,.T 2 5 6),(27,.U 0 0 1),(7,.S 0 1 1),(6,.S 1 1 0),(12,.U 2 0 1),(7,.S 2 1 1),
     (5,.L 3 1 1),(19,.R 4 1 1),(14,.U 4 1 1),(9,.Q 0 5),(9,.Q 2 5)]
    (vec 57 0 52 3 52) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(2,5,1,1),(2,6,1,1),(5,0,0,0),(6,1,1,2),(6,4,2,3)]
    [(6,.M),(1,.E 0 7),(1,.E 1 (-29)),(1,.E 2 26),(1,.E 3 (-25)),(1,.E 4 17),
     (56,.Z 3 6),(11,.J 0 0 2),(72,.T 0 2 5),(68,.T 0 2 6),(205,.T 2 5 6),(21,.L 0 1 1),
     (7,.S 0 1 1),(19,.U 0 1 1),(13,.R 1 0 0),(12,.S 1 1 1),(11,.U 2 1 1),(5,.R 3 1 1),
     (7,.U 4 0 1),(9,.S 4 1 0),(9,.S 4 1 1),(12,.P 0),(23,.Q 0 5),(7,.P 2),
     (13,.Q 4 5)]
    (vec 10 9 8 0 92) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(5,6,1,1),(5,3,0,0),(6,1,1,2)]
    [(1,.E 0 62),(1,.E 1 (-62)),(1,.E 2 50),(1,.E 3 (-62)),(1,.E 4 94),(28,.D 6),
     (1,.V 1 6 80),(53,.J 2 0 6),(53,.J 0 2 5),(192,.T 2 5 6),(24,.U 0 0 1),(24,.U 1 0 1),
     (84,.U 2 0 1),(12,.L 3 0 1),(36,.U 3 0 1),(26,.S 3 1 0),(43,.U 4 0 1),(19,.R 4 1 0),
     (20,.S 4 1 0),(65,.P 0),(20,.Q 1 6),(77,.P 2),(26,.Q 2 5),(52,.Q 4 5)]
    (vec 1 98 118 0 33) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,1,1),(5,3,0,0),(6,1,1,2)]
    [(1,.E 0 8),(1,.E 1 23),(1,.E 3 10),(1,.E 4 23),(40,.D 6),(1,.V 1 6 25),
     (36,.J 0 2 5),(4,.J 0 5 6),(8,.U 0 1 1),(7,.L 1 1 0),(26,.R 2 0 1),(5,.R 2 1 1),
     (3,.U 3 0 1),(10,.S 3 1 1),(7,.U 3 1 1),(4,.L 4 0 1),(16,.P 0),(11,.Q 3 5),
     (16,.Q 4 5)]
    (vec 17 0 1 0 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(2,6,1,1),(5,3,2,3),(6,1,1,2),(6,3,0,0)]
    [(5,.M),(1,.E 0 17),(1,.E 1 13),(1,.E 2 (-17)),(1,.E 4 68),(58,.D 5),
     (15,.J 3 0 5),(62,.T 0 2 6),(4,.S 0 1 1),(17,.S 2 1 0),(5,.S 2 1 1),(6,.L 3 1 0),
     (18,.R 4 0 0),(43,.R 4 1 0),(7,.S 4 1 0),(4,.U 4 1 1),(14,.P 0),(20,.Q 3 5),
     (16,.Q 4 6)]
    (vec 140 0 6 1 0) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol99 : Book (shape 1 0 1 0 0 1 1) :=
  [verified (shape 1 0 1 0 0 1 1) [(2,5,1,1),(2,6,1,1),(5,1,1,2),(5,3,1,3),(6,0,1,3),(6,3,1,3),(6,4,1,1)]
    [(3,.M),(1,.E 0 (-3)),(1,.E 2 12),(1,.E 3 9),(6,.D 0),(34,.D 5),
     (2,.D 6),(1,.V 4 6 (-82)),(3,.J 2 0 6),(13,.J 3 0 6),(36,.T 0 2 5),(38,.T 0 2 6),
     (99,.T 2 5 6),(4,.L 0 1 1),(4,.S 0 1 1),(7,.U 0 1 1),(3,.U 1 0 1),(4,.S 1 1 1),
     (12,.S 2 1 1),(3,.U 2 1 1),(8,.U 4 0 1),(10,.R 4 1 1),(8,.S 4 1 1),(13,.U 4 1 1),
     (17,.P 0),(4,.Q 0 6),(10,.P 2)]
    (vec 31 0 6 0 14) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,5,0,0),(0,6,1,1),(2,5,0,0),(2,6,1,1),(5,6,0,0),(6,3,1,3),(6,4,1,3)]
    [(91,.M),(1,.E 0 278),(1,.E 1 18),(1,.E 2 310),(1,.E 3 72),(1,.E 4 94),
     (130,.D 5),(1,.V 3 6 133),(1,.V 4 6 133),(1803,.T 0 2 6),(139,.U 0 0 1),(230,.U 0 1 1),
     (73,.S 1 1 1),(139,.U 2 0 1),(230,.U 2 1 1),(94,.U 3 0 1),(16,.S 3 1 1),(119,.U 3 1 1),
     (94,.U 4 0 1),(16,.S 4 1 1),(119,.U 4 1 1),(164,.P 0),(424,.Q 0 5),(36,.Q 1 5),
     (164,.P 2),(424,.Q 2 5),(168,.Q 3 5),(168,.Q 4 5)]
    (vec 91 0 91 0 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(2,5,0,0),(5,6,1,1),(5,1,1,2),(5,2,1,3),(5,4,1,3),(6,4,1,3)]
    [(128,.M),(1,.E 0 140),(1,.E 1 (-250)),(1,.E 2 333),(1,.E 3 (-78)),(1,.E 4 120),
     (342,.D 6),(90,.J 0 0 6),(689,.T 0 2 6),(24,.U 0 0 1),(12,.S 0 1 0),(26,.U 1 0 1),
     (168,.S 1 1 0),(149,.S 2 1 0),(175,.U 3 0 1),(225,.S 3 1 0),(26,.L 4 0 0),(111,.U 4 0 1),
     (315,.P 0),(14,.Q 0 5),(15,.Q 1 5),(232,.P 2),(15,.Q 4 5)]
    (vec 128 0 747 31 590) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(2,5,1,1),(2,6,1,1),(5,0,0,0),(5,3,1,3),(6,3,1,3),(6,4,0,1)]
    [(1,.E 0 20),(1,.E 1 28),(1,.E 4 (-7)),(8,.D 5),(22,.D 6),(1,.V 4 6 (-44)),
     (2,.J 2 0 5),(44,.T 0 2 5),(44,.T 0 2 6),(115,.T 2 5 6),(10,.L 0 1 1),(5,.S 0 1 1),
     (7,.U 0 1 1),(22,.R 1 0 0),(4,.U 4 0 1),(20,.R 4 1 1),(5,.S 4 1 1),(4,.U 4 1 1),
     (22,.P 0),(10,.Q 0 5),(2,.Q 4 5),(4,.Q 4 6)]
    (vec 66 0 0 0 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,6,1,1),(2,5,1,1),(5,1,1,2),(5,3,1,3),(6,0,2,3),(6,1,1,2),(6,3,1,3)]
    [(9,.M),(1,.E 1 3),(1,.E 2 (-6)),(1,.E 3 (-8)),(1,.E 4 10),(11,.D 5),
     (4,.D 6),(8,.J 1 5 6),(18,.T 0 2 5),(16,.T 0 2 6),(1,.U 0 1 1),(1,.U 1 0 1),
     (5,.L 3 0 0),(4,.S 3 1 0),(1,.S 4 1 1),(3,.P 0),(3,.Q 1 5),(3,.P 2),
     (1,.Q 4 5)]
    (vec 10 0 10 5 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(2,6,1,1),(5,6,0,0),(5,3,0,0),(6,3,0,0)]
    [(1,.E 0 (-14)),(1,.E 3 (-8)),(1,.E 4 (-20)),(55,.J 2 0 5),(54,.J 2 2 5),(167,.T 0 2 6),
     (6,.L 0 0 1),(36,.L 0 1 1),(42,.R 1 1 1),(6,.L 3 1 0),(10,.U 3 1 1),(17,.U 4 0 1),
     (17,.S 4 1 0),(5,.S 4 1 1),(14,.U 4 1 1),(28,.P 0),(57,.Q 3 5),(21,.Q 4 6)]
    (vec 138 2 0 0 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(5,6,1,1),(5,2,0,0),(6,1,1,2),(6,4,1,3)]
    [(1,.E 2 26),(1,.E 4 65),(25,.D 6),(14,.J 0 2 5),(44,.T 0 2 6),(30,.T 2 5 6),
     (9,.R 0 1 1),(9,.U 0 1 1),(10,.U 1 0 1),(6,.S 1 1 0),(14,.U 2 0 1),(40,.U 3 0 1),
     (16,.L 3 1 0),(9,.L 4 1 1),(36,.P 0),(15,.Q 1 5),(26,.P 2),(21,.Q 2 5)]
    (vec 7 1 13 11 1) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(2,5,1,1),(2,6,1,1),(5,3,1,3),(6,1,1,2),(6,3,0,0)]
    [(6,.M),(1,.E 0 (-22)),(1,.E 1 6),(1,.E 2 (-5)),(1,.E 3 (-39)),(1,.E 4 32),
     (73,.D 5),(47,.T 0 2 5),(44,.T 0 2 6),(63,.T 2 5 6),(30,.L 0 1 1),(11,.U 2 1 1),
     (5,.S 3 1 1),(15,.R 4 1 0),(23,.S 4 1 0),(2,.S 4 1 1),(14,.U 4 1 1),(10,.P 0),
     (3,.Q 1 5),(9,.Q 4 6)]
    (vec 112 0 6 0 51) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(5,6,1,1),(5,1,0,0),(6,1,1,2),(6,3,1,3),(6,4,1,3)]
    [(12,.M),(1,.E 1 6),(1,.E 2 33),(1,.E 3 (-52)),(1,.E 4 38),(64,.D 6),
     (1,.V 1 6 28),(8,.J 3 0 6),(17,.J 4 2 5),(32,.T 2 5 6),(6,.S 1 1 0),(6,.L 3 0 1),
     (28,.L 3 1 0),(4,.U 4 0 1),(30,.R 4 1 0),(8,.P 0),(16,.Q 0 5),(10,.Q 1 5),
     (12,.P 2),(21,.Q 2 5)]
    (vec 13 0 40 10 1) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,0,0),(2,5,0,0),(2,6,0,0),(5,6,1,1)]
    [(1,.E 2 10),(1,.E 3 (-6)),(1,.E 4 9),(2,.R 0 0 1),(2,.R 0 1 0),(4,.U 1 0 1),
     (4,.S 1 1 0),(3,.U 2 0 1),(3,.S 2 1 0),(5,.U 3 0 1),(5,.S 3 1 0),(3,.U 4 0 1),
     (3,.S 4 1 0),(8,.P 0),(8,.P 2)]
    (vec 18 18 23 18 14) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(2,6,1,1),(5,6,1,1),(5,1,1,2),(5,4,1,3),(6,1,0,0),(6,4,1,3)]
    [(38,.M),(1,.E 0 84),(1,.E 1 (-38)),(1,.E 2 68),(1,.E 3 (-75)),(1,.E 4 83),
     (88,.D 5),(1,.V 1 5 11),(16,.J 2 0 5),(252,.T 0 2 6),(96,.T 2 5 6),(4,.S 0 1 0),
     (30,.S 2 1 0),(23,.L 3 0 1),(54,.R 4 0 1),(7,.S 4 1 0),(23,.P 0),(36,.Q 0 6)]
    (vec 38 0 39 12 192) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(5,1,1,2),(5,3,1,3),(5,4,0,0),(6,4,2,3)]
    [(27,.M),(1,.E 0 7),(1,.E 1 (-27)),(1,.E 2 26),(1,.E 3 (-80)),(1,.E 4 50),
     (80,.D 6),(18,.J 0 2 5),(4,.J 2 5 6),(6,.S 0 1 1),(28,.L 3 0 1),(23,.R 4 1 0),
     (13,.S 4 1 0),(13,.U 4 1 1),(24,.P 0),(10,.Q 0 5),(22,.P 2),(42,.Q 4 5),
     (10,.Q 4 6)]
    (vec 28 0 27 6 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(5,1,0,0),(5,3,0,0),(6,1,0,0)]
    [(1,.E 0 6),(56,.A 2 5),(24,.A 4 5),(12,.J 3 0 6),(6,.J 4 2 5),(13,.J 4 5 6),
     (51,.T 0 2 5),(41,.T 2 5 6),(6,.U 2 0 1),(21,.L 3 1 1),(20,.R 4 1 1),(6,.Q 0 6),
     (6,.Q 1 6),(13,.Q 2 5),(7,.Q 2 6)]
    (vec 34 0 42 6 1) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(5,1,0,0),(5,3,0,0),(6,1,1,2),(6,4,0,1)]
    [(1,.E 0 3),(1,.E 3 (-5)),(1,.E 4 15),(12,.D 6),(90,.A 2 5),(1,.V 4 6 (-24)),
     (5,.J 2 0 6),(26,.J 0 2 5),(6,.J 4 2 5),(4,.J 4 5 6),(28,.T 0 2 5),(3,.L 0 1 1),
     (6,.U 2 0 1),(8,.L 3 1 0),(3,.U 3 1 1),(3,.R 4 1 0),(6,.R 4 1 1),(4,.P 0),
     (2,.Q 0 6),(4,.Q 2 5)]
    (vec 18 0 15 0 0) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol113 : Book (shape 1 0 1 0 0 1 1) :=
  [verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(2,5,1,1),(2,6,1,1),(5,1,0,0),(6,1,1,2)]
    [(1,.E 0 34),(1,.E 1 (-26)),(1,.E 2 19),(1,.E 3 (-3)),(1,.E 4 23),(3,.D 0),
     (48,.D 6),(72,.T 2 5 6),(18,.L 0 1 1),(3,.S 0 1 1),(3,.R 1 1 1),(7,.S 1 1 1),
     (17,.U 2 0 1),(18,.S 2 1 1),(11,.R 4 1 0),(14,.R 4 1 1),(2,.U 4 1 1),(16,.P 0),
     (16,.Q 0 5),(13,.Q 2 5),(5,.Q 2 6)]
    (vec (-3) 0 0 0 18) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,6,1,1),(2,5,1,1),(5,6,1,1),(5,0,0,0),(6,4,1,3)]
    [(1,.E 0 3),(1,.E 3 1),(4,.D 6),(4,.A 4 5),(8,.T 0 5 6),(6,.T 2 5 6),
     (3,.U 0 0 1),(4,.L 2 1 0),(1,.U 3 0 1),(2,.R 3 1 0),(2,.P 0),(3,.Q 0 5),
     (1,.P 2)]
    (vec 0 2 1 0 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(2,6,1,1),(5,3,1,3),(5,4,0,0),(6,4,0,0)]
    [(1,.E 0 15),(1,.E 2 9),(1,.E 4 25),(1,.V 3 5 16),(13,.J 2 0 5),(27,.J 1 5 6),
     (25,.T 0 2 5),(48,.T 0 2 6),(9,.L 0 0 1),(9,.R 2 1 1),(4,.L 3 1 0),(3,.S 4 1 0),
     (8,.R 4 1 1),(12,.U 4 1 1),(6,.P 2),(9,.Q 3 5),(13,.Q 4 5),(10,.Q 4 6)]
    (vec 16 0 44 0 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(2,5,0,0),(2,6,1,1),(5,1,1,2),(5,3,2,3),(5,4,1,3),(6,3,1,3)]
    [(55,.M),(1,.E 0 30),(1,.E 1 61),(1,.E 2 53),(1,.E 3 (-65)),(1,.E 4 31),
     (47,.D 5),(110,.D 6),(40,.J 3 5 6),(152,.T 0 2 6),(3,.S 0 1 1),(8,.L 2 1 1),
     (8,.S 2 1 1),(14,.U 2 1 1),(16,.L 3 0 0),(25,.R 4 0 1),(36,.S 4 1 0),(36,.U 4 1 1),
     (47,.P 0),(11,.Q 0 6),(36,.Q 1 5),(5,.Q 1 6),(28,.P 2),(29,.Q 3 5)]
    (vec 56 1 55 0 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(2,6,1,1),(5,3,1,3),(5,4,0,0),(6,3,0,0)]
    [(1,.E 4 21),(50,.A 4 6),(55,.J 2 0 5),(9,.J 2 5 6),(76,.T 0 2 6),(41,.T 2 5 6),
     (14,.L 0 0 1),(11,.R 2 1 0),(19,.U 3 0 1),(7,.S 3 1 1),(13,.R 4 1 0),(9,.S 4 1 0),
     (27,.U 4 1 1),(7,.P 0),(13,.Q 2 6),(4,.Q 3 5),(24,.Q 4 5)]
    (vec 139 0 89 1 4) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,5,0,0),(0,6,1,1),(2,5,0,0),(2,6,1,1),(5,1,0,0),(5,4,2,3)]
    [(7,.M),(1,.E 0 17),(17,.D 6),(8,.J 2 5 6),(70,.T 0 2 6),(10,.U 0 0 1),
     (4,.S 0 1 1),(16,.U 2 0 1),(8,.L 3 1 1),(3,.U 3 1 1),(7,.P 0),(9,.Q 0 5),
     (7,.Q 1 5),(6,.P 2)]
    (vec 8 1 10 9 14) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(5,4,2,3),(6,1,0,0),(6,3,0,0)]
    [(67,.M),(1,.E 0 (-22)),(1,.E 1 (-19)),(1,.E 2 66),(1,.E 3 20),(1,.E 4 155),
     (1069,.A 2 6),(21,.J 4 2 5),(190,.J 0 2 6),(112,.J 4 2 6),(196,.T 0 2 6),(253,.T 2 5 6),
     (6,.L 3 0 1),(60,.S 3 1 1),(31,.R 4 0 1),(10,.S 4 1 0),(45,.P 0),(48,.Q 1 5),
     (42,.Q 2 6),(27,.Q 4 5)]
    (vec 136 0 129 0 92) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(5,6,1,1),(5,1,0,0),(5,3,1,3),(6,1,0,0)]
    [(1,.E 0 (-7)),(1,.E 1 2),(1,.E 2 11),(5,.D 5),(7,.J 3 0 6),(4,.J 0 2 5),
     (4,.J 2 2 5),(9,.J 4 2 5),(73,.T 0 2 6),(29,.T 2 5 6),(6,.U 1 0 1),(4,.S 1 1 0),
     (42,.L 3 1 1),(3,.R 4 1 0),(41,.R 4 1 1),(4,.Q 0 6),(4,.Q 1 5),(6,.Q 2 6)]
    (vec 80 0 80 78 71) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(2,6,1,1),(5,6,0,0),(5,0,1,3),(5,3,1,3),(5,4,1,3),(6,2,0,0),(6,3,1,3)]
    [(63,.M),(1,.E 0 (-4)),(1,.E 1 78),(1,.E 2 60),(1,.E 3 42),(1,.E 4 (-24)),
     (278,.D 5),(90,.T 0 2 5),(535,.T 0 2 6),(15,.S 0 1 1),(15,.S 1 1 1),(15,.S 2 1 1),
     (18,.U 2 1 1),(37,.L 3 0 0),(97,.L 3 1 0),(9,.S 3 1 1),(13,.R 4 1 0),(47,.R 4 1 1),
     (9,.S 4 1 1),(74,.P 0),(76,.Q 1 6),(36,.Q 2 6),(19,.Q 3 6)]
    (vec 63 0 63 2 114) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,1,1),(2,5,1,1),(5,1,1,2),(5,3,0,0),(6,4,1,3)]
    [(1,.E 0 (-11)),(1,.E 2 (-13)),(1,.E 3 (-21)),(1,.E 4 31),(65,.D 6),(13,.Z 1 6),
     (29,.T 2 5 6),(5,.R 0 0 1),(13,.L 0 1 0),(10,.L 0 1 1),(7,.U 0 1 1),(14,.R 2 0 1),
     (9,.U 2 0 1),(9,.S 2 1 1),(16,.L 3 0 1),(3,.U 3 0 1),(10,.S 3 1 1),(12,.U 3 1 1),
     (12,.L 4 0 1),(20,.P 0),(20,.P 2),(26,.Q 4 5)]
    (vec 48 2 1 0 1) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,5,0,0),(0,6,1,1),(5,6,0,0),(5,2,0,0),(6,1,0,0),(6,4,1,3)]
    [(1,.E 2 5),(8,.J 0 2 5),(61,.T 0 2 6),(6,.U 0 1 1),(6,.S 1 1 1),(11,.S 2 1 1),
     (9,.U 2 1 1),(21,.L 3 0 1),(7,.L 3 1 1),(2,.P 0),(6,.Q 1 6),(10,.P 2),
     (15,.Q 2 5)]
    (vec 11 0 44 44 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,1,1),(2,5,1,1),(5,6,0,0),(5,1,1,2),(5,3,1,3),(6,1,1,2),(6,4,1,3)]
    [(9,.M),(1,.E 0 20),(1,.E 2 11),(1,.E 3 (-18)),(1,.E 4 19),(16,.J 0 2 6),
     (20,.U 0 1 1),(18,.S 2 1 1),(4,.U 3 0 1),(5,.U 3 1 1),(6,.S 4 1 0),(8,.S 4 1 1),
     (12,.P 0),(20,.Q 0 5),(14,.P 2),(17,.Q 2 6)]
    (vec 9 52 10 0 10) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,5,0,0),(2,5,0,0),(2,6,1,1),(5,6,0,0),(5,0,0,0),(6,1,1,2),(6,3,1,3)]
    [(6,.M),(1,.E 0 62),(1,.E 1 57),(1,.E 2 61),(1,.E 3 (-94)),(1,.E 4 42),
     (22,.J 0 0 2),(278,.T 0 2 6),(19,.S 0 1 1),(50,.U 0 1 1),(15,.S 1 1 0),(27,.U 1 1 1),
     (56,.U 2 1 1),(5,.L 3 1 0),(21,.R 4 0 0),(59,.U 4 0 1),(25,.S 4 1 1),(17,.U 4 1 1),
     (77,.P 0),(50,.Q 0 5),(63,.Q 1 5),(58,.P 2),(53,.Q 4 5),(43,.Q 4 6)]
    (vec 11 0 6 1 61) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,6,1,1),(2,5,1,1),(5,6,0,0),(5,1,0,0),(5,4,1,3),(6,1,1,2),(6,4,1,3)]
    [(45,.M),(1,.E 0 37),(1,.E 1 26),(1,.E 2 78),(1,.E 3 (-62)),(1,.E 4 117),
     (302,.T 0 2 5),(234,.T 0 2 6),(9,.U 0 1 1),(34,.U 2 0 1),(47,.L 3 1 0),(72,.R 4 1 0),
     (8,.P 0),(54,.Q 0 5),(35,.Q 1 5),(37,.Q 1 6),(22,.Q 2 5),(59,.Q 2 6),
     (30,.Q 3 6)]
    (vec 46 0 45 52 27) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol127 : Book (shape 1 0 1 0 0 1 1) :=
  [verified (shape 1 0 1 0 0 1 1) [(0,5,0,0),(0,6,1,1),(5,1,0,0),(5,4,0,1),(6,1,1,2),(6,4,0,0)]
    [(1,.E 0 32),(1,.E 2 24),(1,.E 3 (-20)),(1,.E 4 13),(30,.D 2),(1,.V 4 5 (-111)),
     (4,.J 2 0 2),(16,.J 0 2 5),(16,.J 0 5 6),(9,.J 2 5 6),(35,.T 0 2 6),(12,.L 0 0 0),
     (3,.L 0 0 1),(20,.R 2 0 1),(4,.R 2 1 1),(8,.L 3 0 0),(4,.U 3 1 1),(17,.R 4 1 0),
     (12,.U 4 1 1),(24,.Q 0 5),(8,.Q 3 6)]
    (vec 4 0 41 1 1) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,6,1,1),(2,5,1,1),(5,6,0,0),(5,1,0,0),(6,1,0,0)]
    [(1,.E 0 7),(34,.T 0 2 5),(31,.T 0 2 6),(2,.L 1 0 0),(2,.U 1 1 1),(2,.L 2 1 1),
     (2,.S 2 1 1),(14,.L 3 1 1),(2,.R 4 1 0),(13,.R 4 1 1),(6,.Q 0 5),(5,.Q 0 6),
     (6,.Q 1 5),(2,.Q 1 6),(4,.Q 2 5),(7,.Q 2 6)]
    (vec 28 0 24 5 1) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,0,0),(5,1,0,0),(5,3,0,0),(6,1,1,2)]
    [(1,.E 0 13),(1,.E 2 15),(1,.E 3 (-19)),(26,.D 6),(115,.A 2 5),(18,.J 0 2 5),
     (25,.J 2 2 5),(15,.J 4 2 5),(17,.T 2 5 6),(4,.L 0 1 1),(13,.L 2 0 0),(10,.U 2 0 1),
     (1,.L 3 1 0),(5,.R 4 0 0),(9,.U 4 0 1),(4,.R 4 1 0),(15,.P 0),(2,.Q 0 6),
     (7,.Q 1 6)]
    (vec 0 0 0 0 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,5,0,0),(0,6,0,0),(2,5,0,0),(5,6,0,0),(5,1,0,0),(6,1,2,2)]
    [(1,.E 0 26),(1,.E 2 152),(1,.E 3 (-128)),(1,.E 4 129),(76,.D 0),(112,.D 2),
     (134,.D 6),(69,.J 0 0 2),(28,.J 2 0 2),(41,.J 4 2 6),(10,.U 0 0 1),(18,.S 0 1 1),
     (37,.U 0 1 1),(55,.S 1 1 0),(55,.U 1 1 1),(13,.U 2 0 1),(17,.S 2 1 1),(37,.U 2 1 1),
     (92,.L 3 1 0),(34,.U 3 1 1),(96,.R 4 1 0),(35,.U 4 1 1),(83,.P 0),(118,.Q 0 5),
     (14,.Q 1 5),(11,.Q 1 6),(56,.P 2),(125,.Q 2 5)]
    (vec (-74) (-24) (-108) 24 32) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(5,1,0,0),(5,3,0,0),(6,1,0,0)]
    [(1,.E 1 4),(65,.A 2 5),(7,.J 3 0 6),(19,.J 4 2 5),(36,.T 2 5 6),(5,.L 0 1 0),
     (2,.U 0 1 1),(4,.L 2 0 0),(3,.U 2 0 1),(7,.L 3 1 1),(2,.R 4 1 0),(5,.R 4 1 1),
     (3,.P 0),(9,.Q 1 6)]
    (vec 21 0 12 1 11) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(2,6,1,1),(5,6,0,0),(5,1,0,0),(6,1,0,0)]
    [(1,.E 0 27),(1,.E 1 18),(22,.J 2 2 5),(91,.T 0 2 6),(5,.S 0 1 1),(6,.U 0 1 1),
     (4,.S 1 1 1),(7,.U 2 1 1),(31,.L 3 1 1),(42,.R 4 1 1),(12,.Q 0 5),(12,.Q 0 6),
     (11,.Q 1 5),(18,.Q 1 6),(18,.Q 2 5),(7,.Q 2 6)]
    (vec 77 0 66 1 8) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(2,6,1,1),(5,4,0,0),(6,3,1,3),(6,4,1,1)]
    [(55,.M),(1,.E 0 90),(1,.E 1 (-97)),(1,.E 2 76),(1,.E 3 (-75)),(1,.E 4 109),
     (1,.V 4 6 (-330)),(14,.J 1 5 6),(25,.J 3 5 6),(330,.T 0 2 6),(195,.T 2 5 6),(7,.U 0 0 1),
     (1,.S 0 1 1),(21,.L 2 0 1),(12,.S 3 1 0),(3,.R 4 0 1),(1,.L 4 1 0),(26,.S 4 1 0),
     (34,.R 4 1 1),(61,.U 4 1 1),(17,.P 0),(15,.Q 0 5),(42,.P 2),(47,.Q 3 5),
     (16,.Q 3 6),(80,.Q 4 5),(35,.Q 4 6)]
    (vec 93 2 216 1 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(2,5,1,1),(2,6,0,0),(5,1,1,2),(5,3,0,0),(6,4,2,3)]
    [(16,.M),(1,.E 0 (-16)),(1,.E 1 (-33)),(1,.E 2 174),(1,.E 3 (-39)),(1,.E 4 299),
     (256,.D 6),(69,.J 0 5 6),(128,.J 1 5 6),(1,.J 4 5 6),(7,.L 0 1 0),(73,.L 0 1 1),
     (48,.U 0 1 1),(31,.U 1 0 1),(81,.R 1 1 0),(33,.U 1 1 1),(31,.S 2 1 1),(104,.U 3 0 1),
     (121,.S 3 1 1),(40,.U 3 1 1),(41,.U 4 0 1),(160,.P 0),(25,.P 2),(72,.Q 4 5)]
    (vec 389 124 20 0 309) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(5,6,0,0),(5,4,0,0),(6,1,1,2),(6,3,0,0)]
    [(10,.M),(1,.E 0 15),(1,.E 3 (-18)),(1,.E 4 44),(14,.J 0 2 5),(12,.J 0 2 6),
     (48,.T 0 2 6),(5,.L 0 1 1),(5,.U 3 0 1),(11,.S 3 1 1),(17,.R 4 1 0),(8,.S 4 1 1),
     (7,.U 4 1 1),(11,.Q 0 5),(10,.P 2),(10,.Q 2 6),(6,.Q 3 6),(10,.Q 4 5)]
    (vec 78 36 61 1 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,1,1),(2,5,0,0),(2,6,1,1),(5,1,1,2),(6,3,0,0)]
    [(94,.M),(1,.E 0 (-119)),(1,.E 1 94),(1,.E 2 (-389)),(1,.E 3 700),(1,.E 4 (-56)),
     (792,.D 5),(8,.J 4 5 6),(347,.L 0 0 1),(331,.U 2 0 1),(16,.S 2 1 1),(305,.U 3 0 1),
     (8,.R 3 1 1),(293,.S 3 1 1),(280,.P 0),(220,.Q 1 5),(36,.P 2),(15,.Q 2 5)]
    (vec 1370 0 94 0 3) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,1,1),(2,5,1,1),(5,6,0,0),(5,1,0,0),(6,1,1,2),(6,4,1,3)]
    [(1,.E 0 17),(1,.E 1 15),(1,.E 2 26),(1,.E 3 (-32)),(1,.E 4 10),(37,.D 6),
     (12,.J 0 2 6),(23,.U 0 0 1),(12,.S 0 1 1),(2,.U 0 1 1),(31,.U 2 0 1),(12,.S 2 1 1),
     (10,.L 3 0 1),(9,.L 3 1 1),(18,.R 4 1 0),(7,.U 4 1 1),(15,.P 0),(24,.Q 0 5),
     (25,.Q 1 5),(9,.P 2),(17,.Q 2 6)]
    (vec 1 0 2 2 27) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(5,1,1,2),(5,3,0,0),(5,4,0,0),(6,4,2,3)]
    [(8,.M),(1,.E 1 (-6)),(1,.E 2 5),(1,.E 3 (-8)),(1,.E 4 24),(10,.D 6),
     (12,.J 0 2 5),(9,.J 4 2 6),(9,.J 1 5 6),(5,.T 0 2 6),(4,.R 1 1 0),(3,.L 3 0 1),
     (6,.U 3 0 1),(6,.S 3 1 1),(8,.P 0),(4,.P 2),(7,.Q 4 5),(6,.Q 4 6)]
    (vec 11 3 9 0 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(0,6,0,0),(5,1,0,0),(5,4,0,1),(6,4,0,0)]
    [(16,.M),(1,.E 0 38),(1,.E 1 (-16)),(1,.E 2 16),(1,.E 3 (-9)),(1,.E 4 62),
     (1,.V 4 5 (-104)),(21,.J 0 2 5),(17,.J 0 2 6),(20,.J 0 5 6),(8,.J 3 5 6),(10,.U 3 0 1),
     (15,.L 3 1 0),(26,.R 4 1 1),(10,.Q 0 5),(11,.P 2),(12,.Q 3 6),(16,.Q 4 6)]
    (vec 46 0 112 0 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(2,5,0,0),(2,6,1,1),(5,6,0,0),(5,1,0,0),(6,1,1,2),(6,3,1,3)]
    [(10,.M),(1,.E 0 32),(1,.E 1 307),(1,.E 2 569),(1,.E 3 (-402)),(1,.E 4 1025),
     (512,.D 6),(2381,.T 0 2 6),(449,.U 0 0 1),(283,.S 0 1 1),(37,.S 1 1 0),(165,.S 1 1 1),
     (67,.U 1 1 1),(121,.U 2 1 1),(595,.L 3 1 0),(203,.U 3 1 1),(543,.R 4 1 1),(67,.U 4 1 1),
     (323,.P 0),(296,.Q 0 5),(127,.Q 0 6),(182,.Q 1 5),(182,.Q 1 6),(218,.P 2),
     (616,.Q 2 5),(397,.Q 4 6)]
    (vec 502 0 10 0 1190) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol141 : Book (shape 1 0 1 0 0 1 1) :=
  [verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,0,0),(2,5,0,0),(2,6,1,1),(5,6,0,0),(5,0,2,3),(6,1,1,2)]
    [(13,.M),(1,.E 0 21),(1,.E 2 (-12)),(1,.E 3 17),(42,.D 6),(18,.U 0 0 1),
     (12,.R 1 1 0),(5,.S 1 1 1),(3,.U 1 1 1),(12,.U 2 0 1),(4,.R 3 0 1),(17,.S 4 1 1),
     (4,.U 4 1 1),(18,.P 0),(18,.Q 0 5),(13,.Q 2 5)]
    (vec 76 0 13 3 8) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(0,6,1,1),(5,6,0,0),(5,1,1,2),(5,3,1,3),(6,1,1,2),(6,4,0,0)]
    [(18,.M),(1,.E 0 15),(1,.E 1 24),(1,.E 2 18),(1,.E 3 (-39)),(1,.E 4 46),
     (52,.D 5),(1,.V 1 5 16),(13,.J 2 2 5),(56,.T 0 2 6),(3,.S 0 1 0),(49,.L 3 0 0),
     (7,.R 4 0 0),(21,.R 4 0 1),(23,.Q 0 5),(7,.Q 0 6),(2,.Q 1 5),(14,.P 2),
     (12,.Q 2 5),(28,.Q 3 6)]
    (vec 18 0 81 0 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,0,0),(2,6,1,1),(5,1,0,0),(6,1,0,0),(6,3,1,3)]
    [(1,.E 0 23),(1,.E 2 46),(17,.J 4 5 6),(137,.T 2 5 6),(5,.S 0 1 1),(9,.U 0 1 1),
     (9,.S 1 1 0),(5,.S 1 1 1),(11,.U 1 1 1),(15,.L 2 0 0),(13,.L 2 1 1),(9,.L 3 1 1),
     (20,.R 4 0 1),(28,.R 4 1 1),(29,.P 0),(27,.Q 0 5),(7,.Q 1 5),(11,.Q 1 6),
     (12,.P 2),(14,.Q 2 5)]
    (vec 16 0 9 11 56) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,0,0),(2,5,0,0),(2,6,0,0),(5,6,0,0),(5,2,2,3),(6,0,1,3),(6,2,1,3)]
    [(1,.E 0 58),(1,.E 2 115),(1,.E 3 13),(1,.E 4 29),(45,.D 6),(24,.L 0 0 0),
     (16,.U 0 1 1),(6,.S 1 1 0),(14,.L 1 1 1),(45,.S 1 1 1),(65,.U 1 1 1),(25,.S 2 1 1),
     (41,.S 3 1 1),(12,.U 3 1 1),(51,.R 4 0 0),(22,.S 4 1 1),(40,.U 4 1 1),(91,.P 0),
     (13,.Q 0 6),(104,.P 2),(75,.Q 2 5),(17,.Q 2 6),(84,.Q 3 6),(59,.Q 4 5)]
    (vec 0 0 69 3 27) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(0,6,0,0),(2,5,0,0),(5,6,0,0),(5,4,0,1),(6,4,0,0)]
    [(19,.M),(1,.E 0 29),(1,.E 1 (-18)),(1,.E 2 19),(1,.E 3 (-10)),(1,.E 4 41),
     (1,.V 4 5 (-89)),(17,.J 0 2 6),(3,.U 3 0 1),(5,.S 3 1 0),(3,.U 3 1 1),(11,.R 4 1 1),
     (6,.S 4 1 1),(6,.U 4 1 1),(8,.Q 0 5),(1,.Q 0 6),(13,.P 2),(17,.Q 3 5),
     (4,.Q 3 6),(8,.Q 4 5),(17,.Q 4 6)]
    (vec 24 0 78 1 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,0,0),(2,5,0,0),(2,6,1,1),(5,4,0,1),(6,3,0,0)]
    [(1,.E 0 (-60)),(1,.E 1 (-15)),(1,.E 2 65),(1,.E 3 (-139)),(1,.E 4 33),(1,.V 4 5 (-602)),
     (103,.J 1 5 6),(36,.J 2 5 6),(109,.L 0 0 1),(13,.S 0 1 1),(15,.S 1 1 1),(32,.R 2 0 0),
     (34,.L 2 1 0),(7,.S 3 1 1),(19,.U 4 0 1),(83,.L 4 1 0),(90,.U 4 1 1),(61,.P 0),
     (30,.Q 0 5),(13,.P 2),(26,.Q 3 6),(156,.Q 4 5),(13,.Q 4 6)]
    (vec 241 4 3 0 234) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,0,0),(2,5,0,0),(2,6,1,1),(5,6,0,0),(5,0,0,1),(6,1,1,2),(6,3,1,3)]
    [(1,.E 0 116),(1,.E 1 80),(1,.E 2 125),(1,.E 3 (-81)),(1,.E 4 182),(1,.V 0 5 (-589)),
     (19,.S 0 1 1),(82,.U 0 1 1),(13,.U 1 0 1),(22,.S 1 1 0),(58,.U 1 1 1),(38,.U 2 0 1),
     (12,.S 2 1 1),(99,.U 2 1 1),(29,.R 3 1 1),(56,.U 3 1 1),(68,.U 4 0 1),(9,.R 4 1 1),
     (36,.S 4 1 1),(47,.U 4 1 1),(159,.P 0),(65,.Q 0 5),(6,.Q 0 6),(153,.Q 1 5),
     (108,.P 2),(145,.Q 4 5),(54,.Q 4 6)]
    (vec 1 7 1 3 40) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,0,0),(2,5,0,0),(2,6,0,0),(5,6,0,0),(5,1,0,0),(6,1,0,1)]
    [(1,.E 0 11),(1,.E 2 51),(1,.E 3 (-28)),(1,.E 4 28),(1,.V 1 6 (-57)),(10,.R 0 1 1),
     (1,.S 1 1 0),(15,.S 1 1 1),(14,.U 1 1 1),(10,.L 2 1 1),(11,.L 3 1 0),(17,.U 3 1 1),
     (11,.R 4 1 0),(17,.U 4 1 1),(25,.P 0),(17,.Q 0 5),(21,.Q 0 6),(25,.P 2),
     (17,.Q 2 5),(21,.Q 2 6)]
    (vec 1 1 0 17 16) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(0,6,0,0),(2,5,0,0),(5,6,0,0),(5,2,0,0),(6,0,1,3),(6,1,1,2),(6,3,1,3)]
    [(60,.M),(1,.E 0 25),(1,.E 1 22),(1,.E 3 37),(1,.E 4 79),(64,.D 6),
     (38,.J 4 2 6),(11,.U 0 1 1),(11,.U 1 1 1),(18,.U 2 1 1),(39,.L 3 0 0),(19,.S 3 1 1),
     (22,.U 4 1 1),(41,.P 0),(51,.Q 1 5),(42,.P 2),(35,.Q 2 5),(34,.Q 3 5)]
    (vec 60 1 60 1 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,0,0),(2,5,0,0),(2,6,1,1),(5,6,0,0),(5,2,1,3),(6,1,0,0),(6,3,1,3)]
    [(10,.M),(1,.E 0 15),(1,.E 1 14),(1,.E 2 61),(1,.E 3 (-28)),(1,.E 4 29),
     (9,.U 0 0 1),(8,.U 0 1 1),(22,.S 1 1 1),(9,.U 1 1 1),(18,.U 2 1 1),(17,.R 4 0 1),
     (27,.R 4 1 1),(9,.S 4 1 1),(38,.P 0),(17,.Q 1 6),(18,.P 2),(33,.Q 2 5),
     (46,.Q 4 5)]
    (vec 13 0 16 2 63) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,0,0),(2,5,0,0),(2,6,0,0),(5,6,0,0),(5,0,0,0),(6,1,1,2)]
    [(1,.E 0 92),(1,.E 2 193),(1,.E 3 (-58)),(1,.E 4 106),(39,.D 6),(45,.R 0 1 1),
     (23,.U 0 1 1),(65,.U 1 0 1),(70,.S 1 1 1),(26,.U 1 1 1),(76,.L 2 1 1),(143,.L 4 0 0),
     (60,.U 4 0 1),(60,.S 4 1 1),(36,.U 4 1 1),(152,.P 0),(93,.Q 0 5),(76,.Q 0 6),
     (34,.Q 1 5),(7,.Q 1 6),(165,.P 2),(104,.Q 2 6),(134,.Q 3 6),(64,.Q 4 5)]
    (vec 0 1 1 10 3) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,0,0),(2,6,1,1),(5,6,0,0),(5,2,0,0),(6,1,0,0)]
    [(1,.E 0 12),(1,.E 2 44),(8,.J 0 2 5),(9,.R 0 1 0),(12,.U 0 1 1),(16,.U 1 0 1),
     (14,.S 1 1 1),(15,.U 2 1 1),(11,.L 3 0 0),(26,.L 4 1 0),(17,.R 4 1 1),(26,.P 0),
     (21,.Q 0 6),(42,.Q 2 5)]
    (vec 50 0 0 5 89) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(0,6,0,0),(2,5,0,0),(5,6,0,0),(5,1,0,0),(6,2,0,0)]
    [(1,.E 0 6),(1,.E 2 23),(1,.E 3 17),(8,.J 4 2 6),(4,.L 1 1 0),(4,.S 1 1 0),
     (7,.S 1 1 1),(6,.U 1 1 1),(8,.S 2 1 1),(6,.L 3 0 0),(22,.L 3 1 0),(20,.R 4 1 1),
     (13,.P 0),(20,.Q 0 5),(4,.P 2),(14,.Q 2 5),(34,.Q 2 6),(10,.Q 3 6)]
    (vec 1 1 3 10 15) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(0,6,0,0),(2,5,0,0),(2,6,0,0),(5,6,0,0),(5,1,1,2),(6,0,1,3),(6,1,1,2),(6,2,1,3),(6,3,1,3),(6,4,1,3)]
    [(10,.M),(1,.E 0 26),(1,.E 1 6),(1,.E 2 29),(1,.E 3 (-33)),(1,.E 4 42),
     (9,.S 0 1 1),(6,.S 1 1 1),(11,.U 1 1 1),(9,.S 2 1 1),(13,.L 3 0 0),(5,.S 3 1 1),
     (14,.U 3 1 1),(13,.R 4 0 0),(5,.S 4 1 1),(14,.U 4 1 1),(26,.P 0),(14,.Q 0 5),
     (17,.Q 0 6),(13,.Q 1 5),(26,.P 2),(14,.Q 2 5),(17,.Q 2 6),(9,.Q 3 5),
     (8,.Q 4 5)]
    (vec 12 59 10 1 0) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol155 : Book (shape 1 0 1 0 0 1 1) :=
  [verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(2,5,0,0),(2,6,1,1),(5,6,0,0),(5,0,1,3),(5,1,1,2),(5,3,1,3),(5,4,1,3),(6,1,0,0),(6,4,1,3)]
    [(32,.M),(1,.E 0 11),(1,.E 1 17),(1,.E 2 57),(1,.E 3 53),(1,.E 4 49),
     (176,.T 0 2 6),(5,.S 0 1 1),(5,.S 1 1 1),(8,.U 1 1 1),(23,.L 3 0 1),(2,.S 3 1 1),
     (28,.R 4 1 1),(15,.S 4 1 1),(21,.P 0),(32,.Q 0 6),(18,.Q 1 5),(3,.Q 1 6),
     (53,.Q 2 5),(17,.Q 2 6),(5,.Q 3 5)]
    (vec 33 0 33 0 57) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(0,6,0,0),(2,5,0,0),(2,6,0,0),(5,6,0,0),(5,1,0,0),(5,2,1,3),(6,0,1,3),(6,4,1,3)]
    [(24,.M),(1,.E 0 81),(1,.E 2 98),(1,.E 4 67),(9,.U 0 1 1),(21,.S 1 1 1),
     (21,.U 1 1 1),(9,.S 2 1 1),(24,.L 3 1 0),(41,.L 3 1 1),(7,.U 3 1 1),(17,.U 4 0 1),
     (46,.R 4 1 0),(19,.R 4 1 1),(18,.U 4 1 1),(42,.P 0),(59,.Q 0 5),(76,.Q 0 6),
     (42,.P 2),(65,.Q 2 5),(54,.Q 2 6),(50,.Q 3 6)]
    (vec 25 0 27 12 19) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(2,5,0,0),(5,6,0,0),(5,0,0,0),(5,3,1,3),(6,1,1,2),(6,2,0,0)]
    [(121,.M),(1,.E 0 122),(1,.E 1 181),(1,.E 3 (-17)),(1,.E 4 (-111)),(129,.J 3 0 6),
     (333,.T 0 2 6),(53,.S 0 1 1),(32,.S 1 1 0),(43,.U 2 1 1),(81,.L 3 1 0),(103,.R 3 1 0),
     (46,.U 3 1 1),(57,.S 4 1 1),(140,.P 0),(101,.Q 0 5),(86,.Q 1 5),(128,.Q 1 6),
     (124,.P 2),(46,.Q 2 6),(57,.Q 3 6),(59,.Q 4 5)]
    (vec 121 2 122 0 0) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(2,5,0,0),(2,6,1,1),(5,6,0,0),(5,0,1,3),(5,1,1,2),(5,3,1,1),(5,4,1,3),(6,1,1,2)]
    [(91,.M),(1,.E 0 27),(1,.E 1 34),(1,.E 2 91),(1,.E 3 (-37)),(1,.E 4 120),
     (168,.D 6),(1,.V 3 5 (-288)),(179,.T 0 2 6),(7,.U 0 1 1),(20,.L 3 1 0),(14,.S 3 1 1),
     (54,.R 4 0 0),(63,.S 4 1 1),(42,.P 0),(27,.Q 1 6),(35,.P 2),(91,.Q 2 5),
     (14,.Q 4 6)]
    (vec 101 38 91 0 1) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,1,1),(2,5,1,1),(2,6,0,0),(5,6,0,0),(5,1,0,0),(6,1,0,0)]
    [(1,.E 2 15),(30,.U 0 1 1),(22,.U 1 0 1),(8,.S 1 1 0),(22,.S 1 1 1),(18,.U 1 1 1),
     (25,.U 2 0 1),(30,.S 2 1 1),(30,.L 3 0 1),(52,.L 3 1 1),(21,.R 4 1 0),(31,.R 4 1 1),
     (10,.P 0),(60,.Q 0 5),(32,.Q 2 6)]
    (vec 198 0 148 200 130) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,1,1),(0,5,0,0),(0,6,0,0),(2,5,0,0),(2,6,1,1),(5,6,0,0),(5,1,1,2),(5,3,0,0),(5,4,1,3),(6,3,1,3)]
    [(19,.M),(1,.E 1 19),(1,.E 3 (-23)),(1,.E 4 32),(31,.D 6),(17,.L 3 1 0),
     (4,.S 3 1 1),(8,.R 4 0 1),(12,.P 0),(5,.Q 0 6),(6,.Q 2 5),(6,.Q 3 5),
     (17,.Q 4 5),(6,.Q 4 6)]
    (vec 25 2 20 0 20) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,5,0,0),(0,6,0,0),(2,5,0,0),(2,6,0,0),(5,6,0,0),(5,0,0,1),(5,1,1,2),(5,4,0,0),(6,1,1,2),(6,2,0,1)]
    [(3,.M),(1,.E 0 20),(1,.E 2 77),(1,.E 3 (-98)),(1,.E 4 71),(1,.V 0 5 (-30)),
     (1,.V 2 6 (-315)),(66,.J 0 0 2),(32,.J 2 0 2),(24,.U 0 0 1),(13,.S 0 1 1),(6,.U 0 1 1),
     (31,.L 1 1 0),(36,.U 1 1 1),(10,.L 2 0 1),(9,.R 2 1 0),(16,.U 2 1 1),(88,.L 3 0 0),
     (17,.S 3 1 1),(24,.U 3 1 1),(10,.R 4 0 0),(24,.U 4 1 1),(70,.P 0),(67,.Q 0 5),
     (31,.Q 1 6),(75,.P 2),(39,.Q 2 6),(69,.Q 4 5)]
    (vec 5 97 7 2 1) (by decide +kernel),
   verified (shape 1 0 1 0 0 1 1) [(0,2,0,0),(0,5,0,0),(0,6,0,0),(2,5,0,0),(2,6,0,0),(5,6,0,0),(5,0,0,1),(6,0,1,1),(6,1,1,2),(6,2,1,1),(6,3,1,3),(6,4,1,3)]
    [(1,.E 0 35),(1,.E 1 7),(1,.E 2 64),(1,.E 3 (-4)),(1,.E 4 50),(1,.V 0 5 (-344)),
     (1,.V 0 6 (-358)),(1,.V 2 6 (-199)),(19,.S 0 1 1),(5,.U 0 1 1),(22,.L 1 0 0),(24,.S 1 1 0),
     (16,.S 1 1 1),(67,.U 1 1 1),(32,.L 2 1 1),(16,.S 2 1 1),(3,.L 3 0 0),(11,.S 3 1 0),
     (1,.S 3 1 1),(11,.U 3 1 1),(76,.R 4 0 0),(17,.L 4 1 1),(31,.S 4 1 1),(24,.U 4 1 1),
     (115,.P 0),(22,.Q 0 5),(66,.Q 1 5),(118,.P 2),(12,.Q 3 6),(85,.Q 4 5)]
    (vec 0 3 3 1 0) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol163 : Book (shape 1 1 0 0 0 1 1) :=
  [verified (shape 1 1 0 0 0 1 1) [(1,6,1,1),(5,6,1,1),(5,1,1,2),(6,4,1,3)]
    [(1,.E 3 (-9)),(1,.E 4 9),(14,.D 0),(8,.D 5),(6,.D 6),(1,.V 1 5 4),
     (4,.J 0 0 6),(4,.T 0 1 6),(39,.T 1 5 6),(2,.L 2 0 1),(5,.S 2 1 0),(9,.U 3 0 1),
     (11,.U 4 0 1),(7,.P 1),(2,.Q 1 5),(2,.Q 3 6)]
    (vec (-13) 0 26 13 20) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,6,1,1),(1,5,1,1),(5,6,1,1)]
    [(1,.E 0 2),(1,.E 1 4),(1,.E 2 4),(8,.D 5),(5,.D 6),(2,.J 3 0 1),
     (34,.T 0 5 6),(39,.T 1 5 6),(1,.U 0 0 1),(2,.S 1 1 0),(6,.R 2 0 1),(1,.U 2 0 1),
     (3,.L 3 0 1),(4,.S 3 1 0),(8,.S 4 1 0),(4,.P 0),(1,.Q 0 5),(5,.P 1),
     (3,.Q 1 6),(3,.Q 2 6),(1,.Q 4 5)]
    (vec 0 1 16 9 7) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,6,1,1),(1,5,1,1),(1,6,1,1),(5,1,1,2)]
    [(1,.M),(1,.E 0 4),(1,.E 2 (-9)),(1,.E 3 (-27)),(1,.E 4 6),(12,.D 5),
     (18,.D 6),(9,.J 2 0 5),(37,.T 0 1 6),(51,.T 1 5 6),(3,.S 0 1 1),(3,.S 1 1 1),
     (8,.U 2 1 1),(1,.L 3 0 1),(4,.S 3 1 0),(6,.S 3 1 1),(7,.U 3 1 1),(11,.L 4 1 1),
     (3,.S 4 1 1),(8,.P 0),(4,.P 1)]
    (vec 1 1 34 20 38) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(5,6,1,1),(5,0,1,2),(5,1,1,2),(6,1,1,2)]
    [(1,.E 0 24),(1,.E 1 18),(1,.E 3 (-50)),(26,.D 0),(24,.D 1),(42,.D 5),
     (42,.D 6),(1,.V 0 5 99),(54,.T 1 5 6),(5,.L 0 0 1),(4,.U 0 0 1),(5,.L 0 1 0),
     (4,.S 0 1 0),(26,.R 1 1 0),(13,.R 2 0 1),(13,.S 2 1 0),(26,.L 3 0 1),(12,.U 4 0 1),
     (12,.S 4 1 0),(34,.P 0),(18,.P 1)]
    (vec (-24) 30 (-38) 38 (-18)) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(1,6,1,1),(5,6,1,1),(5,0,0,0),(6,4,1,3)]
    [(1,.E 0 20),(1,.E 1 (-3)),(1,.E 2 58),(1,.E 4 13),(94,.D 0),(56,.D 6),
     (17,.J 2 0 6),(56,.T 0 1 6),(57,.T 0 5 6),(310,.T 1 5 6),(20,.U 0 0 1),(3,.S 1 1 0),
     (58,.L 2 1 0),(37,.U 3 0 1),(38,.L 3 1 0),(61,.U 4 0 1),(16,.S 4 1 0),(33,.P 0),
     (35,.Q 0 5),(42,.P 1),(38,.Q 1 5),(26,.Q 4 5)]
    (vec (-94) 12 44 42 142) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(1,6,1,1),(5,6,1,1),(6,1,1,2),(6,2,1,3)]
    [(1,.E 0 28),(1,.E 1 20),(1,.E 2 32),(1,.E 3 (-22)),(1,.E 4 (-12)),(44,.D 5),
     (1,.V 2 6 4),(12,.J 2 0 6),(68,.T 0 1 6),(128,.T 1 5 6),(4,.L 0 0 1),(24,.U 1 0 1),
     (4,.S 1 1 0),(27,.R 2 0 1),(1,.S 2 1 0),(34,.U 3 0 1),(27,.U 4 0 1),(13,.S 4 1 0),
     (40,.P 0),(21,.P 1),(19,.Q 1 5)]
    (vec 0 0 84 24 13) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(1,5,1,1),(1,6,1,1),(5,0,0,0),(6,1,1,2)]
    [(1,.E 1 (-5)),(1,.E 3 (-39)),(1,.E 4 29),(48,.D 0),(16,.D 6),(16,.J 2 0 5),
     (4,.J 2 0 6),(22,.T 0 1 6),(203,.T 1 5 6),(7,.U 0 1 1),(3,.R 1 0 0),(7,.S 1 1 1),
     (9,.U 1 1 1),(16,.U 2 1 1),(27,.R 3 1 1),(8,.U 3 1 1),(23,.L 4 1 1),(10,.S 4 1 1),
     (7,.P 0),(18,.Q 0 5),(8,.Q 4 6)]
    (vec (-48) 36 36 58 88) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,6,1,1),(1,5,1,1),(1,6,1,1),(5,0,0,0)]
    [(1,.E 0 18),(1,.E 1 (-2)),(1,.E 2 (-36)),(4,.D 5),(38,.D 6),(30,.J 2 0 5),
     (98,.T 0 1 6),(186,.T 1 5 6),(2,.S 0 1 1),(5,.U 0 1 1),(8,.S 1 1 1),(3,.U 1 1 1),
     (24,.U 2 1 1),(13,.R 3 1 0),(13,.L 3 1 1),(5,.R 3 1 1),(18,.U 3 1 1),(24,.L 4 1 1),
     (12,.S 4 1 1),(23,.P 0),(18,.Q 0 5),(9,.P 1),(4,.Q 4 5)]
    (vec 0 32 72 46 111) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(5,6,1,1),(5,1,0,0),(6,0,1,2),(6,1,1,2)]
    [(1,.E 0 20),(1,.E 1 21),(1,.E 2 16),(62,.D 0),(72,.D 1),(120,.D 6),
     (1,.V 0 6 129),(1,.V 1 6 95),(12,.J 3 0 1),(48,.J 0 0 6),(28,.J 4 1 6),(133,.T 1 5 6),
     (66,.L 0 0 1),(2,.U 0 0 1),(8,.S 0 1 0),(5,.S 1 1 0),(55,.U 2 0 1),(39,.L 2 1 0),
     (23,.L 3 0 1),(6,.U 3 0 1),(62,.L 3 1 0),(30,.U 4 0 1),(18,.R 4 1 0),(40,.P 0),
     (20,.Q 0 5),(80,.P 1),(24,.Q 1 5),(84,.Q 2 5)]
    (vec (-62) (-72) (-20) 92 32) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(5,0,0,0),(6,0,2,2),(6,1,1,2),(6,4,2,3)]
    [(7,.M),(1,.E 0 4),(1,.E 1 4),(1,.E 2 14),(1,.E 3 (-18)),(1,.E 4 6),
     (21,.D 1),(25,.D 5),(41,.D 6),(25,.N 0),(24,.J 0 0 6),(5,.J 4 1 5),
     (2,.S 0 1 1),(2,.S 1 1 1),(16,.L 2 1 0),(2,.U 2 1 1),(12,.L 3 1 0),(4,.U 3 1 1),
     (4,.L 4 0 1),(4,.S 4 1 1),(8,.P 0),(8,.P 1),(5,.Q 1 5),(8,.Q 4 5)]
    (vec (-147) (-14) 0 1 24) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,1,1),(1,5,1,1),(5,6,0,0),(5,0,1,2),(6,0,1,2)]
    [(1,.E 0 12),(1,.E 1 13),(1,.E 2 (-10)),(1,.E 3 23),(6,.D 6),(45,.T 0 1 6),
     (5,.U 0 0 1),(7,.S 1 1 1),(11,.R 2 0 1),(6,.U 2 1 1),(6,.L 3 0 1),(2,.S 3 1 1),
     (15,.U 3 1 1),(4,.S 4 1 0),(10,.L 4 1 1),(4,.S 4 1 1),(6,.U 4 1 1),(12,.P 0),
     (16,.Q 0 5),(16,.P 1),(16,.Q 1 6),(7,.Q 2 5)]
    (vec 25 2 37 7 13) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(5,0,0,0),(5,2,0,0),(6,0,0,0)]
    [(1,.E 0 16),(1,.E 4 10),(46,.D 0),(177,.A 1 5),(28,.J 1 1 5),(32,.J 3 1 5),
     (83,.T 1 5 6),(17,.R 1 0 0),(7,.L 1 0 1),(12,.L 2 1 1),(9,.L 3 0 1),(8,.L 3 1 0),
     (6,.R 3 1 1),(6,.L 4 1 0),(8,.U 4 1 1),(4,.P 0),(19,.Q 0 6),(8,.Q 4 6)]
    (vec (-46) 32 10 6 46) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(5,0,1,2),(6,0,0,0),(6,2,0,0)]
    [(1,.E 1 5),(1,.E 2 (-1)),(1,.E 3 7),(14,.D 0),(4,.D 5),(83,.A 1 6),
     (6,.J 3 1 6),(27,.J 4 1 6),(12,.T 1 5 6),(2,.L 0 0 1),(6,.R 1 1 0),(1,.S 1 1 0),
     (1,.S 2 1 1),(7,.L 3 0 0),(4,.Q 0 5)]
    (vec (-14) 0 (-6) 2 5) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(1,6,1,1),(5,6,0,0),(5,0,1,2),(6,0,1,2)]
    [(1,.E 0 309),(1,.E 1 410),(1,.E 2 (-13)),(1,.E 3 241),(1,.E 4 (-48)),(386,.D 5),
     (1,.V 0 5 90),(121,.J 3 0 1),(49,.S 0 1 0),(279,.R 1 1 1),(29,.S 1 1 1),(63,.U 1 1 1),
     (14,.S 2 1 1),(130,.L 3 0 0),(18,.S 3 1 0),(94,.U 3 1 1),(63,.L 4 1 1),(120,.S 4 1 1),
     (115,.U 4 1 1),(268,.P 0),(50,.Q 0 5),(222,.Q 0 6),(236,.P 1),(67,.Q 1 5),
     (80,.Q 3 6)]
    (vec 55 3 0 1 (-977)) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol177 : Book (shape 1 1 0 0 0 1 1) :=
  [verified (shape 1 1 0 0 0 1 1) [(0,6,1,1),(1,6,1,1),(5,0,1,2),(5,1,1,2),(6,2,0,0)]
    [(2,.M),(1,.E 0 2),(1,.E 4 5),(10,.D 0),(20,.D 5),(1,.V 0 5 26),
     (1,.V 1 5 17),(16,.T 0 1 6),(16,.T 1 5 6),(3,.U 2 0 1),(5,.R 2 1 1),(8,.L 3 0 0),
     (3,.U 3 1 1),(3,.L 4 0 1),(4,.P 0)]
    (vec (-8) 2 6 8 40) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(5,1,1,2),(5,2,2,3),(6,0,1,2),(6,3,3,4)]
    [(8,.M),(1,.E 0 15),(1,.E 1 8),(1,.E 2 (-12)),(1,.E 3 24),(1,.E 4 7),
     (66,.D 1),(48,.D 5),(40,.D 6),(1,.V 2 5 8),(1,.V 3 6 24),(8,.L 0 0 0),
     (9,.U 2 0 1),(9,.S 2 1 1),(2,.U 2 1 1),(25,.R 3 1 0),(17,.U 4 1 1),(30,.P 0)]
    (vec 8 (-57) (-21) 0 24) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(5,6,0,0),(5,1,0,0),(5,3,0,1),(6,2,2,3)]
    [(1,.E 0 6),(1,.E 1 1),(1,.E 2 28),(1,.E 3 21),(8,.D 0),(62,.D 1),
     (65,.D 6),(1,.V 3 5 (-164)),(1,.V 2 6 39),(12,.N 1),(16,.J 2 0 6),(12,.L 0 0 0),
     (16,.L 0 1 1),(4,.U 0 1 1),(7,.U 1 1 1),(4,.L 2 0 0),(10,.S 2 0 0),(11,.U 2 0 1),
     (6,.S 2 1 1),(5,.U 2 1 1),(10,.L 3 1 0),(31,.U 3 1 1),(18,.R 4 1 1),(25,.P 0),
     (16,.P 1),(40,.Q 2 5),(8,.Q 2 6)]
    (vec (-7) (-61) (-16) 0 25) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,1,1),(1,5,0,0),(1,6,1,1),(5,6,0,0),(5,1,1,2),(6,4,1,3)]
    [(1,.E 0 8),(1,.E 3 (-20)),(1,.E 4 18),(59,.T 0 1 6),(5,.R 1 0 0),(3,.S 1 1 0),
     (10,.S 2 1 1),(6,.L 3 0 0),(14,.L 3 0 1),(12,.U 3 1 1),(16,.L 4 0 1),(4,.S 4 1 1),
     (5,.P 0),(9,.Q 0 5),(4,.P 1),(18,.Q 1 5),(14,.Q 3 6),(12,.Q 4 5)]
    (vec 0 0 84 22 66) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(1,5,1,1),(5,0,1,2),(5,2,0,0),(6,0,0,0)]
    [(1,.E 0 14),(1,.E 1 17),(1,.E 3 16),(1,.E 4 (-11)),(30,.D 0),(14,.D 6),
     (12,.J 3 1 6),(17,.T 1 5 6),(21,.R 1 1 0),(4,.U 1 1 1),(4,.S 2 1 1),(12,.L 3 0 1),
     (16,.L 4 1 0),(9,.U 4 1 1),(8,.P 0),(14,.Q 0 6)]
    (vec (-26) 0 12 42 (-10)) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(5,6,1,1),(5,1,0,0),(6,1,0,0)]
    [(22,.D 1),(3,.L 0 0 0),(2,.L 2 0 1),(2,.L 2 1 0),(7,.L 3 0 1),(7,.L 3 1 0),
     (8,.R 4 1 1),(3,.P 0)]
    (vec 14 (-22) 29 18 50) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,1,1),(1,5,1,1),(5,6,0,0),(5,0,0,0),(6,0,1,2)]
    [(1,.E 0 19),(1,.E 1 4),(1,.E 2 (-24)),(1,.E 3 24),(1,.E 4 19),(74,.T 0 1 6),
     (4,.U 0 0 1),(4,.S 1 1 1),(16,.U 2 1 1),(14,.L 3 0 1),(17,.R 3 1 0),(10,.U 3 1 1),
     (4,.L 4 1 1),(12,.S 4 1 1),(8,.P 0),(15,.Q 0 5),(8,.P 1),(16,.Q 1 6),
     (8,.Q 2 6),(11,.Q 4 5)]
    (vec 0 7 83 1 84) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(1,5,1,1),(1,6,1,1),(5,1,0,0),(6,0,0,0)]
    [(1,.E 0 (-22)),(1,.E 1 (-5)),(1,.E 2 91),(1,.E 4 19),(104,.D 0),(64,.D 6),
     (281,.T 1 5 6),(17,.L 0 0 1),(3,.U 0 0 1),(14,.U 0 1 1),(23,.S 1 1 1),(16,.U 1 1 1),
     (35,.L 2 0 1),(22,.L 2 1 1),(20,.L 3 1 1),(33,.R 3 1 1),(46,.U 4 1 1),(12,.P 0),
     (36,.Q 0 5),(18,.P 1),(15,.Q 2 5),(9,.Q 4 6)]
    (vec (-104) 1 (-46) 114 132) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(5,6,1,1),(5,0,1,2),(5,1,0,0),(6,0,0,0),(6,1,1,2)]
    [(1,.E 0 (-13)),(1,.E 1 15),(1,.E 4 30),(30,.D 0),(6,.D 5),(30,.N 1),
     (30,.J 1 1 6),(24,.T 1 5 6),(15,.L 0 0 1),(15,.R 1 1 0),(3,.L 2 0 1),(15,.R 3 0 1),
     (15,.L 3 1 0),(2,.P 0),(10,.Q 2 5),(10,.Q 4 6)]
    (vec (-29) 0 (-6) 60 7) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(5,1,0,0),(5,4,0,1),(6,0,0,0),(6,3,0,1)]
    [(1,.E 4 55),(14,.D 1),(1,.V 4 5 (-92)),(1,.V 3 6 (-88)),(17,.N 1),(3,.J 3 0 1),
     (4,.J 3 1 5),(4,.J 4 1 5),(19,.J 1 1 6),(2,.L 1 1 0),(2,.R 1 1 0),(5,.L 3 0 1),
     (17,.R 3 0 1),(22,.R 4 1 0),(4,.P 1),(19,.Q 4 6)]
    (vec 0 (-13) 88 2 (-3)) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(5,6,0,0),(5,1,0,0),(5,3,0,1),(6,0,1,2)]
    [(1,.E 3 45),(1,.E 4 6),(47,.D 0),(30,.D 1),(47,.D 6),(1,.V 3 5 (-160)),
     (1,.V 0 6 40),(17,.L 0 0 0),(3,.U 1 1 1),(33,.L 2 0 0),(7,.U 2 1 1),(32,.L 3 1 0),
     (7,.U 3 1 1),(8,.U 4 0 1),(11,.P 0),(11,.Q 0 6),(11,.P 1),(34,.Q 2 5)]
    (vec (-47) (-29) (-25) 1 93) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,1,1),(5,6,0,0),(5,1,0,0),(6,1,0,0),(6,4,1,3)]
    [(1,.E 1 10),(26,.D 1),(5,.L 0 0 0),(3,.U 0 0 1),(2,.S 0 1 1),(3,.U 2 0 1),
     (5,.U 2 1 1),(5,.L 3 0 1),(8,.L 3 1 1),(7,.R 4 1 1),(3,.P 0),(10,.Q 1 5),
     (8,.Q 1 6),(10,.Q 2 5)]
    (vec 2 (-26) 18 0 6) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(1,5,1,1),(1,6,0,0),(5,6,0,0),(5,0,1,2),(5,2,1,3),(6,0,0,0)]
    [(1,.E 0 43),(1,.E 2 (-28)),(1,.E 3 16),(1,.E 4 (-17)),(56,.D 0),(21,.D 5),
     (26,.D 6),(9,.L 1 1 0),(9,.U 1 1 1),(36,.L 2 0 1),(13,.R 2 0 1),(8,.L 3 1 0),
     (20,.S 3 1 1),(36,.S 4 1 0),(5,.S 4 1 1),(16,.U 4 1 1),(25,.P 0),(18,.Q 0 5),
     (36,.Q 0 6),(14,.P 1),(8,.Q 2 5)]
    (vec (-56) 1 4 54 94) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,1,1),(1,6,1,1),(5,6,0,0),(5,1,0,0),(6,1,1,2),(6,2,1,3)]
    [(1,.E 0 25),(1,.E 1 8),(1,.E 2 16),(9,.J 3 1 5),(55,.T 0 1 6),(21,.L 0 0 1),
     (4,.S 0 1 1),(30,.R 2 0 1),(11,.S 2 1 1),(4,.U 3 0 1),(7,.R 3 1 1),(18,.U 3 1 1),
     (16,.U 4 1 1),(19,.P 0),(23,.Q 0 5),(8,.P 1),(19,.Q 1 5),(11,.Q 2 5)]
    (vec 1 0 (-8) 58 108) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol191 : Book (shape 1 1 0 0 0 1 1) :=
  [verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(5,6,0,0),(5,1,1,2),(5,2,2,3),(6,0,1,2),(6,3,0,1),(6,4,2,3)]
    [(7,.M),(1,.E 0 26),(1,.E 1 15),(1,.E 2 17),(1,.E 3 (-7)),(1,.E 4 (-21)),
     (35,.D 0),(80,.D 1),(60,.D 5),(12,.D 6),(1,.V 3 6 (-234)),(12,.N 1),
     (30,.Z 2 6),(2,.J 4 1 6),(19,.L 0 0 1),(8,.S 0 1 1),(8,.S 1 1 1),(25,.L 2 0 0),
     (15,.S 2 1 1),(6,.L 3 0 1),(19,.S 3 1 1),(32,.U 3 1 1),(15,.L 4 0 0),(4,.S 4 1 1),
     (19,.U 4 1 1),(59,.P 0),(28,.P 1),(32,.Q 4 6)]
    (vec (-26) (-72) (-73) 0 36) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(1,6,0,0),(5,6,0,0),(5,1,0,0),(6,0,1,2),(6,3,0,1),(6,4,2,3)]
    [(92,.M),(1,.E 0 1536),(1,.E 1 794),(1,.E 2 528),(1,.E 3 218),(948,.D 0),
     (2208,.D 1),(1,.V 3 6 (-8586)),(26,.Z 0 5),(1073,.J 0 0 6),(577,.J 2 0 6),(77,.J 4 1 5),
     (706,.L 0 0 1),(461,.S 0 1 1),(220,.S 1 1 1),(1418,.L 2 0 0),(560,.S 2 1 1),(120,.U 2 1 1),
     (1486,.L 3 1 1),(591,.R 4 1 0),(683,.U 4 1 1),(1504,.P 0),(967,.Q 0 5),(1346,.P 1),
     (573,.Q 1 5),(1360,.Q 2 5),(163,.Q 2 6),(1089,.Q 4 6)]
    (vec (-856) (-2113) (-1950) 0 3) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(1,5,0,0),(1,6,1,1),(5,6,0,0),(5,0,1,2),(6,0,0,0),(6,2,1,3)]
    [(36,.M),(1,.E 0 196),(1,.E 1 146),(1,.E 3 240),(1,.E 4 59),(38,.D 5),
     (120,.J 3 0 1),(15,.S 0 1 1),(14,.U 1 0 1),(72,.R 1 1 0),(16,.S 1 1 1),(51,.U 1 1 1),
     (52,.S 2 0 1),(130,.R 3 0 1),(75,.R 3 1 1),(11,.U 4 0 1),(18,.S 4 1 0),(68,.S 4 1 1),
     (43,.U 4 1 1),(174,.P 0),(105,.Q 0 5),(99,.Q 0 6),(89,.P 1),(70,.Q 1 5),
     (88,.Q 2 5),(60,.Q 4 6)]
    (vec 36 37 9 5 (-12)) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,1,1),(1,6,1,1),(5,6,0,0),(5,1,0,0),(6,2,0,0)]
    [(1,.E 0 15),(1,.E 1 (-6)),(1,.E 2 33),(40,.A 3 6),(39,.Z 0 5),(10,.J 3 1 5),
     (91,.T 0 1 6),(15,.L 0 0 1),(6,.S 1 1 0),(39,.U 2 0 1),(18,.S 2 1 1),(21,.L 3 0 0),
     (5,.L 3 1 0),(20,.L 3 1 1),(30,.P 0),(13,.Q 0 5),(24,.Q 1 5),(20,.Q 3 6)]
    (vec 0 0 (-41) 37 206) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(1,6,0,0),(5,6,0,0),(5,1,1,2),(5,2,0,1),(6,0,0,0),(6,1,1,2),(6,2,0,1)]
    [(1,.E 0 113),(1,.E 1 718),(1,.E 2 (-74)),(1,.E 3 (-484)),(1,.E 4 (-118)),(1176,.D 0),
     (368,.D 5),(1,.V 2 5 (-1830)),(1,.V 2 6 (-2584)),(14,.J 3 0 6),(115,.J 1 1 5),(621,.J 4 1 5),
     (45,.S 0 1 1),(530,.R 1 0 0),(203,.R 1 1 0),(4,.S 1 1 0),(28,.S 1 1 1),(28,.U 1 1 1),
     (518,.L 3 0 0),(33,.L 3 0 1),(37,.S 3 1 1),(105,.R 4 0 0),(71,.S 4 1 0),(8,.S 4 1 1),
     (34,.U 4 1 1),(126,.P 0),(160,.P 1),(83,.Q 1 5),(141,.Q 1 6),(71,.Q 3 5)]
    (vec (-1176) 0 0 1 (-814)) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(5,6,0,0),(5,0,0,0),(5,2,2,3),(6,1,0,0),(6,2,2,3),(6,3,2,4)]
    [(1,.E 0 79),(1,.E 1 47),(1,.E 2 37),(1,.E 4 (-31)),(220,.D 1),(32,.D 5),
     (80,.D 6),(33,.J 2 0 6),(36,.J 3 0 6),(47,.S 0 1 1),(40,.S 1 1 1),(7,.U 1 1 1),
     (7,.L 2 1 0),(12,.L 2 1 1),(45,.R 3 1 0),(65,.R 3 1 1),(63,.R 4 1 1),(96,.P 0),
     (56,.Q 2 6)]
    (vec 0 (-220) 1 0 0) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(1,5,0,0),(5,6,0,0),(5,1,0,0),(5,3,2,4),(6,1,0,0)]
    [(1,.E 1 7),(1,.E 2 19),(60,.D 1),(35,.L 0 0 0),(11,.U 0 1 1),(13,.U 1 1 1),
     (12,.L 2 0 0),(19,.L 2 1 1),(12,.L 3 0 1),(14,.L 3 1 1),(26,.P 0),(8,.Q 0 5),
     (14,.Q 0 6),(11,.P 1),(21,.Q 1 5),(19,.Q 2 5),(31,.Q 2 6)]
    (vec 0 (-60) (-120) 0 2) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(5,6,0,0),(5,0,1,2),(5,4,0,1),(6,0,1,2),(6,1,1,2),(6,2,1,3),(6,3,2,4),(6,4,0,1)]
    [(173,.M),(1,.E 0 263),(1,.E 1 142),(1,.E 2 (-456)),(1,.E 3 1655),(1,.E 4 572),
     (2223,.D 1),(568,.D 5),(549,.D 6),(1,.V 4 5 (-3848)),(1,.V 4 6 (-3169)),(308,.Z 4 5),
     (152,.J 3 0 1),(612,.L 0 0 0),(25,.L 0 1 1),(17,.S 0 1 1),(21,.R 1 1 0),(12,.R 1 1 1),
     (38,.S 1 1 1),(60,.U 1 1 1),(12,.U 2 0 1),(71,.S 2 1 1),(440,.U 2 1 1),(627,.L 3 0 0),
     (59,.S 3 1 1),(556,.U 3 1 1),(42,.U 4 0 1),(316,.S 4 1 1),(556,.U 4 1 1),(670,.P 0),
     (582,.Q 0 5),(446,.P 1),(979,.Q 3 5),(197,.Q 3 6)]
    (vec 174 (-2046) 833 1 (-131)) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(1,5,0,0),(5,6,0,0),(5,0,1,2),(5,1,1,2),(5,2,0,0),(5,3,2,4)]
    [(1,.E 0 20),(1,.E 1 13),(1,.E 2 (-32)),(1,.E 3 (-16)),(1,.E 4 5),(89,.D 0),
     (50,.D 1),(110,.D 6),(10,.L 1 0 1),(13,.R 1 0 1),(10,.S 1 1 1),(2,.R 2 0 0),
     (25,.L 2 1 1),(35,.S 2 1 1),(20,.L 3 0 0),(40,.R 3 0 1),(10,.S 3 1 1),(5,.L 4 1 1),
     (10,.U 4 1 1),(20,.P 0),(20,.Q 0 6),(8,.Q 1 5),(40,.Q 3 6)]
    (vec (-89) (-50) 1 1 168) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(1,5,0,0),(5,6,0,0),(5,0,1,2),(5,1,1,2),(5,2,0,1),(5,4,0,1),(6,2,2,3)]
    [(1,.E 0 26),(1,.E 2 17),(1,.E 3 29),(1,.E 4 (-9)),(75,.D 1),(63,.D 6),
     (1,.V 2 5 (-208)),(1,.V 4 5 (-267)),(1,.V 2 6 25),(22,.N 1),(2,.J 3 0 1),(16,.L 0 0 1),
     (3,.L 0 1 1),(3,.U 0 1 1),(6,.U 1 1 1),(6,.L 2 1 0),(11,.R 2 1 0),(12,.U 2 1 1),
     (21,.L 3 0 0),(13,.L 3 0 1),(19,.R 3 0 1),(14,.S 4 1 0),(33,.U 4 1 1),(54,.P 0),
     (18,.P 1),(22,.Q 2 6),(1,.Q 3 6)]
    (vec 5 (-75) 0 0 8) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(5,6,0,0),(5,0,0,0),(5,2,2,3),(5,4,0,1),(6,1,0,0)]
    [(1,.E 0 887),(1,.E 1 335),(1,.E 2 1031),(1,.E 4 (-1266)),(4452,.D 1),(1,.V 4 5 (-2216)),
     (1108,.L 0 0 0),(649,.L 0 1 0),(870,.U 0 1 1),(487,.S 1 1 1),(382,.U 1 1 1),(487,.L 2 1 0),
     (220,.L 2 1 1),(709,.R 3 1 0),(1517,.R 3 1 1),(2064,.P 0),(588,.Q 0 5),(324,.Q 0 6),
     (70,.P 1),(810,.Q 1 6),(1738,.Q 2 6),(474,.Q 4 5)]
    (vec 0 (-4452) (-5570) 0 0) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(5,6,0,0),(5,1,0,0),(5,3,2,4),(6,0,1,2),(6,1,0,1),(6,2,2,3),(6,3,2,4)]
    [(1,.E 0 (-12)),(1,.E 1 14),(1,.E 2 31),(1,.E 3 158),(174,.D 1),(142,.D 6),
     (1,.V 2 6 52),(1,.V 3 6 92),(8,.N 1),(81,.L 0 0 0),(29,.S 0 1 1),(21,.S 1 1 1),
     (23,.U 1 1 1),(7,.L 2 1 1),(16,.S 2 1 1),(34,.U 2 1 1),(1,.L 3 0 0),(19,.L 3 1 0),
     (71,.U 3 1 1),(42,.R 4 1 1),(16,.U 4 1 1),(120,.P 0),(36,.P 1),(48,.Q 1 5),
     (110,.Q 2 5),(20,.Q 2 6)]
    (vec 44 (-173) (-304) 0 0) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(1,5,0,0),(5,6,0,0),(5,1,2,2),(5,2,0,1),(6,1,0,0),(6,3,2,4),(6,4,1,3)]
    [(1,.E 0 (-51)),(1,.E 1 9),(1,.E 2 1),(1,.E 3 (-33)),(1,.E 4 47),(77,.D 1),
     (16,.D 6),(26,.H 0),(43,.L 0 1 0),(10,.U 0 1 1),(1,.U 1 0 1),(2,.S 1 1 1),
     (8,.U 1 1 1),(7,.S 2 1 0),(8,.L 2 1 1),(16,.U 2 1 1),(13,.L 3 0 0),(21,.L 3 0 1),
     (4,.P 0),(10,.P 1),(40,.Q 1 5),(30,.Q 2 6)]
    (vec (-76) (-10) (-156) 1 3) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(5,6,0,0),(5,0,1,2),(5,1,1,2),(5,2,2,3),(5,3,2,4),(6,0,1,2),(6,2,2,3),(6,3,2,2),(6,4,2,3)]
    [(99,.M),(1,.E 0 140),(1,.E 1 216),(1,.E 2 (-30)),(1,.E 3 (-92)),(1,.E 4 (-62)),
     (458,.D 0),(565,.D 1),(432,.D 5),(516,.D 6),(1,.V 2 5 236),(1,.V 2 6 244),
     (1,.V 3 6 (-304)),(117,.S 0 1 1),(66,.S 1 1 1),(51,.U 1 1 1),(130,.S 2 1 1),(61,.U 2 1 1),
     (42,.L 3 0 1),(67,.S 3 1 1),(304,.U 3 1 1),(117,.S 4 1 1),(154,.U 4 1 1),(356,.P 0),
     (136,.P 1)]
    (vec (-359) (-466) 0 1 1) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol205 : Book (shape 1 1 0 0 0 1 1) :=
  [verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(1,5,0,0),(5,6,0,0),(5,0,1,2),(5,1,1,2),(5,2,0,1),(5,3,2,4),(5,4,2,3),(6,0,1,2),(6,1,1,2),(6,3,2,4)]
    [(109,.M),(1,.E 0 74),(1,.E 1 150),(1,.E 2 (-68)),(1,.E 3 141),(1,.E 4 211),
     (140,.D 0),(580,.D 1),(300,.D 5),(394,.D 6),(1,.V 0 5 82),(1,.V 2 5 (-539)),
     (1,.V 0 6 53),(1,.V 1 6 51),(41,.U 0 1 1),(41,.U 1 1 1),(108,.S 2 1 1),(148,.U 2 1 1),
     (81,.L 3 0 0),(21,.L 3 0 1),(82,.S 3 1 1),(67,.U 3 1 1),(47,.S 4 1 1),(149,.U 4 1 1),
     (224,.P 0),(111,.P 1),(53,.Q 1 5),(80,.Q 2 5)]
    (vec (-31) (-470) 1 0 23) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(1,5,0,0),(1,6,0,0),(5,6,0,0),(5,0,0,0),(5,2,0,1),(5,3,2,4),(6,1,0,0),(6,3,2,4)]
    [(1,.E 0 18),(1,.E 1 7),(1,.E 4 (-10)),(1,.V 2 5 (-166)),(11,.J 3 0 1),(8,.L 0 0 0),
     (7,.S 0 1 1),(3,.U 0 1 1),(7,.S 1 1 1),(6,.U 1 1 1),(27,.L 2 1 1),(4,.S 3 0 0),
     (18,.L 3 0 1),(30,.R 4 0 1),(31,.P 0),(11,.Q 0 6),(29,.P 1),(16,.Q 1 5),
     (42,.Q 2 6)]
    (vec 0 2 (-30) 0 2) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(1,5,0,0),(1,6,0,0),(5,6,0,0),(5,0,1,2),(5,1,1,2),(5,2,0,1),(5,3,0,1),(6,0,1,2),(6,1,1,2),(6,2,0,1)]
    [(1,.E 0 31),(1,.E 1 62),(1,.E 3 160),(137,.D 0),(74,.D 6),(1,.V 2 5 (-148)),
     (1,.V 3 5 (-356)),(1,.V 2 6 (-145)),(21,.L 0 1 1),(21,.U 0 1 1),(24,.R 1 1 1),(7,.U 1 1 1),
     (35,.R 2 0 0),(12,.U 2 0 1),(36,.S 2 1 1),(28,.U 2 1 1),(5,.L 3 0 0),(45,.L 3 1 0),
     (14,.L 3 1 1),(5,.U 3 1 1),(2,.R 4 0 0),(20,.U 4 0 1),(16,.S 4 1 1),(16,.U 4 1 1),
     (46,.P 0),(83,.P 1),(3,.Q 1 5),(27,.Q 1 6),(20,.Q 2 5),(135,.Q 3 5)]
    (vec (-135) 2 (-84) 2 26) (by decide +kernel),
   verified (shape 1 1 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(1,5,0,0),(1,6,0,0),(5,6,0,0),(5,0,0,0),(5,2,1,3),(5,3,2,4),(6,0,1,1),(6,1,1,2),(6,4,0,1)]
    [(1,.E 0 55),(1,.E 1 115),(1,.E 2 (-7)),(1,.E 3 71),(1,.E 4 74),(30,.D 0),
     (1,.V 0 6 (-322)),(1,.V 4 6 (-158)),(28,.J 3 0 1),(42,.L 0 0 0),(9,.L 0 1 1),(12,.S 0 1 1),
     (19,.U 0 1 1),(70,.R 1 0 0),(7,.S 1 1 1),(10,.U 1 1 1),(7,.L 2 1 0),(7,.L 3 0 0),
     (13,.L 3 1 0),(51,.R 3 1 1),(5,.S 4 1 1),(22,.U 4 1 1),(78,.P 0),(4,.Q 0 5),
     (27,.Q 0 6),(78,.P 1),(23,.Q 1 5),(109,.Q 4 5),(19,.Q 4 6)]
    (vec (-30) 1 (-203) 0 (-278)) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol209 : Book (shape 2 0 0 0 0 1 1) :=
  [verified (shape 2 0 0 0 0 1 1) [(0,6,1,2),(5,6,1,1),(5,4,1,2),(6,4,1,2)]
    [(1,.E 0 2),(1,.E 1 (-10)),(1,.E 2 7),(1,.E 3 (-9)),(1,.E 4 3),(20,.D 0),
     (12,.D 5),(20,.D 6),(1,.V 4 6 9),(4,.N 0),(2,.S 1 1 0),(4,.R 2 0 1),
     (4,.U 2 0 1),(7,.S 2 1 0),(5,.L 3 0 1),(2,.S 3 1 0),(8,.L 3 1 1),(1,.S 4 1 0),
     (2,.P 0),(2,.Q 0 5),(2,.Q 4 5)]
    (vec (-38) 20 0 12 18) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(0,6,1,2),(5,3,0,1),(5,4,1,2),(6,1,1,2)]
    [(1,.E 0 (-3)),(1,.E 2 15),(1,.E 3 (-4)),(1,.E 4 3),(33,.D 0),(38,.D 6),
     (1,.V 3 5 (-70)),(1,.V 1 6 12),(5,.N 0),(1,.J 4 5 6),(3,.L 0 1 1),(15,.U 2 0 1),
     (1,.R 2 1 0),(2,.R 2 1 1),(1,.U 2 1 1),(1,.L 3 1 0),(2,.S 3 1 0),(10,.L 3 1 1),
     (3,.U 3 1 1),(1,.L 4 0 1),(2,.L 4 1 0),(4,.Q 2 5),(1,.Q 2 6),(12,.Q 3 5),
     (12,.Q 4 5)]
    (vec (-65) (-12) (-12) 0 4) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(0,5,0,0),(5,6,1,1),(6,4,1,2)]
    [(1,.E 0 15),(1,.E 2 69),(1,.E 3 (-72)),(68,.D 0),(46,.D 6),(1,.V 4 6 57),
     (11,.U 1 0 1),(3,.R 1 1 0),(14,.S 1 1 0),(25,.L 2 0 1),(16,.R 2 1 0),(3,.S 2 1 0),
     (34,.L 3 0 1),(19,.L 4 0 1),(9,.U 4 0 1),(12,.S 4 1 0),(16,.P 0),(11,.Q 0 5),
     (7,.Q 3 6),(16,.Q 4 5)]
    (vec (-133) (-44) 67 92 68) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(0,6,2,2),(6,1,0,0)]
    [(1,.E 0 9),(1,.E 1 9),(12,.D 0),(106,.D 5),(14,.N 0),(3,.L 0 0 1),
     (3,.U 0 0 1),(3,.U 0 1 1),(3,.L 1 1 0),(24,.R 2 0 1),(21,.R 2 1 1),(3,.U 2 1 1),
     (26,.L 3 0 1),(26,.L 3 1 1),(12,.P 0),(12,.Q 1 6),(24,.Q 2 6),(6,.Q 3 5)]
    (vec (-24) 0 60 56 0) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(0,5,1,2),(0,6,1,2),(5,1,0,0),(5,4,1,2),(6,1,1,2)]
    [(1,.E 0 30),(1,.E 1 (-24)),(1,.E 2 51),(1,.E 3 (-55)),(1,.E 4 4),(78,.D 0),
     (136,.D 6),(67,.Z 1 5),(8,.J 3 5 6),(5,.L 0 0 0),(13,.L 0 0 1),(51,.U 2 0 1),
     (12,.R 2 1 1),(12,.S 2 1 1),(55,.L 3 1 1),(4,.L 4 1 0),(12,.P 0),(36,.Q 0 5)]
    (vec (-156) (-16) (-64) 1 49) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(0,5,1,2),(0,6,1,2),(5,3,2,4),(5,4,1,2),(6,0,1,2),(6,1,1,2),(6,4,1,2)]
    [(4,.M),(1,.E 0 8),(1,.E 3 (-20)),(24,.D 0),(48,.D 5),(46,.D 6),
     (1,.V 3 5 8),(1,.V 4 5 21),(1,.V 0 6 12),(1,.V 4 6 20),(2,.S 0 1 1),(2,.U 0 1 1),
     (4,.R 1 0 1),(20,.S 2 1 1),(5,.L 3 1 0),(19,.L 3 1 1),(8,.P 0),(4,.Q 3 5)]
    (vec (-40) 0 0 0 (-16)) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(0,5,0,0),(5,1,0,0),(6,0,1,2),(6,1,1,2)]
    [(1,.E 0 (-1)),(1,.E 1 (-2)),(1,.E 2 4),(8,.D 0),(26,.D 6),(16,.N 0),
     (3,.L 0 0 0),(2,.L 0 0 1),(2,.S 1 1 1),(4,.S 2 0 0),(4,.R 2 0 1),(4,.S 2 1 1),
     (5,.R 3 0 1),(8,.L 4 0 1),(2,.L 4 1 0),(8,.Q 0 5),(4,.Q 1 5),(8,.Q 2 5),
     (1,.Q 3 6)]
    (vec (-15) (-40) (-16) 0 0) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(5,0,0,0),(5,2,0,1),(6,0,0,0)]
    [(1,.E 0 5),(38,.D 0),(1,.V 2 5 (-100)),(17,.J 1 5 6),(4,.J 3 5 6),(5,.L 0 1 0),
     (11,.R 1 0 0),(4,.L 1 0 1),(1,.R 1 0 1),(11,.L 2 1 1),(3,.L 3 0 0),(1,.L 4 0 1),
     (15,.L 4 1 0),(10,.Q 0 6),(4,.Q 1 5),(16,.Q 4 6)]
    (vec (-76) (-61) (-20) 0 30) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(5,6,0,0),(5,0,0,0),(6,0,0,0),(6,3,2,4)]
    [(1,.E 0 3),(22,.D 0),(3,.L 0 0 0),(4,.R 1 0 0),(2,.L 1 1 1),(1,.S 1 1 1),
     (1,.U 1 1 1),(8,.L 2 1 1),(2,.L 3 1 0),(1,.R 3 1 1),(10,.L 4 0 0),(2,.U 4 1 1),
     (6,.Q 0 5),(8,.Q 0 6),(6,.Q 1 5),(4,.Q 4 5)]
    (vec (-44) (-4) (-12) 0 4) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(0,6,1,2),(5,1,0,0),(5,4,1,2),(6,1,0,0),(6,4,1,2)]
    [(1,.E 0 6),(1,.E 2 21),(18,.D 0),(10,.D 5),(8,.Z 1 6),(6,.J 0 5 6),
     (10,.J 3 5 6),(5,.L 0 0 0),(5,.R 1 0 1),(3,.S 1 1 1),(4,.L 2 0 1),(7,.U 2 1 1),
     (2,.L 3 0 1),(16,.L 3 1 1),(4,.P 0),(6,.Q 0 5),(7,.Q 0 6),(6,.Q 1 6),
     (11,.Q 2 5),(6,.Q 2 6)]
    (vec (-33) 0 (-19) 2 (-18)) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(0,5,0,0),(5,0,1,2),(5,2,0,1),(6,0,0,0)]
    [(1,.E 0 2),(1,.E 2 (-12)),(1,.E 3 3),(28,.D 0),(10,.D 5),(1,.V 2 5 (-28)),
     (1,.U 1 1 1),(8,.L 2 0 1),(6,.S 2 1 1),(5,.L 3 0 1),(9,.L 4 1 0),(1,.U 4 1 1),
     (4,.Q 0 6),(3,.Q 1 5),(9,.Q 1 6),(8,.Q 4 6)]
    (vec (-56) (-32) 2 0 0) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(0,5,0,0),(0,6,0,0),(5,6,0,0),(5,0,1,2),(6,0,1,2)]
    [(1,.E 0 8),(1,.E 1 19),(1,.E 3 19),(42,.D 0),(6,.D 5),(34,.D 6),
     (1,.V 0 6 25),(19,.R 1 1 1),(4,.S 1 1 1),(2,.U 2 1 1),(19,.L 3 0 0),(2,.U 3 1 1),
     (4,.S 4 1 1),(12,.Q 0 5),(4,.Q 0 6)]
    (vec (-84) 0 4 4 (-76)) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(0,5,1,2),(0,6,1,2),(5,1,0,0),(5,4,0,0),(6,0,1,2),(6,4,1,2)]
    [(1,.E 0 76),(1,.E 3 17),(168,.D 6),(1,.V 0 6 106),(1,.V 4 6 19),(119,.J 0 0 5),
     (25,.L 0 0 0),(33,.R 1 0 1),(11,.L 1 1 1),(54,.L 2 0 1),(15,.R 2 1 1),(29,.U 3 0 1),
     (15,.L 3 1 0),(33,.L 3 1 1),(51,.P 0),(51,.Q 0 5)]
    (vec 73 0 (-100) 2 (-132)) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(0,5,0,0),(0,6,1,2),(5,0,1,2),(6,1,0,0),(6,4,0,0)]
    [(1,.E 0 1),(1,.E 2 (-2)),(1,.E 3 2),(6,.D 5),(1,.V 0 5 5),(3,.J 0 0 6),
     (1,.L 0 0 0),(1,.R 1 1 0),(1,.L 1 1 1),(1,.R 2 0 1),(1,.R 2 1 1),(1,.L 3 0 0),
     (1,.S 3 1 1),(2,.L 4 1 0),(2,.P 0),(2,.Q 0 6)]
    (vec 9 (-8) (-4) 0 (-4)) (by decide +kernel)]

set_option maxHeartbeats 32000000 in
def vol223 : Book (shape 2 0 0 0 0 1 1) :=
  [verified (shape 2 0 0 0 0 1 1) [(0,5,0,0),(5,6,0,0),(5,0,1,2),(5,1,1,2),(5,4,1,2),(6,0,0,0)]
    [(1,.E 0 14),(1,.E 1 7),(1,.E 2 (-16)),(88,.D 0),(36,.D 5),(2,.U 0 1 1),
     (14,.R 1 0 0),(9,.U 1 1 1),(12,.U 2 0 0),(17,.L 2 0 1),(12,.L 3 0 0),(14,.L 4 0 0),
     (17,.L 4 1 0),(9,.U 4 1 1),(16,.Q 0 5),(12,.Q 0 6),(24,.Q 1 6),(24,.Q 4 6)]
    (vec (-176) (-112) 0 0 (-43)) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(0,5,0,0),(5,0,1,2),(5,1,0,0),(5,3,2,4),(6,0,0,0)]
    [(1,.E 0 118),(1,.E 1 61),(1,.E 4 127),(80,.D 0),(652,.D 6),(26,.J 4 5 6),
     (146,.L 0 0 0),(146,.L 0 0 1),(67,.R 1 0 0),(79,.L 1 1 0),(158,.R 1 1 0),(60,.S 1 1 1),
     (79,.U 1 1 1),(67,.L 2 0 1),(81,.L 3 1 0),(232,.L 4 1 0),(186,.P 0),(212,.Q 0 5),
     (229,.Q 2 5),(185,.Q 4 6)]
    (vec (-160) (-927) (-1168) 2 (-605)) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(5,1,0,0),(5,4,0,0),(6,1,0,0),(6,4,0,0)]
    [(1,.T 0 5 6),(2,.L 0 0 0),(1,.R 2 1 1),(1,.L 3 1 1)]
    (vec 4 0 0 0 0) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(0,5,0,0),(0,6,1,2),(5,6,0,0),(5,1,1,2),(5,3,2,4),(5,4,1,2),(6,0,1,2),(6,1,1,2),(6,4,1,2)]
    [(7,.M),(1,.E 0 66),(1,.E 3 (-103)),(1,.E 4 34),(77,.D 0),(135,.D 6),
     (1,.V 1 5 8),(1,.V 4 6 17),(24,.N 0),(11,.U 0 1 1),(15,.R 1 1 1),(22,.S 1 1 1),
     (4,.S 2 0 0),(85,.S 2 1 1),(18,.L 3 0 1),(27,.S 3 1 1),(28,.U 3 1 1),(39,.S 4 1 1),
     (12,.U 4 1 1),(40,.P 0),(48,.Q 0 5),(35,.Q 2 5)]
    (vec (-138) 136 2 2 (-6)) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(0,6,1,1),(5,0,0,0),(5,4,1,2),(6,1,0,0),(6,4,0,0)]
    [(1,.E 0 18),(1,.E 4 15),(8,.D 5),(7,.L 0 1 0),(8,.R 0 1 0),(24,.R 1 0 1),
     (25,.L 4 0 1),(4,.S 4 1 1),(15,.P 0),(15,.Q 0 6),(24,.Q 1 5),(18,.Q 4 5)]
    (vec 0 (-100) (-28) (-30) (-96)) (by decide +kernel),
   verified (shape 2 0 0 0 0 1 1) [(0,5,0,0),(0,6,1,1),(5,6,0,0),(5,4,1,2),(6,1,1,2),(6,4,0,0)]
    [(11,.M),(1,.E 0 87),(1,.E 2 82),(1,.E 3 (-104)),(1,.E 4 52),(52,.D 5),
     (14,.R 0 0 0),(36,.L 0 1 1),(13,.R 1 0 1),(16,.S 1 1 1),(67,.R 2 0 1),(27,.S 2 1 1),
     (52,.L 3 0 0),(23,.S 3 1 1),(18,.U 3 1 1),(41,.S 4 1 1),(74,.P 0),(32,.Q 0 5),
     (60,.Q 0 6),(60,.Q 1 5),(17,.Q 2 5),(36,.Q 4 6)]
    (vec 22 128 (-142) (-54) (-48)) (by decide +kernel)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3500 in
lemma block11110 : Blocked (shape 1 1 1 1 0 1 0) [] :=
  exclusion (book := vol0 ++ vol4 ++ vol18)
    (t := .cut 1 3 0
      (.cut 5 1 0
        (.cut 0 2 0
          (.cut 5 2 0
            (.cut 0 5 0
              (.cut 3 5 0
                (.cut 0 3 0
                  (.cut 2 5 0 (.cut 1 5 0 (.leaf 15 3 false false) (.leaf 2 3 false false)) (.leaf 2 0 true false))
                  (.cut 2 5 0 (.leaf 19 3 false false) (.leaf 6 0 true false)))
                (.leaf 8 3 false false))
              (.leaf 8 0 true false))
            (.cut 2 5 0
              (.cut 3 5 0
                (.cut 0 5 0
                  (.cut 1 5 0 (.cut 0 3 0 (.leaf 15 3 false false) (.leaf 19 3 false false)) (.leaf 4 0 true false))
                  (.leaf 3 3 false false))
                (.leaf 10 3 false false))
              (.cut 0 5 0 (.cut 0 3 0 (.leaf 2 0 true false) (.leaf 6 0 true false)) (.leaf 0 3 false false))))
          (.cut 2 5 0
            (.cut 0 5 0
              (.cut 3 5 0 (.leaf 22 3 false false) (.cut 5 2 0 (.leaf 8 3 false false) (.leaf 10 3 false false)))
              (.leaf 21 3 false false))
            (.leaf 12 3 false false)))
        (.cut 1 5 0
          (.cut 0 2 0
            (.cut 3 5 0
              (.cut 2 5 0
                (.cut 0 5 0
                  (.cut 0 3 0 (.leaf 15 3 false false) (.cut 5 2 0 (.leaf 19 0 true false) (.leaf 23 3 false false)))
                  (.cut 5 2 0 (.leaf 10 0 true false) (.leaf 3 3 false false)))
                (.leaf 4 3 false false))
              (.leaf 3 0 true false))
            (.cut 3 5 0
              (.cut 2 5 0
                (.cut 0 3 0 (.leaf 1 3 false false) (.cut 5 2 0 (.leaf 13 3 false false) (.leaf 11 3 false false)))
                (.leaf 4 3 false false))
              (.leaf 5 3 false false)))
          (.cut 3 5 0
            (.cut 5 2 0 (.cut 0 3 0 (.leaf 2 3 false false) (.leaf 6 3 false false)) (.leaf 9 3 false false))
            (.leaf 0 0 true false))))
      (.cut 0 2 0
        (.cut 5 2 0
          (.cut 1 5 0
            (.cut 3 5 0
              (.cut 0 5 0 (.leaf 22 0 true false) (.cut 5 1 0 (.leaf 8 0 true false) (.leaf 10 0 true false)))
              (.leaf 21 0 true false))
            (.leaf 12 0 true false))
          (.cut 2 5 0
            (.cut 0 5 0
              (.cut 1 5 0
                (.cut 0 3 0 (.leaf 1 0 true false) (.cut 5 1 0 (.leaf 13 0 true false) (.leaf 11 0 true false)))
                (.leaf 4 0 true false))
              (.leaf 5 0 true false))
            (.cut 0 5 0
              (.cut 5 1 0 (.cut 0 3 0 (.leaf 2 0 true false) (.leaf 6 0 true false)) (.leaf 9 0 true false))
              (.leaf 0 3 false false))))
        (.cut 1 5 0
          (.cut 2 5 0
            (.cut 5 2 0
              (.cut 0 5 0 (.leaf 25 0 true false) (.leaf 24 3 false false))
              (.cut 0 5 0
                (.cut 0 3 0
                  (.leaf 1 0 true false)
                  (.cut 3 5 0
                    (.cut 5 4 1 (.leaf 17 3 false false) (.leaf 18 3 false false))
                    (.cut 5 1 0 (.leaf 24 0 true false) (.leaf 7 0 true false))))
                (.leaf 7 3 false false)))
            (.cut 5 1 0 (.cut 5 4 1 (.leaf 20 0 true false) (.leaf 14 0 true false)) (.leaf 16 0 true false)))
          (.cut 5 2 0 (.cut 5 4 1 (.leaf 20 3 false false) (.leaf 14 3 false false)) (.leaf 16 3 false false)))))
    (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3500 in
lemma block20110 : Blocked (shape 2 0 1 1 0 1 0) [] :=
  exclusion (book := vol26)
    (t := .cut 0 5 1
      (.cut 0 5 0
        (.cut 5 1 0
          (.leaf 3 0 true false)
          (.cut 5 4 0
            (.leaf 3 0 false false)
            (.cut 0 2 0
              (.cut 0 3 0 (.leaf 2 0 false false) (.leaf 0 0 true false))
              (.cut 0 3 0
                (.leaf 0 0 false false)
                (.cut 5 3 0
                  (.leaf 6 0 false false)
                  (.cut 2 5 0
                    (.cut 5 0 0
                      (.leaf 9 0 true false)
                      (.cut 5 2 0 (.leaf 6 0 true false) (.cut 3 5 0 (.leaf 8 0 false false) (.leaf 4 0 false false))))
                    (.leaf 4 0 true false)))))))
        (.cut 0 2 0
          (.cut 0 3 0 (.leaf 2 0 false false) (.leaf 0 0 true false))
          (.cut 0 3 0
            (.leaf 0 0 false false)
            (.cut 3 5 0
              (.cut 5 4 0
                (.leaf 7 0 true false)
                (.cut 5 2 0
                  (.leaf 6 0 true false)
                  (.cut 0 2 1
                    (.cut 0 3 1
                      (.leaf 11 0 true false)
                      (.cut 2 5 0
                        (.cut 5 1 0 (.leaf 7 0 false false) (.cut 5 3 0 (.leaf 6 0 false false) (.leaf 10 0 true false)))
                        (.leaf 1 0 false false)))
                    (.leaf 10 0 false false))))
              (.leaf 1 0 true false)))))
      (.leaf 5 0 false false))
    (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3500 in
lemma block20200 : Blocked (shape 2 0 2 0 0 1 0) [] :=
  exclusion (book := vol38)
    (t := .cut 0 2 1
      (.leaf 0 2 false false)
      (.cut 0 5 0
        (.cut 2 5 0 (.leaf 3 2 false false) (.leaf 2 0 true false))
        (.cut 2 5 0 (.leaf 2 2 false false) (.leaf 1 2 false false))))
    (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3500 in
lemma block21001 : Blocked (shape 2 1 0 0 1 1 0) [] :=
  exclusion (book := vol42)
    (t := .cut 4 5 0
      (.cut 1 5 0 (.cut 5 4 0 (.leaf 2 0 false false) (.leaf 1 0 true false)) (.leaf 0 0 false false))
      (.leaf 0 0 true false))
    (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3500 in
lemma block21010 : Blocked (shape 2 1 0 1 0 1 0) [] :=
  exclusion (book := vol45 ++ vol59)
    (t := .cut 0 5 1
      (.cut 5 3 2
        (.cut 0 5 0
          (.cut 0 3 0
            (.leaf 14 0 true false)
            (.cut 1 5 0
              (.cut 0 3 1
                (.cut 5 2 1
                  (.leaf 17 0 true false)
                  (.cut 5 3 1
                    (.leaf 3 0 true false)
                    (.cut 5 1 0 (.leaf 15 0 true false) (.cut 5 4 0 (.leaf 10 0 true false) (.leaf 21 0 true false)))))
                (.cut 5 3 1
                  (.cut 5 4 0
                    (.cut 5 2 1 (.leaf 9 0 true false) (.leaf 10 0 true false))
                    (.cut 5 0 0 (.leaf 12 0 true false) (.leaf 13 0 true false)))
                  (.cut 5 1 0
                    (.leaf 15 0 true false)
                    (.cut 5 1 1
                      (.cut 5 4 0
                        (.cut 5 2 1 (.leaf 9 0 true false) (.leaf 10 0 true false))
                        (.cut 5 0 0 (.cut 3 5 0 (.leaf 19 0 true false) (.leaf 20 0 true false)) (.leaf 18 0 true false)))
                      (.leaf 16 0 true false)))))
              (.cut 0 3 1 (.leaf 7 0 true false) (.leaf 5 0 true false))))
          (.cut 5 1 0
            (.cut 0 3 1 (.leaf 4 0 true false) (.leaf 8 0 true false))
            (.cut 0 3 1 (.leaf 2 0 true false) (.cut 5 4 0 (.leaf 11 0 true false) (.leaf 6 0 true false)))))
        (.leaf 0 0 true false))
      (.leaf 1 0 true false))
    (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3500 in
lemma block21100 : Blocked (shape 2 1 1 0 0 1 0) [] :=
  exclusion (book := vol67)
    (t := .cut 0 5 0
      (.cut 0 2 0
        (.cut 5 1 0 (.leaf 6 0 true false) (.leaf 2 0 true false))
        (.cut 5 1 0 (.leaf 5 0 true false) (.leaf 1 0 true false)))
      (.cut 5 1 0 (.cut 5 4 1 (.leaf 4 0 true false) (.leaf 3 0 true false)) (.leaf 0 0 true false)))
    (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3500 in
lemma block22000 : Blocked (shape 2 2 0 0 0 1 0) [] :=
  exclusion (book := vol74)
    (t := .cut 5 3 2
      (.cut 0 5 0
        (.cut 1 5 0
          (.cut 5 0 0 (.leaf 5 1 false false) (.cut 5 1 0 (.leaf 5 0 true false) (.leaf 3 1 false false)))
          (.leaf 1 0 true false))
        (.cut 1 5 0 (.leaf 1 1 false false) (.leaf 2 1 false false)))
      (.cut 1 5 0
        (.cut 0 5 0
          (.cut 5 0 0 (.leaf 4 1 false false) (.cut 5 1 0 (.leaf 4 0 true false) (.leaf 3 1 false false)))
          (.leaf 0 1 false false))
        (.leaf 0 0 true false)))
    (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3500 in
lemma block30100 : Blocked (shape 3 0 1 0 0 1 0) [] :=
  exclusion (book := vol80)
    (t := .cut 0 2 1 (.leaf 0 0 true false) (.leaf 1 0 true false))
    (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3500 in
lemma block31000 : Blocked (shape 3 1 0 0 0 1 0) [] :=
  exclusion (book := vol82)
    (t := .cut 5 3 2 (.leaf 0 0 true false) (.leaf 1 0 true false))
    (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3500 in
lemma block40000 : Blocked (shape 4 0 0 0 0 1 0) [] :=
  exclusion (book := vol84)
    (t := .leaf 0 0 false false)
    (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3500 in
lemma block10100 : Blocked (shape 1 0 1 0 0 1 1) [] :=
  exclusion (book := vol85 ++ vol99 ++ vol113 ++ vol127 ++ vol141 ++ vol155)
    (t := .cut 0 2 0
      (.cut 2 6 0
        (.cut 0 6 0
          (.cut 0 5 0
            (.cut 2 5 0
              (.cut 5 6 0
                (.cut 5 1 0
                  (.cut 6 1 1 (.leaf 63 2 false false) (.leaf 45 0 true false))
                  (.cut 6 0 0
                    (.leaf 66 0 true true)
                    (.cut 6 2 0
                      (.leaf 66 2 false true)
                      (.cut 5 2 1
                        (.cut 5 0 1
                          (.cut 6 1 0
                            (.cut 5 1 1 (.leaf 63 2 false true) (.leaf 45 0 true true))
                            (.cut 5 0 0
                              (.leaf 66 0 true false)
                              (.cut 5 2 0
                                (.leaf 66 2 false false)
                                (.cut 6 2 1
                                  (.cut 6 0 1
                                    (.cut 5 4 0 (.leaf 76 0 true false) (.cut 5 3 0 (.leaf 76 2 false false) (.leaf 77 0 true true)))
                                    (.leaf 59 2 false true))
                                  (.leaf 59 0 true true)))))
                          (.leaf 59 2 false false))
                        (.leaf 59 0 true false)))))
                (.leaf 23 2 false true))
              (.cut 5 1 0
                (.cut 5 3 0
                  (.cut 6 1 0 (.leaf 46 0 true false) (.leaf 44 0 true false))
                  (.cut 5 6 0 (.cut 6 2 0 (.leaf 67 0 true true) (.leaf 65 0 true true)) (.leaf 4 0 true true)))
                (.cut 6 4 0
                  (.leaf 12 2 false true)
                  (.cut 5 3 0
                    (.cut 6 4 1 (.leaf 61 0 true true) (.leaf 49 0 true false))
                    (.cut 5 6 0 (.cut 6 0 1 (.leaf 62 0 true true) (.leaf 56 0 true true)) (.leaf 4 0 true true))))))
            (.cut 2 5 0
              (.cut 5 1 0
                (.cut 5 4 0
                  (.cut 6 1 0 (.leaf 46 2 false false) (.leaf 44 2 false false))
                  (.cut 5 6 0 (.cut 6 0 0 (.leaf 67 2 false true) (.leaf 65 2 false true)) (.leaf 4 2 false true)))
                (.cut 6 3 0
                  (.leaf 12 0 true true)
                  (.cut 5 4 0
                    (.cut 6 3 1 (.leaf 61 2 false true) (.leaf 49 2 false false))
                    (.cut 5 6 0 (.cut 6 2 1 (.leaf 62 2 false true) (.leaf 56 2 false true)) (.leaf 4 2 false true)))))
              (.cut 5 1 0
                (.cut 6 1 0
                  (.cut 6 3 1 (.leaf 9 2 false true) (.leaf 33 2 false true))
                  (.cut 5 3 0
                    (.leaf 51 0 true true)
                    (.cut 5 6 0 (.cut 5 4 0 (.leaf 51 2 false true) (.leaf 15 2 false true)) (.leaf 4 0 true true))))
                (.cut 6 4 0
                  (.leaf 12 2 false true)
                  (.cut 6 3 0
                    (.leaf 12 0 true true)
                    (.cut 6 1 0
                      (.cut 6 4 1 (.leaf 9 0 true true) (.leaf 33 0 true true))
                      (.cut 5 3 0
                        (.leaf 51 0 true true)
                        (.cut 5 6 0 (.cut 5 4 0 (.leaf 51 2 false true) (.leaf 15 2 false true)) (.leaf 2 0 true true)))))))))
          (.cut 6 1 0
            (.cut 2 5 0
              (.cut 6 4 0
                (.cut 5 1 0 (.leaf 46 2 false true) (.leaf 44 2 false true))
                (.cut 5 1 0
                  (.leaf 58 2 false false)
                  (.cut 0 5 0
                    (.cut 5 6 0 (.cut 5 0 0 (.leaf 67 2 false false) (.leaf 65 2 false false)) (.leaf 4 2 false false))
                    (.leaf 28 2 false true))))
              (.cut 5 1 0
                (.cut 6 4 0
                  (.leaf 46 2 false true)
                  (.cut 0 5 0
                    (.cut 5 6 0 (.leaf 74 2 false true) (.cut 5 0 0 (.leaf 29 0 true false) (.leaf 1 2 false false)))
                    (.leaf 6 2 false true)))
                (.cut 6 4 0
                  (.leaf 12 2 false true)
                  (.cut 0 5 0
                    (.cut 5 3 0
                      (.leaf 37 0 true false)
                      (.cut 5 6 0 (.leaf 52 2 false true) (.cut 5 0 0 (.leaf 29 0 true false) (.leaf 1 2 false false))))
                    (.leaf 28 2 false true)))))
            (.cut 0 5 0
              (.cut 5 3 0
                (.leaf 12 0 true false)
                (.cut 2 5 0
                  (.cut 6 4 0
                    (.cut 5 3 1 (.leaf 61 2 false false) (.leaf 49 2 false true))
                    (.cut 5 6 0 (.cut 5 2 1 (.leaf 62 2 false false) (.leaf 56 2 false false)) (.leaf 4 2 false false)))
                  (.cut 6 4 0
                    (.leaf 37 2 false true)
                    (.cut 5 6 0
                      (.cut 5 1 0 (.leaf 52 0 true false) (.leaf 39 0 true false))
                      (.cut 5 0 0 (.leaf 29 0 true false) (.leaf 1 2 false false))))))
              (.cut 5 1 0 (.cut 2 5 0 (.leaf 28 2 false false) (.leaf 6 2 false true)) (.leaf 3 2 false true)))))
        (.cut 0 5 0
          (.cut 2 5 0
            (.cut 0 6 0
              (.cut 6 1 0
                (.cut 6 3 0
                  (.cut 5 1 0 (.leaf 46 0 true true) (.leaf 44 0 true true))
                  (.cut 5 6 0 (.cut 5 2 0 (.leaf 67 0 true false) (.leaf 65 0 true false)) (.leaf 4 0 true false)))
                (.cut 5 4 0
                  (.leaf 12 2 false false)
                  (.cut 6 3 0
                    (.cut 5 4 1 (.leaf 61 0 true false) (.leaf 49 0 true true))
                    (.cut 5 6 0 (.cut 5 0 1 (.leaf 62 0 true false) (.leaf 56 0 true false)) (.leaf 4 0 true false)))))
              (.cut 6 1 0
                (.cut 5 1 0
                  (.cut 5 4 1 (.leaf 9 0 true false) (.leaf 33 0 true false))
                  (.cut 6 3 0
                    (.leaf 51 0 true false)
                    (.cut 5 6 0 (.cut 6 4 0 (.leaf 51 2 false false) (.leaf 15 2 false false)) (.leaf 4 0 true false))))
                (.cut 5 4 0
                  (.leaf 12 2 false false)
                  (.cut 5 3 0
                    (.leaf 12 0 true false)
                    (.cut 5 1 0
                      (.cut 5 4 1 (.leaf 9 0 true false) (.leaf 33 0 true false))
                      (.cut 6 3 0
                        (.leaf 51 0 true false)
                        (.cut 5 6 0 (.cut 6 4 0 (.leaf 51 2 false false) (.leaf 15 2 false false)) (.leaf 2 0 true false))))))))
            (.cut 6 1 0
              (.cut 0 6 0
                (.cut 5 1 0 (.cut 6 3 0 (.leaf 46 0 true true) (.leaf 58 0 true false)) (.leaf 28 0 true true))
                (.leaf 6 0 true false))
              (.cut 5 1 0 (.leaf 28 0 true false) (.leaf 3 0 true true))))
          (.cut 2 5 0
            (.cut 0 6 0
              (.cut 6 3 0
                (.cut 5 1 0
                  (.cut 6 1 0 (.leaf 46 0 true true) (.cut 5 4 0 (.leaf 12 2 false false) (.leaf 37 0 true true)))
                  (.leaf 12 0 true true))
                (.cut 5 4 0
                  (.cut 5 1 0 (.cut 6 1 0 (.leaf 46 2 false false) (.leaf 12 2 false false)) (.leaf 37 2 false false))
                  (.cut 5 6 0
                    (.cut 5 1 0
                      (.cut 6 1 0 (.leaf 74 2 false false) (.leaf 52 2 false false))
                      (.cut 6 1 0 (.leaf 52 0 true true) (.leaf 39 0 true true)))
                    (.cut 5 2 0 (.leaf 29 2 false false) (.leaf 1 0 true false)))))
              (.cut 6 1 0 (.leaf 6 2 false false) (.cut 5 1 0 (.leaf 28 2 false false) (.leaf 3 2 false true))))
            (.cut 5 1 0
              (.leaf 6 0 true true)
              (.cut 6 1 0 (.cut 0 6 0 (.leaf 28 0 true true) (.leaf 6 0 true false)) (.leaf 3 0 true true))))))
      (.cut 5 1 0
        (.cut 6 1 0
          (.cut 5 3 0
            (.leaf 26 0 true false)
            (.cut 5 4 0
              (.leaf 26 2 false false)
              (.cut 6 3 0
                (.leaf 26 0 true true)
                (.cut 6 4 0
                  (.leaf 26 2 false true)
                  (.cut 0 6 0
                    (.cut 5 6 0
                      (.cut 2 5 0
                        (.cut 2 6 0
                          (.cut 0 5 0
                            (.cut 6 2 0 (.leaf 68 0 true false) (.cut 5 0 0 (.leaf 68 2 false true) (.leaf 71 0 true true)))
                            (.leaf 47 2 false true))
                          (.cut 0 5 0 (.leaf 47 0 true false) (.leaf 43 2 false false)))
                        (.leaf 47 0 true true))
                      (.leaf 35 0 true true))
                    (.cut 2 6 0
                      (.cut 5 6 0 (.cut 2 5 0 (.leaf 47 2 false false) (.leaf 43 2 false true)) (.leaf 35 2 false true))
                      (.leaf 0 2 false false)))))))
          (.cut 2 5 0
            (.cut 0 5 0
              (.cut 5 6 0
                (.cut 0 6 0
                  (.cut 6 2 0
                    (.leaf 68 0 true false)
                    (.cut 6 1 1
                      (.cut 2 6 0
                        (.cut 6 0 0
                          (.leaf 68 2 false false)
                          (.cut 6 3 0
                            (.cut 5 3 1 (.leaf 54 2 false false) (.cut 6 4 0 (.leaf 53 2 false true) (.leaf 25 2 false true)))
                            (.cut 5 2 0
                              (.leaf 64 0 true false)
                              (.cut 6 4 0 (.cut 5 4 1 (.leaf 54 0 true false) (.leaf 25 0 true true)) (.leaf 71 0 true false)))))
                        (.cut 6 3 0 (.cut 5 3 1 (.leaf 42 2 false false) (.leaf 13 0 true false)) (.leaf 55 0 true false)))
                      (.leaf 45 0 true false)))
                  (.cut 2 6 0
                    (.cut 6 4 0 (.cut 5 4 1 (.leaf 42 0 true false) (.leaf 13 2 false false)) (.leaf 55 2 false false))
                    (.leaf 0 2 false false)))
                (.cut 5 3 0
                  (.leaf 11 0 true false)
                  (.cut 5 4 0
                    (.leaf 11 2 false false)
                    (.cut 0 6 0
                      (.cut 6 3 0
                        (.cut 6 4 0
                          (.cut 5 4 1 (.leaf 54 0 true false) (.leaf 53 0 true true))
                          (.cut 5 2 0
                            (.leaf 20 0 true false)
                            (.cut 2 6 0
                              (.cut 5 3 1 (.leaf 54 2 false false) (.leaf 25 2 false true))
                              (.cut 5 3 1 (.leaf 42 2 false false) (.leaf 13 0 true false)))))
                        (.cut 6 4 0 (.cut 5 4 1 (.leaf 54 0 true false) (.leaf 25 0 true true)) (.leaf 22 0 true false)))
                      (.cut 2 6 0
                        (.cut 6 4 0
                          (.cut 5 4 1 (.leaf 42 0 true false) (.leaf 13 2 false false))
                          (.cut 6 3 0 (.cut 5 3 1 (.leaf 54 2 false false) (.leaf 25 2 false true)) (.leaf 22 0 true false)))
                        (.leaf 0 2 false false))))))
              (.cut 6 3 0
                (.cut 5 4 0
                  (.leaf 27 2 false false)
                  (.cut 5 3 1
                    (.cut 2 6 0 (.leaf 54 2 false false) (.leaf 42 2 false false))
                    (.cut 2 6 0 (.cut 6 4 0 (.leaf 53 2 false true) (.leaf 25 2 false true)) (.leaf 13 0 true false))))
                (.cut 5 4 0
                  (.cut 5 6 0
                    (.cut 6 4 0
                      (.leaf 19 2 false true)
                      (.cut 6 3 1
                        (.leaf 27 2 false false)
                        (.cut 2 6 0 (.leaf 34 2 false true) (.cut 5 3 0 (.leaf 5 0 true false) (.leaf 41 2 false false)))))
                    (.leaf 11 2 false false))
                  (.cut 0 6 0
                    (.cut 5 6 0
                      (.cut 6 2 0
                        (.leaf 38 0 true true)
                        (.cut 6 4 0
                          (.cut 5 3 0 (.leaf 27 0 true false) (.cut 2 6 0 (.leaf 75 2 false true) (.leaf 41 2 false false)))
                          (.cut 5 0 0
                            (.leaf 36 2 false true)
                            (.cut 5 3 0
                              (.cut 6 4 1 (.leaf 27 0 true false) (.leaf 34 0 true true))
                              (.cut 2 6 0 (.leaf 70 2 false true) (.leaf 41 2 false false))))))
                      (.cut 5 3 0 (.cut 6 4 1 (.leaf 27 0 true false) (.leaf 34 0 true true)) (.leaf 24 2 false true)))
                    (.cut 6 4 0
                      (.leaf 21 2 false false)
                      (.cut 5 6 0
                        (.cut 2 6 0
                          (.cut 5 3 0
                            (.cut 6 3 1 (.leaf 48 2 false false) (.leaf 5 0 true false))
                            (.cut 5 2 0
                              (.cut 6 3 1 (.leaf 17 2 false false) (.leaf 10 2 false false))
                              (.cut 5 3 1 (.leaf 14 2 false true) (.cut 6 0 0 (.leaf 36 2 false false) (.leaf 7 2 false true)))))
                          (.leaf 0 2 false false))
                        (.leaf 22 2 false false)))))))
            (.cut 0 5 0
              (.cut 6 4 0
                (.cut 5 3 0
                  (.leaf 27 0 true false)
                  (.cut 5 4 1
                    (.cut 0 6 0 (.leaf 54 0 true false) (.leaf 42 0 true false))
                    (.cut 0 6 0 (.cut 6 3 0 (.leaf 53 0 true true) (.leaf 25 0 true true)) (.leaf 13 2 false false))))
                (.cut 5 3 0
                  (.cut 5 6 0
                    (.cut 6 3 0
                      (.leaf 19 0 true true)
                      (.cut 6 4 1
                        (.leaf 27 0 true false)
                        (.cut 0 6 0 (.leaf 34 0 true true) (.cut 5 4 0 (.leaf 5 2 false false) (.leaf 41 0 true false)))))
                    (.leaf 11 0 true false))
                  (.cut 2 6 0
                    (.cut 5 6 0
                      (.cut 6 0 0
                        (.leaf 38 2 false true)
                        (.cut 6 3 0
                          (.cut 5 4 0 (.leaf 50 0 true false) (.cut 0 6 0 (.leaf 75 0 true true) (.leaf 41 0 true false)))
                          (.cut 5 2 0
                            (.leaf 36 0 true true)
                            (.cut 5 4 0
                              (.cut 6 3 1 (.leaf 27 2 false false) (.leaf 34 2 false true))
                              (.cut 0 6 0 (.leaf 70 0 true true) (.leaf 41 0 true false))))))
                      (.cut 5 4 0 (.cut 6 3 1 (.leaf 27 2 false false) (.leaf 22 0 true false)) (.leaf 24 0 true true)))
                    (.cut 6 3 0
                      (.leaf 21 0 true false)
                      (.cut 5 6 0
                        (.cut 0 6 0
                          (.cut 5 4 0
                            (.cut 6 4 1 (.leaf 48 0 true false) (.leaf 5 2 false false))
                            (.cut 5 0 0
                              (.cut 6 4 1 (.leaf 17 0 true false) (.leaf 10 0 true false))
                              (.cut 5 4 1 (.leaf 14 0 true true) (.cut 6 2 0 (.leaf 36 0 true false) (.leaf 7 0 true true)))))
                          (.leaf 0 2 false false))
                        (.leaf 22 0 true false))))))
              (.leaf 0 2 false true))))
        (.cut 6 1 0
          (.cut 0 6 0
            (.cut 2 6 0
              (.cut 5 6 0
                (.cut 0 5 0
                  (.cut 5 2 0
                    (.leaf 68 0 true true)
                    (.cut 5 1 1
                      (.cut 2 5 0
                        (.cut 5 0 0
                          (.leaf 68 2 false true)
                          (.cut 5 3 0
                            (.cut 6 3 1 (.leaf 54 2 false true) (.cut 5 4 0 (.leaf 53 2 false false) (.leaf 25 2 false false)))
                            (.cut 6 2 0
                              (.leaf 64 0 true true)
                              (.cut 5 4 0 (.cut 6 4 1 (.leaf 54 0 true true) (.leaf 25 0 true false)) (.leaf 71 0 true true)))))
                        (.cut 5 3 0 (.cut 6 3 1 (.leaf 42 2 false true) (.leaf 13 0 true true)) (.leaf 55 0 true true)))
                      (.leaf 45 0 true true)))
                  (.cut 2 5 0
                    (.cut 5 4 0 (.cut 6 4 1 (.leaf 42 0 true true) (.leaf 13 2 false true)) (.leaf 55 2 false true))
                    (.leaf 0 2 false true)))
                (.cut 6 4 0
                  (.leaf 11 2 false true)
                  (.cut 6 3 0
                    (.leaf 11 0 true true)
                    (.cut 0 5 0
                      (.cut 5 3 0
                        (.cut 5 4 0
                          (.cut 6 4 1 (.leaf 54 0 true true) (.leaf 53 0 true false))
                          (.cut 6 2 0
                            (.leaf 20 0 true true)
                            (.cut 2 5 0
                              (.cut 6 3 1 (.leaf 54 2 false true) (.leaf 25 2 false false))
                              (.cut 6 3 1 (.leaf 42 2 false true) (.leaf 13 0 true true)))))
                        (.cut 5 4 0 (.cut 6 4 1 (.leaf 54 0 true true) (.leaf 25 0 true false)) (.leaf 22 0 true true)))
                      (.cut 2 5 0
                        (.cut 5 4 0
                          (.cut 6 4 1 (.leaf 42 0 true true) (.leaf 13 2 false true))
                          (.cut 5 3 0 (.cut 6 3 1 (.leaf 54 2 false true) (.leaf 25 2 false false)) (.leaf 22 0 true true)))
                        (.leaf 0 2 false true))))))
              (.cut 5 4 0
                (.cut 6 3 0
                  (.leaf 27 0 true true)
                  (.cut 6 4 1
                    (.cut 0 5 0 (.leaf 54 0 true true) (.leaf 42 0 true true))
                    (.cut 0 5 0 (.cut 5 3 0 (.leaf 53 0 true false) (.leaf 25 0 true false)) (.leaf 13 2 false true))))
                (.cut 6 3 0
                  (.cut 5 6 0
                    (.cut 5 3 0
                      (.leaf 19 0 true false)
                      (.cut 5 4 1
                        (.leaf 27 0 true true)
                        (.cut 0 5 0 (.leaf 34 0 true false) (.cut 6 4 0 (.leaf 5 2 false true) (.leaf 41 0 true true)))))
                    (.leaf 11 0 true true))
                  (.cut 2 5 0
                    (.cut 5 6 0
                      (.cut 5 0 0
                        (.leaf 38 2 false false)
                        (.cut 5 3 0
                          (.cut 6 4 0 (.leaf 50 0 true true) (.cut 0 5 0 (.leaf 75 0 true false) (.leaf 41 0 true true)))
                          (.cut 6 2 0
                            (.leaf 36 0 true false)
                            (.cut 6 4 0
                              (.cut 5 3 1 (.leaf 27 2 false true) (.leaf 34 2 false false))
                              (.cut 0 5 0 (.leaf 70 0 true false) (.leaf 41 0 true true))))))
                      (.cut 6 4 0 (.cut 5 3 1 (.leaf 27 2 false true) (.leaf 22 0 true true)) (.leaf 24 0 true false)))
                    (.cut 5 3 0
                      (.leaf 21 0 true true)
                      (.cut 5 6 0
                        (.cut 0 5 0
                          (.cut 6 4 0
                            (.cut 5 4 1 (.leaf 48 0 true true) (.leaf 5 2 false true))
                            (.cut 6 0 0
                              (.cut 5 4 1 (.leaf 17 0 true true) (.leaf 10 0 true true))
                              (.cut 6 4 1 (.leaf 14 0 true false) (.cut 5 2 0 (.leaf 36 0 true true) (.leaf 7 0 true false)))))
                          (.leaf 0 2 false true))
                        (.leaf 22 0 true true)))))))
            (.cut 2 6 0
              (.cut 5 3 0
                (.cut 6 4 0
                  (.leaf 27 2 false true)
                  (.cut 6 3 1
                    (.cut 2 5 0 (.leaf 54 2 false true) (.leaf 42 2 false true))
                    (.cut 2 5 0 (.cut 5 4 0 (.leaf 53 2 false false) (.leaf 25 2 false false)) (.leaf 13 0 true true))))
                (.cut 6 4 0
                  (.cut 5 6 0
                    (.cut 5 4 0
                      (.leaf 19 2 false false)
                      (.cut 5 3 1
                        (.leaf 27 2 false true)
                        (.cut 6 3 0 (.leaf 5 0 true true) (.cut 2 5 0 (.leaf 34 2 false false) (.leaf 41 2 false true)))))
                    (.leaf 11 2 false true))
                  (.cut 0 5 0
                    (.cut 5 6 0
                      (.cut 5 2 0
                        (.leaf 38 0 true false)
                        (.cut 5 4 0
                          (.cut 6 3 0 (.leaf 27 0 true true) (.cut 2 5 0 (.leaf 75 2 false false) (.leaf 41 2 false true)))
                          (.cut 6 0 0
                            (.leaf 36 2 false false)
                            (.cut 6 3 0
                              (.cut 5 4 1 (.leaf 27 0 true true) (.leaf 34 0 true false))
                              (.cut 2 5 0 (.leaf 70 2 false false) (.leaf 41 2 false true))))))
                      (.cut 6 3 0 (.cut 5 4 1 (.leaf 27 0 true true) (.leaf 34 0 true false)) (.leaf 24 2 false false)))
                    (.cut 5 4 0
                      (.leaf 21 2 false true)
                      (.cut 5 6 0
                        (.cut 2 5 0
                          (.cut 6 3 0
                            (.cut 5 3 1 (.leaf 48 2 false true) (.leaf 5 0 true true))
                            (.cut 6 2 0
                              (.cut 5 3 1 (.leaf 17 2 false true) (.leaf 10 2 false true))
                              (.cut 6 3 1 (.leaf 14 2 false false) (.cut 5 0 0 (.leaf 36 2 false true) (.leaf 7 2 false false)))))
                          (.leaf 0 2 false true))
                        (.leaf 22 2 false true))))))
              (.leaf 0 2 false false)))
          (.cut 5 6 0
            (.cut 0 6 0
              (.cut 2 6 0
                (.cut 0 5 0
                  (.cut 2 5 0
                    (.cut 5 3 0
                      (.cut 6 3 0
                        (.leaf 60 2 false false)
                        (.cut 6 4 0
                          (.leaf 50 0 true true)
                          (.cut 6 3 1 (.leaf 60 2 false true) (.cut 5 4 0 (.leaf 53 2 false false) (.leaf 25 2 false false)))))
                      (.cut 6 3 0
                        (.cut 5 4 0
                          (.leaf 50 0 true false)
                          (.cut 5 3 1 (.leaf 60 2 false false) (.cut 6 4 0 (.leaf 53 2 false true) (.leaf 25 2 false true))))
                        (.cut 5 4 0
                          (.cut 6 4 1 (.leaf 60 0 true true) (.leaf 25 0 true false))
                          (.cut 6 4 0
                            (.cut 5 4 1 (.leaf 60 0 true false) (.leaf 25 0 true true))
                            (.cut 5 2 0
                              (.cut 6 0 0 (.leaf 72 0 true true) (.leaf 64 0 true false))
                              (.cut 5 0 0 (.cut 6 2 0 (.leaf 72 0 true false) (.leaf 64 2 false false)) (.leaf 69 2 false true)))))))
                    (.cut 6 4 0
                      (.cut 5 3 0
                        (.leaf 50 0 true true)
                        (.cut 5 4 0
                          (.leaf 60 0 true true)
                          (.cut 5 4 1 (.leaf 48 0 true true) (.cut 6 3 0 (.leaf 53 0 true true) (.leaf 25 0 true true)))))
                      (.cut 5 3 0
                        (.leaf 57 2 false true)
                        (.cut 6 3 0
                          (.leaf 75 0 true true)
                          (.cut 6 0 0 (.leaf 40 0 true true) (.cut 6 3 1 (.leaf 73 0 true true) (.leaf 31 0 true true)))))))
                  (.cut 2 5 0
                    (.cut 6 3 0
                      (.cut 5 4 0
                        (.leaf 50 2 false true)
                        (.cut 5 3 0
                          (.leaf 60 2 false true)
                          (.cut 5 3 1 (.leaf 48 2 false true) (.cut 6 4 0 (.leaf 53 2 false true) (.leaf 25 2 false true)))))
                      (.cut 5 4 0
                        (.leaf 57 0 true true)
                        (.cut 6 4 0
                          (.leaf 75 2 false true)
                          (.cut 6 2 0 (.leaf 40 2 false true) (.cut 6 4 1 (.leaf 73 2 false true) (.leaf 31 2 false true))))))
                    (.leaf 0 2 false true)))
                (.cut 6 3 0
                  (.cut 5 3 0
                    (.leaf 19 0 true false)
                    (.cut 5 4 0 (.leaf 32 0 true false) (.cut 2 5 0 (.leaf 57 2 false false) (.leaf 21 0 true false))))
                  (.cut 2 5 0
                    (.cut 0 5 0
                      (.cut 5 0 0
                        (.leaf 40 0 true false)
                        (.cut 5 4 0
                          (.cut 6 4 0
                            (.leaf 60 0 true false)
                            (.cut 6 4 1 (.leaf 48 0 true false) (.cut 5 3 0 (.leaf 53 0 true false) (.leaf 25 0 true false))))
                          (.cut 5 3 0 (.leaf 75 0 true false) (.cut 5 3 1 (.leaf 73 0 true false) (.leaf 31 0 true false)))))
                      (.cut 5 4 0
                        (.leaf 57 0 true true)
                        (.cut 5 0 1
                          (.leaf 8 0 true true)
                          (.cut 5 3 0
                            (.cut 6 4 0 (.leaf 50 0 true true) (.cut 6 2 1 (.leaf 8 2 false false) (.leaf 18 2 false false)))
                            (.leaf 18 0 true true)))))
                    (.cut 5 3 0
                      (.leaf 21 0 true true)
                      (.cut 0 5 0
                        (.cut 6 4 0
                          (.cut 5 4 1 (.cut 5 4 0 (.leaf 30 0 true false) (.leaf 48 0 true true)) (.leaf 25 0 true true))
                          (.cut 6 4 1
                            (.cut 5 4 0
                              (.leaf 48 0 true false)
                              (.cut 6 0 0 (.cut 5 4 1 (.leaf 17 0 true true) (.leaf 10 0 true true)) (.leaf 14 0 true false)))
                            (.cut 5 4 0
                              (.leaf 25 0 true false)
                              (.cut 5 0 0
                                (.leaf 10 0 true false)
                                (.cut 5 4 1 (.leaf 14 0 true true) (.cut 6 2 0 (.leaf 36 0 true false) (.leaf 7 0 true true)))))))
                        (.leaf 0 2 false true))))))
              (.cut 2 6 0
                (.cut 6 4 0
                  (.cut 5 4 0
                    (.leaf 19 2 false false)
                    (.cut 5 3 0 (.leaf 32 2 false false) (.cut 0 5 0 (.leaf 57 0 true false) (.leaf 21 2 false false))))
                  (.cut 0 5 0
                    (.cut 2 5 0
                      (.cut 5 2 0
                        (.leaf 40 2 false false)
                        (.cut 5 3 0
                          (.cut 6 3 0
                            (.leaf 60 2 false false)
                            (.cut 6 3 1 (.leaf 48 2 false false) (.cut 5 4 0 (.leaf 53 2 false false) (.leaf 25 2 false false))))
                          (.cut 5 4 0 (.leaf 75 2 false false) (.cut 5 4 1 (.leaf 73 2 false false) (.leaf 31 2 false false)))))
                      (.cut 5 3 0
                        (.leaf 57 2 false true)
                        (.cut 6 0 1
                          (.leaf 8 0 true false)
                          (.cut 6 3 0
                            (.cut 5 4 0 (.leaf 50 0 true false) (.cut 5 2 1 (.leaf 8 2 false true) (.leaf 18 2 false true)))
                            (.leaf 18 0 true false)))))
                    (.cut 5 4 0
                      (.leaf 21 2 false true)
                      (.cut 2 5 0
                        (.cut 6 3 0
                          (.cut 5 3 1 (.cut 5 3 0 (.leaf 30 2 false false) (.leaf 48 2 false true)) (.leaf 25 2 false true))
                          (.cut 6 3 1
                            (.cut 5 3 0
                              (.leaf 48 2 false false)
                              (.cut 6 2 0 (.cut 5 3 1 (.leaf 17 2 false true) (.leaf 10 2 false true)) (.leaf 14 2 false false)))
                            (.cut 5 3 0
                              (.leaf 25 2 false false)
                              (.cut 5 2 0
                                (.leaf 10 2 false false)
                                (.cut 5 3 1 (.leaf 14 2 false true) (.cut 6 0 0 (.leaf 36 2 false false) (.leaf 7 2 false true)))))))
                        (.leaf 0 2 false true)))))
                (.leaf 0 2 false false)))
            (.cut 5 4 0
              (.cut 2 5 0
                (.leaf 11 2 false false)
                (.cut 0 5 0
                  (.cut 5 3 0
                    (.leaf 11 0 true false)
                    (.cut 6 4 0 (.cut 2 6 0 (.leaf 11 2 false true) (.leaf 30 0 true false)) (.leaf 2 0 true true)))
                  (.leaf 0 2 false true)))
              (.cut 6 3 0
                (.cut 0 6 0
                  (.leaf 11 0 true true)
                  (.cut 5 3 0
                    (.leaf 30 2 false false)
                    (.cut 6 4 0 (.cut 2 6 0 (.leaf 11 2 false true) (.leaf 0 2 false false)) (.leaf 2 2 false false))))
                (.cut 2 6 0
                  (.cut 6 4 0
                    (.leaf 11 2 false true)
                    (.cut 0 5 0
                      (.cut 5 3 0
                        (.leaf 11 0 true false)
                        (.cut 0 6 0 (.cut 6 2 0 (.leaf 20 0 true true) (.leaf 16 0 true true)) (.leaf 2 2 false false)))
                      (.leaf 2 2 false true)))
                  (.leaf 2 0 true false))))))))
    (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3500 in
lemma block11000 : Blocked (shape 1 1 0 0 0 1 1) [] :=
  exclusion (book := vol163 ++ vol177 ++ vol191 ++ vol205)
    (t := .cut 5 6 0
      (.cut 0 6 0
        (.cut 1 5 0
          (.cut 5 0 0
            (.cut 5 1 0
              (.cut 6 1 0
                (.cut 5 4 0
                  (.leaf 11 1 false false)
                  (.cut 0 5 0
                    (.cut 5 3 1 (.cut 6 4 1 (.leaf 23 0 true true) (.leaf 16 1 false false)) (.leaf 34 0 true false))
                    (.leaf 25 0 true true)))
                (.cut 6 0 0
                  (.cut 6 2 0
                    (.leaf 11 0 true true)
                    (.cut 1 6 0
                      (.cut 5 3 1
                        (.leaf 24 1 false false)
                        (.cut 6 3 1
                          (.cut 0 5 0 (.leaf 34 1 false false) (.cut 5 4 0 (.leaf 12 1 false true) (.leaf 30 1 false true)))
                          (.leaf 34 1 false true)))
                      (.leaf 25 1 false false)))
                  (.cut 5 2 0
                    (.leaf 12 0 true true)
                    (.cut 1 6 0
                      (.cut 5 3 1
                        (.leaf 24 1 false false)
                        (.cut 5 4 0
                          (.leaf 12 1 false true)
                          (.cut 0 5 0
                            (.cut 6 4 1
                              (.cut 6 0 1 (.leaf 45 0 true false) (.leaf 40 1 false true))
                              (.cut 6 3 1 (.leaf 29 0 true false) (.cut 6 0 1 (.leaf 39 1 false false) (.leaf 9 0 true false))))
                            (.leaf 30 1 false true))))
                      (.cut 6 2 0 (.leaf 18 0 true true) (.leaf 26 0 true true))))))
              (.cut 6 1 0
                (.cut 6 4 0
                  (.leaf 12 1 false false)
                  (.cut 6 0 0
                    (.cut 5 2 0
                      (.leaf 11 0 true false)
                      (.cut 6 2 0
                        (.leaf 11 0 true true)
                        (.cut 1 6 0 (.cut 6 3 1 (.leaf 24 1 false true) (.leaf 34 1 false true)) (.leaf 25 1 false false))))
                    (.cut 5 2 0
                      (.leaf 12 0 true true)
                      (.cut 5 2 1
                        (.cut 6 3 1
                          (.leaf 23 1 false false)
                          (.cut 1 6 0
                            (.cut 6 4 1
                              (.cut 5 3 1
                                (.leaf 23 0 true true)
                                (.cut 0 5 0 (.leaf 43 0 true false) (.cut 5 4 0 (.leaf 18 1 false false) (.leaf 26 1 false false))))
                              (.cut 5 3 1
                                (.leaf 16 1 false false)
                                (.cut 0 5 0 (.leaf 43 0 true false) (.cut 5 4 0 (.leaf 18 1 false false) (.leaf 26 1 false false)))))
                            (.cut 6 2 0 (.leaf 18 0 true true) (.leaf 26 0 true true))))
                        (.cut 6 3 1
                          (.leaf 16 0 true true)
                          (.cut 6 4 1
                            (.cut 5 3 1
                              (.leaf 23 0 true true)
                              (.cut 0 5 0
                                (.cut 1 6 0 (.leaf 43 1 false true) (.cut 6 2 0 (.leaf 18 0 true true) (.leaf 26 0 true true)))
                                (.cut 5 4 0 (.leaf 18 1 false false) (.leaf 26 1 false false))))
                            (.cut 5 3 1
                              (.leaf 16 1 false false)
                              (.cut 0 5 0
                                (.cut 6 2 1
                                  (.cut 1 6 0 (.leaf 38 1 false true) (.cut 6 2 0 (.leaf 18 0 true true) (.leaf 26 0 true true)))
                                  (.leaf 33 0 true false))
                                (.cut 5 4 0 (.leaf 18 1 false false) (.leaf 26 1 false false))))))))))
                (.cut 6 0 0
                  (.cut 6 2 0
                    (.leaf 11 0 true true)
                    (.cut 1 6 0 (.cut 6 3 1 (.leaf 24 1 false true) (.leaf 34 1 false true)) (.leaf 25 1 false false)))
                  (.cut 5 2 0
                    (.leaf 12 0 true true)
                    (.cut 1 6 0
                      (.cut 5 3 1
                        (.leaf 24 1 false false)
                        (.cut 0 5 0
                          (.cut 6 4 1
                            (.cut 6 0 1 (.leaf 45 0 true false) (.leaf 40 1 false true))
                            (.cut 6 0 1
                              (.cut 6 3 1
                                (.cut 5 2 1 (.cut 6 2 1 (.leaf 32 0 true true) (.leaf 29 1 false false)) (.leaf 28 0 true false))
                                (.leaf 39 1 false false))
                              (.leaf 9 0 true false)))
                          (.leaf 13 1 false true)))
                      (.cut 6 2 0 (.leaf 18 0 true true) (.leaf 26 0 true true)))))))
            (.cut 5 1 0
              (.cut 0 5 0
                (.cut 6 0 0
                  (.cut 6 2 0
                    (.leaf 12 0 true false)
                    (.cut 1 6 0
                      (.cut 6 1 0
                        (.cut 6 3 1 (.leaf 24 0 true true) (.leaf 34 0 true true))
                        (.cut 5 4 0
                          (.leaf 12 1 false true)
                          (.cut 6 2 1
                            (.cut 5 3 1
                              (.leaf 23 1 false true)
                              (.cut 6 3 1 (.cut 5 4 1 (.leaf 23 0 true false) (.leaf 16 1 false true)) (.leaf 43 0 true true)))
                            (.cut 5 3 1
                              (.leaf 16 0 true false)
                              (.cut 5 2 1
                                (.cut 5 4 1 (.cut 6 3 1 (.leaf 23 0 true false) (.leaf 43 1 false false)) (.leaf 38 1 false false))
                                (.leaf 33 0 true true))))))
                      (.leaf 30 0 true false)))
                  (.cut 1 6 0
                    (.cut 5 3 1
                      (.leaf 24 0 true false)
                      (.cut 6 1 0
                        (.leaf 34 0 true false)
                        (.cut 5 4 0
                          (.leaf 12 1 false true)
                          (.cut 6 2 1
                            (.cut 6 1 1 (.leaf 45 1 false false) (.leaf 40 0 true true))
                            (.cut 6 1 1
                              (.cut 6 3 1
                                (.cut 6 4 1 (.cut 5 4 1 (.leaf 32 1 false true) (.leaf 28 1 false false)) (.leaf 29 0 true false))
                                (.leaf 39 0 true false))
                              (.leaf 9 1 false false))))))
                    (.leaf 13 0 true false)))
                (.cut 6 1 0
                  (.cut 5 4 0 (.leaf 11 1 false false) (.leaf 25 0 true true))
                  (.cut 1 6 0 (.cut 5 4 0 (.leaf 12 1 false true) (.leaf 30 1 false true)) (.leaf 20 1 false false))))
              (.cut 0 5 0
                (.cut 6 0 0
                  (.cut 6 2 0
                    (.leaf 12 0 true false)
                    (.cut 1 6 0
                      (.cut 6 3 1
                        (.leaf 24 1 false true)
                        (.cut 6 1 0
                          (.cut 6 4 0
                            (.leaf 12 1 false false)
                            (.cut 5 2 1
                              (.cut 5 1 1 (.leaf 45 1 false true) (.leaf 40 0 true false))
                              (.cut 5 3 1 (.leaf 29 1 false true) (.cut 5 1 1 (.leaf 39 0 true true) (.leaf 9 1 false true)))))
                          (.cut 5 4 1
                            (.cut 5 0 1 (.leaf 45 0 true true) (.leaf 40 1 false false))
                            (.cut 5 0 1
                              (.cut 5 3 1
                                (.cut 5 2 1 (.cut 6 2 1 (.leaf 32 0 true false) (.leaf 28 0 true true)) (.leaf 29 1 false true))
                                (.leaf 39 1 false true))
                              (.leaf 9 0 true true)))))
                      (.leaf 30 0 true false)))
                  (.cut 1 6 0
                    (.cut 6 1 0
                      (.cut 6 3 1
                        (.leaf 24 0 true true)
                        (.cut 6 4 0
                          (.leaf 12 1 false false)
                          (.cut 5 2 1
                            (.cut 5 1 1 (.leaf 45 1 false true) (.leaf 40 0 true false))
                            (.cut 6 3 2
                              (.cut 5 1 1
                                (.cut 5 3 1
                                  (.cut 5 4 1 (.cut 6 4 1 (.leaf 32 1 false false) (.leaf 28 1 false true)) (.leaf 29 0 true true))
                                  (.leaf 39 0 true true))
                                (.leaf 9 1 false true))
                              (.leaf 15 0 true false)))))
                      (.cut 6 3 1
                        (.cut 5 3 1
                          (.cut 5 2 1
                            (.cut 6 2 1 (.leaf 44 0 true false) (.cut 5 4 1 (.leaf 37 0 true false) (.leaf 28 0 true true)))
                            (.cut 6 4 1
                              (.cut 5 4 1 (.leaf 44 1 false false) (.cut 6 2 1 (.leaf 37 0 true true) (.leaf 28 0 true true)))
                              (.leaf 28 0 true false)))
                          (.cut 5 2 0
                            (.leaf 36 0 true false)
                            (.cut 5 4 0
                              (.leaf 36 1 false false)
                              (.cut 6 4 1
                                (.cut 5 4 1 (.leaf 35 0 true true) (.cut 6 2 1 (.leaf 37 1 false true) (.leaf 28 1 false false)))
                                (.cut 5 2 1
                                  (.cut 6 2 1 (.leaf 44 0 true true) (.cut 5 4 1 (.leaf 37 0 true false) (.leaf 28 1 false false)))
                                  (.leaf 28 0 true false))))))
                        (.cut 6 2 0
                          (.leaf 36 0 true true)
                          (.cut 6 4 0
                            (.leaf 36 1 false true)
                            (.cut 5 3 1
                              (.cut 5 2 1
                                (.cut 6 2 1 (.leaf 44 0 true false) (.cut 5 4 1 (.leaf 37 0 true false) (.leaf 28 0 true true)))
                                (.cut 6 4 1
                                  (.cut 5 4 1 (.leaf 35 0 true false) (.cut 6 2 1 (.leaf 37 0 true true) (.leaf 28 0 true true)))
                                  (.leaf 28 1 false true)))
                              (.cut 5 2 0
                                (.leaf 36 0 true false)
                                (.cut 5 4 0
                                  (.leaf 36 1 false false)
                                  (.cut 5 2 1
                                    (.cut 5 4 1 (.cut 6 4 1 (.leaf 35 0 true false) (.leaf 37 1 false false)) (.leaf 42 0 true false))
                                    (.cut 5 4 1
                                      (.leaf 42 1 false false)
                                      (.cut 6 3 2
                                        (.cut 6 2 1
                                          (.cut 6 4 1 (.leaf 37 0 true true) (.leaf 42 0 true true))
                                          (.cut 6 4 1 (.leaf 42 1 false true) (.leaf 41 0 true false)))
                                        (.leaf 15 0 true false)))))))))))
                    (.leaf 13 0 true false)))
                (.cut 6 1 0
                  (.cut 5 4 0 (.leaf 18 1 false false) (.leaf 26 1 false false))
                  (.cut 1 6 0 (.leaf 13 1 false true) (.leaf 10 1 false false))))))
          (.cut 6 0 0
            (.cut 0 5 0
              (.cut 5 0 0
                (.cut 5 2 0
                  (.leaf 11 0 true false)
                  (.cut 1 6 0 (.leaf 25 1 false true) (.cut 6 1 0 (.leaf 21 0 true true) (.leaf 6 0 true false))))
                (.cut 5 2 0
                  (.leaf 18 0 true false)
                  (.cut 1 6 0 (.leaf 26 0 true false) (.cut 5 1 0 (.leaf 21 0 true false) (.leaf 6 0 true true)))))
              (.cut 1 6 0
                (.cut 5 4 0
                  (.leaf 31 1 false true)
                  (.cut 6 1 0
                    (.cut 5 0 0 (.cut 5 2 0 (.leaf 11 0 true false) (.leaf 25 1 false true)) (.leaf 27 1 false true))
                    (.leaf 17 0 true true)))
                (.leaf 7 0 true true)))
            (.cut 0 5 0
              (.cut 5 0 0
                (.cut 5 2 0
                  (.leaf 12 0 true true)
                  (.cut 1 6 0 (.leaf 30 0 true true) (.cut 6 1 0 (.leaf 21 0 true true) (.leaf 6 0 true false))))
                (.leaf 13 0 true true))
              (.cut 6 1 0
                (.cut 5 2 0
                  (.leaf 31 0 true true)
                  (.cut 1 6 0 (.leaf 17 1 false true) (.cut 5 0 0 (.leaf 21 0 true true) (.leaf 10 0 true true))))
                (.cut 1 6 0 (.cut 5 2 0 (.leaf 14 0 true true) (.leaf 17 1 false true)) (.leaf 2 0 true true))))))
        (.cut 1 6 0
          (.cut 1 5 0
            (.cut 5 1 0
              (.cut 6 1 0
                (.cut 6 4 0
                  (.leaf 11 1 false true)
                  (.cut 0 5 0 (.leaf 25 0 true false) (.cut 5 0 0 (.leaf 21 1 false false) (.leaf 6 1 false true))))
                (.cut 6 4 0
                  (.leaf 18 1 false true)
                  (.cut 0 5 0 (.leaf 26 1 false true) (.cut 6 0 0 (.leaf 21 1 false true) (.leaf 6 1 false false)))))
              (.cut 6 1 0
                (.cut 6 4 0
                  (.leaf 12 1 false false)
                  (.cut 0 5 0 (.leaf 30 1 false false) (.cut 5 0 0 (.leaf 21 1 false false) (.leaf 6 1 false true))))
                (.leaf 13 1 false false)))
            (.cut 6 0 0
              (.cut 5 1 0
                (.cut 0 5 0
                  (.cut 5 0 0
                    (.cut 5 2 0 (.leaf 11 0 true false) (.leaf 25 1 false true))
                    (.cut 5 2 0 (.leaf 18 0 true false) (.leaf 26 0 true false)))
                  (.leaf 21 1 false true))
                (.cut 6 1 0 (.leaf 20 1 false true) (.leaf 10 1 false true)))
              (.cut 0 5 0 (.cut 5 0 0 (.leaf 20 0 true false) (.leaf 10 0 true false)) (.leaf 2 1 false true))))
          (.cut 1 5 0
            (.cut 5 1 0
              (.cut 0 5 0
                (.cut 6 2 0
                  (.leaf 31 0 true false)
                  (.cut 5 0 0
                    (.cut 6 1 0 (.cut 6 4 0 (.leaf 31 1 false false) (.leaf 25 0 true false)) (.leaf 27 0 true false))
                    (.leaf 17 1 false false)))
                (.leaf 7 1 false false))
              (.cut 5 0 0
                (.cut 6 4 0
                  (.leaf 31 1 false false)
                  (.cut 6 0 0 (.cut 6 2 0 (.leaf 11 0 true true) (.leaf 25 1 false false)) (.leaf 27 1 false false)))
                (.cut 0 5 0 (.cut 6 2 0 (.leaf 14 0 true false) (.leaf 17 1 false false)) (.leaf 2 1 false false))))
            (.cut 5 1 0
              (.cut 0 5 0
                (.cut 6 0 0 (.leaf 21 0 true false) (.cut 5 0 0 (.leaf 7 0 true false) (.leaf 10 0 true false)))
                (.leaf 7 1 false false))
              (.leaf 2 0 true false)))))
      (.cut 5 1 0
        (.cut 6 1 0
          (.cut 6 4 0
            (.leaf 11 1 false true)
            (.cut 5 4 0
              (.leaf 11 1 false false)
              (.cut 0 6 0
                (.cut 0 5 0
                  (.leaf 19 0 true true)
                  (.cut 1 6 0
                    (.cut 5 0 0
                      (.cut 5 2 0 (.cut 6 0 0 (.leaf 11 0 true false) (.leaf 12 0 true true)) (.leaf 4 1 false true))
                      (.leaf 5 1 false true))
                    (.leaf 1 1 false false)))
                (.cut 1 5 0
                  (.cut 6 0 0
                    (.cut 6 2 0
                      (.cut 5 0 0 (.leaf 11 0 true true) (.cut 0 5 0 (.leaf 12 0 true false) (.leaf 6 1 false true)))
                      (.leaf 4 1 false false))
                    (.leaf 5 1 false false))
                  (.leaf 1 1 false true)))))
          (.cut 6 0 0
            (.cut 1 6 0
              (.cut 5 0 0
                (.cut 1 5 0 (.leaf 19 1 false true) (.cut 5 4 0 (.leaf 12 1 false true) (.leaf 0 0 true true)))
                (.leaf 22 1 false true))
              (.cut 0 5 0
                (.cut 5 0 0 (.cut 6 2 0 (.leaf 11 0 true true) (.leaf 5 0 true false)) (.leaf 22 0 true false))
                (.leaf 1 1 false false)))
            (.cut 0 5 0
              (.leaf 8 0 true false)
              (.cut 1 6 0
                (.cut 0 6 0
                  (.cut 5 0 0 (.cut 5 2 0 (.leaf 12 0 true true) (.leaf 0 1 false true)) (.leaf 3 1 false true))
                  (.leaf 6 1 false false))
                (.leaf 1 1 false false)))))
        (.cut 5 0 0
          (.cut 1 5 0
            (.cut 6 0 0
              (.cut 1 6 0
                (.leaf 19 1 false true)
                (.cut 0 5 0
                  (.cut 6 4 0
                    (.cut 6 1 0 (.leaf 12 1 false false) (.cut 6 2 0 (.leaf 11 0 true true) (.leaf 5 0 true false)))
                    (.leaf 0 0 true false))
                  (.leaf 1 1 false false)))
              (.cut 6 1 0 (.leaf 22 1 false false) (.leaf 8 1 false false)))
            (.cut 0 6 0
              (.cut 5 2 0 (.cut 6 0 0 (.leaf 11 0 true false) (.leaf 12 0 true true)) (.leaf 5 0 true true))
              (.leaf 1 1 false true)))
          (.cut 1 5 0
            (.cut 6 0 0
              (.cut 1 6 0
                (.leaf 8 1 false true)
                (.cut 0 5 0
                  (.cut 6 1 0 (.cut 6 4 0 (.leaf 12 1 false false) (.leaf 0 0 true false)) (.leaf 3 0 true false))
                  (.leaf 1 1 false false)))
              (.leaf 3 1 false false))
            (.cut 0 6 0
              (.cut 6 1 0
                (.leaf 8 0 true true)
                (.cut 0 5 0
                  (.leaf 3 0 true false)
                  (.cut 6 0 0 (.cut 1 6 0 (.leaf 8 1 false true) (.leaf 1 1 false false)) (.leaf 3 0 true true))))
              (.leaf 1 1 false true))))))
    (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3500 in
lemma block20000 : Blocked (shape 2 0 0 0 0 1 1) [] :=
  exclusion (book := vol209 ++ vol223)
    (t := .cut 0 6 0
      (.cut 0 5 0
        (.cut 6 0 0
          (.cut 5 0 0
            (.cut 5 2 1
              (.leaf 7 0 true false)
              (.cut 5 6 0
                (.leaf 8 0 false true)
                (.cut 6 4 0
                  (.cut 5 1 0
                    (.cut 5 4 0 (.cut 6 1 0 (.leaf 16 0 false true) (.leaf 2 0 false false)) (.leaf 2 0 true true))
                    (.leaf 2 0 false true))
                  (.leaf 2 0 true false))))
            (.cut 5 2 1
              (.leaf 10 0 true false)
              (.cut 5 4 0
                (.leaf 15 0 false false)
                (.cut 5 6 0
                  (.cut 5 1 0 (.cut 5 3 1 (.leaf 10 0 false false) (.leaf 15 0 true false)) (.leaf 14 0 false false))
                  (.leaf 2 0 true true)))))
          (.cut 5 0 0
            (.cut 6 2 1
              (.leaf 10 0 true true)
              (.cut 6 4 0
                (.leaf 15 0 false true)
                (.cut 5 6 0
                  (.cut 6 1 0 (.cut 6 3 1 (.leaf 10 0 false true) (.leaf 15 0 true true)) (.leaf 14 0 false true))
                  (.leaf 2 0 true false))))
            (.cut 5 6 0
              (.leaf 11 0 false true)
              (.cut 6 4 0
                (.cut 5 1 0
                  (.cut 6 1 0 (.cut 5 4 0 (.leaf 16 0 false true) (.leaf 2 0 true true)) (.leaf 6 0 true false))
                  (.leaf 2 0 false true))
                (.leaf 2 0 true false)))))
        (.cut 5 0 0
          (.cut 6 0 0
            (.cut 6 3 1
              (.leaf 7 0 false true)
              (.cut 5 6 0
                (.leaf 8 0 true false)
                (.cut 5 4 0
                  (.cut 5 1 0
                    (.cut 0 5 1
                      (.cut 6 1 0 (.cut 6 4 0 (.leaf 16 0 false true) (.leaf 18 0 true true)) (.leaf 18 0 false true))
                      (.leaf 3 0 true true))
                    (.leaf 2 0 false true))
                  (.leaf 2 0 true true))))
            (.cut 6 3 1
              (.leaf 10 0 false true)
              (.cut 6 1 0
                (.leaf 15 0 true true)
                (.cut 6 2 1
                  (.leaf 10 0 true true)
                  (.cut 6 4 0
                    (.leaf 15 0 false true)
                    (.cut 5 6 0
                      (.leaf 14 0 false true)
                      (.cut 5 4 0 (.cut 5 1 0 (.leaf 13 0 false true) (.leaf 0 0 false true)) (.leaf 0 0 true true))))))))
          (.cut 5 1 0
            (.cut 0 5 1
              (.cut 5 4 0
                (.cut 6 0 0
                  (.cut 6 1 0 (.cut 6 4 0 (.leaf 16 0 false true) (.leaf 18 0 true true)) (.leaf 18 0 false true))
                  (.leaf 13 0 false true))
                (.cut 5 6 0
                  (.cut 6 1 0 (.cut 6 4 0 (.leaf 6 0 false true) (.leaf 9 0 true true)) (.leaf 19 0 false true))
                  (.leaf 2 0 true true)))
              (.leaf 3 0 true true))
            (.cut 5 6 0
              (.cut 6 1 0
                (.leaf 6 0 true true)
                (.cut 5 4 0
                  (.cut 6 4 0 (.leaf 9 0 false true) (.cut 0 5 1 (.leaf 19 0 true true) (.leaf 3 0 false true)))
                  (.cut 6 4 0 (.leaf 6 0 false true) (.cut 6 3 1 (.leaf 1 0 true true) (.leaf 17 0 true true)))))
              (.leaf 2 0 false true)))))
      (.cut 0 5 0
        (.cut 6 0 0
          (.cut 5 0 0
            (.cut 5 3 1
              (.leaf 7 0 false false)
              (.cut 5 6 0
                (.leaf 8 0 true true)
                (.cut 6 4 0
                  (.cut 6 1 0
                    (.cut 0 6 1
                      (.cut 5 1 0 (.cut 5 4 0 (.leaf 16 0 false true) (.leaf 18 0 true false)) (.leaf 18 0 false false))
                      (.leaf 3 0 true false))
                    (.leaf 2 0 false false))
                  (.leaf 2 0 true false))))
            (.cut 5 3 1
              (.leaf 10 0 false false)
              (.cut 5 1 0
                (.leaf 15 0 true false)
                (.cut 5 2 1
                  (.leaf 10 0 true false)
                  (.cut 5 4 0
                    (.leaf 15 0 false false)
                    (.cut 5 6 0
                      (.leaf 14 0 false false)
                      (.cut 6 4 0 (.cut 6 1 0 (.leaf 13 0 false false) (.leaf 0 0 false false)) (.leaf 0 0 true false))))))))
          (.cut 6 4 0
            (.cut 0 6 1
              (.cut 6 1 0
                (.cut 5 0 0
                  (.cut 5 1 0 (.cut 5 4 0 (.leaf 16 0 false true) (.leaf 18 0 true false)) (.leaf 18 0 false false))
                  (.leaf 13 0 false false))
                (.cut 5 1 0
                  (.leaf 6 0 true false)
                  (.cut 5 4 0 (.leaf 9 0 false false) (.cut 5 6 0 (.leaf 19 0 true false) (.leaf 0 0 false false)))))
              (.leaf 3 0 false false))
            (.cut 5 6 0
              (.cut 5 4 0
                (.leaf 6 0 false false)
                (.cut 6 1 0
                  (.cut 5 1 0 (.leaf 9 0 true false) (.cut 0 6 1 (.leaf 19 0 false false) (.leaf 3 0 true false)))
                  (.cut 5 1 0 (.leaf 6 0 true false) (.cut 5 3 1 (.leaf 1 0 true false) (.leaf 17 0 true false)))))
              (.leaf 2 0 true false))))
        (.cut 5 4 0
          (.cut 0 5 1
            (.cut 5 1 0
              (.cut 6 0 0
                (.cut 6 1 0 (.cut 6 4 0 (.leaf 16 0 false true) (.leaf 18 0 true true)) (.leaf 18 0 false true))
                (.cut 6 1 0 (.cut 6 4 0 (.leaf 16 0 false true) (.leaf 12 0 true false)) (.leaf 12 0 false false)))
              (.cut 6 4 0
                (.cut 6 1 0
                  (.cut 5 0 0 (.cut 0 6 1 (.leaf 18 0 false false) (.leaf 3 0 true false)) (.leaf 12 0 false true))
                  (.leaf 9 0 false false))
                (.leaf 4 0 false false)))
            (.leaf 3 0 false true))
          (.cut 6 1 0
            (.cut 0 6 1
              (.cut 5 0 0
                (.cut 6 4 0 (.leaf 18 0 true false) (.cut 5 1 0 (.leaf 9 0 true false) (.leaf 4 0 true true)))
                (.cut 6 4 0 (.leaf 12 0 true true) (.cut 5 1 0 (.leaf 9 0 true false) (.leaf 4 0 true true))))
              (.leaf 3 0 true false))
            (.cut 6 4 0
              (.leaf 4 0 false true)
              (.cut 5 1 0
                (.leaf 4 0 true false)
                (.cut 5 6 0
                  (.cut 5 3 1
                    (.leaf 1 0 true false)
                    (.cut 6 0 0
                      (.cut 5 0 0 (.leaf 8 0 true true) (.cut 6 3 1 (.leaf 1 0 true true) (.leaf 5 0 true true)))
                      (.leaf 5 0 true false)))
                  (.leaf 0 0 true false))))))))
    (by decide +kernel)

def sameFive (a b : Fin 5 → ℕ) := testAll fun i => decide (a i = b i)

lemma sameFive_ok {a b : Fin 5 → ℕ} (h : sameFive a b = true) : a = b :=
  funext fun i => of_decide_eq_true (testAll_ok h i)

def gallery1 : List (Fin 5 → ℕ) :=
  [vec 1 1 1 1 0,
   vec 2 0 1 1 0,
   vec 2 0 2 0 0,
   vec 2 1 0 0 1,
   vec 2 1 0 1 0,
   vec 2 1 1 0 0,
   vec 2 2 0 0 0,
   vec 3 0 1 0 0,
   vec 3 1 0 0 0,
   vec 4 0 0 0 0]

lemma gallery_all1 : profiles 4 (fun b => !largest b || gallery1.any (sameFive b)) = true := by
  decide +kernel

lemma listed1 {b : Fin 5 → ℕ} (a : largest b = true) (s : (∑ i, b i) = 4) :
    b ∈ gallery1 := by
  have t := profiles_ok gallery_all1 _ s
  simp only [a,Bool.not_true,Bool.false_or,List.any_eq_true] at t
  obtain ⟨r,g,v⟩ := t
  exact (sameFive_ok v).symm ▸ g

lemma restrict1 (b : Fin 5 → ℕ) (u : b ∈ gallery1) :
    Blocked (seven b 1 0) [] := by
  simp only [gallery1,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact block11110
  · exact block20110
  · exact block20200
  · exact block21001
  · exact block21010
  · exact block21100
  · exact block22000
  · exact block30100
  · exact block31000
  · exact block40000

def gallery2 : List (Fin 5 → ℕ) :=
  [vec 1 0 1 0 0,
   vec 1 1 0 0 0,
   vec 2 0 0 0 0]

lemma gallery_all2 : profiles 2 (fun b => !largest b || gallery2.any (sameFive b)) = true := by
  decide +kernel

lemma listed2 {b : Fin 5 → ℕ} (a : largest b = true) (s : (∑ i, b i) = 2) :
    b ∈ gallery2 := by
  have t := profiles_ok gallery_all2 _ s
  simp only [a,Bool.not_true,Bool.false_or,List.any_eq_true] at t
  obtain ⟨r,g,v⟩ := t
  exact (sameFive_ok v).symm ▸ g

lemma restrict2 (b : Fin 5 → ℕ) (u : b ∈ gallery2) :
    Blocked (seven b 1 1) [] := by
  simp only [gallery2,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl
  · exact block10100
  · exact block11000
  · exact block20000

lemma list_sizes (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (P Q : Finset (Fin 23)) :
    sizes F U c P Q = seven (singleCount F U c) P.card Q.card := by
  funext k
  rcases cases7 k with ⟨i,rfl⟩|rfl|rfl
  · rw [sizes,box,seven_at,seven_at]
  · rfl
  rfl

lemma Rim.small (h : Rim F U c) (u : 1 ≤ (noneOn F U).card) (v : (noneOn F U).card ≤ 2) : False := by
  obtain ⟨x,hx⟩ := card_pos.mp u
  obtain ⟨d,r,g⟩ := h.maximal
  let Q := (noneOn F U).erase x
  have q : Q.card = (noneOn F U).card - 1 := card_erase_of_mem hx
  have a : Marked F U d {x} Q := by
    refine ⟨r,?_,?_,card_singleton x |>.le,by omega⟩
    · simpa only [singleton_union] using insert_erase hx
    exact disjoint_singleton_left.mpr (notMem_erase _ _)
  have size := list_sizes F U d {x} Q
  rw [card_singleton,q] at size
  have w := r.widthS
  have b : withinBox (raw F U d {x} Q) [] := fun _ _ _ _ h => False.elim (List.not_mem_nil h)
  rcases (show (noneOn F U).card = 1 ∨ (noneOn F U).card = 2 by omega) with f|f
  · rw [f] at size
    exact restrict1 _ (listed1 g (by omega)) F U d _ _ a size b
  rw [f] at size
  exact restrict2 _ (listed2 g (by omega)) F U d _ _ a size b

/- The last case has no single classes relative to the cycle.
   Each double class has size four. We now classify its vertices by
   their neighbors in the exceptional set E, called their mask. -/
structure Tri (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (E : Finset (Fin 23)) : Prop extends Rim F U c where
  outside : noneOn F U = E
  card : E.card = 3
  maxEdges : F.edgeFinset.card ≤ 92

lemma Tri.empty (h : Tri F U c E) (i : Fin 5) : singles F U c i = ∅ := by
  have g := h.six
  rw [h.outside,h.card] at g
  have w : onceOn F U = ∅ := card_eq_zero.mp (by omega)
  simp [singles,traceOn,w]

lemma Tri.four (h : Tri F U c E) (i : Fin 5) : (twins F c i).card = 4 := by
  have e := h.count i
  simp only [h.outside,h.card,singleCount,h.empty,card_empty] at e
  exact e

lemma Tri.err (h : Tri F U c E) (i : Fin 5) : Disjoint (twins F c i) E :=
  h.outside ▸ h.dz i

lemma Tri.blank (h : Tri F U c E) (i : Fin 5) : hits F (c i) E = 0 :=
  h.outside ▸ h.zero_at i

lemma Tri.classes (h : Tri F U c E) (x : Fin 23) : x ∈ E ∨ ∃ i, x ∈ twins F c i := by
  rcases h.split x with a|⟨j,b⟩|t
  · exact Or.inr a
  · simp [h.empty] at b
  exact Or.inl (h.outside ▸ t)

lemma Tri.lost (h : Tri F U c E) (hx : x ∈ twins F c i) (hy : y ∈ twins F c j)
    (e : j = i-1 ∨ j = i+1) (n : ¬ F.Adj x y) :
    ∃ z ∈ E, F.Adj x z ∧ F.Adj y z := by
  obtain ⟨z,u,v,t⟩ := h.common hx hy e n
  simp only [h.outside,h.empty,notMem_empty,or_false] at t
  exact ⟨z,t,u,v⟩

lemma Tri.limit (h : Tri F U c E) (hx : x ∈ twins F c i) :
    hits F x E ≤ missing F x (twins F c (i-1)) + missing F x (twins F c (i+1)) := by
  have e := h.identity hx
  simp only [h.empty,missing,card_empty,hits,inter_empty,h.outside] at e
  unfold missing hits
  omega

lemma Tri.vanishing (h : Tri F U c E) (s : S ⊆ twins F c i) (t : T ⊆ twins F c j)
    (n : j ≠ i-1) (m : j ≠ i+1) : mass F S T = 0 := by
  apply no_mass
  intro x hx y hy d
  exact (h.dd_edge (s hx) (t hy) d).elim n m

abbrev letters (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (z : Fin 23) (i : Fin 5) := hits F z (twins F c i)

def adjSum (v : Fin 5 → ℕ) (i : Fin 5) := v (i-1) + v (i+1)
def prod5 (v : Fin 5 → ℕ) := ∑ i, v (i-1) * v i
def total5 (v : Fin 5 → ℕ) := ∑ i, v i

lemma Tri.cap (h : Tri F U c E) (hz : z ∈ E) (i : Fin 5) :
    letters F c z i ≤ 3 := by
  have t := hits_le F z ((twins F c i).erase (c i))
  have g : ¬ F.Adj z (c i) := fun e => (zero_iff _ _ _).mp (h.blank i) z hz e.symm
  have f : traceOn F z ((twins F c i).erase (c i)) = traceOn F z (twins F c i) := by
    ext x
    simp only [mem_trace,mem_erase]
    exact ⟨fun p => ⟨p.1,p.2.2⟩,fun p => ⟨p.1,fun u => g (u ▸ p.1),p.2⟩⟩
  rw [card_erase_of_mem (h.anchor i),h.four] at t
  exact le_trans (congrArg Finset.card f.symm).le t

lemma Tri.hits_rim (h : Tri F U c E) (hz : z ∈ E) (i : Fin 5) :
    1 ≤ adjSum (letters F c z) i := by
  have n : z ≠ c i := fun e => disjoint_left.mp (h.err i) (h.anchor i) (e ▸ hz)
  have f : ¬ F.Adj z (c i) := fun e => (zero_iff _ _ _).mp (h.blank i) z hz e.symm
  obtain ⟨y,d,g⟩ := h.sat z (c i) n f
  have s := (F.mem_neighborFinset _ _).mpr g
  rw [h.neighbors,h.empty,union_empty,mem_union] at s
  unfold adjSum letters
  rcases s with a|a <;> have := force_positive F a d <;> omega

lemma Tri.degree (h : Tri F U c E) (x : Fin 23) :
    F.degree x = total5 (letters F c x) + hits F x E := by
  have e := h.div x
  simpa only [total5,letters,h.empty,h.outside,hits,inter_empty,card_empty,sum_const_zero,add_zero] using e

lemma Tri.ee (h : Tri F U c E) (S : Finset (Fin 23)) :
    (∑ i, mass F (twins F c i) S) + mass F E S + loss F S = S.card * 8 := by
  have b := h.budget S
  simpa only [h.empty,h.outside,mass,sum_empty,sum_const_zero,add_zero] using b

lemma slide {G : Type*} [AddCommMonoid G] (f : Fin 5 → G) (a : Fin 5) :
    (∑ i, f (i+a)) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

lemma slideBack {G : Type*} [AddCommMonoid G] (f : Fin 5 → G) (a : Fin 5) :
    (∑ i, f (i-a)) = ∑ i, f i := by
  simpa only [sub_eq_add_neg] using slide f (-a)

def holes (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S T : Finset (Fin 23)) :=
  S.card * T.card - mass F S T

lemma fill (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S T : Finset (Fin 23)) :
    holes F S T + mass F S T = S.card * T.card :=
  Nat.sub_add_cancel (mass_le F _ _)

lemma mirror (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S T : Finset (Fin 23)) :
    holes F S T = holes F T S := by rw [holes,holes,mul_comm,sym_mass]

lemma holes_sum (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S T : Finset (Fin 23)) :
    holes F S T = ∑ x ∈ S, missing F x T := by
  apply Nat.add_right_cancel (m := mass F S T)
  rw [fill]
  unfold mass
  simp only [← sum_add_distrib,missing_sum,sum_const,smul_eq_mul]

lemma holes_part (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (T : Finset (Fin 23))
    (sub : S ⊆ H) : holes F (H \ S) T + holes F S T = holes F H T := by
  simp only [holes_sum]
  exact sum_sdiff sub

lemma holes_part' (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (T : Finset (Fin 23))
    (sub : S ⊆ H) : holes F T (H \ S) + holes F T S = holes F T H := by
  simp only [mirror F T]
  exact holes_part F T sub

def lostPairs (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23) :=
  ∑ i, holes F (twins F c (i-1)) (twins F c i)

def burden (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (E : Finset (Fin 23)) := ∑ i, mass F (twins F c i) E

lemma Tri.burden_le (h : Tri F U c E) : burden F c E + mass F E E ≤ 24 := by
  have v := h.ee E
  rw [h.card] at v
  unfold burden
  omega

lemma sum_letters (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (E : Finset (Fin 23)) : burden F c E = ∑ z ∈ E, total5 (letters F c z) := by
  simp only [burden,total5,sym_mass F _ E]
  rw [sum_comm]

lemma Tri.mass_row (h : Tri F U c E) (i : Fin 5) :
    (∑ x ∈ twins F c i, F.degree x) = mass F (twins F c (i-1)) (twins F c i) +
      mass F (twins F c i) (twins F c (i+1)) + mass F (twins F c i) E := by
  rw [sym_mass F (twins F c (i-1))]
  simp only [mass,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  simpa only [h.empty,h.outside,hits,inter_empty,card_empty,add_zero] using h.row hx

lemma Tri.account (h : Tri F U c E) :
    2 * F.edgeFinset.card + 2 * lostPairs F c =
      160 + mass F E E + 2 * burden F c E := by
  have a := F.sum_degrees_eq_twice_card_edges
  rw [h.decomposition,h.outside] at a
  simp only [h.empty,sum_empty,sum_const_zero,add_zero,h.mass_row,sum_add_distrib] at a
  have b : (∑ x ∈ E, F.degree x) = burden F c E + mass F E E := by
    rw [sum_letters]
    simp only [h.degree,sum_add_distrib,mass]
  have d := slide (fun i => mass F (twins F c (i-1)) (twins F c i)) 1
  simp only [add_sub_cancel_right] at d
  have t := sum_congr (s₁ := (univ : Finset (Fin 5))) rfl
    (fun i _ => fill F (twins F c (i-1)) (twins F c i))
  simp only [h.four,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at t
  unfold burden at b
  unfold burden lostPairs
  omega

/- The adjacent products of five numbers count collisions of a
   fixed letter. Expanding around any nonzero subvector gives an
   additional lower bound on the collisions involving new entries. -/
def mixed (w t : Fin 5 → ℕ) := ∑ i, adjSum w i * t i
def extra (w t : Fin 5 → ℕ) := ∑ i, (adjSum w i - 1) * t i
def vacant (w t : Fin 5 → ℕ) (i : Fin 5) := if adjSum w i = 0 then t i else 0

lemma mixed_comm (w t : Fin 5 → ℕ) : mixed w t = mixed t w := by
  simp only [mixed,adjSum,add_mul,sum_add_distrib]
  have a := slide (fun i => w (i-1) * t i) 1
  have b := slideBack (fun i => w (i+1) * t i) 1
  simp only [add_sub_cancel_right,sub_add_cancel] at a b
  rw [← a,← b,add_comm]
  simp only [mul_comm]

lemma expanded (w t : Fin 5 → ℕ) :
    prod5 (w+t) = prod5 w + prod5 t + mixed w t := by
  simp only [prod5,mixed,adjSum,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  have a := slide (fun i => t (i-1) * w i) 1
  simp only [add_sub_cancel_right] at a
  rw [← a]
  simp only [mul_comm]
  omega

lemma vacant_le {w t : Fin 5 → ℕ} (a : ∀ i, 1 ≤ adjSum (w+t) i) (i : Fin 5) :
    vacant w t i ≤ t (i-1) * t i + t i * t (i+1) := by
  unfold vacant
  split
  · rename_i e
    have d := a i
    simp only [adjSum,Pi.add_apply] at d e
    have b := Nat.mul_le_mul_right (t i) (show 1 ≤ t (i-1) + t (i+1) by omega)
    rw [one_mul,add_mul,mul_comm (t (i+1))] at b
    exact b
  exact Nat.zero_le _

lemma vacant_all {w t : Fin 5 → ℕ} (a : ∀ i, 1 ≤ adjSum (w+t) i)
    {j : Fin 5} (p : 0 < w j) : (∑ i, vacant w t i) ≤ prod5 t := by
  rw [prod5,ring5 _ j,ring5 _ j]
  have u := vacant_le a j
  have v := vacant_le a (j+2)
  have f := vacant_le a (j-2)
  have q : vacant w t (j-1) = 0 := by
    rw [vacant,if_neg]; simp only [adjSum,turn j]; omega
  have r : vacant w t (j+1) = 0 := by
    rw [vacant,if_neg]; simp only [adjSum,turn j]; omega
  simp only [turn j,q,r] at v f ⊢
  by_cases b : 0 < t (j-1)
  · have g := Nat.mul_le_mul_left (t (j-2)) (show 1 ≤ t (j-1) from b)
    rw [mul_one] at g
    have l : vacant w t (j-2) ≤ t (j-2) := by unfold vacant; split <;> omega
    omega
  by_cases d : 0 < t (j+1)
  · have g := Nat.mul_le_mul_right (t (j+2)) (show 1 ≤ t (j+1) from d)
    rw [one_mul] at g
    have l : vacant w t (j+2) ≤ t (j+2) := by unfold vacant; split <;> omega
    omega
  have g := a j
  simp only [adjSum,Pi.add_apply] at g
  by_cases k : 0 < w (j-1)
  · have l : vacant w t (j-2) = 0 := by
      rw [vacant,if_neg]; simp only [adjSum,turn j]; omega
    omega
  have l : vacant w t (j+2) = 0 := by
    rw [vacant,if_neg]; simp only [adjSum,turn j]; omega
  omega

lemma extra_bound {w t : Fin 5 → ℕ} (a : ∀ i, 1 ≤ adjSum (w+t) i)
    (p : ∃ j, 0 < w j) : prod5 w + total5 t + extra w t ≤ prod5 (w+t) := by
  obtain ⟨j,hj⟩ := p
  have c := vacant_all a hj
  have d : total5 t + extra w t = (∑ i, vacant w t i) + mixed w t := by
    unfold total5 extra mixed
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold vacant
    cases adjSum w i with
    | zero => simp
    | succ k => simp [add_mul,add_comm]
  rw [expanded]
  omega

lemma beta_bound (v : Fin 5 → ℕ) (a : ∀ i, 1 ≤ adjSum v i) : total5 v ≤ prod5 v + 1 := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < v j := by
    have g := a 0
    rw [adjSum] at g
    by_cases b : 0 < v (0-1)
    · exact ⟨_,b⟩
    exact ⟨0+1,by omega⟩
  let w : Fin 5 → ℕ := fun i => if i = j then 1 else 0
  let t := v - w
  have e : w + t = v := by
    funext i
    simp only [Pi.add_apply,t,Pi.sub_apply,w]
    split
    · subst i; omega
    omega
  have g := extra_bound (w := w) (t := t) (by rw [e]; exact a) ⟨j,by simp [w]⟩
  have f : total5 w = 1 := by simp [total5,w]
  have d : total5 (w+t) = total5 w + total5 t := by simp [total5,sum_add_distrib]
  rw [e] at d g
  omega

abbrev thick (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (E : Finset (Fin 23)) (i : Fin 5) := (twins F c i).filter fun x => 2 ≤ hits F x E

abbrev thin (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (E : Finset (Fin 23)) (i : Fin 5) := twins F c i \ thick F c E i

abbrev bulk (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (E : Finset (Fin 23)) (i : Fin 5) := (thick F c E i).card

abbrev largeAt (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (E : Finset (Fin 23)) (z : Fin 23) (i : Fin 5) := hits F z (thick F c E i)

abbrev lightAt (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (E : Finset (Fin 23)) (z : Fin 23) (i : Fin 5) := hits F z (thin F c E i)

lemma thick_sub (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (E : Finset (Fin 23)) (i : Fin 5) : thick F c E i ⊆ twins F c i := filter_subset _ _

lemma thin_sub (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (E : Finset (Fin 23)) (i : Fin 5) : thin F c E i ⊆ twins F c i := sdiff_subset

lemma thin_spec (hx : x ∈ thin F c E i) : hits F x E ≤ 1 := by
  obtain ⟨p,q⟩ := mem_sdiff.mp hx
  exact Nat.le_of_not_gt (fun b => q (mem_filter.mpr ⟨p,b⟩))

lemma partsAt (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (E : Finset (Fin 23)) (z : Fin 23) (i : Fin 5) :
    largeAt F c E z i + lightAt F c E z i = letters F c z i :=
  intersect_add F z (thick_sub _ _ _ _)

lemma Tri.no_big (h : Tri F U c E) (i j : Fin 5) :
    mass F (thick F c E i) (thick F c E j) = 0 := by
  apply no_mass
  intro x hx y hy d
  have a := (mem_filter.mp hx).2
  have b := (mem_filter.mp hy).2
  have e := h.subMissing d E
  have g := missing_sum F x E
  rw [h.card] at g
  omega

lemma Tri.bulk_le (h : Tri F U c E) (i : Fin 5) : bulk F c E i ≤ 3 := by
  have t : thick F c E i ⊆ (twins F c i).erase (c i) := by
    intro x hx
    refine mem_erase.mpr ⟨?_,(mem_filter.mp hx).1⟩
    rintro rfl
    have := (mem_filter.mp hx).2
    rw [h.blank] at this
    omega
  have a := card_le_card t
  rw [card_erase_of_mem (h.anchor i),h.four] at a
  exact a

def overlaps (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (E S T : Finset (Fin 23)) :=
  ∑ z ∈ E, hits F z S * hits F z T

lemma overlap_swap (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (E S T : Finset (Fin 23)) :
    overlaps F E S T = overlaps F E T S := by simp only [overlaps,mul_comm]

lemma overlap_sum (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (E S T : Finset (Fin 23)) :
    overlaps F E S T = ∑ x ∈ S, mass F T (traceOn F x E) := by
  simp only [overlaps,sum_indicators F _ S,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sym_mass,← sum_filter]
  have p : E.filter (fun z => F.Adj z x) = traceOn F x E := by
    ext z
    rw [mem_filter,mem_trace,and_comm,adj_comm]
  rw [p]

lemma overlap_part (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (E T : Finset (Fin 23))
    (sub : S ⊆ H) :
    overlaps F E (H \ S) T + overlaps F E S T = overlaps F E H T := by
  simp only [overlap_sum]
  exact sum_sdiff sub

lemma overlap_part' (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (E T : Finset (Fin 23))
    (sub : S ⊆ H) :
    overlaps F E T (H \ S) + overlaps F E T S = overlaps F E T H := by
  simp only [overlap_swap F E T]
  exact overlap_part F E T sub

lemma Tri.thin_pairs (h : Tri F U c E) (s : T ⊆ twins F c j) (e : j = i-1 ∨ j = i+1) :
    overlaps F E (thin F c E i) T = holes F (thin F c E i) T := by
  rw [overlap_sum,holes_sum]
  apply sum_congr rfl
  intro x hx
  have a : ∑ y ∈ T, (hits F y (traceOn F x E) + if F.Adj x y then 1 else 0) = ∑ _y ∈ T, 1 := by
    apply sum_congr rfl
    intro y hy
    split
    · rename_i d
      have g : hits F y (traceOn F x E) = 0 :=
        (zero_iff _ _ _).mpr fun z hz => common_free h.tf d (mem_trace.mp hz).1
      omega
    rename_i d
    obtain ⟨z,t,p,q⟩ := h.lost (thin_sub _ _ _ _ hx) (s hy) e d
    have := force_positive F (mem_trace.mpr ⟨p,t⟩) q
    have := (hits_le F y (traceOn F x E)).trans (thin_spec hx)
    omega
  rw [sum_add_distrib,← sum_indicators,sum_const,smul_eq_mul,mul_one] at a
  have b := missing_sum F x T
  unfold mass
  omega

lemma Tri.pair_count (h : Tri F U c E) (i : Fin 5) :
    holes F (twins F c (i-1)) (twins F c i) +
      overlaps F E (thick F c E (i-1)) (thick F c E i) =
    bulk F c E (i-1) * bulk F c E i + overlaps F E (twins F c (i-1)) (twins F c i) := by
  have a := thick_sub F c E (i-1)
  have b := thick_sub F c E i
  rw [← holes_part F _ a,← holes_part' F (thick F c E (i-1)) b,
    ← overlap_part F E _ a,← overlap_part' F E (thick F c E (i-1)) b]
  have p := h.thin_pairs (i := i-1) (Subset.refl (twins F c i)) (Or.inr (by simp only [turn i]))
  have q := h.thin_pairs (i := i) a (Or.inl rfl)
  rw [overlap_swap,mirror] at q
  have f := fill F (thick F c E (i-1)) (thick F c E i)
  rw [h.no_big] at f
  unfold bulk
  unfold thin at p q
  omega

lemma Tri.all_pairs (h : Tri F U c E) :
    lostPairs F c + (∑ z ∈ E, prod5 (largeAt F c E z)) =
    prod5 (bulk F c E) + ∑ z ∈ E, prod5 (letters F c z) := by
  have a := sum_congr (s₁ := (univ : Finset (Fin 5))) rfl (fun i _ => h.pair_count i)
  simp only [overlaps,sum_add_distrib] at a
  unfold prod5
  rw [sum_comm (s := E),sum_comm (s := E)]
  exact a

structure Corners (E : Finset (Fin 23)) (x y z : Fin 23) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  set : E = {x,y,z}

lemma Corners.first (g : Corners E x y z) : x ∈ E := by rw [g.set]; simp
lemma Corners.second (g : Corners E x y z) : y ∈ E := by rw [g.set]; simp
lemma Corners.last (g : Corners E x y z) : z ∈ E := by rw [g.set]; simp

lemma Corners.list (g : Corners E x y z) {w} (a : w ∈ E) : w = x ∨ w = y ∨ w = z := by
  simpa only [g.set,mem_insert,mem_singleton] using a

lemma Corners.exchange (g : Corners E x y z) : Corners E y x z :=
  ⟨g.xy.symm,g.yz,g.xz,by rw [g.set,insert_comm]⟩

lemma Corners.cycle (g : Corners E x y z) : Corners E y z x :=
  ⟨g.yz,g.xy.symm,g.xz.symm,by rw [g.set]; ext; simp [or_comm,or_left_comm]⟩

lemma Corners.sum (g : Corners E x y z) {G : Type*} [AddCommMonoid G] (f : Fin 23 → G) :
    (∑ e ∈ E, f e) = f x + (f y + f z) := by
  rw [g.set,sum_insert (by simp [g.xy,g.xz]),sum_insert (by simp [g.yz]),sum_singleton]

lemma Corners.hit (g : Corners E x y z) (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (w : Fin 23) :
    hits F w E = (if F.Adj w x then 1 else 0) +
      ((if F.Adj w y then 1 else 0) + (if F.Adj w z then 1 else 0)) := by
  rw [sum_indicators,g.sum]

lemma Corners.double (g : Corners E x y z) (hx : F.Adj w x) (hy : F.Adj w y) :
    2 ≤ hits F w E := by
  rw [g.hit,if_pos hx,if_pos hy]; omega

lemma Tri.third (h : Tri F U c E) (hx : x ∈ E) (hy : y ∈ E) (n : x ≠ y) :
    ∃ z, Corners E x y z := by
  have b : y ∈ E.erase x := mem_erase.mpr ⟨n.symm,hy⟩
  have a : ((E.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem b,card_erase_of_mem hx,h.card]
  obtain ⟨z,r⟩ := card_eq_one.mp a
  have t : z ∈ (E.erase x).erase y := r.symm ▸ mem_singleton_self z
  obtain ⟨u,d⟩ := mem_erase.mp t
  refine ⟨z,n,(mem_erase.mp d).1.symm,u.symm,?_⟩
  rw [← r,insert_erase b,insert_erase hx]

lemma Tri.modes (h : Tri F U c E) :
    indep F E ∨ (∃ x y z, Corners E x y z ∧ F.Adj x y ∧ ¬ F.Adj x z ∧ ¬ F.Adj y z) ∨
      ∃ x y z, Corners E x y z ∧ ¬ F.Adj x y ∧ F.Adj x z ∧ F.Adj y z := by
  by_cases a : indep F E
  · exact Or.inl a
  unfold indep at a
  push Not at a
  obtain ⟨x,hx,y,hy,d⟩ := a
  obtain ⟨z,g⟩ := h.third hx hy d.ne
  right
  by_cases b : F.Adj x z
  · exact Or.inr ⟨y,z,x,g.cycle,common_free h.tf d b,d.symm,b.symm⟩
  by_cases e : F.Adj y z
  · exact Or.inr ⟨x,z,y,g.exchange.cycle,b,d,e.symm⟩
  exact Or.inl ⟨x,y,z,g,d,b,e⟩

lemma Tri.overlap_pos (h : Tri F U c E) (g : Corners E x y z) (n : ¬ F.Adj x y)
    (out : ¬ F.Adj x z ∨ ¬ F.Adj y z) : ∃ i, 0 < largeAt F c E x i := by
  obtain ⟨w,a,b⟩ := h.sat x y g.xy n
  rcases h.classes w with ew|⟨i,p⟩
  · rcases g.list ew with rfl|rfl|rfl
    · exact (a.ne rfl).elim
    · exact (b.ne rfl).elim
    exact (out.elim (fun t => t a) (fun t => t b)).elim
  exact ⟨i,force_positive F (mem_filter.mpr ⟨p,g.double a.symm b.symm⟩) a⟩

lemma Tri.independent_pos (h : Tri F U c E) (r : indep F E) (hx : x ∈ E) :
    ∃ i, 0 < largeAt F c E x i := by
  have e : 0 < (E.erase x).card := by rw [card_erase_of_mem hx,h.card]; decide
  obtain ⟨y,hy⟩ := card_pos.mp e
  obtain ⟨n,t⟩ := mem_erase.mp hy
  obtain ⟨z,g⟩ := h.third hx t n.symm
  exact h.overlap_pos g (r _ hx _ t) (Or.inl (r _ hx _ g.last))

/- One internal edge. In positions with just one neighboring
   occurrence of the isolated letter, keep at most one copy of each
   double mask. The loss of products cancels when comparing the two
   vectors before and after the same deletion. -/
def shorten (l v : Fin 5 → ℕ) (i : Fin 5) :=
  if adjSum l i = 1 then min 1 (v i) else v i

def room (l : Fin 5 → ℕ) (i : Fin 5) :=
  if adjSum l i = 1 then min 2 (l i) else l i

def allow5 (v : Fin 5 → ℕ) := min (total5 v) (prod5 v + 1)

lemma total_add (u v : Fin 5 → ℕ) :
    total5 (u+v) = total5 u + total5 v := by simp [total5,sum_add_distrib]

lemma mixed_add (u v w : Fin 5 → ℕ) :
    mixed (u+v) w = mixed u w + mixed v w := by
  simp only [mixed,adjSum,Pi.add_apply,add_mul,sum_add_distrib]
  omega

lemma adj_add (u v : Fin 5 → ℕ) (i : Fin 5) :
    adjSum (u+v) i = adjSum u i + adjSum v i := by
  simp only [adjSum,Pi.add_apply]
  omega

lemma rebate_mono {u v : Fin 5 → ℕ} (a : ∀ i, u i ≤ v i) : allow5 u ≤ allow5 v :=
  min_le_min (sum_le_sum fun i _ => a i) (Nat.add_le_add_right
    (sum_le_sum fun i _ => Nat.mul_le_mul (a (i-1)) (a i)) 1)

lemma rebate_le (v : Fin 5 → ℕ) : allow5 v ≤ total5 v := min_le_left _ _

lemma shorten_le (l v : Fin 5 → ℕ) (i : Fin 5) : shorten l v i ≤ v i := by
  unfold shorten; split <;> omega

lemma rebate_bound {u t : Fin 5 → ℕ} (a : ∀ i, 1 ≤ adjSum (u+t) i)
    (b : ∃ i, 0 < u i) :
    total5 (u+t) + prod5 u ≤ prod5 (u+t) + allow5 u := by
  have g := extra_bound a b
  have h := beta_bound _ a
  rw [total_add] at h ⊢
  unfold allow5
  omega

lemma discount {l w t : Fin 5 → ℕ} (a : ∀ i, 1 ≤ adjSum (w+t) i)
    (b : ∃ i, 0 < w i) (d : ∀ i, 0 < w i → 2 ≤ adjSum l i + adjSum t i) :
    total5 (w+t) + prod5 w ≤ prod5 (w+t) + allow5 (shorten l w) := by
  let u := shorten l w
  let r := w - u
  have e : u + r = w := by
    funext i
    change u i + (w i - u i) = w i
    have q : u i ≤ w i := shorten_le _ _ _
    omega
  have nz : ∀ i, 0 < w i → 0 < u i := by
    intro i p
    unfold u shorten
    split <;> omega
  have g : ∀ i, 1 ≤ adjSum (u+t) i := by
    intro i
    have f := a i
    have v := nz (i-1)
    have y := nz (i+1)
    simp only [adjSum,Pi.add_apply] at f ⊢
    omega
  obtain ⟨i,p⟩ := b
  have h := rebate_bound g ⟨i,nz i p⟩
  have q : total5 r ≤ mixed t r := by
    apply sum_le_sum
    intro j _
    by_cases v : 0 < r j
    · have l1 : adjSum l j = 1 ∧ 0 < w j := by
        simp only [r,Pi.sub_apply,u,shorten] at v
        split at v <;> omega
      have z := d j l1.2
      have f := Nat.mul_le_mul_right (r j) (show 1 ≤ adjSum t j by omega)
      rwa [one_mul] at f
    rw [Nat.eq_zero_of_le_zero (not_lt.mp v),mul_zero]
  have f : w + t = (u+t)+r := by rw [← e,add_right_comm]
  change _ ≤ _ + allow5 u
  rw [f,total_add,expanded (u+t),mixed_add,← e,expanded u r]
  omega

lemma compare_one {l v w : Fin 5 → ℕ} (g : ∀ i, v i + w i ≤ l i) :
    (∀ i, shorten l v i ≤ room l i) ∧
    allow5 (shorten l w) ≤ allow5 (shorten l (room l - shorten l v)) := by
  constructor
  · intro i
    have := g i
    unfold shorten room
    split <;> omega
  apply rebate_mono
  intro i
  have := g i
  simp only [shorten,room,Pi.sub_apply]
  split <;> omega

def across (a : Fin 5 → ℕ) (g : (Fin 5 → ℕ) → Bool) : Bool :=
  through (fun i => through (fun j => through (fun k => through (fun l =>
    through (fun m => g (vec i j k l m)) (a 4)) (a 3)) (a 2)) (a 1)) (a 0)

lemma across_ok {a b : Fin 5 → ℕ} {g : (Fin 5 → ℕ) → Bool} (k : across a g = true)
    (e : ∀ i, b i ≤ a i) : g b = true := by
  rw [across] at k
  have u := through_le k (e 0)
  have v := through_le u (e 1)
  have w := through_le v (e 2)
  have x := through_le w (e 3)
  have f := through_le x (e 4)
  rwa [← vec_eq] at f

def testOne (l : Fin 5 → ℕ) : Bool :=
  !testAll (fun i => decide (1 ≤ adjSum l i)) ||
  decide (total5 l + total5 (room l) < 7 + prod5 l) ||
  across (room l) (fun x =>
    decide (total5 l + allow5 (shorten l x) + allow5 (shorten l (room l - x)) < 7 + prod5 l))

set_option maxHeartbeats 3200000 in
lemma allOne : across (fun _ => 3) testOne = true := by decide +kernel

lemma end_one {l v w : Fin 5 → ℕ} (a : ∀ i, 1 ≤ adjSum l i)
    (b : ∀ i, l i ≤ 3) (g : ∀ i, v i + w i ≤ l i) :
    total5 l + allow5 (shorten l v) + allow5 (shorten l w) < 7 + prod5 l := by
  have t := across_ok allOne b
  have p := all_ok (g := fun i => decide (1 ≤ adjSum l i)) (fun i => decide_eq_true (a i))
  simp only [testOne,p,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at t
  obtain ⟨u,q⟩ := compare_one g
  rcases t with r|r
  · have m : total5 (shorten l v) + total5 (shorten l w) ≤ total5 (room l) := by
      unfold total5
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have := g i
      unfold shorten room
      split <;> omega
    have := rebate_le (shorten l v)
    have := rebate_le (shorten l w)
    omega
  have d := of_decide_eq_true (across_ok r u)
  have f : shorten l (shorten l v) = shorten l v := by
    funext i
    simp only [shorten]
    split <;> omega
  rw [f] at d
  omega

lemma Tri.big_last (h : Tri F U c E) (g : Corners E x y z) (d : F.Adj x y)
    (a : w ∈ thick F c E i) : F.Adj w z := by
  have v := (mem_filter.mp a).2
  rw [g.hit F] at v
  by_contra n
  rw [if_neg n] at v
  by_cases b : F.Adj w x
  · rw [if_neg (common_free h.tf b.symm d)] at v
    split at v <;> omega
  rw [if_neg b] at v
  split at v <;> omega

lemma Tri.large_last (h : Tri F U c E) (g : Corners E x y z) (d : F.Adj x y) :
    largeAt F c E z = bulk F c E := by
  funext i
  exact full_hits.mpr (fun _ a => (h.big_last g d a).symm)

lemma Tri.two_large (h : Tri F U c E) (g : Corners E x y z) (d : F.Adj x y) (i : Fin 5) :
    largeAt F c E x i + largeAt F c E y i ≤ letters F c z i := by
  have p := h.subMissing d (thick F c E i)
  have q := missing_sum F x (thick F c E i)
  have r := partsAt F c E z i
  rw [h.large_last g d] at r
  unfold largeAt
  unfold bulk at r
  omega

lemma Tri.miss_one (h : Tri F U c E) (g : Corners E x y z)
    (d : F.Adj x y) (a : w ∈ thick F c E i) (f : F.Adj x w) (s : j = i-1 ∨ j = i+1) :
    missing F w (twins F c j) ≤ letters F c z j + lightAt F c E x j := by
  rw [← missing_card]
  refine le_trans (card_le_card ?_) (card_union_le (traceOn F z (twins F c j))
    (traceOn F x (thin F c E j)))
  intro u hu
  obtain ⟨p,q⟩ := mem_sdiff.mp hu
  obtain ⟨e,b,v,l⟩ := h.lost (mem_filter.mp a).1 p s (fun k => q (mem_trace.mpr ⟨k,p⟩))
  by_cases t : u ∈ thick F c E j
  · exact mem_union_left _ (mem_trace.mpr ⟨(h.big_last g d t).symm,p⟩)
  rcases g.list b with rfl|rfl|rfl
  · exact mem_union_right _ (mem_trace.mpr ⟨l.symm,mem_sdiff.mpr ⟨p,t⟩⟩)
  · exact (common_free h.tf f d v).elim
  exact mem_union_left _ (mem_trace.mpr ⟨l.symm,p⟩)

lemma Tri.one_term (h : Tri F U c E) (g : Corners E x y z) (d : F.Adj x y)
    (p : ¬ F.Adj x z) (q : ¬ F.Adj y z) :
    total5 (letters F c x) + prod5 (largeAt F c E x) ≤ prod5 (letters F c x) +
      allow5 (shorten (letters F c z) (largeAt F c E x)) := by
  have a : largeAt F c E x + lightAt F c E x = letters F c x := funext (partsAt F c E x)
  rw [← a]
  apply discount
  · rw [a]; exact h.hits_rim g.first
  · exact h.overlap_pos g.cycle.cycle.exchange p (Or.inr (fun b => q b.symm))
  intro i u
  obtain ⟨w,t,r⟩ := hit_edge F (S := thick F c E i) u
  have v := (F.mem_neighborFinset _ _).mp r
  have b := h.limit (mem_filter.mp t).1
  have n := (mem_filter.mp t).2
  have l := h.miss_one g d t v (j := i-1) (Or.inl rfl)
  have k := h.miss_one g d t v (j := i+1) (Or.inr rfl)
  unfold adjSum
  omega

lemma Tri.one (h : Tri F U c E) (g : Corners E x y z) (d : F.Adj x y)
    (p : ¬ F.Adj x z) (q : ¬ F.Adj y z) : False := by
  have z0 : mass F E E = 2 := by
    have r := (show ¬ F.Adj z x from fun a => p a.symm)
    have s := (show ¬ F.Adj z y from fun a => q a.symm)
    rw [mass,g.sum]
    have n : ∀ a, ¬ F.Adj a a := fun _ e => e.ne rfl
    simp only [g.hit,n,if_false,if_pos d,if_pos d.symm,if_neg p,if_neg q,if_neg r,if_neg s]
    decide
  have m := h.account
  rw [z0,sum_letters,g.sum] at m
  have b := h.all_pairs
  rw [g.sum,g.sum,h.large_last g d] at b
  have a := h.one_term g d p q
  have e := h.one_term g.exchange d.symm q p
  have n := end_one (h.hits_rim g.last) (h.cap g.last) (h.two_large g d)
  have := h.size
  omega

/- The principal five cuts. Initially one side has the classes
   i, i-1, i+2 and W. Moving independent subsets of the first two
   classes to the other side gives an exact cost formula. -/
lemma Base.shift (h : Base F U) (s : X ⊆ S) (e : Sᶜ = T) (g : indep F X) :
    40 + 2 * mass F X S ≤ mass F S S + mass F T T + 2 * mass F X T := by
  have a := h.exchange s (empty_subset _) e g (by simp [indep])
  have b := total_degree F X S
  rw [e] at b
  simp only [mass,hits,inter_empty,card_empty,sum_empty,sum_const_zero] at a b ⊢
  omega

structure Dye (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (E W K : Finset (Fin 23)) : Prop extends Tri F U c E where
  sub : W ⊆ E
  part : E \ W = K
  freeW : indep F W
  freeK : indep F K
  omitK : ∀ i, mass F (thick F c E i) K = 0

lemma Tri.leaf_eq (h : Tri F U c E) : leaves F U = E := by
  have a := h.six
  rw [h.outside,h.card] at a
  have p : onceOn F U = ∅ := card_eq_zero.mp (by omega)
  rw [leaves,p,h.outside,empty_union]

lemma Dye.side (h : Dye F U c E W K) (i : Fin 5) :
    (sideOne F c (i+2) W)ᶜ = twoOf (twins F c) (i+2) ∪ K := by
  have e := h.complement (i+2) (S := W) (by rw [h.leaf_eq]; exact h.sub)
  rwa [sideTwo,h.leaf_eq,h.part] at e

lemma Dye.dis1 (h : Dye F U c E W K) (j : Fin 5) :
    Disjoint (threeOf (twins F c) j) W :=
  h.apartSets (h.lightPart j) (by rw [h.leaf_eq]; exact h.sub)

lemma Dye.dis2 (h : Dye F U c E W K) (j : Fin 5) :
    Disjoint (twoOf (twins F c) j) K :=
  h.apartSets (h.darkPart j) (by rw [h.leaf_eq,← h.part]; exact sdiff_subset)

lemma Rim.threeCols (h : Rim F U c) (i : Fin 5) (S : Finset (Fin 23)) :
    mass F (threeOf (twins F c) (i+2)) S =
      mass F (twins F c (i+2)) S + (mass F (twins F c (i-1)) S + mass F (twins F c i) S) := by
  obtain ⟨_,b,d,_,_,_,_,l,_⟩ := apart5 i
  simp only [threeOf,turn i]
  rw [mass_join F (disjoint_union_right.mpr ⟨h.dd l,h.dd b.symm⟩),mass_join F (h.dd d.symm)]

lemma Rim.twoCols (h : Rim F U c) (i : Fin 5) (S : Finset (Fin 23)) :
    mass F (twoOf (twins F c) (i+2)) S =
      mass F (twins F c (i+1)) S + mass F (twins F c (i-2)) S := by
  obtain ⟨_,_,_,_,_,_,k,_⟩ := apart5 i
  simp only [twoOf,turn i]
  rw [mass_join F (h.dd k)]

lemma Dye.shift (h : Dye F U c E W K) (i : Fin 5)
    (s : X ⊆ twins F c i) (t : Y ⊆ twins F c (i-1))
    (f : indep F (X ∪ Y)) (q : mass F X K = 0) (r : mass F Y K = 0) :
    20 + mass F X (twins F c (i-1)) + mass F Y (twins F c i) + mass F X W + mass F Y W ≤
      mass F (twins F c (i-1)) (twins F c i) +
      mass F (twins F c (i+2)) W + mass F (twins F c (i-1)) W + mass F (twins F c i) W +
      mass F (twins F c (i+1)) K + mass F (twins F c (i-2)) K +
      mass F X (twins F c (i+1)) + mass F Y (twins F c (i-2)) := by
  obtain ⟨a,b,d,e,n,g,k,l,m,o⟩ := apart5 i
  have u : X ∪ Y ⊆ sideOne F c (i+2) W := by
    simp only [sideOne,threeOf,turn i]
    exact (union_subset (s.trans subset_union_right) (t.trans subset_union_left)).trans
      (subset_union_right.trans subset_union_left)
  have p := h.toBase.shift u (h.side i) f
  rw [sideOne,edge_split F (h.dis1 _),edge_split F (h.dis2 _),h.darkMass,h.brightMass,
    mass_zero F h.freeW,mass_zero F h.freeK,h.threeCols,h.twoCols,
    mass_join' F _ (h.dis1 _),mass_join' F _ (h.dis2 _),
    sym_mass F _ (threeOf _ _),h.threeCols,sym_mass F _ (twoOf _ _),h.twoCols] at p
  have v := (h.dd d).mono s t
  simp only [turn i,sym_mass F (twins F c _) (X ∪ Y),mass_join F v,q,r] at p
  have x0 := h.vanishing s (Subset.refl (twins F c i)) d a
  have y0 := h.vanishing t (Subset.refl (twins F c (i-1))) (by simp only [turn i]; exact o)
    (by simp only [turn i]; exact d.symm)
  have x1 := h.vanishing s (Subset.refl (twins F c (i+2))) l n.symm
  have y1 := h.vanishing t (Subset.refl (twins F c (i+2))) (by simp only [turn i]; exact m)
    (by simp only [turn i]; exact b.symm)
  have x2 := h.vanishing s (Subset.refl (twins F c (i-2))) o.symm k.symm
  have y2 := h.vanishing t (Subset.refl (twins F c (i+1))) (by simp only [turn i]; exact k)
    (by simp only [turn i]; exact a.symm)
  omega

abbrev lightMass (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (E W : Finset (Fin 23)) (i : Fin 5) := mass F (thin F c E i) W

abbrev colMass (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (W : Finset (Fin 23)) (i : Fin 5) := mass F (twins F c i) W

def coreCost (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (E : Finset (Fin 23)) (i : Fin 5) :=
  mass F (thin F c E i) (thin F c E (i-1)) +
  mass F (thick F c E i) (twins F c (i+1)) +
  mass F (thick F c E (i-1)) (twins F c (i-2))

lemma Tri.cross_cost (h : Tri F U c E) (i : Fin 5) :
    mass F (thin F c E i) (thin F c E (i-1)) +
      mass F (thick F c E i) (twins F c (i-1)) + mass F (thick F c E (i-1)) (twins F c i) =
      mass F (twins F c (i-1)) (twins F c i) := by
  have a := msplit F (twins F c (i-1)) (thick_sub F c E i)
  have b := msplit' F (thin F c E i) (thick_sub F c E (i-1))
  have g := msplit F (thick F c E (i-1)) (thick_sub F c E i)
  rw [h.no_big,sym_mass F (twins F c i) (thick F c E (i-1))] at g
  rw [sym_mass F (twins F c (i-1)) (twins F c i)]
  unfold thin at *
  omega

lemma Tri.cost_sum (h : Tri F U c E) :
    (∑ i, coreCost F c E i) + lostPairs F c = 80 := by
  have a := sum_congr (s₁ := (univ : Finset (Fin 5))) rfl (fun i _ => h.cross_cost i)
  have b := sum_congr (s₁ := (univ : Finset (Fin 5))) rfl
    (fun i _ => fill F (twins F c (i-1)) (twins F c i))
  have t := slide (fun i => mass F (thick F c E (i-1)) (twins F c i)) 1
  have g := slideBack (fun i => mass F (thick F c E i) (twins F c (i-1))) 1
  simp only [add_sub_cancel_right] at t
  simp only [(show ∀ i : Fin 5, i-1-1 = i-2 by decide)] at g
  simp only [h.four,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at a b
  simp only [coreCost,lostPairs,sum_add_distrib]
  omega

lemma Dye.principal (h : Dye F U c E W K) (i : Fin 5) :
    20 ≤ coreCost F c E i + lightMass F c E W i + lightMass F c E W (i-1) +
      colMass F c W (i+2) + colMass F c K (i+1) + colMass F c K (i-2) := by
  have s := thick_sub F c E i
  have t := thick_sub F c E (i-1)
  have f : indep F (thick F c E i ∪ thick F c E (i-1)) := by
    refine join_free (free_part (h.dfree _ _) s) (free_part (h.dfree _ _) t) ?_
    intro x hx y hy d
    have := h.subMissing d E
    have g := missing_sum F x E
    rw [h.card] at g
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  have a := h.shift i s t f (h.omitK _) (h.omitK _)
  have b := h.cross_cost i
  have d := msplit F W s
  have e := msplit F W t
  unfold coreCost lightMass colMass
  unfold thin at *
  omega

lemma Dye.aggregate (h : Dye F U c E W K) :
    100 + lostPairs F c ≤ 80 + 2 * total5 (lightMass F c E W) + burden F c W + 2 * burden F c K := by
  have b := sum_le_sum (s := (univ : Finset (Fin 5))) (fun i _ => h.principal i)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib,
    slideBack (lightMass F c E W) 1,slide (colMass F c W) 2,
    slide (colMass F c K) 1,slideBack (colMass F c K) 2] at b
  have e := h.cost_sum
  change _ ≤ 80 + 2 * (∑ i, lightMass F c E W i) + (∑ i, colMass F c W i) +
    2 * (∑ i, colMass F c K i)
  omega

/- The exceptional path. Bound the unavoidable extra collisions
   from below without enumerating the counts of the single masks. -/
def due (d : Fin 5 → ℕ) (i : Fin 5) := 2 - adjSum d i
def baseDue (d : Fin 5 → ℕ) := ∑ i, (d i - 1) * due d i
def charged (d : Fin 5 → ℕ) (i : Fin 5) := 0 < d (i-1) ∧ 0 < d (i+1)
instance (d : Fin 5 → ℕ) (i : Fin 5) : Decidable (charged d i) :=
  inferInstanceAs (Decidable (0 < d (i-1) ∧ 0 < d (i+1)))
def toll (d s : Fin 5 → ℕ) (i : Fin 5) := if charged d i then s i else 0
def surcharge (d : Fin 5 → ℕ) (i : Fin 5) :=
  if charged d (i-1) ∧ charged d (i+1) then due d i else 0
def fullDue (d : Fin 5 → ℕ) := if testAll (fun i => decide (charged d i)) then 1 else 0

def testTwo (d : Fin 5 → ℕ) : Bool :=
  let v := 5 + prod5 d + baseDue d
  decide (2 * total5 d < v + fullDue d) ||
    !testAll (fun i => decide (v + surcharge d i ≤ 2 * total5 d))

set_option maxHeartbeats 3200000 in
lemma allTwo : across (fun _ => 3) testTwo = true := by decide +kernel

lemma estimate_two {d s : Fin 5 → ℕ} (a : ∀ i, due d i ≤ adjSum s i) :
    baseDue d + total5 (toll d s) ≤ extra d s := by
  let u := fun i => d i - 1
  have b : baseDue d ≤ mixed u s := by
    rw [mixed_comm]
    unfold baseDue mixed
    apply sum_le_sum
    intro i _
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (a i)
  have f : mixed u s + total5 (toll d s) = extra d s := by
    unfold extra mixed total5
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [u,adjSum,toll]
    split <;> rename_i c <;> unfold charged at c
    · rw [← Nat.succ_mul]
      congr 1
      omega
    rw [add_zero]
    congr 1
    omega
  omega

lemma end_two {d s : Fin 5 → ℕ} (a : ∀ i, due d i ≤ adjSum s i)
    (b : ∀ i, d i ≤ 3) (q : 1 ≤ total5 s) :
    2 * total5 d < 5 + prod5 d + extra d s := by
  have f := estimate_two a
  have t := across_ok allTwo b
  simp only [testTwo,Bool.or_eq_true,decide_eq_true_eq] at t
  rcases t with p|p
  · have g : fullDue d ≤ total5 (toll d s) := by
      unfold fullDue
      split
      · rename_i r
        have j : toll d s = s := by
          funext i
          exact if_pos (of_decide_eq_true (testAll_ok r i))
        rwa [j]
      exact Nat.zero_le _
    omega
  by_contra! h
  have k : testAll (fun i => decide (5 + prod5 d + baseDue d + surcharge d i ≤ 2 * total5 d)) = true := by
    apply all_ok
    intro i
    apply decide_eq_true
    have j : surcharge d i ≤ total5 (toll d s) := by
      unfold surcharge
      split
      · rename_i r
        have g := a i
        rw [total5,ring5 _ i]
        have v : toll d s (i-1) = s (i-1) := if_pos r.1
        have w : toll d s (i+1) = s (i+1) := if_pos r.2
        rw [v,w]
        unfold adjSum at g
        omega
      exact Nat.zero_le _
    omega
  simp only [k,Bool.not_true,Bool.false_eq_true] at p

omit [DecidableRel F.Adj] in
lemma pair_free (n : ¬ F.Adj x y) : indep F {x,y} := by
  intro u hu v hv e
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact e.ne rfl
  · exact n e
  · exact n e.symm
  exact e.ne rfl

abbrev avoidPair (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (x y : Fin 23)
    (A : Finset (Fin 23)) := A.filter fun w => ¬ F.Adj x w ∧ ¬ F.Adj y w

lemma Tri.avoid_le (h : Tri F U c E) (g : Corners E x y z) (q : F.Adj y z) (i : Fin 5) :
    4 ≤ (avoidPair F x y (twins F c i)).card + letters F c x i + lightAt F c E y i := by
  let A := twins F c i
  have b : A ⊆ (avoidPair F x y A ∪ traceOn F x A) ∪ traceOn F y (thin F c E i) := by
    intro w hw
    by_cases v : F.Adj x w
    · exact mem_union_left _ (mem_union_right _ (mem_trace.mpr ⟨v,hw⟩))
    by_cases r : F.Adj y w
    · exact mem_union_right _ (mem_trace.mpr ⟨r,mem_sdiff.mpr ⟨hw,fun p =>
        v (h.big_last g.cycle q p).symm⟩⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw,v,r⟩))
  exact le_trans (h.four i).ge ((card_le_card b).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))

lemma Tri.avoid_width (h : Tri F U c E) (g : Corners E x y z) (n : ¬ F.Adj x y) (i : Fin 5) :
    (avoidPair F x y (twins F c (i-1))).card + (avoidPair F x y (twins F c (i+1))).card + 2 ≤ 8 := by
  let A := avoidPair F x y (twins F c (i-1))
  let B := avoidPair F x y (twins F c (i+1))
  have a : A ⊆ twins F c (i-1) := filter_subset _ _
  have b : B ⊆ twins F c (i+1) := filter_subset _ _
  have d : Disjoint A B := (h.dd ((show ∀ i : Fin 5, i-1 ≠ i+1 by decide) i)).mono a b
  have u : A ∪ B ⊆ F.neighborFinset (c i) := by
    rw [h.neighbors]
    exact (union_subset_union a b).trans subset_union_left
  have e : Disjoint (A ∪ B) {x,y} := by
    have t : ({x,y} : Finset (Fin 23)) ⊆ E := insert_subset g.first (singleton_subset_iff.mpr g.second)
    exact disjoint_union_left.mpr ⟨(h.err _).mono a t,(h.err _).mono b t⟩
  have r : indep F ((A ∪ B) ∪ {x,y}) := by
    refine join_free (free_part (independent_neighbors F h.tf (c i)) u) (pair_free n) ?_
    intro v hv w hw f
    have l : ¬ F.Adj x v ∧ ¬ F.Adj y v := (mem_union.mp hv).elim
      (fun p => (mem_filter.mp p).2) (fun p => (mem_filter.mp p).2)
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact l.1 f.symm
    exact l.2 f.symm
  have t := h.width _ r
  rwa [card_union_of_disjoint e,card_union_of_disjoint d,card_pair g.xy] at t

lemma Tri.due_le (h : Tri F U c E) (g : Corners E x y z) (n : ¬ F.Adj x y) (q : F.Adj y z)
    (i : Fin 5) : due (bulk F c E) i ≤ adjSum (lightAt F c E x + lightAt F c E y) i := by
  have a := h.avoid_le g q (i-1)
  have b := h.avoid_le g q (i+1)
  have w := h.avoid_width g n i
  have s := partsAt F c E x (i-1)
  have t := partsAt F c E x (i+1)
  rw [h.large_last g.cycle q] at s t
  simp only [due,adjSum,Pi.add_apply]
  omega

lemma Tri.path_zero (h : Tri F U c E) (g : Corners E x y z) (p : F.Adj x z) (q : F.Adj y z) :
    largeAt F c E z = fun _ => 0 := by
  funext i
  exact (zero_iff _ _ _).mpr fun w hw => common_free h.tf p (h.big_last g.cycle q hw).symm

lemma Tri.path_dye (h : Tri F U c E) (g : Corners E x y z) (n : ¬ F.Adj x y)
    (p : F.Adj x z) (q : F.Adj y z) : Dye F U c E {x,y} {z} := by
  have b : ({x,y} : Finset (Fin 23)) ⊆ E := insert_subset g.first (singleton_subset_iff.mpr g.second)
  refine ⟨h,b,?_,pair_free n,?_,?_⟩
  · rw [g.set]
    ext w
    simp only [mem_sdiff,mem_insert,mem_singleton]
    have := g.xz
    have := g.yz
    grind
  · intro u hu v hv e
    rw [mem_singleton] at hu hv
    exact e.ne (hu.trans hv.symm)
  intro i
  rw [sym_mass,mass,sum_singleton]
  exact congrFun (h.path_zero g p q) i

lemma Tri.path_light (h : Tri F U c E) (g : Corners E x y z) (n : ¬ F.Adj x y)
    (p : F.Adj x z) (q : F.Adj y z) (f : mass F E E = 4) :
    1 ≤ total5 (lightAt F c E x + lightAt F c E y) := by
  have a := (h.path_dye g n p q).aggregate
  have r : lightMass F c E {x,y} = lightAt F c E x + lightAt F c E y := by
    funext i
    rw [lightMass,sym_mass,mass,sum_insert (by simp [g.xy]),sum_singleton]
    rfl
  rw [r,sum_letters,sum_letters,sum_insert (by simp [g.xy]),sum_singleton,sum_singleton] at a
  have m := h.account
  rw [sum_letters,g.sum,f] at m
  have t := h.degree z
  have l : hits F z E = 2 := by
    rw [g.hit F,if_pos p.symm,if_pos q.symm,if_neg (fun e => e.ne rfl)]
  have := h.maxEdges
  have := h.top z
  omega

lemma extra_add (w u v : Fin 5 → ℕ) :
    extra w (u+v) = extra w u + extra w v := by
  simp only [extra,Pi.add_apply,mul_add,sum_add_distrib]

lemma Tri.path (h : Tri F U c E) (g : Corners E x y z) (n : ¬ F.Adj x y)
    (p : F.Adj x z) (q : F.Adj y z) : False := by
  have f : mass F E E = 4 := by
    have e : ∀ a, ¬ F.Adj a a := fun _ t => t.ne rfl
    have v : ¬ F.Adj y x := fun t => n t.symm
    rw [mass,g.sum]
    simp only [g.hit,e,if_false,if_neg n,if_neg v,if_pos p,if_pos q,if_pos p.symm,if_pos q.symm]
    decide
  have t := h.path_light g n p q f
  have m := h.account
  rw [f,sum_letters,g.sum] at m
  have a := h.all_pairs
  have e : prod5 (fun _ => 0) = 0 := by simp [prod5]
  rw [g.sum,g.sum,h.large_last g.cycle q,h.large_last g.exchange.cycle p,h.path_zero g p q,e] at a
  have u : bulk F c E + lightAt F c E x = letters F c x := by
    rw [← h.large_last g.cycle q]; exact funext (partsAt _ _ _ _)
  have v : bulk F c E + lightAt F c E y = letters F c y := by
    rw [← h.large_last g.exchange.cycle p]; exact funext (partsAt _ _ _ _)
  have := h.size
  have z0 := beta_bound _ (h.hits_rim g.last)
  by_cases b : ∃ i, 0 < bulk F c E i
  · have l := extra_bound (w := bulk F c E) (t := lightAt F c E x)
      (by rw [u]; exact h.hits_rim g.first) b
    have r := extra_bound (w := bulk F c E) (t := lightAt F c E y)
      (by rw [v]; exact h.hits_rim g.second) b
    have d := end_two (h.due_le g n q) h.bulk_le t
    rw [extra_add] at d
    rw [u] at l
    rw [v] at r
    rw [← u,← v,total_add,total_add] at m
    omega
  have d : bulk F c E = fun _ => 0 := by
    funext i
    exact Nat.eq_zero_of_le_zero (not_lt.mp fun y => b ⟨i,y⟩)
  rw [d,e] at a
  have := beta_bound _ (h.hits_rim g.first)
  have := beta_bound _ (h.hits_rim g.second)
  omega

/- The three exceptional vertices are independent. Work with
   b = number of large masks, r = excess of their total size over
   twice b, t = sum of the sizes of the small masks. -/
structure Bare (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (E : Finset (Fin 23)) : Prop extends Tri F U c E where
  free : indep F E

abbrev excess (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (E : Finset (Fin 23)) (i : Fin 5) := mass F (thick F c E i) E - 2 * bulk F c E i

def spare (b r : Fin 5 → ℕ) := 2 * total5 b + total5 r - (8 + prod5 b)

lemma Bare.colors (h : Bare F U c E) : Dye F U c E E ∅ :=
  ⟨h.toTri,Subset.refl _,by simp,h.free,by simp [indep],by simp [mass,hits]⟩

lemma Tri.large_mass (_h : Tri F U c E) (i : Fin 5) :
    mass F (thick F c E i) E = 2 * bulk F c E i + excess F c E i := by
  have a : (thick F c E i).card * 2 ≤ mass F (thick F c E i) E :=
    floor_sum fun _ p => (mem_filter.mp p).2
  rw [mul_comm] at a
  exact (Nat.add_sub_of_le a).symm

lemma Tri.excess_le (h : Tri F U c E) (i : Fin 5) : excess F c E i ≤ bulk F c E i := by
  have g := mass_le F (thick F c E i) E
  rw [h.card,h.large_mass] at g
  change _ ≤ bulk F c E i * 3 at g
  omega

lemma Tri.thin_size (h : Tri F U c E) (i : Fin 5) :
    (thin F c E i).card + bulk F c E i = 4 :=
  (card_split (thick_sub _ _ _ _)).trans (h.four i)

lemma Tri.light_le (h : Tri F U c E) (i : Fin 5) :
    lightMass F c E E i ≤ 3 - bulk F c E i := by
  have a : c i ∈ thin F c E i := by
    refine mem_sdiff.mpr ⟨h.anchor i,fun p => ?_⟩
    have := (mem_filter.mp p).2
    rw [h.blank] at this
    omega
  have q : mass F ((thin F c E i).erase (c i)) E ≤ ((thin F c E i).erase (c i)).card * 1 :=
    cap_sum fun _ p => thin_spec (mem_erase.mp p).2
  rw [card_erase_of_mem a,mul_one] at q
  have := h.thin_size i
  rw [lightMass,mass,← add_sum_erase _ _ a,h.blank,zero_add]
  unfold mass at q
  omega

lemma Tri.col (h : Tri F U c E) (i : Fin 5) :
    colMass F c E i = 2 * bulk F c E i + excess F c E i + lightMass F c E E i := by
  have a := msplit F E (thick_sub F c E i)
  rw [h.large_mass,add_comm] at a
  exact a.symm

lemma Tri.volume (h : Tri F U c E) :
    burden F c E = 2 * total5 (bulk F c E) + total5 (excess F c E) +
      total5 (lightMass F c E E) := by
  change (∑ i, colMass F c E i) = _
  simp only [h.col,total5,sum_add_distrib,← mul_sum]

lemma large_sum (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (E : Finset (Fin 23)) (i : Fin 5) : (∑ z ∈ E, largeAt F c E z i) = mass F (thick F c E i) E :=
  sym_mass F E _

lemma light_sum (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (E : Finset (Fin 23)) (i : Fin 5) : (∑ z ∈ E, lightAt F c E z i) = lightMass F c E E i :=
  sym_mass F E _

lemma Tri.excess_edge (h : Tri F U c E) (hz : z ∈ E) (i : Fin 5) :
    excess F c E i ≤ largeAt F c E z i := by
  have v : (∑ x ∈ E.erase z, largeAt F c E x i) ≤ (E.erase z).card * bulk F c E i :=
    cap_sum fun _ _ => hits_le _ _ _
  rw [card_erase_of_mem hz,h.card] at v
  have a := large_sum F c E i
  rw [← add_sum_erase _ _ hz,h.large_mass] at a
  omega

lemma Bare.budget_cycle (h : Bare F U c E) :
    8 + lostPairs F c ≤ burden F c E ∧
    20 + lostPairs F c ≤ burden F c E + 2 * total5 (lightMass F c E E) := by
  have a := h.account
  rw [mass_zero F h.free] at a
  have b := h.colors.aggregate
  have n : burden F c ∅ = 0 := by simp [burden,mass,hits]
  rw [n] at b
  have := h.size
  omega

def fines (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23)
    (E : Finset (Fin 23)) := ∑ z ∈ E, extra (largeAt F c E z) (lightAt F c E z)

lemma Bare.collisions (h : Bare F U c E) :
    prod5 (bulk F c E) + total5 (lightMass F c E E) + fines F c E ≤ lostPairs F c := by
  have t : ∀ z ∈ E, prod5 (largeAt F c E z) + total5 (lightAt F c E z) +
      extra (largeAt F c E z) (lightAt F c E z) ≤ prod5 (letters F c z) := by
    intro z hz
    have e : largeAt F c E z + lightAt F c E z = letters F c z := funext (partsAt _ _ _ _)
    rw [← e]
    apply extra_bound _ (h.independent_pos h.free hz)
    rw [e]
    exact h.hits_rim hz
  have a := sum_le_sum (s := E) t
  have b : (∑ z ∈ E, total5 (lightAt F c E z)) = total5 (lightMass F c E E) := by
    unfold total5
    rw [sum_comm]
    simp only [light_sum]
  rw [sum_add_distrib,sum_add_distrib,b] at a
  have := h.all_pairs
  unfold fines
  omega

lemma Bare.at_least_three (h : Bare F U c E) : 3 ≤ prod5 (bulk F c E) := by
  have a : ∀ z ∈ E, total5 (letters F c z) ≤ prod5 (letters F c z) + 1 :=
    fun _ e => beta_bound _ (h.hits_rim e)
  have b : ∀ z ∈ E, prod5 (largeAt F c E z) ≤ prod5 (bulk F c E) := by
    intro z _
    exact sum_le_sum fun i _ => Nat.mul_le_mul (hits_le _ _ _) (hits_le _ _ _)
  have v := sum_le_sum a
  rw [sum_add_distrib,sum_const,h.card,smul_eq_mul,← sum_letters] at v
  have t := cap_sum b
  rw [h.card] at t
  have := h.budget_cycle.1
  have := h.all_pairs
  omega

lemma Bare.bands (h : Bare F U c E) :
    8 + prod5 (bulk F c E) ≤ 2 * total5 (bulk F c E) + total5 (excess F c E) ∧
    2 * total5 (bulk F c E) + total5 (excess F c E) + prod5 (bulk F c E) ≤ 28 ∧
    fines F c E ≤ spare (bulk F c E) (excess F c E) := by
  obtain ⟨a,b⟩ := h.budget_cycle
  have := h.collisions
  have := h.burden_le
  have := h.volume
  unfold spare
  omega

lemma Bare.fine (h : Bare F U c E) (hz : z ∈ E) (i : Fin 5) :
    (adjSum (largeAt F c E z) i - 1) * lightAt F c E z i ≤ spare (bulk F c E) (excess F c E) := by
  have a : extra (largeAt F c E z) (lightAt F c E z) ≤ fines F c E :=
    term_le_sum (f := fun z => extra (largeAt F c E z) (lightAt F c E z)) hz
  refine le_trans ?_ (a.trans h.bands.2.2)
  exact single_le_sum (f := fun i =>
    (adjSum (largeAt F c E z) i - 1) * lightAt F c E z i)
    (fun _ _ => Nat.zero_le _) (mem_univ i)

/- If a letter is absent from all large masks at i, then every
   other letter in E occurs on the entire large class at i. -/
lemma Tri.full_other (h : Tri F U c E) (hz : z ∈ E) (hw : w ∈ E) (n : z ≠ w)
    (a : largeAt F c E z i = 0) : largeAt F c E w i = bulk F c E i := by
  obtain ⟨x,g⟩ := h.third hz hw n
  have t := large_sum F c E i
  rw [g.sum,a,h.large_mass] at t
  have r : largeAt F c E w i ≤ bulk F c E i := hits_le _ _ _
  have s : largeAt F c E x i ≤ bulk F c E i := hits_le _ _ _
  omega

lemma Bare.absent (h : Bare F U c E) (hz : z ∈ E) (a : largeAt F c E z i = 0)
    (s : spare (bulk F c E) (excess F c E) + 2 ≤ bulk F c E i)
    (hx : x ∈ thick F c E i) (e : j = i-1 ∨ j = i+1) :
    missing F x (twins F c j) ≤ bulk F c E j := by
  rw [← missing_card]
  apply card_le_card
  intro y hy
  obtain ⟨p,q⟩ := mem_sdiff.mp hy
  by_contra v
  obtain ⟨w,t,b,d⟩ := h.lost (mem_filter.mp hx).1 p e (fun f => q (mem_trace.mpr ⟨f,p⟩))
  have n : z ≠ w := fun f => (zero_iff _ _ _).mp a _ hx (f.symm ▸ b.symm)
  have u := h.full_other hz t n a
  have l : 1 ≤ lightAt F c E w j :=
    force_positive F (mem_sdiff.mpr ⟨p,v⟩) d.symm
  have f := h.fine t j
  have g := Nat.mul_le_mul_left (adjSum (largeAt F c E w) j - 1) l
  rw [mul_one] at g
  have r := g.trans f
  rcases e with rfl|rfl <;> simp only [adjSum,turn i] at r <;> omega

def guaranteed (b r : Fin 5 → ℕ) (i : Fin 5) :=
  max (r i) (if spare b r + 2 ≤ b i ∧ adjSum b i ≤ 1 then 1 else 0)

lemma Bare.minimum (h : Bare F U c E) (hz : z ∈ E) (i : Fin 5) :
    guaranteed (bulk F c E) (excess F c E) i ≤ largeAt F c E z i := by
  refine max_le (h.excess_edge hz i) ?_
  split
  · rename_i e
    by_contra! p
    have a : largeAt F c E z i = 0 := by omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (thick F c E i).card by
      change 0 < bulk F c E i; omega)
    have l := h.absent hz a e.1 hx (j := i-1) (Or.inl rfl)
    have r := h.absent hz a e.1 hx (j := i+1) (Or.inr rfl)
    have f := h.limit (mem_filter.mp hx).1
    have g := (mem_filter.mp hx).2
    have t := e.2
    unfold adjSum at t
    omega
  exact Nat.zero_le _

lemma Bare.toll (h : Bare F U c E) :
    extra (guaranteed (bulk F c E) (excess F c E)) (lightMass F c E E) ≤
      spare (bulk F c E) (excess F c E) := by
  refine le_trans ?_ h.bands.2.2
  unfold fines extra
  rw [sum_comm (s := E)]
  apply sum_le_sum
  intro i _
  rw [← light_sum F c E i,mul_sum]
  apply sum_le_sum
  intro z hz
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right
    (Nat.add_le_add (h.minimum hz (i-1)) (h.minimum hz (i+1))) _)

lemma Bare.cross (h : Bare F U c E) (e : j = i-1 ∨ j = i+1) :
    mass F (thick F c E i) (twins F c j) + bulk F c E i * bulk F c E j +
      guaranteed (bulk F c E) (excess F c E) i * lightMass F c E E j ≤ 4 * bulk F c E i := by
  have t : i = j-1 ∨ i = j+1 := by
    rcases e with rfl|rfl <;> simp only [turn i] <;> tauto
  have l := h.thin_pairs (thick_sub F c E i) t
  rw [mirror] at l
  have a : guaranteed (bulk F c E) (excess F c E) i * lightMass F c E E j ≤
      holes F (thick F c E i) (thin F c E j) := by
    rw [← light_sum,mul_sum,← l]
    refine sum_le_sum fun z p => ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (h.minimum p _)
  have f := fill F (thick F c E i) (thin F c E j)
  have g := msplit' F (thick F c E i) (thick_sub F c E j)
  rw [h.no_big,add_zero] at g
  have b := congrArg (fun n => bulk F c E i * n) (h.thin_size j)
  simp only [mul_add,mul_comm _ (4 : ℕ)] at b
  change _ = bulk F c E i * (thin F c E j).card at f
  change mass F _ (thin F c E j) = _ at g
  omega

lemma Tri.small_product (h : Tri F U c E) (i j : Fin 5) :
    mass F (thin F c E i) (thin F c E j) + 4 * bulk F c E i + 4 * bulk F c E j ≤
      16 + bulk F c E i * bulk F c E j := by
  have a := h.thin_size i
  have b := h.thin_size j
  have d := mass_le F (thin F c E i) (thin F c E j)
  nlinarith

def leftBase (b : Fin 5 → ℕ) (i : Fin 5) := 4 + b i * b (i+1) + b (i-1) * b (i-2)
def rightBase (b r : Fin 5 → ℕ) (i : Fin 5) := 2 * b (i+2) + r (i+2) + b i * b (i-1)

def firstCut (b r t : Fin 5 → ℕ) (i : Fin 5) :=
  leftBase b i + guaranteed b r i * t (i+1) + guaranteed b r (i-1) * t (i-2) ≤
    rightBase b r i + t i + t (i-1) + t (i+2)

def secondCut (b r t : Fin 5 → ℕ) (i : Fin 5) :=
  4 + b i * b (i+1) + guaranteed b r i * t (i+1) + guaranteed b r (i+1) * t i ≤
    2 * b (i-1) + r (i-1) + t (i-1) + (2 * b (i+2) + r (i+2) + t (i+2))

lemma Bare.first_ok (h : Bare F U c E) (i : Fin 5) :
    firstCut (bulk F c E) (excess F c E) (lightMass F c E E) i := by
  have a := h.colors.principal i
  have g : ∀ j, colMass F c ∅ j = 0 := by simp [colMass,mass,hits]
  rw [g,g,h.col,coreCost] at a
  have b := h.small_product i (i-1)
  have p := h.cross (i := i) (j := i+1) (Or.inr rfl)
  have q := h.cross (i := i-1) (j := i-2) (Or.inl (by simp only [turn i]))
  unfold firstCut leftBase rightBase
  omega

lemma Bare.full_cost (h : Bare F U c E) (i : Fin 5) :
    20 ≤ mass F (twins F c i) (twins F c (i+1)) + colMass F c E (i-1) + colMass F c E (i+2) := by
  have a := h.colors.shift i (Subset.refl _) (empty_subset _)
    (by rw [union_empty]; exact h.dfree _ _) (by simp [mass,hits]) (by simp [mass])
  rw [sym_mass F (twins F c i) (twins F c (i-1))] at a
  simp only [mass,hits,inter_empty,card_empty,sum_empty,sum_const_zero,colMass] at a ⊢
  omega

lemma Bare.second_ok (h : Bare F U c E) (i : Fin 5) :
    secondCut (bulk F c E) (excess F c E) (lightMass F c E E) i := by
  have a := h.full_cost i
  rw [h.col,h.col] at a
  have b := h.small_product (i+1) i
  have p := h.cross (i := i) (j := i+1) (Or.inr rfl)
  have q := h.cross (i := i+1) (j := i) (Or.inl (by simp only [turn i]))
  have d := h.cross_cost (i+1)
  simp only [turn i] at d
  rw [mul_comm (bulk F c E (i+1))] at b q
  unfold secondCut
  omega

/- Eliminate t between the five individual cut inequalities and
   the five inequalities obtained by adding consecutive cuts. -/
def allowZero (w a : ℕ) := if w = 0 then a else 0
def maxLight (b : Fin 5 → ℕ) (i : Fin 5) := 3 - b i
def ceilingCut (b r : Fin 5 → ℕ) (i : Fin 5) :=
  rightBase b r i + maxLight b i + maxLight b (i-1) + maxLight b (i+2)
def slackCut (b r : Fin 5 → ℕ) (i : Fin 5) := ceilingCut b r i - leftBase b i

def payment (b r : Fin 5 → ℕ) (i : Fin 5) :=
  let k := guaranteed b r
  let a := maxLight b
  rightBase b r i + rightBase b r (i+1) +
    allowZero (k i) (a (i-1) + a (i+1)) +
    allowZero (k (i-1)) (a (i-2)) + allowZero (k (i+1)) (a (i+2))

def floorLight (b r : Fin 5 → ℕ) (i : Fin 5) :=
  (leftBase b i + leftBase b (i+1) + 1 - payment b r i) / 2

def roofLight (b r : Fin 5 → ℕ) (i : Fin 5) :=
  let a := maxLight b i
  let k := guaranteed b r
  min (min a (if 0 < k (i-1) then slackCut b r (i-1) else a))
    (min (if 0 < k (i+1) then slackCut b r (i+2) else a)
      (if 2 ≤ adjSum k i then spare b r else a))

lemma positive_fee {w : ℕ} (a : 0 < w) (t : ℕ) : t ≤ w * t := by
  simpa only [one_mul] using Nat.mul_le_mul_right t (show 1 ≤ w from a)

lemma paid {a t : ℕ} (k : ℕ) (s : t ≤ a) : t ≤ allowZero k a + k * t := by
  rw [allowZero]
  split
  · omega
  rename_i e
  exact le_add_left (positive_fee (Nat.pos_of_ne_zero e) t)

lemma lower_light {b r t : Fin 5 → ℕ} (u : ∀ i, t i ≤ maxLight b i)
    (a : ∀ i, firstCut b r t i) (i : Fin 5) : floorLight b r i ≤ t i := by
  have v := a i
  have w := a (i+1)
  have f := paid (guaranteed b r i) (Nat.add_le_add (u (i-1)) (u (i+1)))
  rw [mul_add] at f
  have g := paid (guaranteed b r (i-1)) (u (i-2))
  have p := paid (guaranteed b r (i+1)) (u (i+2))
  simp only [firstCut,turn i] at v w
  simp only [floorLight,payment]
  omega

lemma slack_light {b r t : Fin 5 → ℕ} (u : ∀ i, t i ≤ maxLight b i)
    (a : ∀ i, firstCut b r t i) (i : Fin 5) :
    leftBase b i + guaranteed b r i * t (i+1) + guaranteed b r (i-1) * t (i-2) ≤
      ceilingCut b r i := by
  exact (a i).trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (u _) _) (u _)) (u _))

lemma upper_light {b r t : Fin 5 → ℕ} (u : ∀ i, t i ≤ maxLight b i)
    (a : ∀ i, firstCut b r t i) (e : extra (guaranteed b r) t ≤ spare b r)
    (i : Fin 5) : t i ≤ roofLight b r i := by
  simp only [roofLight,le_min_iff]
  refine ⟨⟨u i,?_⟩,?_,?_⟩
  · split
    · rename_i h
      have v := positive_fee h (t i)
      have w := slack_light u a (i-1)
      simp only [turn i] at w
      unfold slackCut
      omega
    exact u i
  · split
    · rename_i h
      have v := positive_fee h (t i)
      have w := slack_light u a (i+2)
      simp only [turn i] at w
      unfold slackCut
      omega
    exact u i
  split
  · rename_i h
    have d : 0 < adjSum (guaranteed b r) i - 1 := by omega
    refine le_trans (positive_fee d _) (le_trans ?_ e)
    exact single_le_sum (f := fun i => (adjSum (guaranteed b r) i - 1) * t i)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact u i

def residual (b r : Fin 5 → ℕ) (i : Fin 5) :=
  let lo := floorLight b r
  let hi := roofLight b r
  let k := guaranteed b r
  decide (4 + b i * b (i+1) + k i * lo (i+1) + k (i+1) * lo i ≤
    2 * b (i-1) + r (i-1) + hi (i-1) + (2 * b (i+2) + r (i+2) + hi (i+2)))

def passLight (b r : Fin 5 → ℕ) :=
  testAll (fun i => decide (floorLight b r i ≤ roofLight b r i)) &&
  decide (extra (guaranteed b r) (floorLight b r) ≤ spare b r) &&
  testAll (residual b r)

lemma light_ok {b r t : Fin 5 → ℕ} (u : ∀ i, t i ≤ maxLight b i)
    (a : ∀ i, firstCut b r t i) (e : extra (guaranteed b r) t ≤ spare b r)
    (w : ∀ i, secondCut b r t i) : passLight b r = true := by
  have f := lower_light u a
  have g := upper_light u a e
  rw [passLight,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨all_ok (fun i => decide_eq_true ((f i).trans (g i))),decide_eq_true ?_⟩,all_ok ?_⟩
  · exact le_trans (sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (f i))) e
  intro i
  apply decide_eq_true
  exact le_trans (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (f (i+1))))
    (Nat.mul_le_mul_left _ (f i))) ((w i).trans
      (Nat.add_le_add (Nat.add_le_add le_rfl (g (i-1))) (Nat.add_le_add le_rfl (g (i+2)))))

def ruleOut (b r : Fin 5 → ℕ) : Bool :=
  if 8 + prod5 b ≤ 2 * total5 b + total5 r ∧ 2 * total5 b + total5 r + prod5 b ≤ 28
  then !passLight b r else true

def checkBulk (b : Fin 5 → ℕ) : Bool :=
  if largest b = true ∧ 3 ≤ prod5 b ∧ prod5 b ≤ 10 ∧ 8 + prod5 b ≤ 3 * total5 b ∧
      testAll (fun i => decide (leftBase b i ≤ ceilingCut b b i)) = true
  then across b (ruleOut b) else true

set_option maxHeartbeats 8400000 in
lemma allBulk : across (fun _ => 3) checkBulk = true := by decide +kernel

lemma Bare.maximal (h : Bare F U c E) :
    ∃ k, Bare F U k E ∧ largest (bulk F k E) = true := by
  let L := univ.filter (fun k : Fin 5 → Fin 23 => Bare F U k E)
  have p : c ∈ L := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨k,s,t⟩ := exists_max_image L (fun k => rank5 (bulk F k E)) ⟨_,p⟩
  have a : Bare F U k E := (mem_filter.mp s).2
  refine ⟨k,a,all_ok (fun i => decide_eq_true ?_)⟩
  have b : ∀ i m, rank5 (bulk F k E ∘ orient i m) ≤ rank5 (bulk F k E) := by
    intro i m
    have d : Bare F U (k ∘ orient i m) E :=
      ⟨⟨a.renumber _ _,a.outside,a.card,a.maxEdges⟩,a.free⟩
    have v : bulk F k E ∘ orient i m = bulk F (k ∘ orient i m) E := by
      funext j
      simp only [bulk,thick,twin_rotate,Function.comp_apply]
    rw [v]
    exact t _ (mem_filter.mpr ⟨mem_univ _,d⟩)
  exact ⟨b _ _,b _ _⟩

lemma Bare.rejected (h : Bare F U c E) (p : largest (bulk F c E) = true) : False := by
  let b := bulk F c E
  let r := excess F c E
  let t := lightMass F c E E
  have u : ∀ i, t i ≤ maxLight b i := h.light_le
  have f : ∀ i, leftBase b i ≤ ceilingCut b b i := by
    intro i
    have a := slack_light (r := r) u h.first_ok i
    have d : ceilingCut b r i ≤ ceilingCut b b i := by
      unfold ceilingCut rightBase
      have l : r (i+2) ≤ b (i+2) := h.excess_le _
      omega
    exact le_trans (by omega) d
  have g : total5 r ≤ total5 b := sum_le_sum (fun i _ => h.excess_le i)
  have w : 8 + prod5 b ≤ 2 * total5 b + total5 r := h.bands.1
  have y : 2 * total5 b + total5 r + prod5 b ≤ 28 := h.bands.2.1
  have e : checkBulk b = true := across_ok allBulk h.bulk_le
  rw [checkBulk,if_pos ⟨p,h.at_least_three,by omega,by omega,
    all_ok (fun i => decide_eq_true (f i))⟩] at e
  have j : ruleOut b r = true := across_ok e h.excess_le
  have m : passLight b r = true := light_ok u h.first_ok h.toll h.second_ok
  rw [ruleOut,if_pos ⟨w,y⟩,m] at j
  contradiction

lemma solve : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro F inst U cyc Z W sq tf sat top cut cap size upper low cy best six rule pos
  have g : Base F U := ⟨tf,sat,top,cut,cap,size,low,cy,best,six,rule⟩
  obtain ⟨c,h⟩ := g.order
  by_cases b : (noneOn F U).card ≤ 2
  · exact h.small pos b
  have a : (noneOn F U).card = 3 := by have := h.six; omega
  have d : Tri F U c (noneOn F U) := ⟨h,rfl,a,upper⟩
  rcases d.modes with r|⟨x,y,z,m,p,q,t⟩|⟨x,y,z,m,p,q,t⟩
  · obtain ⟨k,v,f⟩ := Bare.maximal ⟨d,r⟩
    exact v.rejected f
  · exact d.one m p q t
  exact d.path m p q t

end ArcCase

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := ArcCase.solve
