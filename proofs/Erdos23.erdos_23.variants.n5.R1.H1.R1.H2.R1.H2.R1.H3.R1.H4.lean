import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382630
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381822

/- Order the chosen degree-eight cycle and record the single and double traces.
   Independence, saturation, cycle exchanges and cuts constrain each trace class.
   For 24 of the 26 profiles a weighted sum has negative upper bound, checked by
   bounded integer computations. Handle the two adjacent-class profiles by hand
   using a second cycle and simultaneous changes of side in a cut. -/
open Finset
namespace CircletCase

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

structure Dom (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U : Finset (Fin 23)) (c : Fin 5 → Fin 23) : Prop extends Rim F U c where
  zero : (noneOn F U).card = 0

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

lemma Dom.leftGap (h : Dom F U c) (hx : x ∈ twins F c i)
    (b : hits F x (singles F U c (i+2)) = 0) : missing F x (twins F c (i-1)) = 0 := by
  have k := h.supply hx (Or.inl rfl) (by rwa [if_pos rfl])
  simpa [card_eq_zero.mp h.zero,traceOn,mass] using k

lemma Dom.rightGap (h : Dom F U c) (hx : x ∈ twins F c i)
    (b : hits F x (singles F U c (i-2)) = 0) : missing F x (twins F c (i+1)) = 0 := by
  have k := h.supply hx (Or.inr rfl)
    (by rwa [if_neg ((show ∀ j : Fin 5, j+1 ≠ j-1 by decide) i)])
  simpa [card_eq_zero.mp h.zero,traceOn,mass] using k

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

lemma Dom.noZ (h : Dom F U c) : noneOn F U = ∅ := card_eq_zero.mp h.zero

lemma Dom.leaf (h : Dom F U c) : leaves F U = onceOn F U := by
  rw [leaves,h.noZ,union_empty]

lemma Dom.positive (h : Dom F U c) (j : Fin 5) :
    twoOf (singles F U c) j ⊆ leaves F U := by
  rw [h.leaf,← h.singlesAll j]
  exact subset_union_right

lemma Dom.negative (h : Dom F U c) (j : Fin 5) :
    leaves F U \ twoOf (singles F U c) j = threeOf (singles F U c) j := by
  rw [h.leaf,← h.singlesAll j]
  ext x
  have g : x ∈ threeOf (singles F U c) j → x ∉ twoOf (singles F U c) j :=
    fun p => disjoint_left.mp (color_dis (fun n => h.ss n) j) p
  rw [mem_sdiff,mem_union]
  exact ⟨fun p => p.1.resolve_right p.2,fun p => ⟨Or.inl p,g p⟩⟩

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

lemma Dom.total (h : Dom F U c) :
    176 + (∑ i, loss F (twins F c i)) ≤
      136 + (∑ i, ∑ x ∈ twins F c i, hits F x (onceOn F U)) +
      ∑ j, ∑ k, edges F U c j k := by
  have a := F.sum_degrees_eq_twice_card_edges
  rw [h.partition,h.noZ,sum_empty,add_zero] at a
  have d := h.fee (doubles F U)
  have g := h.partition (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin] at g
  have v := h.six
  rw [h.zero] at g v
  have b := total_degree F (onceOn F U) (doubles F U)
  rw [h.separation,h.leaf,sym_mass F (onceOn F U) (doubles F U)] at b
  have m : (∑ j, ∑ k, edges F U c j k) = mass F (onceOn F U) (onceOn F U) := by
    unfold edges mass
    rw [h.sumS]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun x _ => (h.sum_hits x).symm
  rw [m,← h.sumD (fun x => hits F x (onceOn F U))]
  have e : (∑ i, loss F (twins F c i)) = loss F (doubles F U) := (h.sumD _).symm
  rw [e]
  change 176 + _ ≤ 136 + mass F (doubles F U) (onceOn F U) + _
  have := h.size
  omega

/- Condense a vertex to the single-class incidences, the two
   counts of missing neighbors, and the degree deficit. -/
structure Row where
  t : Fin 5 → ℕ
  m : ℕ
  n : ℕ
  d : ℕ

def report (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (i : Fin 5) (x : Fin 23) : Row :=
  ⟨fun j => hits F x (singles F U c j), missing F x (twins F c (i-1)),
    missing F x (twins F c (i+1)), 8 - F.degree x⟩

def variablesAt (i : Fin 5) (o p q : ℕ) (j : Fin 5) :=
  if j = i then o else if j = i+2 then p else if j = i-2 then q else 0

def firstRow (B : Fin 5 → ℕ) (i : Fin 5) : Row := ⟨variablesAt i (B i) 0 0,0,0,0⟩

lemma Rim.first (h : Rim F U c) (i : Fin 5) :
    report F U c i (c i) = firstRow (singleCount F U c) i := by
  have g : (fun j => hits F (c i) (singles F U c j)) =
      variablesAt i (singleCount F U c i) 0 0 := by
    funext j
    rw [h.single_at, variablesAt]
    by_cases v : j = i
    · simp [v]
    simp [v, Ne.symm v]
  have u : missing F (c i) (twins F c (i-1)) = 0 := by
    rw [missing,h.double_at,if_pos (Or.inr (by simp only [turn i]))]
    exact Nat.sub_self _
  have v : missing F (c i) (twins F c (i+1)) = 0 := by
    rw [missing,h.double_at,if_pos (Or.inl (by simp only [turn i]))]
    exact Nat.sub_self _
  rw [report,firstRow,g,u,v,h.deg,Nat.sub_self]

lemma Rim.variables (h : Rim F U c) (hx : x ∈ twins F c i) :
    (report F U c i x).t = variablesAt i (hits F x (singles F U c i))
      (hits F x (singles F U c (i+2))) (hits F x (singles F U c (i-2))) := by
  funext j
  simp only [variablesAt,report]
  split
  · subst j; rfl
  split
  · subst j; rfl
  split
  · subst j; rfl
  apply h.szero hx <;> assumption

def width (B : Fin 5 → ℕ) (i : Fin 5) := 1 + B (i+2) + B (i-2)

lemma Dom.width_eq (h : Dom F U c) (i : Fin 5) :
    width (singleCount F U c) i = twinCount F c i := by
  rw [width,h.count,h.zero,add_zero]

def Row.total (r : Row) : ℕ := r.t 0 + (r.t 1 + (r.t 2 + (r.t 3 + r.t 4)))

lemma Rim.letters (h : Rim F U c) (i : Fin 5) (x : Fin 23) :
    (report F U c i x).total = hits F x (onceOn F U) := by
  rw [h.sum_hits,sum5]
  rfl

def Row.light (r : Row) (j : Fin 5) := r.t (j-1) + r.t (j+1)

def Row.same (r : Row) (j i : Fin 5) :=
  if i = j-1 ∨ i = j+1 then r.t j + (r.t (j+2) + r.t (j-2)) else r.light j

lemma Rim.light (h : Rim F U c) (j i : Fin 5) (x : Fin 23) :
    (report F U c i x).light j = hits F x (twoOf (singles F U c) j) := by
  rw [twoOf,hit_join F x (h.ss (apart5 j).2.2.2.2.2.1.symm)]
  rfl

lemma Dom.same (h : Dom F U c) (j i : Fin 5) (x : Fin 23) :
    (report F U c i x).same j i = here F U (twoOf (singles F U c) j) j i x := by
  obtain ⟨_,b,_,z,_,_,_,_,m,_⟩ := apart5 j
  rw [Row.same,h.light,here,h.negative,threeOf,
    hit_join F x (disjoint_union_right.mpr ⟨h.ss b,h.ss z⟩),hit_join F x (h.ss m)]
  rfl

def rebate (B : Fin 5 → ℕ) (j : Fin 5) (m : Bool) (r : Row) : ℕ :=
  2 * (r.light j + (if m then width B (j-2) - r.n else width B (j+2) - r.m))
    - (8 - r.d)

def nearSide (j : Fin 5) (m : Bool) := if m then j+2 else j-2
def farSide (j : Fin 5) (m : Bool) := if m then j-2 else j+2

lemma sides (j : Fin 5) (m : Bool) :
    nearSide j m = j+2 ∧ farSide j m = j-2 ∨ nearSide j m = j-2 ∧ farSide j m = j+2 := by
  cases m <;> simp [nearSide,farSide]

lemma Dom.rebate_eq (h : Dom F U c) (j : Fin 5) (m : Bool) (x : Fin 23) :
    rebate (singleCount F U c) j m (report F U c (nearSide j m) x) =
    saving F (twoOf (singles F U c) j) (twins F c (farSide j m)) x := by
  have g : 8 - (8 - F.degree x) = F.degree x := by have := h.top x; omega
  have l (k) : twinCount F c k - missing F x (twins F c k) = hits F x (twins F c k) := by
    exact Nat.sub_eq_of_eq_add (by rw [add_comm]; exact (missing_sum F _ _).symm)
  rw [rebate,h.light,h.width_eq,h.width_eq,saving]
  cases m <;> simp only [nearSide,farSide,report,turn j,l,g,if_true,Bool.false_eq_true,if_false]

lemma Dom.cut_bound (h : Dom F U c) (j : Fin 5) (m : Bool) :
    40 + 2 * (∑ x ∈ twins F c (nearSide j m),
        rebate (singleCount F U c) j m (report F U c (nearSide j m) x)) +
      (∑ x ∈ twins F c (j+2), (report F U c (j+2) x).n) +
      (∑ x ∈ twins F c (j-2), (report F U c (j-2) x).m) ≤
    2 * (twinCount F c (j+2) * twinCount F c (j-2)) + 2 * likeColor (edges F U c) j +
      2 * (∑ i, ∑ x ∈ twins F c i, (report F U c i x).same j i) := by
  have a := h.savings j (h.positive j) (sides j m)
  rw [h.negative,add_assoc (2*_ : ℕ) (mass _ _ _) (mass _ _ _),h.sameColors] at a
  have b := gaps_sum F (twins F c (j+2)) (twins F c (j-2))
  have g := gaps_equal F (twins F c (j+2)) (twins F c (j-2))
  simp only [h.same,h.rebate_eq]
  simp only [report,turn j,twinCount]
  omega

lemma Rim.gaps (_h : Rim F U c) (j : Fin 5) :
    (∑ x ∈ twins F c (j+2), (report F U c (j+2) x).n) =
      ∑ x ∈ twins F c (j-2), (report F U c (j-2) x).m := by
  simp only [report,turn j]
  exact gaps_equal F _ _

/- Integer linear combinations. Only the dependence on the number
   of edges between two single classes must be linear. The function
   on each row may use the cut saving or any of the local tests. -/
structure Bill where
  fixed : ℤ
  coef : Fin 5 → Fin 5 → ℤ
  score : Fin 5 → Row → ℤ

def Bill.value (p : Bill) (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U : Finset (Fin 23)) (c : Fin 5 → Fin 23) : ℤ :=
  p.fixed + (∑ j, ∑ k, p.coef j k * edges F U c j k) +
    ∑ i, ∑ x ∈ twins F c i, p.score i (report F U c i x)

instance : Add Bill := ⟨fun p q =>
  ⟨p.fixed + q.fixed,fun j k => p.coef j k + q.coef j k,fun i r => p.score i r + q.score i r⟩⟩

instance : Sub Bill := ⟨fun p q =>
  ⟨p.fixed - q.fixed,fun j k => p.coef j k - q.coef j k,fun i r => p.score i r - q.score i r⟩⟩

def times (w : ℤ) (p : Bill) : Bill :=
  ⟨w * p.fixed,fun j k => w * p.coef j k,fun i r => w * p.score i r⟩

def fixed (w : ℤ) : Bill := ⟨w,fun _ _ => 0,fun _ _ => 0⟩
def arrow (j k : Fin 5) : Bill :=
  ⟨0,fun u v => if u = j then if v = k then 1 else 0 else 0,fun _ _ => 0⟩
def link (j k : Fin 5) : Bill := if j ≤ k then arrow j k else arrow k j
def localAt (i : Fin 5) (g : Row → ℤ) : Bill :=
  ⟨0,fun _ _ => 0,fun j r => if j = i then g r else 0⟩
def allRows (f : Fin 5 → Row → ℤ) : Bill := ⟨0,fun _ _ => 0,f⟩
def allFive (f : Fin 5 → Bill) : Bill := f 0 + (f 1 + (f 2 + (f 3 + f 4)))

lemma value_add (p q : Bill) :
    (p+q).value F U c = p.value F U c + q.value F U c := by
  change Bill.value ⟨_,_,_⟩ _ _ _ = _
  simp only [Bill.value,add_mul,sum_add_distrib]
  ring

lemma value_sub (p q : Bill) :
    (p-q).value F U c = p.value F U c - q.value F U c := by
  change Bill.value ⟨_,_,_⟩ _ _ _ = _
  simp only [Bill.value,sub_mul,sum_sub_distrib]
  ring

lemma value_times (w : ℤ) (p : Bill) :
    (times w p).value F U c = w * p.value F U c := by
  simp only [times,Bill.value,mul_add,mul_sum,mul_assoc]

lemma value_fixed (w : ℤ) : (fixed w).value F U c = w := by simp [fixed,Bill.value]

lemma value_arrow (j k : Fin 5) : (arrow j k).value F U c = edges F U c j k := by
  simp [arrow,Bill.value,ite_mul]

lemma value_link (j k : Fin 5) : (link j k).value F U c = edges F U c j k := by
  unfold link
  split
  · exact value_arrow _ _
  rw [value_arrow,edges,edges,sym_mass F (singles F U c k)]

lemma value_at (i : Fin 5) (g : Row → ℤ) :
    (localAt i g).value F U c = ∑ x ∈ twins F c i, g (report F U c i x) := by
  simp [Bill.value,localAt]

lemma value_rows (g : Fin 5 → Row → ℤ) :
    (allRows g).value F U c = ∑ i, ∑ x ∈ twins F c i, g i (report F U c i x) := by
  simp [Bill.value,allRows]

lemma value_all (f : Fin 5 → Bill) :
    (allFive f).value F U c = ∑ i, (f i).value F U c := by
  rw [sum5]
  simp only [allFive,value_add]

/- Each expression below is nonnegative. Gap comparisons vanish,
   which permits multiplying them by integers of either sign. -/
def volume : Bill := fixed (-40) + allFive (fun j => allFive (link j)) +
  allRows (fun _ r => (r.total : ℤ) - r.d)

def gapBill (j : Fin 5) : Bill :=
  localAt (j+2) (fun r => r.n) - localAt (j-2) (fun r => r.m)

def feeBill (B : Fin 5 → ℕ) (j : Fin 5) : Bill :=
  fixed (B j * 8 : ℕ) - allFive (fun k => link k j) - allRows (fun _ r => r.t j)

def offBill (B : Fin 5 → ℕ) (j : Fin 5) : Bill :=
  fixed (B j * 8 : ℕ) - fixed (B j * width B j : ℕ) -
    localAt (j+2) (fun r => r.t j) - localAt (j-2) (fun r => r.t j) -
    link j (j-1) - link j (j+1)

lemma Dom.volume_ok (h : Dom F U c) : 0 ≤ volume.value F U c := by
  simp only [volume,value_add,value_fixed,value_all,value_link,value_rows,
    sum_sub_distrib,← Nat.cast_sum,h.letters]
  simp only [report]
  have a := h.total
  unfold loss at a
  omega

lemma Rim.gap_ok (h : Rim F U c) (j : Fin 5) : (gapBill j).value F U c = 0 := by
  simp only [gapBill,value_sub,value_at,← Nat.cast_sum,h.gaps,sub_self]

lemma Dom.fee_value (h : Dom F U c) (j : Fin 5) :
    (feeBill (singleCount F U c) j).value F U c = loss F (singles F U c j) := by
  simp only [feeBill,value_sub,value_fixed,value_all,value_link,value_rows,← Nat.cast_sum,
    report,singleCount,edges,mass]
  have a := h.budget (singles F U c j)
  simp only [h.noZ,mass,sum_empty,add_zero] at a
  omega

lemma Dom.off_ok (h : Dom F U c) (j : Fin 5) :
    0 ≤ (offBill (singleCount F U c) j).value F U c := by
  simp only [offBill,value_sub,value_fixed,value_link,value_at,h.width_eq,← Nat.cast_sum,
    report,edges,singleCount]
  have a := h.off_total j (singles F U c j)
  rw [sym_mass F _ (twins F c (j+2)),sym_mass F _ (twins F c (j-2))] at a
  unfold mass at *
  omega

def jointBill (B : Fin 5 → ℕ) (i j k : Fin 5) : Bill :=
  times (width B i - 1 : ℕ) (fixed (B j * B k : ℕ) - link j k) -
    localAt i (fun r => (r.t j * r.t k : ℕ))

def triBill (B : Fin 5 → ℕ) (i j k : Fin 5) : Bill :=
  fixed (2 * B i * B j * B k : ℕ) - times (B k) (link i j) - times (B j) (link i k) -
    times (B i) (link j k)

def nextTo (j : Fin 5) (m : Bool) := if m then j+1 else j-1

def highBill (B : Fin 5 → ℕ) (j : Fin 5) (m : Bool) : Bill :=
  times (width B (nearSide j m) - 1 : ℕ)
    (times (B (nextTo j m)) (feeBill B j) + link j (nextTo j m)) -
    localAt (nearSide j m) (fun r => ((if r.d = 0 then r.t j * B (nextTo j m) else 0 : ℕ) : ℤ))

lemma Dom.joint_ok (h : Dom F U c) (i j l : Fin 5) (n : j ≠ l) :
    0 ≤ (jointBill (singleCount F U c) i j l).value F U c := by
  simp only [jointBill,value_sub,value_times,value_fixed,value_link,value_at,h.width_eq,
    ← Nat.cast_sum,report,edges,sub_nonneg]
  have a := h.product i j l n
  have b := Int.ofNat_le.mpr a
  rw [Nat.cast_mul,Nat.cast_sub (mass_le F _ _)] at b
  exact b

lemma Rim.tri_ok (h : Rim F U c) (i j l : Fin 5) :
    0 ≤ (triBill (singleCount F U c) i j l).value F U c := by
  have a := h.triples (singles F U c i) (singles F U c j) (singles F U c l)
  have b := Int.ofNat_le.mpr a
  simp only [Nat.cast_add,Nat.cast_mul] at b
  simp only [triBill,value_sub,value_times,value_fixed,value_link,singleCount,edges,Nat.cast_mul]
  omega

lemma Dom.high_ok (h : Dom F U c) (j : Fin 5) (m : Bool) :
    0 ≤ (highBill (singleCount F U c) j m).value F U c := by
  have a := h.high_bound (j := j) (l := nextTo j m) (i := nearSide j m)
    (by cases m <;> simp [nearSide,nextTo])
  have g : ∀ x, 8 - F.degree x = 0 ↔ F.degree x = 8 := by
    intro x; have := h.top x; omega
  have z : ∀ x, hits F x (noneOn F U) = 0 := by simp [hits,h.noZ]
  have t : mass F (singles F U c j) (noneOn F U) = 0 := by simp [mass,z]
  simp only [highTerm,z,Nat.sub_zero,t,add_zero] at a
  simp only [highBill,value_sub,value_times,value_add,value_link,value_at,h.width_eq,h.fee_value,
    ← Nat.cast_sum,report,g,edges,sub_nonneg]
  exact_mod_cast a

def cutBill (B : Fin 5 → ℕ) (j : Fin 5) (m : Bool) : Bill :=
  fixed (2 * (width B (j+2) * width B (j-2)) : ℕ) - fixed 40 +
  times 2 (likeColor link j) + times 2 (allRows (fun i r => r.same j i)) -
  localAt (j+2) (fun r => r.n) - localAt (j-2) (fun r => r.m) -
  times 2 (localAt (nearSide j m) (fun r => rebate B j m r))

lemma value_like (j : Fin 5) :
    (likeColor link j).value F U c = likeColor (edges F U c) j := by
  simp only [likeColor,value_add,value_link,Nat.cast_add]

lemma Dom.cut_ok (h : Dom F U c) (j : Fin 5) (m : Bool) :
    0 ≤ (cutBill (singleCount F U c) j m).value F U c := by
  simp only [cutBill,value_sub,value_add,value_fixed,value_times,value_link,value_rows,value_at,
    h.width_eq,← Nat.cast_sum]
  have b := h.cut_bound j m
  unfold likeColor at b
  omega

inductive Rule where
  | M
  | E (j : Fin 5) (w : ℤ)
  | D (j : Fin 5)
  | N (j : Fin 5)
  | T (i j k : Fin 5)
  | J (i j k : Fin 5)
  | H (j : Fin 5)
  | G (j : Fin 5)
  | L (j : Fin 5)
  | R (j : Fin 5)

def Rule.bill (B : Fin 5 → ℕ) : Rule → Bill
  | .M => volume
  | .E j w => times w (gapBill j)
  | .D j => feeBill B j
  | .N j => offBill B j
  | .T i j k => triBill B i j k
  | .J i j k => if j = k then fixed 0 else jointBill B i j k
  | .H j => highBill B j true
  | .G j => highBill B j false
  | .L j => cutBill B j true
  | .R j => cutBill B j false

abbrev Weights := List (ℕ × Rule)

def combine (B : Fin 5 → ℕ) : Weights → Bill
  | [] => fixed 0
  | (n,r) :: rest => times n (r.bill B) + combine B rest

lemma Dom.nonneg (h : Dom F U c) (r : Rule) :
    0 ≤ (r.bill (singleCount F U c)).value F U c := by
  cases r with
  | M => exact h.volume_ok
  | E j w => rw [Rule.bill,value_times,h.gap_ok,mul_zero]
  | D j => rw [Rule.bill,h.fee_value]; exact Nat.cast_nonneg _
  | N j => exact h.off_ok _
  | T i j k => exact h.tri_ok _ _ _
  | J i j k =>
    rw [Rule.bill]
    split
    · rw [value_fixed]
    exact h.joint_ok _ _ _ (by assumption)
  | H j => exact h.high_ok _ _
  | G j => exact h.high_ok _ _
  | L j => exact h.cut_ok _ _
  | R j => exact h.cut_ok _ _

lemma Dom.weighted (h : Dom F U c) (s : Weights) :
    0 ≤ (combine (singleCount F U c) s).value F U c := by
  induction s with
  | nil => rw [combine,value_fixed]
  | cons p l u =>
    obtain ⟨n,r⟩ := p
    rw [combine,value_add,value_times]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (h.nonneg _)) u

/- Boxes for the cross-edge counts. A missing pair in the list
   means that its entire range is available. -/
abbrev Limits := List (Fin 5 × Fin 5 × ℕ × ℕ)

def rangeOf (B : Fin 5 → ℕ) (j k : Fin 5) : Limits → ℕ × ℕ
  | [] => (0,B j * B k)
  | (u,v,a,b) :: tail =>
    if (j = u ∧ k = v) ∨ (k = u ∧ j = v) then (a,b) else rangeOf B j k tail

def InBox (f : Fin 5 → Fin 5 → ℕ) : Limits → Prop
  | [] => True
  | (u,v,a,b) :: tail => a ≤ f u v ∧ f u v ≤ b ∧ InBox f tail

lemma in_range (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) {z : Limits} (g : InBox (edges F U c) z) (j k : Fin 5) :
    (rangeOf (singleCount F U c) j k z).1 ≤ edges F U c j k ∧
    edges F U c j k ≤ (rangeOf (singleCount F U c) j k z).2 := by
  induction z with
  | nil => exact ⟨Nat.zero_le _,mass_le F _ _⟩
  | cons p tail ih =>
    obtain ⟨u,v,a,b⟩ := p
    rw [rangeOf]
    obtain ⟨p,q,d⟩ := g
    split
    · rename_i e
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨p,q⟩
      rw [show edges F U c j k = edges F U c k j from sym_mass F _ _]
      exact ⟨p,q⟩
    exact ih d

def localPairs (B : Fin 5 → ℕ) (z : Limits) (i : Fin 5) (o p q : ℕ) : Bool :=
  let L := rangeOf B i (i+2) z
  let R := rangeOf B i (i-2) z
  decide (o*p + L.1 ≤ B i * B (i+2) ∧ o*q + R.1 ≤ B i * B (i-2) ∧
    B i - o ≤ (if p = 0 then 0 else L.2) + (if q = 0 then 0 else R.2))

lemma Dom.pairs_ok (h : Dom F U c) {z : Limits} (g : InBox (edges F U c) z)
    (hx : x ∈ twins F c i) :
    localPairs (singleCount F U c) z i (hits F x (singles F U c i))
      (hits F x (singles F U c (i+2))) (hits F x (singles F U c (i-2))) = true := by
  have a := in_range F U c g i (i+2)
  have b := in_range F U c g i (i-2)
  have e := h.product_bound x (singles F U c i) (singles F U c (i+2))
  have t := h.product_bound x (singles F U c i) (singles F U c (i-2))
  have f := h.crossBound hx
  have p : mass F (traceOn F x (noneOn F U)) (singles F U c i) = 0 := by
    simp [h.noZ,mass,traceOn]
  rw [p,add_zero] at f
  unfold localPairs
  apply decide_eq_true
  refine ⟨le_trans (Nat.add_le_add_left a.1 _) e,le_trans (Nat.add_le_add_left b.1 _) t,
    le_trans f (Nat.add_le_add ?_ ?_)⟩
  · split
    · exact le_rfl
    exact a.2
  split
  · exact le_rfl
  exact b.2

def defic (B : Fin 5 → ℕ) (i : Fin 5) (o p q m n : ℕ) :=
  m + n + (B i - o) - (p + q)

def feasible (B : Fin 5 → ℕ) (i : Fin 5) (o p q m n : ℕ) : Bool :=
  let w := B i - o
  decide (p ≤ m+w ∧ q ≤ n+w ∧ p+q ≤ m+n+w ∧
    (defic B i o p q m n = 0 → w = 0 ∧ B (i+2)^2 + B (i-2)^2 ≤
      (B (i+2)-p+n)^2 + (B (i-2)-q+m)^2))

def makeRow (B : Fin 5 → ℕ) (i : Fin 5) (o p q m n : ℕ) : Row :=
  ⟨variablesAt i o p q,m,n,defic B i o p q m n⟩

lemma Dom.defic_eq (h : Dom F U c) (hx : x ∈ twins F c i) :
    defic (singleCount F U c) i (hits F x (singles F U c i))
      (hits F x (singles F U c (i+2))) (hits F x (singles F U c (i-2)))
      (missing F x (twins F c (i-1))) (missing F x (twins F c (i+1))) = 8 - F.degree x := by
  have a := h.identity hx
  have b : hits F x (noneOn F U) = 0 := by simp [h.noZ,hits]
  rw [b,add_zero] at a
  unfold defic singleCount
  unfold missing at a ⊢
  omega

lemma Dom.feasible_ok (h : Dom F U c) (hx : x ∈ twins F c i) :
    feasible (singleCount F U c) i (hits F x (singles F U c i))
      (hits F x (singles F U c (i+2))) (hits F x (singles F U c (i-2)))
      (missing F x (twins F c (i-1))) (missing F x (twins F c (i+1))) = true := by
  have a := h.identity hx
  have b : hits F x (noneOn F U) = 0 := by simp [h.noZ,hits]
  unfold feasible
  rw [h.defic_eq hx]
  apply decide_eq_true
  refine ⟨h.hallL hx,h.hallR hx,?_,?_⟩
  · rw [a]
    omega
  intro p
  have d : F.degree x = 8 := by have := h.top x; omega
  have t := h.replace_bound hx d
  have e : missing F x (singles F U c i) = hits F x (noneOn F U) := by omega
  exact ⟨e.trans b,h.optimal hx d e⟩

def rowLimit (p a : ℕ) : ℕ := if p = 0 then 0 else a-1

lemma Dom.ml (h : Dom F U c) (hx : x ∈ twins F c i) :
    missing F x (twins F c (i-1)) ≤
      rowLimit (hits F x (singles F U c (i+2))) (width (singleCount F U c) (i-1)) := by
  rw [h.width_eq,rowLimit]
  split
  · exact (h.leftGap hx (by assumption)).le
  exact Nat.le_sub_one_of_lt (h.hasLeft hx)

lemma Dom.nl (h : Dom F U c) (hx : x ∈ twins F c i) :
    missing F x (twins F c (i+1)) ≤
      rowLimit (hits F x (singles F U c (i-2))) (width (singleCount F U c) (i+1)) := by
  rw [h.width_eq,rowLimit]
  split
  · exact (h.rightGap hx (by assumption)).le
  exact Nat.le_sub_one_of_lt (h.hasRight hx)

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

def testRow (B : Fin 5 → ℕ) (z : Limits) (i : Fin 5) (g : Row → ℤ) (bound : ℤ) : Bool :=
  if width B i = 1 then true else
    through (fun o => through (fun p => through (fun q =>
      if localPairs B z i o p q then
        through (fun m => through (fun n =>
          if feasible B i o p q m n then decide (g (makeRow B i o p q m n) ≤ bound)
          else true) (rowLimit q (width B (i+1)))) (rowLimit p (width B (i-1)))
      else true) (B (i-2))) (B (i+2))) (B i)

lemma Dom.row_checked (h : Dom F U c) {z : Limits} (b : InBox (edges F U c) z)
    (hx : x ∈ twins F c i) (ne : x ≠ c i) {g : Row → ℤ} {bound : ℤ}
    (t : testRow (singleCount F U c) z i g bound = true) :
    g (report F U c i x) ≤ bound := by
  have n : width (singleCount F U c) i ≠ 1 := by
    rw [h.width_eq]
    have v := card_le_card (show {x,c i} ⊆ twins F c i from
      insert_subset hx (singleton_subset_iff.mpr (h.anchor i)))
    rw [card_pair ne] at v
    unfold twinCount
    omega
  rw [testRow,if_neg n] at t
  have t₀ := through_le t (hits_le F x (singles F U c i))
  have t₁ := through_le t₀ (hits_le F x (singles F U c (i+2)))
  have t₂ := through_le t₁ (hits_le F x (singles F U c (i-2)))
  rw [if_pos (h.pairs_ok b hx)] at t₂
  have t₃ := through_le t₂ (h.ml hx)
  have t₄ := through_le t₃ (h.nl hx)
  rw [if_pos (h.feasible_ok hx),decide_eq_true_eq,makeRow,h.defic_eq hx,← h.variables hx] at t₄
  exact t₄

def addFive (f : Fin 5 → ℤ) := f 0 + (f 1 + (f 2 + (f 3 + f 4)))

lemma addFive_eq (f : Fin 5 → ℤ) : addFive f = ∑ i, f i := (sum5 f).symm

def testAll (f : Fin 5 → Bool) := f 0 && f 1 && f 2 && f 3 && f 4

lemma testAll_ok {f : Fin 5 → Bool} (g : testAll f = true) (i : Fin 5) : f i = true := by
  simp only [testAll,Bool.and_eq_true] at g
  obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := g
  fin_cases i <;> assumption

def rowCap (B : Fin 5 → ℕ) (p : Bill) (bounds : Fin 5 → ℤ) (i : Fin 5) :=
  p.score i (firstRow B i) + ((width B i - 1 : ℕ) : ℤ) * bounds i

def crossCap (B : Fin 5 → ℕ) (z : Limits) (p : Bill) (j k : Fin 5) :=
  let w := p.coef j k
  let e := rangeOf B j k z
  if j = k then 0 else max (w * (e.1 : ℤ)) (w * (e.2 : ℤ))

def upper (B : Fin 5 → ℕ) (z : Limits) (p : Bill) (bounds : Fin 5 → ℤ) :=
  p.fixed + addFive (fun j => addFive (crossCap B z p j)) + addFive (rowCap B p bounds)

def checked (B : Fin 5 → ℕ) (z : Limits) (s : Weights) (bounds : Fin 5 → ℤ) :=
  let p := combine B s
  decide (upper B z p bounds < 0) && testAll (fun i => testRow B z i (p.score i) (bounds i))

lemma Dom.row_cap (h : Dom F U c) {z : Limits} (b : InBox (edges F U c) z)
    (p : Bill) (bounds : Fin 5 → ℤ) (i : Fin 5)
    (test : testRow (singleCount F U c) z i (p.score i) (bounds i) = true) :
    (∑ x ∈ twins F c i, p.score i (report F U c i x)) ≤ rowCap (singleCount F U c) p bounds i := by
  rw [rowCap,h.width_eq,← h.first,← add_sum_erase _ _ (h.anchor i)]
  refine add_le_add_right ?_ _
  have g : (∑ x ∈ (twins F c i).erase (c i), p.score i (report F U c i x)) ≤
      ∑ _x ∈ (twins F c i).erase (c i), bounds i := by
    refine sum_le_sum fun x hx => ?_
    exact h.row_checked b (mem_erase.mp hx).2 (mem_erase.mp hx).1 test
  rw [sum_const,card_erase_of_mem (h.anchor i),nsmul_eq_mul] at g
  exact g

lemma Dom.cross_cap (h : Dom F U c) {z : Limits} (b : InBox (edges F U c) z) (p : Bill) (j k : Fin 5) :
    p.coef j k * edges F U c j k ≤ crossCap (singleCount F U c) z p j k := by
  by_cases e : j = k
  · subst k
    simp [crossCap,edges,mass_zero F (h.sfree c j)]
  simp only [crossCap,if_neg e]
  obtain ⟨u,v⟩ := in_range F U c b j k
  rcases le_total (p.coef j k) 0 with n|n
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr u) n)
  exact le_max_of_le_right (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr v) n)

lemma Dom.refute (h : Dom F U c) {B : Fin 5 → ℕ} (e : singleCount F U c = B)
    {z : Limits} (b : InBox (edges F U c) z) {s : Weights} {bounds : Fin 5 → ℤ}
    (t : checked B z s bounds = true) : False := by
  subst B
  let p := combine (singleCount F U c) s
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at t
  apply (not_lt_of_ge (le_trans (h.weighted s) ?_)) t.1
  simp only [Bill.value,upper,addFive_eq]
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

set_option maxHeartbeats 1600000 in
lemma cert39 : checked (vec 6 0 0 0 0) []
    [(1,.L 1)]
    (vec 0 0 0 4 0) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert0 : checked (vec 2 1 1 1 1) [(0,2,0,1),(0,3,1,1),(1,3,1,1),(1,4,0,0),(2,4,1,1)]
    [(12,.M),(1,.E 0 2),(13,.D 0),(7,.N 0),(1,.E 1 (-2)),(4,.N 1),
     (1,.E 2 2),(8,.N 4),(18,.J 4 1 2),(22,.J 0 2 3),(16,.J 1 3 4),(4,.L 0),
     (6,.R 0),(5,.L 1),(3,.R 1),(2,.R 2),(4,.L 4),(4,.R 4)]
    (vec 22 12 12 12 18) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert1 : checked (vec 2 1 1 1 1) [(0,2,0,1),(0,3,2,2),(1,3,1,1),(1,4,0,0),(2,4,0,0)]
    [(48,.M),(1,.E 0 (-8)),(1,.E 1 (-21)),(1,.E 2 (-8)),(56,.D 3),(1,.E 4 8),
     (25,.D 4),(20,.J 0 2 3),(114,.T 0 1 3),(22,.H 0),(15,.G 1),(26,.H 2),
     (18,.H 4),(29,.L 1),(16,.R 2),(24,.L 3)]
    (vec 2 (-9) (-3) (-8) (-15)) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert2 : checked (vec 2 1 1 1 1) [(1,3,1,1),(1,4,1,1),(2,4,1,1)]
    [(6,.M),(7,.D 0),(3,.N 0),(3,.T 0 1 3),(3,.T 0 1 4),(3,.T 0 2 4),
     (11,.T 1 2 4),(12,.T 1 3 4),(3,.G 2),(3,.H 3),(1,.L 2),(1,.R 2),
     (1,.L 3),(1,.R 3)]
    (vec (-2) 6 0 0 6) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert3 : checked (vec 2 1 1 1 1) [(0,3,2,2),(1,3,1,1),(1,4,0,0),(2,4,1,1)]
    [(81,.M),(1,.E 0 (-28)),(1,.E 1 (-39)),(81,.D 2),(1,.E 4 28),(14,.J 4 1 2),
     (35,.J 1 3 4),(136,.T 0 1 3),(41,.T 0 2 3),(35,.T 0 2 4),(49,.T 0 3 4),(14,.H 0),
     (13,.G 1),(18,.H 4),(39,.L 1)]
    (vec 78 30 0 82 12) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert4 : checked (vec 2 1 1 1 1) [(0,2,0,1),(0,3,1,1),(1,3,0,0)]
    [(2,.M),(10,.N 0),(1,.E 1 2),(2,.N 1),(1,.E 2 4),(1,.E 3 (-4)),
     (2,.J 1 1 4),(2,.J 0 2 3),(2,.J 2 2 4),(3,.J 4 2 4),(2,.J 1 3 4),(1,.H 2),
     (1,.H 4),(2,.R 1),(4,.R 2),(4,.L 3)]
    (vec 4 12 0 6 10) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert5 : checked (vec 2 1 1 1 1) [(0,3,2,2),(1,3,0,0),(1,4,0,0)]
    [(13,.M),(1,.E 0 (-7)),(10,.D 0),(1,.E 2 (-7)),(18,.D 2),(1,.E 3 5),
     (1,.E 4 7),(8,.D 4),(7,.J 3 0 1),(4,.J 2 0 2),(4,.J 0 2 3),(4,.J 1 3 4),
     (6,.T 0 3 4),(2,.G 1),(3,.H 4),(7,.L 1),(2,.R 2),(4,.L 3)]
    (vec 14 11 (-5) 13 (-1)) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert6 : checked (vec 2 1 1 1 1) [(1,3,0,0),(1,4,1,1)]
    [(22,.M),(27,.D 0),(23,.N 0),(22,.N 1),(34,.D 2),(33,.D 3),
     (12,.D 4),(4,.J 3 0 3),(10,.J 2 2 4),(14,.T 0 2 4),(14,.L 2),(2,.R 2),
     (1,.L 3),(13,.R 3)]
    (vec (-3) 23 (-12) (-11) 10) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert7 : checked (vec 2 1 1 1 1) [(0,2,0,0),(0,3,0,1),(1,4,0,0)]
    [(10,.M),(1,.E 0 27),(44,.N 0),(1,.E 1 (-20)),(1,.E 4 (-8)),(40,.N 4),
     (25,.J 0 0 3),(12,.J 4 1 2),(20,.J 1 1 3),(24,.J 3 1 3),(19,.J 0 2 3),(24,.J 2 2 4),
     (20,.J 4 2 4),(8,.H 3),(17,.R 0),(10,.L 1),(22,.L 2),(10,.R 2),
     (12,.R 3),(2,.R 4)]
    (vec 28 58 24 0 118) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert8 : checked (vec 2 1 1 2 0) [(0,2,0,0),(1,3,0,0)]
    [(1,.M),(11,.N 0),(1,.E 1 (-2)),(1,.E 2 6),(1,.E 3 (-4)),(2,.J 0 0 3),
     (2,.J 3 0 3),(1,.H 2),(2,.L 1),(6,.R 2),(5,.L 3)]
    (vec 7 1 (-3) 4 23) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert9 : checked (vec 2 1 1 2 0) [(0,2,0,0),(1,3,1,2)]
    [(172,.M),(1,.E 0 40),(1,.E 1 (-55)),(118,.D 1),(1,.E 2 50),(154,.D 3),
     (15,.J 3 0 1),(74,.J 0 0 3),(41,.J 4 1 2),(71,.J 0 2 3),(74,.T 0 1 3),(102,.H 0),
     (16,.G 1),(61,.H 2),(72,.R 0),(37,.L 1),(33,.R 2),(83,.L 4)]
    (vec (-53) (-10) (-72) 36 42) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert10 : checked (vec 2 1 1 2 0) [(0,2,1,2),(1,3,1,2)]
    [(114,.M),(1,.E 0 15),(97,.D 0),(1,.E 1 (-45)),(27,.N 1),(1,.E 2 43),
     (1,.E 3 (-16)),(100,.D 3),(18,.J 0 0 3),(20,.J 3 0 3),(23,.J 4 1 2),(12,.T 0 1 2),
     (23,.T 0 1 3),(22,.T 0 2 3),(27,.T 1 2 3),(23,.G 1),(28,.H 2),(10,.L 1),
     (9,.R 2),(30,.L 4),(34,.R 4)]
    (vec 34 22 2 29 2) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert11 : checked (vec 2 1 2 1 0) [(0,2,1,4),(1,3,0,0)]
    [(18,.M),(1,.E 0 12),(1,.E 1 (-14)),(66,.D 1),(1,.E 2 14),(24,.D 2),
     (1,.E 3 (-11)),(2,.J 0 0 2),(6,.J 3 0 3),(1,.T 0 1 2),(2,.H 2),(12,.G 3),
     (17,.L 3),(31,.R 4)]
    (vec 102 (-22) 160 (-6) 0) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert12 : checked (vec 2 1 2 1 0) [(0,2,1,4),(1,3,1,1)]
    [(15,.M),(15,.D 0),(1,.E 2 4),(1,.E 3 (-4)),(11,.D 3),(9,.T 0 1 3),
     (17,.T 1 2 3),(2,.G 1),(5,.H 2),(8,.R 4)]
    (vec 13 9 1 4 0) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert13 : checked (vec 2 1 2 1 0) [(0,2,0,0)]
    [(1,.M),(1,.E 0 (-3)),(3,.N 0),(2,.D 3),(1,.J 0 0 3),(1,.G 1),
     (2,.G 2),(3,.R 0),(1,.R 2),(2,.L 3),(2,.L 4)]
    (vec 2 2 (-10) 4 0) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert14 : checked (vec 2 2 0 2 0) [(1,3,0,2)]
    [(14,.M),(1,.E 0 5),(16,.D 0),(1,.E 1 (-1)),(17,.D 3),(1,.N 3),
     (3,.H 0),(5,.G 1),(3,.L 0),(7,.R 1),(4,.R 2),(2,.L 3),
     (4,.L 4)]
    (vec (-4) (-12) (-12) (-6) (-20)) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert15 : checked (vec 2 2 0 2 0) [(0,3,1,4)]
    [(73,.M),(1,.E 0 18),(30,.D 0),(1,.E 1 (-18)),(30,.D 1),(1,.E 3 13),
     (92,.D 3),(1,.J 1 1 3),(7,.T 0 1 3),(18,.H 0),(18,.G 1),(17,.L 0),
     (17,.R 1),(15,.R 2),(15,.L 4)]
    (vec (-58) (-58) (-68) (-38) (-68)) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert16 : checked (vec 2 2 1 0 1) []
    [(21,.M),(1,.E 0 (-21)),(32,.N 0),(1,.E 1 21),(34,.N 1),(1,.E 2 (-4)),
     (1,.E 4 10),(10,.J 2 0 2),(7,.J 4 1 4),(7,.H 0),(7,.G 1),(16,.R 2),
     (33,.L 3),(13,.L 4),(4,.R 4)]
    (vec 68 72 25 0 24) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert17 : checked (vec 2 2 1 1 0) [(0,2,0,0),(1,3,0,1)]
    [(8,.M),(1,.E 0 (-3)),(26,.D 1),(1,.E 3 26),(12,.J 0 0 3),(8,.J 3 0 3),
     (7,.J 0 2 3),(3,.H 0),(2,.G 1),(2,.G 2),(3,.L 0),(6,.R 2),
     (11,.L 3),(12,.L 4)]
    (vec 33 (-59) 60 8 0) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert18 : checked (vec 2 2 1 1 0) [(0,2,0,0),(1,3,2,2)]
    [(83,.M),(1,.E 1 (-17)),(1,.E 2 (-14)),(38,.D 2),(1,.E 3 (-21)),(102,.D 3),
     (23,.J 0 2 3),(45,.T 0 1 3),(26,.H 0),(23,.G 1),(16,.G 2),(43,.L 0),
     (26,.R 1),(6,.R 2),(22,.L 4)]
    (vec (-40) (-16) (-163) (-19) (-97)) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert19 : checked (vec 2 2 1 1 0) [(0,2,1,2)]
    [(4,.M),(1,.E 0 2),(1,.E 1 (-4)),(6,.D 1),(4,.N 1),(4,.N 2),
     (4,.D 3),(4,.J 0 0 2),(2,.J 3 0 3),(1,.L 3),(5,.R 4)]
    (vec 8 6 22 0 0) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert20 : checked (vec 2 2 2 0 0) []
    [(2,.D 1),(1,.L 3),(1,.L 4)]
    (vec 8 0 8 0 0) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert21 : checked (vec 3 0 2 1 0) [(0,3,0,1)]
    [(1,.R 4)]
    (vec 4 2 2 0 0) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert22 : checked (vec 3 0 2 1 0) [(0,3,1,3)]
    [(10,.M),(4,.D 0),(2,.J 0 0 2),(2,.J 2 0 2),(1,.J 0 0 3),(5,.T 0 2 3),
     (6,.H 2),(5,.G 3),(5,.L 1),(2,.R 2),(5,.R 4)]
    (vec 19 0 12 0 0) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert23 : checked (vec 3 0 3 0 0) [(0,2,0,5)]
    [(1,.E 0 (-1)),(2,.N 2),(1,.L 0),(2,.R 4)]
    (vec 6 0 6 0 0) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert24 : checked (vec 3 0 3 0 0) [(0,2,1,9)]
    [(1,.R 4)]
    (vec 6 0 4 0 0) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert25 : checked (vec 3 1 0 2 0) []
    [(22,.M),(1,.E 0 4),(26,.D 0),(1,.E 1 (-22)),(32,.D 1),(1,.E 3 30),
     (22,.D 3),(16,.J 0 0 3),(6,.J 1 1 3),(18,.L 0),(13,.R 2)]
    (vec 4 (-10) (-54) 4 38) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert26 : checked (vec 3 1 1 0 1) []
    [(2,.M),(1,.E 0 (-2)),(16,.N 0),(1,.E 4 3),(4,.J 2 0 2),(1,.G 1),
     (6,.L 2),(8,.L 3),(2,.R 4)]
    (vec 22 29 3 0 24) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert27 : checked (vec 3 1 1 1 0) []
    [(8,.M),(1,.E 0 6),(1,.E 1 (-11)),(32,.D 1),(1,.E 3 28),(18,.D 3),
     (7,.J 2 0 2),(16,.J 0 0 3),(7,.J 4 1 2),(4,.H 0),(3,.L 1),(6,.R 2),
     (8,.L 3),(15,.R 4)]
    (vec 42 (-24) 59 (-6) 13) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert28 : checked (vec 3 1 2 0 0) []
    [(1,.E 0 (-1)),(2,.D 2),(1,.H 1),(1,.L 0),(4,.L 3),(3,.R 4)]
    (vec 24 0 32 0 0) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert29 : checked (vec 3 2 0 0 1) []
    [(2,.D 0),(1,.L 2),(1,.L 3)]
    (vec 0 4 0 0 8) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert30 : checked (vec 3 2 0 1 0) []
    [(8,.M),(1,.E 0 2),(6,.D 0),(1,.E 1 (-2)),(16,.D 3),(1,.H 0),
     (2,.G 1),(6,.L 0),(6,.R 1)]
    (vec (-8) (-4) (-28) (-8) (-28)) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert31 : checked (vec 3 2 1 0 0) []
    [(12,.N 0),(1,.E 1 6),(4,.J 2 0 2),(2,.G 1),(6,.R 1),(10,.L 3),
     (9,.R 4)]
    (vec 38 0 66 0 (-32)) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert32 : checked (vec 4 0 1 1 0) []
    [(3,.M),(6,.D 3),(4,.J 0 0 2),(3,.H 2),(3,.L 1),(8,.R 4)]
    (vec 15 13 19 9 3) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert33 : checked (vec 4 0 2 0 0) []
    [(1,.R 4)]
    (vec 4 0 4 0 0) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert34 : checked (vec 4 1 0 0 1) []
    [(2,.D 0),(1,.L 2),(1,.L 3)]
    (vec 0 4 0 0 4) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert35 : checked (vec 4 1 0 1 0) []
    [(1,.E 1 (-1)),(1,.L 1)]
    (vec 2 0 0 2 0) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert36 : checked (vec 4 1 1 0 0) []
    [(4,.N 0),(1,.G 1),(2,.R 2),(2,.R 3),(4,.R 4)]
    (vec 12 0 16 0 0) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert37 : checked (vec 5 0 1 0 0) []
    [(1,.R 4)]
    (vec 2 0 4 0 0) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma cert38 : checked (vec 5 1 0 0 0) []
    [(1,.E 0 3),(1,.R 0),(1,.R 1),(1,.R 4)]
    (vec 0 0 12 (-7) (-5)) = true := by decide +kernel

/- Rotations and reversals preserve the class construction.
   The maximum is taken only among labelings of this same cycle. -/
def orient (j : Fin 5) (m : Bool) (i : Fin 5) := if m then j+i else j-i

lemma orient_inj (j : Fin 5) (m : Bool) : Function.Injective (orient j m) := by
  intro i k
  cases m <;> simp [orient]

lemma Dom.renumber (h : Dom F U c) (j : Fin 5) (m : Bool) : Dom F U (c ∘ orient j m) where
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
  zero := h.zero

def rank5 (b : Fin 5 → ℕ) :=
  (((b 0 * 7 + b 1) * 7 + b 2) * 7 + b 3) * 7 + b 4

def largest (b : Fin 5 → ℕ) : Bool :=
  testAll fun j => decide (rank5 (b ∘ orient j true) ≤ rank5 b ∧
    rank5 (b ∘ orient j false) ≤ rank5 b)

lemma all_ok {g : Fin 5 → Bool} (h : ∀ i, g i = true) : testAll g = true := by
  simp only [testAll,h,Bool.and_self]

lemma Dom.maximal (h : Dom F U c) :
    ∃ k, Dom F U k ∧ largest (singleCount F U k) = true := by
  let L := univ.filter (fun k : Fin 5 → Fin 23 => Dom F U k)
  have p : c ∈ L := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨k,s,t⟩ := exists_max_image L (fun k => rank5 (singleCount F U k)) ⟨_,p⟩
  have a : Dom F U k := (mem_filter.mp s).2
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

def sameFive (a b : Fin 5 → ℕ) := testAll fun i => decide (a i = b i)

lemma sameFive_ok {a b : Fin 5 → ℕ} (h : sameFive a b = true) : a = b :=
  funext fun i => of_decide_eq_true (testAll_ok h i)

def gallery : List (Fin 5 → ℕ) :=
  [vec 2 1 1 1 1,
   vec 2 1 1 2 0,
   vec 2 1 2 1 0,
   vec 2 2 0 2 0,
   vec 2 2 1 0 1,
   vec 2 2 1 1 0,
   vec 2 2 2 0 0,
   vec 3 0 2 1 0,
   vec 3 0 3 0 0,
   vec 3 1 0 2 0,
   vec 3 1 1 0 1,
   vec 3 1 1 1 0,
   vec 3 1 2 0 0,
   vec 3 2 0 0 1,
   vec 3 2 0 1 0,
   vec 3 2 1 0 0,
   vec 4 0 1 1 0,
   vec 4 0 2 0 0,
   vec 4 1 0 0 1,
   vec 4 1 0 1 0,
   vec 4 1 1 0 0,
   vec 5 0 1 0 0,
   vec 5 1 0 0 0,
   vec 6 0 0 0 0,
   vec 4 2 0 0 0,
   vec 3 3 0 0 0]

set_option maxHeartbeats 1000000 in
lemma gallery_all : profiles 6 (fun b => !largest b || gallery.any (sameFive b)) = true := by
  decide +kernel

lemma Dom.catalog (h : Dom F U c) (a : largest (singleCount F U c) = true) :
    singleCount F U c ∈ gallery := by
  have v := h.widthS
  rw [h.zero,mul_zero,add_zero] at v
  have b := profiles_ok gallery_all _ v
  simp only [a,Bool.not_true,Bool.false_or,List.any_eq_true] at b
  obtain ⟨r,s,t⟩ := b
  exact (sameFive_ok t).symm ▸ s

lemma Dom.reversed (_h : Dom F U c) (j : Fin 5) {B : Fin 5 → ℕ}
    (b : singleCount F U c = B) (e : B ∘ orient j false = B) :
    singleCount F U (c ∘ orient j false) = B := by
  change singleCount F U c ∘ orient j false = B
  rw [b,e]

lemma bound_edges {B : Fin 5 → ℕ} (b : singleCount F U c = B) (j k : Fin 5) :
    edges F U c j k ≤ B j * B k := by
  rw [← b]
  exact mass_le F _ _

lemma reversed_edges (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (a i j : Fin 5) :
    edges F U (c ∘ orient a false) i j = edges F U c (orient a false i) (orient a false j) := rfl

lemma rev_edge (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) (i j : Fin 5) :
    edges F U c i j = edges F U c j i := sym_mass _ _ _

set_option maxHeartbeats 1500000 in
lemma Dom.exclude21111 (h : Dom F U c) (e : singleCount F U c = vec 2 1 1 1 1) : False := by
  have hR := h.renumber 0 false
  have er := h.reversed 0 e (by funext x; fin_cases x <;> rfl)
  have b14 : edges F U c 1 4 ≤ 1 := bound_edges e 1 4
  have b02 : edges F U c 0 2 ≤ 2 := bound_edges e 0 2
  have b03 : edges F U c 0 3 ≤ 2 := bound_edges e 0 3
  have b13 : edges F U c 1 3 ≤ 1 := bound_edges e 1 3
  have b24 : edges F U c 2 4 ≤ 1 := bound_edges e 2 4
  have r41 := rev_edge F U c 4 1
  have r42 := rev_edge F U c 4 2
  have r31 := rev_edge F U c 3 1
  by_cases h140 : edges F U c 1 4 ≤ 0
  · by_cases h021 : edges F U c 0 2 ≤ 1
    · by_cases h030 : edges F U c 0 3 ≤ 0
      · exact hR.refute er (z := [(0,2,0,0),(0,3,0,1),(1,4,0,0)])
              (by change 0 ≤ edges F U c 0 3 ∧ edges F U c 0 3 ≤ 0 ∧ 0 ≤ edges F U c 0 2 ∧ edges F U c 0 2 ≤ 1 ∧ 0 ≤ edges F U c 4 1 ∧ edges F U c 4 1 ≤ 0 ∧ True; simp only [and_true]; omega) cert7
      · by_cases h031 : edges F U c 0 3 ≤ 1
        · by_cases h130 : edges F U c 1 3 ≤ 0
          · exact h.refute e (z := [(0,2,0,1),(0,3,1,1),(1,3,0,0)])
                  (by simp only [InBox,and_true]; omega) cert4
          · by_cases h240 : edges F U c 2 4 ≤ 0
            · by_cases h020 : edges F U c 0 2 ≤ 0
              · exact h.refute e (z := [(0,2,0,0),(0,3,0,1),(1,4,0,0)])
                      (by simp only [InBox,and_true]; omega) cert7
              · exact hR.refute er (z := [(0,2,0,1),(0,3,1,1),(1,3,0,0)])
                      (by change 0 ≤ edges F U c 0 3 ∧ edges F U c 0 3 ≤ 1 ∧ 1 ≤ edges F U c 0 2 ∧ edges F U c 0 2 ≤ 1 ∧ 0 ≤ edges F U c 4 2 ∧ edges F U c 4 2 ≤ 0 ∧ True; simp only [and_true]; omega) cert4
            · exact h.refute e (z := [(0,2,0,1),(0,3,1,1),(1,3,1,1),(1,4,0,0),(2,4,1,1)])
                    (by simp only [InBox,and_true]; omega) cert0
        · by_cases h130 : edges F U c 1 3 ≤ 0
          · exact h.refute e (z := [(0,3,2,2),(1,3,0,0),(1,4,0,0)])
                  (by simp only [InBox,and_true]; omega) cert5
          · by_cases h240 : edges F U c 2 4 ≤ 0
            · exact h.refute e (z := [(0,2,0,1),(0,3,2,2),(1,3,1,1),(1,4,0,0),(2,4,0,0)])
                    (by simp only [InBox,and_true]; omega) cert1
            · exact h.refute e (z := [(0,3,2,2),(1,3,1,1),(1,4,0,0),(2,4,1,1)])
                    (by simp only [InBox,and_true]; omega) cert3
    · by_cases h240 : edges F U c 2 4 ≤ 0
      · exact hR.refute er (z := [(0,3,2,2),(1,3,0,0),(1,4,0,0)])
              (by change 2 ≤ edges F U c 0 2 ∧ edges F U c 0 2 ≤ 2 ∧ 0 ≤ edges F U c 4 2 ∧ edges F U c 4 2 ≤ 0 ∧ 0 ≤ edges F U c 4 1 ∧ edges F U c 4 1 ≤ 0 ∧ True; simp only [and_true]; omega) cert5
      · by_cases h130 : edges F U c 1 3 ≤ 0
        · by_cases h031 : edges F U c 0 3 ≤ 1
          · exact hR.refute er (z := [(0,2,0,1),(0,3,2,2),(1,3,1,1),(1,4,0,0),(2,4,0,0)])
                  (by change 0 ≤ edges F U c 0 3 ∧ edges F U c 0 3 ≤ 1 ∧ 2 ≤ edges F U c 0 2 ∧ edges F U c 0 2 ≤ 2 ∧ 1 ≤ edges F U c 4 2 ∧ edges F U c 4 2 ≤ 1 ∧ 0 ≤ edges F U c 4 1 ∧ edges F U c 4 1 ≤ 0 ∧ 0 ≤ edges F U c 3 1 ∧ edges F U c 3 1 ≤ 0 ∧ True; simp only [and_true]; omega) cert1
          · exact h.refute e (z := [(0,3,2,2),(1,3,0,0),(1,4,0,0)])
                  (by simp only [InBox,and_true]; omega) cert5
        · exact hR.refute er (z := [(0,3,2,2),(1,3,1,1),(1,4,0,0),(2,4,1,1)])
                (by change 2 ≤ edges F U c 0 2 ∧ edges F U c 0 2 ≤ 2 ∧ 1 ≤ edges F U c 4 2 ∧ edges F U c 4 2 ≤ 1 ∧ 0 ≤ edges F U c 4 1 ∧ edges F U c 4 1 ≤ 0 ∧ 1 ≤ edges F U c 3 1 ∧ edges F U c 3 1 ≤ 1 ∧ True; simp only [and_true]; omega) cert3
  · by_cases h130 : edges F U c 1 3 ≤ 0
    · exact h.refute e (z := [(1,3,0,0),(1,4,1,1)])
            (by simp only [InBox,and_true]; omega) cert6
    · by_cases h240 : edges F U c 2 4 ≤ 0
      · exact hR.refute er (z := [(1,3,0,0),(1,4,1,1)])
              (by change 0 ≤ edges F U c 4 2 ∧ edges F U c 4 2 ≤ 0 ∧ 1 ≤ edges F U c 4 1 ∧ edges F U c 4 1 ≤ 1 ∧ True; simp only [and_true]; omega) cert6
      · exact hR.refute er (z := [(1,3,1,1),(1,4,1,1),(2,4,1,1)])
              (by change 1 ≤ edges F U c 4 2 ∧ edges F U c 4 2 ≤ 1 ∧ 1 ≤ edges F U c 4 1 ∧ edges F U c 4 1 ≤ 1 ∧ 1 ≤ edges F U c 3 1 ∧ edges F U c 3 1 ≤ 1 ∧ True; simp only [and_true]; omega) cert2

lemma Dom.exclude21120 (h : Dom F U c) (e : singleCount F U c = vec 2 1 1 2 0) : False := by
  have hR := h.renumber 3 false
  have er := h.reversed 3 e (by funext x; fin_cases x <;> rfl)
  have b02 : edges F U c 0 2 ≤ 2 := bound_edges e 0 2
  have b13 : edges F U c 1 3 ≤ 2 := bound_edges e 1 3
  have r31 := rev_edge F U c 3 1
  have r20 := rev_edge F U c 2 0
  by_cases h020 : edges F U c 0 2 ≤ 0
  · by_cases h130 : edges F U c 1 3 ≤ 0
    · exact hR.refute er (z := [(0,2,0,0),(1,3,0,0)])
            (by change 0 ≤ edges F U c 3 1 ∧ edges F U c 3 1 ≤ 0 ∧ 0 ≤ edges F U c 2 0 ∧ edges F U c 2 0 ≤ 0 ∧ True; simp only [and_true]; omega) cert8
    · exact h.refute e (z := [(0,2,0,0),(1,3,1,2)])
            (by simp only [InBox,and_true]; omega) cert9
  · by_cases h130 : edges F U c 1 3 ≤ 0
    · exact hR.refute er (z := [(0,2,0,0),(1,3,1,2)])
            (by change 0 ≤ edges F U c 3 1 ∧ edges F U c 3 1 ≤ 0 ∧ 1 ≤ edges F U c 2 0 ∧ edges F U c 2 0 ≤ 2 ∧ True; simp only [and_true]; omega) cert9
    · exact hR.refute er (z := [(0,2,1,2),(1,3,1,2)])
            (by change 1 ≤ edges F U c 3 1 ∧ edges F U c 3 1 ≤ 2 ∧ 1 ≤ edges F U c 2 0 ∧ edges F U c 2 0 ≤ 2 ∧ True; simp only [and_true]; omega) cert10

lemma Dom.exclude21210 (h : Dom F U c) (e : singleCount F U c = vec 2 1 2 1 0) : False := by
  have b02 : edges F U c 0 2 ≤ 4 := bound_edges e 0 2
  have b13 : edges F U c 1 3 ≤ 1 := bound_edges e 1 3
  by_cases h020 : edges F U c 0 2 ≤ 0
  · exact h.refute e (z := [(0,2,0,0)])
          (by simp only [InBox,and_true]; omega) cert13
  · by_cases h130 : edges F U c 1 3 ≤ 0
    · exact h.refute e (z := [(0,2,1,4),(1,3,0,0)])
            (by simp only [InBox,and_true]; omega) cert11
    · exact h.refute e (z := [(0,2,1,4),(1,3,1,1)])
            (by simp only [InBox,and_true]; omega) cert12

lemma Dom.exclude22020 (h : Dom F U c) (e : singleCount F U c = vec 2 2 0 2 0) : False := by
  have hR := h.renumber 1 false
  have er := h.reversed 1 e (by funext x; fin_cases x <;> rfl)
  have b13 : edges F U c 1 3 ≤ 4 := bound_edges e 1 3
  by_cases h132 : edges F U c 1 3 ≤ 2
  · exact h.refute e (z := [(1,3,0,2)])
          (by simp only [InBox,and_true]; omega) cert14
  · exact hR.refute er (z := [(0,3,1,4)])
          (by change 1 ≤ edges F U c 1 3 ∧ edges F U c 1 3 ≤ 4 ∧ True; simp only [and_true]; omega) cert15

lemma Dom.exclude22101 (h : Dom F U c) (e : singleCount F U c = vec 2 2 1 0 1) : False := by
  exact h.refute e (z := []) True.intro cert16

lemma Dom.exclude22110 (h : Dom F U c) (e : singleCount F U c = vec 2 2 1 1 0) : False := by
  have b02 : edges F U c 0 2 ≤ 2 := bound_edges e 0 2
  have b13 : edges F U c 1 3 ≤ 2 := bound_edges e 1 3
  by_cases h020 : edges F U c 0 2 ≤ 0
  · by_cases h131 : edges F U c 1 3 ≤ 1
    · exact h.refute e (z := [(0,2,0,0),(1,3,0,1)])
            (by simp only [InBox,and_true]; omega) cert17
    · exact h.refute e (z := [(0,2,0,0),(1,3,2,2)])
            (by simp only [InBox,and_true]; omega) cert18
  · exact h.refute e (z := [(0,2,1,2)])
          (by simp only [InBox,and_true]; omega) cert19

lemma Dom.exclude22200 (h : Dom F U c) (e : singleCount F U c = vec 2 2 2 0 0) : False := by
  exact h.refute e (z := []) True.intro cert20

lemma Dom.exclude30210 (h : Dom F U c) (e : singleCount F U c = vec 3 0 2 1 0) : False := by
  have b03 : edges F U c 0 3 ≤ 3 := bound_edges e 0 3
  by_cases h031 : edges F U c 0 3 ≤ 1
  · exact h.refute e (z := [(0,3,0,1)])
          (by simp only [InBox,and_true]; omega) cert21
  · exact h.refute e (z := [(0,3,1,3)])
          (by simp only [InBox,and_true]; omega) cert22

lemma Dom.exclude30300 (h : Dom F U c) (e : singleCount F U c = vec 3 0 3 0 0) : False := by
  have hR := h.renumber 2 false
  have er := h.reversed 2 e (by funext x; fin_cases x <;> rfl)
  have b02 : edges F U c 0 2 ≤ 9 := bound_edges e 0 2
  have r20 := rev_edge F U c 2 0
  by_cases h025 : edges F U c 0 2 ≤ 5
  · exact hR.refute er (z := [(0,2,0,5)])
          (by change 0 ≤ edges F U c 2 0 ∧ edges F U c 2 0 ≤ 5 ∧ True; simp only [and_true]; omega) cert23
  · exact hR.refute er (z := [(0,2,1,9)])
          (by change 1 ≤ edges F U c 2 0 ∧ edges F U c 2 0 ≤ 9 ∧ True; simp only [and_true]; omega) cert24

lemma Dom.exclude31020 (h : Dom F U c) (e : singleCount F U c = vec 3 1 0 2 0) : False := by
  exact h.refute e (z := []) True.intro cert25

lemma Dom.exclude31101 (h : Dom F U c) (e : singleCount F U c = vec 3 1 1 0 1) : False := by
  exact h.refute e (z := []) True.intro cert26

lemma Dom.exclude31110 (h : Dom F U c) (e : singleCount F U c = vec 3 1 1 1 0) : False := by
  exact h.refute e (z := []) True.intro cert27

lemma Dom.exclude31200 (h : Dom F U c) (e : singleCount F U c = vec 3 1 2 0 0) : False := by
  exact h.refute e (z := []) True.intro cert28

lemma Dom.exclude32001 (h : Dom F U c) (e : singleCount F U c = vec 3 2 0 0 1) : False := by
  exact h.refute e (z := []) True.intro cert29

lemma Dom.exclude32010 (h : Dom F U c) (e : singleCount F U c = vec 3 2 0 1 0) : False := by
  exact h.refute e (z := []) True.intro cert30

lemma Dom.exclude32100 (h : Dom F U c) (e : singleCount F U c = vec 3 2 1 0 0) : False := by
  exact h.refute e (z := []) True.intro cert31

lemma Dom.exclude40110 (h : Dom F U c) (e : singleCount F U c = vec 4 0 1 1 0) : False := by
  exact h.refute e (z := []) True.intro cert32

lemma Dom.exclude40200 (h : Dom F U c) (e : singleCount F U c = vec 4 0 2 0 0) : False := by
  exact h.refute e (z := []) True.intro cert33

lemma Dom.exclude41001 (h : Dom F U c) (e : singleCount F U c = vec 4 1 0 0 1) : False := by
  exact h.refute e (z := []) True.intro cert34

lemma Dom.exclude41010 (h : Dom F U c) (e : singleCount F U c = vec 4 1 0 1 0) : False := by
  exact h.refute e (z := []) True.intro cert35

lemma Dom.exclude41100 (h : Dom F U c) (e : singleCount F U c = vec 4 1 1 0 0) : False := by
  exact h.refute e (z := []) True.intro cert36

lemma Dom.exclude50100 (h : Dom F U c) (e : singleCount F U c = vec 5 0 1 0 0) : False := by
  exact h.refute e (z := []) True.intro cert37

lemma Dom.exclude51000 (h : Dom F U c) (e : singleCount F U c = vec 5 1 0 0 0) : False := by
  exact h.refute e (z := []) True.intro cert38

lemma Dom.exclude60000 (h : Dom F U c) (e : singleCount F U c = vec 6 0 0 0 0) : False := by
  exact h.refute e (z := []) True.intro cert39

lemma Dom.special (h : Dom F U c) (a : largest (singleCount F U c) = true) :
    singleCount F U c = vec 4 2 0 0 0 ∨ singleCount F U c = vec 3 3 0 0 0 := by
  have b := h.catalog a
  simp only [gallery,List.mem_cons,List.not_mem_nil,or_false] at b
  replace b := b.resolve_left h.exclude21111
  replace b := b.resolve_left h.exclude21120
  replace b := b.resolve_left h.exclude21210
  replace b := b.resolve_left h.exclude22020
  replace b := b.resolve_left h.exclude22101
  replace b := b.resolve_left h.exclude22110
  replace b := b.resolve_left h.exclude22200
  replace b := b.resolve_left h.exclude30210
  replace b := b.resolve_left h.exclude30300
  replace b := b.resolve_left h.exclude31020
  replace b := b.resolve_left h.exclude31101
  replace b := b.resolve_left h.exclude31110
  replace b := b.resolve_left h.exclude31200
  replace b := b.resolve_left h.exclude32001
  replace b := b.resolve_left h.exclude32010
  replace b := b.resolve_left h.exclude32100
  replace b := b.resolve_left h.exclude40110
  replace b := b.resolve_left h.exclude40200
  replace b := b.resolve_left h.exclude41001
  replace b := b.resolve_left h.exclude41010
  replace b := b.resolve_left h.exclude41100
  replace b := b.resolve_left h.exclude50100
  replace b := b.resolve_left h.exclude51000
  replace b := b.resolve_left h.exclude60000
  exact b

/- The two remaining profiles have only two nonempty single
   classes, at adjacent indices. Read either end as the first one. -/
structure Strip (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U : Finset (Fin 23)) (c : Fin 5 → Fin 23) : Prop extends Dom F U c where
  z2 : singles F U c 2 = ∅
  z3 : singles F U c 3 = ∅
  z4 : singles F U c 4 = ∅

abbrev back (c : Fin 5 → Fin 23) := c ∘ orient 1 false

lemma twin_back (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (c : Fin 5 → Fin 23) (i : Fin 5) : twins F (back c) i = twins F c (1-i) := by
  ext x
  rw [mem_twins,mem_twins,and_comm]
  fin_cases i <;> rfl

lemma Strip.rev (h : Strip F U c) : Strip F U (back c) :=
  ⟨h.renumber 1 false,h.z4,h.z3,h.z2⟩

abbrev wing (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23) :=
  (twins F c 2).erase (c 2)

abbrev farWing (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23) :=
  (twins F c 4).erase (c 4)

lemma mirror (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23))
    (c : Fin 5 → Fin 23) :
    wing F (back c) = farWing F c ∧ farWing F (back c) = wing F c ∧
    twins F (back c) 2 = twins F c 4 ∧ twins F (back c) 4 = twins F c 2 ∧
    twins F (back c) 3 = twins F c 3 ∧ singles F U (back c) 0 = singles F U c 1 ∧
    singles F U (back c) 1 = singles F U c 0 ∧ back c 2 = c 4 ∧ back c 4 = c 2 := by
  have a : twins F (back c) 2 = twins F c 4 := twin_back F c 2
  have b : twins F (back c) 4 = twins F c 2 := twin_back F c 4
  exact ⟨by rw [wing,a]; rfl,by rw [farWing,b]; rfl,a,b,twin_back F c 3,rfl,rfl,rfl,rfl⟩

lemma Strip.sixCount (h : Strip F U c) :
    (singles F U c 0).card + (singles F U c 1).card = 6 := by
  have a := h.widthS
  simpa only [sum5,singleCount,h.z2,h.z3,h.z4,h.zero,card_empty,mul_zero,add_zero] using a

lemma Strip.counts (h : Strip F U c) :
    (twins F c 0).card = 1 ∧ (twins F c 1).card = 1 ∧
    (twins F c 2).card = (singles F U c 0).card + 1 ∧
    (twins F c 3).card = 7 ∧ (twins F c 4).card = (singles F U c 1).card + 1 := by
  have a := h.count 0
  have b := h.count 1
  have d := h.count 2
  have e := h.count 3
  have f := h.count 4
  have g := h.sixCount
  simp only [twinCount,h.zero,add_zero,singleCount,
    show (0:Fin 5)+2 = 2 by decide,show (1:Fin 5)+2 = 3 by decide,
    show (2:Fin 5)+2 = 4 by decide,show (3:Fin 5)+2 = 0 by decide,
    show (4:Fin 5)+2 = 1 by decide,show (0:Fin 5)-2 = 3 by decide,
    show (1:Fin 5)-2 = 4 by decide,show (2:Fin 5)-2 = 0 by decide,
    show (3:Fin 5)-2 = 1 by decide,show (4:Fin 5)-2 = 2 by decide,
    h.z2,h.z3,h.z4,card_empty] at a b d e f
  omega

lemma Strip.small (h : Strip F U c) :
    twins F c 0 = {c 0} ∧ twins F c 1 = {c 1} := by
  constructor
  · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (h.anchor 0))
      (by rw [card_singleton,h.counts.1])).symm
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (h.anchor 1))
    (by rw [card_singleton,h.counts.2.1])).symm

lemma Strip.wing_card (h : Strip F U c) : (wing F c).card = (singles F U c 0).card := by
  rw [wing,card_erase_of_mem (h.anchor 2),h.counts.2.2.1,Nat.add_sub_cancel]

lemma vacant (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (x : Fin 23) :
    hits F x ∅ = 0 := by simp [hits]

lemma empty_mass (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S : Finset (Fin 23)) :
    mass F S ∅ = 0 ∧ mass F ∅ S = 0 := by simp [mass,vacant]

lemma Strip.noneLeft (h : Strip F U c) (hx : x ∈ twins F c 2) :
    hits F x (singles F U c 1) = 0 :=
  h.szero hx (by decide) (by decide) (by decide)

lemma Strip.edgeCounts (h : Strip F U c) :
    mass F (twins F c 2) (singles F U c 0) = mass F (wing F c) (singles F U c 0) ∧
    mass F (twins F c 2) (singles F U c 1) = 0 ∧
    mass F (twins F c 4) (singles F U c 0) = 0 ∧
    mass F (twins F c 4) (singles F U c 1) = mass F (farWing F c) (singles F U c 1) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [mass,← add_sum_erase _ _ (h.anchor 2),h.single_at,if_neg (by decide),zero_add]
  · exact sum_eq_zero fun _ hx => h.noneLeft hx
  · exact sum_eq_zero fun _ hx => h.szero hx (by decide) (by decide) (by decide)
  rw [mass,← add_sum_erase _ _ (h.anchor 4),h.single_at,if_neg (by decide),zero_add]

lemma Strip.letter_budget (h : Strip F U c) :
    mass F (wing F c) (singles F U c 0) + mass F (twins F c 3) (singles F U c 0) +
      mass F (singles F U c 0) (singles F U c 1) + loss F (singles F U c 0) =
    7 * (singles F U c 0).card := by
  have a := h.budget (singles F U c 0)
  rw [sum5,sum5,h.small.1,h.small.2,h.edgeCounts.1,h.edgeCounts.2.2.1,h.noZ,h.z2,h.z3,h.z4,
    mass_zero F (h.sfree c 0),sym_mass F (singles F U c 1)] at a
  simp only [mass,sum_singleton,h.single_at,if_neg (show (1:Fin 5) ≠ 0 by decide),
    sum_empty,singleCount] at a
  rw [if_true] at a
  unfold mass
  omega

lemma Strip.outFee (h : Strip F U c) (hx : x ∈ twins F c 2) :
    missing F x (twins F c 3) = hits F x (singles F U c 0) + (8 - F.degree x) := by
  have a := h.identity hx
  have b : missing F x (twins F c (2-1)) = 0 := h.leftGap hx (by
    rw [show (2:Fin 5)+2 = 4 by decide,h.z4,vacant])
  rw [b,show (2:Fin 5)+1 = 3 by decide,show (2:Fin 5)+2 = 4 by decide,
    show (2:Fin 5)-2 = 0 by decide,h.z2,h.z4,h.noZ,vacant] at a
  simp only [missing,card_empty,Nat.zero_sub] at a
  unfold missing
  omega

lemma Strip.wingFee (h : Strip F U c) :
    (∑ x ∈ twins F c 2, missing F x (twins F c 3)) =
      mass F (wing F c) (singles F U c 0) + loss F (wing F c) := by
  have g : missing F (c 2) (twins F c 3) = 0 := by
    rw [h.outFee (h.anchor _),h.single_at,if_neg (by decide),h.deg]
  rw [← add_sum_erase _ _ (h.anchor 2),g,zero_add,mass,loss,← sum_add_distrib]
  exact sum_congr rfl fun _ hx => h.outFee (mem_erase.mp hx).2

lemma Strip.central_le (h : Strip F U c) (hx : x ∈ twins F c 3) :
    hits F x (singles F U c 0) ≤ missing F x (twins F c 2) := by
  have a := h.hallL hx
  simp only [h.z3, missing,card_empty,Nat.zero_sub,add_zero] at a
  exact a

lemma Strip.centralCost (h : Strip F U c) :
    mass F (twins F c 3) (singles F U c 0) ≤
      mass F (wing F c) (singles F U c 0) + loss F (wing F c) := by
  rw [← h.wingFee,gaps_equal]
  exact sum_le_sum fun _ hx => h.central_le hx

lemma Strip.middle (h : Strip F U c) :
    mass F (twins F c 3) (singles F U c 0) + mass F (twins F c 3) (singles F U c 1) +
      loss F (twins F c 3) = mass F (wing F c) (singles F U c 0) + loss F (wing F c) +
      (mass F (farWing F c) (singles F U c 1) + loss F (farWing F c)) := by
  have a := h.wingFee
  have b := h.rev.wingFee
  simp only [mirror F U c] at b
  rw [← a,← b,gaps_equal F (twins F c 2),gaps_equal F (twins F c 4),
    mass,mass,loss,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have e := h.identity hx
  have u : missing F x (singles F U c 3) = 0 := by rw [h.z3,missing,card_empty,Nat.zero_sub]
  rw [u,h.noZ,vacant,add_zero,add_zero] at e
  change missing F x (twins F c 2) + missing F x (twins F c 4) =
    8 - F.degree x + hits F x (singles F U c 0) + hits F x (singles F U c 1) at e
  omega

lemma Rim.erase_loss (h : Rim F U c) (i : Fin 5) :
    loss F (twins F c i) = loss F ((twins F c i).erase (c i)) := by
  rw [loss,← add_sum_erase _ _ (h.anchor i),h.deg,Nat.sub_self,zero_add]

lemma Strip.fee_total (h : Strip F U c) :
    loss F (wing F c) + loss F (farWing F c) + loss F (twins F c 3) +
      loss F (singles F U c 0) + loss F (singles F U c 1) ≤ 8 := by
  have a := h.fee univ
  rw [F.sum_degrees_eq_twice_card_edges,card_univ,Fintype.card_fin] at a
  have z : loss F ∅ = 0 := sum_empty
  have g : loss F univ = (∑ i, loss F (twins F c i)) + (∑ i, loss F (singles F U c i)) +
      loss F (noneOn F U) := h.decomposition _
  rw [sum5,sum5,h.z2,h.z3,h.z4,h.noZ,z,h.erase_loss 2,h.erase_loss 4] at g
  have v := h.size
  unfold wing farWing
  omega

lemma Strip.cap (h : Strip F U c) :
    mass F (wing F c) (singles F U c 0) + mass F (farWing F c) (singles F U c 1) +
      mass F (singles F U c 0) (singles F U c 1) + loss F (wing F c) +
      loss F (farWing F c) + loss F (singles F U c 0) + loss F (singles F U c 1) ≤ 25 := by
  have a := h.middle
  have b := h.fee_total
  have d := h.sixCount
  have t := h.letter_budget
  have u := h.rev.letter_budget
  simp only [mirror F U c] at u
  rw [sym_mass F (singles F U c 1) (singles F U c 0)] at u
  omega

lemma Strip.col (h : Strip F U c) :
    leaves F U = singles F U c 0 ∪ singles F U c 1 := by
  rw [h.leaf,← h.singlesAll 3]
  change singles F U c 3 ∪ (singles F U c 0 ∪ singles F U c 1) ∪
    (singles F U c 2 ∪ singles F U c 4) = _
  rw [h.z2,h.z3,h.z4,empty_union,empty_union,union_empty]

lemma Strip.sub (h : Strip F U c) : singles F U c 0 ⊆ leaves F U := by
  rw [h.col]; exact subset_union_left

lemma Strip.rest (h : Strip F U c) :
    leaves F U \ singles F U c 0 = singles F U c 1 := by
  rw [h.col]
  ext x
  rw [mem_sdiff,mem_union]
  have a : x ∈ singles F U c 1 → x ∉ singles F U c 0 :=
    fun p => disjoint_left.mp (h.ss (show (1:Fin 5) ≠ 0 by decide)) p
  tauto

lemma Strip.tip (h : Strip F U c) :
    mass F (twins F c 0) (singles F U c 1) = 0 ∧
    mass F (twins F c 1) (singles F U c 0) = 0 ∧
    mass F (twins F c 1) (twins F c 2) = (singles F U c 0).card + 1 ∧
    mass F (twins F c 0) (twins F c 1) = 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [h.small.1,mass,sum_singleton,h.single_at,if_neg (by decide)]
  · rw [h.small.2,mass,sum_singleton,h.single_at,if_neg (by decide)]
  · rw [h.small.2,mass,sum_singleton,h.double_at,if_pos (by decide),twinCount,h.counts.2.2.1]
  rw [h.small.1,mass,sum_singleton,h.double_at,if_pos (by decide),twinCount,h.counts.2.1]

lemma Strip.cost4 (h : Strip F U c) :
    (∑ i, ∑ x ∈ twins F c i, here F U (singles F U c 0) 4 i x) =
    mass F (wing F c) (singles F U c 0) + mass F (twins F c 3) (singles F U c 1) := by
  unfold here
  rw [sum5,h.rest]
  change mass F (twins F c 0) (singles F U c 1) +
    (mass F (twins F c 1) (singles F U c 0) + (mass F (twins F c 2) (singles F U c 0) +
      (mass F (twins F c 3) (singles F U c 1) + mass F (twins F c 4) (singles F U c 0)))) = _
  rw [h.tip.1,h.tip.2.1,h.edgeCounts.1,h.edgeCounts.2.2.1,add_zero,zero_add,zero_add]

abbrev bonus (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S : Finset (Fin 23)) (x : Fin 23) :=
  2 * (hits F x S + 1) - F.degree x

lemma Strip.cut4 (h : Strip F U c) :
    19 + (∑ x ∈ wing F c, bonus F (singles F U c 0) x) ≤
    (singles F U c 0).card + mass F (wing F c) (singles F U c 0) +
      mass F (twins F c 3) (singles F U c 1) := by
  have a := h.savings (i := 2) (l := 1) 4 h.sub (Or.inr ⟨rfl,rfl⟩)
  rw [h.cost4,h.rest,show (4:Fin 5)+2 = 1 by decide,show (4:Fin 5)-2 = 2 by decide,
    h.tip.2.2.1,mass_zero F (h.sfree c 0),mass_zero F (h.sfree c 1)] at a
  have b : (∑ x ∈ wing F c, bonus F (singles F U c 0) x) ≤
      ∑ x ∈ twins F c 2, saving F (singles F U c 0) (twins F c 1) x := by
    refine le_trans ?_ (sum_sub_le (I := wing F c) (erase_subset _ _))
    apply sum_le_sum
    intro x hx
    have d := (mem_twins.mp (mem_erase.mp hx).2).1
    have p : 0 < hits F x (twins F c 1) := force_positive F (h.anchor 1) d
    unfold bonus saving
    omega
  omega

lemma Strip.cost3 (h : Strip F U c) :
    (∑ i, ∑ x ∈ twins F c i, here F U ∅ 3 i x) =
    mass F (wing F c) (singles F U c 0) + mass F (farWing F c) (singles F U c 1) := by
  unfold here
  rw [sum5,sdiff_empty]
  change mass F (twins F c 0) ∅ + (mass F (twins F c 1) ∅ + (mass F (twins F c 2) (leaves F U) +
      (mass F (twins F c 3) ∅ + mass F (twins F c 4) (leaves F U)))) = _
  rw [h.col,mass_join' F _ (h.ss (by decide)),mass_join' F _ (h.ss (by decide))]
  simp only [empty_mass,h.edgeCounts,zero_add,add_zero]

lemma Strip.cut3 (h : Strip F U c) :
    19 ≤ mass F (wing F c) (singles F U c 0) + mass F (farWing F c) (singles F U c 1) +
      mass F (singles F U c 0) (singles F U c 1) := by
  have a := h.min_cost (h.complement 3 (empty_subset _))
  rw [h.cost 3 (empty_subset _),h.cost3,sdiff_empty,(empty_mass F ∅).1,h.col,
    edge_split F (h.ss (by decide)),mass_zero F (h.sfree c 0),mass_zero F (h.sfree c 1),
    show (3:Fin 5)+2 = 0 by decide,show (3:Fin 5)-2 = 1 by decide,h.tip.2.2.2] at a
  omega

lemma Strip.cost0 (h : Strip F U c) :
    (∑ i, ∑ x ∈ twins F c i, here F U (singles F U c 1) 0 i x) =
    mass F (twins F c 3) (singles F U c 1) := by
  have a := h.rev.rest
  simp only [mirror F U c] at a
  unfold here
  rw [sum5,a]
  change mass F (twins F c 0) (singles F U c 1) +
    (mass F (twins F c 1) (singles F U c 0) + (mass F (twins F c 2) (singles F U c 1) +
      (mass F (twins F c 3) (singles F U c 1) + mass F (twins F c 4) (singles F U c 0)))) = _
  rw [h.tip.1,h.tip.2.1,h.edgeCounts.2.1,h.edgeCounts.2.2.1,add_zero,zero_add,zero_add,zero_add]

lemma Strip.cut0 (h : Strip F U c) :
    20 + (∑ x ∈ twins F c 3, saving F (singles F U c 1) (twins F c 2) x) +
      mass F (wing F c) (singles F U c 0) + loss F (wing F c) ≤
    ((singles F U c 0).card + 1) * 7 + mass F (twins F c 3) (singles F U c 1) := by
  have a := h.rev.rest
  have b := h.rev.sub
  simp only [mirror F U c] at a b
  have d := h.savings (i := 3) (l := 2) 0 b (Or.inr ⟨rfl,rfl⟩)
  rw [h.cost0,a,show (0:Fin 5)+2 = 2 by decide,show (0:Fin 5)-2 = 3 by decide,
    mass_zero F (h.sfree c 1),mass_zero F (h.sfree c 0)] at d
  have e := gaps_sum F (twins F c 2) (twins F c 3)
  rw [h.wingFee,h.counts.2.2.1,h.counts.2.2.2.1] at e
  omega

lemma Strip.active (h : Strip F U c) (hx : x ∈ wing F c) :
    0 < hits F x (singles F U c 0) := by
  obtain ⟨n,d⟩ := mem_erase.mp hx
  by_contra! p
  let S := twins F c 4 ∪ singles F U c 0
  have f : indep F S := by
    refine join_free (h.dfree _ 4) (h.sfree _ 0) (fun u hu => ?_)
    exact (zero_iff _ _ _).mp (h.szero hu (by decide) (by decide) (by decide))
  have g : ∀ y ∈ twins F c 2, hits F y (singles F U c 0) = 0 →
      ∀ z ∈ S, ¬ F.Adj y z := by
    intro y hy q z hz
    rcases mem_union.mp hz with t|t
    · exact common_free h.tf (mem_twins.mp hy).2.symm (mem_twins.mp t).1.symm
    exact (zero_iff _ _ _).mp q _ t
  have k : ∀ y ∈ twins F c 2, y ∉ S := by
    intro y hy m
    rcases mem_union.mp m with t|t
    · exact disjoint_left.mp (h.dd (show (2:Fin 5) ≠ 4 by decide)) hy t
    exact disjoint_left.mp (h.ds _ _) hy t
  have j := indep_add f (g _ (h.anchor _) (by rw [h.single_at,if_neg (by decide)]))
  have l : ∀ z ∈ insert (c 2) S, ¬ F.Adj x z := by
    intro z hz
    rcases mem_insert.mp hz with rfl|e
    · exact h.dfree _ _ _ d _ (h.anchor _)
    exact g _ d (Nat.eq_zero_of_le_zero p) _ e
  have t := h.width _ (indep_add j l)
  have nx : x ∉ insert (c 2) S := by rw [mem_insert]; exact not_or.mpr ⟨n,k _ d⟩
  rw [card_insert_of_notMem nx,card_insert_of_notMem (k _ (h.anchor _)),
    card_union_of_disjoint (h.ds _ _),h.counts.2.2.2.2] at t
  have := h.sixCount
  omega

lemma square_edge {a b : ℕ} (p : 0 < a) (e : (a+b)^2 ≤ a^2+b^2) : b = 0 := by
  have k : (a+b)^2 = a^2 + b^2 + 2*(a*b) := by ring
  by_contra! g
  have := Nat.mul_pos p (Nat.pos_of_ne_zero g)
  omega

lemma Strip.full (h : Strip F U c) (hx : x ∈ wing F c) (d : F.degree x = 8) :
    hits F x (singles F U c 0) = (singles F U c 0).card := by
  have t := (mem_erase.mp hx).2
  have u := h.outFee t
  rw [d,Nat.sub_self,add_zero] at u
  have v := h.leftGap t (by rw [show (2:Fin 5)+2 = 4 by decide,h.z4,vacant])
  have e : missing F x (singles F U c 2) = hits F x (noneOn F U) := by
    rw [h.z2,h.noZ,missing,card_empty,Nat.zero_sub,vacant]
  have z := h.optimal t d e
  rw [show (2:Fin 5)+2 = 4 by decide,show (2:Fin 5)-2 = 0 by decide,
    show (2:Fin 5)+1 = 3 by decide,u,v,add_zero,singleCount,h.z4,
    show missing F x ∅ = 0 from Nat.zero_sub _,card_empty,zero_add,zero_pow (by decide),zero_add] at z
  have a := missing_sum F x (singles F U c 0)
  rw [add_comm] at a
  change (singles F U c 0).card^2 ≤ _ at z
  have g := square_edge (h.active hx) (b := missing F x (singles F U c 0)) (by rw [a]; exact z)
  omega

def lowWing (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (c : Fin 5 → Fin 23) :=
  ∀ x ∈ wing F c, F.degree x < 8

lemma Strip.many (h : Strip F U c)
    (a : (singles F U c 0).card ≠ 3 ∨ lowWing F c) :
    19 ≤ 3 * (singles F U c 0).card + mass F (twins F c 3) (singles F U c 1) := by
  have b : mass F (wing F c) (singles F U c 0) ≤
      ∑ x ∈ wing F c, (bonus F (singles F U c 0) x + 2) := by
    refine sum_le_sum (fun x hx => ?_)
    have d := h.top x
    unfold bonus
    by_cases v : F.degree x = 8
    · have t := h.full hx v
      have n := a.resolve_right (fun g => (g _ hx).ne v)
      omega
    omega
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,h.wing_card] at b
  have := h.cut4
  omega

lemma Strip.low_fee (h : Strip F U c) (a : lowWing F c) :
    (singles F U c 0).card ≤ loss F (wing F c) := by
  rw [← h.wing_card,← mul_one (wing F c).card]
  exact floor_sum (f := fun x => 8 - F.degree x) fun x hx => by have := a _ hx; omega

lemma Strip.limit (h : Strip F U c) :
    mass F (wing F c) (singles F U c 0) ≤ (singles F U c 0).card ^ 2 := by
  rw [sq,← h.wing_card]
  exact (mass_le F _ _).trans (by rw [h.wing_card])

lemma Strip.losses (h : Strip F U c) :
    loss F (wing F c) + loss F (farWing F c) ≤ 6 := by
  have := h.cap
  have := h.cut3
  omega

lemma Strip.close (h : Strip F U c) (b : loss F (singles F U c 0) = 0)
    (a : mass F (singles F U c 0) (singles F U c 1) <
      (singles F U c 0).card * (singles F U c 1).card) : lowWing F c := by
  intro x hx
  by_contra! p
  have d := le_antisymm (h.top _) p
  have e := full_hits.mp (h.full hx d)
  have z (y : Fin 23) : hits F y (noneOn F U) = 0 := by rw [h.noZ,vacant]
  apply not_le_of_gt a
  refine floor_sum (fun y hy => ?_)
  have v := h.detour_all (l := 1) (Or.inl ⟨rfl,rfl⟩) hy (mem_erase.mp hx).2
    (e _ hy).symm d (no_loss b h.top hy)
  rw [z,z,zero_add,add_zero] at v
  exact v

lemma Strip.uneven (h : Strip F U c)
    (s : (singles F U c 0).card = 4) (t : (singles F U c 1).card = 2) : False := by
  have a := h.letter_budget
  have b := h.rev.letter_budget
  have d := h.many (Or.inl (by omega))
  have e := h.rev.cut4
  have f := h.cut3
  have g := h.rev.centralCost
  have k := h.rev.limit
  simp only [mirror F U c] at b e g k
  rw [sym_mass F (singles F U c 1) (singles F U c 0)] at b
  rw [t] at k
  have p := h.close (by omega) (by rw [s,t]; omega)
  have := h.low_fee p
  have := h.losses
  omega

lemma Strip.shared_center (h : Strip F U c)
    (hu : u ∈ singles F U c 0) (hv : v ∈ singles F U c 1)
    (a : F.Adj u z) (b : F.Adj v z) : z ∈ twins F c 3 := by
  rcases h.split z with ⟨i,p⟩|⟨i,p⟩|p
  · have d : i = 3 :=
      (show ∀ j : Fin 5, (0 = j ∨ 0 = j+2 ∨ 0 = j-2) →
        (1 = j ∨ 1 = j+2 ∨ 1 = j-2) → j = 3 by decide)
          _ (h.ds_edge p hu a.symm) (h.ds_edge p hv b.symm)
    exact d ▸ p
  · have e := (mem_trace.mp p).2
    rw [← h.leaf,h.col] at e
    rcases mem_union.mp e with f|f
    · exact False.elim (h.sfree c 0 u hu z f a)
    exact False.elim (h.sfree c 1 v hv z f b)
  rw [h.noZ] at p
  exact False.elim (notMem_empty _ p)

lemma Dom.touches (h : Dom F U c) (p : pent F A) (z : Fin 23) : 0 < hits F z A := by
  have a := (h.best A p).1
  rw [h.zero] at a
  have d := card_eq_zero.mp (Nat.eq_zero_of_le_zero a)
  by_contra! e
  have f : z ∈ noneOn F A := mem_filter.mpr ⟨mem_univ _,Nat.eq_zero_of_le_zero e⟩
  rw [d] at f
  exact notMem_empty _ f

lemma Strip.twoHigh (h : Strip F U c)
    (hx : x ∈ wing F c) (hy : y ∈ farWing F c) (d : F.degree x = 8) (e : F.degree y = 8) :
    (singles F U c 0).card * (singles F U c 1).card ≤ mass F (singles F U c 0) (singles F U c 1) := by
  have r : hits F y (singles F U c 1) = (singles F U c 1).card := by
    have t := h.rev.full (x := y)
    simp only [mirror F U c] at t
    exact t hy e
  obtain ⟨a,b⟩ := mem_twins.mp (mem_erase.mp hx).2
  obtain ⟨f,g⟩ := mem_twins.mp (mem_erase.mp hy).2
  have p := five_high h.tf (h.deg 0) (h.deg 1) d (h.deg 3) e (h.step 0) a.symm b f.symm g
  apply floor_sum
  intro u hu
  apply le_of_eq
  symm
  apply full_hits.mpr
  intro v hv
  by_contra q
  have k : u ≠ v := fun l => disjoint_left.mp (h.ss (show (0:Fin 5) ≠ 1 by decide)) hu (l.symm ▸ hv)
  obtain ⟨z,zu,zv⟩ := h.sat u v k q
  have hz := h.shared_center hu hv zu zv
  have hzx : ¬ F.Adj z x := common_free h.tf zu (full_hits.mp (h.full hx d) _ hu).symm
  have hzy : ¬ F.Adj z y := common_free h.tf zv (full_hits.mp r _ hv).symm
  obtain ⟨w,hw,sw⟩ := has_hit.mp (h.touches p z)
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl
  · exact (show ¬ ((0:Fin 5) = 3-1 ∨ (0:Fin 5) = 3+1) by decide) ((h.adj hz).mp sw)
  · exact (show ¬ ((1:Fin 5) = 3-1 ∨ (1:Fin 5) = 3+1) by decide) ((h.adj hz).mp sw)
  · exact hzx sw
  · exact (show ¬ ((3:Fin 5) = 3-1 ∨ (3:Fin 5) = 3+1) by decide) ((h.adj hz).mp sw)
  exact hzy sw

abbrev touched (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S A : Finset (Fin 23)) :=
  S.filter (fun x => 0 < hits F x A)

lemma on_support (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S A : Finset (Fin 23)) :
    mass F S A = mass F (touched F S A) A := by
  apply Eq.symm
  exact sum_subset (filter_subset _ _) (fun _ hx n => Nat.eq_zero_of_le_zero
    (not_lt.mp (fun t => n (mem_filter.mpr ⟨hx,t⟩))))

lemma support_small (h : Base F U) (x : Fin 23) (f : hits F x S = S.card)
    (A : Finset (Fin 23)) : (touched F A S).card ≤ missing F x A := by
  rw [← missing_card]
  apply card_le_card
  intro y hy
  obtain ⟨v,e⟩ := mem_filter.mp hy
  obtain ⟨z,t,g⟩ := has_hit.mp e
  exact mem_sdiff.mpr ⟨v,fun p => common_free h.tf (full_hits.mp f _ t).symm g.symm
    (mem_trace.mp p).1⟩

lemma Strip.tally (h : Strip F U c) (hx : x ∈ wing F c)
    (full : hits F x (singles F U c 0) = (singles F U c 0).card) :
    (touched F (twins F c 3) (singles F U c 0)).card ≤
      (singles F U c 0).card + (8 - F.degree x) := by
  have a := support_small h.toBase x full (twins F c 3)
  rwa [h.outFee (mem_erase.mp hx).2,full] at a

structure Balanced (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U : Finset (Fin 23)) (c : Fin 5 → Fin 23) : Prop extends Strip F U c where
  left : (singles F U c 0).card = 3
  right : (singles F U c 1).card = 3

lemma Balanced.mirrorStrip (h : Balanced F U c) : Balanced F U (back c) :=
  ⟨h.rev,h.right,h.left⟩

lemma Balanced.facts (h : Balanced F U c) :
    7 ≤ mass F (wing F c) (singles F U c 0) ∧
    1 ≤ mass F (singles F U c 0) (singles F U c 1) ∧
    mass F (singles F U c 0) (singles F U c 1) ≤ 5 := by
  have a := h.left
  have b := h.right
  have d := h.cut4
  have e := h.rev.cut4
  have f := h.cut3
  have g := h.letter_budget
  have k := h.rev.letter_budget
  have m := h.limit
  have n := h.rev.limit
  simp only [mirror F U c] at e k n
  rw [sym_mass F (singles F U c 1) (singles F U c 0)] at k
  rw [a] at m
  rw [b] at n
  omega

lemma Balanced.low_side (h : Balanced F U c) : lowWing F c := by
  intro x hx
  by_contra! p
  have d := le_antisymm (h.top _) p
  have a := h.tally hx (h.full hx d)
  have b := mass_le F (touched F (twins F c 3) (singles F U c 0)) (singles F U c 0)
  rw [← on_support,h.left] at b
  have s := h.left
  have t := h.right
  have g : lowWing F (back c) := by
    intro y hy
    rw [(mirror F U c).1] at hy
    by_contra! q
    have e := h.twoHigh hx hy d (le_antisymm (h.top _) q)
    rw [s,t] at e
    have := h.facts.2.2
    omega
  have v := h.rev.many (Or.inr g)
  simp only [mirror F U c] at v
  omega

lemma Balanced.tight (h : Balanced F U c) :
    loss F (wing F c) = 3 ∧
    10 ≤ mass F (twins F c 3) (singles F U c 1) ∧
    (mass F (singles F U c 0) (singles F U c 1) ≤ 1 →
      11 ≤ mass F (twins F c 3) (singles F U c 1)) ∧
    (∑ x ∈ twins F c 3, saving F (singles F U c 1) (twins F c 2) x) ≤ 7 := by
  have a := h.low_fee h.low_side
  have b := h.rev.low_fee h.mirrorStrip.low_side
  have d := h.many (Or.inr h.low_side)
  have f := h.rev.letter_budget
  have g := h.rev.limit
  have k := h.cap
  have l := h.cut3
  have p := h.cut0
  have m := h.left
  have n := h.right
  simp only [mirror F U c] at b f g
  rw [sym_mass F (singles F U c 1) (singles F U c 0)] at f
  rw [n] at g
  omega

lemma Balanced.seven (h : Balanced F U c) (hx : x ∈ wing F c) : F.degree x = 7 := by
  have a : ((wing F c).erase x).card * 1 ≤ loss F ((wing F c).erase x) := by
    refine floor_sum (f := fun z => 8 - F.degree z) (fun z hz => ?_)
    have b := h.low_side _ (mem_erase.mp hz).2
    omega
  rw [card_erase_of_mem hx,h.wing_card,h.left] at a
  have b := h.tight.1
  unfold loss at b a
  rw [← add_sum_erase _ _ hx] at b
  have := h.low_side _ hx
  omega

lemma Balanced.small_support (h : Balanced F U c) :
    (touched F (twins F c 3) (singles F U c 0)).card ≤ 4 := by
  have a : ∃ x ∈ wing F c, hits F x (singles F U c 0) = (singles F U c 0).card := by
    by_contra! p
    have d : mass F (wing F c) (singles F U c 0) ≤ (wing F c).card * 2 := by
      refine cap_sum (fun x hx => ?_)
      have b := hits_le F x (singles F U c 0)
      have := p _ hx
      have := h.left
      omega
    rw [h.wing_card,h.left] at d
    have := h.facts.1
    omega
  obtain ⟨x,b,e⟩ := a
  have g := h.tally b e
  rw [h.left,h.seven b] at g
  exact g

lemma support_mass (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S A : Finset (Fin 23)) :
    mass F S A ≤ (touched F S A).card * (touched F A S).card := by
  have a : mass F S A = mass F S (touched F A S) := by
    rw [sym_mass,on_support F A S,sym_mass F (touched F A S) S]
  have b : touched F S (touched F A S) ⊆ touched F S A := by
    intro x hx
    obtain ⟨e,g⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨e,g.trans_le (hit_mono F (filter_subset _ _))⟩
  rw [a,on_support]
  exact (mass_le F _ _).trans (Nat.mul_le_mul_right _ (card_le_card b))

/- To account for the final cut let a touched single class
   contribute three slots. A vacant slot is counted only in a
   touched class. This avoids naming the individual letters. -/
def flag (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S : Finset (Fin 23)) (x : Fin 23) :=
  if 0 < hits F x S then 1 else 0

def unused (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S : Finset (Fin 23)) (x : Fin 23) :=
  3 * flag F S x - hits F x S

lemma flag_count (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (A S : Finset (Fin 23)) :
    (∑ x ∈ A, flag F S x) = (touched F A S).card := sum_top

lemma Balanced.vacancies (h : Balanced F U c) :
    (∑ x ∈ twins F c 3, unused F (singles F U c 0) x) +
      mass F (twins F c 3) (singles F U c 0) ≤ 12 := by
  have a : (∑ x ∈ twins F c 3, unused F (singles F U c 0) x) +
      mass F (twins F c 3) (singles F U c 0) =
      3 * ∑ x ∈ twins F c 3, flag F (singles F U c 0) x := by
    rw [mass,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun x _ => Nat.sub_add_cancel ?_
    have b := hits_le F x (singles F U c 0)
    rw [h.left] at b
    unfold flag
    split <;> omega
  rw [a,flag_count]
  have := h.small_support
  omega

lemma Balanced.shares (h : Balanced F U c) (hx : x ∈ twins F c 3) :
    2 * hits F x (singles F U c 1) ≤ saving F (singles F U c 1) (twins F c 2) x +
      missing F x (twins F c 2) + hits F x (singles F U c 0) := by
  have a := h.identity hx
  have b := h.rev.central_le (x := x)
  simp only [mirror F U c] at b
  have p := b hx
  rw [show (3:Fin 5)-1 = 2 by decide,show (3:Fin 5)+1 = 4 by decide,h.z3,h.noZ,vacant,
    show (3:Fin 5)+2 = 0 by decide,show (3:Fin 5)-2 = 1 by decide,
    show missing F x ∅ = 0 from Nat.zero_sub _] at a
  have d := missing_sum F x (twins F c 2)
  rw [h.counts.2.2.1,h.left] at d
  have := h.top x
  unfold saving
  omega

lemma Balanced.saves (h : Balanced F U c) (hx : x ∈ twins F c 3)
    {w : ℕ} (a : (w = 2 ∧ 2 ≤ (touched F (singles F U c 0) (singles F U c 1)).card) ∨
      (w = 6 ∧ 1 ≤ (touched F (singles F U c 0) (singles F U c 1)).card)) :
    6 * hits F x (singles F U c 1) ≤
    12 * flag F (singles F U c 1) x + saving F (singles F U c 1) (twins F c 2) x +
    w * unused F (singles F U c 0) x := by
  have g := hits_le F x (singles F U c 1)
  rw [h.right] at g
  unfold flag
  by_cases e : hits F x (singles F U c 1) = 3
  · have d := support_small h.toBase x (e.trans h.right.symm) (singles F U c 0)
    have t := missing_sum F x (singles F U c 0)
    rw [h.left] at t
    have m := h.hasLeft hx
    rw [twinCount,show (3:Fin 5)-1 = 2 by decide,h.counts.2.2.1,h.left] at m
    have k := h.shares hx
    rw [if_pos (by omega)]
    by_cases v : hits F x (singles F U c 0) = 0
    · have r := h.leftGap hx (by rwa [show (3:Fin 5)+2 = 0 by decide])
      rw [show (3:Fin 5)-1 = 2 by decide] at r
      omega
    unfold unused flag
    rw [if_pos (by omega)]
    rcases a with ⟨rfl,z⟩|⟨rfl,z⟩ <;> omega
  split <;> omega

lemma Balanced.oriented (h : Balanced F U c)
    {w : ℕ} (a : (w = 2 ∧ 2 ≤ (touched F (singles F U c 0) (singles F U c 1)).card) ∨
      (w = 6 ∧ 1 ≤ (touched F (singles F U c 0) (singles F U c 1)).card)) :
    6 * mass F (twins F c 3) (singles F U c 1) ≤
      55 + w * (∑ x ∈ twins F c 3, unused F (singles F U c 0) x) := by
  have b := sum_le_sum (s := twins F c 3) fun _ hx => h.saves hx a
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,flag_count] at b
  have g := h.mirrorStrip.small_support
  simp only [mirror F U c] at g
  have := h.tight.2.2.2
  unfold mass
  omega

lemma Balanced.sparse (h : Balanced F U c) :
    (touched F (singles F U c 0) (singles F U c 1)).card ≤ 1 := by
  by_contra! p
  have g := h.oriented (w := 2) (Or.inl ⟨rfl,p⟩)
  have f := h.vacancies
  have a := h.tight.2.1
  have b := h.mirrorStrip.tight.2.1
  simp only [mirror F U c] at b
  omega

lemma Balanced.absurd (h : Balanced F U c) : False := by
  have a := h.sparse
  have b := h.mirrorStrip.sparse
  simp only [mirror F U c] at b
  have e := support_mass F (singles F U c 0) (singles F U c 1)
  have s := e.trans (Nat.mul_le_mul a b)
  have t := e.trans (Nat.mul_le_mul_left _ b)
  rw [mul_one] at t
  have g := h.oriented (w := 6) (Or.inr ⟨rfl,h.facts.2.1.trans t⟩)
  have f := h.vacancies
  have u := h.tight.2.2.1 s
  have v := h.mirrorStrip.tight.2.2.1
  simp only [mirror F U c] at v
  rw [sym_mass F (singles F U c 1) (singles F U c 0)] at v
  have := v s
  omega

lemma Dom.strip (h : Dom F U c) {a b : ℕ} (e : singleCount F U c = vec a b 0 0 0) :
    Strip F U c ∧ (singles F U c 0).card = a ∧ (singles F U c 1).card = b := by
  exact ⟨⟨h,card_eq_zero.mp (congrFun e 2),card_eq_zero.mp (congrFun e 3),
    card_eq_zero.mp (congrFun e 4)⟩,congrFun e 0,congrFun e 1⟩

lemma solve : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro F inst U cyc Z W sq tf sat top cut cap size _max low cy best six rule zero
  have g : Base F U := ⟨tf,sat,top,cut,cap,size,low,cy,best,six,rule⟩
  obtain ⟨c,h⟩ := g.order
  have d : Dom F U c := ⟨h,zero⟩
  obtain ⟨k,p,b⟩ := d.maximal
  rcases p.special b with e|e
  · obtain ⟨r,s,t⟩ := p.strip e
    exact r.uneven s t
  obtain ⟨r,s,t⟩ := p.strip e
  exact Balanced.absurd ⟨r,s,t⟩

end CircletCase

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := CircletCase.solve
