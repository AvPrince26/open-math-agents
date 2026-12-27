import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382630
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381822

/- On the fourteen rows outside the independent nine-set, a support of
   size six determines a tight pair of complementary three-rows, unless
   a two-row is present. In the latter case remove both of its columns
   at once. Equal three-row supports lead to a ten-edge graph where a
   final cut moves three columns together. -/
open Finset
namespace ProfileCase

open SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1
variable {F : SimpleGraph (Fin 23)} [DecidableRel F.Adj] {A C B H S T U V X Y R K P Q D W I J Z : Finset (Fin 23)} {L : ℕ} {u v x y z : Fin 23}

/- The columns form an independent nine-set A. The other fourteen vertices
   are rows. We count incidences with finite sets in either direction. -/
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

structure Frame (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) (L : ℕ) : Prop where
  tf : F.CliqueFree 3
  sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z
  top : ∀ x, F.degree x ≤ 8
  cut : ∀ S : Finset (Fin 23), mass F S Sᶜ + 20 ≤ F.edgeFinset.card
  edges : F.edgeFinset.card = 88
  ca : A.card = 9
  ai : indep F A
  deficit : L = loss F Aᶜ
  row : ∀ x ∈ Aᶜ, 1 ≤ hits F x Aᶜ ∧ 2 ≤ hits F x A ∧
    (hits F x A = 2 → F.degree x + L = 8)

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

lemma Frame.budget (h : Frame F A L) :
    (∑ x ∈ A, F.degree x) = 64 + L ∧ mass F Aᶜ A = 64 + L ∧ L ≤ 4 := by
  obtain ⟨a,b,c⟩ := nine_budget F h.top A h.ca h.ai h.cut L h.deficit
  rw [h.edges] at a c
  change mass F Aᶜ A = _ at b
  omega

lemma Frame.rows (h : Frame F A L) : Aᶜ.card = 14 := by
  rw [card_compl,Fintype.card_fin,h.ca]

lemma Frame.internal (h : Frame F A L) : mass F Aᶜ Aᶜ + 2 * L = 48 := by
  have q : mass F Aᶜ A + mass F Aᶜ Aᶜ + loss F Aᶜ = Aᶜ.card * 8 := by
    unfold mass loss
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply trace_sum
    intro x _
    rw [splits]
    exact Nat.add_sub_of_le (h.top x)
  rw [← h.deficit,h.rows,h.budget.2.1] at q
  omega

lemma Frame.dsum (h : Frame F A L) (S : Finset (Fin 23)) :
    (∑ x ∈ S, F.degree x) + loss F S = 8 * S.card := by
  unfold loss
  rw [← sum_add_distrib, mul_comm]
  exact trace_sum fun i _ => Nat.add_sub_of_le (h.top i)

lemma Frame.iweight (h : Frame F A L) (si : indep F S) :
    8 * S.card ≤ 68 + loss F S := by
  have ub := independent_cap F h.cut S si
  rw [h.edges] at ub
  have := h.dsum S
  omega

lemma Frame.full_cap (h : Frame F A L) (si : indep F S)
    (w : ∀ i ∈ S, F.degree i = 8) : S.card ≤ 8 := by
  have ub := independent_cap F h.cut S si
  rw [h.edges,trace_sum w] at ub
  omega

lemma Frame.charge (h : Frame F A L) (sub : T ⊆ Aᶜ) (ua : U ⊆ A) :
    L + 8 * T.card + 2 * mass F T U ≤
      4 + loss F T + (∑ z ∈ U, F.degree z) + 2 * mass F T A + mass F T T := by
  have q := move_bound F A h.ai h.cut U T ua (column_side sub)
  rw [h.budget.1,h.edges,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at q
  have b := h.dsum T
  unfold mass hits
  omega

lemma Frame.gain (h : Frame F A L) (sub : T ⊆ Aᶜ) :
    L + 8 * T.card ≤ 4 + loss F T + 2 * mass F T A + mass F T T := by
  have q := h.charge sub (empty_subset _)
  have e : mass F T ∅ = 0 := by simp [mass,hits]
  rw [e,sum_empty] at q
  omega

lemma Frame.lcost (h : Frame F A L) (sub : T ⊆ Aᶜ) :
    loss F T ≤ L := by
  rw [h.deficit]
  exact sum_sub_le sub

lemma Frame.balance (h : Frame F A L) (sub : T ⊆ Aᶜ) (tight : loss F T = L)
    (hx : x ∈ Aᶜ \ T) : F.degree x = 8 := by
  apply no_loss _ h.top hx
  have d : loss F (Aᶜ \ T) + loss F T = loss F Aᶜ := sum_sdiff sub
  rw [tight,← h.deficit] at d
  omega

lemma Frame.link (h : Frame F A L) (e : F.Adj x y) :
    hits F x A + hits F y A ≤ 9 := by
  rw [← h.ca]
  exact separate_supports F h.tf A e

lemma Frame.contact (h : Frame F A L) (hx : x ∈ Aᶜ) :
    ∃ y ∈ Aᶜ, F.Adj x y := by
  obtain ⟨z,hz,ez⟩ := hit_edge F (h.row x hx).1
  exact ⟨z,hz,(F.mem_neighborFinset _ _).mp ez⟩

lemma Frame.ceiling (h : Frame F A L) (hx : x ∈ Aᶜ) :
    hits F x A ≤ 7 := by
  obtain ⟨y,hy,e⟩ := h.contact hx
  have := h.link e
  have := (h.row y hy).2.1
  omega

/- In the row graph a nonedge with disjoint supports must have a
   common neighbor disjoint from both. This also handles two twins. -/
lemma Frame.outside (h : Frame F A L) (hx : x ≠ y)
    (miss : ¬ F.Adj x y) (d : Disjoint (traceOn F x A) (traceOn F y A)) :
    ∃ z ∈ Aᶜ, F.Adj x z ∧ F.Adj y z ∧
      hits F x A + hits F y A + hits F z A ≤ 9 := by
  obtain ⟨z,a,b⟩ := h.sat x y hx miss
  refine ⟨z,mem_compl.mpr (fun hz => disjoint_left.mp d
    (mem_trace.mpr ⟨a,hz⟩) (mem_trace.mpr ⟨b,hz⟩)),a,b,?_⟩
  have zz : Disjoint (traceOn F x A ∪ traceOn F y A) (traceOn F z A) :=
    disjoint_union_left.mpr ⟨traces_disjoint h.tf a A,traces_disjoint h.tf b A⟩
  have sub : (traceOn F x A ∪ traceOn F y A) ∪ traceOn F z A ⊆ A :=
    union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
  have q := card_le_card sub
  rw [card_union_of_disjoint zz,card_union_of_disjoint d,h.ca] at q
  exact q

lemma Frame.forced (h : Frame F A L)
    (d : Disjoint (traceOn F x A) (traceOn F y A)) (s : 8 ≤ hits F x A + hits F y A) :
    F.Adj x y := by
  have ne : x ≠ y := by
    rintro rfl
    have e : hits F x A = 0 := card_eq_zero.mpr (disjoint_self.mp d)
    omega
  by_contra miss
  obtain ⟨z,hz,_,_,ub⟩ := h.outside ne miss d
  have := (h.row z hz).2.1
  omega

lemma Frame.copy (h : Frame F A L)
    (c : traceOn F x A = traceOn F y A) (e : F.Adj z x)
    (s : 8 ≤ hits F z A + hits F y A) : F.Adj z y := by
  apply h.forced _ s
  rw [← c]
  exact traces_disjoint h.tf e A

lemma Frame.unique_six (h : Frame F A L) (sx : hits F x A = 6)
    (e : F.Adj x y) (sy : hits F y A = 3)
    (e' : F.Adj x z) (sz : hits F z A = 3) :
    traceOn F y A = traceOn F z A := by
  exact trace_eq h.tf e e' (by rw [h.ca,sx,sy]) (by rw [h.ca,sx,sz])

lemma Frame.no_more (h : Frame F A L) (hx : x ∈ Aᶜ)
    (q : ∀ i ∈ Aᶜ, 3 ≤ hits F i A) :
    hits F x A ≤ 6 := by
  obtain ⟨y,hy,e⟩ := h.contact hx
  have := h.link e
  have := q y hy
  omega

/- In either case we move a small independent family T of rows to A.
   The new cut is tight. All remaining rows have degree eight. -/
structure Tight (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A T B : Finset (Fin 23)) (L : ℕ) : Prop extends Frame F A L where
  sub : T ⊆ Aᶜ
  ti : indep F T
  cap : loss F T = L
  pay : 8 * T.card = 4 + 2 * mass F T A
  ba : B ⊆ A
  size : B.card = T.card + 1
  same : ∀ i ∈ T, traceOn F i A = B

lemma Tight.weight (h : Tight F A T B L) (hx : x ∈ Aᶜ \ T) :
    F.degree x = 8 := h.balance h.sub h.cap hx

lemma Tight.in_rows (h : Tight F A T B L) (hx : x ∈ Aᶜ \ T) :
    hits F x A + hits F x T + hits F x (Aᶜ \ T) = 8 := by
  rw [add_assoc,intersect_add F x h.sub,splits,h.weight hx]

lemma Tight.hit (h : Tight F A T B L) (sub : I ⊆ Aᶜ \ T) (ui : U ⊆ A) :
    8 * I.card + 2 * mass F T U + 2 * mass F I U ≤
      (∑ z ∈ U, F.degree z) + 2 * mass F I A + 2 * mass F I T + mass F I I := by
  have d : Disjoint T I := (disjoint_complement Aᶜ T).mono_right sub
  have s : T ∪ I ⊆ Aᶜ := union_subset h.sub (sub.trans sdiff_subset)
  have l : loss F I = 0 := by
    refine sum_eq_zero fun x hx => ?_
    rw [h.weight (sub hx),Nat.sub_self]
  have lt : loss F (T ∪ I) = L := by
    have e : loss F (T ∪ I) = loss F T + loss F I := sum_union d
    rwa [h.cap,l,add_zero] at e
  have cross : mass F (T ∪ I) (T ∪ I) = mass F I I + 2 * mass F I T := by
    rw [mass_join F d,mass_join' F T d,mass_join' F I d,mass_zero F h.ti,
      sym_mass F T I]
    omega
  have e := h.charge s ui
  rw [mass_join F d,mass_join F d,cross,lt,card_union_of_disjoint d] at e
  have p := h.pay
  omega

lemma Tight.cheap (h : Tight F A T B L) (hx : x ∈ Aᶜ \ T) :
    4 ≤ hits F x A + hits F x T := by
  have m := h.hit (singleton_subset_iff.mpr hx) (empty_subset _)
  have nt : mass F T ∅ = 0 := by simp [mass,hits]
  have no : hits F x {x} = 0 := (zero_iff F x {x}).mpr (by simp)
  have nx : hits F x ∅ = 0 := by simp [hits]
  rw [nt] at m
  simp only [card_singleton,mass,sum_singleton,sum_empty,no,nx] at m
  omega

lemma Tight.left_cap (h : Tight F A T B L) (hx : x ∈ Aᶜ \ T) :
    hits F x (Aᶜ \ T) ≤ 4 := by
  have := h.cheap hx
  have := h.in_rows hx
  omega

lemma Tight.column (h : Tight F A T B L) (hz : z ∈ B) :
    hits F z T = T.card := by
  apply full_hits.mpr
  intro i hi
  have e : z ∈ traceOn F i A := by rw [h.same i hi]; exact hz
  exact (mem_trace.mp e).1.symm

lemma Tight.quiet (h : Tight F A T B L) (e : F.Adj x z) (hz : z ∈ B) :
    hits F x T = 0 := by
  exact (zero_iff F x T).mpr (fun i hi =>
    common_free h.tf e.symm (full_hits.mp (h.column hz) i hi))

lemma Tight.block (h : Tight F A T B L) (hx : x ∈ Aᶜ \ T)
    (e : F.Adj x z) (hz : z ∈ B) : 4 ≤ hits F x A := by
  have := h.quiet e hz
  have := h.cheap hx
  omega

lemma Tight.avoids (h : Tight F A T B L) (hi : y ∈ T) (e : F.Adj x y) :
    hits F x B = 0 := by
  apply (zero_iff F x B).mpr
  intro z hz a
  have v := h.quiet a hz
  exact (zero_iff F x T).mp v y hi e

lemma Tight.col_gain (h : Tight F A T B L) (hz : z ∈ B)
    (sub : I ⊆ Aᶜ \ T) (zero : ∀ i ∈ I, hits F i A = 4)
    (sees : ∀ i ∈ I, F.Adj z i) : 2 * (T.card + I.card) ≤ F.degree z := by
  have vi : indep F I := fun i hi j hj => common_free h.tf (sees i hi) (sees j hj)
  have nt : mass F I T = 0 := sum_eq_zero (fun i hi => h.quiet (sees i hi).symm hz)
  have e := h.hit sub (singleton_subset_iff.mpr (h.ba hz))
  rw [mass_zero F vi,nt,exact_mass zero,sym_mass F T,sym_mass F I {z}] at e
  simp only [mass,sum_singleton,h.column hz,full_hits.mpr sees] at e
  omega

/- Suppose first that all rows meet at least three columns. -/
abbrev layer (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) (j : ℕ) := Aᶜ.filter fun i => hits F i A = j

lemma mem_layer {n : ℕ} : x ∈ layer F A n ↔ x ∈ Aᶜ ∧ hits F x A = n := mem_filter

lemma layer_rows (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) (n : ℕ) : layer F A n ⊆ Aᶜ := filter_subset _ _

lemma layer_hits (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) (n : ℕ) :
    mass F (layer F A n) A = (layer F A n).card * n :=
  exact_mass fun _ hi => (mem_layer.mp hi).2

lemma separate_layer (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) {i j : ℕ} (e : i ≠ j) :
    Disjoint (layer F A i) (layer F A j) :=
  disjoint_left.mpr fun _ a b => e ((mem_layer.mp a).2.symm.trans (mem_layer.mp b).2)

structure Three (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) (L : ℕ) : Prop extends Frame F A L where
  low : ∀ i ∈ Aᶜ, 3 ≤ hits F i A
  full : ∀ i ∈ Aᶜ, 4 ≤ hits F i A → F.degree i = 8

lemma Frame.high_cap (h : Frame F A L) (sub : I ⊆ Aᶜ)
    (hi : ∀ i ∈ I, 5 ≤ hits F i A)
    (full : ∀ i ∈ Aᶜ, 5 ≤ hits F i A → F.degree i = 8) : I.card ≤ 8 := by
  refine h.full_cap ?_ (fun i a => full i (sub a) (hi i a))
  intro i a j b e
  have := h.link e
  have := hi i a
  have := hi j b
  omega

lemma Three.count (h : Three F A L) :
    (layer F A 5).card + 2 * (layer F A 6).card = 8 + L + (layer F A 3).card ∧
    (layer F A 5).card + (layer F A 6).card ≤ 8 ∧
    L + (layer F A 3).card ≤ (layer F A 6).card := by
  have each : ∀ i ∈ Aᶜ, hits F i A + (if hits F i A = 3 then 1 else 0) =
      4 + (if hits F i A = 5 then 1 else 0) + 2*(if hits F i A = 6 then 1 else 0) := by
    intro i hi
    have := h.low i hi
    have := h.no_more hi h.low
    split_ifs <;> omega
  have total := sum_congr rfl each
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_top,sum_top,sum_top,sum_const,smul_eq_mul,h.rows] at total
  change mass F Aᶜ A + (layer F A 3).card = 14 * 4 + (layer F A 5).card +
    2 * (layer F A 6).card at total
  rw [h.budget.2.1] at total
  have ub : (layer F A 5 ∪ layer F A 6).card ≤ 8 := by
    refine h.high_cap (union_subset (layer_rows _ _ _) (layer_rows _ _ _)) ?_
      (fun i hi s => h.full i hi (by omega))
    intro i hi
    rcases mem_union.mp hi with a|a <;> have := (mem_layer.mp a).2 <;> omega
  rw [card_union_of_disjoint (separate_layer F A (by decide : 5 ≠ 6))] at ub
  omega

lemma Three.cap (h : Three F A L) (sub : I ⊆ layer F A 3) (ind : indep F I) :
    I.card ≤ 2 := by
  have s := sub.trans (layer_rows F A 3)
  have pay := h.gain s
  rw [mass_zero F ind,exact_mass (fun i hi => (mem_layer.mp (sub hi)).2)] at pay
  have := h.lcost s
  omega

lemma Three.zero (h : Three F A L) (hx : x ∈ layer F A 6) :
    hits F x Aᶜ = 2 := by
  obtain ⟨rx,s⟩ := mem_layer.mp hx
  have w := h.full x rx (by omega)
  have := splits F x A
  omega

lemma Three.narrow (h : Three F A L) (hx : x ∈ layer F A 6) :
    traceOn F x Aᶜ ⊆ layer F A 3 := by
  intro i hi
  obtain ⟨e,ri⟩ := mem_trace.mp hi
  refine mem_layer.mpr ⟨ri,?_⟩
  have := h.link e
  have := h.low i ri
  have := (mem_layer.mp hx).2
  omega

/- To each six-set attach its two complementary three-rows. -/
structure Twin (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A T B : Finset (Fin 23)) (L : ℕ) : Prop extends Tight F A T B L where
  three : Three F A L
  ct : T.card = 2
  triples : T ⊆ layer F A 3

lemma Three.twins (h : Three F A L) (hx : x ∈ layer F A 6) :
    Twin F A (traceOn F x Aᶜ) (A \ traceOn F x A) L := by
  let T := traceOn F x Aᶜ
  have ct : T.card = 2 := h.zero hx
  have sub : T ⊆ Aᶜ := inter_subset_right
  have ti := trace_ind h.tf x Aᶜ
  have m : mass F T A = T.card * 3 :=
    exact_mass fun i hi => (mem_layer.mp (h.narrow hx hi)).2
  have pay := h.gain sub
  rw [mass_zero F ti,m,ct] at pay
  have l := h.lcost sub
  have sz : (traceOn F x A).card = 6 := (mem_layer.mp hx).2
  refine ⟨⟨h.toFrame,sub,ti,show loss F T = L by omega,by rw [m,ct],sdiff_subset,?_,?_⟩,
    h,ct,h.narrow hx⟩
  · rw [card_sdiff_of_subset inter_subset_right,h.ca,sz,ct]
  intro i hi
  exact trace_comp h.tf (mem_trace.mp hi).1.symm
    (by rw [(mem_layer.mp (h.narrow hx hi)).2,(mem_layer.mp hx).2,h.ca])

lemma Twin.cb (h : Twin F A T B L) : B.card = 3 := by rw [h.size,h.ct]

lemma Twin.outside_sees (h : Twin F A T B L) (hx : x ∈ layer F A 3 \ T) :
    1 ≤ hits F x T := by
  obtain ⟨x3,nt⟩ := mem_sdiff.mp hx
  have s := mem_layer.mp x3
  have := h.cheap (mem_sdiff.mpr ⟨s.1,nt⟩)
  omega

lemma Twin.every (h : Twin F A T B L) (hx : 5 ≤ hits F x A) (hy : y ∈ T)
    (e : F.Adj x y) : hits F x T = 2 := by
  rw [← h.ct]
  apply full_hits.mpr
  intro i hi
  exact h.copy ((h.same y hy).trans (h.same i hi).symm) e
    (by rw [(mem_layer.mp (h.triples hi)).2]; omega)

lemma Twin.alt (h : Twin F A T B L) (hx : 5 ≤ hits F x A) :
    hits F x T = 0 ∨ hits F x T = 2 := by
  by_cases z : hits F x T = 0
  · exact Or.inl z
  obtain ⟨y,hy,e⟩ := hit_edge F (Nat.pos_of_ne_zero z)
  exact Or.inr (h.every hx hy ((F.mem_neighborFinset _ _).mp e))

lemma Twin.agree (h : Twin F A T B L) (hx : x ∈ layer F A 6) :
    traceOn F x Aᶜ = T ∨ Disjoint T (traceOn F x Aᶜ) := by
  by_cases d : Disjoint T (traceOn F x Aᶜ)
  · exact Or.inr d
  obtain ⟨i,hi,xi⟩ := not_disjoint_iff.mp d
  have e := h.every (x := x) (by rw [(mem_layer.mp hx).2]; decide) hi (mem_trace.mp xi).1
  have s : T ⊆ traceOn F x Aᶜ := by
    intro z hz
    exact mem_trace.mpr ⟨full_hits.mp (e.trans h.ct.symm) z hz,h.sub hz⟩
  exact Or.inl (eq_of_subset_of_card_le s (le_of_eq
    ((h.three.zero hx).trans h.ct.symm))).symm

/- The independence number of the three-rows is at most two.
   The small Ramsey bound follows by looking at nonneighbors of x. -/
lemma Three.ramsey (h : Three F A L) (hx : x ∈ layer F A 3) :
    (layer F A 3).card ≤ 5 := by
  let U := layer F A 3
  let N := traceOn F x U
  have sub : N ⊆ U := inter_subset_right
  have c := h.cap sub (trace_ind h.tf x U)
  by_contra! gt
  let D := (U \ N).erase x
  have xn : x ∉ N := fun hx' => (mem_trace.mp hx').1.ne rfl
  have cd : 3 ≤ D.card := by
    unfold D
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hx,xn⟩),card_sdiff_of_subset sub]
    change 5 < U.card at gt
    omega
  have clique : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → F.Adj i j := by
    intro i hi j hj ne
    obtain ⟨ix,a⟩ := mem_erase.mp hi
    obtain ⟨jx,b⟩ := mem_erase.mp hj
    obtain ⟨iu,ni⟩ := mem_sdiff.mp a
    obtain ⟨ju,nj⟩ := mem_sdiff.mp b
    have xi : ¬ F.Adj x i := fun e => ni (mem_trace.mpr ⟨e,iu⟩)
    have xj : ¬ F.Adj x j := fun e => nj (mem_trace.mpr ⟨e,ju⟩)
    by_contra miss
    have free : indep F {x,i,j} := by
      apply indep_add
      · apply indep_add
        · simp [indep]
        simpa using miss
      simp [xi,xj]
    have bound := h.cap (show ({x,i,j} : Finset _) ⊆ U from by
      simp [insert_subset_iff,show x ∈ U from hx,iu,ju]) free
    simp [ix.symm,jx.symm,ne] at bound
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < D.card)
  have de : 1 < (D.erase i).card := by rw [card_erase_of_mem hi]; omega
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp de
  obtain ⟨ji,hj⟩ := mem_erase.mp hj
  obtain ⟨ki,hk⟩ := mem_erase.mp hk
  exact common_free h.tf (clique i hi j hj ji.symm)
    (clique i hi k hk ki.symm) (clique j hj k hk jk)

lemma mantel_bound (tf : F.CliqueFree 3) (S : Finset (Fin 23)) {n : ℕ} (a : S.card ≤ n) :
    2 * mass F S S ≤ n * n := (double_mantel F tf S).trans (Nat.mul_le_mul a a)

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

lemma one_away (d : Disjoint U V) (s : U ⊆ S) (t : V ⊆ S)
    (q : hits F x S = 3) (f : hits F x U = 0 ∨ hits F x U = 2)
    (g : hits F x V = 0 ∨ hits F x V = 2)
    (top : hits F x (S \ (U ∪ V)) ≤ 2) :
    hits F x (S \ (U ∪ V)) = 1 := by
  have w := intersect_add F x (union_subset s t)
  rw [hit_join F x d] at w
  omega

lemma Three.five_free (h : Three F A L) : indep F (layer F A 5) := by
  intro i hi j hj e
  have p := h.link e
  rw [(mem_layer.mp hi).2,(mem_layer.mp hj).2] at p
  omega

lemma Three.high_low (h : Three F A L) (hx : x ∈ layer F A 5) :
    hits F x Aᶜ = 3 := by
  obtain ⟨rx,s⟩ := mem_layer.mp hx
  have w := h.full x rx (by omega)
  have := splits F x A
  omega

lemma Three.out_six (h : Three F A L) (sub : S ⊆ Aᶜ)
    (no : Disjoint S (layer F A 3)) :
    ∀ x ∈ layer F A 6, ∀ y ∈ S, ¬ F.Adj x y := by
  intro x hx y hy e
  exact disjoint_left.mp no hy (h.narrow hx (mem_trace.mpr ⟨e,sub hy⟩))

/- Two distinct pairs have no common row. Cutting away both pairs
   and all six-rows leaves at least six edges on at most six vertices. -/
structure Pairs (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A T B V D : Finset (Fin 23)) (L : ℕ) : Prop where
  left : Twin F A T B L
  right : Twin F A V D L
  dis : Disjoint T V

lemma Pairs.count (p : Pairs F A T B V D L) :
    (T ∪ V).card = 4 := by
  rw [card_union_of_disjoint p.dis,p.left.ct,p.right.ct]

lemma Pairs.sub (p : Pairs F A T B V D L) :
    T ∪ V ⊆ layer F A 3 := union_subset p.left.triples p.right.triples

lemma Pairs.noloss (p : Pairs F A T B V D L) : L = 0 := by
  have s : T ∪ V ⊆ Aᶜ := union_subset p.left.sub p.right.sub
  have q := p.left.lcost s
  have v : loss F (T ∪ V) = loss F T + loss F V := sum_union p.dis
  rw [v,p.left.cap,p.right.cap] at q
  omega

lemma Pairs.cross (p : Pairs F A T B V D L) : 2 ≤ mass F T V := by
  have q : T.card * 1 ≤ mass F T V := floor_sum fun i hi =>
    p.right.outside_sees (mem_sdiff.mpr ⟨p.left.triples hi,disjoint_left.mp p.dis hi⟩)
  rwa [p.left.ct,mul_one] at q

lemma Pairs.distinct (p : Pairs F A T B V D L) : Disjoint B D := by
  obtain ⟨i,hi⟩ := card_pos.mp (by rw [p.left.ct]; decide : 0 < T.card)
  have ix := p.right.outside_sees (mem_sdiff.mpr ⟨p.left.triples hi,disjoint_left.mp p.dis hi⟩)
  obtain ⟨j,hj,e⟩ := hit_edge F ix
  rw [← p.left.same i hi,← p.right.same j hj]
  exact traces_disjoint p.left.tf ((F.mem_neighborFinset _ _).mp e) _

lemma Pairs.closed (p : Pairs F A T B V D L)
    (b : (layer F A 3).card = 4) : mass F T V = 4 := by
  have eq := eq_of_subset_of_card_le p.sub (le_of_eq (b.trans p.count.symm))
  have a : ∀ i ∈ T, hits F i V = V.card := by
    intro i hi
    apply full_hits.mpr
    intro j hj
    have ne : i ≠ j := by rintro rfl; exact disjoint_left.mp p.dis hi hj
    by_contra miss
    have d := p.distinct
    rw [← p.left.same i hi,← p.right.same j hj] at d
    obtain ⟨z,hz,iz,jz,ub⟩ := p.left.outside ne miss d
    rw [(mem_layer.mp (p.left.triples hi)).2,(mem_layer.mp (p.right.triples hj)).2] at ub
    have := p.left.three.low z hz
    have z3 : z ∈ layer F A 3 := mem_layer.mpr ⟨hz,by omega⟩
    rw [← eq] at z3
    rcases mem_union.mp z3 with t|t
    · exact p.left.ti i hi z t iz
    exact p.right.ti j hj z t jz
  rw [exact_mass a,p.left.ct,p.right.ct]

lemma Pairs.cover (p : Pairs F A T B V D L) (hx : x ∈ layer F A 6) :
    traceOn F x Aᶜ ⊆ T ∪ V := by
  rcases p.left.agree hx with e|d
  · rw [e]; exact subset_union_left
  rcases p.right.agree hx with e|f
  · rw [e]; exact subset_union_right
  have ds := disjoint_union_left.mpr ⟨d,f⟩
  have b := card_le_card (union_subset p.sub (p.left.three.narrow hx))
  have t : (traceOn F x Aᶜ).card = 2 := p.left.three.zero hx
  rw [card_union_of_disjoint ds,p.count,t] at b
  have r := p.left.three.ramsey (p.left.three.narrow hx
    (card_pos.mp (by omega : 0 < (traceOn F x Aᶜ).card)).choose_spec)
  omega

lemma Pairs.removal (p : Pairs F A T B V D L)
    (R : Finset (Fin 23)) (e : R = (Aᶜ \ (T ∪ V)) \ layer F A 6) :
    R.card + (layer F A 6).card = 10 ∧
    mass F R R = 8 + 2 * mass F T V ∧ layer F A 5 ⊆ R := by
  let S := Aᶜ \ (T ∪ V)
  have ss : T ∪ V ⊆ Aᶜ := union_subset p.left.sub p.right.sub
  have ds := separate_layer F A (by decide : 6 ≠ 3)
  have sub : layer F A 6 ⊆ S := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_layer.mp hx).1,fun t => disjoint_left.mp ds hx (p.sub t)⟩
  have freed : mass F (layer F A 6) S = 0 := by
    apply no_mass
    intro i hi j hj a
    exact (mem_sdiff.mp hj).2 (p.cover hi (mem_trace.mpr ⟨a,(mem_sdiff.mp hj).1⟩))
  have freed' : mass F (layer F A 6) (layer F A 6) = 0 := by
    have := msplit' F (layer F A 6) sub
    rw [freed] at this
    omega
  have sz : ∀ i ∈ T ∪ V, hits F i Aᶜ = 5 := by
    intro i hi
    have a := no_loss (p.left.deficit.symm.trans p.noloss) p.left.top (ss hi)
    have b := splits F i A
    have := (mem_layer.mp (p.sub hi)).2
    omega
  have eq := account F ss
  rw [edge_split F p.dis,mass_zero F p.left.ti,mass_zero F p.right.ti,exact_mass sz,p.count] at eq
  have q := p.left.internal
  rw [p.noloss] at q
  have c := card_split ss
  rw [p.left.rows,p.count] at c
  have eq' := account F sub
  rw [freed,freed'] at eq'
  have r := card_split sub
  change S.card + 4 = 14 at c
  change mass F S S + _ = _ at eq
  rw [e]
  change (S \ layer F A 6).card + _ = _ ∧ mass F (S \ layer F A 6) (S \ layer F A 6) = _ ∧ _
  refine ⟨by omega,by omega,?_⟩
  intro i hi
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_layer.mp hi).1,
    fun a => disjoint_left.mp (separate_layer F A (by decide : 5 ≠ 3)) hi (p.sub a)⟩,
    disjoint_left.mp (separate_layer F A (by decide : 5 ≠ 6)) hi⟩

lemma Pairs.only_one (p : Pairs F A T B V D L)
    (R : Finset (Fin 23)) (e : R = (Aᶜ \ (T ∪ V)) \ layer F A 6)
    (sub : layer F A 5 ⊆ R) (size : (R \ layer F A 5).card = 2)
    (hx : x ∈ layer F A 5) : hits F x R = 1 := by
  have hi := p.left.three.five_free
  have bound := hits_le F x (R \ layer F A 5)
  have n := intersect_add F x sub
  rw [indep_hits F hi hx] at n
  have zero : hits F x (layer F A 6) = 0 := by
    apply (zero_iff F x _).mpr
    intro y hy a
    have lt := p.left.link a
    rw [(mem_layer.mp hx).2,(mem_layer.mp hy).2] at lt
    omega
  have ss : layer F A 6 ⊆ Aᶜ \ (T ∪ V) := by
    intro i hi
    exact mem_sdiff.mpr ⟨(mem_layer.mp hi).1,fun t =>
      disjoint_left.mp (separate_layer F A (by decide : 6 ≠ 3)) hi (p.sub t)⟩
  have w := intersect_add F x ss
  rw [zero,zero_add,← e] at w
  have f : 5 ≤ hits F x A := (mem_layer.mp hx).2.ge
  rw [w]
  exact one_away p.dis p.left.sub p.right.sub (p.left.three.high_low hx)
    (p.left.alt f) (p.right.alt f) (by omega)

lemma Pairs.impossible (p : Pairs F A T B V D L) : False := by
  let R := (Aᶜ \ (T ∪ V)) \ layer F A 6
  obtain ⟨s,m,g⟩ := p.removal R rfl
  have b := card_le_card p.sub
  rw [p.count] at b
  obtain ⟨eq,_,ub⟩ := p.left.three.count
  rw [p.noloss] at eq
  have lower := p.cross
  have big : 5 ≤ R.card := by
    by_contra! a
    have := mantel_bound p.left.tf R (show R.card ≤ 4 by omega)
    omega
  have same : (layer F A 3).card = (layer F A 6).card := by
    by_contra no
    have c := p.closed (by omega)
    have := mantel_bound p.left.tf R (show R.card ≤ 5 by omega)
    omega
  have v := card_split g
  have d : (R \ layer F A 5).card = 2 := by omega
  have a : mass F (layer F A 5) R = (layer F A 5).card * 1 :=
    exact_mass fun _ hi => p.only_one R rfl g d hi
  have bd := mantel_bound p.left.tf (R \ layer F A 5) d.le
  have rem := ind_account F g p.left.three.five_free
  omega

lemma Twin.unique (h : Twin F A T B L) (hx : x ∈ layer F A 6) :
    traceOn F x Aᶜ = T := by
  rcases h.agree hx with e|d
  · exact e
  exact False.elim (Pairs.impossible ⟨h,h.three.twins hx,d⟩)

lemma Twin.sees_six (h : Twin F A T B L) (hx : x ∈ layer F A 6) :
    hits F x T = 2 := by
  have s := h.unique hx
  have v : T ⊆ F.neighborFinset x := by rw [← s]; exact inter_subset_left
  rw [hits,inter_eq_right.mpr v,h.ct]

lemma Twin.six_zero (h : Twin F A T B L) (hx : x ∈ layer F A 6) :
    hits F x (Aᶜ \ T) = 0 := by
  rw [zero_iff]
  intro y hy a
  exact (mem_sdiff.mp hy).2 (show y ∈ T by
    rw [← h.unique hx]
    exact mem_trace.mpr ⟨a,(mem_sdiff.mp hy).1⟩)

lemma Twin.six_sub (h : Twin F A T B L) :
    layer F A 6 ⊆ Aᶜ \ T := fun _ hx =>
  mem_sdiff.mpr ⟨(mem_layer.mp hx).1,fun t =>
    disjoint_left.mp (separate_layer F A (by decide : 6 ≠ 3)) hx (h.triples t)⟩

lemma Twin.five_sub (h : Twin F A T B L) :
    layer F A 5 ⊆ Aᶜ \ T := fun _ hx =>
  mem_sdiff.mpr ⟨(mem_layer.mp hx).1,fun t =>
    disjoint_left.mp (separate_layer F A (by decide : 5 ≠ 3)) hx (h.triples t)⟩

lemma Tight.inside (h : Tight F A T B L) :
    mass F (Aᶜ \ T) (Aᶜ \ T) + 8 * T.card = 44 ∧
    mass F (Aᶜ \ T) T + L = 4 * T.card + 2 := by
  have b := h.dsum T
  have w := ind_account F h.sub h.ti
  have split : mass F T A + mass F T Aᶜ = ∑ x ∈ T, F.degree x := by
    unfold mass
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => splits F x A
  rw [h.cap] at b
  rw [sym_mass F _ T,indep_cross F h.sub h.ti]
  have := h.internal
  have := h.pay
  omega

lemma no_self (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (hx : x ∈ X) :
    hits F x X < X.card := by
  by_contra! a
  have e := full_hits.mp (le_antisymm (hits_le F x X) a) x hx
  exact e.ne rfl

/- Four independent vertices of residual degree three leave no room
   for four other vertices of residual degree four. -/
lemma four_by_four {G : Finset (Fin 23)} (tf : F.CliqueFree 3) (c : R.card = 8)
    (s : G ⊆ R) (size : G.card = 4) (ib : indep F G)
    (d : ∀ i ∈ G, hits F i R = 3)
    (w : ∀ i ∈ R \ G, hits F i R = 4) : False := by
  let X := R \ G
  have cx : X.card = 4 := by rw [show X = R \ G from rfl,card_sdiff_of_subset s,c,size]
  have tg : ∀ i ∈ G, hits F i X = 3 := by
    intro i hi
    have q := intersect_add F i s
    rw [d i hi,indep_hits F ib hi,zero_add] at q
    exact q
  have deg : ∀ i ∈ X, 3 ≤ hits F i G := by
    intro i hi
    have p : hits F i G + hits F i X = 4 := (intersect_add F i s).trans (w i hi)
    have ub := no_self F hi
    obtain ⟨j,hj,e⟩ := hit_edge F (by omega : 0 < hits F i G)
    have lt := separate_supports F tf X ((F.mem_neighborFinset _ _).mp e)
    change hits F i X + hits F j X ≤ X.card at lt
    rw [tg j hj] at lt
    omega
  have ni : indep F X := by
    intro i hi j hj e
    have lt := separate_supports F tf G e
    change hits F i G + hits F j G ≤ G.card at lt
    have := deg i hi
    have := deg j hj
    omega
  have total : mass F X R = X.card * 4 := exact_mass w
  have cross := msplit' F X s
  change mass F X X + mass F X G = mass F X R at cross
  rw [mass_zero F ni,sym_mass F X G,exact_mass tg] at cross
  omega

lemma Twin.limit (h : Twin F A T B L) :
    (layer F A 3).card + L ≤ 3 := by
  let R := Aᶜ \ T
  let S := R \ layer F A 6
  let G := layer F A 5
  have sub : G ⊆ S := fun _ hx => mem_sdiff.mpr ⟨h.five_sub hx,
    disjoint_left.mp (separate_layer F A (by decide : 5 ≠ 6)) hx⟩
  have c : R.card = 12 := by rw [show R = Aᶜ \ T from rfl,card_sdiff_of_subset h.sub,h.ct,h.rows]
  have cs : S.card + (layer F A 6).card = 12 := (card_split h.six_sub).trans c
  have cg : (S \ G).card + G.card = S.card := card_split sub
  have quiet : mass F (layer F A 6) R = 0 := sum_eq_zero fun _ a => h.six_zero a
  have w : mass F S S = 28 := by
    have d := account F h.six_sub
    have m := h.inside.1
    rw [h.ct] at m
    have z : mass F (layer F A 6) (layer F A 6) = 0 := by
      have q := msplit' F (layer F A 6) h.six_sub
      change _ + _ = mass F (layer F A 6) R at q
      rw [quiet] at q
      omega
    change mass F S S + 2 * mass F (layer F A 6) R = _ + _ at d
    rw [quiet,z] at d
    omega
  have first : ∀ i ∈ G, hits F i S ≤ 3 := by
    intro i hi
    have a : S ⊆ Aᶜ := sdiff_subset.trans sdiff_subset
    exact (hit_mono F a).trans (h.three.high_low hi).le
  have last : ∀ i ∈ S \ G, hits F i S ≤ 4 := fun i hi =>
    (hit_mono F (show S ⊆ R from sdiff_subset)).trans
      (h.left_cap (mem_sdiff.mp (mem_sdiff.mp hi).1).1)
  have f : mass F G S ≤ G.card * 3 := cap_sum first
  have l : mass F (S \ G) S ≤ (S \ G).card * 4 := cap_sum last
  have q := msplit F S sub
  obtain ⟨e,_,v⟩ := h.three.count
  change G.card + _ = _ at e
  by_contra! fail
  have r : S.card = 8 := by omega
  have g : G.card = 4 := by omega
  exact four_by_four h.tf r sub g h.three.five_free
    (fun _ hi => eq_at_bound first (show G.card * 3 ≤ mass F G S by omega) hi)
    (fun _ hi => eq_at_bound last (show (S \ G).card * 4 ≤ mass F (S \ G) S by omega) hi)

lemma Twin.extra (h : Twin F A T B L) : (layer F A 3 \ T).card ≤ 1 := by
  have q := card_split h.triples
  rw [h.ct] at q
  have := h.limit
  omega

lemma Twin.avoid_all (h : Twin F A T B L)
    (hx : x ∈ Aᶜ \ T) (avoid : hits F x B = 0) : hits F x T = 2 := by
  rw [← h.ct]
  apply full_hits.mpr
  intro i hi
  by_contra miss
  have ne : x ≠ i := by rintro rfl; exact (mem_sdiff.mp hx).2 hi
  have d : Disjoint (traceOn F x A) (traceOn F i A) := by
    rw [h.same i hi]
    exact disjoint_left.mpr fun z hz bz => (zero_iff F x B).mp avoid z bz (mem_trace.mp hz).1
  obtain ⟨y,hy,a,b,cap⟩ := h.outside ne miss d
  have ny : y ∉ T := fun t => h.ti i hi y t b
  rw [(mem_layer.mp (h.triples hi)).2] at cap
  have px := h.three.low x (mem_sdiff.mp hx).1
  have py := h.three.low y hy
  have xx : x ∈ layer F A 3 \ T :=
    mem_sdiff.mpr ⟨mem_layer.mpr ⟨(mem_sdiff.mp hx).1,by omega⟩,(mem_sdiff.mp hx).2⟩
  have yy : y ∈ layer F A 3 \ T :=
    mem_sdiff.mpr ⟨mem_layer.mpr ⟨hy,by omega⟩,ny⟩
  have lt := h.extra
  exact a.ne (card_le_one.mp lt x xx y yy)

/- Separate the remaining rows that miss B from those that meet B.
   Each column of B must charge its degree to the latter rows. -/
abbrev pale (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A T B : Finset (Fin 23)) := (Aᶜ \ T).filter fun i => hits F i B = 0

abbrev band (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A T B : Finset (Fin 23)) := (Aᶜ \ T) \ pale F A T B

abbrev broad (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A T B : Finset (Fin 23)) := (band F A T B).filter fun i => 5 ≤ hits F i A

abbrev thin (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A T B : Finset (Fin 23)) := (band F A T B).filter fun i => hits F i A = 4

lemma pale_in (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A T B : Finset (Fin 23)) : pale F A T B ⊆ Aᶜ \ T := filter_subset _ _

lemma mem_band : x ∈ band F A T B ↔ x ∈ Aᶜ \ T ∧ 0 < hits F x B := by
  simp only [band,pale,mem_sdiff,mem_filter,Nat.pos_iff_ne_zero]
  tauto

lemma Tight.on_band (h : Tight F A T B L) (hx : x ∈ band F A T B) :
    hits F x T = 0 ∧ 4 ≤ hits F x A := by
  obtain ⟨rx,pos⟩ := mem_band.mp hx
  obtain ⟨z,hz,e⟩ := hit_edge F pos
  have a := (F.mem_neighborFinset _ _).mp e
  exact ⟨h.quiet a hz,h.block rx a hz⟩

lemma Tight.parts (h : Tight F A T B L) :
    thin F A T B ∪ broad F A T B = band F A T B := by
  ext i
  simp only [thin,broad,mem_union,mem_filter]
  by_cases a : i ∈ band F A T B
  · have := (h.on_band a).2
    exact ⟨fun _ => a,fun _ => or_iff_not_imp_left.mpr fun m => ⟨a,by
      have ne : hits F i A ≠ 4 := fun e => m ⟨a,e⟩
      omega⟩⟩
  simp [a]

lemma separated (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (A T B : Finset (Fin 23)) :
    Disjoint (thin F A T B) (broad F A T B) := by
  refine disjoint_left.mpr fun i a b => ?_
  have h : hits F i A = 4 := (mem_filter.mp a).2
  have k : 5 ≤ hits F i A := (mem_filter.mp b).2
  omega

lemma Tight.incidence (h : Tight F A T B L) (hz : z ∈ B) :
    F.degree z = T.card + hits F z (thin F A T B) + hits F z (broad F A T B) ∧
    T.card + hits F z (thin F A T B) ≤ hits F z (broad F A T B) := by
  have m := intersect_add F z h.sub
  have n := intersect_add F z (pale_in F A T B)
  have no : hits F z (pale F A T B) = 0 := by
    refine (zero_iff F z _).mpr fun i hi e => ?_
    exact (zero_iff F i B).mp (mem_filter.mp hi).2 z hz e.symm
  have all := splits F z A
  rw [indep_hits F h.ai (h.ba hz),zero_add] at all
  rw [h.column hz,all] at m
  rw [no,zero_add] at n
  change hits F z (band F A T B) = _ at n
  rw [← h.parts,hit_join F z (separated F A T B)] at n
  let I := traceOn F z (thin F A T B)
  have sub : I ⊆ Aᶜ \ T := fun _ hi =>
    (mem_band.mp (mem_filter.mp (mem_trace.mp hi).2).1).1
  have b := h.col_gain hz sub (fun i hi => (mem_filter.mp (mem_trace.mp hi).2).2)
    (fun i hi => (mem_trace.mp hi).1)
  change 2 * (T.card + hits F z (thin F A T B)) ≤ F.degree z at b
  omega

lemma Tight.opposite (h : Tight F A T B L)
    (hx : x ∈ broad F A T B) (hz : z ∈ B) (miss : ¬ F.Adj x z)
    (hy : y ∈ Aᶜ \ T) (e : F.Adj x y) (a : 4 ≤ hits F y A) :
    y ∈ thin F A T B ∧ F.Adj z y := by
  have b : 5 ≤ hits F x A := (mem_filter.mp hx).2
  have c := h.link e
  have p := trace_comp h.tf e.symm
    (show hits F y A + hits F x A = A.card by rw [h.ca]; omega)
  have zy : z ∈ traceOn F y A := by
    rw [p]
    exact mem_sdiff.mpr ⟨h.ba hz,fun r => miss (mem_trace.mp r).1⟩
  have yz := (mem_trace.mp zy).1
  refine ⟨mem_filter.mpr ⟨mem_band.mpr ⟨hy,?_⟩,show hits F y A = 4 by omega⟩,yz.symm⟩
  exact card_pos.mpr ⟨z,mem_trace.mpr ⟨yz,hz⟩⟩

lemma Twin.six_pale (h : Twin F A T B L) :
    layer F A 6 ⊆ pale F A T B := by
  intro i hi
  obtain ⟨j,hj,e⟩ := hit_edge F (show 0 < hits F i T by rw [h.sees_six hi]; decide)
  exact mem_filter.mpr ⟨h.six_sub hi,h.avoids hj ((F.mem_neighborFinset _ _).mp e)⟩

lemma Twin.five (h : Twin F A T B L) (hx : x ∈ broad F A T B) :
    hits F x A = 5 ∧ hits F x (Aᶜ \ T) = 3 := by
  have bx : x ∈ band F A T B := (mem_filter.mp hx).1
  have rx := (mem_band.mp bx).1
  have upper := h.no_more (mem_sdiff.mp rx).1 h.three.low
  have lower : 5 ≤ hits F x A := (mem_filter.mp hx).2
  have no : hits F x A ≠ 6 := fun s => (mem_sdiff.mp bx).2 (h.six_pale
    (mem_layer.mpr ⟨(mem_sdiff.mp rx).1,s⟩))
  have e := h.in_rows rx
  rw [(h.on_band bx).1] at e
  omega

lemma Twin.pale_cap (h : Twin F A T B L) :
    (pale F A T B).card ≤ 5 ∧ 7 ≤ (band F A T B).card := by
  have a : mass F (pale F A T B) T = (pale F A T B).card * 2 :=
    exact_mass fun i hi => h.avoid_all (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have p := msplit F T (pale_in F A T B)
  rw [a] at p
  have u := h.inside.2
  rw [h.ct] at u
  have v := card_split (pale_in F A T B)
  rw [card_sdiff_of_subset h.sub,h.rows,h.ct] at v
  unfold band
  omega

lemma Twin.missing (h : Twin F A T B L)
    (hx : x ∈ broad F A T B) (hz : z ∈ B) (miss : ¬ F.Adj x z) :
    1 ≤ hits F x (layer F A 3 \ T) ∧ 4 ≤ (broad F A T B).card := by
  have s : traceOn F x (Aᶜ \ T) ⊆
      traceOn F x (layer F A 3 \ T) ∪ traceOn F z (thin F A T B) := by
    intro i hi
    obtain ⟨xi,ri⟩ := mem_trace.mp hi
    obtain ⟨ai,nt⟩ := mem_sdiff.mp ri
    by_cases q : hits F i A = 3
    · exact mem_union_left _ (mem_trace.mpr ⟨xi,mem_sdiff.mpr ⟨mem_layer.mpr ⟨ai,q⟩,nt⟩⟩)
    have := h.three.low i ai
    obtain ⟨it,zi⟩ := h.opposite hx hz miss ri xi (by omega)
    exact mem_union_right _ (mem_trace.mpr ⟨zi,it⟩)
  have a := (card_le_card s).trans (card_union_le _ _)
  change hits F x (Aᶜ \ T) ≤ hits F x (layer F A 3 \ T) + hits F z (thin F A T B) at a
  rw [(h.five hx).2] at a
  obtain ⟨d,r⟩ := h.incidence hz
  rw [h.ct] at d r
  have := h.top z
  have := (hits_le F x _).trans h.extra
  have := hits_le F z (broad F A T B)
  omega

lemma Twin.full_pale (h : Twin F A T B L)
    (hx : x ∈ broad F A T B) (all : ∀ i ∈ B, F.Adj x i) :
    hits F x (pale F A T B \ layer F A 6) = 3 := by
  have a : traceOn F x (Aᶜ \ T) ⊆ pale F A T B \ layer F A 6 := by
    intro i hi
    obtain ⟨e,ri⟩ := mem_trace.mp hi
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨ri,?_⟩,?_⟩
    · exact (zero_iff F i B).mpr fun j hj => common_free h.tf e (all j hj)
    intro q
    exact (zero_iff F i _).mp (h.six_zero q) x
      (mem_band.mp (mem_filter.mp hx).1).1 e.symm
  have lo : hits F x (Aᶜ \ T) ≤ hits F x (pale F A T B \ layer F A 6) :=
    card_le_card (fun i hi => mem_inter.mpr ⟨(mem_inter.mp hi).1,a hi⟩ :
      traceOn F x (Aᶜ \ T) ⊆ traceOn F x (pale F A T B \ layer F A 6))
  have sub : pale F A T B \ layer F A 6 ⊆ Aᶜ \ T := sdiff_subset.trans (pale_in F A T B)
  exact (le_antisymm (hit_mono F sub) lo).trans (h.five hx).2

lemma Twin.many (h : Twin F A T B L) : 3 ≤ (broad F A T B).card := by
  by_contra! no
  have q := h.pale_cap.2
  rw [← h.parts,card_union_of_disjoint (separated F A T B)] at q
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (thin F A T B).card)
  have wi := (mem_band.mp (mem_filter.mp hi).1).2
  obtain ⟨z,hz,e⟩ := hit_edge F wi
  have zi := ((F.mem_neighborFinset _ _).mp e).symm
  have a : 0 < hits F z (thin F A T B) := card_pos.mpr ⟨i,mem_trace.mpr ⟨zi,hi⟩⟩
  have b := (h.incidence hz).2
  rw [h.ct] at b
  have := hits_le F z (broad F A T B)
  omega

lemma Twin.none_full (h : Twin F A T B L)
    (hx : x ∈ broad F A T B) (all : ∀ i ∈ B, F.Adj x i) : False := by
  let C := pale F A T B \ layer F A 6
  have s : 3 ≤ C.card := (h.full_pale hx all).symm.le.trans (hits_le _ _ _)
  have ub := h.pale_cap.1
  have split : C.card + (layer F A 6).card = (pale F A T B).card := card_split h.six_pale
  have n := h.three.count.2.2
  have c := card_split h.triples
  rw [h.ct] at c
  have empty : layer F A 3 \ T = ∅ := card_eq_zero.mp (by omega)
  have k : ∀ i ∈ broad F A T B, hits F i C = 3 := by
    intro i hi
    apply h.full_pale hi
    intro j hj
    by_contra miss
    have q := (h.missing hi hj miss).1
    rw [empty] at q
    simp [hits] at q
  have free : ∀ y ∈ C, hits F y (broad F A T B) ≤ 2 := by
    intro y hy
    have a : y ∈ pale F A T B := (mem_sdiff.mp hy).1
    obtain ⟨ry,avoid⟩ := mem_filter.mp a
    have q := h.in_rows ry
    rw [h.avoid_all ry avoid] at q
    have low := h.three.low y (mem_sdiff.mp ry).1
    have ne : hits F y A ≠ 3 := by
      intro p
      have j : y ∈ layer F A 3 \ T := mem_sdiff.mpr
        ⟨mem_layer.mpr ⟨(mem_sdiff.mp ry).1,p⟩,(mem_sdiff.mp ry).2⟩
      rw [empty] at j
      exact notMem_empty _ j
    have sub : broad F A T B ⊆ Aᶜ \ T := fun _ hi => (mem_band.mp (mem_filter.mp hi).1).1
    exact (hit_mono F sub).trans (by omega)
  have v : mass F C (broad F A T B) ≤ C.card * 2 := cap_sum free
  rw [sym_mass,exact_mass k] at v
  have := h.many
  omega

lemma Twin.impossible (h : Twin F A T B L) : False := by
  let E := layer F A 3 \ T
  have s : ∀ i ∈ broad F A T B, 1 ≤ hits F i E ∧ 4 ≤ (broad F A T B).card := by
    intro i hi
    by_contra no
    apply h.none_full hi
    intro z hz
    by_contra miss
    exact no (h.missing hi hz miss)
  have k := h.many
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (broad F A T B).card)
  have c := (s i hi).2
  have d : (broad F A T B).card * 1 ≤ mass F (broad F A T B) E :=
    floor_sum fun j hj => (s j hj).1
  have e : mass F E (broad F A T B) ≤ E.card * 3 := by
    apply cap_sum
    intro j hj
    obtain ⟨j3,jt⟩ := mem_sdiff.mp hj
    have jr : j ∈ Aᶜ \ T := mem_sdiff.mpr ⟨(mem_layer.mp j3).1,jt⟩
    have low := h.avoid_all jr (by
      obtain ⟨t,ht,at'⟩ := hit_edge F (h.outside_sees hj)
      exact h.avoids ht ((F.mem_neighborFinset _ _).mp at'))
    have q := h.in_rows jr
    rw [(mem_layer.mp j3).2,low] at q
    have sub : broad F A T B ⊆ Aᶜ \ T := fun _ z => (mem_band.mp (mem_filter.mp z).1).1
    exact (hit_mono F sub).trans (by omega)
  rw [sym_mass] at e
  have f : E.card ≤ 1 := h.extra
  omega

lemma Frame.require_two (h : Frame F A L) (hu : u ∈ Aᶜ)
    (six : 6 ≤ hits F u A) (l : loss F (traceOn F u Aᶜ) = L)
    (comp : ∀ i ∈ traceOn F u Aᶜ, hits F i A + hits F u A = 9) :
    ∃ v ∈ Aᶜ, hits F v A = 2 := by
  by_contra! no
  have low : ∀ i ∈ Aᶜ, 3 ≤ hits F i A := by
    intro i hi
    have := (h.row i hi).2.1
    have := no i hi
    omega
  have c := h.no_more hu low
  have full : ∀ i ∈ Aᶜ, 4 ≤ hits F i A → F.degree i = 8 := by
    intro i hi big
    apply h.balance (show traceOn F u Aᶜ ⊆ Aᶜ from inter_subset_right) l
    exact mem_sdiff.mpr ⟨hi,fun t => by have := comp i t; omega⟩
  have three : Three F A L := ⟨h,low,full⟩
  exact (three.twins (mem_layer.mpr ⟨hu,le_antisymm c six⟩)).impossible

/- The unique two-row v absorbs all the row deficit. We work with
   the tight cut A ∪ {v}. Here B consists of two columns. -/
abbrev rest (A : Finset (Fin 23)) (v : Fin 23) := Aᶜ \ {v}

structure Two (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A B C : Finset (Fin 23)) (v : Fin 23) (L : ℕ) : Prop
    extends Tight F A {v} B L where
  rv : v ∈ Aᶜ
  sv : hits F v A = 2
  whole : C = traceOn F v (rest A v)

lemma Frame.two (h : Frame F A L) (hv : v ∈ Aᶜ) (s : hits F v A = 2) :
    Two F A (traceOn F v A) (traceOn F v (rest A v)) v L := by
  refine ⟨⟨h,singleton_subset_iff.mpr hv,by simp [indep],?_,?_,inter_subset_right,
    ?_,?_⟩,hv,s,rfl⟩
  · have := (h.row v hv).2.2 s
    rw [loss,sum_singleton]
    omega
  · rw [card_singleton,mass,sum_singleton,s]
  · rw [card_singleton]
    exact s
  intro i hi
  rw [mem_singleton.mp hi]

lemma Two.cb (h : Two F A B C v L) : B.card = 2 := by rw [h.size,card_singleton]

lemma Two.cr (h : Two F A B C v L) : (rest A v).card = 13 := by
  rw [rest,card_sdiff_of_subset h.sub,h.rows,card_singleton]

lemma Two.cc (h : Two F A B C v L) : C.card + L = 6 := by
  have q := h.inside.2
  rw [card_singleton,sym_mass F _ {v},mass,sum_singleton] at q
  rw [h.whole]
  exact q

lemma Two.cs (h : Two F A B C v L) : C ⊆ rest A v := by
  rw [h.whole]
  exact inter_subset_right

lemma Two.ci (h : Two F A B C v L) : indep F C := by
  rw [h.whole]
  exact trace_ind h.tf v _

lemma Two.cm (h : Two F A B C v L) :
    x ∈ C ↔ F.Adj v x ∧ x ∈ rest A v := by rw [h.whole,mem_trace]

lemma Two.sees_v (h : Two F A B C v L) (hx : x ∈ C) : hits F x {v} = 1 :=
  (full_hits.mpr (by simpa using (h.cm.mp hx).1.symm) : hits F x {v} = _).trans (card_singleton v)

lemma Two.skip_v (h : Two F A B C v L) (hx : x ∈ rest A v \ C) : hits F x {v} = 0 := by
  obtain ⟨rx,n⟩ := mem_sdiff.mp hx
  exact (zero_iff F x _).mpr (by
    simp only [mem_singleton,forall_eq]
    exact fun e => n (h.cm.mpr ⟨e.symm,rx⟩))

lemma Two.low (h : Two F A B C v L) (hx : x ∈ rest A v) :
    3 ≤ hits F x A := by
  have b := h.cheap hx
  have c := hits_le F x {v}
  rw [card_singleton] at c
  omega

lemma Two.full (h : Two F A B C v L) (hx : x ∈ Aᶜ) (a : 3 ≤ hits F x A) :
    x ∈ rest A v := by
  refine mem_sdiff.mpr ⟨hx,fun t => ?_⟩
  rw [mem_singleton.mp t,h.sv] at a
  omega

lemma Two.sub_layer (h : Two F A B C v L) {j : ℕ} (a : 3 ≤ j) :
    layer F A j ⊆ rest A v :=
  fun _ hi => h.full (mem_layer.mp hi).1 (a.trans (mem_layer.mp hi).2.ge)

lemma Two.count (h : Two F A B C v L) :
    (layer F A 5).card + 2 * (layer F A 6).card + 3 * (layer F A 7).card =
      10 + L + (layer F A 3).card ∧
    (layer F A 5).card + (layer F A 6).card + (layer F A 7).card ≤ 8 ∧
    2 + L + (layer F A 3).card ≤ (layer F A 6).card + 2 * (layer F A 7).card := by
  have each : ∀ i ∈ Aᶜ, hits F i A + (if hits F i A = 3 then 1 else 0) +
      2 * (if i = v then 1 else 0) =
      4 + (if hits F i A = 5 then 1 else 0) + 2*(if hits F i A = 6 then 1 else 0)
        + 3*(if hits F i A = 7 then 1 else 0) := by
    intro i hi
    by_cases iv : i = v
    · simp [iv,h.sv]
    have := h.low (x := i) (mem_sdiff.mpr ⟨hi,by simpa using iv⟩)
    have := h.ceiling hi
    simp only [if_neg iv]
    split_ifs <;> omega
  have total := sum_congr rfl each
  simp only [sum_add_distrib,← mul_sum,sum_top,sum_const,smul_eq_mul,h.rows] at total
  have fv : Aᶜ.filter (fun i => i = v) = {v} := by
    ext i
    by_cases eq : i = v
    · simp [eq,h.rv]
    simp [eq]
  rw [fv,card_singleton] at total
  change mass F Aᶜ A + (layer F A 3).card + 2 * 1 = 14 * 4 + (layer F A 5).card +
    2 * (layer F A 6).card + 3 * (layer F A 7).card at total
  rw [h.budget.2.1] at total
  have ub : (layer F A 5 ∪ layer F A 6 ∪ layer F A 7).card ≤ 8 := by
    refine h.high_cap (union_subset (union_subset (layer_rows _ _ _) (layer_rows _ _ _))
      (layer_rows _ _ _)) ?_ (fun _ hi s => h.weight (h.full hi (by omega)))
    intro i hi
    rcases mem_union.mp hi with a|a
    · rcases mem_union.mp a with c|c <;> have := (mem_layer.mp c).2 <;> omega
    have := (mem_layer.mp a).2
    omega
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨separate_layer F A (by decide : 5 ≠ 7),separate_layer F A (by decide : 6 ≠ 7)⟩),
    card_union_of_disjoint (separate_layer F A (by decide : 5 ≠ 6))] at ub
  omega

lemma Two.small (h : Two F A B C v L) : layer F A 3 ⊆ C := by
  intro i hi
  by_contra no
  have ir := h.sub_layer (by decide : 3 ≤ 3) hi
  have a := h.cheap ir
  rw [h.skip_v (mem_sdiff.mpr ⟨ir,no⟩),(mem_layer.mp hi).2] at a
  omega

lemma Two.budget3 (h : Two F A B C v L) :
    2 * (layer F A 3).card + L ≤ 4 := by
  have m := h.gain (layer_rows F A 3)
  have no : loss F (layer F A 3) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [h.weight (h.cs (h.small hi)),Nat.sub_self]
  rw [mass_zero F (free_part h.ci h.small),layer_hits,no] at m
  omega

lemma Two.c_avoids (h : Two F A B C v L) (hx : x ∈ C) : hits F x B = 0 :=
  h.avoids (mem_singleton_self v) (h.cm.mp hx).1.symm

lemma Two.off_C (h : Two F A B C v L) (hx : x ∈ band F A {v} B) :
    x ∈ rest A v \ C := by
  obtain ⟨rx,pos⟩ := mem_band.mp hx
  exact mem_sdiff.mpr ⟨rx,fun t => (Nat.ne_of_gt pos) (h.c_avoids t)⟩

lemma Two.seven (h : Two F A B C v L) (hx : x ∈ layer F A 7) :
    x ∈ C ∧ hits F x (rest A v) = 0 := by
  have rx := h.sub_layer (by decide : 3 ≤ 7) hx
  have w := h.in_rows rx
  rw [(mem_layer.mp hx).2] at w
  have cx : x ∈ C := by
    by_contra no
    rw [h.skip_v (mem_sdiff.mpr ⟨rx,no⟩)] at w
    obtain ⟨i,hi,e⟩ := hit_edge F (by omega : 0 < hits F x (Aᶜ \ {v}))
    have a := h.low hi
    have b := h.link ((F.mem_neighborFinset _ _).mp e)
    rw [(mem_layer.mp hx).2] at b
    omega
  rw [h.sees_v cx] at w
  exact ⟨cx,show hits F x (Aᶜ \ {v}) = 0 by omega⟩

lemma Two.high (h : Two F A B C v L) : layer F A 7 ⊆ C :=
  fun _ a => (h.seven a).1

lemma Two.available (h : Two F A B C v L) :
    (layer F A 3).card + (layer F A 7).card + L ≤ 6 := by
  have b := card_le_card (union_subset h.small h.high)
  rw [card_union_of_disjoint (separate_layer F A (by decide : 3 ≠ 7))] at b
  have := h.cc
  omega

/- Moving a shared triple of columns in one step is stronger than
   optimizing the three separate single-column swaps. -/
lemma Two.triple (h : Two F A B C v L)
    (ua : U ⊆ A) (cu : U.card = 3) (sub : I ⊆ rest A v)
    (all : ∀ i ∈ I, U ⊆ F.neighborFinset i) :
    7 * I.card ≤ 14 + mass F I A := by
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < U.card)
  have f : indep F I := fun i hi j hj => common_free h.tf
    ((F.mem_neighborFinset _ _).mp (all i hi hz)).symm
    ((F.mem_neighborFinset _ _).mp (all j hj hz)).symm
  have no : loss F I = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [h.weight (sub hi),Nat.sub_self]
  have m : mass F I U = I.card * U.card := by
    apply exact_mass
    intro i hi
    rw [hits,inter_eq_right.mpr (all i hi)]
  have q := h.charge (sub.trans sdiff_subset) ua
  rw [m,no,mass_zero F f] at q
  have d : (∑ z ∈ U, F.degree z) ≤ U.card * 8 := cap_sum fun i _ => h.top i
  rw [cu] at d q
  omega

lemma Two.six (h : Two F A B C v L) (hx : x ∈ layer F A 6) :
    x ∈ rest A v \ C ∧ traceOn F x (rest A v) = layer F A 3 ∧
    (layer F A 3).card = 2 := by
  have rx := h.sub_layer (by decide : 3 ≤ 6) hx
  have d := h.in_rows rx
  rw [(mem_layer.mp hx).2] at d
  change 6 + _ + hits F x (rest A v) = 8 at d
  have s : traceOn F x (rest A v) ⊆ layer F A 3 := by
    intro i hi
    obtain ⟨e,ir⟩ := mem_trace.mp hi
    have := h.low ir
    have q := h.link e
    rw [(mem_layer.mp hx).2] at q
    exact mem_layer.mpr ⟨(mem_sdiff.mp ir).1,by omega⟩
  have no : x ∉ C := by
    intro cx
    rw [h.sees_v cx] at d
    obtain ⟨i,hi,e⟩ := hit_edge F (by omega : 0 < hits F x (rest A v))
    exact h.ci x cx i (h.small (s (mem_inter.mpr ⟨e,hi⟩))) ((F.mem_neighborFinset _ _).mp e)
  have r : x ∈ rest A v \ C := mem_sdiff.mpr ⟨rx,no⟩
  rw [h.skip_v r] at d
  have c := card_le_card s
  change hits F x (rest A v) ≤ _ at c
  have := h.budget3
  exact ⟨r,eq_of_subset_of_card_le s (show _ ≤ hits F x (rest A v) by omega),by omega⟩

lemma Two.six_same {i j : Fin 23} (h : Two F A B C v L) (hx : x ∈ layer F A 6)
    (hi : i ∈ layer F A 3) (hj : j ∈ layer F A 3) :
    traceOn F i A = traceOn F j A := by
  have q := (h.six hx).2.1
  have a : F.Adj x i := (mem_trace.mp (q.symm ▸ hi : i ∈ traceOn F x (rest A v))).1
  have b : F.Adj x j := (mem_trace.mp (q.symm ▸ hj : j ∈ traceOn F x (rest A v))).1
  exact h.unique_six (mem_layer.mp hx).2 a (mem_layer.mp hi).2 b (mem_layer.mp hj).2

lemma Two.spots (h : Two F A B C v L) (hz : z ∈ B) :
    2 * hits F z (thin F A {v} B) + (layer F A 7).card ≤ 7 := by
  let R := rest A v
  let U := traceOn F z R
  have s : U ⊆ R := inter_subset_right
  have d : Disjoint U (layer F A 7) := by
    refine disjoint_left.mpr fun i hi a => ?_
    exact (zero_iff F i B).mp (h.c_avoids (h.high a)) z hz (mem_trace.mp hi).1.symm
  have f : indep F (U ∪ layer F A 7) := by
    apply join_free (trace_ind h.tf z R) (free_part h.ci h.high)
    intro i hi j hj e
    exact (zero_iff F j R).mp (h.seven hj).2 i (s hi) e.symm
  have b := h.full_cap f (fun _ hi => h.weight
    (union_subset s (h.high.trans h.cs) hi))
  rw [card_union_of_disjoint d] at b
  have a := splits F z A
  rw [indep_hits F h.ai (h.ba hz),zero_add] at a
  have n := intersect_add F z h.sub
  rw [h.column hz,card_singleton,a] at n
  change 1 + U.card = _ at n
  obtain ⟨e,c⟩ := h.incidence hz
  rw [card_singleton] at e c
  omega

/- With different three-row supports there are no six-rows.
   Here the capitalized types record only local graph data. -/
structure Flat (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A B C : Finset (Fin 23)) (v : Fin 23) (L : ℕ) : Prop
    extends Two F A B C v L where
  diff : ∀ i ∈ layer F A 3, ∀ j ∈ layer F A 3,
    traceOn F i A = traceOn F j A → i = j

lemma Flat.zero6 (h : Flat F A B C v L) : (layer F A 6).card = 0 := by
  by_contra! no
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
  obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp
    (by rw [(h.six hx).2.2]; decide : 1 < (layer F A 3).card)
  exact d (h.diff i hi j hj (h.six_same hx hi hj))

lemma Flat.five (h : Flat F A B C v L) (hx : x ∈ broad F A {v} B) :
    hits F x A = 5 ∧ hits F x (rest A v) = 3 := by
  have bx : x ∈ band F A {v} B := (mem_filter.mp hx).1
  have rx := (mem_band.mp bx).1
  have ax := (mem_sdiff.mp rx).1
  have a := h.ceiling ax
  have b : 5 ≤ hits F x A := (mem_filter.mp hx).2
  have no : hits F x A ≠ 6 := fun s => Nat.ne_of_gt
    (card_pos.mpr ⟨x,mem_layer.mpr ⟨ax,s⟩⟩) h.zero6
  have no' : hits F x A ≠ 7 := fun s =>
    (mem_sdiff.mp (h.off_C bx)).2 (h.high (mem_layer.mpr ⟨ax,s⟩))
  have p := h.in_rows rx
  rw [(h.on_band bx).1] at p
  unfold rest
  omega

lemma Flat.ineq (h : Flat F A B C v L) (hz : z ∈ B) :
    hits F z (thin F A {v} B) + 1 ≤ hits F z (broad F A {v} B) ∧
    hits F z (thin F A {v} B) ≤ 3 ∧
    (0 < (layer F A 3).card → hits F z (thin F A {v} B) ≤ 2) := by
  have w := (h.incidence hz).2
  rw [card_singleton] at w
  have s := h.spots hz
  have v := h.count.2.2
  rw [h.zero6] at v
  omega

lemma Flat.single (h : Flat F A B C v L)
    (hx : x ∈ broad F A {v} B) (hz : z ∈ B) (miss : ¬ F.Adj x z)
    (hy : y ∈ layer F A 3) (e : F.Adj x y) :
    traceOn F y A = (A \ traceOn F x A).erase z := by
  have nz : z ∈ A \ traceOn F x A :=
    mem_sdiff.mpr ⟨h.ba hz,fun t => miss (mem_trace.mp t).1⟩
  apply eq_of_subset_of_card_le
  · intro j hj
    refine mem_erase.mpr ⟨?_,trace_subset e.symm h.tf A hj⟩
    rintro rfl
    exact (zero_iff F y B).mp (h.c_avoids (h.small hy)) j hz (mem_trace.mp hj).1
  rw [card_erase_of_mem nz,card_sdiff_of_subset inter_subset_right,h.ca]
  change 9 - hits F x A - 1 ≤ hits F y A
  rw [(h.five hx).1,(mem_layer.mp hy).2]

lemma Flat.low_count (h : Flat F A B C v L)
    (hx : x ∈ broad F A {v} B) (hz : z ∈ B) (miss : ¬ F.Adj x z) :
    hits F x (layer F A 3) ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨e,hi⟩ := mem_trace.mp hi
  obtain ⟨f,hj⟩ := mem_trace.mp hj
  exact h.diff i hi j hj ((h.single hx hz miss hi e).trans (h.single hx hz miss hj f).symm)

lemma Flat.must (h : Flat F A B C v L)
    (hx : x ∈ broad F A {v} B) (hz : z ∈ B) (miss : ¬ F.Adj x z) :
    2 ≤ hits F z (thin F A {v} B) ∧
    ((layer F A 3).card = 0 → hits F z (thin F A {v} B) = 3) ∧
    (∀ i ∈ traceOn F z (thin F A {v} B), F.Adj x i) ∧
    ((layer F A 3).card = 1 → ∀ y ∈ layer F A 3, F.Adj x y) := by
  let I := traceOn F z (thin F A {v} B)
  let J := traceOn F x I
  have sub : traceOn F x (rest A v) ⊆ traceOn F x (layer F A 3) ∪ J := by
    intro i hi
    obtain ⟨e,ir⟩ := mem_trace.mp hi
    by_cases q : hits F i A = 3
    · exact mem_union_left _ (mem_trace.mpr ⟨e,mem_layer.mpr ⟨(mem_sdiff.mp ir).1,q⟩⟩)
    have := h.low ir
    obtain ⟨it,zi⟩ := h.opposite hx hz miss ir e (by omega)
    exact mem_union_right _ (mem_trace.mpr ⟨e,mem_trace.mpr ⟨zi,it⟩⟩)
  have pay := (card_le_card sub).trans (card_union_le _ _)
  change hits F x (rest A v) ≤ hits F x (layer F A 3) + hits F x I at pay
  rw [(h.five hx).2] at pay
  have low := h.low_count hx hz miss
  have t := hits_le F x (layer F A 3)
  have s := hits_le F x I
  obtain ⟨_,cap,imp⟩ := h.ineq hz
  change I.card ≤ 3 at cap
  change 0 < (layer F A 3).card → I.card ≤ 2 at imp
  change 2 ≤ I.card ∧ ((layer F A 3).card = 0 → I.card = 3) ∧ _
  refine ⟨by omega,by omega,full_hits.mp (show hits F x I = I.card by omega),?_⟩
  intro b
  exact full_hits.mp (show hits F x (layer F A 3) = (layer F A 3).card by omega)

lemma two_cover {i j : Fin 23} (e : B = {i,j}) (sub : ∀ x ∈ X, 0 < hits F x B) :
    traceOn F i X ∪ traceOn F j X = X := by
  apply Subset.antisymm (union_subset inter_subset_right inter_subset_right)
  intro x hx
  obtain ⟨z,hz,n⟩ := hit_edge F (sub x hx)
  have a := ((F.mem_neighborFinset _ _).mp n).symm
  rw [e] at hz
  rcases mem_insert.mp hz with rfl|b
  · exact mem_union_left _ (mem_trace.mpr ⟨a,hx⟩)
  rw [mem_singleton.mp b] at a
  exact mem_union_right _ (mem_trace.mpr ⟨a,hx⟩)

lemma Flat.off (h : Flat F A B C v L)
    (hx : x ∈ broad F A {v} B) {i j : Fin 23} (e : B = {i,j}) (miss : ¬ F.Adj x j) :
    F.Adj x i ∧ Disjoint (traceOn F i (thin F A {v} B)) (traceOn F j (thin F A {v} B)) ∧
    (thin F A {v} B).card = hits F i (thin F A {v} B) + hits F j (thin F A {v} B) := by
  have a : F.Adj x i := by
    obtain ⟨z,hz,k⟩ := hit_edge F (mem_band.mp (mem_filter.mp hx).1).2
    have d := (F.mem_neighborFinset _ _).mp k
    rw [e] at hz
    rcases mem_insert.mp hz with rfl|b
    · exact d
    rw [mem_singleton.mp b] at d
    exact False.elim (miss d)
  have jB : j ∈ B := by rw [e]; simp
  have d : Disjoint (traceOn F i (thin F A {v} B)) (traceOn F j (thin F A {v} B)) := by
    refine disjoint_left.mpr fun k hi hj => ?_
    exact common_free h.tf a ((h.must hx jB miss).2.2.1 k hj) (mem_trace.mp hi).1
  refine ⟨a,d,?_⟩
  have u := two_cover (F := F) (X := thin F A {v} B) e (fun _ q => (mem_band.mp (mem_filter.mp q).1).2)
  exact (congrArg Finset.card u.symm).trans (card_union_of_disjoint d)

/- Delete both columns and take all the rows in the band
   adjacent to i. This controls the imbalance between the columns. -/
lemma Flat.pair_cut (h : Flat F A B C v L) {i j : Fin 23}
    (ne : i ≠ j) (e : B = {i,j}) :
    2 + 3 * hits F i (thin F A {v} B) + hits F j (thin F A {v} B) +
      hits F i (broad F A {v} B) + hits F j (broad F A {v} B) ≤
      2 * (band F A {v} B).card := by
  let D := band F A {v} B
  let W := traceOn F i D
  let X := thin F A {v} B
  let Y := broad F A {v} B
  have bi : i ∈ B := by rw [e]; simp
  have bj : j ∈ B := by rw [e]; simp
  have p : X ∪ Y = D := h.parts
  have d : Disjoint X Y := separated F A {v} B
  have w : W.card = hits F i X + hits F i Y := by
    change hits F i D = _
    rw [← p,hit_join F i d]
  have z : hits F j D = hits F j X + hits F j Y := by rw [← p,hit_join F j d]
  have count : mass F W A = hits F i X * 4 + hits F i Y * 5 := by
    have parts : W = traceOn F i X ∪ traceOn F i Y := by
      unfold W traceOn
      rw [← p,inter_union_distrib_left]
    have a : ∀ t ∈ traceOn F i X, hits F t A = 4 :=
      fun _ hi => (mem_filter.mp (mem_trace.mp hi).2).2
    have b : ∀ t ∈ traceOn F i Y, hits F t A = 5 :=
      fun _ hi => (h.five (mem_trace.mp hi).2).1
    rw [parts,mass_join F (d.mono inter_subset_right inter_subset_right),exact_mass a,exact_mass b]
  have both : mass F W B + D.card = 2 * W.card + hits F j D := by
    have u : W ∪ traceOn F j D = D := two_cover e (fun _ q => (mem_band.mp q).2)
    have q := card_union_add_card_inter W (traceOn F j D)
    have b : W ∩ traceOn F j D = traceOn F j W := by
      ext k
      simp only [W,traceOn,mem_inter]
      tauto
    rw [u,b] at q
    change D.card + hits F j W = W.card + hits F j D at q
    have all : hits F i W = W.card := full_hits.mpr fun _ a => (mem_trace.mp a).1
    rw [sym_mass F W B,e,mass,sum_pair ne,all]
    omega
  have sub : W ⊆ rest A v := fun _ q => (mem_band.mp (mem_trace.mp q).2).1
  have t := h.hit sub h.ba
  have nt : mass F W {v} = 0 := sum_eq_zero fun _ q => (h.on_band (mem_trace.mp q).2).1
  have vb : mass F {v} B = 2 := by
    have ab : B ⊆ F.neighborFinset v := by
      rw [← h.same v (mem_singleton_self v)]
      exact inter_subset_left
    rw [mass,sum_singleton,hits,inter_eq_right.mpr ab,h.cb]
  have deg : (∑ z ∈ B, F.degree z) = 2 + W.card + hits F j D := by
    have a : F.degree i = ({v} : Finset _).card + hits F i X + hits F i Y := (h.incidence bi).1
    have b : F.degree j = ({v} : Finset _).card + hits F j X + hits F j Y := (h.incidence bj).1
    rw [e,sum_pair ne,a,b,card_singleton]
    omega
  rw [deg,vb,nt,count,mass_zero F (trace_ind h.tf i D)] at t
  change 2 + 3 * hits F i X + hits F j X + hits F i Y + hits F j Y ≤ 2 * D.card
  omega

lemma Flat.some_miss (h : Flat F A B C v L) :
    ∃ j ∈ B, hits F j (broad F A {v} B) < (broad F A {v} B).card := by
  obtain ⟨i,j,ne,e⟩ := card_eq_two.mp h.cb
  by_contra! no
  have bi : i ∈ B := by rw [e]; simp
  have bj : j ∈ B := by rw [e]; simp
  have c := h.pair_cut ne e
  have ej : B = {j,i} := e.trans (pair_comm i j)
  have d := h.pair_cut ne.symm ej
  have u := two_cover (F := F) (X := thin F A {v} B) e (fun _ q => (mem_band.mp (mem_filter.mp q).1).2)
  have s := card_union_le (traceOn F i (thin F A {v} B)) (traceOn F j (thin F A {v} B))
  rw [u] at s
  change _ ≤ hits F i (thin F A {v} B) + hits F j (thin F A {v} B) at s
  have w := card_union_of_disjoint (separated F A {v} B)
  rw [h.parts] at w
  have := no i bi
  have := no j bj
  omega

lemma a_miss {j : Fin 23} (lt : hits F j X < X.card) : ∃ t ∈ X, ¬ F.Adj j t := by
  by_contra! no
  exact lt.ne (full_hits.mpr no)

lemma Flat.triple {k : Fin 23} (h : Flat F A B C v L)
    (b : (layer F A 3).card = 1) (hy : y ∈ layer F A 3)
    {j : Fin 23} (bj : j ∈ B)
    (lt : hits F j (broad F A {v} B) < (broad F A {v} B).card)
    (hk : k ∈ thin F A {v} B) (e : F.Adj j k) :
    traceOn F y A ⊆ F.neighborFinset k := by
  obtain ⟨x,hx,miss⟩ := a_miss lt
  have m := h.must hx bj (fun a => miss a.symm)
  have xy := m.2.2.2 b y hy
  have xk := m.2.2.1 k (mem_trace.mpr ⟨e,hk⟩)
  have q : hits F k A = 4 := (mem_filter.mp hk).2
  have p := trace_comp h.tf xk.symm
    (show hits F k A + hits F x A = A.card by rw [q,(h.five hx).1,h.ca])
  exact (trace_subset xy.symm h.tf A).trans (p ▸ (inter_subset_left :
    traceOn F k A ⊆ F.neighborFinset k))

lemma Flat.not_both (h : Flat F A B C v L)
    {i j : Fin 23} (e : B = {i,j}) (b : (layer F A 3).card = 1)
    (lt : hits F i (broad F A {v} B) < (broad F A {v} B).card)
    (lt' : hits F j (broad F A {v} B) < (broad F A {v} B).card)
    (n : 4 ≤ (thin F A {v} B).card) : False := by
  let X := thin F A {v} B
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (layer F A 3).card)
  have sy := (mem_layer.mp hy).2
  have ny : y ∉ X := by
    intro a
    have q : hits F y A = 4 := (mem_filter.mp a).2
    omega
  have u := two_cover (F := F) (X := X) e (fun _ q => (mem_band.mp (mem_filter.mp q).1).2)
  have sub : insert y X ⊆ rest A v :=
    insert_subset_iff.mpr ⟨h.cs (h.small hy),fun _ q => (mem_band.mp (mem_filter.mp q).1).1⟩
  have q := h.toTwo.triple (show traceOn F y A ⊆ A from inter_subset_right) sy sub (by
    intro k hk
    rcases mem_insert.mp hk with rfl|a
    · exact inter_subset_left
    rw [← u] at a
    rcases mem_union.mp a with c|c
    · exact h.triple b hy (by rw [e]; simp : i ∈ B) lt (mem_trace.mp c).2 (mem_trace.mp c).1
    exact h.triple b hy (by rw [e]; simp : j ∈ B) lt' (mem_trace.mp c).2 (mem_trace.mp c).1)
  have w : mass F X A = X.card * 4 := exact_mass fun _ a => (mem_filter.mp a).2
  rw [card_insert_of_notMem ny,mass_insert F ny,sy,w] at q
  change 4 ≤ X.card at n
  omega

lemma Flat.outside_full (h : Flat F A B C v L)
    {i j : Fin 23} (e : B = {i,j}) (l : L = 2)
    (f : 3 ≤ (layer F A 7).card) (c : (band F A {v} B).card = 7 + L)
    (all : hits F i (broad F A {v} B) = (broad F A {v} B).card) : False := by
  have bj : j ∈ B := by rw [e]; simp
  have cap := (h.ineq bj).1
  obtain ⟨x,hx,jx⟩ := hit_edge F (by omega : 0 < hits F j (broad F A {v} B))
  have a : ∀ t ∈ B, F.Adj x t := by
    intro t ht
    rw [e] at ht
    rcases mem_insert.mp ht with rfl|b
    · exact (full_hits.mp all x hx).symm
    rw [mem_singleton.mp b]
    exact ((F.mem_neighborFinset _ _).mp jx).symm
  have sub : band F A {v} B ⊆ rest A v \ C := fun _ q => h.off_C q
  have z := card_split h.cs
  rw [h.cr] at z
  have d := h.cc
  have eq := eq_of_subset_of_card_le sub (by omega)
  have cut : traceOn F x (rest A v) ⊆ C \ layer F A 7 := by
    intro y hy
    obtain ⟨xy,ry⟩ := mem_trace.mp hy
    have cy : y ∈ C := by
      by_contra no
      have q : y ∈ band F A {v} B := by rw [eq]; exact mem_sdiff.mpr ⟨ry,no⟩
      obtain ⟨t,ht,yt⟩ := hit_edge F (mem_band.mp q).2
      exact common_free h.tf xy (a t ht) ((F.mem_neighborFinset _ _).mp yt)
    exact mem_sdiff.mpr ⟨cy,fun q => (zero_iff F y _).mp (h.seven q).2 x
      (mem_band.mp (mem_filter.mp hx).1).1 xy.symm⟩
  have r := card_le_card cut
  change hits F x (rest A v) ≤ _ at r
  rw [(h.five hx).2] at r
  have := card_split h.high
  omega

lemma flat_numbers {a b d p q r g f l : ℕ}
    (sa : a + 1 ≤ p ∧ a ≤ 3 ∧ (0 < b → a ≤ 2))
    (sd : d + 1 ≤ q ∧ d ≤ 3 ∧ (0 < b → d ≤ 2))
    (wide : g = a + d + r) (cap : g ≤ 7 + l)
    (k : 2 + 3*d + a + q + p ≤ 2*g)
    (pl : p ≤ r) (ql : q < r)
    (fd : 2 ≤ d ∧ (b = 0 → d = 3))
    (fa : p < r → 2 ≤ a ∧ (b = 0 → a = 3))
    (lo : 2 + l + b ≤ 2*f) (hi : b + f + l ≤ 6) (lb : 2*b + l ≤ 4) :
    (b = 1 ∧ p < r ∧ 4 ≤ a + d) ∨ (l = 2 ∧ 3 ≤ f ∧ g = 7 + l ∧ p = r) := by
  by_cases z : b = 0
  · have := fd.2 z
    by_cases w : p < r
    · have := (fa w).2 z
      omega
    omega
  by_cases w : p < r
  · have := (fa w).1
    omega
  omega

lemma Flat.impossible (h : Flat F A B C v L) : False := by
  obtain ⟨j,bj,lt⟩ := h.some_miss
  obtain ⟨i,bi,ne⟩ : ∃ i ∈ B, i ≠ j := by
    have p : 0 < (B.erase j).card := by rw [card_erase_of_mem bj,h.cb]; decide
    obtain ⟨i,hi⟩ := card_pos.mp p
    exact ⟨i,(mem_erase.mp hi).2,(mem_erase.mp hi).1⟩
  have e : B = {i,j} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨bi,singleton_subset_iff.mpr bj⟩)
    simp [h.cb,ne]
  obtain ⟨x,hx,jx⟩ := a_miss lt
  have miss := fun a : F.Adj x j => jx a.symm
  have s := (h.off hx e miss).2.2
  have d := card_union_of_disjoint (separated F A {v} B)
  rw [h.parts,s] at d
  have cap := card_le_card (show band F A {v} B ⊆ rest A v \ C from fun _ q => h.off_C q)
  have z := card_split h.cs
  rw [h.cr] at z
  have cc := h.cc
  have k := h.pair_cut ne.symm (e.trans (pair_comm i j))
  have m := h.must hx bj miss
  have count := h.count.2.2
  rw [h.zero6,zero_add] at count
  have q := flat_numbers (h.ineq bi) (h.ineq bj) d (by omega) k (hits_le _ _ _) lt
    ⟨m.1,m.2.1⟩ (by
      intro lt'
      obtain ⟨y,hy,iy⟩ := a_miss lt'
      have w := h.must hy bi (fun a => iy a.symm)
      exact ⟨w.1,w.2.1⟩) count h.available h.budget3
  rcases q with ⟨b,lt',upper⟩|⟨l,f,c,w⟩
  · exact h.not_both e b lt' lt (by rw [s]; exact upper)
  exact h.outside_full e l f c w

/- There are two three-rows with the same support Y. They are twins.
   K denotes the pair, N is the remaining eleven-row graph. -/
structure Same (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A B C K Y : Finset (Fin 23)) (v : Fin 23) (L : ℕ) : Prop
    extends Two F A B C v L where
  which : K = layer F A 3
  ck : K.card = 2
  ya : Y ⊆ A
  cy : Y.card = 3
  yy : ∀ i ∈ K, traceOn F i A = Y

lemma Two.equal_case (h : Two F A B C v L)
    (hx : x ∈ layer F A 3) (hy : y ∈ layer F A 3) (ne : x ≠ y)
    (q : traceOn F x A = traceOn F y A) :
    Same F A B C (layer F A 3) (traceOn F x A) v L := by
  have b := h.budget3
  have lt := one_lt_card.mpr ⟨x,hx,y,hy,ne⟩
  have k : (layer F A 3).card = 2 := by omega
  have eq : ({x,y} : Finset _) = layer F A 3 := by
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩)
    simp [k,ne]
  refine ⟨h,rfl,k,inter_subset_right,(mem_layer.mp hx).2,?_⟩
  intro i hi
  rw [← eq] at hi
  rcases mem_insert.mp hi with rfl|a
  · rfl
  rw [mem_singleton.mp a,q]

lemma Same.zero (h : Same F A B C K Y v L) : L = 0 := by
  have q := h.budget3
  rw [← h.which,h.ck] at q
  omega

lemma Same.kc (h : Same F A B C K Y v L) : K ⊆ C := by rw [h.which]; exact h.small

lemma Same.ki (h : Same F A B C K Y v L) : indep F K := free_part h.ci h.kc

lemma Same.kn (h : Same F A B C K Y v L) : K ⊆ rest A v := h.kc.trans h.cs

lemma Same.sk (h : Same F A B C K Y v L) (hx : x ∈ K) : hits F x A = 3 :=
  (mem_layer.mp (show x ∈ layer F A 3 by rw [← h.which]; exact hx)).2

lemma Same.k_degree (h : Same F A B C K Y v L) (hx : x ∈ K) :
    hits F x (rest A v) = 4 := by
  have c := h.in_rows (h.kn hx)
  rw [h.sk hx,h.sees_v (h.kc hx)] at c
  unfold rest
  omega

lemma Same.cost (h : Same F A B C K Y v L) :
    mass F (rest A v \ K) (rest A v \ K) = 20 := by
  have m : mass F K (rest A v) = K.card * 4 := exact_mass fun _ hx => h.k_degree hx
  have d := ind_account F h.kn h.ki
  rw [m,h.ck] at d
  have c := h.inside.1
  rw [card_singleton] at c
  change mass F (rest A v) (rest A v) + _ = _ at c
  omega

lemma Same.floor (h : Same F A B C K Y v L) (hx : x ∈ rest A v \ K) :
    4 ≤ hits F x A := by
  obtain ⟨rx,n⟩ := mem_sdiff.mp hx
  have a := h.low rx
  by_contra! no
  rw [h.which] at n
  exact n (mem_layer.mpr ⟨(mem_sdiff.mp rx).1,by omega⟩)

lemma Same.other (h : Same F A B C K Y v L) (hx : x ∈ rest A v \ C) :
    4 ≤ hits F x A := h.floor (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
      fun k => (mem_sdiff.mp hx).2 (h.kc k)⟩)

lemma Same.across (h : Same F A B C K Y v L) (hx : x ∈ rest A v \ C)
    (hi : y ∈ K) : F.Adj x y ↔ hits F x Y = 0 := by
  constructor
  · intro e
    rw [zero_iff,← h.yy y hi]
    intro z hz a
    exact disjoint_left.mp (traces_disjoint h.tf e A)
      (mem_trace.mpr ⟨a,(mem_trace.mp hz).2⟩) hz
  intro no
  by_contra miss
  have ne : x ≠ y := by rintro rfl; exact (mem_sdiff.mp hx).2 (h.kc hi)
  have d : Disjoint (traceOn F x A) (traceOn F y A) := by
    rw [h.yy y hi]
    exact disjoint_left.mpr fun _ a b => (zero_iff F x Y).mp no _ b (mem_trace.mp a).1
  obtain ⟨z,hz,a,_,c⟩ := h.toFrame.outside ne miss d
  have nz : z ≠ v := by
    rintro rfl
    exact (mem_sdiff.mp hx).2 (h.cm.mpr ⟨a.symm,(mem_sdiff.mp hx).1⟩)
  have := h.low (x := z) (mem_sdiff.mpr ⟨hz,by simpa using nz⟩)
  have := h.other hx
  rw [h.sk hi] at c
  omega

variable {N : Finset (Fin 23)}

/- N consists of X, Z and the last three vertices T. X lies in C,
   Z meets both twins. The three in T touch both column sets. -/
structure Triad (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A B C K Y N X Z T : Finset (Fin 23)) (v : Fin 23) (L : ℕ) : Prop
    extends Same F A B C K Y v L where
  nn : N = rest A v \ K
  xx : X = C \ K
  zz : ∀ i, i ∈ Z ↔ i ∈ rest A v \ C ∧ hits F i Y = 0
  tt : T = (rest A v \ C) \ Z

lemma Same.make (h : Same F A B C K Y v L) :
    ∃ (N X Z T : Finset (Fin 23)), Triad F A B C K Y N X Z T v L := by
  let Z := (rest A v \ C).filter (fun i => hits F i Y = 0)
  exact ⟨_,_,Z,_,h,rfl,rfl,fun _ => mem_filter,rfl⟩

lemma Triad.nr (h : Triad F A B C K Y N X Z T v L) : N ⊆ rest A v := by
  rw [h.nn]; exact sdiff_subset

lemma Triad.low4 (h : Triad F A B C K Y N X Z T v L) (hx : x ∈ N) :
    4 ≤ hits F x A := h.floor (h.nn ▸ hx)

lemma Triad.xc (h : Triad F A B C K Y N X Z T v L) : X ⊆ C := by
  rw [h.xx]; exact sdiff_subset

lemma Triad.zr (h : Triad F A B C K Y N X Z T v L) : Z ⊆ rest A v \ C :=
  fun i a => ((h.zz i).mp a).1

lemma Triad.tr (h : Triad F A B C K Y N X Z T v L) : T ⊆ rest A v \ C := by
  rw [h.tt]; exact sdiff_subset

lemma Triad.trace (h : Triad F A B C K Y N X Z T v L) (hy : y ∈ K) :
    traceOn F y (rest A v) = Z := by
  ext i
  rw [h.zz,mem_trace]
  constructor
  · rintro ⟨e,ir⟩
    have d := mem_sdiff.mpr ⟨ir,fun a => h.ci y (h.kc hy) i a e⟩
    exact ⟨d,(h.across d hy).mp e.symm⟩
  rintro ⟨d,iz⟩
  exact ⟨((h.across d hy).mpr iz).symm,(mem_sdiff.mp d).1⟩

lemma Triad.cx (h : Triad F A B C K Y N X Z T v L) : X.card = 4 := by
  rw [h.xx,card_sdiff_of_subset h.kc,h.ck]
  have := h.cc
  have := h.zero
  omega

lemma Triad.cz (h : Triad F A B C K Y N X Z T v L) : Z.card = 4 := by
  obtain ⟨y,hy⟩ := card_pos.mp (by rw [h.ck]; decide : 0 < K.card)
  rw [← h.trace hy]
  exact h.k_degree hy

lemma Triad.ct (h : Triad F A B C K Y N X Z T v L) : T.card = 3 := by
  rw [h.tt,card_sdiff_of_subset h.zr,card_sdiff_of_subset h.cs,h.cr,h.cz]
  have := h.cc
  have := h.zero
  omega

lemma Triad.tn (h : Triad F A B C K Y N X Z T v L) : T ⊆ N := by
  rw [h.nn]
  intro i hi
  obtain ⟨a,b⟩ := mem_sdiff.mp (h.tr hi)
  exact mem_sdiff.mpr ⟨a,fun z => b (h.kc z)⟩

lemma Triad.xz (h : Triad F A B C K Y N X Z T v L) : Disjoint X Z :=
  disjoint_left.mpr fun _ a b => (mem_sdiff.mp (h.zr b)).2 (h.xc a)

lemma Triad.outer (h : Triad F A B C K Y N X Z T v L) :
    N \ T = X ∪ Z := by
  ext i
  have a : i ∈ K → i ∈ C := fun hi => h.kc hi
  have b : i ∈ Z → i ∈ rest A v ∧ i ∉ C := fun hi => mem_sdiff.mp (h.zr hi)
  have c : i ∈ C → i ∈ rest A v := fun hi => h.cs hi
  rw [h.nn,h.tt,h.xx]
  constructor
  · intro j
    obtain ⟨k,d⟩ := mem_sdiff.mp j
    obtain ⟨r,n⟩ := mem_sdiff.mp k
    by_cases q : i ∈ C
    · exact mem_union_left _ (mem_sdiff.mpr ⟨q,n⟩)
    exact mem_union_right _ (Classical.byContradiction fun t => d (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨r,q⟩,t⟩))
  intro j
  rcases mem_union.mp j with q|q
  · obtain ⟨m,n⟩ := mem_sdiff.mp q
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨c m,n⟩,fun d =>
      (mem_sdiff.mp (mem_sdiff.mp d).1).2 m⟩
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(b q).1,fun k =>
    (b q).2 (a k)⟩,fun d => (mem_sdiff.mp d).2 q⟩

lemma Triad.xi (h : Triad F A B C K Y N X Z T v L) : indep F X := free_part h.ci h.xc

lemma Triad.zi (h : Triad F A B C K Y N X Z T v L) : indep F Z := by
  obtain ⟨y,hy⟩ := card_pos.mp (by rw [h.ck]; decide : 0 < K.card)
  rw [← h.trace hy]
  exact trace_ind h.tf y _

lemma Triad.usesY (h : Triad F A B C K Y N X Z T v L) (hx : x ∈ T) :
    0 < hits F x Y := by
  have n : x ∉ Z := (mem_sdiff.mp (show x ∈ (rest A v \ C) \ Z by rw [← h.tt]; exact hx)).2
  exact Nat.pos_of_ne_zero (fun e => n ((h.zz x).mpr ⟨h.tr hx,e⟩))

lemma Triad.usesB (h : Triad F A B C K Y N X Z T v L) (hx : x ∈ T) :
    0 < hits F x B := by
  by_contra! no
  have r := h.tr hx
  obtain ⟨rx,n⟩ := mem_sdiff.mp r
  have miss : ¬ F.Adj x v := fun e => n (h.cm.mpr ⟨e.symm,rx⟩)
  have ne : x ≠ v := fun e => (mem_sdiff.mp rx).2 (mem_singleton.mpr e)
  have d : Disjoint (traceOn F x A) (traceOn F v A) := by
    rw [h.same v (mem_singleton_self v)]
    exact disjoint_left.mpr fun _ a b =>
      (zero_iff F x B).mp (Nat.eq_zero_of_le_zero no) _ b (mem_trace.mp a).1
  obtain ⟨i,hi,e,f,u⟩ := h.toFrame.outside ne miss d
  have ir : i ∈ rest A v := mem_sdiff.mpr ⟨hi,fun m => f.ne (mem_singleton.mp m).symm⟩
  have := h.low ir
  have := h.other r
  rw [h.sv] at u
  have k : i ∈ K := by rw [h.which]; exact mem_layer.mpr ⟨hi,by omega⟩
  exact (h.usesY hx).ne' ((h.across r k).mp e)

lemma Triad.outside (h : Triad F A B C K Y N X Z T v L) (hx : x ∈ N \ T) :
    hits F x B = 0 ∨ hits F x Y = 0 := by
  rw [h.outer] at hx
  rcases mem_union.mp hx with a|a
  · exact Or.inl (h.c_avoids (h.xc a))
  exact Or.inr ((h.zz x).mp a).2

lemma Triad.balance (h : Triad F A B C K Y N X Z T v L) (hx : x ∈ N) :
    hits F x A + hits F x {v} + hits F x K + hits F x N = 8 := by
  rw [h.nn,add_assoc,intersect_add F x h.kn]
  exact h.in_rows (h.nr hx)

lemma Triad.wx (h : Triad F A B C K Y N X Z T v L) (hx : x ∈ N \ T) (a : x ∈ X) :
    hits F x A + hits F x N = 7 := by
  have p := h.balance (mem_sdiff.mp hx).1
  have k : hits F x K = 0 :=
    (zero_iff F x K).mpr fun _ t => h.ci x (h.xc a) _ (h.kc t)
  rw [h.sees_v (h.xc a),k] at p
  omega

lemma Triad.wz (h : Triad F A B C K Y N X Z T v L) (hx : x ∈ N \ T) (a : x ∈ Z) :
    hits F x A + hits F x N = 6 := by
  have p := h.balance (mem_sdiff.mp hx).1
  have k : hits F x K = K.card := full_hits.mpr fun i hi =>
    (h.across (h.zr a) hi).mpr ((h.zz x).mp a).2
  rw [h.skip_v (h.zr a),k,h.ck] at p
  omega

lemma Triad.wt (h : Triad F A B C K Y N X Z T v L) (hx : x ∈ T) :
    hits F x A + hits F x N = 8 := by
  have p := h.balance (h.tn hx)
  have k : hits F x K = 0 := (zero_iff F x K).mpr fun _ t e =>
    (h.usesY hx).ne' ((h.across (h.tr hx) t).mp e)
  rw [h.skip_v (h.tr hx),k] at p
  omega

lemma Triad.hi (h : Triad F A B C K Y N X Z T v L)
    (e : F.Adj x y) (hy : y ∈ N) : hits F x A ≤ 5 := by
  have := h.link e
  have := h.low4 hy
  omega

abbrev quint (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A T : Finset (Fin 23)) := T.filter fun i => hits F i A = 5

lemma quint_sub (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A T : Finset (Fin 23)) : quint F A T ⊆ T := filter_subset _ _

lemma Triad.t_size (h : Triad F A B C K Y N X Z T v L) (hx : x ∈ T) :
    hits F x A = 4 ∨ hits F x A = 5 := by
  have n := h.tn hx
  have a := h.low4 n
  have c := h.ceiling (mem_sdiff.mp (h.nr n)).1
  have s := h.wt hx
  obtain ⟨y,hy,e⟩ := hit_edge F (by omega : 0 < hits F x N)
  have := h.hi ((F.mem_neighborFinset _ _).mp e) hy
  omega

lemma Triad.regular (h : Triad F A B C K Y N X Z T v L)
    (hx : x ∈ T \ quint F A T) :
    hits F x A = 4 ∧ hits F x N = 4 := by
  obtain ⟨tx,d⟩ := mem_sdiff.mp hx
  have ne : hits F x A ≠ 5 := fun s => d (mem_filter.mpr ⟨tx,s⟩)
  have := h.wt tx
  have := h.t_size tx
  omega

lemma Triad.qdeg (h : Triad F A B C K Y N X Z T v L) (hx : x ∈ quint F A T) :
    hits F x N = 3 := by
  obtain ⟨tx,s⟩ := mem_filter.mp hx
  have q := h.wt tx
  change hits F x A = 5 at s
  omega

lemma Triad.supp (h : Triad F A B C K Y N X Z T v L) (s : hits F x A = 5)
    (hy : y ∈ N) (e : F.Adj x y) :
    hits F y A = 4 ∧ traceOn F x A = A \ traceOn F y A := by
  have a := h.link e
  have b := h.low4 hy
  exact ⟨by omega,trace_comp h.tf e (by rw [h.ca]; omega)⟩

lemma Triad.only (h : Triad F A B C K Y N X Z T v L) (s : hits F x A = 5)
    (hx : x ∈ N \ T) (hy : y ∈ N) (e : F.Adj x y) :
    hits F y T = 0 := by
  apply (zero_iff F y T).mpr
  intro i hi a
  have q := trace_subset a.symm h.tf A
  rw [← (h.supp s hy e).2] at q
  have inc : ∀ U ⊆ A, hits F i U ≤ hits F x U := by
    intro U sub
    apply card_le_card
    intro k hk
    obtain ⟨b,t⟩ := mem_inter.mp hk
    exact mem_inter.mpr ⟨(mem_inter.mp (q (mem_inter.mpr ⟨b,sub t⟩))).1,t⟩
  rcases h.outside hx with v|v
  · have := inc B h.ba
    have := h.usesB hi
    omega
  have := inc Y h.ya
  have := h.usesY hi
  omega

lemma Triad.qquiet (h : Triad F A B C K Y N X Z T v L) (hx : x ∈ quint F A T) :
    hits F x T = 0 := by
  have tx : x ∈ T := (mem_filter.mp hx).1
  have s : hits F x A = 5 := (mem_filter.mp hx).2
  apply (zero_iff F x T).mpr
  intro y hy e
  have sub : traceOn F x N ⊆ traceOn F x T := by
    intro i hi
    obtain ⟨a,n⟩ := mem_trace.mp hi
    refine mem_trace.mpr ⟨a,?_⟩
    by_contra no
    have q := h.supp s n a
    have p : traceOn F i A = traceOn F y A :=
      trace_eq h.tf a e (by rw [h.ca,s,q.1]) (by rw [h.ca,s,(h.supp s (h.tn hy) e).1])
    have inc : ∀ U ⊆ A, hits F i U = hits F y U := by
      intro U b
      have m (z : Fin 23) : traceOn F z A ∩ U = traceOn F z U := by
        rw [traceOn,inter_assoc,inter_eq_right.mpr b]
      exact congrArg Finset.card (by rw [← m i,← m y,p] : traceOn F i U = traceOn F y U)
    rcases h.outside (mem_sdiff.mpr ⟨n,no⟩) with j|j
    · rw [inc B h.ba] at j
      exact (h.usesB hy).ne' j
    rw [inc Y h.ya] at j
    exact (h.usesY hy).ne' j
  have w : hits F x N ≤ hits F x T := card_le_card sub
  have c := no_self F tx
  rw [h.ct] at c
  rw [h.qdeg hx] at w
  omega

lemma Triad.mass_eq (h : Triad F A B C K Y N X Z T v L) :
    mass F T N + (quint F A T).card = 12 ∧
    mass F (N \ T) N = 8 + (quint F A T).card ∧
    mass F T T + 2 * (quint F A T).card = 4 + mass F (N \ T) (N \ T) := by
  let G := quint F A T
  have g : G ⊆ T := quint_sub F A T
  have s := card_split g
  rw [h.ct] at s
  have t := msplit F N g
  have a : mass F G N = G.card * 3 := exact_mass fun _ b => h.qdeg b
  have b : mass F (T \ G) N = (T \ G).card * 4 := exact_mass fun _ b => (h.regular b).2
  have total : mass F N N = 20 := by rw [h.nn]; exact h.cost
  have f := msplit F N h.tn
  have u := account F h.tn
  unfold G at *
  omega

lemma Triad.nok (h : Triad F A B C K Y N X Z T v L) :
    mass F (T \ quint F A T) (T \ quint F A T) = mass F T T := by
  have i : indep F (quint F A T) := by
    intro x hx y hy
    exact (zero_iff F x _).mp (h.qquiet hx) y ((quint_sub F A T) hy)
  have m : mass F (quint F A T) T = 0 := sum_eq_zero fun _ a => h.qquiet a
  have p := ind_account F (quint_sub F A T) i
  rwa [m,mul_zero,add_zero] at p

lemma Triad.few (h : Triad F A B C K Y N X Z T v L)
    (k : (quint F A T).card ≤ 1) :
    mass F (N \ T) (N \ T) = 0 ∧
    ∀ x ∈ T \ quint F A T, 1 ≤ hits F x T := by
  let W := T \ quint F A T
  have s : W.card + (quint F A T).card = 3 := (card_split (quint_sub F A T)).trans h.ct
  have p := h.mass_eq.2.2
  have q : mass F W W = mass F T T := h.nok
  constructor
  · by_cases a : (quint F A T).card = 0
    · have := mantel_bound h.tf W (show W.card ≤ 3 by omega)
      omega
    have := mantel_bound h.tf W (show W.card ≤ 2 by omega)
    omega
  intro x hx
  by_contra! no
  have sub : {x} ⊆ W := singleton_subset_iff.mpr hx
  have c := card_split sub
  rw [card_singleton] at c
  have zero := hit_mono F (x := x) (show W ⊆ T from sdiff_subset)
  have empty : mass F {x} W = 0 := by
    rw [mass,sum_singleton]
    omega
  have d := ind_account F sub (show indep F {x} by simp [indep])
  rw [empty] at d
  by_cases a : (quint F A T).card = 0
  · have := mantel_bound h.tf (W \ {x}) (show (W \ {x}).card ≤ 2 by omega)
    omega
  have := mantel_bound h.tf (W \ {x}) (show (W \ {x}).card ≤ 1 by omega)
  omega

lemma Triad.few_high (h : Triad F A B C K Y N X Z T v L)
    (k : (quint F A T).card ≤ 1) (hx : x ∈ N \ T)
    (pos : 0 < hits F x N) : 2 ≤ hits F x N := by
  have n := (mem_sdiff.mp hx).1
  obtain ⟨i,hi,e⟩ := hit_edge F pos
  have a := (F.mem_neighborFinset _ _).mp e
  have b := h.hi a hi
  have sy := h.low4 n
  have four : hits F x A = 4 := by
    by_contra no
    have c := h.few k
    have t : i ∈ T := by
      by_contra miss
      have p : hits F x (N \ T) ≤ mass F (N \ T) (N \ T) :=
        term_le_sum (f := fun z => hits F z (N \ T)) hx
      rw [c.1] at p
      exact (zero_iff F _ _).mp (Nat.eq_zero_of_le_zero p) i (mem_sdiff.mpr ⟨hi,miss⟩) a
    have u := h.only (by omega : hits F x A = 5) hx hi a
    have s := (h.supp (by omega : hits F x A = 5) hi a).1
    have j : i ∈ T \ quint F A T := mem_sdiff.mpr ⟨t,fun z => by
      have l : hits F i A = 5 := (mem_filter.mp z).2
      omega⟩
    have := c.2 i j
    omega
  have g := hx
  rw [h.outer] at g
  rcases mem_union.mp g with f|f
  · have := h.wx hx f
    omega
  have := h.wz hx f
  omega

lemma Triad.many (h : Triad F A B C K Y N X Z T v L) :
    2 ≤ (quint F A T).card := by
  by_contra! no
  have k : (quint F A T).card ≤ 1 := by omega
  have c := card_split (quint_sub F A T)
  rw [h.ct] at c
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (T \ quint F A T).card)
  obtain ⟨j,hj,e⟩ := hit_edge F ((h.few k).2 i hi)
  have a := (F.mem_neighborFinset _ _).mp e
  have n : j ∈ T \ quint F A T := by
    refine mem_sdiff.mpr ⟨hj,fun q => ?_⟩
    exact (zero_iff F j T).mp (h.qquiet q) i (mem_sdiff.mp hi).1 a.symm
  let U := traceOn F i N ∪ traceOn F j N
  have size : U.card = 8 := by
    unfold U
    rw [card_union_of_disjoint (traces_disjoint h.tf a N)]
    change hits F i N + hits F j N = 8
    rw [(h.regular hi).2,(h.regular n).2]
  have sub : U \ T ⊆ N \ T := sdiff_subset_sdiff
    (union_subset inter_subset_right inter_subset_right) (Subset.refl T)
  have dim := card_inter_add_card_sdiff U T
  have small : (U ∩ T).card ≤ T.card := card_le_card inter_subset_right
  have b : (U \ T).card * 2 ≤ mass F (U \ T) N := by
    apply floor_sum
    intro z hz
    apply h.few_high k (sub hz)
    rcases mem_union.mp (mem_sdiff.mp hz).1 with l|l
    · exact card_pos.mpr ⟨i,mem_trace.mpr ⟨(mem_trace.mp l).1.symm,h.tn (mem_sdiff.mp hi).1⟩⟩
    exact card_pos.mpr ⟨j,mem_trace.mpr ⟨(mem_trace.mp l).1.symm,h.tn hj⟩⟩
  have u := msplit F N sub
  have t := h.ct
  have v := h.mass_eq.2.1
  omega

lemma Triad.free (h : Triad F A B C K Y N X Z T v L) :
    indep F T := by
  have c := card_split (quint_sub F A T)
  rw [h.ct] at c
  have k := h.many
  intro i hi j hj e
  have r : i ∉ quint F A T := fun a => (zero_iff F i T).mp (h.qquiet a) j hj e
  have s : j ∉ quint F A T := fun a => (zero_iff F j T).mp (h.qquiet a) i hi e.symm
  exact e.ne (card_le_one.mp (show (T \ quint F A T).card ≤ 1 by omega)
    i (mem_sdiff.mpr ⟨hi,r⟩) j (mem_sdiff.mpr ⟨hj,s⟩))

lemma Triad.ext (h : Triad F A B C K Y N X Z T v L)
    (hx : x ∈ T) : traceOn F x N ⊆ N \ T := by
  intro i hi
  obtain ⟨e,ir⟩ := mem_trace.mp hi
  exact mem_sdiff.mpr ⟨ir,fun t => h.free x hx i t e⟩

lemma Triad.sameTrace (h : Triad F A B C K Y N X Z T v L)
    (hx : x ∈ N) (hy : y ∈ N) (e : traceOn F x A = traceOn F y A) :
    traceOn F x N = traceOn F y N := by
  ext i
  rw [mem_trace,mem_trace]
  constructor
  · rintro ⟨a,hi⟩
    exact ⟨(h.copy e a.symm (by have := h.low4 hi; have := h.low4 hy; omega)).symm,hi⟩
  rintro ⟨a,hi⟩
  exact ⟨(h.copy e.symm a.symm (by have := h.low4 hi; have := h.low4 hx; omega)).symm,hi⟩

lemma Triad.use (h : Triad F A B C K Y N X Z T v L)
    (hx : x ∈ N \ T) (pos : 0 < hits F x N) :
    (x ∈ X ∧ 2 ≤ hits F x N ∧ hits F x N ≤ 3) ∨
    (x ∈ Z ∧ 1 ≤ hits F x N ∧ hits F x N ≤ 2) := by
  obtain ⟨i,hi,e⟩ := hit_edge F pos
  have a := h.hi ((F.mem_neighborFinset _ _).mp e) hi
  have b := h.low4 (mem_sdiff.mp hx).1
  have p := hx
  rw [h.outer] at p
  rcases mem_union.mp p with q|q
  · have := h.wx hx q
    exact Or.inl ⟨q,by omega,by omega⟩
  have := h.wz hx q
  exact Or.inr ⟨q,by omega,by omega⟩

lemma Triad.qfloor (h : Triad F A B C K Y N X Z T v L)
    (hx : x ∈ quint F A T) (hy : y ∈ traceOn F x N) : 2 ≤ hits F y N := by
  have z := h.ext (quint_sub F A T hx) hy
  have d := (h.supp (mem_filter.mp hx).2 (mem_trace.mp hy).2 (mem_trace.mp hy).1).1
  have p := z
  rw [h.outer] at p
  rcases mem_union.mp p with q|q
  · have := h.wx z q
    omega
  have := h.wz z q
  omega

lemma Triad.common (h : Triad F A B C K Y N X Z T v L)
    (hx : x ∈ quint F A T) (hy : y ∈ quint F A T) :
    traceOn F x N = traceOn F y N := by
  have tx := quint_sub F A T hx
  have ty := quint_sub F A T hy
  by_cases d : Disjoint (traceOn F x N) (traceOn F y N)
  · let U := traceOn F x N ∪ traceOn F y N
    have c : U.card = 6 := by
      unfold U
      rw [card_union_of_disjoint d]
      change hits F x N + hits F y N = _
      rw [h.qdeg hx,h.qdeg hy]
    have s : U ⊆ N \ T := union_subset (h.ext tx) (h.ext ty)
    have f : U.card * 2 ≤ mass F U N := by
      apply floor_sum
      intro i hi
      rcases mem_union.mp hi with a|a
      · exact h.qfloor hx a
      exact h.qfloor hy a
    have u := msplit F N s
    have w := h.mass_eq.2.1
    have v := card_le_card (quint_sub F A T)
    rw [h.ct] at v
    omega
  obtain ⟨i,ix,iy⟩ := not_disjoint_iff.mp d
  apply h.sameTrace (h.tn tx) (h.tn ty)
  have a := (h.supp (mem_filter.mp hx).2 (mem_trace.mp ix).2 (mem_trace.mp ix).1).2
  have b := (h.supp (mem_filter.mp hy).2 (mem_trace.mp iy).2 (mem_trace.mp iy).1).2
  exact a.trans b.symm

lemma Triad.all_quint (h : Triad F A B C K Y N X Z T v L)
    (hx : x ∈ quint F A T) (hy : y ∈ traceOn F x N) :
    hits F y (quint F A T) = (quint F A T).card := by
  apply full_hits.mpr
  intro i hi
  rw [h.common hx hi] at hy
  exact (mem_trace.mp hy).1.symm

lemma Triad.outer_edge (h : Triad F A B C K Y N X Z T v L)
    (m : mass F (N \ T) (N \ T) = 2) :
    ∃ x ∈ X, x ∈ N \ T ∧ hits F x (N \ T) = 1 := by
  have a := m
  rw [h.outer,edge_split F h.xz,mass_zero F h.xi,mass_zero F h.zi] at a
  obtain ⟨x,hx,p⟩ : ∃ x ∈ X, 0 < hits F x Z := by
    by_contra! no
    have b : mass F X Z = 0 := sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (no i hi)
    omega
  have q : hits F x Z ≤ mass F X Z := term_le_sum (f := fun i => hits F i Z) hx
  refine ⟨x,hx,?_,?_⟩
  · rw [h.outer]; exact mem_union_left _ hx
  rw [h.outer,hit_join F x h.xz,indep_hits F h.xi hx]
  omega

lemma Triad.two_fives (h : Triad F A B C K Y N X Z T v L) :
    (quint F A T).card = 2 ∧ mass F (N \ T) (N \ T) = 0 := by
  have p := h.mass_eq.2.2
  rw [mass_zero F h.free] at p
  have lo := h.many
  have hi := card_le_card (quint_sub F A T)
  rw [h.ct] at hi
  by_contra fail
  have eq : (quint F A T).card = 3 := by omega
  have m : mass F (N \ T) (N \ T) = 2 := by omega
  obtain ⟨x,hx,n,d⟩ := h.outer_edge m
  have s := intersect_add F x h.tn
  rw [d] at s
  have b := h.wx n hx
  have c := h.low4 (mem_sdiff.mp n).1
  obtain ⟨i,it,e⟩ := hit_edge F (by omega : 0 < hits F x N)
  have u := h.hi ((F.mem_neighborFinset _ _).mp e) it
  obtain ⟨y,ty,k⟩ := hit_edge F (by omega : 0 < hits F x T)
  have w := eq_of_subset_of_card_le (quint_sub F A T) (by rw [h.ct,eq])
  have q : y ∈ quint F A T := by rw [w]; exact ty
  have f := h.all_quint q (mem_trace.mpr ⟨((F.mem_neighborFinset _ _).mp k).symm,(mem_sdiff.mp n).1⟩)
  rw [w,h.ct] at f
  omega

lemma Triad.one_place (h : Triad F A B C K Y N X Z T v L)
    (hx : x ∈ T \ quint F A T) (hy : y ∈ quint F A T)
    (hz : z ∈ traceOn F x N) (miss : z ∉ traceOn F y N) :
    z ∈ Z ∧ hits F z A = 5 := by
  have a := h.ext (mem_sdiff.mp hx).1 hz
  have t := intersect_add F z h.tn
  have b : hits F z (N \ T) ≤ mass F (N \ T) (N \ T) :=
    term_le_sum (f := fun i => hits F i (N \ T)) a
  rw [h.two_fives.2] at b
  have zero : hits F z (quint F A T) = 0 := by
    refine (zero_iff F z _).mpr fun i hi e => ?_
    apply miss
    rw [h.common hy hi]
    exact mem_trace.mpr ⟨e.symm,(mem_trace.mp hz).2⟩
  have s := intersect_add F z (quint_sub F A T)
  have w := hits_le F z (T \ quint F A T)
  rw [card_sdiff_of_subset (quint_sub F A T),h.ct,h.two_fives.1] at w
  have p : 0 < hits F z N := card_pos.mpr
    ⟨x,mem_trace.mpr ⟨(mem_trace.mp hz).1.symm,h.tn (mem_sdiff.mp hx).1⟩⟩
  rcases h.use a p with f|f
  · omega
  have q := h.wz a f.1
  exact ⟨f.1,by omega⟩

lemma Triad.hitsY (h : Triad F A B C K Y N X Z T v L)
    (hx : x ∈ T \ quint F A T) (hy : y ∈ quint F A T) :
    Y ⊆ traceOn F x A := by
  obtain ⟨i,hi,miss⟩ : ∃ i ∈ traceOn F x N, i ∉ traceOn F y N := by
    by_contra! no
    have d : hits F x N ≤ hits F y N :=
      card_le_card (show traceOn F x N ⊆ traceOn F y N from fun i a => no i a)
    rw [h.qdeg hy,(h.regular hx).2] at d
    omega
  obtain ⟨a,b⟩ := h.one_place hx hy hi miss
  have no := ((h.zz i).mp a).2
  have e := (mem_trace.mp hi).1
  have q := trace_comp h.tf e
    (show hits F x A + hits F i A = A.card by rw [(h.regular hx).1,b,h.ca])
  rw [q]
  intro j hj
  exact mem_sdiff.mpr ⟨h.ya hj,fun t => (zero_iff F i Y).mp no j hj (mem_trace.mp t).1⟩

lemma Triad.share (h : Triad F A B C K Y N X Z T v L)
    (hx : x ∈ T \ quint F A T) (hy : y ∈ quint F A T) :
    ∃ i ∈ traceOn F y N, i ∈ traceOn F x N := by
  by_contra! no
  have r : traceOn F x N ⊆ Z := fun i hi =>
    (h.one_place hx hy hi (fun a => no i a hi)).1
  have eq := eq_of_subset_of_card_le r
    (by rw [h.cz]; exact (h.regular hx).2.ge)
  obtain ⟨i,hi⟩ := card_pos.mp (by
    change 0 < hits F y N
    rw [h.qdeg hy]
    decide : 0 < (traceOn F y N).card)
  have a := h.ext (quint_sub F A T hy) hi
  have xi : i ∈ X := by
    have m := a
    rw [h.outer] at m
    exact (mem_union.mp m).resolve_right (fun k => no i hi (by rw [eq]; exact k))
  have b := h.wx a xi
  have d := (h.supp (mem_filter.mp hy).2 (mem_trace.mp hi).2 (mem_trace.mp hi).1).1
  have e := intersect_add F i h.tn
  have j : hits F i (N \ T) ≤ mass F (N \ T) (N \ T) :=
    term_le_sum (f := fun l => hits F l (N \ T)) a
  rw [h.two_fives.2] at j
  have u : hits F i T = T.card := by rw [h.ct]; omega
  have e' := full_hits.mp u x (mem_sdiff.mp hx).1
  exact no i hi (mem_trace.mpr ⟨e'.symm,(mem_trace.mp hi).2⟩)

lemma Triad.allY (h : Triad F A B C K Y N X Z T v L) :
    ∀ x ∈ T, Y ⊆ F.neighborFinset x := by
  have c := card_split (quint_sub F A T)
  rw [h.ct,h.two_fives.1] at c
  obtain ⟨w,hw⟩ := card_pos.mp (by omega : 0 < (T \ quint F A T).card)
  obtain ⟨u,hu⟩ := card_pos.mp (by rw [h.two_fives.1]; decide : 0 < (quint F A T).card)
  intro x hx
  by_cases q : x ∈ quint F A T
  · obtain ⟨i,hi,a⟩ := h.share hw q
    have k := (h.supp (mem_filter.mp q).2 (mem_trace.mp hi).2 (mem_trace.mp hi).1).2
    have d := trace_subset (mem_trace.mp a).1 h.tf A
    rw [← k] at d
    exact ((h.hitsY hw q).trans d).trans inter_subset_left
  exact (h.hitsY (mem_sdiff.mpr ⟨hx,q⟩) hu).trans inter_subset_left

lemma Triad.impossible (h : Triad F A B C K Y N X Z T v L) : False := by
  have d : Disjoint K T := by
    refine disjoint_left.mpr fun i hi t => ?_
    have a := h.tn t
    rw [h.nn] at a
    exact (mem_sdiff.mp a).2 hi
  have all : ∀ i ∈ K ∪ T, Y ⊆ F.neighborFinset i := by
    intro i hi
    rcases mem_union.mp hi with a|a
    · rw [← h.yy i a]
      exact inter_subset_left
    exact h.allY i a
  have q := h.triple h.ya h.cy (union_subset h.kn (h.tn.trans h.nr)) all
  have s : mass F K A = K.card * 3 := exact_mass fun _ b => h.sk b
  rw [card_union_of_disjoint d,mass_join F d,s,h.ck,h.ct] at q
  have t : mass F T A + mass F T N = T.card * 8 := by
    unfold mass
    rw [← sum_add_distrib]
    exact trace_sum fun _ m => h.wt m
  rw [h.ct] at t
  have k := h.mass_eq.1
  rw [h.two_fives.1] at k
  omega

lemma Two.impossible (h : Two F A B C v L) : False := by
  apply Flat.impossible (F := F) (A := A) (B := B) (C := C) (v := v) (L := L)
  refine ⟨h,?_⟩
  intro i hi j hj eq
  by_contra no
  obtain ⟨N,X,Z,T,a⟩ := (h.equal_case hi hj no eq).make
  exact a.impossible

lemma solve : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro F inst A L u s T tf sat top cut _ edges ca ai loss' row hu _ six l comp
  have h : Frame F A L := ⟨tf,sat,top,cut,edges,ca,ai,loss',row⟩
  obtain ⟨v,hv,a⟩ := h.require_two hu six l comp
  exact (h.two hv a).impossible

end ProfileCase

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := ProfileCase.solve
