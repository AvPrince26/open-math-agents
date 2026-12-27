import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382720
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381822

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382176
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383816

/- All degree-nine vertices have the same neighborhood A.
   The rest R is small, every column in A sees a maximal
   independent set in R, and every cut has at least twenty
   internal edges. First prove that some column has degree
   eight and that at most two vertices have degree nine.
   This leaves six rows outside a full column. Use their
   mutual edges and their degrees into the column as a profile.
   Check the finite cover of these profiles and the weighted
   cut inequalities with ordinary kernel reduction. -/
open Finset
namespace SharedCase

open SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1
variable {F : SimpleGraph (Fin 23)} [DecidableRel F.Adj] {A C B H S T U V X Y R K P Q D W I J Z E N L M O : Finset (Fin 23)} {g k a b n m e : ℕ} {u v x y z r s t w i j p q : Fin 23}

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

lemma sym_mass (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (S T : Finset (Fin 23)) : mass F S T = mass F T S := sum_flip F S T

lemma hits_le (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (B : Finset (Fin 23)) : hits F x B ≤ B.card :=
  card_le_card inter_subset_right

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

lemma trace_sum {h : Fin 23 → ℕ} {u : ℕ} (e : ∀ i ∈ S, h i = u) :
    (∑ i ∈ S, h i) = S.card * u := by
  rw [← smul_eq_mul,← sum_const]
  exact sum_congr rfl e

lemma exact_mass {n : ℕ} (e : ∀ i ∈ S, hits F i T = n) :
    mass F S T = S.card * n := trace_sum e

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

lemma mass_min (hi : i ∈ S) (hj : j ∈ S) (e : F.Adj i j) :
    2 ≤ mass F S S := by
  have := hit_pos e hj
  have := remove_one F hi
  omega

lemma arbitrary_cost (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (q : ℕ) (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card)
    (X : Finset (Fin 23)) (sub : X ⊆ Aᶜ) :
    20 + (∑ x ∈ X, (F.neighborFinset x ∩ Aᶜ).card) ≤
      q + (∑ x ∈ X, (F.neighborFinset x ∩ X).card) + ∑ p ∈ A, min (F.neighborFinset p ∩ X).card
        (F.degree p - (F.neighborFinset p ∩ X).card) := by
  let l (p : Fin 23) := (F.neighborFinset p ∩ X).card
  let U := A.filter fun p => F.degree p < 2*l p
  have ua : U ⊆ A := filter_subset _ _
  have dis := disjoint_left.mpr (show ∀ x ∈ A, x ∈ X → False from
    fun _ hx hx' => mem_compl.mp (sub hx') hx)
  have pay := move_bound F A ai bad U X ua dis
  have short : (∑ p ∈ A, min (l p) (F.degree p-l p)) + 2*(∑ p ∈ U, l p) =
      (∑ p ∈ A, l p) + ∑ p ∈ U, F.degree p := by
    simp only [U,sum_filter,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    have le : l p ≤ F.degree p :=
      (card_le_card inter_subset_left).trans_eq (F.card_neighborFinset_eq_degree p)
    split <;> omega
  have ds : (∑ x ∈ X, F.degree x) = (∑ p ∈ A, l p) +
      (∑ x ∈ X, (F.neighborFinset x ∩ Aᶜ).card) := by
    dsimp only [l]
    rw [sum_flip F A X,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sdiff_eq_inter_compl,card_inter_add_card_sdiff,card_neighborFinset_eq_degree]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_flip F X U,sum_flip F X A] at pay
  dsimp only [l] at short ds
  omega

lemma exterior_price (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 20 ≤ G.edgeFinset.card)
    (X Y : Finset (Fin 23)) (dis : Disjoint X Y)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y)
    (S : Finset (Fin 23)) (h : S ⊆ (X ∪ Y)ᶜ) :
    40 + 2 * (∑ x ∈ S, (G.neighborFinset x ∩ ((X ∪ Y)ᶜ \ S)).card) ≤
      ∑ x ∈ (X ∪ Y)ᶜ, G.degree x := by
  have xs : Disjoint X S := disjoint_left.mpr fun _ hx hs =>
    mem_compl.mp (h hs) (mem_union_left Y hx)
  have ys : Disjoint Y S := disjoint_left.mpr fun _ hy hs =>
    mem_compl.mp (h hs) (mem_union_right X hy)
  have a := move_bound G X xi bad ∅ S (empty_subset _) xs
  have b := move_bound G Y yi bad ∅ S (empty_subset _) ys
  simp only [inter_empty,card_empty,sum_empty,mul_zero,Nat.add_zero,
    sum_add_distrib,← mul_sum] at a b
  have total := sum_add_sum_compl (X ∪ Y) (fun x => G.degree x)
  rw [sum_union dis,sum_degrees_eq_twice_card_edges] at total
  have eq : (∑ x ∈ S, (G.neighborFinset x ∩ ((X ∪ Y)ᶜ \ S)).card) +
      (∑ x ∈ S, (G.neighborFinset x ∩ S).card) +
      ((∑ x ∈ S, (G.neighborFinset x ∩ X).card) +
       (∑ x ∈ S, (G.neighborFinset x ∩ Y).card)) = ∑ x ∈ S, G.degree x := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have split : G.neighborFinset x ∩ ((X ∪ Y)ᶜ \ S) =
        (G.neighborFinset x ∩ (X ∪ Y)ᶜ) \ S := by ext; simp [and_assoc]
    have same : G.neighborFinset x ∩ S = (G.neighborFinset x ∩ (X ∪ Y)ᶜ) ∩ S := by
      rw [inter_assoc, inter_eq_right.mpr h]
    rw [split,same,card_sdiff_add_card_inter,← card_union_of_disjoint
      (dis.mono inter_subset_right inter_subset_right),← inter_union_distrib_left,
      ← Finset.sdiff_eq_inter_compl,card_sdiff_add_card_inter,card_neighborFinset_eq_degree]
  omega

/- Separate a set of independent columns A, the vertices H with
   neighborhood A, and the remaining rows R. We state the cut estimates
   in terms of row traces so that no labels on R are needed yet. -/

abbrev fee (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (k : ℕ) (R T : Finset (Fin 23)) (p : Fin 23) :=
  min (hits F p T) (k + hits F p (R \ T))

abbrev bill (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (k : ℕ) (A R T : Finset (Fin 23)) := ∑ p ∈ A, fee F k R T p

abbrev penalty (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (k : ℕ) (R T : Finset (Fin 23)) (p : Fin 23) :=
  2 * hits F p T - (k + hits F p R)

abbrev surplus (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (R T : Finset (Fin 23)) := ∑ i ∈ T, (hits F i R - 4)

abbrev copies (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A R T : Finset (Fin 23)) := A.filter fun p => traceOn F p R = T

structure Sheet (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H A R : Finset (Fin 23)) (g : ℕ) : Prop where
  tf : F.CliqueFree 3
  sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z
  bad : ∀ S, mass F S Sᶜ + 20 ≤ F.edgeFinset.card
  ih : indep F H
  ia : indep F A
  ha : Disjoint H A
  same : ∀ x ∈ H, F.neighborFinset x = A
  rest : R = (A ∪ H)ᶜ
  upper : ∀ x ∈ Hᶜ, F.degree x ≤ 8
  lower : ∀ i ∈ R, 1 ≤ hits F i A ∧ 1 ≤ hits F i R
  cap : ∀ T ⊆ R, indep F T → T.card + H.card ≤ 8
  total : (∑ p ∈ A, F.degree p) + 20 + g = F.edgeFinset.card
  rowSum : mass F R R = 40 + 2*g
  gains : ∀ T ⊆ R, indep F T → (∑ i ∈ T, (2 * hits F i R - F.degree i)) ≤ g

lemma Sheet.ar (d : Sheet F H A R g) : R ⊆ Aᶜ := by
  rw [d.rest]
  exact fun _ h => mem_compl.mpr fun h' => mem_compl.mp h (mem_union_left H h')

lemma Sheet.hr (d : Sheet F H A R g) : R ⊆ Hᶜ := by
  rw [d.rest]
  exact fun _ h => mem_compl.mpr fun h' => mem_compl.mp h (mem_union_right A h')

lemma Sheet.low (d : Sheet F H A R g) (hi : i ∈ R) : F.degree i ≤ 8 :=
  d.upper _ (d.hr hi)

lemma Sheet.limits (d : Sheet F H A R g) (i : Fin 23) : hits F i R + H.card ≤ 8 :=
  d.cap (traceOn F i R) inter_subset_right (trace_ind d.tf i R)

lemma Sheet.side (d : Sheet F H A R g) (hi : i ∈ R) :
    ∀ x ∈ H, ¬ F.Adj i x := by
  intro x hx a
  have y := (F.mem_neighborFinset x i).mpr a.symm
  rw [d.same x hx] at y
  exact mem_compl.mp (d.ar hi) y

lemma Sheet.row (d : Sheet F H A R g) (hi : i ∈ R) : hits F i A + hits F i R = F.degree i := by
  have e : traceOn F i Aᶜ = traceOn F i R := by
    refine Subset.antisymm ?_ (inter_subset_inter (Subset.refl _) d.ar)
    intro x hx
    refine mem_trace.mpr ⟨(mem_trace.mp hx).1,?_⟩
    rw [d.rest]
    exact mem_compl.mpr fun h => (mem_union.mp h).elim
      (mem_compl.mp (mem_trace.mp hx).2) fun z => d.side hi _ z (mem_trace.mp hx).1
  have a := congrArg Finset.card e
  change hits F i Aᶜ = hits F i R at a
  rw [← a,splits]

lemma Sheet.far (d : Sheet F H A R g) (hp : p ∈ A) :
    F.neighborFinset p = H ∪ traceOn F p R := by
  ext i
  constructor
  · intro a
    by_cases h : i ∈ H
    · exact mem_union_left _ h
    refine mem_union_right _ (mem_inter.mpr ⟨a,?_⟩)
    rw [d.rest]
    exact mem_compl.mpr fun hi => (mem_union.mp hi).elim
      (fun z => d.ia p hp i z ((F.mem_neighborFinset _ _).mp a)) h
  intro a
  rcases mem_union.mp a with h|h
  · exact (F.mem_neighborFinset _ _).mpr
      ((F.mem_neighborFinset i p).mp (by rwa [d.same i h])).symm
  exact (mem_inter.mp h).1

lemma Sheet.col (d : Sheet F H A R g) (hp : p ∈ A) :
    F.degree p = H.card + hits F p R := by
  have dis := column_side d.hr
  rw [← card_neighborFinset_eq_degree,d.far hp,
      card_union_of_disjoint (dis.mono_right inter_subset_right)]

lemma Sheet.maximal (d : Sheet F H A R g) (hp : p ∈ A) (hi : i ∈ R)
    (miss : ¬ F.Adj p i) : ∃ j ∈ traceOn F p R, F.Adj i j := by
  obtain ⟨j,a,b⟩ := d.sat p i (fun e => mem_compl.mp (d.ar hi) (e ▸ hp)) miss
  have m := (F.mem_neighborFinset p j).mpr a
  rw [d.far hp] at m
  exact ⟨j,(mem_union.mp m).resolve_left (fun h => d.side hi _ h b),b⟩

lemma Sheet.balance (d : Sheet F H A R g) :
    A.card * H.card + mass F A R + 20 + g = F.edgeFinset.card := by
  have p := d.total
  rw [sum_congr rfl (fun x hx => d.col hx), sum_add_distrib, sum_const, smul_eq_mul] at p
  exact p

lemma Sheet.cut (d : Sheet F H A R g) (sub : T ⊆ R) :
    mass F T (R \ T) ≤ g + bill F H.card A R T := by
  have a := arbitrary_cost F A d.ia d.bad (20+g) (by rw [← add_assoc,d.total]) T (sub.trans d.ar)
  have w : (∑ i ∈ T, (F.neighborFinset i ∩ Aᶜ).card) = mass F T R := by
    refine sum_congr rfl fun i hi => ?_
    have p := d.row (sub hi)
    have q := splits F i A
    change hits F i Aᶜ = hits F i R
    omega
  have b : (∑ p ∈ A, min (F.neighborFinset p ∩ T).card
      (F.degree p - (F.neighborFinset p ∩ T).card)) = bill F H.card A R T := by
    refine sum_congr rfl fun p hp => ?_
    change min (hits F p T) (F.degree p - hits F p T) = _
    rw [d.col hp,← intersect_add F p sub]
    unfold fee
    omega
  rw [w,b] at a
  change 20 + mass F T R ≤ 20 + g + mass F T T + bill F H.card A R T at a
  have m := msplit' F T sub
  omega

lemma Sheet.fee_bound (d : Sheet F H A R g) (sub : T ⊆ R) (ti : indep F T) :
    mass F T R ≤ g + bill F H.card A R T := by
  simpa only [indep_cross F sub ti] using d.cut sub

lemma Sheet.exterior (d : Sheet F H A R g) (sub : T ⊆ R) (ti : indep F T)
    (u : U ⊆ R \ T) :
    40 + 2 * mass F U ((R \ T) \ U) ≤ ∑ i ∈ R \ T, F.degree i := by
  have e : (A ∪ (H ∪ T))ᶜ = R \ T := by
    rw [d.rest,← union_assoc,compl_union,sdiff_eq_inter_compl]
  have dis : Disjoint A (H ∪ T) := disjoint_union_right.mpr
    ⟨d.ha.symm,column_side (sub.trans d.ar)⟩
  have i : indep F (H ∪ T) := join_free d.ih ti fun _ hx _ hy a => d.side (sub hy) _ hx a.symm
  have q := exterior_price F d.bad A (H ∪ T) dis d.ia i U (by rwa [e])
  rw [e] at q
  exact q

lemma Sheet.degrees (d : Sheet F H A R g) (sub : T ⊆ R) :
    mass F T R + mass F T A + loss F T = 8 * T.card := by
  rw [mul_comm,← smul_eq_mul,← sum_const]
  unfold mass loss
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have := d.low (sub hi)
  have := d.row (sub hi)
  omega

lemma Sheet.amount (_d : Sheet F H A R g) (sub : T ⊆ R) :
    bill F H.card A R T + (∑ p ∈ A, penalty F H.card R T p) = mass F T A := by
  rw [sym_mass F T]
  unfold bill mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold penalty
  rw [← intersect_add F p sub]
  unfold fee
  omega

lemma Sheet.charge (d : Sheet F H A R g) (sub : T ⊆ R) (ti : indep F T) :
    2 * mass F T R + loss F T + (∑ p ∈ A, penalty F H.card R T p) ≤ 8*T.card + g := by
  have := d.degrees sub
  have := d.fee_bound sub ti
  have := d.amount sub
  omega

lemma eval_hit (sub : T ⊆ R) (p : Fin 23) :
    (traceOn F p R ∩ T).card = hits F p T := by
  rw [traceOn,inter_assoc,inter_eq_right.mpr sub]

lemma copy_load (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (k)
    (A R T : Finset (Fin 23)) :
    (copies F A R T).card * (T.card - k) ≤ ∑ p ∈ A, penalty F k R T p := by
  have sub : copies F A R T ⊆ A := filter_subset _ _
  refine le_trans ?_ (sum_sub_le sub)
  apply floor_sum
  intro p hp
  have e := (mem_filter.mp hp).2
  have tr : T ⊆ R := e ▸ (inter_subset_right : traceOn F p R ⊆ R)
  have a := eval_hit (F := F) tr p
  rw [e,inter_self] at a
  have b : hits F p R = T.card := congrArg Finset.card e
  unfold penalty
  omega

lemma Sheet.pressure (d : Sheet F H A R g) (sub : T ⊆ R) (ti : indep F T) :
    2 * mass F T R + loss F T + (copies F A R T).card * (T.card - H.card) ≤
      8*T.card + g := by
  have := d.charge sub ti
  have := copy_load F H.card A R T
  omega

lemma Sheet.excess (d : Sheet F H A R g) (sub : T ⊆ R) (ti : indep F T) :
    2 * surplus F R T ≤ g := by
  refine le_trans ?_ (d.gains T sub ti)
  unfold surplus
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have := d.low (sub hi)
  omega

lemma Sheet.weight (d : Sheet F H A R g) (sub : T ⊆ R) (ti : indep F T) :
    mass F T R ≤ 4 * T.card + g / 2 := by
  have h := d.excess sub ti
  have k : mass F T R ≤ ∑ i ∈ T, (4 + (hits F i R - 4)) :=
    sum_le_sum fun i _ => by omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm] at k
  change mass F T R ≤ 4 * T.card + surplus F R T at k
  omega

lemma loss_le (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (h : T ⊆ R) :
    loss F T ≤ loss F R := sum_sub_le h

lemma lost_at (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (hi : i ∈ T) :
    8 - F.degree i ≤ loss F T := term_le_sum (f := fun z => 8 - F.degree z) hi

lemma loss_split (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (h : T ⊆ R) :
    loss F (R \ T) + loss F T = loss F R := sum_sdiff h

lemma Sheet.deficit (d : Sheet F H A R g) :
    (∑ p ∈ A, F.degree p) + loss F A = 8 * A.card := by
  rw [mul_comm,← smul_eq_mul,← sum_const]
  unfold loss
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have := d.upper p (mem_compl.mpr (disjoint_left.mp d.ha.symm hp))
  omega

lemma adj_weight (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (T U : Finset (Fin 23)) (w : Fin 23 → ℕ) :
    (∑ x ∈ T, (∑ y ∈ traceOn F x U, w y)) = ∑ y ∈ U, hits F y T * w y := by
  have e (x) : traceOn F x U = U.filter (fun y => F.Adj y x) := by
    ext y
    simp only [mem_trace,mem_filter]
    exact and_comm.trans (and_congr_right fun _ => F.adj_comm x y)
  have f (y) : T.filter (F.Adj y) = traceOn F y T := by
    ext x
    simp only [mem_trace,mem_filter,and_comm]
  simp only [e,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_filter,f,sum_const,smul_eq_mul]

lemma Sheet.excess_sum (d : Sheet F H A R g) :
    (∑ i ∈ R, hits F i R * (hits F i R - 4)) ≤ R.card * (g/2) := by
  have h (x) : surplus F R (traceOn F x R) ≤ g / 2 := by
    have := d.excess (T := traceOn F x R) inter_subset_right (trace_ind d.tf x R)
    omega
  rw [← adj_weight F R R (fun i => hits F i R - 4)]
  exact cap_sum fun i _ => h i

lemma Sheet.extra (d : Sheet F H A R g) :
    5 * surplus F R R ≤ R.card * (g/2) := by
  refine le_trans ?_ d.excess_sum
  unfold surplus
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases h : 5 ≤ hits F i R
  · exact Nat.mul_le_mul_right _ h
  rw [show hits F i R - 4 = 0 by omega,mul_zero,mul_zero]

lemma Sheet.projection (d : Sheet F H A R g) (sub : T ⊆ R) (ti : indep F T)
    (hp : p ∈ A) (hi : i ∈ T) :
    F.Adj p i ↔ hits F i (traceOn F p (R \ T)) = 0 := by
  rw [zero_iff]
  constructor
  · intro pi j hj
    exact common_free d.tf pi (mem_trace.mp hj).1
  intro h
  by_contra n
  obtain ⟨j,hj,e⟩ := d.maximal hp (sub hi) n
  have nq : j ∉ T := fun ht => ti i hi j ht e
  exact h j (mem_trace.mpr ⟨(mem_trace.mp hj).1,mem_sdiff.mpr ⟨(mem_trace.mp hj).2,nq⟩⟩) e

lemma Sheet.unique (d : Sheet F H A R g) (sub : T ⊆ R) (ti : indep F T)
    (hp : p ∈ A) (hq : q ∈ A)
    (e : traceOn F p (R \ T) = traceOn F q (R \ T)) :
    traceOn F p R = traceOn F q R := by
  ext i
  simp only [mem_trace]
  apply and_congr_left
  intro hi
  by_cases a : i ∈ T
  · rw [d.projection sub ti hp a,d.projection sub ti hq a,e]
  have z : i ∈ R \ T := mem_sdiff.mpr ⟨hi,a⟩
  have s := Finset.ext_iff.mp e i
  simpa only [mem_trace,z,and_true] using s

lemma full_choice
    (hp : p ∈ A) (full : traceOn F p R = T) :
    1 ≤ (copies F A R T).card := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,full⟩⟩

/- To order the tail rows we sort a natural key, breaking ties by
   the original vertex label. This never requires an order on graphs. -/
lemma rank_set (S : Finset (Fin 23)) {n : ℕ} (size : S.card = n) (key : Fin 23 → ℕ) :
    ∃ f : Fin n → Fin 23, Function.Injective f ∧ univ.image f = S ∧
      ∀ i j, i < j → key (f i) ≤ key (f j) := by
  let code := fun i : Fin 23 => 23 * key i + i.val
  have inj : Function.Injective code := by
    intro i j h
    apply Fin.ext
    dsimp only [code] at h
    omega
  let U := S.image code
  have sz : U.card = n := (card_image_of_injective S inj).trans size
  have pre (i : Fin n) : ∃ v ∈ S, code v = U.orderEmbOfFin sz i :=
    mem_image.mp (U.orderEmbOfFin_mem sz i)
  choose f hf eq using pre
  have distinct : Function.Injective f := by
    intro i j e
    apply (U.orderEmbOfFin sz).injective
    rw [← eq,← eq,e]
  refine ⟨f,distinct,eq_of_subset_of_card_le ?_ ?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hf j
  · rw [card_image_of_injective _ distinct,card_univ,Fintype.card_fin,size]
  intro i j h
  have p := (U.orderEmbOfFin sz).strictMono h
  rw [← eq,← eq] at p
  dsimp only [code] at p
  omega

/- A pair of elementary accounting identities for nine columns.
   The numbers on the right arise from 23 * 8 / 2. -/
structure Nine (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H A R : Finset (Fin 23)) (g : ℕ) : Prop extends Sheet F H A R g where
  lo : 88 ≤ F.edgeFinset.card
  width : A.card = 9
  height : R.card + H.card = 14
  start : 1 ≤ H.card
  stop : H.card ≤ 3

lemma Nine.rowLoss (d : Nine F H A R g) :
    F.edgeFinset.card + g + loss F R = 92 + H.card := by
  have a := d.balance
  rw [d.width] at a
  have b := d.degrees (Subset.refl R)
  rw [d.rowSum,sym_mass F R A] at b
  have := d.height
  omega

lemma Nine.colLoss (d : Nine F H A R g) :
    F.edgeFinset.card + loss F A = 92 + g := by
  have := d.total
  have a := d.deficit
  rw [d.width] at a
  omega

lemma Nine.slack (d : Nine F H A R g) :
    g + loss F R ≤ 4 + H.card ∧ loss F A ≤ 4+g := by
  have := d.rowLoss
  have := d.colLoss
  have := d.lo
  omega

lemma Nine.restrict (d : Nine F H A R g) (eq : H.card = 3) : g ≤ 4 := by
  have r : R.card = 11 := by have := d.height; omega
  have bound : g ≤ 7 := by have := d.slack; omega
  have e := d.extra
  rw [r] at e
  have v := d.rowSum
  have w : mass F R R ≤ ∑ i ∈ R, (4 + (hits F i R - 4)) :=
    sum_le_sum fun i _ => by omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,r] at w
  unfold surplus at e
  omega

lemma Nine.long (d : Nine F H A R g) (s : ∀ p ∈ A, F.degree p ≤ 7) :
    (H.card = 1 ∧ g = 5 ∨ H.card = 2 ∧ (g = 5 ∨ g = 6)) ∧ F.edgeFinset.card = 88 := by
  have h := cap_sum s
  rw [d.width] at h
  have := d.lo
  have := d.total
  have := d.rowLoss
  have := d.slack
  have := d.start
  have := d.stop
  have h2 : H.card ≤ 2 := by
    by_contra! h3
    have := d.restrict (by omega)
    omega
  omega

/- Suppose no column has degree eight. We use 7 - |H|
   as the largest support size. At most one column is shorter. -/
structure Light (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H A R : Finset (Fin 23)) (g : ℕ) : Prop extends Nine F H A R g where
  dim : ∀ p ∈ A, F.degree p ≤ 7
  shape : H.card = 1 ∧ g = 5 ∨ H.card = 2 ∧ (g = 5 ∨ g = 6)
  edges : F.edgeFinset.card = 88

lemma Light.five (d : Light F H A R g) : 5 ≤ g ∧ g ≤ 6 := by
  have := d.shape
  omega

lemma Light.tight (d : Light F H A R g) :
    g + loss F R = 4 + H.card ∧ loss F R ≤ 1 := by
  have := d.shape
  have := d.rowLoss
  have := d.edges
  omega

lemma Light.one (d : Light F H A R g) :
    (∑ p ∈ A, (7 - F.degree p)) + 5 = g := by
  have t := d.total
  rw [d.edges] at t
  have e : (∑ p ∈ A, (7 - F.degree p)) + (∑ p ∈ A, F.degree p) = A.card * 7 := by
    rw [← sum_add_distrib]
    apply trace_sum
    intro x hx
    have := d.dim x hx
    omega
  rw [d.width] at e
  omega

lemma Light.rowMax (d : Light F H A R g) (hi : i ∈ R) :
    hits F i R ≤ 6 := by
  have a : 2 * (hits F i R - 4) ≤ g := by
    have x := d.excess (T := {i}) (singleton_subset_iff.mpr hi) (by simp [indep])
    simpa only [surplus,sum_singleton] using x
  have := d.shape
  have := d.limits i
  omega

lemma Light.colMin (d : Light F H A R g) (hp : p ∈ A) :
    6 ≤ F.degree p ∧ (g = 5 → F.degree p = 7) := by
  have e := term_le_sum (f := fun z => 7 - F.degree z) hp
  have := d.one
  have := d.five
  have := d.dim p hp
  omega

lemma Light.rowMin (d : Light F H A R g) (hi : i ∈ R) :
    7 ≤ F.degree i ∧ (g = 6 ∨ H.card = 1 → F.degree i = 8) := by
  have := lost_at F hi
  have := d.tight
  have := d.low hi
  have := d.shape
  omega

lemma Light.normal (d : Light F H A R g) (hc : H.card = 1) (hi : i ∈ R) :
    hits F i A + hits F i R = 8 := (d.row hi).trans ((d.rowMin hi).2 (Or.inr hc))

lemma Light.has (d : Light F H A R g) (hi : i ∈ R) :
    ∃ p ∈ A, F.Adj p i ∧ F.degree p = 7 := by
  by_contra! h
  have l := d.lower i hi
  let T := traceOn F i A
  have a : T.card ≤ ∑ p ∈ T, (7 - F.degree p) := by
    rw [← mul_one T.card]
    refine floor_sum ?_
    intro p hp
    obtain ⟨e,hp⟩ := mem_trace.mp hp
    have := d.dim p hp
    have := h p hp e.symm
    omega
  have b : T ⊆ A := inter_subset_right
  have c := a.trans (sum_sub_le b)
  change hits F i A ≤ _ at c
  have u := d.one
  have v := d.five
  have w : g = 6 := by omega
  have x := (d.rowMin hi).2 (Or.inl w)
  have := d.rowMax hi
  have := d.row hi
  omega

/- The edges left outside an independent set and the supports
   through a fixed row. The half-edge count is exact. -/
abbrev leftOver (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (R : Finset (Fin 23)) (g : ℕ) (I : Finset (Fin 23)) :=
  20 + g - mass F I R

abbrev omitSet (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (R : Finset (Fin 23)) (v p : Fin 23) :=
  (R \ traceOn F v R) \ traceOn F p R

lemma Sheet.left (d : Sheet F H A R g) (sub : I ⊆ R) (fi : indep F I) :
    mass F I R + leftOver F R g I = 20 + g ∧
    mass F (R \ I) (R \ I) = 2 * leftOver F R g I := by
  have := ind_account F sub fi
  have := d.rowSum
  unfold leftOver
  omega

lemma Sheet.neigh (d : Sheet F H A R g) (p : Fin 23) :
    mass F (traceOn F p R) R + leftOver F R g (traceOn F p R) = 20 + g ∧
    mass F (R \ traceOn F p R) (R \ traceOn F p R) =
      2 * leftOver F R g (traceOn F p R) :=
  d.left inter_subset_right (trace_ind d.tf p R)

lemma Sheet.avoid (d : Sheet F H A R g) (e : F.Adj p v) :
    traceOn F p R ⊆ R \ traceOn F v R := trace_subset e d.tf R

lemma omit_row (hi : i ∈ omitSet F R v p) :
    i ∈ R ∧ ¬ F.Adj v i ∧ ¬ F.Adj p i := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  obtain ⟨c,f⟩ := mem_sdiff.mp a
  exact ⟨c,fun e => f (mem_trace.mpr ⟨e,c⟩),fun e => b (mem_trace.mpr ⟨e,c⟩)⟩

lemma Sheet.omitSize (d : Sheet F H A R g) (e : F.Adj p v) :
    (omitSet F R v p).card + hits F p R + hits F v R = R.card := by
  rw [omitSet,card_sdiff_of_subset (d.avoid e)]
  have := card_le_card (d.avoid e)
  rw [Nat.sub_add_cancel this]
  exact card_split inter_subset_right

lemma Sheet.omitMass (d : Sheet F H A R g) (e : F.Adj p v) :
    mass F (omitSet F R v p) R =
      leftOver F R g (traceOn F v R) + leftOver F R g (traceOn F p R) := by
  have a := msplit F R (d.avoid e)
  have b := msplit (S := traceOn F v R) F R inter_subset_right
  have := (d.neigh v).1
  have := (d.neigh p).1
  have := d.rowSum
  unfold omitSet
  omega

lemma Sheet.omitMinimal (d : Sheet F H A R g) (hp : p ∈ A) (e : F.Adj p v)
    (hi : i ∈ omitSet F R v p) :
    ∃ j ∈ R \ traceOn F v R, j ∉ omitSet F R v p ∧ F.Adj i j := by
  obtain ⟨a,_,b⟩ := omit_row hi
  obtain ⟨j,hj,f⟩ := d.maximal hp a b
  exact ⟨j,d.avoid e hj,fun h => (mem_sdiff.mp h).2 hj,f⟩

lemma Sheet.cover (d : Sheet F H A R g)
    (hi : i ∈ R \ traceOn F v R) (hj : j ∈ R \ traceOn F v R)
    (e : F.Adj i j) (p : Fin 23) : i ∈ omitSet F R v p ∨ j ∈ omitSet F R v p := by
  by_cases a : i ∈ traceOn F p R
  · exact Or.inr (mem_sdiff.mpr ⟨hj,fun b => trace_ind d.tf p R i a j b e⟩)
  exact Or.inl (mem_sdiff.mpr ⟨hi,a⟩)

lemma Light.cost (d : Light F H A R g) (hp : p ∈ A) (sz : F.degree p = 7) :
    g + 6 * H.card + loss F (traceOn F p R) +
        (∑ z ∈ A.erase p, penalty F H.card R (traceOn F p R) z) ≤
      2 * leftOver F R g (traceOn F p R) + 9 := by
  have a := d.charge (T := traceOn F p R) inter_subset_right (trace_ind d.tf p R)
  rw [← add_sum_erase _ _ hp] at a
  have s := d.col hp
  have z : hits F p (traceOn F p R) = hits F p R := by
    exact congrArg Finset.card (inter_left_idem _ _ : F.neighborFinset p ∩
      (F.neighborFinset p ∩ R) = F.neighborFinset p ∩ R)
  have y : penalty F H.card R (traceOn F p R) p = 7 - 2*H.card := by
    unfold penalty
    rw [z]
    omega
  rw [y] at a
  have := (d.neigh p).1
  change _ ≤ 8 * hits F p R + g at a
  omega

lemma Sheet.sharedCount (d : Sheet F H A R g) (e : F.Adj p v) (f : F.Adj q v) :
    hits F q (traceOn F p R) + R.card =
      hits F p R + hits F q R + hits F v R +
        (omitSet F R v p ∩ omitSet F R v q).card := by
  let W := R \ traceOn F v R
  let I := traceOn F p R
  let J := traceOn F q R
  have a : I ∪ J ⊆ W := union_subset (d.avoid e) (d.avoid f)
  have b : omitSet F R v p ∩ omitSet F R v q = W \ (I ∪ J) := by
    ext x
    simp only [omitSet,mem_sdiff,mem_inter,mem_union,not_or,W,I,J]
    tauto
  have c := card_union_add_card_inter I J
  have m : (I ∩ J).card = hits F q (traceOn F p R) := by
    rw [inter_comm]
    exact eval_hit inter_subset_right q
  have w : W.card + hits F v R = R.card := card_split inter_subset_right
  have i : I.card = hits F p R := rfl
  have j : J.card = hits F q R := rfl
  have k := card_le_card a
  rw [b,card_sdiff_of_subset a]
  omega

lemma Light.fine (d : Light F H A R g) (e : F.Adj p v) (f : F.Adj q v)
    (hp : p ∈ A) (hq : q ∈ A) (sp : F.degree p = 7) (sq : F.degree q = 7) :
    penalty F H.card R (traceOn F p R) q =
      2 * (hits F v R + (omitSet F R v p ∩ omitSet F R v q).card) - (7 + 2 * H.card) := by
  have := d.sharedCount e f
  have := d.col hp
  have := d.col hq
  have := d.height
  unfold penalty
  omega

lemma Light.major (d : Light F H A R g)
    (e : F.Adj p v) (hp : p ∈ A) (sp : F.degree p = 7) :
    g + 6 * H.card + loss F (traceOn F p R) +
        (∑ z ∈ A.erase p, penalty F H.card R (traceOn F p R) z) +
        2 * leftOver F R g (traceOn F v R) ≤
      2 * mass F (omitSet F R v p) R + 9 := by
  have := d.cost hp sp
  have := d.omitMass e
  omega

lemma Light.regSize (d : Light F H A R g)
    (e : F.Adj p v) (hp : p ∈ A) (sp : F.degree p = 7) :
    (omitSet F R v p).card + hits F v R = 7 := by
  have := d.omitSize e
  have := d.col hp
  have := d.height
  omega

lemma Sheet.coincide (d : Sheet F H A R g) (e : F.Adj p v) (f : F.Adj q v)
    (same : omitSet F R v p = omitSet F R v q) :
    traceOn F p R = traceOn F q R := by
  ext i
  constructor
  · intro h
    by_contra fail
    have := mem_sdiff.mpr ⟨d.avoid e h,fail⟩
    exact (mem_sdiff.mp (show i ∈ omitSet F R v p from same.symm ▸ this)).2 h
  intro h
  by_contra fail
  have := mem_sdiff.mpr ⟨d.avoid f h,fail⟩
  exact (mem_sdiff.mp (show i ∈ omitSet F R v q from same ▸ this)).2 h

lemma Sheet.pairExtra (d : Sheet F H A R g) (hi : i ∈ R) (hj : j ∈ R)
    (ne : j ≠ i) (n : ¬ F.Adj i j) :
    2 * ((hits F i R - 4) + (hits F j R - 4)) ≤ g := by
  have f : indep F {i,j} := indep_add (by simp [indep]) (by simpa using n)
  have s : ({i,j} : Finset (Fin 23)) ⊆ R := insert_subset hi (singleton_subset_iff.mpr hj)
  have a := d.excess s f
  simpa only [surplus,sum_insert (show i ∉ ({j} : Finset (Fin 23)) by simpa using ne.symm),
    sum_singleton] using a

lemma disjoint_hits (tf : F.CliqueFree 3) (e : F.Adj i j) (S : Finset (Fin 23)) :
    hits F i S + hits F j S ≤ S.card := by
  change (traceOn F i S).card + (traceOn F j S).card ≤ S.card
  rw [← card_union_of_disjoint (traces_disjoint tf e S)]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

lemma Light.separate (d : Light F H A R g) (hi : i ∈ R) (hj : j ∈ R)
    (e : F.Adj i j) (hc : H.card = 1) :
    7 ≤ hits F i R + hits F j R := by
  have := disjoint_hits d.tf e A
  have := d.width
  have := d.normal hc hi
  have := d.normal hc hj
  omega

lemma ind_lone (F : SimpleGraph (Fin 23)) (i : Fin 23) : indep F {i} := by simp [indep]

lemma omittedAway (h : i ∈ omitSet F R v p) (e : F.Adj p v) : i ≠ v := by
  intro a
  exact (omit_row h).2.2 (a.symm ▸ e)

lemma Light.oneHole (d : Light F H A R g) (hv : v ∈ R) (tv : hits F v R = 6)
    (e : F.Adj p v) (hp : p ∈ A) (sp : F.degree p = 7) :
    ∃ i ∈ R, omitSet F R v p = {i} ∧
      1 ≤ leftOver F R g (traceOn F v R) ∧ H.card = 1 ∧ hits F i R ≤ 4 := by
  have sz := d.regSize e hp sp
  obtain ⟨i,hi⟩ := card_eq_one.mp (by omega : (omitSet F R v p).card = 1)
  have a : i ∈ omitSet F R v p := hi.symm ▸ mem_singleton_self i
  obtain ⟨r,n,_⟩ := omit_row a
  obtain ⟨j,hj,_,f⟩ := d.omitMinimal hp e a
  have pos := mass_min (mem_sdiff.mp a).1 hj f
  rw [(d.neigh v).2] at pos
  have x := d.pairExtra hv r (omittedAway a e) n
  have y := d.major e hp sp
  rw [hi,show mass F {i} R = hits F i R from sum_singleton _ _] at y
  have := d.shape
  exact ⟨i,r,hi,by omega,by omega,by omega⟩

lemma pair_lift {S : Finset (Fin 23)} (sz : S.card = 2) (hi : i ∈ S) :
    ∃ j, j ≠ i ∧ S = {i,j} := by
  have a : (S.erase i).card = 1 := by rw [card_erase_of_mem hi,sz]
  obtain ⟨j,e⟩ := card_eq_one.mp a
  have x : j ∈ S.erase i := e.symm ▸ mem_singleton_self j
  exact ⟨j,(mem_erase.mp x).1,by rw [← e,insert_erase hi]⟩

lemma Light.sixRule (d : Light F H A R g) (hv : v ∈ R) (tv : hits F v R = 6)
    (e : F.Adj p v) (f : F.Adj q v) (hp : p ∈ A) (hq : q ∈ A)
    (ne : q ≠ p) (sp : F.degree p = 7) (sq : F.degree q = 7)
    (one : omitSet F R v p = {i}) (two : omitSet F R v q = {j}) :
    H.card = 1 ∧ leftOver F R g (traceOn F v R) = 1 ∧ hits F i R = 4 ∧ F.Adj i j := by
  obtain ⟨x,_,a,pos,hc,t⟩ := d.oneHole hv tv e hp sp
  rw [one,singleton_inj] at a
  subst x
  have b := d.major e hp sp
  have m := term_le_sum (f := penalty F H.card R (traceOn F p R))
    (mem_erase.mpr ⟨ne,hq⟩ : q ∈ A.erase p)
  rw [d.fine e f hp hq sp sq,tv,one,two] at m
  rw [one,show mass F {i} R = hits F i R from sum_singleton _ _] at b
  have := d.shape
  have ij : i ≠ j := by
    intro eq
    rw [eq,inter_self,card_singleton] at m
    omega
  have hi : i ∈ omitSet F R v p := one.symm ▸ mem_singleton_self i
  obtain ⟨u,hu,_,iu⟩ := d.omitMinimal hp e hi
  have w := d.cover (mem_sdiff.mp hi).1 hu iu q
  rw [two,mem_singleton,mem_singleton] at w
  exact ⟨hc,by omega,by omega,(w.resolve_left ij) ▸ iu⟩

structure SixAround (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H A R : Finset (Fin 23)) (g : ℕ) (v p q x y : Fin 23) : Prop
    extends Light F H A R g where
  vr : v ∈ R
  tv : hits F v R = 6
  hc : H.card = 1
  pair : traceOn F v A = {p,q}
  diff : p ≠ q
  xx : omitSet F R v p = {x}
  yy : omitSet F R v q = {y}
  xy : F.Adj x y
  tx : hits F x R = 4
  ty : hits F y R = 4
  high : mass F (traceOn F v R) R = 24

lemma Light.sixPair (d : Light F H A R g) (hv : v ∈ R) (tv : hits F v R = 6) :
    ∃ p q x y, SixAround F H A R g v p q x y := by
  obtain ⟨p,hp,e,sp⟩ := d.has hv
  obtain ⟨x,_,a,_,hc,_⟩ := d.oneHole hv tv e hp sp
  have u := d.normal hc hv
  obtain ⟨q,ne,z⟩ := pair_lift (S := traceOn F v A) (by change hits F v A = 2; omega)
    (mem_trace.mpr ⟨e.symm,hp⟩)
  have hq : q ∈ traceOn F v A := by simp [z]
  obtain ⟨f,hq⟩ := mem_trace.mp hq
  have gg : g = 5 := by have := d.shape; omega
  have sq := (d.colMin hq).2 gg
  obtain ⟨y,_,b,_,_,_⟩ := d.oneHole hv tv f.symm hq sq
  obtain ⟨_,m,s,r⟩ := d.sixRule hv tv e f.symm hp hq ne sp sq a b
  have t := (d.sixRule hv tv f.symm e hq hp ne.symm sq sp b a).2.2.1
  have := (d.neigh v).1
  exact ⟨p,q,x,y,d,hv,tv,hc,z,ne.symm,a,b,r,s,t,by omega⟩

lemma Light.sixWide (d : Light F H A R g) (hc : H.card = 1) (hz : z ∈ A) :
    hits F z R = 6 := by
  have gg : g = 5 := by have := d.shape; omega
  have := d.col hz
  have := (d.colMin hz).2 gg
  omega

lemma SixAround.gap (d : SixAround F H A R g v p q x y) :
    mass F (R \ traceOn F v R) (R \ traceOn F v R) = 2 := by
  have e := d.neigh v
  have := d.high
  have := d.shape
  have := d.hc
  omega

lemma SixAround.centre (d : SixAround F H A R g v p q x y)
    (hi : i ∈ R \ traceOn F v R) (ti : hits F i R = 4) :
    hits F i A = 4 ∧ 3 ≤ hits F i (traceOn F v R) := by
  have := d.normal d.hc (mem_sdiff.mp hi).1
  have := single_cap d.gap.le hi
  have := intersect_add (S := traceOn F v R) F i inter_subset_right
  omega

lemma SixAround.flip (d : SixAround F H A R g v p q x y) :
    x ∈ R \ traceOn F v R ∧ y ∈ R \ traceOn F v R :=
  ⟨(mem_sdiff.mp (show x ∈ omitSet F R v p from d.xx.symm ▸ mem_singleton_self x)).1,
    (mem_sdiff.mp (show y ∈ omitSet F R v q from d.yy.symm ▸ mem_singleton_self y)).1⟩

lemma SixAround.uniqueException (d : SixAround F H A R g v p q x y) :
    ∃ r : Fin 23, ∀ z ∈ A, z ≠ r → hits F z (traceOn F v R) ≤ 3 := by
  obtain ⟨a,b⟩ := d.centre d.flip.1 d.tx
  obtain ⟨c,e⟩ := d.centre d.flip.2 d.ty
  let S := traceOn F x A ∪ traceOn F y A
  have s : S ⊆ A := union_subset inter_subset_right inter_subset_right
  have u : (A \ S).card = 1 := by
    rw [card_sdiff_of_subset s, d.width]
    unfold S
    rw [card_union_of_disjoint (traces_disjoint d.tf d.xy A)]
    change 9 - (hits F x A + hits F y A) = 1
    omega
  obtain ⟨r,h⟩ := card_eq_one.mp u
  refine ⟨r,?_⟩
  intro z hz ne
  have h' : z ∈ S := by
    by_contra f
    exact ne (mem_singleton.mp (h ▸ (mem_sdiff.mpr ⟨hz,f⟩ : z ∈ A \ S)))
  have tv : (traceOn F v R).card = 6 := d.tv
  rcases mem_union.mp h' with hy|hy
  · have := disjoint_hits d.tf (mem_trace.mp hy).1 (traceOn F v R)
    omega
  have := disjoint_hits d.tf (mem_trace.mp hy).1 (traceOn F v R)
  omega

lemma Sheet.external (d : Sheet F H A R g) (sub : T ⊆ R) (ti : indep F T)
    (hi : i ∈ T) (e : F.Adj i z) :
    hits F i R + hits F z (R \ T) ≤ R.card - T.card := by
  have a := disjoint_hits d.tf e (R \ T)
  rw [card_sdiff_of_subset sub] at a
  have b := intersect_add F i sub
  rw [indep_hits F ti hi] at b
  omega

lemma SixAround.into (d : SixAround F H A R g v p q x y)
    (r : Fin 23) (hi : i ∈ traceOn F v R) :
    1 ≤ ((traceOn F i A).erase r).card := by
  have := d.normal d.hc (mem_trace.mp hi).2
  have := d.rowMax (mem_trace.mp hi).2
  have : 2 ≤ (traceOn F i A).card := by change 2 ≤ hits F i A; omega
  by_cases h : r ∈ traceOn F i A
  · rw [card_erase_of_mem h]; omega
  rw [erase_eq_of_notMem h]
  omega

lemma SixAround.low (d : SixAround F H A R g v p q x y)
    (r : Fin 23) (u : ∀ z ∈ A, z ≠ r → hits F z (traceOn F v R) ≤ 3)
    (hi : i ∈ traceOn F v R) (hz : z ∈ (traceOn F i A).erase r) :
    3 ≤ hits F z (R \ traceOn F v R) ∧ hits F i R ≤ 4 := by
  obtain ⟨ne,hz⟩ := mem_erase.mp hz
  obtain ⟨e,ha⟩ := mem_trace.mp hz
  have a := d.external (T := traceOn F v R) inter_subset_right (trace_ind d.tf v R) hi e
  have b := intersect_add (S := traceOn F v R) F z inter_subset_right
  have tv : (traceOn F v R).card = 6 := d.tv
  have := d.sixWide d.hc ha
  have := d.height
  have := d.hc
  have := u z ha ne
  omega

lemma SixAround.four (d : SixAround F H A R g v p q x y) (hi : i ∈ traceOn F v R) :
    hits F i R = 4 := by
  obtain ⟨r,h⟩ := d.uniqueException
  have m (j) (hj : j ∈ traceOn F v R) : hits F j R ≤ 4 := by
    obtain ⟨z,hz⟩ := card_pos.mp (d.into r hj)
    exact (d.low r h hj hz).2
  refine eq_at_bound m ?_ hi
  have a := d.high
  have b : (traceOn F v R).card = 6 := d.tv
  change _ ≤ mass F (traceOn F v R) R
  omega

lemma SixAround.lowest (d : SixAround F H A R g v p q x y) (hi : i ∈ R) :
    3 ≤ hits F i R := by
  by_cases a : i ∈ traceOn F v R
  · rw [d.four a]; decide
  obtain ⟨j,hj,e⟩ := hit_edge F (d.lower i hi).2
  have u := (F.mem_neighborFinset i j).mp e
  have e' := d.separate hi hj u d.hc
  by_cases b : j ∈ traceOn F v R
  · have := d.four b; omega
  have f := d.cover (mem_sdiff.mpr ⟨hi,a⟩) (mem_sdiff.mpr ⟨hj,b⟩) u p
  rw [d.xx,mem_singleton,mem_singleton] at f
  have := d.tx
  rcases f with rfl|rfl <;> omega

lemma Sheet.fixedOutside (d : Sheet F H A R g) (sub : T ⊆ R) (ti : indep F T)
    (hi : i ∈ T) (e : F.Adj i z)
    (sz : R.card ≤ T.card + hits F i R + hits F z (R \ T)) :
    traceOn F z (R \ T) = (R \ T) \ traceOn F i (R \ T) := by
  apply trace_comp d.tf e.symm
  have a := d.external sub ti hi e
  have b := intersect_add F i sub
  rw [indep_hits F ti hi] at b
  rw [card_sdiff_of_subset sub]
  omega

lemma almostAll {I : Finset (Fin 23)} (i : Fin 23) :
    I.card ≤ (I.erase i).card + 1 := by
  by_cases a : i ∈ I
  · rw [card_erase_of_mem a]; omega
  rw [erase_eq_of_notMem a]; omega

lemma SixAround.absurd (d : SixAround F H A R g v p q x y) : False := by
  let Z := traceOn F v R
  have sub : Z ⊆ R := inter_subset_right
  have ti : indep F Z := trace_ind d.tf v R
  have tv : Z.card = 6 := d.tv
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < Z.card)
  have f := d.four hi
  have a := d.normal d.hc (mem_trace.mp hi).2
  obtain ⟨r,h⟩ := d.uniqueException
  let L := (traceOn F i A).erase r
  have ll : 3 ≤ L.card := by
    have e : hits F i A ≤ L.card + 1 := almostAll r
    omega
  have proj (w) (hw : w ∈ L) :
      traceOn F w (R \ Z) = (R \ Z) \ traceOn F i (R \ Z) := by
    have b : 3 ≤ hits F w (R \ Z) := (d.low r h hi hw).1
    have := d.height
    have := d.hc
    exact d.fixedOutside sub ti hi (mem_trace.mp (mem_erase.mp hw).2).1 (by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < L.card)
  have za := (mem_trace.mp (mem_erase.mp hz).2).2
  let I := traceOn F z R
  have ii : I ⊆ R := inter_subset_right
  have sz : I.card = 6 := d.sixWide d.hc za
  have cols : 3 ≤ (copies F A R I).card := by
    refine ll.trans (card_le_card ?_)
    intro w hw
    have wa := (mem_trace.mp (mem_erase.mp hw).2).2
    exact mem_filter.mpr ⟨wa,d.unique sub ti wa za ((proj w hw).trans (proj z hz).symm)⟩
  have extra := d.pressure ii (trace_ind d.tf z R)
  have fe : hits F z (R \ Z) = 3 := by
    have b : 3 ≤ hits F z (R \ Z) := (d.low r h hi hz).1
    have c := d.external sub ti hi (mem_trace.mp (mem_erase.mp hz).2).1
    have := d.height
    have := d.hc
    omega
  have n : (I ∩ Z).card = 3 := by
    have c := intersect_add F z sub
    rw [d.sixWide d.hc za,fe] at c
    change (traceOn F z R ∩ Z).card = 3
    rw [eval_hit sub]
    omega
  have lower : I.card * 3 + (I ∩ Z).card ≤ mass F I R := by
    have eq : I ∩ Z = I.filter (fun x => x ∈ Z) := by ext w; simp
    rw [eq,← sum_top]
    rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro w hw
    split
    · rename_i h
      rw [d.four h]
    simpa using d.lowest (ii hw)
  have := d.shape
  rw [d.hc,sz] at extra
  have := d.hc
  omega

lemma Light.fiveMax (d : Light F H A R g) (hi : i ∈ R) :
    hits F i R ≤ 5 := by
  by_contra! h
  obtain ⟨p,q,x,y,u⟩ := d.sixPair hi (le_antisymm (d.rowMax hi) h)
  exact u.absurd

/- In the degree-five case Z is the row neighborhood. In W each
   of the three supports through v omits two rows. These pairs
   are minimal vertex covers of exactly n edges. -/
structure Five (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H A R : Finset (Fin 23)) (g : ℕ) (v : Fin 23) (P Z W : Finset (Fin 23))
    (n : ℕ) : Prop extends Light F H A R g where
  vr : v ∈ R
  tv : hits F v R = 5
  pre : P = traceOn F v A
  zone : Z = traceOn F v R
  other : W = R \ Z
  count : P.card = 3
  regular : ∀ p ∈ P, F.degree p = 7
  num : n = leftOver F R g Z

structure Duo (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (R : Finset (Fin 23)) (v : Fin 23) (P : Finset (Fin 23)) (p x y : Fin 23) : Prop where
  col : p ∈ P
  ne : x ≠ y
  eq : omitSet F R v p = {x,y}

lemma Duo.rev (a : Duo F R v P p x y) : Duo F R v P p y x :=
  ⟨a.col,a.ne.symm,a.eq.trans (pair_comm _ _)⟩

lemma Duo.inSet (a : Duo F R v P p x y) : x ∈ omitSet F R v p := by simp [a.eq]

lemma Duo.row (a : Duo F R v P p x y) :
    x ∈ R ∧ ¬ F.Adj v x ∧ ¬ F.Adj p x := omit_row a.inSet

lemma Five.cols (d : Five F H A R g v P Z W n) (hp : p ∈ P) : F.Adj p v ∧ p ∈ A := by
  rw [d.pre] at hp
  exact ⟨(mem_trace.mp hp).1.symm,(mem_trace.mp hp).2⟩

lemma Five.duo (d : Five F H A R g v P Z W n) (hp : p ∈ P) :
    ∃ x y, Duo F R v P p x y := by
  obtain ⟨e,b⟩ := d.cols hp
  have a := d.regSize e b (d.regular p hp)
  rw [d.tv] at a
  obtain ⟨x,y,u,j⟩ := card_eq_two.mp (by omega : (omitSet F R v p).card = 2)
  exact ⟨x,y,hp,u,j⟩

lemma Five.sideW (d : Five F H A R g v P Z W n)
    (a : Duo F R v P p x y) : x ∈ W := by
  rw [d.other,d.zone]
  exact (mem_sdiff.mp a.inSet).1

lemma Five.ns (d : Five F H A R g v P Z W n) : n + mass F Z R = 20 + g ∧
    mass F W W = 2 * n := by
  rw [d.num,d.other,d.zone,add_comm]
  exact d.neigh v

lemma Five.atLeast (d : Five F H A R g v P Z W n) : 3 ≤ n := by
  have e := d.weight (T := traceOn F v R) inter_subset_right (trace_ind d.tf v R)
  have f : (traceOn F v R).card = 5 := d.tv
  have a := d.ns
  rw [d.zone] at a
  have := d.five
  omega

lemma Five.split (d : Five F H A R g v P Z W n) (i : Fin 23) :
    hits F i Z + hits F i W = hits F i R := by
  rw [d.other,d.zone]
  exact intersect_add F i inter_subset_right

lemma Five.covered (d : Five F H A R g v P Z W n)
    (a : Duo F R v P p x y) (hi : i ∈ W) (hj : j ∈ W)
    (ij : F.Adj i j) : i = x ∨ i = y ∨ j = x ∨ j = y := by
  rw [d.other,d.zone] at hi hj
  have h := d.cover hi hj ij p
  simpa only [a.eq,mem_insert,mem_singleton,or_assoc] using h

lemma Five.witness (d : Five F H A R g v P Z W n)
    (a : Duo F R v P p x y) : ∃ i ∈ W, x ≠ i ∧ y ≠ i ∧ F.Adj x i := by
  obtain ⟨e,b⟩ := d.cols a.col
  obtain ⟨i,hi,c,f⟩ := d.omitMinimal b e a.inSet
  rw [d.other,d.zone]
  exact ⟨i,hi,f.ne,fun eq => c (eq ▸ a.rev.inSet),f⟩

lemma Five.fullCharge (d : Five F H A R g v P Z W n)
    (a : Duo F R v P p x y) :
    mass F (traceOn F p R) R + hits F x R + hits F y R = 20 + g + n := by
  have e := d.omitMass (d.cols a.col).1
  rw [a.eq,mass_insert F (by simpa using a.ne : x ∉ ({y} : Finset (Fin 23))),
    show mass F {y} R = hits F y R from sum_singleton _ _] at e
  have := (d.neigh p).1
  rw [d.num,d.zone]
  omega

lemma Five.budget (d : Five F H A R g v P Z W n)
    (a : Duo F R v P p x y) {j : Fin 23} (hq : q ∈ P) (hj : j ∈ P)
    (qp : q ≠ p) (jp : j ≠ p) (jq : j ≠ q) :
    g + 6 * H.card + loss F (traceOn F p R) + 2*n +
      (3 + 2 * (omitSet F R v p ∩ omitSet F R v q).card - 2*H.card) +
      (3 + 2 * (omitSet F R v p ∩ omitSet F R v j).card - 2*H.card) ≤
      2 * (hits F x R + hits F y R) + 9 := by
  obtain ⟨e,hp⟩ := d.cols a.col
  obtain ⟨f,b⟩ := d.cols hq
  obtain ⟨r,c⟩ := d.cols hj
  have k := d.regular p a.col
  have i := d.major e hp k
  rw [a.eq,mass_insert F (by simpa using a.ne : x ∉ ({y} : Finset (Fin 23))),
    show mass F {y} R = hits F y R from sum_singleton _ _] at i
  have w := pair_sum_le (f := penalty F H.card R (traceOn F p R))
    (mem_erase.mpr ⟨qp,b⟩ : q ∈ A.erase p) (mem_erase.mpr ⟨jp,c⟩) jq
  rw [d.fine e f hp b k (d.regular q hq),d.fine e r hp c k (d.regular j hj),d.tv] at w
  rw [d.num,d.zone]
  omega

abbrev openBill (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (Z : Finset (Fin 23)) (z : Fin 23) := 3 - hits F z Z

abbrev missed (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (P : Finset (Fin 23)) (x : Fin 23) := P \ traceOn F x P

abbrev debit (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A P Z : Finset (Fin 23)) (x : Fin 23) :=
  hits F x (A \ P) * (hits F x Z - 2)

lemma Five.pa (d : Five F H A R g v P Z W n) : P ⊆ A := fun _ h => (d.cols h).2

lemma Five.ledger (d : Five F H A R g v P Z W n) :
    (∑ z ∈ A \ P, openBill F Z z) + 2 ≤ n := by
  have c := d.fee_bound (T := traceOn F v R) inter_subset_right (trace_ind d.tf v R)
  rw [← d.zone] at c
  have e : (∑ z ∈ P, fee F H.card R Z z) = 0 := by
    refine sum_eq_zero fun z hz => ?_
    have f : hits F z Z = 0 := by
      rw [zero_iff,d.zone]
      intro x hx a
      exact common_free d.tf (d.cols hz).1 a (mem_trace.mp hx).1
    unfold fee
    rw [f,Nat.zero_min]
  unfold bill at c
  rw [← sum_sdiff d.pa,e,add_zero] at c
  have u : (∑ z ∈ A \ P, openBill F Z z) + (∑ z ∈ A \ P, fee F H.card R Z z) ≤
      (A \ P).card * 3 := by
    rw [← sum_add_distrib]
    apply cap_sum
    intro z hz
    have a := (mem_sdiff.mp hz).1
    have := d.col a
    have := d.dim z a
    have := d.split z
    unfold openBill fee
    rw [← d.other]
    omega
  rw [card_sdiff_of_subset d.pa,d.width,d.count] at u
  have := d.ns
  omega

lemma Five.line (d : Five F H A R g v P Z W n) (x : Fin 23) :
    debit F A P Z x ≤ ∑ z ∈ traceOn F x (A \ P), openBill F Z z := by
  apply floor_sum
  intro z hz
  have := disjoint_hits d.tf (mem_trace.mp hz).1 Z
  have s : Z.card = 5 := d.zone ▸ d.tv
  unfold openBill
  omega

lemma Five.single (d : Five F H A R g v P Z W n) (x : Fin 23) :
    debit F A P Z x + 2 ≤ n :=
  le_trans (Nat.add_le_add_right ((d.line x).trans (sum_sub_le inter_subset_right)) 2) d.ledger

lemma Five.double (d : Five F H A R g v P Z W n) (e : F.Adj x y) :
    debit F A P Z x + debit F A P Z y + 2 ≤ n := by
  have a := Nat.add_le_add (d.line x) (d.line y)
  rw [← sum_union (traces_disjoint d.tf e _)] at a
  exact le_trans (Nat.add_le_add_right (a.trans
    (sum_sub_le (union_subset inter_subset_right inter_subset_right))) 2) d.ledger

lemma Five.funds (d : Five F H A R g v P Z W n) (hi : i ∈ R) :
    hits F i (A \ P) + hits F i R + (8 - F.degree i) = 5 + (missed F P i).card := by
  have m : (missed F P i).card + hits F i P = P.card := card_split inter_subset_right
  have := d.count
  have := d.row hi
  have := d.toSheet.low hi
  have := intersect_add F i d.pa
  omega

lemma Duo.miss (a : Duo F R v P p x y) : p ∈ missed F P x :=
  mem_sdiff.mpr ⟨a.col,fun h => a.row.2.2 (mem_trace.mp h).1.symm⟩

lemma Duo.pay (a : Duo F R v P p x y) : 1 ≤ (missed F P x).card :=
  card_pos.mpr ⟨_,a.miss⟩

lemma Duo.twice (a : Duo F R v P p x y) (b : Duo F R v P q x i)
    (pq : p ≠ q) : 2 ≤ (missed F P x).card :=
  one_lt_card.mpr ⟨p,a.miss,q,b.miss,pq⟩

lemma Five.conflict (d : Five F H A R g v P Z W n)
    (a : Duo F R v P p x y) (tx : hits F x R = 5) (ty : hits F y R = 5)
    (gg : g = 5) : F.Adj x y := by
  by_contra e
  have i : indep F {v,x,y} := by
    refine indep_add (indep_add (ind_lone _ _) (by simpa using e)) ?_
    simp only [mem_insert,mem_singleton]
    rintro z (rfl|rfl)
    · exact a.row.2.1
    exact a.rev.row.2.1
  have s : ({v,x,y} : Finset (Fin 23)) ⊆ R :=
    insert_subset d.vr (insert_subset a.row.1 (singleton_subset_iff.mpr a.rev.row.1))
  have h := d.excess s i
  have u := omittedAway a.inSet (d.cols a.col).1
  have w := omittedAway a.rev.inSet (d.cols a.col).1
  have r : v ∉ ({x,y} : Finset (Fin 23)) := by simp [u.symm,w.symm]
  have z : x ∉ ({y} : Finset (Fin 23)) := by simp [a.ne]
  rw [surplus,sum_insert r,sum_insert z,sum_singleton,d.tv,tx,ty,gg] at h
  omega

/- These facts about minimal two-vertex covers will be used twice.
   No assumption on the side sizes is made here. -/
structure PairCover (F : SimpleGraph (Fin 23))
    (W : Finset (Fin 23)) (x y : Fin 23) : Prop where
  left : x ∈ W
  right : y ∈ W
  diff : x ≠ y
  covers : ∀ i ∈ W, ∀ j ∈ W, F.Adj i j → i = x ∨ i = y ∨ j = x ∨ j = y
  witness : ∃ i ∈ W, x ≠ i ∧ y ≠ i ∧ F.Adj x i
  second : ∃ i ∈ W, y ≠ i ∧ x ≠ i ∧ F.Adj y i

omit [DecidableRel F.Adj] in
lemma PairCover.symm (a : PairCover F W x y) : PairCover F W y x := by
  refine ⟨a.right,a.left,a.diff.symm,?_,a.second,a.witness⟩
  intro i hi j hj e
  have := a.covers i hi j hj e
  tauto

lemma Five.pairs (d : Five F H A R g v P Z W n) (a : Duo F R v P p x y) :
    PairCover F W x y :=
  ⟨d.sideW a,d.sideW a.rev,a.ne,fun _ hi _ hj e => d.covered a hi hj e,
    d.witness a,d.witness a.rev⟩

lemma Sheet.pairs (d : Sheet F H A R g) (hp : p ∈ A) (e : F.Adj p v)
    (a : Duo F R v P p x y) :
    PairCover F (R \ traceOn F v R) x y := by
  refine ⟨(mem_sdiff.mp a.inSet).1,(mem_sdiff.mp a.rev.inSet).1,a.ne,?_,?_,?_⟩
  · intro i hi j hj f
    have := d.cover hi hj f p
    simpa only [a.eq,mem_insert,mem_singleton,or_assoc] using this
  · obtain ⟨i,hi,c,f⟩ := d.omitMinimal hp e a.inSet
    exact ⟨i,hi,f.ne,fun eq => c (eq ▸ a.rev.inSet),f⟩
  obtain ⟨i,hi,c,f⟩ := d.omitMinimal hp e a.rev.inSet
  exact ⟨i,hi,f.ne,fun eq => c (eq ▸ a.inSet),f⟩

lemma PairCover.reach (a : PairCover F W x y) (hi : i ∈ W) (nx : i ≠ x) (ny : i ≠ y) :
    traceOn F i W ⊆ {x,y} := by
  intro j hj
  obtain ⟨e,h⟩ := mem_trace.mp hj
  simpa only [mem_insert,mem_singleton] using ((a.covers i hi j h e).resolve_left nx).resolve_left ny

lemma PairCover.small (a : PairCover F W x y) (hi : i ∈ W) (nx : i ≠ x) (ny : i ≠ y) :
    hits F i W ≤ 2 := (card_le_card (a.reach hi nx ny)).trans_eq (card_pair a.diff)

lemma PairCover.tight (a : PairCover F W x y) (hi : i ∈ W) (nx : i ≠ x) (ny : i ≠ y)
    (t : 2 ≤ hits F i W) : F.Adj i x ∧ F.Adj i y := by
  have eq := eq_of_subset_of_card_le (a.reach hi nx ny) ((card_pair a.diff).le.trans t)
  exact ⟨(mem_trace.mp (show x ∈ traceOn F i W by simp [eq])).1,
    (mem_trace.mp (show y ∈ traceOn F i W by simp [eq])).1⟩

lemma PairCover.total (a : PairCover F W x y) (u : mass F W W = 2*n) :
    hits F x W + hits F y W = n + if F.Adj x y then 1 else 0 := by
  have y' : y ∈ W \ {x} := by simp [a.right,a.diff.symm]
  have i : indep F ((W \ {x}) \ {y}) := by
    intro r hr s hs e
    simp only [mem_sdiff,mem_singleton] at hr hs
    have := a.covers r hr.1.1 s hs.1.1 e
    tauto
  have b := remove_one F a.left
  have c := remove_one F y'
  rw [mass_zero F i] at c
  have h := intersect_add F y (singleton_subset_iff.mpr a.left)
  split
  · rename_i e
    rw [hit_one e.symm] at h
    omega
  rename_i e
  have f : hits F y {x} = 0 := (zero_iff _ _ _).mpr (by simpa using mt Adj.symm e)
  rw [f] at h
  omega

lemma PairCover.overlap (a : PairCover F W x y) (b : PairCover F W x z) (ne : y ≠ z)
    (u : mass F W W = 2*n) :
    F.Adj y z ∧ hits F x W + 1 = n ∧
    hits F y W = 1 + (if F.Adj x y then 1 else 0) ∧
    hits F z W = 1 + (if F.Adj x z then 1 else 0) := by
  obtain ⟨i,hi,_,f,e⟩ := a.second
  have r := ((b.covers y a.right i hi e).resolve_left a.diff.symm).resolve_left ne
  have yz : F.Adj y z := (r.resolve_left f.symm) ▸ e
  have cap : traceOn F y (W \ {x}) ⊆ {z} := by
    intro j hj
    obtain ⟨s,t⟩ := mem_trace.mp hj
    obtain ⟨t,h⟩ := mem_sdiff.mp t
    have m := ((b.covers y a.right j t s).resolve_left a.diff.symm).resolve_left ne
    exact mem_singleton.mpr (m.resolve_left (by simpa using h))
  have p := (card_le_card cap).trans_eq (card_singleton z)
  have l := hit_pos yz (show z ∈ W \ {x} by simp [b.right,b.diff.symm])
  have q := intersect_add F y (singleton_subset_iff.mpr a.left)
  change hits F y (W \ {x}) ≤ 1 at p
  have ss : hits F y {x} = if F.Adj x y then 1 else 0 := by
    split
    · rename_i adj; exact hit_one adj.symm
    rename_i no
    apply (zero_iff _ _ _).mpr
    intro k hk
    rw [mem_singleton.mp hk]
    exact fun adj => no adj.symm
  have := a.total u
  have := b.total u
  exact ⟨yz,by omega,by omega,by omega⟩

lemma PairCover.apart (a : PairCover F W x y) (b : PairCover F W i j)
    (xi : x ≠ i) (xj : x ≠ j) (yi : y ≠ i) (yj : y ≠ j)
    (u : mass F W W = 2*n) : ¬ F.Adj x y ∧ n ≤ 4 := by
  have f := b.small a.left xi xj
  have h := b.small a.right yi yj
  have t := a.total u
  constructor
  · intro e; have := b.covers x a.left y a.right e; tauto
  omega

lemma thirdOf {α : Type*} [DecidableEq α] {S : Finset α} (sz : 3 ≤ S.card) (p q : α) :
    ∃ r ∈ S, r ≠ p ∧ r ≠ q := by
  by_contra! h
  have b : S ⊆ {p,q} := by
    intro i hi
    by_cases e : i = p
    · simp [e]
    simp [h i hi e]
  have c := card_le_card b
  have u := card_insert_le p ({q} : Finset α)
  rw [card_singleton] at u
  omega

lemma shareTwo (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (C : Fin 23 → Finset (Fin 23)) (i j : Fin 23)
    (meet : ∀ x ∈ P, i ∈ C x ∨ j ∈ C x) :
    ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ ∃ z, z ∈ C x ∧ z ∈ C y := by
  by_contra! n
  rcases meet p hp with a|a <;> rcases meet q hq with b|b <;> rcases meet r hr with c|c
  all_goals first
    | exact n p hp q hq pq _ a b
    | exact n p hp r hr pr _ a c
    | exact n q hq r hr qr _ b c

lemma promotePair (hp : p ∈ P) (s : (omitSet F R v p).card = 2)
    (hx : x ∈ omitSet F R v p) : ∃ y, Duo F R v P p x y := by
  obtain ⟨y,e,f⟩ := pair_lift s hx
  exact ⟨y,hp,e.symm,f⟩

lemma Five.choose (d : Five F H A R g v P Z W n) :
    ∃ p q r x y z, Duo F R v P p x y ∧ Duo F R v P q x z ∧ r ∈ P ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  obtain ⟨s,hs,t,ht,st⟩ := one_lt_card.mp (show 1 < P.card by rw [d.count]; decide)
  obtain ⟨u,hu,us,ut⟩ := thirdOf d.count.ge s t
  have k := d.atLeast
  have m := d.ns
  obtain ⟨i,hi,j,hj,e⟩ := edge_exists (by omega : 0 < mass F W W)
  have cut (w) (_ : w ∈ P) : i ∈ omitSet F R v w ∨ j ∈ omitSet F R v w := by
    rw [d.other,d.zone] at hi hj
    exact d.cover hi hj e w
  obtain ⟨p,hp,q,hq,pq,x,c,a⟩ :=
    shareTwo hs ht hu st us.symm ut.symm (omitSet F R v) i j cut
  have sz (w) (h : w ∈ P) : (omitSet F R v w).card = 2 := by
    obtain ⟨α,β,b⟩ := d.duo h
    rw [b.eq,card_pair b.ne]
  obtain ⟨y,b⟩ := promotePair hp (sz p hp) c
  obtain ⟨z,f⟩ := promotePair hq (sz q hq) a
  obtain ⟨r,hr,l,j⟩ := thirdOf d.count.ge p q
  exact ⟨p,q,r,x,y,z,b,f,hr,pq,l.symm,j.symm⟩

lemma Duo.inter (a : Duo F R v P p x y) (b : Duo F R v P q x z) :
    1 ≤ (omitSet F R v p ∩ omitSet F R v q).card :=
  card_pos.mpr ⟨x,mem_inter.mpr ⟨a.inSet,b.inSet⟩⟩

lemma Duo.same (a : Duo F R v P p x y) (b : Duo F R v P q x y) :
    (omitSet F R v p ∩ omitSet F R v q).card = 2 := by
  rw [a.eq,b.eq,inter_self,card_pair a.ne]

lemma Five.common (d : Five F H A R g v P Z W n)
    (a : Duo F R v P p x y) (b : Duo F R v P q x z) (ne : y ≠ z) :
    F.Adj y z ∧ hits F x W + 1 = n ∧
    hits F y W = 1 + (if F.Adj x y then 1 else 0) ∧
    hits F z W = 1 + (if F.Adj x z then 1 else 0) :=
  (d.pairs a).overlap (d.pairs b) ne d.ns.2

lemma Five.over (d : Five F H A R g v P Z W n) (hc : H.card = 2)
    (a : Duo F R v P p x y) (b : Duo F R v P q x z) (pq : p ≠ q) :
    n + 5 ≤ hits F x R + hits F y R := by
  obtain ⟨r,hr,rp,rq⟩ := thirdOf d.count.ge p q
  have := d.budget a b.col hr pq.symm rp rq
  have := a.inter b
  have := d.five
  omega

lemma Five.tax (d : Five F H A R g v P Z W n)
    (hi : i ∈ R) (u : a ≤ (missed F P i).card) (w : hits F i W ≤ b) :
    (5+a-(hits F i R+(8-F.degree i))) * (hits F i R - (b+2)) ≤ debit F A P Z i := by
  have := d.funds hi
  have := d.split i
  exact Nat.mul_le_mul (by omega) (by omega)

lemma Five.hurt (d : Five F H A R g v P Z W n) (hc : H.card = 2) (sz : n = 3)
    (a : Duo F R v P p x y) (b : Duo F R v P q x z)
    (pq : p ≠ q) (ne : y ≠ z) (no : ¬ F.Adj x y) :
    1 ≤ loss F {x,y} := by
  have w := d.over hc a b pq
  obtain ⟨_,u,f,_⟩ := d.common a b ne
  rw [if_neg no] at f
  have t := d.fiveMax a.row.1
  have s := d.fiveMax a.rev.row.1
  unfold loss
  rw [sum_insert (by simpa using a.ne : x ∉ ({y} : Finset (Fin 23))),sum_singleton]
  by_contra! h
  have l := (d.tax a.row.1 (a.twice b pq) (by omega : hits F x W ≤ 2)).trans
    (by have := d.single x; omega : debit F A P Z x ≤ 1)
  have r := (d.tax a.rev.row.1 a.rev.pay (by omega : hits F y W ≤ 1)).trans
    (by have := d.single y; omega : debit F A P Z y ≤ 1)
  have tx : hits F x R ≤ 4 := by
    by_contra! m
    rw [show hits F x R = 5 by omega,show 8 - F.degree x = 0 by omega] at l
    omega
  by_cases k : hits F y R = 4
  · rw [k,show 8 - F.degree y = 0 by omega] at r; omega
  rw [show hits F y R = 5 by omega,show 8 - F.degree y = 0 by omega] at r
  omega

lemma Five.distinct (d : Five F H A R g v P Z W n) (hard : H.card = 2 ∨ 4 ≤ n)
    (a : Duo F R v P p x y) (b : Duo F R v P q x z)
    (c : Duo F R v P r y i) (pq : p ≠ q) (pr : p ≠ r) (yz : y ≠ z) (ix : i ≠ x) :
    False := by
  obtain ⟨e,l,_,_⟩ := d.common a b yz
  have t := (d.pairs c).small (d.sideW a) a.ne ix.symm
  have := d.atLeast
  have sz : n = 3 := by omega
  have hc : H.card = 2 := by omega
  obtain ⟨xy,xi⟩ := (d.pairs c).tight (d.sideW a) a.ne ix.symm (by omega)
  have no := common_free d.tf xy.symm e
  have ne := common_free d.tf xy xi
  have u := d.hurt hc sz b a pq.symm yz.symm no
  have w := d.hurt hc sz c a.rev pr.symm ix ne
  have zi : z ≠ i := fun f => no (f.symm ▸ xi)
  have dis : Disjoint ({x,z} : Finset (Fin 23)) {y,i} := by
    rw [Finset.disjoint_left]
    simp only [mem_insert,mem_singleton]
    rintro j (rfl|rfl) h
    · exact h.elim a.ne ix.symm
    exact h.elim yz.symm zi
  have s : ({x,z} : Finset (Fin 23)) ∪ {y,i} ⊆ R :=
    union_subset (insert_subset a.row.1 (singleton_subset_iff.mpr b.rev.row.1))
      (insert_subset a.rev.row.1 (singleton_subset_iff.mpr c.rev.row.1))
  have p := loss_le F s
  rw [loss,sum_union dis] at p
  change loss F {x,z} + loss F {y,i} ≤ loss F R at p
  have := d.tight
  omega

lemma Five.repeatPair (d : Five F H A R g v P Z W n) (hard : H.card = 2 ∨ 4 ≤ n) :
    ∃ p q r x y, Duo F R v P p x y ∧ Duo F R v P q x y ∧ r ∈ P ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  obtain ⟨p,q,r,x,y,z,a,b,h,pq,pr,qr⟩ := d.choose
  by_cases yz : y = z
  · subst z; exact ⟨p,q,r,x,y,a,b,h,pq,pr,qr⟩
  have e := (d.common a b yz).1
  obtain ⟨i,j,c⟩ := d.duo h
  have sr : (omitSet F R v r).card = 2 := by rw [c.eq,card_pair c.ne]
  have v' : y ∈ omitSet F R v r ∨ z ∈ omitSet F R v r := by
    simpa only [c.eq,mem_insert,mem_singleton,or_assoc] using d.covered c (d.sideW a.rev) (d.sideW b.rev) e
  rcases v' with f|f
  · obtain ⟨l,u⟩ := promotePair h sr f
    by_cases lx : l = x
    · subst l; exact ⟨p,r,q,x,y,a,u.rev,b.col,pr,pq,qr.symm⟩
    exact (d.distinct hard a b u pq pr yz lx).elim
  obtain ⟨l,u⟩ := promotePair h sr f
  by_cases lx : l = x
  · subst l; exact ⟨q,r,p,x,z,b,u.rev,a.col,qr,pq.symm,pr.symm⟩
  exact (d.distinct hard b a u pq.symm qr (Ne.symm yz) lx).elim

lemma Five.repeatBound (d : Five F H A R g v P Z W n)
    (a : Duo F R v P p x y) (b : Duo F R v P q x y) (pq : p ≠ q) :
    n + 2 + 2 * H.card ≤ hits F x R + hits F y R := by
  obtain ⟨r,hr,rp,rq⟩ := thirdOf d.count.ge p q
  have t := d.budget a b.col hr pq.symm rp rq
  rw [a.same b] at t
  have := d.shape
  omega

lemma Five.ruleThree (d : Five F H A R g v P Z W n) (sz : n = 3)
    (a : Duo F R v P p x y) (b : Duo F R v P q x y) (pq : p ≠ q)
    (tx : 4 ≤ hits F x R) :
    2 ≤ hits F x W := by
  by_contra! h
  have t := d.fiveMax a.row.1
  have δ : 8 - F.degree x ≤ 1 := (lost_at F a.row.1).trans d.tight.2
  have e := d.tax a.row.1 (a.twice b pq) (by omega : hits F x W ≤ 1)
  have := d.single x
  have u : (5+2-(hits F x R+1)) * (hits F x R-(1+2)) ≤ debit F A P Z x :=
    (Nat.mul_le_mul_right _ (by omega : 5+2-(hits F x R+1) ≤ _)).trans e
  by_cases r : hits F x R = 4
  · rw [r] at u; omega
  rw [show hits F x R = 5 by omega] at u
  omega

lemma Five.failThree (d : Five F H A R g v P Z W n) (hc : H.card = 2) (sz : n = 3)
    (a : Duo F R v P p x y) (b : Duo F R v P q x y)
    (hr : r ∈ P) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (tx : hits F x R = 5) : False := by
  have m := d.repeatBound a b pq
  have u := d.ruleThree sz a b pq (by omega)
  have w := d.ruleThree sz a.rev b.rev pq (by omega)
  have t := (d.pairs a).total d.ns.2
  have xy : F.Adj x y := by
    by_contra nxy
    rw [if_neg nxy] at t
    omega
  rw [if_pos xy] at t
  have k := d.tax a.row.1 (a.twice b pq) (by omega : hits F x W ≤ 2)
  rw [tx] at k
  have := d.single x
  have δ : 8 - F.degree x = 1 := by
    have := lost_at F a.row.1
    have := d.tight
    omega
  have nx : ¬ x ∈ omitSet F R v r := by
    intro h
    obtain ⟨i,j,c⟩ := d.duo hr
    obtain ⟨l,cl⟩ := promotePair hr (by rw [c.eq,card_pair c.ne]) h
    have big : 3 ≤ (missed F P x).card := by
      have sub : ({p,q,r} : Finset (Fin 23)) ⊆ missed F P x :=
        insert_subset a.miss (insert_subset b.miss (singleton_subset_iff.mpr cl.miss))
      have e := card_le_card sub
      rwa [card_insert_of_notMem (by simp [pq,pr] : p ∉ ({q,r} : Finset (Fin 23))),
        card_pair qr] at e
    have c := d.tax a.row.1 big (by omega : hits F x W ≤ 2)
    rw [tx,δ] at c
    omega
  obtain ⟨i,j,c⟩ := d.duo hr
  have cut : x ∈ omitSet F R v r ∨ y ∈ omitSet F R v r := by
    simpa only [c.eq,mem_insert,mem_singleton,or_assoc] using d.covered c (d.sideW a) (d.sideW a.rev) xy
  obtain ⟨z,f⟩ := promotePair hr (by rw [c.eq,card_pair c.ne]) (cut.resolve_left nx)
  have zx : z ≠ x := fun e => nx (e ▸ f.rev.inSet)
  have no := common_free d.tf xy (d.common a.rev f zx.symm).1
  have h := d.hurt hc sz f a.rev pr.symm zx no
  have s : ({x,y,z} : Finset (Fin 23)) ⊆ R :=
    insert_subset a.row.1 (insert_subset a.rev.row.1 (singleton_subset_iff.mpr f.rev.row.1))
  have g' := loss_le F s
  rw [loss,sum_insert (by simp [a.ne,zx.symm] : x ∉ ({y,z} : Finset (Fin 23)))] at g'
  unfold loss at h
  have := d.tight
  omega

lemma Five.three (d : Five F H A R g v P Z W n) (hc : H.card = 2) : 4 ≤ n := by
  by_contra! h
  have e := d.atLeast
  obtain ⟨p,q,r,x,y,a,b,hr,pq,pr,qr⟩ := d.repeatPair (Or.inl hc)
  have m := d.repeatBound a b pq
  by_cases t : hits F x R = 5
  · exact d.failThree hc (by omega) a b hr pq pr qr t
  have := d.fiveMax a.row.1
  have := d.fiveMax a.rev.row.1
  exact d.failThree hc (by omega) a.rev b.rev hr pq pr qr (by omega)

lemma Five.stuck (d : Five F H A R g v P Z W n) (big : 6 ≤ n + H.card)
    (a : Duo F R v P p x y) (b : Duo F R v P q x y) (c : Duo F R v P r x z)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : False := by
  have t := d.budget a b.col c.col pq.symm pr.symm qr.symm
  rw [a.same b] at t
  have h := c.inter a
  have e := a.inter c
  have u := d.fiveMax a.row.1
  have w := d.fiveMax a.rev.row.1
  have s := d.shape
  have gg : g = 5 := by omega
  have hc : n + H.card = 6 := by omega
  have tx : hits F x R = 5 := by omega
  have ty : hits F y R = 5 := by omega
  have δ : loss F (traceOn F p R) = 0 := by omega
  have yz : y ≠ z := by
    intro l; subst z; rw [a.same c] at t; omega
  have xy := d.conflict a tx ty gg
  obtain ⟨f,_,i,j⟩ := d.common a c yz
  have nz := common_free d.tf xy.symm f
  rw [if_pos xy] at i
  rw [if_neg nz] at j
  have o := d.budget c a.col b.col pr qr pq.symm
  have := c.inter b
  have tz : 4 ≤ hits F z R := by omega
  have zp : z ∈ traceOn F p R := by
    have zw := d.sideW c.rev
    rw [d.other,d.zone] at zw
    by_contra fail
    have nz' : z ∈ omitSet F R v p := mem_sdiff.mpr ⟨zw,fail⟩
    rw [a.eq,mem_insert,mem_singleton] at nz'
    exact nz'.elim c.ne.symm yz.symm
  have zz : 8 - F.degree z = 0 := by have := lost_at F zp; omega
  have k := d.tax c.rev.row.1 c.rev.pay (by omega : hits F z W ≤ 1)
  have dz : 2 ≤ debit F A P Z z := by
    rw [zz] at k
    have := d.fiveMax c.rev.row.1
    by_cases j' : hits F z R = 4
    · rw [j'] at k; omega
    rw [show hits F z R = 5 by omega] at k
    omega
  have dy := d.tax a.rev.row.1 (a.rev.twice b.rev pq) (by omega : hits F y W ≤ 2)
  rw [ty] at dy
  have := d.double f
  have := d.tight
  have := lost_at F a.rev.row.1
  omega

lemma Five.separated (d : Five F H A R g v P Z W n) (big : 6 ≤ n + H.card)
    (a : Duo F R v P p x y) (b : Duo F R v P q x y) (c : Duo F R v P r i j)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (xi : x ≠ i) (xj : x ≠ j)
    (yi : y ≠ i) (yj : y ≠ j) : False := by
  have u := d.pairs a
  have w := d.pairs c
  have v1 := d.ns.2
  obtain ⟨xy,l⟩ := u.apart w xi xj yi yj v1
  have s := d.shape
  have hc : H.card = 2 := by omega
  have sz : n = 4 := by omega
  have t := d.repeatBound a b pq
  have := d.fiveMax a.row.1
  have := d.fiveMax a.rev.row.1
  have tx : hits F x R = 5 := by omega
  have ty : hits F y R = 5 := by omega
  have gg : g = 6 := by
    by_contra! h
    exact xy (d.conflict a tx ty (by omega))
  have m := d.budget c a.col b.col pr qr pq.symm
  have near := w.small u.right yi yj
  have e := u.total v1
  have reach := w.tight u.left xi xj (by omega)
  have δ := d.tight
  have hold (z z' : Fin 23) (f : Duo F R v P r z z') (xz : x ≠ z) (yz : y ≠ z)
      (z5 : hits F z R = 5) (adj : F.Adj x z) : False := by
    have k := d.tax a.row.1 (a.twice b pq) (w.small u.left xi xj)
    have h := d.tax f.row.1 f.pay (u.small (d.sideW f) xz.symm yz.symm)
    have := lost_at F a.row.1
    have := lost_at F f.row.1
    rw [tx,show 8 - F.degree x = 0 by omega] at k
    rw [z5,show 8 - F.degree z = 0 by omega] at h
    have := d.double adj
    omega
  by_cases i5 : hits F i R = 5
  · exact hold i j c xi yi i5 reach.1
  have := d.fiveMax c.row.1
  have := d.fiveMax c.rev.row.1
  exact hold j i c.rev xj yj (by omega) reach.2

lemma Five.limited (d : Five F H A R g v P Z W n) : n + H.card ≤ 5 := by
  by_contra! h
  have big : 6 ≤ n + H.card := h
  have := d.shape
  obtain ⟨p,q,r,x,y,a,b,h,pq,pr,qr⟩ := d.repeatPair (Or.inr (by omega))
  obtain ⟨i,j,c⟩ := d.duo h
  by_cases f : x = i
  · subst i; exact d.stuck big a b c pq pr qr
  by_cases l : x = j
  · subst j; exact d.stuck big a b c.rev pq pr qr
  by_cases k : y = i
  · subst i; exact d.stuck big a.rev b.rev c pq pr qr
  by_cases t : y = j
  · subst j; exact d.stuck big a.rev b.rev c.rev pq pr qr
  exact d.separated big a b c pq pr qr f l k t

lemma Five.unity (d : Five F H A R g v P Z W n) : H.card = 1 := by
  have := d.limited
  have := d.shape
  by_contra! h
  have := d.three (by omega)
  omega

abbrev levels (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (R : Finset (Fin 23))
    (k : ℕ) := R.filter fun i => hits F i R = k

lemma within (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (R : Finset (Fin 23)) (k : ℕ) : levels F R k ⊆ R := filter_subset _ _

lemma to_level : i ∈ levels F R k ↔ i ∈ R ∧ hits F i R = k := mem_filter

lemma Sheet.peakBound (d : Sheet F H A R g) (p : Fin 23) :
    2 * hits F p (levels F R 5) ≤ g := by
  let T := traceOn F p (levels F R 5)
  have f : indep F T := trace_ind d.tf _ _
  have s := d.excess (inter_subset_right.trans (within F R 5)) f
  have e : surplus F R T = T.card * 1 := by
    refine trace_sum ?_
    intro x hx
    rw [(to_level.mp (mem_trace.mp hx).2).2]
  rw [e,mul_one] at s
  exact s

lemma Light.many (d : Light F H A R g) :
    40 + 2*g ≤ 4 * R.card + (levels F R 5).card := by
  have b : mass F R R ≤ ∑ i ∈ R,
      (4 + if hits F i R = 5 then 1 else 0) := by
    refine sum_le_sum fun i hi => ?_
    have := d.fiveMax hi
    split <;> omega
  rw [d.rowSum,sum_add_distrib,sum_top,sum_const,smul_eq_mul,mul_comm R.card] at b
  exact b

lemma Light.make (d : Light F H A R g) (hi : i ∈ R) (tv : hits F i R = 5)
    (a : F.degree i = 8) (b : ∀ p ∈ traceOn F i A, F.degree p = 7) :
    Five F H A R g i (traceOn F i A) (traceOn F i R) (R \ traceOn F i R)
      (leftOver F R g (traceOn F i R)) := by
  have := d.row hi
  exact ⟨d,hi,tv,rfl,rfl,rfl,by change hits F i A = 3; omega,b,rfl⟩

lemma Light.unity (d : Light F H A R g) : H.card = 1 := by
  by_contra! h
  have hc : H.card = 2 := by have := d.shape; omega
  let I := levels F R 5
  have low : 40 + 2*g ≤ 4*R.card + I.card := d.many
  have bound : (∑ i ∈ I, ∑ p ∈ traceOn F i A, (7 - F.degree p)) ≤
      3 * ∑ p ∈ A, (7 - F.degree p) := by
    rw [adj_weight F I A (fun p => 7 - F.degree p),mul_sum]
    refine sum_le_sum fun p _ => Nat.mul_le_mul_right _ ?_
    have e : 2 * hits F p I ≤ g := d.peakBound p
    have := d.five
    omega
  have need : I.card ≤ loss F I + ∑ i ∈ I, ∑ p ∈ traceOn F i A, (7 - F.degree p) := by
    unfold loss
    rw [← sum_add_distrib,← mul_one I.card]
    apply floor_sum
    intro i hi
    obtain ⟨r,t⟩ := to_level.mp hi
    by_contra! e
    have good (p) (hp : p ∈ traceOn F i A) : F.degree p = 7 := by
      have := term_le_sum (f := fun z => 7 - F.degree z) hp
      have := d.dim p (mem_trace.mp hp).2
      omega
    have := d.toSheet.low r
    exact h (d.make r t (by omega) good).unity
  have small : loss F I ≤ loss F R := loss_le F (within F R 5)
  have := d.height
  have := d.tight
  have := d.one
  have := d.five
  omega

lemma Light.peak (d : Light F H A R g) (hi : i ∈ levels F R 5) :
    Five F H A R g i (traceOn F i A) (traceOn F i R) (R \ traceOn F i R)
      (leftOver F R g (traceOn F i R)) := by
  obtain ⟨r,t⟩ := to_level.mp hi
  have gg : g = 5 := by have := d.unity; have := d.shape; omega
  exact d.make r t ((d.rowMin r).2 (Or.inr d.unity))
    fun _ h => (d.colMin (mem_trace.mp h).2).2 gg

lemma Light.value (d : Light F H A R g) : g = 5 := by
  have := d.unity
  have := d.shape
  omega

lemma Light.height13 (d : Light F H A R g) : R.card = 13 := by
  have := d.unity
  have := d.height
  omega

lemma Light.crest (d : Light F H A R g) (hi : i ∈ levels F R 5) :
    21 ≤ mass F (traceOn F i R) R := by
  have e := (d.peak hi).limited
  have := (d.neigh i).1
  have := d.unity
  have := d.value
  omega

lemma Light.minThree (d : Light F H A R g) (hi : i ∈ R) : 3 ≤ hits F i R := by
  by_contra! h
  obtain ⟨j,hj,b⟩ := hit_edge F (d.lower i hi).2
  have e := (F.mem_neighborFinset i j).mp b
  have := d.separate hi hj e d.unity
  have := d.fiveMax hj
  have u : hits F j R = 5 := by omega
  have p := d.crest (to_level.mpr ⟨hj,u⟩)
  let Z := traceOn F j R
  have iz : i ∈ Z := mem_trace.mpr ⟨e.symm,hi⟩
  have z : Z.card = 5 := u
  have s : Z \ {i} ⊆ R := sdiff_subset.trans (inter_subset_right : Z ⊆ R)
  have f : indep F (Z \ {i}) := free_part (trace_ind d.tf j R) sdiff_subset
  have cap := d.weight s f
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr iz),z,card_singleton,d.value] at cap
  have m := msplit (H := Z) F R (singleton_subset_iff.mpr iz)
  rw [show mass F {i} R = hits F i R from sum_singleton _ _] at m
  change 21 ≤ mass F Z R at p
  omega

lemma Light.weigh (d : Light F H A R g) (s : S ⊆ R) :
    mass F S R + (S ∩ levels F R 3).card =
      4*S.card + (S ∩ levels F R 5).card := by
  have c (k : ℕ) : S ∩ levels F R k = S.filter fun i => hits F i R = k := by
    ext x
    simp only [mem_inter,mem_filter]
    exact and_congr_right (fun h => and_iff_right (s h))
  unfold mass
  rw [c,c,←sum_top,←sum_top,mul_comm 4,← smul_eq_mul,← sum_const,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have := d.minThree (s hx)
  have := d.fiveMax (s hx)
  split <;> split <;> omega

lemma Light.totals (d : Light F H A R g) :
    (levels F R 3).card = (levels F R 5).card + 2 := by
  have a := d.weigh (Subset.refl R)
  rw [inter_eq_right.mpr (within _ _ _),inter_eq_right.mpr (within _ _ _),
    d.rowSum,d.value,d.height13] at a
  omega

lemma Light.friends (d : Light F H A R g) (hi : i ∈ levels F R 5) :
    1 + hits F i (levels F R 3) ≤ hits F i (levels F R 5) ∧
    hits F i (levels F R 5) ≤ 2 := by
  have a := d.weigh (S := traceOn F i R) inter_subset_right
  rw [eval_hit (within _ _ _),eval_hit (within _ _ _),
    show (traceOn F i R).card = 5 from (to_level.mp hi).2] at a
  have := d.crest hi
  have := d.peakBound i
  have := d.value
  omega

lemma Light.peaks (d : Light F H A R g)
    (u : X = levels F R 5) (w : Y = levels F R 3) :
    X.card + mass F X Y ≤ mass F X X ∧ mass F X X ≤ 2*X.card := by
  subst X
  subst Y
  constructor
  · have a := sum_le_sum (s := levels F R 5) fun i hi => (d.friends hi).1
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at a
    exact a
  rw [mul_comm]
  exact cap_sum fun i hi => (d.friends hi).2

lemma Light.peakTotal (d : Light F H A R g)
    (u : X = levels F R 5) (w : Y = levels F R 3) :
    8*X.card + 6 ≤ mass F X X + 2*mass F X Y + 4*(11-2*X.card) := by
  have sx : X ⊆ R := u ▸ within F R 5
  have sy : Y ⊆ R := w ▸ within F R 3
  have a : ∀ i ∈ X, hits F i R = 5 := fun _ h => (to_level.mp (u ▸ h)).2
  have b : ∀ i ∈ Y, hits F i R = 3 := fun _ h => (to_level.mp (w ▸ h)).2
  have yi : indep F Y := by
    intro i hi j hj e
    have := d.separate (sy hi) (sy hj) e d.unity
    rw [b i hi,b j hj] at this
    omega
  have s := union_subset sx sy
  have e : Disjoint X Y := Finset.disjoint_left.mpr fun i hi hj => by
    have := a i hi; have := b i hj; omega
  have out : mass F (R \ (X ∪ Y)) (X ∪ Y) ≤ (R \ (X ∪ Y)).card * 4 := by
    apply cap_sum
    intro i hi
    obtain ⟨hi,no⟩ := mem_sdiff.mp hi
    have q : hits F i R ≠ 5 := fun t => no (mem_union_left Y (u.symm ▸ to_level.mpr ⟨hi,t⟩))
    have := d.fiveMax hi
    exact (hit_mono F s).trans (by omega)
  rw [card_sdiff_of_subset s,card_union_of_disjoint e,d.height13] at out
  have g' := msplit' F (X ∪ Y) s
  rw [sym_mass F (X ∪ Y) (R \ (X ∪ Y)),edge_split F e,mass_join F e,exact_mass a,
    exact_mass b,mass_zero F yi] at g'
  have r : Y.card = X.card + 2 := by rw [u,w]; exact d.totals
  have := card_le_card s
  rw [card_union_of_disjoint e,d.height13] at this
  omega

lemma hits_less (hi : i ∈ S) : hits F i S < S.card := by
  by_contra! h
  have e := full_hits.mp (le_antisymm (hits_le F i S) h)
  exact (e i hi).ne rfl

lemma Light.fewPeaks (d : Light F H A R g) :
    (levels F R 5).card = 0 ∨ (levels F R 5).card = 2 := by
  let X := levels F R 5
  let Y := levels F R 3
  obtain ⟨a,b⟩ := d.peaks (X := X) (Y := Y) rfl rfl
  have c := d.peakTotal (X := X) (Y := Y) rfl rfl
  have m : X.card + Y.card ≤ 13 := by
    have e : Disjoint X Y := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have u : hits F i R = 5 := (to_level.mp hi).2
      have w : hits F i R = 3 := (to_level.mp hj).2
      omega
    rw [← card_union_of_disjoint e,← d.height13]
    exact card_le_card (union_subset (within _ _ _) (within _ _ _))
  have s : Y.card = X.card + 2 := d.totals
  change X.card = 0 ∨ X.card = 2
  by_cases z : X.card = 0
  · exact Or.inl z
  right
  obtain ⟨i,hi,j,hj,e⟩ := edge_exists (by omega : 0 < mass F X X)
  have := one_lt_card.mpr ⟨i,hi,j,hj,e.ne⟩
  by_contra! fail
  have r : X.card = 3 := by omega
  have w (x) (hx : x ∈ X) : hits F x X = 2 := by
    exact eq_at_bound (S := X) (f := fun y => hits F y X)
      (fun y hy => (d.friends hy).2) (by change X.card * 2 ≤ mass F X X; omega) hx
  have k := disjoint_hits d.tf e X
  rw [w _ hi,w _ hj] at k
  omega

lemma Light.alone (d : Light F H A R g) (hi : i ∈ levels F R 5)
    (hj : j ∈ levels F R 5) (ne : j ≠ i) : F.Adj i j := by
  have size := d.fewPeaks
  have := one_lt_card.mpr ⟨j,hj,i,hi,ne⟩
  have a := (d.friends hi).1
  obtain ⟨z,hz,h⟩ := hit_edge F (by omega : 0 < hits F i (levels F R 5))
  have iz := (F.mem_neighborFinset i z).mp h
  have e : ({i,z} : Finset (Fin 23)) = levels F R 5 := by
    refine eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hz)) ?_
    rw [card_pair iz.ne]; omega
  rw [← e,mem_insert,mem_singleton] at hj
  exact (hj.resolve_left ne) ▸ iz

lemma Light.highOverlap (d : Light F H A R g) (hi : i ∈ levels F R 5) {p : Fin 23}
    (fp : F.Adj p i) (hp : p ∈ A)
    (s : mass F (traceOn F p R) R = 21) : levels F R 3 ⊆ traceOn F p R := by
  let X := levels F R 5
  let U := traceOn F p R
  have u : U ⊆ R := inter_subset_right
  have f : U.card = 6 := d.sixWide d.unity hp
  have a : (U ∩ X).card = 1 := by
    have b : i ∈ U := mem_trace.mpr ⟨fp,(to_level.mp hi).1⟩
    refine card_eq_one.mpr ⟨i,eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨b,hi⟩,?_⟩⟩
    intro x hx
    by_contra ne
    exact trace_ind d.tf p R _ b _ (mem_inter.mp hx).1 (d.alone hi (mem_inter.mp hx).2 ne)
  have w := d.weigh u
  change mass F U R = 21 at s
  change (U ∩ levels F R 5).card = 1 at a
  have t := d.fewPeaks
  have := d.totals
  have k := eq_of_subset_of_card_le (inter_subset_right : U ∩ levels F R 3 ⊆ levels F R 3) (by omega)
  exact inter_eq_right.mp k

lemma Light.crestSize (d : Light F H A R g) (hi : i ∈ levels F R 5) :
    leftOver F R g (traceOn F i R) = 4 := by
  have z : (traceOn F i R).card = 5 := (to_level.mp hi).2
  have w := d.weigh (S := traceOn F i R) inter_subset_right
  rw [eval_hit (within _ _ 5),z] at w
  have t := hits_less (F := F) hi
  have := d.fewPeaks
  have := d.crest hi
  have := (d.neigh i).1
  have := d.value
  omega

lemma triple_sum_le {k' : Fin 23} {L : Finset (Fin 23)} {f : Fin 23 → ℕ}
    (hi : i ∈ L) (hj : j ∈ L) (hk : k' ∈ L) (ij : i ≠ j) (ik : i ≠ k') (jk : j ≠ k') :
    f i + f j + f k' ≤ ∑ t ∈ L, f t := by
  have a : ({i,j,k'} : Finset (Fin 23)) ⊆ L :=
    insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
  have b := sum_sub_le (f := f) a
  simpa only [sum_insert (by simp [ij,ik] : i ∉ ({j,k'} : Finset (Fin 23))),
    sum_insert (by simp [jk] : j ∉ ({k'} : Finset (Fin 23))),sum_singleton,add_assoc] using b

lemma Light.fourOnly (d : Light F H A R g) (hi : i ∈ levels F R 5)
    (hx : x ∈ omitSet F R i p) (e : F.Adj p i) : hits F x R ≤ 4 := by
  have r := (omit_row hx).1
  have t := d.fiveMax r
  by_contra! h
  exact (omit_row hx).2.1 (d.alone hi (to_level.mpr ⟨r,by omega⟩) (omittedAway hx e))

lemma Light.keyPeak (d : Light F H A R g) (hi : i ∈ levels F R 5) :
    ∃ p ∈ A, F.Adj p i ∧ levels F R 3 ⊆ traceOn F p R ∧
      ∀ w ∈ A, ¬ F.Adj w i → hits F w (traceOn F p R) ≤ 3 := by
  have b := d.peak hi
  have n := d.crestSize hi
  obtain ⟨p,q,r,x,y,c,u,hr,pq,pr,qr⟩ := b.repeatPair (Or.inr n.ge)
  obtain ⟨a,hp⟩ := b.cols c.col
  obtain ⟨f,hq⟩ := b.cols u.col
  obtain ⟨h,ra⟩ := b.cols hr
  have t := d.fourOnly hi c.inSet a
  have t' := d.fourOnly hi c.rev.inSet a
  have m := b.repeatBound c u pq
  have l := b.fullCharge c
  have g5 := d.value
  have hc := d.unity
  have height : mass F (traceOn F p R) R = 21 := by omega
  refine ⟨p,hp,a,d.highOverlap hi a hp height,?_⟩
  intro w hw wi
  have wp : w ≠ p := fun e => wi (e.symm ▸ a)
  have wq : w ≠ q := fun e => wi (e.symm ▸ f)
  have wr : w ≠ r := fun e => wi (e.symm ▸ h)
  have z := d.cost hp (b.regular p c.col)
  have o := triple_sum_le (f := penalty F H.card R (traceOn F p R))
    (mem_erase.mpr ⟨pq.symm,hq⟩ : q ∈ A.erase p)
    (mem_erase.mpr ⟨pr.symm,ra⟩) (mem_erase.mpr ⟨wp,hw⟩) qr wq.symm wr.symm
  rw [d.fine a f hp hq (b.regular p c.col) (b.regular q u.col),
    d.fine a h hp ra (b.regular p c.col) (b.regular r hr),c.same u,b.tv] at o
  have x' := (d.neigh p).1
  have e : penalty F H.card R (traceOn F p R) w = 0 := by omega
  unfold penalty at e
  have := d.sixWide hc hw
  omega

lemma Light.noPeak (d : Light F H A R g) : (levels F R 5).card = 0 := by
  rcases d.fewPeaks with z|s
  · exact z
  obtain ⟨i,j,ne,e⟩ := card_eq_two.mp s
  have hi : i ∈ levels F R 5 := by simp [e]
  have hj : j ∈ levels F R 5 := by simp [e]
  obtain ⟨p,_,_,a,b⟩ := d.keyPeak hi
  obtain ⟨q,hq,f,c,_⟩ := d.keyPeak hj
  have k := b q hq (fun adj => common_free d.tf adj f (d.alone hi hj ne.symm))
  have m : (levels F R 3).card ≤ hits F q (traceOn F p R) :=
    card_le_card (subset_inter (c.trans inter_subset_left) a)
  rw [d.totals,s] at m
  omega

lemma Light.flat (d : Light F H A R g) (hi : i ∈ R) :
    hits F i R ≤ 4 := by
  have e := d.fiveMax hi
  by_contra! h
  have r := to_level.mpr (And.intro hi (by omega : hits F i R = 5))
  rw [card_eq_zero.mp d.noPeak] at r
  exact notMem_empty _ r

lemma Light.sumCost (d : Light F H A R g) (hp : p ∈ A) :
    (∑ z ∈ A.erase p, penalty F H.card R (traceOn F p R) z) ≤
      2 * hits F p (levels F R 3) := by
  have c := d.cost hp ((d.colMin hp).2 d.value)
  have w := d.weigh (S := traceOn F p R) inter_subset_right
  have h : (traceOn F p R).card = 6 := d.sixWide d.unity hp
  rw [eval_hit (within _ _ 3),h,card_eq_zero.mp d.noPeak,inter_empty,card_empty] at w
  have := d.value
  have := d.unity
  have := (d.neigh p).1
  omega

lemma Light.simple (d : Light F H A R g) (hp : p ∈ A) (hq : q ∈ A)
    (e : traceOn F p R = traceOn F q R) : p = q := by
  by_contra fail
  have a := (term_le_sum (f := penalty F H.card R (traceOn F p R))
    (mem_erase.mpr ⟨Ne.symm fail,hq⟩ : q ∈ A.erase p)).trans (d.sumCost hp)
  have h := hits_le F p (levels F R 3)
  rw [d.totals,d.noPeak] at h
  have z : hits F q (traceOn F q R) = hits F q R := congrArg Finset.card (inter_left_idem _ _)
  rw [penalty,e,z,d.sixWide d.unity hq,d.unity] at a
  omega

lemma Light.chosen (d : Light F H A R g) : ∃ p ∈ A, hits F p (levels F R 3) ≤ 1 := by
  have w : mass F A (levels F R 3) ≤ (levels F R 3).card * 5 := by
    rw [sym_mass]
    apply cap_sum
    intro i hi
    obtain ⟨r,t⟩ := to_level.mp hi
    have := d.normal d.unity r
    omega
  by_contra! h
  have l : A.card * 2 ≤ mass F A (levels F R 3) := floor_sum h
  rw [d.totals,d.noPeak] at w
  rw [d.width] at l
  omega

lemma Light.shortcuts (d : Light F H A R g) (hp : p ∈ A)
    (hi : i ∈ traceOn F p R) (t : hits F i R = 4) :
    2 ≤ hits F i ((A.erase p).filter fun z => 4 ≤ hits F z (traceOn F p R)) := by
  let I := traceOn F p R
  let L := A.erase p
  let D := L.filter fun z => 4 ≤ hits F z I
  have sub : I ⊆ R := inter_subset_right
  have ti := trace_ind d.tf p R
  have sz : I.card = 6 := d.sixWide d.unity hp
  have cover (z) (hz : z ∈ traceOn F i (L \ D)) :
      z ∈ A ∧ traceOn F z (R \ I) = (R \ I) \ traceOn F i (R \ I) := by
    obtain ⟨a,h⟩ := mem_trace.mp hz
    obtain ⟨u,n⟩ := mem_sdiff.mp h
    have za := (mem_erase.mp u).2
    have few : hits F z I < 4 := Nat.lt_of_not_ge (fun big => n (mem_filter.mpr ⟨u,big⟩))
    have := intersect_add F z sub
    have := d.sixWide d.unity za
    have := d.height13
    exact ⟨za,d.fixedOutside sub ti hi a (by omega)⟩
  have cap : hits F i (L \ D) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,b⟩ := cover x hx
    obtain ⟨c,e⟩ := cover y hy
    exact d.simple a c (d.unique sub ti a c (b.trans e.symm))
  have a := d.normal d.unity (mem_trace.mp hi).2
  have b : hits F i {p} ≤ 1 := (hits_le _ _ _).trans_eq (card_singleton _)
  have u := intersect_add F i (singleton_subset_iff.mpr hp)
  rw [sdiff_singleton_eq_erase] at u
  change _ + hits F i L = _ at u
  have h := intersect_add (S := D) (C := L) F i (filter_subset _ _)
  change 2 ≤ hits F i D
  omega

lemma Light.absurd (d : Light F H A R g) : False := by
  obtain ⟨p,hp,few⟩ := d.chosen
  let I := traceOn F p R
  let D := (A.erase p).filter fun z => 4 ≤ hits F z I
  let J := I \ levels F R 3
  have ji : J ⊆ I := sdiff_subset
  have j : 5 ≤ J.card := by
    have sz : I.card = 6 := d.sixWide d.unity hp
    have e := card_sdiff_add_card_inter I (levels F R 3)
    change J.card + (traceOn F p R ∩ levels F R 3).card = I.card at e
    rw [eval_hit (within F R 3)] at e
    omega
  have need : J.card * 2 ≤ mass F J D := by
    apply floor_sum
    intro i hi
    have r := (mem_trace.mp (ji hi)).2
    have h : hits F i R ≠ 3 := fun t => (mem_sdiff.mp hi).2 (to_level.mpr ⟨r,t⟩)
    have := d.flat r
    have := d.minThree r
    exact d.shortcuts hp (ji hi) (by omega)
  rw [sym_mass] at need
  have upper : mass F D J ≤ 4 * (∑ z ∈ D, penalty F H.card R I z) := by
    rw [mul_sum]
    refine sum_le_sum fun z hz => ?_
    obtain ⟨l,m⟩ := mem_filter.mp hz
    have e := d.sixWide d.unity (mem_erase.mp l).2
    have h := hit_mono (x := z) F ji
    rw [penalty,d.unity,e]
    omega
  have b : (∑ z ∈ D, penalty F H.card R I z) ≤ 2 * hits F p (levels F R 3) :=
    (sum_sub_le (show D ⊆ A.erase p from filter_subset _ _)).trans (d.sumCost hp)
  omega

lemma Nine.full (d : Nine F H A R g) : ∃ p ∈ A, F.degree p = 8 := by
  by_contra! h
  have u (x) (hx : x ∈ A) : F.degree x ≤ 7 := by
    have := d.upper x (mem_compl.mpr (Finset.disjoint_left.mp d.ha.symm hx))
    have := h x hx
    omega
  exact Light.absurd ⟨d,u,(d.long u).1,(d.long u).2⟩

/- A column of degree eight will be called full. We first bound
   the number of distinct full supports through a row. -/
abbrev fullCols (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (A : Finset (Fin 23)) :=
  A.filter fun p => F.degree p = 8

abbrev through (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) (v : Fin 23) := traceOn F v (fullCols F A)

abbrev typesAt (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A R : Finset (Fin 23)) (v : Fin 23) :=
  (through F A v).image fun p => traceOn F p R

lemma full_at : p ∈ through F A v ↔ F.Adj p v ∧ p ∈ A ∧ F.degree p = 8 := by
  rw [through,mem_trace,F.adj_comm,fullCols,mem_filter]

lemma Nine.outSize (d : Nine F H A R g) (hp : p ∈ through F A v) :
    (omitSet F R v p).card + hits F v R = 6 := by
  obtain ⟨e,ha,k⟩ := full_at.mp hp
  have := d.omitSize e
  have := d.col ha
  have := d.height
  omega

lemma Nine.yard (d : Nine F H A R g) (v : Fin 23) :
    20 + g ≤ 4 * hits F v R + g / 2 + leftOver F R g (traceOn F v R) := by
  have a := d.weight (T := traceOn F v R) inter_subset_right (trace_ind d.tf v R)
  have := (d.neigh v).1
  change _ ≤ 4 * (traceOn F v R).card + _ + _
  omega

lemma Sheet.oneGain (d : Sheet F H A R g) (hv : v ∈ R) :
    2 * hits F v R - F.degree v ≤ g := by
  simpa only [sum_singleton] using d.gains _ (singleton_subset_iff.mpr hv) (ind_lone F _)

lemma Sheet.rate (d : Sheet F H A R g) :
    (∑ i ∈ R, hits F i R * (2 * hits F i R - F.degree i)) ≤ R.card * g := by
  rw [← adj_weight F R R (fun i => 2 * hits F i R - F.degree i)]
  exact cap_sum fun i _ => d.gains _ inter_subset_right (trace_ind d.tf i R)

lemma Nine.fullYard (d : Nine F H A R g) (hi : i ∈ R) (t : hits F i R ≤ 5) :
    1 ≤ leftOver F R g (traceOn F i R) := by
  have := d.yard i
  have := d.oneGain hi
  have := d.low hi
  omega

lemma Nine.fewThrough (d : Nine F H A R g) (hi : i ∈ R) (t : 4 ≤ hits F i R) :
    (typesAt F A R i).card ≤ 2 := by
  have aux (p q : Fin 23) (hp : p ∈ through F A i) (hq : q ∈ through F A i)
      (e : omitSet F R i p = omitSet F R i q) :
      traceOn F p R = traceOn F q R :=
    d.coincide (full_at.mp hp).1 (full_at.mp hq).1 e
  by_contra! h
  obtain ⟨B,hB,C,hC,bc⟩ := one_lt_card.mp (show 1 < (typesAt F A R i).card by omega)
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hB
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hC
  have lo : hits F i R ≤ 5 := by
    by_contra! k
    have := d.outSize hp
    have := d.outSize hq
    exact bc (aux _ _ hp hq ((card_eq_zero.mp (by omega)).trans (card_eq_zero.mp (by omega)).symm))
  let Z := traceOn F i R
  let W := R \ Z
  let n := leftOver F R g Z
  have m : mass F W W = 2 * n := (d.neigh i).2
  have nn : 1 ≤ n := d.fullYard hi lo
  obtain ⟨x,hx,y,hy,xy⟩ := edge_exists (by omega : 0 < mass F W W)
  have cover (w) (_ : w ∈ through F A i) :
      x ∈ omitSet F R i w ∨ y ∈ omitSet F R i w := d.cover hx hy xy w
  have pq : p ≠ q := fun e => bc (e ▸ rfl)
  obtain ⟨L,hL,lp,lq⟩ := thirdOf h (traceOn F p R) (traceOn F q R)
  obtain ⟨r',hr',eq⟩ := mem_image.mp hL
  subst L
  let U := ({p,q,r'} : Finset (Fin 23))
  have sub : U ⊆ through F A i := insert_subset hp (insert_subset hq (singleton_subset_iff.mpr hr'))
  have inj : Set.InjOn (fun a => traceOn F a R) (U : Set (Fin 23)) := by
    intro a ha b hb
    simp only [U,Finset.mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> intro t <;> first | rfl | exact (bc t).elim | exact (lp t).elim | exact (lq t).elim | exact (bc t.symm).elim | exact (lp t.symm).elim | exact (lq t.symm).elim
  have c (w) (hw : w ∈ U) :
      x ∈ omitSet F R i w ∨ y ∈ omitSet F R i w := cover w (sub hw)
  have sized : 3 ≤ U.card := by
    have p' : p ≠ r' := fun e => lp (congrArg (fun w => traceOn F w R) e.symm)
    have q' : q ≠ r' := fun e => lq (congrArg (fun w => traceOn F w R) e.symm)
    rw [show U = {p,q,r'} from rfl,card_insert_of_notMem
      (by simp [pq,p'] : p ∉ ({q,r'} : Finset (Fin 23))),card_pair q']
  obtain ⟨a,ha,b,hb,ab,w,wa,wb⟩ := shareTwo (P := U) (p := p) (q := q) (r := r')
    (by simp [U]) (by simp [U]) (by simp [U]) pq
    (fun e => lp (congrArg (fun w => traceOn F w R) e.symm)) (fun e => lq (congrArg (fun w => traceOn F w R) e.symm)) (omitSet F R i) x y c
  obtain ⟨k,hk,ka,kb⟩ := thirdOf sized a b
  have sa := sub ha
  have sb := sub hb
  have sk := sub hk
  have unequal : omitSet F R i a ≠ omitSet F R i b :=
    fun e => ab (inj ha hb (aux a b sa sb e))
  have ca := d.outSize sa
  have cb := d.outSize sb
  have ck := d.outSize sk
  have l : hits F i R = 4 := by
    by_contra! f
    have x1 := eq_of_subset_of_card_le (singleton_subset_iff.mpr wa)
      (by rw [card_singleton]; omega)
    have x2 := eq_of_subset_of_card_le (singleton_subset_iff.mpr wb)
      (by rw [card_singleton]; omega)
    exact unequal (x1.symm.trans x2)
  obtain ⟨j,A1⟩ := promotePair sa (by omega) wa
  obtain ⟨o,B1⟩ := promotePair sb (by omega) wb
  obtain ⟨ll,rr,u0,C1⟩ := card_eq_two.mp (show (omitSet F R i k).card = 2 by omega)
  have pairA := d.pairs (full_at.mp sa).2.1 (full_at.mp sa).1 A1
  have pairB := d.pairs (full_at.mp sb).2.1 (full_at.mp sb).1 B1
  have ne : j ≠ o := fun e => unequal (A1.eq.trans ((e.symm ▸ B1.eq) : omitSet F R i b = {w,j}).symm)
  obtain ⟨jo,u',_⟩ := pairA.overlap pairB ne m
  change hits F w W + 1 = n at u'
  have k4 : 4 ≤ n := by
    have p' : 20+g ≤ 4 * hits F i R + g / 2 + n := d.yard _
    omega
  have cut := d.cover pairA.right pairB.right jo k
  have wk : w ∈ omitSet F R i k := by
    by_contra z
    have d1 : Duo F R i (through F A i) k ll rr := ⟨sk,u0,C1⟩
    have d2 := d.pairs (full_at.mp sk).2.1 (full_at.mp sk).1 d1
    rw [C1,mem_insert,mem_singleton,not_or] at z
    have xx : hits F w W ≤ 2 := d2.small pairA.left z.1 z.2
    omega
  rcases cut with h|h
  · have s : ({w,j} : Finset (Fin 23)) ⊆ omitSet F R i k :=
      insert_subset wk (singleton_subset_iff.mpr h)
    have e := eq_of_subset_of_card_le s (by rw [card_pair A1.ne]; omega)
    exact ka (inj hk ha (aux _ _ sk sa (e.symm.trans A1.eq.symm)))
  have s : ({w,o} : Finset (Fin 23)) ⊆ omitSet F R i k :=
    insert_subset wk (singleton_subset_iff.mpr h)
  have e := eq_of_subset_of_card_le s (by rw [card_pair B1.ne]; omega)
  exact kb (inj hk hb (aux _ _ sk sb (e.symm.trans B1.eq.symm)))

lemma missingThree (e : ¬ F.Adj x i) (f : ¬ F.Adj x j)
    (hx : x ∈ W) (hi : i ∈ W) (hj : j ∈ W) (xi : x ≠ i) (xj : x ≠ j) (ij : i ≠ j) :
    hits F x W + 3 ≤ W.card := by
  have sub : ({x,i,j} : Finset (Fin 23)) ⊆ W :=
    insert_subset hx (insert_subset hi (singleton_subset_iff.mpr hj))
  have sz : ({x,i,j} : Finset (Fin 23)).card = 3 := by
    rw [card_insert_of_notMem (by simp [xi,xj] : x ∉ ({i,j} : Finset (Fin 23))),card_pair ij]
  have no : hits F x {x,i,j} = 0 := by
    apply (zero_iff _ _ _).mpr
    simp [e,f]
  have a := intersect_add F x sub
  have b := hits_le F x (W \ {x,i,j})
  rw [card_sdiff_of_subset sub,sz] at b
  have c := card_le_card sub
  omega

lemma Nine.overlapMax (d : Nine F H A R g) (hv : v ∈ R) (tv : hits F v R = 4)
    (a : Duo F R v (through F A v) p x y) (b : Duo F R v (through F A v) q x z)
    (ne : y ≠ z) : leftOver F R g (traceOn F v R) + H.card ≤ 8 := by
  obtain ⟨e,hp,_⟩ := full_at.mp a.col
  obtain ⟨f,hq,_⟩ := full_at.mp b.col
  have u := d.pairs hp e a
  have w := d.pairs hq f b
  obtain ⟨yz,t,_⟩ := u.overlap w ne (d.neigh v).2
  have iv : v ∈ R \ traceOn F v R := mem_sdiff.mpr ⟨hv,fun h => (mem_trace.mp h).1.ne rfl⟩
  have g' : ¬ F.Adj x v := fun h => a.row.2.1 h.symm
  have xv := omittedAway a.inSet e
  have h := card_split (inter_subset_right : traceOn F v R ⊆ R)
  have := d.height
  change (R \ traceOn F v R).card + hits F v R = R.card at h
  by_cases xy : F.Adj x y
  · have xz := common_free d.tf xy.symm yz
    have := missingThree g' xz u.left iv w.right xv b.ne (omittedAway b.rev.inSet f).symm
    omega
  have := missingThree g' xy u.left iv u.right xv a.ne (omittedAway a.rev.inSet e).symm
  omega

lemma Nine.holeAlone (d : Nine F H A R g)
    (a : omitSet F R v p = {x}) (b : omitSet F R v q = {y}) (ne : x ≠ y) :
    leftOver F R g (traceOn F v R) ≤ 1 := by
  let W := R \ traceOn F v R
  have hx : x ∈ W := (mem_sdiff.mp (show x ∈ omitSet F R v p by simp [a])).1
  have tr : traceOn F x W ⊆ {y} := by
    intro i hi
    obtain ⟨e,t⟩ := mem_trace.mp hi
    have u := d.cover hx t e q
    rw [b,mem_singleton] at u
    exact u.resolve_left ne
  have f : indep F (W \ {x}) := by
    intro i hi j hj e
    have u := d.cover (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 e p
    rw [a] at u
    exact u.elim (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2
  have h := remove_one F hx
  rw [mass_zero F f] at h
  have t : hits F x W ≤ 1 := (card_le_card tr).trans_eq (card_singleton _)
  have m : mass F W W = 2 * leftOver F R g (traceOn F v R) := (d.neigh v).2
  omega

lemma Nine.oneType (d : Nine F H A R g) (hv : v ∈ R) (tv : 4 ≤ hits F v R)
    (c : hits F v R = 5 → 2 ≤ leftOver F R g (traceOn F v R))
    (k : hits F v R = 4 → 8 < leftOver F R g (traceOn F v R) + H.card) :
    (typesAt F A R v).card ≤ 1 := by
  apply card_le_one.mpr
  intro I hI J hJ
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hI
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hJ
  refine d.coincide (full_at.mp hp).1 (full_at.mp hq).1 ?_
  have l := d.outSize hp
  have r := d.outSize hq
  by_cases m : hits F v R = 5
  · obtain ⟨x,xp⟩ := card_eq_one.mp (show (omitSet F R v p).card = 1 by omega)
    obtain ⟨y,yq⟩ := card_eq_one.mp (show (omitSet F R v q).card = 1 by omega)
    have h := c m
    by_cases ne : x = y
    · rw [xp,yq,ne]
    have := d.holeAlone xp yq ne
    omega
  by_cases j : hits F v R = 4
  · have cmp := k j
    by_cases h : Disjoint (omitSet F R v p) (omitSet F R v q)
    · obtain ⟨x,y,u,z⟩ := card_eq_two.mp (show (omitSet F R v p).card = 2 by omega)
      obtain ⟨i,w,b,e⟩ := card_eq_two.mp (show (omitSet F R v q).card = 2 by omega)
      have a : Duo F R v (through F A v) p x y := ⟨hp,u,z⟩
      have f : Duo F R v (through F A v) q i w := ⟨hq,b,e⟩
      have ne {r s} (hr : r ∈ omitSet F R v p) (hs : s ∈ omitSet F R v q) : r ≠ s :=
        fun e => Finset.disjoint_left.mp h hr (e.symm ▸ hs)
      have q1 := d.pairs (full_at.mp hp).2.1 (full_at.mp hp).1 a
      have q2 := d.pairs (full_at.mp hq).2.1 (full_at.mp hq).1 f
      have := (q1.apart q2 (ne a.inSet f.inSet) (ne a.inSet f.rev.inSet)
        (ne a.rev.inSet f.inSet) (ne a.rev.inSet f.rev.inSet) (d.neigh v).2).2
      have := d.stop
      omega
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
    obtain ⟨y,a⟩ := promotePair hp (by omega) hx
    obtain ⟨z,b⟩ := promotePair hq (by omega) hy
    by_cases f : y = z
    · rw [a.eq,b.eq,f]
    exact (not_lt_of_ge (d.overlapMax hv j a b f) cmp).elim
  rw [card_eq_zero.mp (show (omitSet F R v p).card = 0 by omega),
    card_eq_zero.mp (show (omitSet F R v q).card = 0 by omega)]

/- The three-center case. Write X for the degree-five rows and
   L for the total shortfall of the row degrees below four. -/
abbrev fall (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (R : Finset (Fin 23)) :=
  ∑ i ∈ R, (4 - hits F i R)

structure Three (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H A R : Finset (Fin 23)) (g : ℕ) : Prop extends Nine F H A R g where
  hc : H.card = 3

lemma Sheet.acol (d : Sheet F H A R g) (hp : p ∈ A) : F.degree p ≤ 8 :=
  d.upper p (mem_compl.mpr (Finset.disjoint_left.mp d.ha.symm hp))

lemma Sheet.totalFull (d : Sheet F H A R g) :
    A.card ≤ (fullCols F A).card + loss F A := by
  have b : (A \ fullCols F A).card ≤ loss F A := by
    refine le_trans ?_ (sum_sub_le (show A \ fullCols F A ⊆ A from sdiff_subset))
    rw [← mul_one (A \ fullCols F A).card]
    apply floor_sum
    intro i hi
    obtain ⟨a,n⟩ := mem_sdiff.mp hi
    have := d.acol a
    have : F.degree i ≠ 8 := fun e => n (mem_filter.mpr ⟨a,e⟩)
    omega
  have := card_split (filter_subset (fun p => F.degree p = 8) A)
  unfold fullCols at *
  omega

lemma Three.eleven (d : Three F H A R g) : R.card = 11 := by
  have := d.hc
  have := d.height
  omega

lemma Three.maxFive (d : Three F H A R g) (x : Fin 23) : hits F x R ≤ 5 := by
  have := d.limits x
  have := d.hc
  omega

lemma Three.size (d : Three F H A R g) (hp : p ∈ fullCols F A) : (traceOn F p R).card = 5 := by
  obtain ⟨a,e⟩ := mem_filter.mp hp
  have := d.col a
  have := d.hc
  change hits F p R = 5
  omega

lemma Three.extra_eq (d : Three F H A R g) : surplus F R R = (levels F R 5).card := by
  unfold levels
  rw [← sum_top]
  refine sum_congr rfl fun i _ => ?_
  have := d.maxFive i
  split <;> omega

lemma Three.short (d : Three F H A R g) :
    fall F R + 2*g = (levels F R 5).card + 4 ∧
    5 * (levels F R 5).card ≤ 11 * (g/2) := by
  have k := d.extra
  rw [d.eleven,d.extra_eq] at k
  have t : fall F R + mass F R R = surplus F R R + 4 * R.card := by
    rw [mul_comm 4,← smul_eq_mul,← sum_const]
    unfold mass fall surplus
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    omega
  rw [d.rowSum,d.extra_eq,d.eleven] at t
  exact ⟨by omega,k⟩

lemma Three.high (d : Three F H A R g) (big : 3 ≤ g) (i : Fin 23) (hi : i ∈ R) :
    4 ≤ hits F i R := by
  have := d.restrict d.hc
  have := d.short
  have x : 4 - hits F i R ≤ fall F R := term_le_sum (f := fun z => 4 - hits F z R) hi
  omega

lemma Three.highDeficit (d : Three F H A R g) (big : 3 ≤ g) :
    4 * loss F R + 10 * (levels F R 5).card ≤ 11*g := by
  have a := d.rate
  rw [d.eleven] at a
  refine le_trans ?_ a
  unfold loss levels
  rw [← sum_top,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have := d.high big i hi
  have := d.maxFive i
  have := d.low hi
  by_cases e : hits F i R = 5
  · rw [if_pos e,e]; omega
  rw [if_neg e,show hits F i R = 4 by omega]
  omega

lemma Three.many (d : Three F H A R g) (big : 3 ≤ g) :
    3 ≤ (fullCols F A).card := by
  have := d.highDeficit big
  have := d.restrict d.hc
  have := d.short
  have := d.totalFull
  have := d.width
  have := d.rowLoss
  have := d.colLoss
  have := d.hc
  omega

lemma Three.unique (d : Three F H A R g) (big : 3 ≤ g) (hi : i ∈ R) :
    (typesAt F A R i).card ≤ 1 := by
  have := d.yard i
  have := d.hc
  exact d.oneType hi (d.high big _ hi) (fun _ => by omega) (fun _ => by omega)

lemma Three.disjoint (d : Three F H A R g) (big : 3 ≤ g)
    (hp : p ∈ fullCols F A) (hq : q ∈ fullCols F A)
    (ne : traceOn F p R ≠ traceOn F q R) : Disjoint (traceOn F p R) (traceOn F q R) := by
  by_contra fail
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp fail
  have l : p ∈ through F A i := full_at.mpr ⟨(mem_trace.mp hi).1,mem_filter.mp hp⟩
  have r : q ∈ through F A i := full_at.mpr ⟨(mem_trace.mp hj).1,mem_filter.mp hq⟩
  exact ne (card_le_one.mp (d.unique big (mem_trace.mp hi).2) _ (mem_image_of_mem _ l)
    _ (mem_image_of_mem _ r))

lemma three_distinct {S : Finset (Fin 23)} (sz : 3 ≤ S.card) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨r,hr,rp,rq⟩ := thirdOf sz p q
  exact ⟨p,hp,q,hq,r,hr,pq,rp.symm,rq.symm⟩

lemma Three.noRepeat (d : Three F H A R g) (big : 3 ≤ g)
    (hp : p ∈ fullCols F A) (hq : q ∈ fullCols F A) (hr : r ∈ fullCols F A)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (same : traceOn F p R = traceOn F q R) : False := by
  let I := traceOn F p R
  let J := traceOn F r R
  have si : I ⊆ R := inter_subset_right
  have sj : J ⊆ R := inter_subset_right
  have ai : indep F I := trace_ind d.tf p R
  have aj : indep F J := trace_ind d.tf r R
  have c : I.card = 5 := d.size hp
  have e : J.card = 5 := d.size hr
  have l : I.card * 4 ≤ mass F I R := floor_sum fun i hi => d.high big i (si hi)
  have cp : p ∈ copies F A R I := mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩
  have cq : q ∈ copies F A R I := mem_filter.mpr ⟨(mem_filter.mp hq).1,same.symm⟩
  have dup := one_lt_card.mpr ⟨p,cp,q,cq,pq⟩
  have t := d.pressure si ai
  rw [c,d.hc] at t
  have := d.restrict d.hc
  by_cases a : I = J
  · have cr : r ∈ copies F A R I := mem_filter.mpr ⟨(mem_filter.mp hr).1,a.symm⟩
    have sub : ({p,q,r} : Finset (Fin 23)) ⊆ copies F A R I :=
      insert_subset cp (insert_subset cq (singleton_subset_iff.mpr cr))
    have y := card_le_card sub
    rw [card_insert_of_notMem (by simp [pq,pr] : p ∉ ({q,r} : Finset (Fin 23))),
      card_pair qr] at y
    omega
  have dis : Disjoint I J := d.disjoint big hp hr a
  have h : I ∪ J ⊆ R := union_subset si sj
  have size : (R \ (I ∪ J)).card = 1 := by
    rw [card_sdiff_of_subset h,card_union_of_disjoint dis,d.eleven,c,e]
  have z : mass F (R \ (I ∪ J)) R ≤ (R \ (I ∪ J)).card * 5 :=
    cap_sum fun i _ => d.maxFive i
  have w := msplit F R h
  rw [d.rowSum,mass_join F dis] at w
  have := d.weight sj aj
  omega

lemma Three.small (d : Three F H A R g) : g ≤ 2 := by
  by_contra! h
  obtain ⟨p,hp,q,hq,r,hr,pq,pr,qr⟩ := three_distinct (d.many h)
  have a := d.disjoint h hp hq (d.noRepeat h hp hq hr pq pr qr)
  have b := d.disjoint h hp hr (d.noRepeat h hp hr hq pr pq qr.symm)
  have c := d.disjoint h hq hr (d.noRepeat h hq hr hp qr pq.symm pr.symm)
  have s : traceOn F p R ∪ (traceOn F q R ∪ traceOn F r R) ⊆ R :=
    union_subset inter_subset_right (union_subset inter_subset_right inter_subset_right)
  have l := card_le_card s
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨a,b⟩),card_union_of_disjoint c,
    d.size hp,d.size hq,d.size hr,d.eleven] at l
  omega

/- Each short column pays twice its deficit, and every full column
   pays for the other columns with its support. Every distinct full
   support can leave at most two units unpaid, with any multiplicity. -/
abbrev repeats (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A R : Finset (Fin 23)) (p : Fin 23) :=
  if F.degree p = 8 then (copies F A R (traceOn F p R)).card - 1 else 0

abbrev ticket (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A R : Finset (Fin 23)) (p : Fin 23) := 2 * (8 - F.degree p) + repeats F A R p

lemma Sheet.perType (d : Sheet F H A R g) (v : Fin 23) (T : Finset (Fin 23)) :
    (∑ p ∈ traceOn F v A, if traceOn F p R = T then 2 - ticket F A R p else 0) ≤ 2 := by
  let S := (traceOn F v A).filter fun p => traceOn F p R = T
  have b : S ⊆ copies F A R T := by
    intro p hp
    obtain ⟨e,a⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_trace.mp e).2,a⟩
  have c := card_le_card b
  rw [← sum_filter]
  refine le_trans (cap_sum (u := 3 - S.card) ?_) ?_
  · intro p hp
    obtain ⟨e,t⟩ := mem_filter.mp hp
    have := d.acol (mem_trace.mp e).2
    unfold ticket repeats
    rw [t]
    split <;> omega
  change S.card * (3-S.card) ≤ 2
  by_cases z : 3 ≤ S.card
  · rw [Nat.sub_eq_zero_of_le z,mul_zero]; decide
  by_cases a : S.card = 0
  · rw [a]; decide
  by_cases a' : S.card = 1
  · rw [a']
  rw [show S.card = 2 by omega]

lemma Sheet.tickets (d : Sheet F H A R g) (v : Fin 23) :
    2 * hits F v A ≤ 2 * (typesAt F A R v).card + ∑ p ∈ traceOn F v A, ticket F A R p := by
  let B := typesAt F A R v
  let U := traceOn F v A
  have u : (∑ p ∈ U, (2-ticket F A R p)) ≤ B.card * 2 := by
    have a : (∑ T ∈ B, ∑ p ∈ U, if traceOn F p R = T then 2 - ticket F A R p else 0)
        ≤ B.card * 2 := by
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun T _ => d.perType v T
    rw [sum_comm] at a
    refine le_trans (sum_le_sum ?_) a
    intro p hp
    obtain ⟨e,h⟩ := mem_trace.mp hp
    by_cases t : F.degree p = 8
    · have l : traceOn F p R ∈ B := mem_image_of_mem (fun z => traceOn F z R)
        (full_at.mpr ⟨e.symm,h,t⟩)
      have h' := single_le_sum
        (f := fun T : Finset (Fin 23) => if traceOn F p R = T then 2 - ticket F A R p else 0)
        (fun _ _ => Nat.zero_le _) l
      rw [if_pos rfl] at h'
      exact h'
    have := d.acol h
    have z : 2 - ticket F A R p = 0 := by unfold ticket; omega
    rw [z]
    exact Nat.zero_le _
  have f : U.card * 2 ≤ ∑ p ∈ U, ((2-ticket F A R p) + ticket F A R p) :=
    floor_sum fun p _ => by omega
  rw [sum_add_distrib] at f
  change 2 * U.card ≤ 2 * B.card + ∑ p ∈ U, ticket F A R p
  omega

abbrev highRows (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (R : Finset (Fin 23)) :=
  R.filter fun i => 4 ≤ hits F i R

abbrev special (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (R : Finset (Fin 23)) (g : ℕ) (i : Fin 23) :=
  if g = 2 ∧ hits F i R = 4 ∧ hits F i (levels F R 5) = 0 then 1 else 0

lemma Three.views (d : Three F H A R g) (hi : i ∈ highRows F R) :
    (typesAt F A R i).card + special F R g i ≤ 2 := by
  obtain ⟨r,t⟩ := mem_filter.mp hi
  unfold special
  split
  · rename_i h
    obtain ⟨gg,tv,zero⟩ := h
    have limit : mass F (traceOn F i R) R ≤ (traceOn F i R).card * 4 := by
      apply cap_sum
      intro j hj
      obtain ⟨e,hj⟩ := mem_trace.mp hj
      have m : hits F j R ≠ 5 := fun k =>
        (zero_iff _ _ _).mp zero j (to_level.mpr ⟨hj,k⟩) e
      have := d.maxFive j
      omega
    change _ ≤ hits F i R * 4 at limit
    have := (d.neigh i).1
    have := d.hc
    have := d.oneType r t (by omega) (by omega)
    omega
  exact d.fewThrough r t

lemma Three.unit (d : Three F H A R g) (hp : p ∈ A) :
    hits F p (highRows F R) * ticket F A R p ≤ 4 * ticket F A R p := by
  by_cases h : hits F p (highRows F R) ≤ 4
  · exact Nat.mul_le_mul_right _ h
  have b := d.maxFive p
  have q := d.col hp
  have c := d.hc
  have i : traceOn F p (highRows F R) ⊆ traceOn F p R :=
    inter_subset_inter (Subset.refl _) (filter_subset _ _)
  have w : hits F p (highRows F R) ≤ hits F p R := card_le_card i
  have eq := eq_of_subset_of_card_le i (by change hits F p R ≤ hits F p (highRows F R); omega)
  have a : (traceOn F p R).card = 5 := by change hits F p R = 5; omega
  have m : (traceOn F p R).card * 4 ≤ mass F (traceOn F p R) R := by
    refine floor_sum fun y hy => ?_
    rw [← eq] at hy
    exact (mem_filter.mp (mem_trace.mp hy).2).2
  have z := d.pressure (T := traceOn F p R) inter_subset_right (trace_ind d.tf p R)
  rw [d.hc,a] at z
  have := d.small
  have t : ticket F A R p = 0 := by
    unfold ticket repeats
    split <;> omega
  rw [t,mul_zero,mul_zero]

lemma Three.countTotal (d : Three F H A R g) :
    mass F (highRows F R) A + (∑ i ∈ R, special F R g i) ≤
      2 * (highRows F R).card + 4 * loss F A + 2 * ∑ p ∈ A, repeats F A R p := by
  let B := highRows F R
  have bonus : (∑ i ∈ R, special F R g i) = ∑ i ∈ B, special F R g i := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi h
    unfold special
    split
    · rename_i e; exact (h (mem_filter.mpr ⟨hi,e.2.1.ge⟩)).elim
    rfl
  have low : (∑ i ∈ B, (2 * hits F i A + 2 * special F R g i)) ≤
      ∑ i ∈ B, (4 + ∑ p ∈ traceOn F i A, ticket F A R p) := by
    apply sum_le_sum
    intro i hi
    have := d.tickets i
    have := d.views hi
    omega
  rw [sum_add_distrib,← mul_sum,← mul_sum,← bonus,sum_add_distrib,sum_const,
    smul_eq_mul,adj_weight] at low
  have top := sum_le_sum (s := A) fun p hp => d.unit hp
  rw [← mul_sum] at top
  have a : (∑ p ∈ A, ticket F A R p) = 2 * loss F A + ∑ p ∈ A, repeats F A R p := by
    unfold ticket loss
    rw [sum_add_distrib,← mul_sum]
  rw [a] at top
  unfold B at low
  unfold mass
  omega

lemma Three.payment (d : Three F H A R g) (hp : p ∈ A) :
    mass F (traceOn F p R) R + 2 + 2 * repeats F A R p ≤
      mass F (traceOn F p R) A + g + (8 - F.degree p) := by
  let I := traceOn F p R
  have s : I ⊆ R := inter_subset_right
  have l := d.pressure s (trace_ind d.tf p R)
  have := d.degrees s
  have c := full_choice (T := I) hp rfl
  have e : F.degree p = H.card + I.card := d.col hp
  rw [d.hc] at l e
  have a := d.maxFive p
  change I.card ≤ 5 at a
  change mass F I R + 2 + 2 * repeats F A R p ≤ _
  change _ ≤ mass F I A + g + _
  unfold repeats
  by_cases f : F.degree p = 8
  · rw [if_pos f]
    rw [show I.card = 5 by omega] at l
    change mass F I R + 2 + 2 * ((copies F A R I).card - 1) ≤ _
    omega
  rw [if_neg f]
  by_cases z : I.card = 4
  · rw [z] at l; omega
  omega

lemma Three.amounts (d : Three F H A R g) :
    (∑ i ∈ R, hits F i A * hits F i R) + 18 + 2 * (∑ p ∈ A, repeats F A R p) ≤
      (∑ i ∈ R, hits F i A * hits F i A) + 9 * g + loss F A := by
  have e := sum_le_sum (s := A) fun p hp => d.payment hp
  have w (S : Finset (Fin 23)) : (∑ p ∈ A, mass F (traceOn F p R) S) =
      ∑ i ∈ R, hits F i A * hits F i S := adj_weight F A R (fun i => hits F i S)
  rw [sum_add_distrib,sum_add_distrib,w,sum_const,d.width,smul_eq_mul,← mul_sum,
    sum_add_distrib,sum_add_distrib,w,sum_const,d.width,smul_eq_mul] at e
  exact e

lemma Three.six (d : Three F H A R g) (hi : i ∈ R) : hits F i A ≤ 6 := by
  by_contra! h
  have b := d.row hi
  have c := d.low hi
  have k := d.lower i hi
  have a : 4 - hits F i R ≤ fall F R := term_le_sum (f := fun z => 4-hits F z R) hi
  have t := d.short
  have s := d.small
  have gg : g = 0 := by omega
  obtain ⟨j,hj,e⟩ := hit_edge F k.2
  have xy := (F.mem_neighborFinset i j).mp e
  have w := disjoint_hits d.tf xy A
  have u := d.oneGain hj
  have v := d.row hj
  have z : (4-hits F i R) + (4-hits F j R) ≤ fall F R :=
    pair_sum_le (f := fun x => 4-hits F x R) hi hj xy.ne.symm
  have := d.width
  omega

lemma Three.specialBound (d : Three F H A R g) (gg : g = 2) :
    11 ≤ (∑ i ∈ R, special F R g i) + 7 * (levels F R 5).card := by
  let X := levels F R 5
  have a : R.card * 1 ≤ ∑ i ∈ R, (special F R g i + (4 - hits F i R) +
      (if hits F i R = 5 then 1 else 0) + hits F i X) := by
    refine floor_sum fun i _ => ?_
    have := d.maxFive i
    unfold X special
    split <;> split <;> omega
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_top (P := fun i => hits F i R = 5),d.eleven,mul_one] at a
  have e : mass F R X = X.card * 5 := by
    rw [sym_mass]
    exact exact_mass fun _ h => (to_level.mp h).2
  change 11 ≤ (∑ i ∈ R, special F R g i) + fall F R + X.card + mass F R X at a
  rw [e] at a
  unfold X at a
  have := d.short
  omega

def middleGain (s t : ℕ) := if 3 ≤ t ∧ t ≤ 4 then t - s else 0

/- Three scalar inequalities checked on the allowed individual
   row degrees, with no enumeration of the rows of the graph. -/
def scalarOK (s t g : ℕ) : Prop :=
  s*s + 5*t + 2 + (if 4 ≤ t then 2 else 0) ≤
    s*t + 5*s + (if 4 ≤ t then s else 0) + 3*(4-t) +
      5*(if t = 5 then 1 else 0) + (g+2)*middleGain s t ∧
  3 * middleGain s t + 10*(if t = 5 then 1 else 0) ≤ t*(t-s) ∧
  4 * middleGain s t + 10*(if t = 5 then 1 else 0) ≤ t*(t-s) + g*(4-t)

instance decScalar (s t g : ℕ) : Decidable (scalarOK s t g) := by
  unfold scalarOK
  infer_instance

lemma scalar_check : ∀ s : Fin 7, ∀ t : Fin 6, ∀ g : Fin 3,
    1 ≤ s.val → 1 ≤ t.val → s.val + t.val ≤ 8 → t.val - s.val ≤ g.val →
      scalarOK s.val t.val g.val := by decide +kernel

abbrev middleSum (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (A R : Finset (Fin 23)) :=
  ∑ i ∈ R, middleGain (hits F i A) (hits F i R)

lemma Three.scalar (d : Three F H A R g) (hi : i ∈ R) :
    scalarOK (hits F i A) (hits F i R) g := by
  have a := d.lower i hi
  have b := d.row hi
  have c := d.oneGain hi
  have t := d.low hi
  have z := scalar_check ⟨_,Nat.lt_succ_of_le (d.six hi)⟩
    ⟨_,Nat.lt_succ_of_le (d.maxFive i)⟩ ⟨_,Nat.lt_succ_of_le d.small⟩
  exact z a.1 a.2 (by dsimp; omega) (by dsimp; omega)

lemma Three.rateBound (d : Three F H A R g) :
    (∑ i ∈ R, hits F i R * (hits F i R - hits F i A)) ≤ 11 * g := by
  have a := d.rate
  rw [d.eleven] at a
  refine le_trans (sum_le_sum ?_) a
  intro i hi
  have b := d.row hi
  rw [show hits F i R - hits F i A = 2 * hits F i R - F.degree i by omega]

lemma Three.rates (d : Three F H A R g) :
    3 * middleSum F A R + 10 * (levels F R 5).card ≤ 11*g ∧
    4 * middleSum F A R + 10 * (levels F R 5).card ≤ 11*g + g * fall F R := by
  have a := sum_le_sum (s := R) fun _ hi => (d.scalar hi).2.1
  have b := sum_le_sum (s := R) fun _ hi => (d.scalar hi).2.2
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_top] at a
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_top,sum_add_distrib,← mul_sum] at b
  exact ⟨a.trans d.rateBound,b.trans (Nat.add_le_add_right d.rateBound _)⟩

lemma Three.combined (d : Three F H A R g) :
    15 + g + (∑ i ∈ R, special F R g i) ≤
      3 * fall F R + 5 * (levels F R 5).card + (g+2)*middleSum F A R := by
  have b := sum_le_sum (s := R) fun _ hi => (d.scalar hi).1
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at b
  rw [← sum_filter,← sum_filter,← sum_filter] at b
  simp only [sum_const,smul_eq_mul,mul_one] at b
  change (∑ i ∈ R, hits F i A * hits F i A) + 5 * mass F R R + R.card * 2 +
      (highRows F R).card * 2 ≤
    (∑ i ∈ R, hits F i A * hits F i R) + 5*mass F R A + mass F (highRows F R) A +
      3*fall F R + 5 * (levels F R 5).card + (g+2)*middleSum F A R at b
  have s := d.balance
  rw [d.width,d.hc,sym_mass F A R] at s
  have := d.countTotal
  have := d.amounts
  have := d.rowSum
  have := d.eleven
  have := d.colLoss
  omega

lemma Three.absurd (d : Three F H A R g) : False := by
  have a := d.combined
  have b := d.rates
  have := d.short
  have := d.small
  by_cases z : g = 2
  · have w := d.specialBound z
    rw [z] at a b w
    omega
  by_cases h : g = 1
  · rw [h] at a b
    omega
  rw [show g = 0 by omega] at a b
  omega

lemma Nine.oneOrTwo (d : Nine F H A R g) : H.card = 1 ∨ H.card = 2 := by
  have h : H.card ≠ 3 := fun e => Three.absurd ⟨d,e⟩
  have := d.start
  have := d.stop
  omega

/- Anchor a full column p. Its support B in R leaves six rows V.
   We retain the graph on V and the six numbers of neighbors in B. -/
structure Panel (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H A R : Finset (Fin 23)) (g : ℕ) (p : Fin 23) (B V : Finset (Fin 23))
    (e : ℕ) : Prop extends Nine F H A R g where
  named : p ∈ fullCols F A
  base : B = traceOn F p R
  outside : V = R \ B
  exactE : e = leftOver F R g B

lemma Panel.pc (d : Panel F H A R g p B V e) : p ∈ A ∧ F.degree p = 8 :=
  mem_filter.mp d.named

lemma Panel.br (d : Panel F H A R g p B V e) : B ⊆ R := by
  rw [d.base]; exact inter_subset_right

lemma Panel.vr (d : Panel F H A R g p B V e) : V ⊆ R := by
  rw [d.outside]; exact sdiff_subset

lemma Panel.free (d : Panel F H A R g p B V e) : indep F B := by
  rw [d.base]; exact trace_ind d.tf _ _

lemma Panel.bsize (d : Panel F H A R g p B V e) : B.card + H.card = 8 := by
  rw [d.base,add_comm]
  exact (d.col d.pc.1).symm.trans d.pc.2

lemma Panel.size (d : Panel F H A R g p B V e) : V.card = 6 := by
  rw [d.outside]
  have := d.height
  have := d.bsize
  have := card_split d.br
  omega

lemma Panel.dis (d : Panel F H A R g p B V e) : Disjoint B V := by
  rw [d.outside]; exact disjoint_complement _ _

lemma Panel.partition (d : Panel F H A R g p B V e) : B ∪ V = R := by
  rw [d.outside,union_sdiff_of_subset d.br]

lemma Panel.rowSplit (d : Panel F H A R g p B V e) (x : Fin 23) :
    hits F x B + hits F x V = hits F x R := by
  rw [← hit_join F _ d.dis,d.partition]

lemma Panel.edges (d : Panel F H A R g p B V e) :
    mass F B R + e = 20 + g ∧ mass F V V = 2*e := by
  rw [d.exactE,d.outside]
  exact d.left d.br d.free

lemma Panel.values (d : Panel F H A R g p B V e) :
    mass F V B = mass F B R ∧ mass F V B + e = 20 + g ∧
    mass F V R = 20 + g + e := by
  have a : mass F V B = mass F B R := by
    rw [sym_mass,d.outside,indep_cross F d.br d.free]
  have w := mass_join F d.dis R
  rw [d.partition,d.rowSum] at w
  have := d.edges
  exact ⟨a,by omega,by omega⟩

lemma Panel.avoids (d : Panel F H A R g p B V e) (hi : i ∈ V) :
    ¬ F.Adj p i := by
  have r := d.vr hi
  intro u
  apply Finset.disjoint_left.mp d.dis _ hi
  rw [d.base]
  exact mem_trace.mpr ⟨u,r⟩

lemma Panel.positive (d : Panel F H A R g p B V e) (hi : i ∈ V) : 1 ≤ hits F i B := by
  obtain ⟨j,hj,u⟩ := d.maximal d.pc.1 (d.vr hi) (d.avoids hi)
  rw [d.base]
  exact hit_pos u hj

lemma Panel.rowBound (d : Panel F H A R g p B V e) (x : Fin 23) : hits F x R ≤ B.card := by
  have := d.bsize
  have := d.limits x
  omega

lemma Panel.cuts (d : Panel F H A R g p B V e) (sub : T ⊆ V) :
    mass F T (V \ T) ≤ 4 := by
  have s := d.exterior d.br d.free (by rwa [← d.outside] : T ⊆ R \ B)
  rw [← d.outside] at s
  have z : (∑ i ∈ V, F.degree i) ≤ V.card * 8 := cap_sum fun _ h => d.low (d.vr h)
  rw [d.size] at z
  omega

lemma Panel.press (d : Panel F H A R g p B V e) :
    2 * mass F V B + (8-2*H.card) ≤ 8*B.card + g := by
  have a := d.pressure d.br d.free
  have b := full_choice d.pc.1 d.base.symm
  have c := Nat.mul_le_mul_right (B.card-H.card) b
  rw [one_mul] at c
  rw [d.values.1]
  have := d.bsize
  omega

lemma loss_pair (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (hi : i ∈ T)
    (hj : j ∈ T) (ne : i ≠ j) : 8 - F.degree i + (8 - F.degree j) ≤ loss F T :=
  pair_sum_le (f := fun z => 8 - F.degree z) hi hj ne.symm

lemma Panel.columnPair (d : Panel F H A R g p B V e) (hi : i ∈ V) (hj : j ∈ V)
    (u : F.Adj i j) :
    hits F i A + hits F j A ≤ 8 := by
  have x : p ∉ traceOn F i A ∪ traceOn F j A := by
    intro h
    rcases mem_union.mp h with l|l
    · exact d.avoids hi (mem_trace.mp l).1.symm
    exact d.avoids hj (mem_trace.mp l).1.symm
  have s : insert p (traceOn F i A ∪ traceOn F j A) ⊆ A :=
    insert_subset d.pc.1 (union_subset inter_subset_right inter_subset_right)
  have m := card_le_card s
  rw [card_insert_of_notMem x,card_union_of_disjoint (traces_disjoint d.tf u A),d.width] at m
  exact Nat.le_of_succ_le_succ m

lemma Panel.short (d : Panel F H A R g p B V e) (hi : i ∈ V) (hj : j ∈ V)
    (u : F.Adj i j) :
    g + 4 ≤ hits F i R + hits F j R + H.card := by
  have z := d.columnPair hi hj u
  have := loss_pair F (d.vr hi) (d.vr hj) u.ne
  have := d.row (d.vr hi)
  have := d.row (d.vr hj)
  have := d.slack
  omega

lemma Panel.lowerTotal (d : Panel F H A R g p B V e) :
    68 ≤ mass F A R + 9 * H.card + g ∧
    48 ≤ mass F A V + 24 + H.card + e := by
  have a := d.balance
  rw [d.width] at a
  have b := d.degrees d.vr
  rw [d.values.2.2,sym_mass F V A,d.size] at b
  have := loss_le F d.vr
  have := d.slack
  have := d.lo
  omega

/- Six-bit masks and profile data. The masks start at the least
   significant bit. The adjacency word and the degree word use
   respectively six and three bits per vertex. -/
namespace Six

def bit (m i : ℕ) : ℕ := (m >>> i) &&& 1

def pop (m : ℕ) := bit m 0 + bit m 1 + bit m 2 + bit m 3 + bit m 4 + bit m 5

def dot (m : ℕ) (u : ℕ → ℕ) : ℕ :=
  bit m 0 * u 0 + bit m 1 * u 1 + bit m 2 * u 2 +
  bit m 3 * u 3 + bit m 4 * u 4 + bit m 5 * u 5

def largest (m : ℕ) (u : ℕ → ℕ) : ℕ :=
  max (max (max (bit m 0 * u 0) (bit m 1 * u 1)) (bit m 2 * u 2))
    (max (max (bit m 3 * u 3) (bit m 4 * u 4)) (bit m 5 * u 5))

def entry (w i : ℕ) := (w >>> (3*i)) &&& 7

def sixOr (u : ℕ → ℕ) : ℕ :=
  u 0 ||| u 1 ||| u 2 ||| u 3 ||| u 4 ||| u 5

structure Diagram where
  word : ℕ
  alpha : ℕ
  edges : List (ℕ × ℕ)

def Diagram.row (G : Diagram) (i : ℕ) := (G.word >>> (6*i)) &&& 63

def Diagram.around (G : Diagram) (s : ℕ) : ℕ :=
  sixOr fun i => bit s i * G.row i

def Diagram.free (G : Diagram) (s : ℕ) : Bool := (G.around s &&& s) == 0

def Diagram.sets (G : Diagram) : List ℕ := (List.range 64).filter G.free

def Diagram.av (G : Diagram) (s : ℕ) := entry G.alpha s

def Diagram.far (G : Diagram) (s : ℕ) := 63 - (s ||| G.around s)

def Diagram.weight (G : Diagram) (s : ℕ) := dot s (fun i => pop (G.row i))

def Diagram.cut (G : Diagram) (s : ℕ) := dot s (fun i => pop (G.row i &&& (63-s)))

structure Board where
  G : Diagram
  h : ℕ
  g : ℕ
  e : ℕ
  c : ℕ

namespace Board
def width (u : Board) := 8-u.h
def total (u : Board) := 20+u.g-u.e
def col (u : Board) (i : ℕ) := entry u.c i
def deg (u : Board) (i : ℕ) := u.col i + pop (u.G.row i)
def tot (u : Board) (s : ℕ) := dot s u.col
def peak (u : Board) (s : ℕ) := largest s u.col
def extra (u : Board) : ℕ :=
  if u.g ≤ 3 ∧ 2 ≤ dot 63 (fun i => if u.deg i = 5 then 1 else 0) then 0 else u.g/2
def cross (u : Board) (s : ℕ) := u.tot s + u.G.cut s

def emax (u : Board) (s : ℕ) : ℕ :=
  (u.G.edges.map (fun ij => bit s ij.1 * bit s ij.2 * (u.col ij.1 + u.col ij.2))).foldl max 0

def thin (u : Board) (s : ℕ) : Bool :=
  u.G.edges.any fun ij => bit s ij.1 == 1 && bit s ij.2 == 1 && u.deg ij.1 + u.deg ij.2 < 8

end Board

/- For a given projection J on the six rows record lower and
   upper bounds on the number of additional vertices in B. -/
structure Slot where
  J : ℕ
  lo : ℕ
  hi : ℕ

def limit (b C a a' p : ℕ) : ℕ :=
  if a' < a then (b*a+p-C)/(a-a') else b

def Board.slot (u : Board) (j : ℕ) : Slot :=
  let b := u.width
  let c := u.total
  let a := u.G.av 0
  let t := u.G.av j
  let n := pop j
  let m := u.tot j
  let lo := max (if u.G.far j = 0 then 0 else 1) (max (b-m) (b-(n+4+u.g)))
  let hi := min (min (b - max n (u.peak j)) (c-m))
      (min (limit b c a t 0) (limit b c (min a 4) (min t 4) u.extra))
  ⟨j,lo,hi⟩

def Board.table (u : Board) : List Slot :=
  (u.G.sets.map u.slot).filter (fun a => a.lo ≤ a.hi)

/- With a second column fixed, s is its projection and x is the
   size of its part X in B. The last comparison has x = 0 and
   is made with the original column alone. -/
structure Focus where
  s : ℕ
  x : ℕ

def Focus.active (d : Focus) : Bool := 0 < d.x

def Board.crossing (u : Board) (d : Focus) (t : ℕ) : ℕ :=
  let v := u.width - d.x
  let a := min (min (d.x * u.G.av d.s) (4*d.x+u.extra))
    (dot (t &&& (63-d.s)) (fun i => min d.x (u.col i)))
  let w := max d.x (max (u.total - v * u.G.av 0) (u.total - (4*v+u.extra)))
  let z := dot (63 - (d.s ||| t)) (fun i => u.col i - v)
  u.cross t + max w (z+a) - 2*a

end Six

namespace Six

/- Score an actual column, or an upper bound on one. When the
   cut includes X, k and y count the hits in X and in B \ X.
   For an upper degree constraint we use the complement of the
   incidence bit, so all arithmetic is natural number arithmetic. -/
def takeX (d : Focus) (tag : ℕ) : Bool := d.active && 144 ≤ tag
def side (tag : ℕ) := (tag-16) &&& 63
def flip (tag : ℕ) : Bool := ((tag-16) &&& 64) != 0

def feeAt (h : ℕ) (reverse : Bool) (a b : ℕ) :=
  if reverse then min b (h+a) else min a (h+b)

def term (h : ℕ) (d : Focus) (tag j k y : ℕ) : ℕ :=
  if tag = 0 then pop j + k + y
  else if tag = 1 then pop j
  else if tag < 8 then 1 - bit j (tag-2)
  else
    let a := pop (j &&& side tag)
    let b := pop j - a
    if takeX d tag then feeAt h (flip tag) (a+k) (b+y)
    else feeAt h (flip tag) a (b+k+y)

def Board.credit (u : Board) (tag : ℕ) :=
  if tag = 0 then 9*u.h+u.g
  else if tag = 1 then 24+u.h+u.e
  else if tag < 8 then 0 else u.g

def Board.target (u : Board) (d : Focus) (tag : ℕ) :=
  if tag = 0 then 68
  else if tag = 1 then 48
  else if tag < 8 then 1 + u.deg (tag-2)
  else if takeX d tag then u.crossing d (side tag) else u.cross (side tag)

abbrev Weights := List (ℕ × ℕ)

def weighted (terms : Weights) (f : ℕ → ℕ) : ℕ :=
  (terms.map (fun iw => iw.2 * f iw.1)).sum

def score (h : ℕ) (d : Focus) (terms : Weights) (j k y : ℕ) : ℕ :=
  weighted terms fun i => term h d i j k y

def amount (u : Board) (d : Focus) (terms : Weights) :=
  weighted terms u.credit +
  score u.h d terms 0 d.x (u.width-d.x) +
  if d.active then score u.h d terms d.s d.x 0 else 0

def multiplier (d : Focus) := if d.active then 7 else 8

def accepted (h : ℕ) (d : Focus) (terms : Weights) (cost due j k y : ℕ) : Bool :=
  cost + multiplier d * score h d terms j k y < due

/- For fixed k only the maximal possible y needs a score. The
   crossing bound uses a partition of B into four sets. -/
def groupLimit (C v x k p a b s z : ℕ) :=
  limit v C a b ((x-k)*s + k*z + p)

def groupTest (C v x k y p a b s z : ℕ) : Bool :=
  C ≤ (v-y)*a + y*b + (x-k)*s + k*z + p

def secondCheck (u : Board) (d : Focus) (a : Slot) (check : ℕ → ℕ → Bool) : Bool :=
  let v := u.width-d.x
  let Z := d.s ||| a.J
  let W := d.s &&& a.J
  let Y := 63-Z
  let k₀ := d.x - u.tot (a.J &&& (63-d.s))
  let limK := min (d.x - (if (a.J &&& u.G.far d.s) = 0 then 0 else 1))
    (min (u.tot Y) (u.width-u.emax Z))
  let k₁ := if u.h = 1 ∧ u.g = 0 ∧ pop Y = 1 ∧ u.thin Z then min limK 2 else limK
  let y₀ := if (d.s &&& u.G.far a.J) = 0 then 0 else 1
  let w := max (u.peak W) (pop W)
  let y₁ := min (v-w) (u.tot (d.s &&& (63-a.J)))
  let A := u.G.av 0
  let B := u.G.av a.J
  let S := u.G.av d.s
  let T := u.G.av Z
  if v < w then true else
    (List.range' k₀ (k₁+1-k₀)).all fun k =>
      let cap := min y₁ (a.hi-k)
      let y := min cap (min (groupLimit u.total v d.x k 0 A B S T)
        (groupLimit u.total v d.x k u.extra (min A 4) (min B 4) (min S 4) (min T 4)))
      if k+y ≤ a.hi && a.lo ≤ k+y && y₀ ≤ y &&
          groupTest u.total v d.x k y 0 A B S T &&
          groupTest u.total v d.x k y u.extra (min A 4) (min B 4) (min S 4) (min T 4)
      then check k y else true

def rowTest (u : Board) (d : Focus) (terms : Weights) (cost due : ℕ) (a : Slot) : Bool :=
  let check := accepted u.h d terms cost due a.J
  if d.active then secondCheck u d a check else check 0 a.hi

def single (u : Board) (L : List Slot) (d : Focus) (terms : Weights) : Bool :=
  let cost := amount u d terms
  let due := weighted terms (u.target d)
  L.all fun a => rowTest u d terms cost due a &&
    (if d.active && a.J == d.s then a.hi ≤ d.x else true)

def reduceSlot (d : Focus) (a : Slot) : Slot :=
  if a.J = d.s then ⟨a.J,a.lo,d.x-1⟩ else a

def after (d : Focus) (L : List Slot) : List Slot :=
  (L.map (reduceSlot d)).filter fun a => a.lo ≤ a.hi

def decodeTerms (word : ℕ) : ℕ → Weights
  | 0 => []
  | n+1 => (word &&& 511,(word >>> 9) &&& 31) :: decodeTerms (word >>> 14) n

def test (u : Board) (L : List Slot) : List ℕ → Bool
  | [] => false
  | word :: more =>
    let d : Focus := ⟨word &&& 63,(word >>> 6) &&& 7⟩
    let terms := decodeTerms (word >>> 13) ((word >>> 9) &&& 15)
    if d.active then single u L d terms && test u (after d L) more
    else single u L d terms

def packet (u : Board) (data : List ℕ) := test u u.table data

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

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

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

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

lemma Label.bound (l : Label f V) {z : ℕ → ℕ} (a : ℕ)
    (h : ∀ i, f i ∈ sel f a → z i.val ≤ b) : largest a z ≤ b := by
  have t (i : Fin 6) : bit a i.val * z i.val ≤ b := by
    by_cases q : bit a i.val = 1
    · simpa only [q,one_mul] using h i ((l.atBit a i).mpr q)
    have := bit_low a i.val
    rw [show bit a i.val = 0 by omega,zero_mul]
    exact Nat.zero_le _
  exact max_le (max_le (max_le (t 0) (t 1)) (t 2)) (max_le (max_le (t 3) (t 4)) (t 5))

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

lemma Draw.cut (l : Draw F f V G) (ha : a < 64) :
    G.cut a = mass F (sel f a) (V \ sel f a) := by
  apply l.sum
  intro i
  rw [l.rel,l.comp ha]

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

/- Check the upper bounds for independent subsets after deleting
   a set of vertices. Every listed edge is also checked. -/
def Diagram.valid (G : Diagram) : Bool :=
  ((List.range 64).all fun j => G.av j ≤ G.av 0 &&
    (G.sets.all fun a => ((a &&& j) != 0 || pop a ≤ G.av j))) &&
  (G.edges.all fun ij => ij.1 < 6 && ij.2 < 6 && bit (G.row ij.1) ij.2 == 1)

lemma Diagram.valid_bound (h : G.valid = true) (ha : a < 64) :
    G.av a ≤ G.av 0 ∧
    ∀ j ∈ G.sets, j &&& a = 0 → pop j ≤ G.av a := by
  rw [Diagram.valid,Bool.and_eq_true] at h
  have t := List.all_eq_true.mp h.1 a (List.mem_range.mpr ha)
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
    bne_iff_ne] at t
  exact ⟨t.1,fun j hj he => (t.2 _ hj).resolve_left (not_not.mpr he)⟩

lemma Diagram.edge (h : G.valid = true) {ij : ℕ × ℕ} (hij : ij ∈ G.edges) :
    ij.1 < 6 ∧ ij.2 < 6 ∧ bit (G.row ij.1) ij.2 = 1 := by
  rw [Diagram.valid,Bool.and_eq_true] at h
  have t := List.all_eq_true.mp h.2 ij hij
  simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using t

omit [DecidableRel F.Adj] in
lemma Draw.member (l : Draw F f V G) (ha : a < 64) (hf : indep F (sel f a)) :
    a ∈ G.sets := List.mem_filter.mpr ⟨List.mem_range.mpr ha,(l.free a).mpr hf⟩

omit [DecidableRel F.Adj] in
lemma Draw.cap (l : Draw F f V G) (h : G.valid = true)
    (ha : a < 64) (s : T ⊆ V) (free : indep F T) (dis : Disjoint T (sel f a)) :
    T.card ≤ G.av a := by
  obtain ⟨j,hj,rfl⟩ := l.cover s
  rw [← l.count]
  apply (Diagram.valid_bound h ha).2 _ (l.member hj free)
  rw [l.isZero (maskAnd hj _),l.inter]
  exact disjoint_iff_inter_eq_empty.mp dis

structure Model (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H A R : Finset (Fin 23)) (p : Fin 23) (B V : Finset (Fin 23))
    (f : Fin 6 → Fin 23) (u : Board) : Prop extends Panel F H A R u.g p B V u.e where
  draw : Draw F f V u.G
  valid : u.G.valid = true
  heightH : u.h = H.card
  vector : ∀ i, u.col i.val = hits F (f i) B

lemma Model.bCount (l : Model F H A R p B V f u) : u.width = B.card := by
  rw [Board.width,l.heightH]; have := l.bsize; omega

lemma Model.cCount (l : Model F H A R p B V f u) :
    u.total = mass F V B ∧ u.total = mass F B R := by
  rw [Board.total]
  have := l.values
  omega

lemma Model.degreeRow (l : Model F H A R p B V f u) (i : Fin 6) :
    u.deg i.val = hits F (f i) R := by
  rw [Board.deg,l.vector,l.draw.count,l.draw.nb]
  exact l.rowSplit _

lemma Model.tot (l : Model F H A R p B V f u) (a : ℕ) :
    u.tot a = mass F (sel f a) B :=
  l.draw.sum a _ _ fun i => (l.vector i).symm

lemma Model.cross (l : Model F H A R p B V f u) (ha : a < 64) :
    u.cross a = mass F (sel f a) (R \ sel f a) := by
  have eq : R \ sel f a = B ∪ (V \ sel f a) := by
    rw [← l.partition]
    ext x
    have h : x ∈ B → x ∉ sel f a := fun hx => Finset.disjoint_left.mp (l.dis.mono_right (l.draw.sub a)) hx
    simp only [mem_sdiff,mem_union]
    tauto
  rw [Board.cross,l.tot,l.draw.cut ha,eq,mass_join' F _ (l.dis.mono_right sdiff_subset)]

lemma Model.fives (l : Model F H A R p B V f u) :
    dot 63 (fun i => if u.deg i = 5 then 1 else 0) =
      (V.filter (fun x => hits F x R = 5)).card := by
  rw [l.draw.sum 63 (fun x => if hits F x R = 5 then 1 else 0) _ (by intro i; rw [l.degreeRow]),
      l.draw.full,← sum_filter]
  simp

lemma Model.extraB (l : Model F H A R p B V f u) : surplus F R B ≤ u.extra := by
  rw [Board.extra,l.fives]
  split
  next h =>
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp h.2
    obtain ⟨av,da⟩ := mem_filter.mp ha
    obtain ⟨bv,db⟩ := mem_filter.mp hb
    have au := l.vr av
    have bu := l.vr bv
    have e : F.Adj a b := by
      by_contra n
      have := l.pairExtra au bu ab.symm n
      omega
    refine le_of_eq (sum_eq_zero fun x hx => ?_)
    have xa := Finset.disjoint_left.mp l.dis hx
    by_contra! big
    have oa : F.Adj x a := by
      by_contra n
      have := l.pairExtra (l.br hx) au (fun t => xa (t ▸ av)) n
      omega
    have ob : F.Adj x b := by
      by_contra n
      have := l.pairExtra (l.br hx) bu (fun t => xa (t ▸ bv)) n
      omega
    exact common_free l.tf oa ob e
  have := l.excess l.br l.toPanel.free
  omega

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

/- A column consists of an independent part X in B and an
   independent part J in V. Its maximality is used in each direction. -/
structure Shade (F : SimpleGraph (Fin 23)) (B X J : Finset (Fin 23)) : Prop where
  sub : X ⊆ B
  avoid : ∀ i ∈ X, ∀ j ∈ J, ¬ F.Adj i j

structure Column (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (B V X J : Finset (Fin 23)) : Prop extends Shade F B X J where
  inside : J ⊆ V
  free : indep F J
  see : ∀ i ∈ B, i ∉ X → ∃ j ∈ J, F.Adj i j
  meet : ∀ j ∈ V, j ∉ J → hits F j J = 0 → ∃ i ∈ X, F.Adj j i

lemma Panel_column (l : Panel F H A R g p B V e) (hq : q ∈ A) :
    Column F B V (traceOn F q B) (traceOn F q V) := by
  refine ⟨⟨inter_subset_right,fun i hi j hj => common_free l.tf
    (mem_trace.mp hi).1 (mem_trace.mp hj).1⟩,inter_subset_right,
    trace_ind l.tf q V,?_,?_⟩
  · intro i hi hx
    by_contra! h
    apply hx
    refine mem_trace.mpr ⟨?_,hi⟩
    rw [l.projection l.br l.free hq hi,← l.outside]
    exact (zero_iff _ _ _).mpr h
  intro j hj nj none
  obtain ⟨i,hi,ji⟩ := l.maximal hq (l.vr hj) (fun u => nj (mem_trace.mpr ⟨u,hj⟩))
  obtain ⟨qi,ir⟩ := mem_trace.mp hi
  rw [← l.partition] at ir
  rcases mem_union.mp ir with ib|iv
  · exact ⟨i,mem_trace.mpr ⟨qi,ib⟩,ji⟩
  exact False.elim ((zero_iff _ _ _).mp none i (mem_trace.mpr ⟨qi,iv⟩) ji)

omit [DecidableRel F.Adj] in
lemma Shade.part (a : Shade F B X J) (s : Y ⊆ X) (t : T ⊆ J) : Shade F B Y T :=
  ⟨s.trans a.sub,fun i hi j hj => a.avoid i (s hi) j (t hj)⟩

omit [DecidableRel F.Adj] in
lemma Shade.inter (a : Shade F B X S) (b : Shade F B Y J) :
    Shade F B (X ∩ Y) (S ∪ J) := by
  refine ⟨Subset.trans inter_subset_left a.sub,?_⟩
  intro i hi j hj
  rcases mem_union.mp hj with h|h
  · exact a.avoid _ (mem_inter.mp hi).1 _ h
  exact b.avoid _ (mem_inter.mp hi).2 _ h

omit [DecidableRel F.Adj] in
lemma Shade.union (a : Shade F B X S) (b : Shade F B Y J) :
    Shade F B (X ∪ Y) (S ∩ J) := by
  refine ⟨union_subset a.sub b.sub,?_⟩
  intro i hi j hj
  rcases mem_union.mp hi with h|h
  · exact a.avoid _ h _ (mem_inter.mp hj).1
  exact b.avoid _ h _ (mem_inter.mp hj).2

lemma Shade.neighbors (a : Shade F B X J) (hj : j ∈ J) :
    hits F j B = hits F j (B \ X) := by
  have z : hits F j X = 0 := (zero_iff _ _ _).mpr fun i hi e => a.avoid i hi j hj e.symm
  have := intersect_add F j a.sub
  omega

lemma Model.small (l : Model F H A R p B V f u) (a : Shade F B X J)
    (sj : J ⊆ V) (free : indep F J) : X.card + J.card ≤ u.width := by
  have h := l.cap (X ∪ J) (union_subset (a.sub.trans l.br) (sj.trans l.vr))
    (join_free (free_part l.toPanel.free a.sub) free a.avoid)
  rw [card_union_of_disjoint (l.dis.mono a.sub sj)] at h
  rw [l.bCount]
  have := l.bsize
  omega

lemma Model.peak (l : Model F H A R p B V f u) (a : Shade F B X (sel f m)) :
    u.peak m ≤ (B \ X).card := by
  apply l.draw.bound
  intro i hi
  rw [l.vector,a.neighbors hi]
  exact hits_le _ _ _

lemma Model.into (l : Model F H A R p B V f u) (a : Shade F B X J)
    (hi : i ∈ X) : traceOn F i R ⊆ V \ J := by
  intro j hj
  obtain ⟨ij,jr⟩ := mem_trace.mp hj
  rw [← l.partition] at jr
  exact mem_sdiff.mpr ⟨(mem_union.mp jr).resolve_left (fun h =>
    l.toPanel.free i (a.sub hi) j h ij),fun h => a.avoid i hi j h ij⟩

lemma Model.atLeast (l : Model F H A R p B V f u) (a : Shade F B X J) :
    X.card ≤ mass F (V \ J) B := by
  rw [sym_mass]
  have w : X.card * 1 ≤ mass F X (V \ J) := by
    refine floor_sum fun i hi => ?_
    have t : traceOn F i R ⊆ traceOn F i (V \ J) :=
      fun x hx => mem_trace.mpr ⟨(mem_trace.mp hx).1,l.into a hi hx⟩
    exact (l.lower i (l.br (a.sub hi))).2.trans (card_le_card t)
  have := msplit F (V \ J) a.sub
  omega

lemma Column.cost (b : Column F B V Y J) (a : Shade F B X S) :
    (X \ Y).card ≤ mass F (J \ S) B := by
  rw [sym_mass]
  have t : X \ Y ⊆ B := Subset.trans sdiff_subset a.sub
  have h : (X \ Y).card * 1 ≤ mass F (X \ Y) (J \ S) := by
    refine floor_sum fun i hi => ?_
    obtain ⟨x,n⟩ := mem_sdiff.mp hi
    obtain ⟨j,hj,e⟩ := b.see i (a.sub x) n
    exact hit_pos e (mem_sdiff.mpr ⟨hj,fun q => a.avoid i x j q e⟩)
  have := msplit F (J \ S) t
  omega

lemma Column.sees (b : Column F B V Y J) :
    (B \ Y).card ≤ mass F J B := by
  have a : Shade F B B ∅ := ⟨Subset.refl _,by simp⟩
  simpa only [sdiff_empty] using b.cost a

lemma Column.need (l : Draw F f V G) (ha : a < 64)
    (b : Column F B V X (sel f a)) (hi : i ∈ sel f (G.far a)) :
    ∃ j ∈ X, F.Adj i j := by
  obtain ⟨iv,no,z⟩ := (l.far ha).mp hi
  exact b.meet _ iv no z

lemma Column.diffCost (l : Draw F f V G) (ha : a < 64) (hm : m < 64)
    (b : Column F B V X (sel f a)) (t : Shade F B Y (sel f m)) :
    (if m &&& G.far a = 0 then 0 else 1) ≤ (X \ Y).card := by
  split
  · exact Nat.zero_le _
  next ne =>
    rw [l.isZero (maskAnd hm _),l.inter] at ne
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
    obtain ⟨u,v⟩ := mem_inter.mp hi
    obtain ⟨j,hj,ij⟩ := b.need l ha v
    exact card_pos.mpr ⟨j,mem_sdiff.mpr ⟨hj,fun z => t.avoid j z i u ij.symm⟩⟩

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

/- Two bounds on a partition of B. If we truncate the row degrees
   at four, we pay the total excess only once. -/
def clip (z : Bool) (x : ℕ) := if z then min x 4 else x

def grant (u : Board) (z : Bool) := if z then u.extra else 0

def loadB (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (R : Finset (Fin 23))
    (z : Bool) (T : Finset (Fin 23)) := ∑ x ∈ T, clip z (hits F x R)

lemma Model.lowerB (l : Model F H A R p B V f u) (z : Bool) :
    u.total ≤ loadB F R z B + grant u z := by
  rw [l.cCount.2]
  cases z
  · exact le_of_eq (Nat.add_zero _).symm
  have t := l.extraB
  apply le_trans _ (Nat.add_le_add_left t _)
  unfold loadB surplus mass
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by simp only [clip,if_true]; omega

lemma Model.load (l : Model F H A R p B V f u) (z : Bool)
    (ha : a < 64) (h : Shade F B X (sel f a)) :
    loadB F R z X ≤ X.card * clip z (u.G.av a) := by
  refine cap_sum fun i hi => ?_
  have t := l.into h hi
  have s : traceOn F i R ⊆ V := Subset.trans t sdiff_subset
  have x : hits F i R ≤ u.G.av a := l.draw.cap l.valid ha s (trace_ind l.tf _ _)
    (Finset.disjoint_left.mpr fun _ q => (mem_sdiff.mp (t q)).2)
  cases z <;> simp only [clip,Bool.false_eq_true,if_false,if_true] <;> omega

lemma Model.baseLoad (l : Model F H A R p B V f u) (z : Bool) (s : X ⊆ B) :
    loadB F R z X ≤ X.card * clip z (u.G.av 0) :=
  l.load z (by decide : 0 < 64) ⟨s,by simp [l.draw.empty]⟩

lemma Model.splitB (l : Model F H A R p B V f u) (z : Bool) (ha : a < 64)
    (h : Shade F B X (sel f a)) :
    u.total ≤ (u.width-X.card) * clip z (u.G.av 0) + X.card * clip z (u.G.av a) +
      grant u z := by
  have eq : loadB F R z (B \ X) + loadB F R z X = loadB F R z B := sum_sdiff h.sub
  have w := l.baseLoad z (Subset.trans (sdiff_subset : B \ X ⊆ B) (Subset.refl B))
  rw [card_sdiff_of_subset h.sub,← l.bCount] at w
  have := l.lowerB z
  have := l.load z ha h
  omega

lemma up_limit {b c a t p x : ℕ} (size : x ≤ b) (h : c ≤ (b-x)*a+x*t+p) :
    x ≤ limit b c a t p := by
  unfold limit
  split
  next s =>
    apply (Nat.le_div_iff_mul_le (by omega : 0 < a-t)).mpr
    have d := Nat.mul_le_mul_right a size
    have e := Nat.mul_le_mul_left x (le_of_lt s)
    rw [Nat.sub_mul] at h
    rw [Nat.mul_sub]
    omega
  exact size

lemma Model.firstLimit (l : Model F H A R p B V f u) (z : Bool) (ha : a < 64)
    (h : Shade F B X (sel f a)) :
    X.card ≤ limit u.width u.total (clip z (u.G.av 0)) (clip z (u.G.av a)) (grant u z) :=
  up_limit (l.bCount.symm ▸ card_le_card h.sub) (l.splitB z ha h)

lemma Model.fourLoads (l : Model F H A R p B V f u) (z : Bool) (ha : a < 64)
    (hb : b < 64) (s : Shade F B X (sel f a)) (t : Shade F B Y (sel f b)) :
    u.total ≤ (u.width-X.card-(Y \ X).card)*clip z (u.G.av 0) +
      (Y \ X).card*clip z (u.G.av b) +
      (X.card-(X ∩ Y).card)*clip z (u.G.av a) +
      (X ∩ Y).card*clip z (u.G.av (a ||| b)) + grant u z := by
  have j : Y \ X ⊆ B \ X :=
    fun i hi => mem_sdiff.mpr ⟨t.sub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
  have r : X ∩ Y ⊆ X := inter_subset_left
  have u1 : loadB F R z (B \ X) + loadB F R z X = loadB F R z B := sum_sdiff s.sub
  have u2 : loadB F R z ((B \ X) \ (Y \ X)) + loadB F R z (Y \ X) =
      loadB F R z (B \ X) := sum_sdiff j
  have u3 : loadB F R z (X \ (X ∩ Y)) + loadB F R z (X ∩ Y) = loadB F R z X :=
    sum_sdiff r
  have a0 := l.baseLoad z (Subset.trans (sdiff_subset : (B \ X) \ (Y \ X) ⊆ B \ X) sdiff_subset)
  have aj := l.load z hb (t.part (sdiff_subset : Y \ X ⊆ Y) (Subset.refl _))
  have as := l.load z ha (s.part (sdiff_subset : X \ (X ∩ Y) ⊆ X) (Subset.refl _))
  have ak := l.load z (maskOr ha hb) (by rw [l.draw.uni]; exact s.inter t :
    Shade F B (X ∩ Y) (sel f (a ||| b)))
  rw [card_sdiff_of_subset j,card_sdiff_of_subset s.sub,← l.bCount] at a0
  rw [card_sdiff_of_subset r] at as
  have := l.lowerB z
  omega

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

def Aligned (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (V : Finset (Fin 23))
    (f : Fin 6 → Fin 23) (M : Fin 23 → ℕ) :=
  ∀ q, M q < 64 ∧ sel f (M q) = traceOn F q V

def Covered (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (A B : Finset (Fin 23))
    (p : Fin 23) (M : Fin 23 → ℕ) (L : List Slot) :=
  ∀ q ∈ A.erase p, ∃ a ∈ L, a.J = M q ∧ a.lo ≤ hits F q B ∧ hits F q B ≤ a.hi

variable {M : Fin 23 → ℕ}

lemma Model.align (l : Model F H A R p B V f u) : ∃ M, Aligned F V f M := by
  have t (q : Fin 23) := l.draw.cover (inter_subset_right : traceOn F q V ⊆ V)
  choose M h using t
  exact ⟨M,h⟩

lemma Model.column (l : Model F H A R p B V f u) (c : Aligned F V f M) (hq : q ∈ A) :
    Column F B V (traceOn F q B) (sel f (M q)) := by
  rw [(c q).2]
  exact Panel_column l.toPanel hq

lemma Model.colSize (l : Model F H A R p B V f u) (c : Aligned F V f M) (q : Fin 23) :
    pop (M q) = hits F q V := by
  rw [l.draw.count,(c q).2]

lemma Model.zero (l : Model F H A R p B V f u) (c : Aligned F V f M) : M p = 0 := by
  rw [l.draw.isZero (c p).1,(c p).2]
  exact eq_empty_iff_forall_notMem.mpr fun i hi =>
    l.avoids (mem_trace.mp hi).2 (mem_trace.mp hi).1

lemma Model.lowerSlot (l : Model F H A R p B V f u) (c : Aligned F V f M)
    (hq : q ∈ A) : (u.slot (M q)).lo ≤ hits F q B := by
  have t := l.column c hq
  simp only [Board.slot, max_le_iff,l.bCount,l.tot,l.colSize c]
  refine ⟨?_,?_,?_⟩
  · split
    · exact Nat.zero_le _
    next ne =>
      have lt : u.G.far (M q) < 64 := by unfold Diagram.far; omega
      rw [l.draw.isZero lt] at ne
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
      obtain ⟨j,hj,_⟩ := t.need l.draw (c q).1 hi
      exact card_pos.mpr ⟨j,hj⟩
  · have := t.sees
    have h := card_split t.sub
    change (B \ traceOn F q B).card + hits F q B = B.card at h
    omega
  have := l.col hq
  have := l.slack
  have := lost_at F hq
  have := l.rowSplit q
  have := l.bsize
  omega

lemma Model.upperSlot (l : Model F H A R p B V f u) (c : Aligned F V f M)
    (hq : q ∈ A) : hits F q B ≤ (u.slot (M q)).hi := by
  have t := l.column c hq
  simp only [Board.slot,le_min_iff]
  refine ⟨⟨?_,?_⟩,l.firstLimit false (c q).1 t.toShade,l.firstLimit true (c q).1 t.toShade⟩
  · have a := l.small t.toShade t.inside t.free
    have b := l.peak t.toShade
    have w := card_split t.sub
    rw [← l.draw.count,l.bCount] at a
    rw [l.bCount]
    change (traceOn F q B).card ≤ _
    omega
  rw [l.cCount.1,l.tot]
  have := msplit F B t.inside
  have := l.atLeast t.toShade
  change (traceOn F q B).card ≤ _
  omega

lemma Model.initial (l : Model F H A R p B V f u) (c : Aligned F V f M) :
    Covered F A B p M u.table := by
  intro q hq
  have qa := (mem_erase.mp hq).2
  have a := l.lowerSlot c qa
  have b := l.upperSlot c qa
  refine ⟨u.slot (M q),List.mem_filter.mpr ⟨List.mem_map.mpr ⟨M q,?_,rfl⟩,
    decide_eq_true (a.trans b)⟩,rfl,a,b⟩
  exact l.draw.member (c q).1 (l.column c qa).free

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

lemma max_of_fold {L : List ℕ} (h : ∀ i ∈ L, i ≤ b) (ha : a ≤ b) :
    L.foldl max a ≤ b := by
  induction L generalizing a with
  | nil => exact ha
  | cons i l ih =>
    exact ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)) (max_le ha (h i (by simp)))

lemma Model.emax (l : Model F H A R p B V f u) (s : Shade F B X (sel f a)) :
    u.emax a ≤ (B \ X).card := by
  apply max_of_fold _ (Nat.zero_le _)
  intro x hx
  obtain ⟨ij,hij,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hi,hj,he⟩ := Diagram.edge l.valid hij
  let i : Fin 6 := ⟨ij.1,hi⟩
  let j : Fin 6 := ⟨ij.2,hj⟩
  have t := bit_low a ij.1
  have r := bit_low a ij.2
  by_cases z : bit a ij.1 = 1 ∧ bit a ij.2 = 1
  · have xi := (l.draw.atBit a i).mpr z.1
    have xj := (l.draw.atBit a j).mpr z.2
    rw [z.1,z.2,one_mul,one_mul]
    change u.col i.val + u.col j.val ≤ _
    rw [l.vector,l.vector,s.neighbors xi,s.neighbors xj]
    exact disjoint_hits l.tf ((l.draw.adj i j).mpr he) _
  rcases not_and_or.mp z with h|h
  · simp [show bit a ij.1 = 0 by omega]
  simp [show bit a ij.2 = 0 by omega]

lemma Model.thinLoss (l : Model F H A R p B V f u)
    (thin : u.thin a = true) : 1 ≤ loss F (sel f a) := by
  obtain ⟨ij,hij,g⟩ := List.any_eq_true.mp thin
  obtain ⟨si,sj,he⟩ := Diagram.edge l.valid hij
  let r : Fin 6 := ⟨ij.1,si⟩
  let s : Fin 6 := ⟨ij.2,sj⟩
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  have xi := (l.draw.atBit a r).mpr g.1.1
  have xj := (l.draw.atBit a s).mpr g.1.2
  have hi := l.draw.mem r
  have hj := l.draw.mem s
  have ij := (l.draw.adj r s).mpr he
  have z := l.columnPair hi hj ij
  have t : u.deg r.val + u.deg s.val < 8 := g.2
  rw [l.degreeRow,l.degreeRow] at t
  have := l.row (l.vr hi)
  have := l.row (l.vr hj)
  have := loss_pair F xi xj ij.ne
  omega

lemma Model.thinRule (l : Model F H A R p B V f u)
    (ha : a < 64) (s : Shade F B X (sel f a))
    (cond : u.h = 1 ∧ u.g = 0 ∧ pop (63-a) = 1 ∧ u.thin a = true) : X.card ≤ 2 := by
  obtain ⟨h,g,sz,thin⟩ := cond
  rw [l.draw.count,l.draw.comp ha] at sz
  obtain ⟨v,hv⟩ := card_eq_one.mp sz
  have vv : v ∈ V := sdiff_subset (show v ∈ V \ sel f a by rw [hv];simp)
  have vr := l.vr vv
  have only (x) (hx : x ∈ X) : F.Adj x v ∧ hits F x R = 1 := by
    have ss := l.into s hx
    rw [hv] at ss
    have low := (l.lower x (l.br (s.sub hx))).2
    have e : traceOn F x R = {v} :=
      eq_of_subset_of_card_le ss (by rw [card_singleton]; exact low)
    exact ⟨(mem_trace.mp (show v ∈ traceOn F x R by rw [e];simp)).1,
      (congrArg Finset.card e).trans (card_singleton _)⟩
  have cost : X.card * (hits F v A - 2) ≤ loss F X := by
    refine floor_sum fun x hx => ?_
    have b := disjoint_hits l.tf (only x hx).1 A
    rw [l.width] at b
    have := l.row (l.br (s.sub hx))
    have := (only x hx).2
    omega
  by_contra! big
  have fromX : X.card ≤ hits F v R := card_le_card fun x hx =>
    mem_trace.mpr ⟨(only x hx).1.symm,l.br (s.sub hx)⟩
  have extra := (Nat.mul_le_mul_right _ (show 3 ≤ X.card by omega)).trans cost
  have z := l.thinLoss thin
  have t := lost_at F (show v ∈ V \ sel f a by rw [hv];simp)
  have := loss_split F (l.draw.sub a)
  have := loss_le F s.sub
  have all : loss F B + loss F V = loss F R := by
    rw [← l.partition]
    exact (sum_union l.dis).symm
  have := l.oneGain vr
  have := l.row vr
  have := l.heightH
  have := l.slack
  omega

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

lemma safe_limit {c v a b p y t : ℕ} (le : b ≤ a) (yt : y ≤ t) (tv : t ≤ v)
    (hy : c ≤ (v-y)*a + y*b + p) (ht : t ≤ limit v c a b p) :
    c ≤ (v-t)*a + t*b + p := by
  rw [Nat.sub_mul] at hy ⊢
  have yb := Nat.mul_le_mul_right a (yt.trans tv)
  have tb := Nat.mul_le_mul_right a tv
  have lb := Nat.mul_le_mul_left y le
  by_cases h : b < a
  · rw [limit,if_pos h,Nat.le_div_iff_mul_le (by omega : 0 < a-b),Nat.mul_sub] at ht
    omega
  rw [show b = a by omega] at hy ⊢
  omega

lemma group_bounds {C v x k y p a b s z : ℕ}
    (le : b ≤ a) (size : y ≤ v) (hy : C ≤ (v-y)*a + y*b + (x-k)*s + k*z + p) :
    y ≤ groupLimit C v x k p a b s z ∧
    ∀ t, y ≤ t → t ≤ v → t ≤ groupLimit C v x k p a b s z →
      groupTest C v x k t p a b s z = true := by
  have h : C ≤ (v-y)*a + y*b + ((x-k)*s + k*z + p) := by omega
  refine ⟨up_limit size h,?_⟩
  intro t yt tv ht
  have u := safe_limit le yt tv h ht
  rw [groupTest,decide_eq_true_eq]
  omega

/- For each admissible k the finite check keeps the largest possible y.
   Both weighted group constraints still hold at this maximum. -/
lemma checked_ceiling {C v x k y p a b s z lo hi y₀ y₁ : ℕ} {check : ℕ → ℕ → Bool}
    (le : b ≤ a) (low : lo ≤ k+y) (upper : k+y ≤ hi) (b0 : y₀ ≤ y)
    (b1 : y ≤ y₁) (b2 : y₁ ≤ v)
    (h : C ≤ (v-y)*a + y*b + (x-k)*s + k*z + 0)
    (h' : C ≤ (v-y)*min a 4 + y*min b 4 + (x-k)*min s 4 + k*min z 4 + p)
    (test :
      let t := min (min y₁ (hi-k)) (min (groupLimit C v x k 0 a b s z)
        (groupLimit C v x k p (min a 4) (min b 4) (min s 4) (min z 4)))
      (if k+t ≤ hi && lo ≤ k+t && y₀ ≤ t &&
          groupTest C v x k t 0 a b s z &&
          groupTest C v x k t p (min a 4) (min b 4) (min s 4) (min z 4)
      then check k t else true) = true) :
    ∃ t, y ≤ t ∧ check k t = true := by
  have hy := b1.trans b2
  obtain ⟨u,ok⟩ := group_bounds le hy h
  obtain ⟨u',ok'⟩ := group_bounds (min_le_min le (le_refl 4)) hy h'
  let t := min (min y₁ (hi-k)) (min (groupLimit C v x k 0 a b s z)
    (groupLimit C v x k p (min a 4) (min b 4) (min s 4) (min z 4)))
  have size : y ≤ t := le_min (le_min b1 (by omega)) (le_min u u')
  have tt : t ≤ v := le_trans (min_le_left _ _) ((min_le_left _ _).trans b2)
  have left := ok t size tt (le_trans (min_le_right _ _) (min_le_left _ _))
  have right := ok' t size tt (le_trans (min_le_right _ _) (min_le_right _ _))
  have th : t ≤ hi-k := le_trans (min_le_left _ _) (min_le_right _ _)
  have hi' : k+t ≤ hi := by omega
  have lo' : lo ≤ k+t := by omega
  have good := b0.trans size
  refine ⟨t,size,?_⟩
  dsimp only at test
  rw [if_pos] at test
  · exact test
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨hi',lo'⟩,good⟩,left⟩,right⟩

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

lemma size_inter_diff (X Y : Finset (Fin 23)) : (X ∩ Y).card + (X \ Y).card = X.card := by
  rw [← card_union_of_disjoint (Finset.disjoint_left.mpr
    (fun _ hx hy => (mem_sdiff.mp hy).2 (mem_inter.mp hx).2))]
  congr 1
  ext i
  simp only [mem_union,mem_inter,mem_sdiff]
  tauto

lemma Model.commonRange (l : Model F H A R p B V f u) (ha : a < 64) (hb : b < 64)
    (s : Column F B V X (sel f a)) (t : Column F B V Y (sel f b)) :
    let Z := a ||| b
    let W := 63-Z
    let limK := min (X.card - (if (b &&& u.G.far a) = 0 then 0 else 1))
      (min (u.tot W) (u.width-u.emax Z))
    let hi := if u.h = 1 ∧ u.g = 0 ∧ pop W = 1 ∧ u.thin Z then min limK 2 else limK
    X.card - u.tot (b &&& (63-a)) ≤ (X ∩ Y).card ∧ (X ∩ Y).card ≤ hi := by
  have join : Shade F B (X ∩ Y) (sel f (a ||| b)) := by
    rw [l.draw.uni]; exact s.inter t.toShade
  have e := size_inter_diff X Y
  have r : (X ∩ Y).card ≤ min (X.card - (if (b &&& u.G.far a) = 0 then 0 else 1))
      (min (u.tot (63-(a ||| b))) (u.width-u.emax (a ||| b))) := by
    refine le_min ?_ (le_min ?_ ?_)
    · have := s.diffCost l.draw ha hb t.toShade
      omega
    · rw [l.tot,l.draw.comp (maskOr ha hb)]
      exact l.atLeast join
    rw [l.bCount]
    have := l.emax join
    have := card_split join.sub
    omega
  dsimp only
  constructor
  · rw [l.tot,l.draw.diff _ ha]
    have := t.cost s.toShade
    omega
  split
  next h => exact le_min r (l.thinRule (maskOr ha hb) join h)
  exact r

lemma Model.otherRange (l : Model F H A R p B V f u) (ha : a < 64) (hb : b < 64)
    (s : Column F B V X (sel f a)) (t : Column F B V Y (sel f b)) :
    let v := u.width-X.card
    let w := max (u.peak (a &&& b)) (pop (a &&& b))
    w ≤ v ∧ (if (a &&& u.G.far b) = 0 then 0 else 1) ≤ (Y \ X).card ∧
      (Y \ X).card ≤ min (v-w) (u.tot (a &&& (63-b))) := by
  have join : Shade F B (X ∪ Y) (sel f (a &&& b)) := by
    rw [l.draw.inter]; exact s.union t.toShade
  have e : (X ∪ Y).card = X.card + (Y \ X).card := by
    have := size_inter_diff Y X
    rw [inter_comm] at this
    have := card_union_add_card_inter X Y
    omega
  have a1 := l.peak join
  have a2 := l.small join (l.draw.sub _) (by
    rw [l.draw.inter]; exact free_part s.free inter_subset_left)
  rw [← l.draw.count,l.bCount] at a2
  have a3 := card_split join.sub
  dsimp only
  rw [l.bCount,l.tot,l.draw.diff _ hb]
  exact ⟨by omega,t.diffCost l.draw hb ha s.toShade,le_min (by omega) (s.cost t.toShade)⟩

lemma Model.second (l : Model F H A R p B V f u)
    {r : Slot} {check : ℕ → ℕ → Bool} (hd : d.s < 64) (hr : r.J < 64)
    (s : Column F B V X (sel f d.s)) (t : Column F B V Y (sel f r.J)) (x : d.x = X.card)
    (low : r.lo ≤ Y.card) (high : Y.card ≤ r.hi) (ok : secondCheck u d r check = true) :
    ∃ n, (Y \ X).card ≤ n ∧ check (X ∩ Y).card n = true := by
  obtain ⟨k₀,k₁⟩ := l.commonRange hd hr s t
  obtain ⟨wv,y₀,y₁⟩ := l.otherRange hd hr s t
  rw [secondCheck,x] at ok
  dsimp only at ok
  rw [if_neg (not_lt.mpr wv),List.all_eq_true] at ok
  have step := ok (X ∩ Y).card (List.mem_range'_1.mpr ⟨k₀,by omega⟩)
  have size := size_inter_diff Y X
  rw [inter_comm] at size
  rw [← size] at low high
  exact checked_ceiling (Diagram.valid_bound l.valid hr).1 low high y₀ y₁
    (le_trans (min_le_left _ _) (Nat.sub_le _ _))
    (l.fourLoads false hd hr s.toShade t.toShade)
    (l.fourLoads true hd hr s.toShade t.toShade) step

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

lemma Model.maxMass (l : Model F H A R p B V f u) (ha : a < 64)
    (s : Shade F B X (sel f a)) : mass F X R ≤ X.card * u.G.av a :=
  l.load false ha s

lemma Model.maxFour (l : Model F H A R p B V f u) (s : X ⊆ B) :
    mass F X R ≤ 4 * X.card + u.extra := by
  have z : surplus F R X ≤ u.extra := le_trans (sum_sub_le s) l.extraB
  have k : mass F X R ≤ ∑ i ∈ X, (4 + (hits F i R - 4)) :=
    sum_le_sum fun _ _ => by omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm] at k
  exact k.trans (Nat.add_le_add_left z _)

lemma Model.routeMin (l : Model F H A R p B V f u) (s : X ⊆ B) :
    let v := u.width-X.card
    max X.card (max (u.total - v * u.G.av 0) (u.total - (4*v+u.extra))) ≤ mass F X R := by
  have t : X.card * 1 ≤ mass F X R := floor_sum fun i hi => (l.lower i (l.br (s hi))).2
  have u1 : mass F (B \ X) R ≤ (B \ X).card * u.G.av 0 :=
    l.baseLoad false sdiff_subset
  have u2 := l.maxFour (sdiff_subset : B \ X ⊆ B)
  rw [card_sdiff_of_subset s,← l.bCount] at u1 u2
  have z := msplit F R s
  rw [← l.cCount.2] at z
  dsimp only
  omega

lemma Model.routeMax (l : Model F H A R p B V f u) (ha : a < 64)
    (s : Shade F B X (sel f a)) (b : ℕ) :
    mass F X (sel f b) ≤ min (min (X.card * u.G.av a) (4*X.card+u.extra))
      (dot (b &&& (63-a)) (fun i => min X.card (u.col i))) := by
  have h : mass F X (sel f b) ≤ mass F X R :=
    sum_le_sum fun _ _ => hit_mono _ ((l.draw.sub b).trans l.vr)
  refine le_min (le_min (h.trans (l.maxMass ha s)) (h.trans (l.maxFour s.sub))) ?_
  have eq : mass F X (sel f b) = mass F X (sel f b \ sel f a) := by
    refine sum_congr rfl fun x hx => ?_
    have t : traceOn F x (sel f b) = traceOn F x (sel f b \ sel f a) := by
      ext i
      simp only [mem_trace,mem_sdiff]
      have h := s.avoid x hx i
      tauto
    exact congrArg Finset.card t
  rw [eq,sym_mass,
    l.draw.sum _ (fun i => min X.card (hits F i B)) _ (by intro i; rw [l.vector]),l.draw.diff _ ha]
  exact sum_le_sum fun i _ => le_min (hits_le _ _ _) (hit_mono F s.sub)

lemma Model.routeOut (l : Model F H A R p B V f u) (s : X ⊆ B) (ha : a < 64)
    (hb : b < 64) :
    dot (63-(a ||| b)) (fun i => u.col i - (u.width-X.card)) + mass F X (sel f b) ≤
      mass F X R := by
  have sub : V \ (sel f a ∪ sel f b) ⊆ R \ sel f b := by
    intro i hi
    obtain ⟨iv,no⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨l.vr iv,fun ib => no (mem_union_right _ ib)⟩
  have w : (∑ i ∈ V \ (sel f a ∪ sel f b), (hits F i B - (u.width-X.card))) ≤
      mass F (V \ (sel f a ∪ sel f b)) X := by
    refine sum_le_sum fun i _ => ?_
    have := intersect_add F i s
    have d := hits_le F i (B \ X)
    rw [card_sdiff_of_subset s,← l.bCount] at d
    omega
  rw [l.draw.sum _ (fun i => hits F i B - (u.width-X.card)) _ (by intro i; rw [l.vector]),
      l.draw.comp (maskOr ha hb),l.draw.uni]
  have z := msplit' F X ((l.draw.sub b).trans l.vr)
  rw [sym_mass F X (R \ sel f b)] at z
  have t : mass F (V \ (sel f a ∪ sel f b)) X ≤ mass F (R \ sel f b) X := sum_sub_le sub
  omega

lemma increaseCut (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (s : X ⊆ R) (t : T ⊆ R)
    (free : indep F X) (dis : Disjoint T X) :
    mass F (T ∪ X) (R \ (T ∪ X)) + 2 * mass F X T = mass F T (R \ T) + mass F X R := by
  have a := msplit' F (T ∪ X) (union_subset t s)
  rw [edge_split F dis,mass_zero F free,sym_mass F T X,mass_join F dis R] at a
  have := msplit' F T t
  omega

lemma route_bound {a w z m c t r : ℕ} (a1 : w ≤ r) (a2 : t ≤ a) (a3 : z+t ≤ r)
    (eq : c+2*t = m+r) : m + max w (z+a) - 2*a ≤ c := by omega

lemma Model.route (l : Model F H A R p B V f u) (hd : d.s < 64)
    (s : Shade F B X (sel f d.s)) (x : d.x = X.card) (hb : b < 64) :
    u.crossing d b ≤ mass F (sel f b ∪ X) (R \ (sel f b ∪ X)) := by
  rw [Board.crossing,x,l.cross hb]
  have a := l.routeMin s.sub
  have w := l.routeMax hd s b
  have z := l.routeOut s.sub hd hb
  have eq := increaseCut F (s.sub.trans l.br) ((l.draw.sub b).trans l.vr)
    (free_part l.toPanel.free s.sub) (l.dis.symm.mono (l.draw.sub b) s.sub)
  exact route_bound a w z eq

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

variable {M : Fin 23 → ℕ}

lemma side_lt (tag : ℕ) : side tag < 64 := lt_of_le_of_lt Nat.and_le_right (by decide : 63 < 64)

lemma Model.window (l : Model F H A R p B V f u) (c : Aligned F V f M) (q : Fin 23)
    (a : ℕ) : pop (M q &&& a) = hits F q (sel f a) := by
  rw [l.draw.count,l.draw.inter,(c q).2]
  congr 1
  ext i
  simp only [mem_inter]
  have z : i ∈ sel f a → i ∈ V := fun hi => l.draw.sub a hi
  tauto

lemma Model.avoidTotal (l : Model F H A R p B V f u) (c : Aligned F V f M)
    (i : Fin 6) : 1 + u.deg i.val ≤ ∑ q ∈ A, (1 - bit (M q) i.val) := by
  have v := l.vr (l.draw.mem i)
  have eql : (∑ q ∈ A, bit (M q) i.val) = hits F (f i) A := by
    have e : (A.filter fun q => bit (M q) i.val = 1) = traceOn F (f i) A := by
      ext q
      rw [mem_filter,← l.draw.atBit,(c q).2,mem_trace,mem_trace]
      simp only [l.draw.mem,true_and,F.adj_comm q (f i),and_comm]
    change _ = (traceOn F (f i) A).card
    rw [← e,← sum_top]
    refine sum_congr rfl fun q _ => ?_
    have := bit_low (M q) i.val
    split <;> omega
  have sz : (∑ q ∈ A, (1 - bit (M q) i.val)) + (∑ q ∈ A, bit (M q) i.val) = 9 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _q ∈ A, 1 := sum_congr rfl fun q _ => Nat.sub_add_cancel (bit_low _ _)
      _ = 9 := by simp [l.width]
  rw [l.degreeRow]
  have := l.row v
  have := l.low v
  omega

lemma Model.invoice (l : Model F H A R p B V f u) (sub : T ⊆ R)
    (rev : Bool) :
    mass F T (R \ T) ≤ u.g + ∑ q ∈ A,
      feeAt u.h rev (hits F q T) (hits F q (R \ T)) := by
  rw [l.heightH]
  cases rev
  · exact l.cut sub
  have h := l.cut (sdiff_subset : R \ T ⊆ R)
  have a : R \ (R \ T) = T := by
    ext x
    have sz : x ∈ T → x ∈ R := fun t => sub t
    simp only [mem_sdiff]
    tauto
  unfold bill fee at h
  rw [a,sym_mass] at h
  exact h

lemma Model.payBasic (l : Model F H A R p B V f u) (c : Aligned F V f M)
    (sub : X ⊆ B) (ha : a < 64) (rev : Bool) :
    u.cross a ≤ u.g + ∑ q ∈ A,
      feeAt u.h rev (pop (M q &&& a))
        (pop (M q)-pop (M q &&& a)+hits F q X+hits F q (B \ X)) := by
  rw [l.cross ha]
  have rt := (l.draw.sub a).trans l.vr
  apply le_trans (l.invoice rt rev)
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [l.window c,l.colSize c]
  congr 1
  have := l.rowSplit q
  have := intersect_add F q sub
  have := intersect_add F q rt
  have w := hit_mono F (x := q) (l.draw.sub a)
  omega

lemma Model.payMore (l : Model F H A R p B V f u) (c : Aligned F V f M)
    (hd : d.s < 64) (s : Shade F B X (sel f d.s)) (x : d.x = X.card)
    (ha : a < 64) (rev : Bool) :
    u.crossing d a ≤ u.g + ∑ q ∈ A,
      feeAt u.h rev (pop (M q &&& a)+hits F q X)
        (pop (M q)-pop (M q &&& a)+hits F q (B \ X)) := by
  have rt := union_subset ((l.draw.sub a).trans l.vr) (s.sub.trans l.br)
  apply le_trans (l.route hd s x ha)
  apply le_trans (l.invoice rt rev)
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun q _ => ?_
  have eq := hit_join F q (l.dis.symm.mono (l.draw.sub a) s.sub)
  rw [l.window c,l.colSize c,eq]
  congr 1
  have := l.rowSplit q
  have := intersect_add F q s.sub
  have := intersect_add F q rt
  have w := hit_mono F (x := q) (l.draw.sub a)
  omega

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

variable {M : Fin 23 → ℕ}

lemma Model.chargeAt (l : Model F H A R p B V f u) (c : Aligned F V f M)
    (hd : d.s < 64) (s : Shade F B X (sel f d.s)) (x : d.x = X.card) (tag : ℕ) :
    u.target d tag ≤ u.credit tag + ∑ q ∈ A, term u.h d tag (M q)
      (hits F q X) (hits F q (B \ X)) := by
  by_cases z : tag = 0
  · subst tag
    simp only [Board.target,Board.credit,term,if_true,l.heightH]
    have b : (∑ q ∈ A, (pop (M q)+hits F q X+hits F q (B \ X))) = mass F A R := by
      refine sum_congr rfl fun q _ => ?_
      rw [l.colSize c]
      have := intersect_add F q s.sub
      have := l.rowSplit q
      omega
    rw [b]
    have := l.lowerTotal
    omega
  by_cases o : tag = 1
  · simp only [Board.target,Board.credit,term,if_neg z,if_pos o,l.heightH,l.colSize c]
    change 48 ≤ 24 + H.card + u.e + mass F A V
    have := l.lowerTotal
    omega
  by_cases m : tag < 8
  · simp only [Board.target,Board.credit,term,if_neg z,if_neg o,if_pos m,zero_add]
    exact l.avoidTotal c ⟨tag-2,by omega⟩
  by_cases b : takeX d tag = true
  · simp only [Board.target,Board.credit,term,if_neg z,if_neg o,if_neg m,if_pos b]
    exact l.payMore c hd s x (side_lt tag) (flip tag)
  simp only [Board.target,Board.credit,term,if_neg z,if_neg o,if_neg m,if_neg b]
  exact l.payBasic c s.sub (side_lt tag) (flip tag)

lemma combine (L : Weights) (T C : ℕ → ℕ) (f : Fin 23 → ℕ → ℕ)
    (le : ∀ i, T i ≤ C i + ∑ q ∈ A, f q i) :
    weighted L T ≤ weighted L C + ∑ q ∈ A, weighted L (f q) := by
  induction L with
  | nil => simp [weighted]
  | cons iw L ih =>
    have h := Nat.mul_le_mul_left iw.2 (le iw.1)
    rw [Nat.mul_add,mul_sum] at h
    simp only [weighted,List.map_cons,List.sum_cons,sum_add_distrib] at ih ⊢
    omega

lemma Model.balanceSheet (l : Model F H A R p B V f u) (c : Aligned F V f M)
    (hd : d.s < 64) (s : Shade F B X (sel f d.s)) (x : d.x = X.card) (L : Weights) :
    weighted L (u.target d) ≤ weighted L u.credit +
      ∑ q ∈ A, score u.h d L (M q) (hits F q X) (hits F q (B \ X)) := by
  exact combine L _ _ (fun q tag => term u.h d tag (M q) (hits F q X) (hits F q (B \ X)))
    (l.chargeAt c hd s x)

lemma term_grows (d : Focus) {i j k y y' h : ℕ} (le : y ≤ y') :
    term h d i j k y ≤ term h d i j k y' := by
  unfold term
  split
  · omega
  split
  · exact le_rfl
  split
  · exact le_rfl
  dsimp only
  unfold feeAt
  split <;> split <;> omega

lemma score_grows (L : Weights) {j k y y' h : ℕ} (le : y ≤ y') (d : Focus) :
    score h d L j k y ≤ score h d L j k y' := by
  induction L with
  | nil => exact le_rfl
  | cons iw L ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left iw.2 (term_grows d (i := iw.1) le)) ih

lemma accept_smaller {h j k y y' cost due : ℕ} {L : Weights} (le : y ≤ y')
    (ok : accepted h d L cost due j k y' = true) :
    cost + multiplier d * score h d L j k y < due := by
  rw [accepted,decide_eq_true_eq] at ok
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (score_grows L le d)) _) ok

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

variable {M : Fin 23 → ℕ} {L : List Slot} {cw : Weights}

lemma two_parts (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (q : Fin 23) (s : X ⊆ B) :
    (X ∩ traceOn F q B).card = hits F q X ∧
    (traceOn F q B \ X).card = hits F q (B \ X) := by
  have t : X ∩ traceOn F q B = traceOn F q X := by
    ext i
    have h : i ∈ X → i ∈ B := fun z => s z
    simp only [mem_inter]
    tauto
  have a : traceOn F q B \ X = traceOn F q (B \ X) := by
    ext i
    simp only [mem_sdiff,mem_inter,and_assoc]
  exact ⟨congrArg Finset.card t,congrArg Finset.card a⟩

lemma Model.perTest (l : Model F H A R p B V f u) (c : Aligned F V f M)
    (hd : d.s < 64) (xs : X ⊆ B) (dx : d.x = X.card)
    (col : d.active = true → Column F B V X (sel f d.s))
    (cv : Covered F A B p M L) (test : single u L d cw = true) (hq : q ∈ A.erase p) :
    amount u d cw + multiplier d *
      score u.h d cw (M q) (hits F q X) (hits F q (B \ X)) < weighted cw (u.target d) := by
  obtain ⟨r,hr,eq,low,hi⟩ := cv q hq
  have both := List.all_eq_true.mp test r hr
  rw [Bool.and_eq_true] at both
  have t := both.1
  dsimp only [rowTest] at t
  by_cases on : d.active = true
  · rw [if_pos on] at t
    have lt := (c q).1
    have hc := l.column c (mem_erase.mp hq).2
    rw [← eq] at lt hc ⊢
    obtain ⟨n,h1,h2⟩ := l.second hd lt (col on) hc dx low hi t
    obtain ⟨a,b⟩ := two_parts F q xs
    rw [b] at h1
    rw [a] at h2
    exact accept_smaller h1 h2
  rw [if_neg on,eq] at t
  have z : X = ∅ := by
    rw [Focus.active,decide_eq_true_eq,dx] at on
    exact card_eq_zero.mp (by omega)
  rw [z,sdiff_empty,show hits F q ∅ = 0 by simp [hits]]
  exact accept_smaller hi t

lemma no_average {c t n : ℕ} {w : Fin 23 → ℕ} (size : T.card = n) (pos : 0 < n)
    (low : t ≤ c + ∑ q ∈ T, w q) (high : ∀ q ∈ T, c + n * w q < t) : False := by
  have a : (∑ q ∈ T, (c + n * w q)) < ∑ _q ∈ T, t :=
    sum_lt_sum_of_nonempty (card_pos.mp (by omega)) high
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,size,← mul_sum,
    ← Nat.mul_add] at a
  exact not_lt.mpr (Nat.mul_le_mul_left n low) a

lemma Model.anchor (l : Model F H A R p B V f u) (c : Aligned F V f M)
    (hd : d.s < 64) (s : Shade F B X (sel f d.s)) (x : d.x = X.card) (cw : Weights) :
    weighted cw (u.target d) ≤ weighted cw u.credit +
      score u.h d cw 0 d.x (u.width-d.x) +
      ∑ q ∈ A.erase p, score u.h d cw (M q) (hits F q X) (hits F q (B \ X)) := by
  have a := l.balanceSheet c hd s x cw
  have h (T) (sub : T ⊆ B) : hits F p T = T.card := by
    refine full_hits.mpr fun i hi => ?_
    have t := sub hi
    rw [l.base] at t
    exact (mem_trace.mp t).1
  rw [← add_sum_erase _ _ l.pc.1,l.zero c,h X s.sub,h _ sdiff_subset,card_sdiff_of_subset s.sub,
    ← l.bCount,← x,← add_assoc] at a
  exact a

lemma Model.last (l : Model F H A R p B V f u) (c : Aligned F V f M)
    (hd : d.s < 64) (cv : Covered F A B p M L)
    (test : single u L d cw = true) (off : ¬d.active = true) : False := by
  have z : d.x = (∅ : Finset (Fin 23)).card := by
    rw [Focus.active,decide_eq_true_eq] at off
    rw [card_empty]; omega
  have s : Shade F B ∅ (sel f d.s) := ⟨empty_subset _,by simp⟩
  have a := l.anchor c hd s z cw
  have high := fun q hq => l.perTest c hd s.sub z (fun t => (off t).elim) cv test (q := q) hq
  simp only [amount,if_neg off,add_zero] at high
  exact no_average (by rw [card_erase_of_mem l.pc.1,l.width,multiplier,if_neg off] :
    (A.erase p).card = multiplier d) (by unfold multiplier;split <;> decide) a high

lemma Model.other (l : Model F H A R p B V f u) (c : Aligned F V f M)
    (hd : d.s < 64) (cv : Covered F A B p M L)
    (test : single u L d cw = true) (on : d.active = true)
    (hq : q ∈ A.erase p) (e : M q = d.s) (x : hits F q B = d.x) : False := by
  have s := l.column c (mem_erase.mp hq).2
  rw [e] at s
  have a := l.anchor c hd s.toShade x.symm cw
  have high := fun i (h : i ∈ (A.erase p).erase q) =>
    l.perTest c hd s.sub x.symm (fun _ => s) cv test (mem_erase.mp h).2
  have w : hits F q (traceOn F q B) = d.x := by
    rw [← x]
    exact (full_hits.mpr fun i h => (mem_trace.mp h).1 : hits F q (traceOn F q B) = _)
  have z : hits F q (B \ traceOn F q B) = 0 := by
    have := intersect_add F q s.sub
    omega
  rw [← add_sum_erase _ _ hq,e,w,z,← add_assoc] at a
  simp only [amount,if_pos on] at high
  exact no_average (by rw [card_erase_of_mem hq,card_erase_of_mem l.pc.1,l.width,
      multiplier,if_pos on] :
    ((A.erase p).erase q).card = multiplier d) (by unfold multiplier;split <;> decide) a high

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

variable {M : Fin 23 → ℕ} {L : List Slot} {cw : Weights}

/- An active test excludes every column with this projection at
   the current upper endpoint. Decrement that endpoint and repeat. -/
lemma Model.trim (l : Model F H A R p B V f u) (c : Aligned F V f M)
    (hd : d.s < 64) (cv : Covered F A B p M L)
    (test : single u L d cw = true) (on : d.active = true) :
    Covered F A B p M (after d L) := by
  intro q hq
  obtain ⟨r,hr,eq,lo,hi⟩ := cv q hq
  have x : (reduceSlot d r).lo ≤ hits F q B ∧ hits F q B ≤ (reduceSlot d r).hi ∧
      (reduceSlot d r).J = M q := by
    by_cases same : r.J = d.s
    · have b := List.all_eq_true.mp test r hr
      rw [Bool.and_eq_true] at b
      have lim := b.2
      have lim' : r.hi ≤ d.x := by simpa [on,same] using lim
      have bad := l.other c hd cv test on hq (eq.symm.trans same)
      rw [reduceSlot,if_pos same]
      exact ⟨lo,Nat.le_sub_one_of_lt (lt_of_le_of_ne (hi.trans lim') bad),eq⟩
    rw [reduceSlot,if_neg same]
    exact ⟨lo,hi,eq⟩
  exact ⟨reduceSlot d r,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r,hr,rfl⟩,
    decide_eq_true (x.1.trans x.2.1)⟩,x.2.2,x.1,x.2.1⟩

lemma Model.refute (l : Model F H A R p B V f u) (c : Aligned F V f M)
    (cv : Covered F A B p M L) (data : List ℕ) (valid : test u L data = true) : False := by
  induction data generalizing L with
  | nil => simp [test] at valid
  | cons word more ih =>
    rw [test] at valid
    let d : Focus := ⟨word &&& 63,(word >>> 6) &&& 7⟩
    have lt : d.s < 64 := lt_of_le_of_lt Nat.and_le_right (by decide : 63 < 64)
    by_cases on : d.active = true
    · rw [if_pos on,Bool.and_eq_true] at valid
      exact ih (l.trim c lt cv valid.1 on) valid.2
    rw [if_neg on] at valid
    exact l.last c lt cv valid on

theorem Model.forbidden (l : Model F H A R p B V f u)
    {data : List ℕ} (h : packet u data = true) : False := by
  obtain ⟨M,c⟩ := l.align
  exact l.refute c (l.initial c) _ h

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

/- Order the graph on the six rows by its fifteen possible edges,
   beginning with 01, 02, 12, 03, 13, 23. Break ties using the six
   degrees into B. In both comparisons the largest word wins. -/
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

lemma entry_pack (z : ℕ → ℕ) (h : ∀ i < n, z i < 8) (lt : m < n) :
    entry (pack 8 z n) m = z m := by
  rw [entry,Nat.shiftRight_eq_div_pow,show 7 = 2^3-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,pow_mul]
  exact pack_digit (by decide : 0 < 8) z h lt

def ix (i : ℕ) : Fin 6 := ⟨i%6,Nat.mod_lt _ (by decide)⟩

lemma ix_val (i : Fin 6) : ix i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

def perm (r : ℕ) (i : Fin 6) : Fin 6 := ix (entry r i.val)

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

def first (i : ℕ) : Fin 6 := ix (entry 5664467475309 i)
def nextEnd (i : ℕ) : Fin 6 := ix (entry 70064374428 i)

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

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

def orderC (z : Fin 6 → ℕ) := pack 8 (fun j => z (ix (5-j))) 6

def bias (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (B : Finset (Fin 23))
    (f : Fin 6 → Fin 23) := orderC (fun i => hits F (f i) B)

structure Ranked (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (B V : Finset (Fin 23))
    (f : Fin 6 → Fin 23) : Prop extends Label f V where
  lead : ∀ t, Label t V → tagF F t ≤ tagF F f
  ties : ∀ t, Label t V → tagF F t = tagF F f → bias F B t ≤ bias F B f

lemma ranking (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (B : Finset (Fin 23)) (sz : V.card = 6) : ∃ f, Ranked F B V f := by
  obtain ⟨f,inj,e,_⟩ := rank_set V sz (fun _ => 0)
  let all := (univ : Finset (Fin 6 → Fin 23)).filter fun t => Label t V
  have lab (t : Fin 6 → Fin 23) : t ∈ all ↔ Label t V := by simp [all]
  obtain ⟨w,hw,maxw⟩ := exists_max_image all (tagF F) ⟨f,(lab f).mpr ⟨inj,e⟩⟩
  let best := all.filter fun t => tagF F t = tagF F w
  obtain ⟨s,hs,maxs⟩ := exists_max_image best (bias F B) ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩
  obtain ⟨sl,sw⟩ := mem_filter.mp hs
  refine ⟨s,(lab s).mp sl,?_,?_⟩
  · intro t h
    rw [sw]
    exact maxw t ((lab t).mpr h)
  intro t h tie
  exact maxs _ (mem_filter.mpr ⟨(lab t).mpr h,tie.trans sw⟩)

def mappedTag (n r : ℕ) :=
  pack 2 (fun k => atEdge n (perm r (first k)) (perm r (nextEnd k))) 15

lemma mapped_eq (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (f : Fin 6 → Fin 23) (r : ℕ) :
    mappedTag (tagF F f) r = tagF F (f ∘ perm r) := by
  simp only [mappedTag,atEdge_eq]
  rfl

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

lemma Ranked.top (l : Ranked F B V f) (m : Minor F f a) {r : ℕ}
    (h : goodPerm r = true) : mappedTag a r ≤ tagF F f := by
  apply le_trans _ (l.lead _ (perm_label l.toLabel h))
  unfold mappedTag tagF
  exact pack_mono fun i _ => m _ _

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

lemma dot_le {y z : ℕ → ℕ} (a : ℕ) (h : ∀ i : Fin 6, y i.val ≤ z i.val) :
    dot a y ≤ dot a z := by
  rw [dot_sum,dot_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)

def crossSmall (n s : ℕ) :=
  dot s (fun i => dot (63-s) (fun j => atEdge n (ix i) (ix j)))

lemma Minor.hitsLE (h : Minor F f a) (l : Label f V) (x : Fin 6) (s : ℕ) :
    dot s (fun j => atEdge a x (ix j)) ≤ hits F (f x) (sel f s) := by
  refine le_trans (dot_le (z := fun j => hasEdge F f x (ix j)) s (fun i => h x (ix i.val))) ?_
  rw [l.sum s (fun i => if F.Adj (f x) i then 1 else 0) _ (by intro i;rw [ix_val];rfl),sum_top]
  apply card_le_card
  intro i hi
  obtain ⟨z,e⟩ := mem_filter.mp hi
  exact mem_trace.mpr ⟨e,z⟩

lemma Minor.smallCut (h : Minor F f a) (l : Label f V)
    (w : Panel F H A R g p B V e) (hb : b < 64) :
    crossSmall a b ≤ 4 := by
  apply le_trans _ (w.cuts (l.sub b))
  rw [crossSmall,← l.comp hb]
  refine le_trans (dot_le (z := fun i => hits F (f (ix i)) (sel f (63-b))) b ?_) ?_
  · intro i
    exact h.hitsLE l _ _
  rw [l.sum b (fun x => hits F x (sel f (63-b))) _ (by intro i;rw [ix_val])]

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
   singleton, a triangle, a cut of size five, or a better labelling. -/
def stopAt (tags : List ℕ) (lo span op r : ℕ) : Bool :=
  if op = 0 then span == 1 && tags.contains lo
  else if op = 1 then tri lo r
  else if op = 2 then r < 64 && 4 < crossSmall lo r
  else goodPerm r && lo + span ≤ mappedTag lo r

def atlas (tags : List ℕ) (lo : ℕ) : List ℕ → Bool
  | [] => 32768 ≤ lo
  | code :: more =>
    let span := 2 ^ (code &&& 15)
    lo % span == 0 && stopAt tags lo span ((code >>> 4) &&& 3) (code >>> 6) &&
      atlas tags (lo+span) more

lemma Ranked.stop (l : Ranked F B V f) (w : Panel F H A R g p B V e)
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
  · exact (m.noTri w.tf h).elim
  split at h
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact False.elim ((not_lt.mpr (m.smallCut l.toLabel w h.1)) h.2)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact False.elim (not_lt.mpr (h.2.trans (l.top m h.1)) hi)

lemma Ranked.covered (l : Ranked F B V f) (w : Panel F H A R g p B V e)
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
    · exact l.stop w tags _ _ _ _ valid.1.1 valid.1.2 low h
    exact ih valid.2 (le_of_not_gt h)

end Six

namespace Six

def forms := [0,16384,16896,16897,24576,24608,24610,25600,25601,25664,25696,26112,26624,26625,26752,26880]

set_option maxHeartbeats 9000000 in
lemma examined : atlas forms 0
   [0,11412016,9806385,9806386,9806387,9806388,11612725,11412022,11412023,11412024,
    11637817,11612730,11612731,11640956,11637821,0,11412016,9806385,9806386,9806387,
    9806388,11612725,11412022,11412023,11412024,0,0,9806385,9806386,9806387,
    9806388,11612725,11568822,11412023,11412024,11612730,11612731,11640956,0,11412016,
    9806385,9806386,9806387,9806388,0,11412016,0,14672,9806386,9806387,
    9806388,11412022,11412023,11412024,11637817,0,0,9806385,9806386,9806387,
    9806388,11612277,0,1632,1633,418,419,1636,0,1120,
    609,418,419,612,11612279,11412024,0,1440,609,418,
    419,612,613,422,423,616,0,0,9806385,9806386,
    9806387,9806388,11612725,11637814,0,1120,929,930,931,1124,
    933,934,0,1952,1953,1954,1955,100,1813,1302,
    791,1241,730,668] = true := by decide +kernel

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

/- Each shape stores a drawing, its number of edges and some
   permutations preserving it. The list need not be exhaustive. -/
structure Shape where
  tag : ℕ
  G : Diagram
  e : ℕ
  rotations : List ℕ

def Shape.valid (s : Shape) : Bool :=
  s.G.valid && s.G.weight 63 == 2*s.e &&
  decide (∀ i j : Fin 6, atEdge s.tag i j = bit (s.G.row i.val) j.val) &&
  s.rotations.all fun r => goodPerm r && mappedTag s.tag r == s.tag

def Shape.board (s : Shape) (h g c : ℕ) : Board := ⟨s.G,h,g,s.e,c⟩

def Shape.key (h g c : ℕ) := h+4*g+32*c

def Shape.read (s : Shape) (k : ℕ) := s.board (k%4) (k/4%8) (k/32)

lemma Shape.decode (s : Shape) {h c : ℕ} (hh : h ≤ 2) (hg : g ≤ 6) :
    s.read (Shape.key h g c) = s.board h g c := by
  rw [Shape.read,Shape.key]
  congr 1 <;> omega

lemma Draw.weight (l : Draw F f V G) : G.weight 63 = mass F V V := by
  rw [Diagram.weight,l.sum 63 (fun x => hits F x V) _ (by intro i;rw [l.count,l.nb]),l.full]

lemma Shape.drawing {s : Shape} (good : s.valid = true) (lab : Label f V)
    (tag : tagF F f = s.tag) : Draw F f V s.G := by
  rw [Shape.valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at good
  refine ⟨lab,fun i j => ?_⟩
  rw [← good.1.2 i j,← tag,atEdge_eq]
  simp [hasEdge]

lemma Shape.realize {s : Shape} (good : s.valid = true) (lab : Label f V)
    (tag : tagF F f = s.tag) (w : Panel F H A R g p B V e) :
    ∃ c, Model F H A R p B V f (s.board H.card g c) := by
  have t := Shape.drawing good lab tag
  simp only [Shape.valid,Bool.and_eq_true,beq_iff_eq] at good
  have e1 := t.weight
  have e2 := w.edges.2
  have e3 := good.1.1.2
  have eq : e = s.e := by omega
  subst e
  let c := fun j => hits F (f (ix j)) B
  have lt (i) (_ : i < 6) : c i < 8 := by
    have := w.bsize
    have := w.start
    exact lt_of_le_of_lt (hits_le _ _ _) (by omega)
  refine ⟨pack 8 c 6,w,t,good.1.1.1,rfl,?_⟩
  intro i
  change entry (pack 8 c 6) i.val = _
  rw [entry_pack c lt i.isLt]
  simp only [c,ix_val]

lemma Shape.symmetry {s : Shape} (good : s.valid = true) (rank : Ranked F B V f)
    (tag : tagF F f = s.tag) {r : ℕ} (hr : r ∈ s.rotations) :
    orderC (fun i => hits F (f (perm r i)) B) ≤ orderC (fun i => hits F (f i) B) := by
  rw [Shape.valid,Bool.and_eq_true] at good
  have w := List.all_eq_true.mp good.2 r hr
  rw [Bool.and_eq_true,beq_iff_eq,← tag,mapped_eq] at w
  exact rank.ties _ (perm_label rank.toLabel w.1) w.2

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

/- Intervals for the six degrees. Each split divides one coordinate
   at an integer threshold. A leaf either gives a key or proves
   the current bounds incompatible with one of the graph inequalities. -/
structure Box where
  lo : ℕ → ℕ
  hi : ℕ → ℕ

def Box.lower (t : Box) (i k : ℕ) : Box :=
  ⟨t.lo,fun j => if j = i then k else t.hi j⟩

def Box.upper (t : Box) (i k : ℕ) : Box :=
  ⟨fun j => if j = i then k+1 else t.lo j,t.hi⟩

def Box.fits (t : Box) (u : Board) :=
  ∀ i : Fin 6, t.lo i.val ≤ u.col i.val ∧ u.col i.val ≤ t.hi i.val

def Board.plausible (u : Board) : Bool :=
  u.total ≤ min (u.width * u.G.av 0) (4*u.width + u.g/2) &&
    2*u.total + (8-2*u.h) ≤ 8*u.width + u.g

def Board.startBox (u : Board) : Box :=
  ⟨fun _ => 1, fun i => min (4+u.g/2) u.width - pop (u.G.row i)⟩

lemma Model.plausible (l : Model F H A R p B V f u) : u.plausible = true := by
  have t := l.baseLoad false (Subset.refl B)
  change mass F B R ≤ B.card * u.G.av 0 at t
  have y := l.weight l.br l.toPanel.free
  rw [Board.plausible,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    l.bCount,l.heightH,l.cCount.1]
  exact ⟨by rw [l.values.1];exact le_min t y,l.press⟩

lemma Model.startBox (l : Model F H A R p B V f u) : u.startBox.fits u := by
  intro i
  have t := l.draw.mem i
  have r := l.vr t
  have w := l.oneGain r
  have m := l.low r
  have b := l.rowBound (f i)
  have e := l.degreeRow i
  unfold Board.deg at e
  simp only [Board.startBox,l.bCount]
  exact ⟨by rw [l.vector]; exact l.positive t,by omega⟩

lemma Box.split {t : Box} (h : t.fits u) (i k : ℕ) :
    (t.lower i k).fits u ∨ (t.upper i k).fits u := by
  by_cases le : u.col i ≤ k
  · left
    intro j
    refine ⟨(h j).1,?_⟩
    simp only [lower]
    split
    next eq => rwa [eq]
    exact (h j).2
  right
  intro j
  refine ⟨?_,(h j).2⟩
  simp only [upper]
  split
  next eq => rw [eq]; omega
  exact (h j).1

lemma Model.sumC (l : Model F H A R p B V f u) : dot 63 u.col = u.total := by
  change u.tot 63 = _
  rw [l.tot,l.draw.full,l.cCount.1]

def excessAt (G : Diagram) (a : ℕ) (c : ℕ → ℕ) :=
  dot a (fun i => c i + pop (G.row i) - 4)

lemma Model.capExcess (l : Model F H A R p B V f u) (ha : u.G.free a = true) :
    excessAt u.G a u.col ≤ u.g/2 := by
  rw [excessAt,l.draw.sum a (fun i => hits F i R - 4) _ (by
    intro i
    change _ = u.deg i.val - 4
    rw [l.degreeRow])]
  have t := l.excess ((l.draw.sub a).trans l.vr) ((l.draw.free a).mp ha)
  unfold surplus at t
  omega

lemma Model.bothExcess (l : Model F H A R p B V f u) (ha : u.G.free a = true)
    {t : Box} (b : t.fits u) :
    excessAt u.G a t.lo ≤ u.g/2 ∧
    u.total + excessAt u.G a t.hi ≤ dot 63 t.hi + u.g/2 := by
  have w := l.capExcess ha
  have e : dot 63 u.col + excessAt u.G a t.hi ≤ dot 63 t.hi + excessAt u.G a u.col := by
    unfold excessAt
    rw [dot_sum,dot_sum,dot_sum,dot_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hi := (b i).2
    have ones : ∀ i : Fin 6, bit 63 i.val = 1 := by decide +kernel
    have z := bit_low a i.val
    rw [ones,one_mul,one_mul]
    rcases (show bit a i.val = 0 ∨ bit a i.val = 1 by omega) with x|x <;>
      rw [x] <;> simp only [zero_mul,one_mul] <;> omega
  rw [l.sumC] at e
  refine ⟨le_trans (dot_le _ ?_) w,by omega⟩
  intro i
  exact Nat.sub_le_sub_right (Nat.add_le_add_right (b i).1 _) _

lemma Model.edgeCheck (l : Model F H A R p B V f u) {t : Box} (b : t.fits u)
    {i j : Fin 6} (adj : bit (u.G.row i.val) j.val = 1) :
    t.lo i.val + t.lo j.val ≤ u.width ∧
    u.g+4 ≤ t.hi i.val + t.hi j.val + pop (u.G.row i.val) + pop (u.G.row j.val) + u.h := by
  have a := (l.draw.adj i j).mpr adj
  have m := l.short (l.draw.mem i) (l.draw.mem j) a
  rw [← l.degreeRow,← l.degreeRow,← l.heightH,Board.deg,Board.deg] at m
  have y := disjoint_hits l.tf a B
  rw [← l.vector,← l.vector,← l.bCount] at y
  have := b i
  have := b j
  omega

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

def Box.exactKey (t : Box) (h g : ℕ) (keys : List ℕ) : Bool :=
  decide (∀ i : Fin 6, t.lo i.val = t.hi i.val) &&
    keys.contains (Shape.key h g (pack 8 t.lo 6))

def invalidEdge (u : Board) (t : Box) (n : ℕ) : Bool :=
  let i := (ix (n / 8)).val
  let j := (ix (n % 8)).val
  bit (u.G.row i) j == 1 &&
    (u.width < t.lo i + t.lo j ||
     t.hi i + t.hi j + pop (u.G.row i) + pop (u.G.row j) + u.h < u.g+4)

def invalidGain (u : Board) (t : Box) (n : ℕ) : Bool :=
  let a := n &&& 63
  u.G.free a && (if n < 128 then u.g/2 < excessAt u.G a t.lo
    else dot 63 t.hi + u.g/2 < u.total + excessAt u.G a t.hi)

def rotated (s : Shape) (t : Box) (r : ℕ) : Bool :=
  s.rotations.contains r &&
    orderC (fun i => t.hi i.val) < orderC (fun i => t.lo (perm r i).val)

def closeBox (s : Shape) (keys : List ℕ) (h g : ℕ) (t : Box) (n : ℕ) : Bool :=
  let u := s.board h g 0
  if n = 0 then t.exactKey h g keys
  else if n = 1 then u.total < dot 63 t.lo
  else if n = 2 then dot 63 t.hi < u.total
  else if n < 64 then invalidEdge u t (n-3)
  else if n < 192 then invalidGain u t n
  else rotated s t (n-256)

/- Read the binary trees in preorder. Commands 192 through 255
   split a coordinate, all others must justify a leaf. -/
def walk (s : Shape) (keys : List ℕ) (h g : ℕ) (jobs : List Box) : List ℕ → Bool
  | [] => jobs.isEmpty
  | n :: ns =>
    match jobs with
    | [] => false
    | t :: ts =>
      if 192 ≤ n ∧ n < 256 then
        let i := (n-192)/8
        let k := n%8
        walk s keys h g (t.lower i k :: t.upper i k :: ts) ns
      else closeBox s keys h g t n && walk s keys h g ts ns

def scan (s : Shape) (keys : List ℕ) (trees : List (List ℕ)) : Bool :=
  s.valid && (List.range' 1 2).all fun h =>
    (List.range (5+h)).all fun g =>
      let u := s.board h g 0
      if u.plausible then
        walk s keys h g [u.startBox] (trees[(h-1)*6+g]?.getD [])
      else true

def batch (s : Shape) (keys : List ℕ) (data : List (List ℕ)) : Bool :=
  match keys,data with
  | [],[] => true
  | k :: ks,v :: vs => packet (s.read k) v && batch s ks vs
  | _,_ => false

def Denied (s : Shape) (keys : List ℕ) : Prop :=
  ∀ k ∈ keys, ∀ {F : SimpleGraph (Fin 23)} [DecidableRel F.Adj] {H A R p B V f},
    ¬ Model F H A R p B V f (s.read k)

def Solved (n : ℕ) : Prop :=
  ∀ {F : SimpleGraph (Fin 23)} [DecidableRel F.Adj] {H A R g p B V e f},
    Panel F H A R g p B V e → Ranked F B V f → tagF F f = n → False

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

variable {s : Shape} {t : Box} {h c : ℕ} {keys : List ℕ}

lemma batch_proves {data : List (List ℕ)} (b : batch s keys data = true) : Denied s keys := by
  induction keys generalizing data with
  | nil => intro k hk; simp at hk
  | cons k ks ih =>
    cases data with
    | nil => simp [batch] at b
    | cons v vs =>
      rw [batch,Bool.and_eq_true] at b
      intro i hi F inst H A R p B V f l
      rcases List.mem_cons.mp hi with rfl|e
      · exact l.forbidden b.1
      exact ih b.2 _ e l

lemma Denied.join {xs ys : List ℕ} (a : Denied s xs) (b : Denied s ys) :
    Denied s (xs ++ ys) := by
  intro i hi F inst H A R p B V f l
  rcases List.mem_append.mp hi with x|y
  · exact a i x l
  exact b i y l

lemma Model.wordBound (l : Model F H A R p B V f u) (i : Fin 6) : u.col i.val < 8 := by
  rw [l.vector]
  have := l.bsize
  have := l.start
  exact lt_of_le_of_lt (hits_le _ _ _) (by omega)

lemma Box.notKey (l : Model F H A R p B V f (s.board h g c))
    (fit : t.fits (s.board h g c)) (d : Denied s keys)
    (test : t.exactKey h g keys = true) : False := by
  rw [Box.exactKey,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at test
  have hh : h ≤ 2 := by
    have a : h = H.card := l.heightH
    have := l.oneOrTwo
    omega
  have hg : g ≤ 6 := by
    have a : h = H.card := l.heightH
    have w : g + loss F R ≤ 4 + H.card := l.slack.1
    omega
  have lo (i : Fin 6) : t.lo i.val = (s.board h g c).col i.val :=
    le_antisymm (fit i).1 ((fit i).2.trans (test.1 i).ge)
  have bd (j : ℕ) (hj : j < 6) : t.lo j < 8 :=
    lt_of_eq_of_lt (lo ⟨j,hj⟩) (l.wordBound ⟨j,hj⟩)
  apply d _ test.2 (F := F) (H := H) (A := A) (R := R) (p := p) (B := B) (V := V) (f := f)
  rw [s.decode hh hg]
  refine ⟨l.toPanel,l.draw,l.valid,l.heightH,?_⟩
  intro i
  change entry (pack 8 t.lo 6) i.val = _
  rw [entry_pack _ bd i.isLt,lo,l.vector]

lemma Box.noEdge (l : Model F H A R p B V f u) (fit : t.fits u)
    (bad : invalidEdge u t n = true) : False := by
  simp only [invalidEdge,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq] at bad
  have w := l.edgeCheck fit bad.1
  exact bad.2.elim (not_lt.mpr w.1) (not_lt.mpr w.2)

lemma Box.noGain (l : Model F H A R p B V f u) (fit : t.fits u)
    (bad : invalidGain u t n = true) : False := by
  simp only [invalidGain,Bool.and_eq_true] at bad
  have w := l.bothExcess bad.1 fit
  have h := bad.2
  split at h
  · exact not_lt.mpr w.1 (of_decide_eq_true h)
  exact not_lt.mpr w.2 (of_decide_eq_true h)

lemma order_mono {y z : Fin 6 → ℕ} (h : ∀ i, y i ≤ z i) : orderC y ≤ orderC z :=
  pack_mono fun _ _ => h _

lemma Box.noTurn (l : Model F H A R p B V f u) (fit : t.fits u)
    (good : s.valid = true) (rank : Ranked F B V f) (tag : tagF F f = s.tag)
    (bad : rotated s t n = true) : False := by
  rw [rotated,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at bad
  apply not_lt.mpr _ bad.2
  apply le_trans _ (le_trans (Shape.symmetry good rank tag bad.1) _)
  · apply order_mono
    intro i
    rw [← l.vector]
    exact (fit _).1
  apply order_mono
  intro i
  rw [← l.vector]
  exact (fit _).2

end Six

namespace Six

variable {f : Fin 6 → Fin 23} {G : Diagram} {u : Board} {d : Focus}

variable {s : Shape} {t : Box} {h c : ℕ} {keys : List ℕ}

lemma Box.closed (l : Model F H A R p B V f (s.board h g c))
    (fit : t.fits (s.board h g c)) (d : Denied s keys)
    (good : s.valid = true) (rank : Ranked F B V f) (tag : tagF F f = s.tag)
    (test : closeBox s keys h g t n = true) : False := by
  rw [closeBox] at test
  split at test
  · exact Box.notKey l fit d test
  split at test
  · have a := (dot_le 63 (y := t.lo) (z := (s.board h g c).col) fun i => (fit i).1).trans
      l.sumC.le
    exact not_lt.mpr a (of_decide_eq_true test)
  split at test
  · have a := l.sumC.ge.trans (dot_le 63 (z := t.hi) fun i => (fit i).2)
    exact not_lt.mpr a (of_decide_eq_true test)
  split at test
  · exact Box.noEdge (n := n-3) l fit test
  split at test
  · exact Box.noGain (n := n) l fit test
  exact Box.noTurn l fit good rank tag test

lemma exhausted (l : Model F H A R p B V f (s.board h g c))
    (d : Denied s keys) (good : s.valid = true) (rank : Ranked F B V f)
    (tag : tagF F f = s.tag) {jobs : List Box} {ops : List ℕ}
    (ok : walk s keys h g jobs ops = true) :
    ∀ t ∈ jobs, t.fits (s.board h g c) → False := by
  induction ops generalizing jobs with
  | nil =>
    simp only [walk,List.isEmpty_iff] at ok
    simp [ok]
  | cons n ns ih =>
    cases jobs with
    | nil => simp
    | cons b bs =>
      rw [walk] at ok
      intro t ht fit
      split at ok
      · rcases List.mem_cons.mp ht with eq|tail
        · subst t
          rcases Box.split fit ((n-192)/8) (n%8) with left|right
          · exact ih ok _ (List.mem_cons_self ..) left
          exact ih ok _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) right
        exact ih ok _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)) fit
      rw [Bool.and_eq_true] at ok
      rcases List.mem_cons.mp ht with eq|tail
      · subst t
        exact Box.closed l fit d good rank tag ok.1
      exact ih ok.2 _ tail fit

theorem solveShape {trees : List (List ℕ)} (d : Denied s keys)
    (ok : scan s keys trees = true) : Solved s.tag := by
  intro F inst H A R g p B V e f w rank tag
  rw [scan,Bool.and_eq_true] at ok
  obtain ⟨c,l⟩ := Shape.realize ok.1 rank.toLabel tag w
  have hh : H.card ∈ List.range' 1 2 :=
    List.mem_range'_1.mpr (by have := w.oneOrTwo; omega)
  have hg : g ∈ List.range (5+H.card) := List.mem_range.mpr (by have := w.slack; omega)
  have v := List.all_eq_true.mp (List.all_eq_true.mp ok.2 H.card hh) g hg
  have plausible : (s.board H.card g 0).plausible = true := l.plausible
  rw [if_pos plausible] at v
  exact exhausted l d ok.1 rank tag v _ (List.mem_cons_self ..) l.startBox

lemma solved_cons (hn : Solved n) (hl : ∀ i ∈ keys, Solved i) :
    ∀ i ∈ n :: keys, Solved i := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|e
  · exact hn
  exact hl i e

lemma allPanels (table : ∀ i ∈ forms, Solved i) (w : Panel F H A R g p B V e) : False := by
  obtain ⟨f,l⟩ := ranking F B w.size
  exact table _ (l.covered w examined (Nat.zero_le _)) w l rfl

end Six

lemma Nine.impossible (d : Nine F H A R g) (table : ∀ i ∈ Six.forms, Six.Solved i) :
    False := by
  obtain ⟨p,hp,e⟩ := d.full
  let B := traceOn F p R
  have w : Panel F H A R g p B (R \ B) (leftOver F R g B) :=
    ⟨d,mem_filter.mpr ⟨hp,e⟩,rfl,rfl,rfl⟩
  exact Six.allPanels table w

lemma solveUsing (table : ∀ i ∈ Six.forms, Six.Solved i) :
    OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro F inst H A R ind t g tf lo _ sat _ bad _ _ _ ih up _ _ _ _ cap _
    start stop _ same ia width rest height lower _ total rows _ gains _
  have ha : Disjoint H A := Finset.disjoint_left.mpr fun x hx ax => by
    rw [← same x hx,mem_neighborFinset] at ax
    exact ax.ne rfl
  have small (T) (sub : T ⊆ R) (free : indep F T) : T.card + H.card ≤ 8 := by
    rw [rest] at sub
    apply cap T _ free H (Subset.refl _) (card_pos.mp start)
    · intro i hi x hx a
      have m := (F.mem_neighborFinset x i).mpr a.symm
      rw [same x hx] at m
      exact mem_compl.mp (sub hi) (mem_union_left _ m)
    intro x hx
    exact mem_compl.mpr fun h => mem_compl.mp (sub hx) (mem_union_right _ h)
  have w : Sheet F H A R g :=
    ⟨tf,sat,bad,ih,ia,ha,same,rest,up,lower,small,total,rows,gains⟩
  exact Nine.impossible ⟨w,lo,width,height,start,stop⟩ table

namespace Six

/- Split a long exclusion into independent kernel reductions.
   The table inherited by the next piece is computed from all
   the preceding decrements. -/
def focusOf (w : ℕ) : Focus := ⟨w &&& 63,(w >>> 6) &&& 7⟩

def resume (L : List Slot) : List ℕ → List Slot
  | [] => L
  | w :: ws => resume (after (focusOf w) L) ws

def segment (u : Board) (L : List Slot) : List ℕ → Bool
  | [] => true
  | w :: ws =>
    let d := focusOf w
    let terms := decodeTerms (w >>> 13) ((w >>> 9) &&& 15)
    d.active && single u L d terms && segment u (after d L) ws

lemma splice {u : Board} {L : List Slot} {first rest : List ℕ}
    (a : segment u L first = true) (b : test u (resume L first) rest = true) :
    test u L (first ++ rest) = true := by
  induction first generalizing L with
  | nil => exact b
  | cons w ws ih =>
    rw [segment,Bool.and_eq_true,Bool.and_eq_true] at a
    simp only [focusOf] at a
    rw [List.cons_append,test,if_pos a.1.1,Bool.and_eq_true]
    exact ⟨a.1.2,ih a.2 b⟩

end Six

namespace Six

lemma key_proved {s : Shape} {k : ℕ} {data : List ℕ}
    (ok : test (s.read k) (s.read k).table data = true) : Denied s [k] := by
  intro i hi F inst H A R p B V f l
  obtain rfl := List.mem_singleton.mp hi
  exact l.forbidden (data := data) ok

end Six

namespace Six

def shape0 : Shape := ⟨0,⟨0,113651291419644452349206640290888143483875206349521574254,[]⟩,0,[120968,144453,144488,144712,146056,153224,174280,177220,177248,177416,178312,180944,181315,181336,181448,181777,181826,181840,181889]⟩

def keys0 := [3595393,2548865,2434177,1516673,3597445,2565253,1647749,3613833,2696329,3597481,
    2565289,1647785,3744909,3613869,2696365,4793489,3744945,3614129,2696625,3613905,
    2696401,4793525,3745205,3744981,3595394,2548866,2434178,1516674,3597446,2565254,
    1647750,3613834,2696330,3597482,2565290,1647786,3744910,3613870,2696366,4793490,
    3744946,3614130,2696626,3613906,2696402]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma partition0 : scan shape0 keys0 [
    [194,201,2,209,2,217,2,225,2,233,2,202,211,2,182033,182145,195,203,209,2,217,2,225,2,233,
    2,201,182096,211,218,2,226,2,234,2,202,181592,210,181704,219,227,2,178568,181704,182096,182145,202,209,2,217,
    2,225,2,233,2,210,219,2,181200,182096,203,211,217,2,225,2,233,2,209,181704,219,226,2,234,2,
    210,177672,218,178568,227,235,2,153480,178568,181704,182096,210,217,2,225,2,233,2,218,227,2,174536,181704,211,219,
    225,2,233,2,217,178568,227,234,2,218,146312,226,153480,235,0,1,178568,181704,218,225,2,233,2,226,235,
    2,121224,178568,219,227,233,2,225,153480,235,226,234,2,153480,234,0,1,1,178568,227,235,226,233,2,225,
    153480,234,0,1,233,0,1,1,1],
    [194,202,2,182145,195,201,2,209,2,217,2,225,2,233,2,203,210,2,218,2,226,2,234,2,202,
    182096,211,219,2,181704,182096,182145,202,210,2,182096,203,209,2,217,2,225,2,233,2,211,218,2,226,2,
    234,2,210,181704,219,227,2,178568,181704,182096,210,218,2,181704,211,217,2,225,2,233,2,219,226,2,234,
    2,218,178568,227,235,2,153480,178568,181704,218,226,2,178568,219,225,2,233,2,227,234,2,226,153480,235,0,
    1,178568,226,234,2,153480,234,227,233,2,0,233,0,1,1],
    [195,201,191,209,191,217,191,225,191,233,191,203,210,191,218,191,226,191,234,191,194,182082,211,219,191,
    181200,182096,182145,196,204,212,220,228,233,2,201,144744,236,209,2,217,2,225,2,203,210,2,218,2,226,
    2,234,2,202,182096,211,219,2,181704,182096,211,218,2,226,2,234,2,210,181704,219,227,2,178568,181704,219,
    226,2,234,2,218,178568,227,235,2,153480,178568,227,234,2,226,153480,235,0,1,234,0,1,144744,177504,181592,
    182096,182145,204,212,220,228,236,202,210,2,182096,203,209,2,217,2,225,2,233,2,211,218,2,226,2,
    234,2,210,181704,219,227,2,178568,181704,182096,210,218,2,181704,211,217,2,225,2,233,2,219,226,2,234,
    2,218,178568,227,235,2,153480,178568,181704,218,226,2,178568,219,225,2,233,2,227,234,2,226,153480,235,0,
    1,178568,226,234,2,153480,234,227,233,2,0,233,0,1,1,127,127,127,127,127],
    [193,191,201,191,209,191,217,191,225,191,233,191,195,202,191,210,191,218,191,226,191,234,191,203,211,
    191,182033,182145,196,204,212,220,228,234,2,202,144744,236,210,2,218,2,226,2,203,211,2,182096,211,219,
    2,181704,219,227,2,178568,227,235,2,153480,235,0,1,144744,177504,181592,182096,182145,204,212,220,228,236,203,210,
    2,218,2,226,2,234,2,202,182096,211,219,2,181704,182096,211,218,2,226,2,234,2,210,181704,219,227,
    2,178568,181704,219,226,2,234,2,218,178568,227,235,2,153480,178568,227,234,2,226,153480,235,0,1,234,0,
    1,127,127,127,127,127],
    [193,191,201,191,209,191,217,191,225,191,233,191,196,204,212,220,228,235,2,195,144709,203,144744,211,144968,
    219,146312,227,153480,236,0,1,177476,181571,182082,182145,205,213,221,229,237,197,203,210,191,218,191,226,191,234,
    191,211,219,191,181200,182096,204,212,220,228,234,2,210,144968,236,218,2,226,2,211,219,2,181704,219,227,
    2,178568,227,235,2,153480,235,0,1,144968,177672,181704,182096,212,220,228,236,211,218,2,226,2,234,2,210,
    181704,219,227,2,178568,181704,219,226,2,234,2,218,178568,227,235,2,153480,178568,227,234,2,226,153480,235,0,
    1,234,0,1,127,127,127,127,204,212,220,228,236,203,210,2,218,2,226,2,234,2,202,182096,211,
    219,2,181704,182096,211,218,2,226,2,234,2,210,181704,219,227,2,178568,181704,219,226,2,234,2,218,178568,
    227,235,2,153480,178568,227,234,2,226,153480,235,0,1,234,0,1,127,127,127,127,127,127,127,127,127,
    127],
    [194,191,202,191,210,191,218,191,226,191,234,191,196,204,212,220,228,236,2,144709,177476,181571,182082,182145,205,
    213,221,229,237,197,204,212,220,228,235,2,203,144744,211,144968,219,146312,227,153480,236,0,1,177504,181592,182096,
    212,220,228,236,211,219,2,181704,219,227,2,178568,227,235,2,153480,235,0,1,127,127,127,127,204,212,
    220,228,236,203,211,2,182096,211,219,2,181704,219,227,2,178568,227,235,2,153480,235,0,1,127,127,127,
    127,127,127,127,127,127,127],
    [194,201,2,209,2,217,2,225,2,233,2,202,211,2,182033,182145,195,203,209,2,217,2,225,2,233,
    2,201,182096,211,218,2,226,2,234,2,202,181592,210,181704,219,227,2,178568,181704,182096,182145,202,209,2,217,
    2,225,2,233,2,210,219,2,181200,182096,203,211,217,2,225,2,233,2,209,181704,219,226,2,234,2,
    210,177672,218,178568,227,235,2,153480,178568,181704,182096,210,217,2,225,2,233,2,218,227,2,174536,181704,211,219,
    225,2,233,2,217,178568,227,234,2,218,146312,226,153480,235,0,1,178568,181704,218,225,2,233,2,226,235,
    2,121224,178568,219,227,233,2,225,153480,235,226,234,2,153480,234,0,1,1,178568,227,235,226,233,2,225,
    153480,234,0,1,233,0,1,1,1],
    [194,202,2,182145,195,201,2,209,2,217,2,225,2,233,2,203,210,2,218,2,226,2,234,2,202,
    182096,211,219,2,181704,182096,182145,202,210,2,182096,203,209,2,217,2,225,2,233,2,211,218,2,226,2,
    234,2,210,181704,219,227,2,178568,181704,182096,210,218,2,181704,211,217,2,225,2,233,2,219,226,2,234,
    2,218,178568,227,235,2,153480,178568,181704,218,226,2,178568,219,225,2,233,2,227,234,2,226,153480,235,0,
    1,178568,226,234,2,153480,234,227,233,2,0,233,0,1,1],
    [195,201,191,209,191,217,191,225,191,233,191,203,210,191,218,191,226,191,234,191,194,182082,211,219,191,
    181200,182096,182145,196,204,212,220,228,233,2,201,144744,236,209,2,217,2,225,2,203,210,2,218,2,226,
    2,234,2,202,182096,211,219,2,181704,182096,211,218,2,226,2,234,2,210,181704,219,227,2,178568,181704,219,
    226,2,234,2,218,178568,227,235,2,153480,178568,227,234,2,226,153480,235,0,1,234,0,1,144744,177504,181592,
    182096,182145,204,212,220,228,236,202,210,2,182096,203,209,2,217,2,225,2,233,2,211,218,2,226,2,
    234,2,210,181704,219,227,2,178568,181704,182096,210,218,2,181704,211,217,2,225,2,233,2,219,226,2,234,
    2,218,178568,227,235,2,153480,178568,181704,218,226,2,178568,219,225,2,233,2,227,234,2,226,153480,235,0,
    1,178568,226,234,2,153480,234,227,233,2,0,233,0,1,1,127,127,127,127,127],
    [193,191,201,191,209,191,217,191,225,191,233,191,195,202,191,210,191,218,191,226,191,234,191,203,211,
    191,182033,182145,196,204,212,220,228,234,2,202,144744,236,210,2,218,2,226,2,203,211,2,182096,211,219,
    2,181704,219,227,2,178568,227,235,2,153480,235,0,1,144744,177504,181592,182096,182145,204,212,220,228,236,203,210,
    2,218,2,226,2,234,2,202,182096,211,219,2,181704,182096,211,218,2,226,2,234,2,210,181704,219,227,
    2,178568,181704,219,226,2,234,2,218,178568,227,235,2,153480,178568,227,234,2,226,153480,235,0,1,234,0,
    1,127,127,127,127,127],
    [193,191,201,191,209,191,217,191,225,191,233,191,196,204,212,220,228,235,2,195,144709,203,144744,211,144968,
    219,146312,227,153480,236,0,1,177476,181571,182082,182145,205,213,221,229,237,197,203,210,191,218,191,226,191,234,
    191,211,219,191,181200,182096,204,212,220,228,234,2,210,144968,236,218,2,226,2,211,219,2,181704,219,227,
    2,178568,227,235,2,153480,235,0,1,144968,177672,181704,182096,212,220,228,236,211,218,2,226,2,234,2,210,
    181704,219,227,2,178568,181704,219,226,2,234,2,218,178568,227,235,2,153480,178568,227,234,2,226,153480,235,0,
    1,234,0,1,127,127,127,127,204,212,220,228,236,203,210,2,218,2,226,2,234,2,202,182096,211,
    219,2,181704,182096,211,218,2,226,2,234,2,210,181704,219,227,2,178568,181704,219,226,2,234,2,218,178568,
    227,235,2,153480,178568,227,234,2,226,153480,235,0,1,234,0,1,127,127,127,127,127,127,127,127,127,
    127],
    [],
    []] = true := by decide +kernel

def words0_0_0 := [64676508777855322355,64388278401703610603,63811817649400187099,64244163213627754727,63667702461324331223,63379472085172619471,3973714349844155,3973714349876919,3973714349942447,3973714350073503,28031844580979640570]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_0_0 : segment (shape0.read 3595393) ((shape0.read 3595393).table) words0_0_0 = true := by decide +kernel

def rest0_0_0 := resume ((shape0.read 3595393).table) words0_0_0

def words0_0_1 := [27995815783960676601,27887729392903784694,27851700595884820725,27599499016752072942,27563470219733108973,27023038264448649438,26987009467429685469,105096832190,105096832189,27959786918226430264,27815671730150574388]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_0_1 : segment (shape0.read 3595393) (rest0_0_0) words0_0_1 = true := by decide +kernel

def rest0_0_1 := resume (rest0_0_0) words0_0_1

def words0_0_2 := [27527441353998862636,26950980601695439132,1440500229867260,79331066880]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_0_2 : test (shape0.read 3595393) (rest0_0_1) words0_0_2 = true := by decide +kernel

lemma part0_0 : Denied shape0 [3595393] :=
  key_proved (splice step0_0_0 (splice step0_0_1 (step0_0_2)))

def words0_1_0 := [1721939232286391,1721938158610095,99728352471,98654610639,1440637400385270,1440637534602997,1440637803038451,1440637400385262,1440637534602989,1440637803038443,101875836135]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_1_0 : segment (shape0.read 2548865) ((shape0.read 2548865).table) words0_1_0 = true := by decide +kernel

def rest0_1_0 := resume ((shape0.read 2548865).table) words0_1_0

def words0_1_1 := [27059275985324271838,27059273786301016285,27059269388254505179,2847875646097086,2847875646097085,2847875646097083,28211988566619719932,28211988566619719930,28211988566619719929,1706521377376056,3029793799041185850452780500345950208]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_1_1 : test (shape0.read 2548865) (rest0_1_0) words0_1_1 = true := by decide +kernel

lemma part0_1 : Denied shape0 [2548865] :=
  key_proved (splice step0_1_0 (step0_1_1))

def words0_2_0 := [171669316783,169521833119,1440637400385262,1440637534602989,1440637803038443,1440638339909351,1440637400385246,1440637534602973,1440637803038427,1440638339909335,90065462479]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_2_0 : segment (shape0.read 2434177) ((shape0.read 2434177).table) words0_2_0 = true := by decide +kernel

def rest0_2_0 := resume ((shape0.read 2434177).table) words0_2_0

def words0_2_1 := [28103902175021762812,28031844581252270330,27887729393713285366,27995815784367524089,27851700596828539125,27779643003059046643,1719709070263998,1717510047008445,1713112000497339,1704315907475127,72892810240]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_2_1 : test (shape0.read 2434177) (rest0_2_0) words0_2_1 = true := by decide +kernel

lemma part0_2 : Denied shape0 [2434177] :=
  key_proved (splice step0_2_0 (step0_2_1))

def words0_3_0 := [28103902175021762812,28031844581252270330,27887729393713285366,27995815784367524089,27851700596828539125,27779643003059046643,100668138718,100533920989,100265485531,99728614615,105097061566]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_3_0 : segment (shape0.read 1516673) ((shape0.read 1516673).table) words0_3_0 = true := by decide +kernel

def rest0_3_0 := resume ((shape0.read 1516673).table) words0_3_0

def words0_3_1 := [105097061565,105097061563,105097061559,71944897752,71408026836,71139591378,71005373649,386718735104779671833326,386718771133576690797293,386718843191170728725227,386718987306358670363367]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_3_1 : segment (shape0.read 1516673) (rest0_3_0) words0_3_1 = true := by decide +kernel

def rest0_3_1 := resume (rest0_3_0) words0_3_1

def words0_3_2 := [90065462479,105097061551,75036099584]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_3_2 : test (shape0.read 1516673) (rest0_3_1) words0_3_2 = true := by decide +kernel

lemma part0_3 : Denied shape0 [1516673] :=
  key_proved (splice step0_3_0 (splice step0_3_1 (step0_3_2)))

def words0_4_0 := [103889364214,103755146485,103486711027,102815622382,102681404653,102412969195,100668138718,100533920989,100265485531,104963105982,104828888253]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_4_0 : segment (shape0.read 3597445) ((shape0.read 3597445).table) words0_4_0 = true := by decide +kernel

def rest0_4_0 := resume ((shape0.read 3597445).table) words0_4_0

def words0_4_1 := [104560452795,104694670588,104426235130,104292017401,93286687975,91139204311,90065462479,104023516343,102949708975,100802094239,104157799736]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_4_1 : segment (shape0.read 3597445) (rest0_4_0) words0_4_1 = true := by decide +kernel

def rest0_4_1 := resume (rest0_4_0) words0_4_1

def words0_4_2 := [79331066880]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_4_2 : test (shape0.read 3597445) (rest0_4_1) words0_4_2 = true := by decide +kernel

lemma part0_4 : Denied shape0 [3597445] :=
  key_proved (splice step0_4_0 (splice step0_4_1 (step0_4_2)))

def words0_5_0 := [2841225971754748,2836827925243642,2828031832221430,2834628901988089,2825832808965877,2821434762454771,92078728414,91944510685,91676075227,91139204311,102815360238]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_5_0 : segment (shape0.read 2565253) ((shape0.read 2565253).table) words0_5_0 = true := by decide +kernel

def rest0_5_0 := resume ((shape0.read 2565253).table) words0_5_0

def words0_5_1 := [102681142509,102412707051,101875836135,104963105982,104828888253,104560452795,104023581879,90065462479,102949577903,2863802568758694439201492389033152512]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_5_1 : test (shape0.read 2565253) (rest0_5_0) words0_5_1 = true := by decide +kernel

lemma part0_5 : Denied shape0 [2565253] :=
  key_proved (splice step0_5_0 (step0_5_1))

def words0_6_0 := [92078728414,91944510685,91676075227,91139204311,90065462479,104694408444,104425972986,103889102070,102815360238,104291755257,103754884341]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_6_0 : segment (shape0.read 1647749) ((shape0.read 1647749).table) words0_6_0 = true := by decide +kernel

def rest0_6_0 := resume ((shape0.read 1647749).table) words0_6_0

def words0_6_1 := [102681142509,103486448883,102412707051,101875836135,104962843838,104828626109,104560190651,104023319735,102949577903,75036099584]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_6_1 : test (shape0.read 1647749) (rest0_6_0) words0_6_1 = true := by decide +kernel

lemma part0_6 : Denied shape0 [1647749] :=
  key_proved (splice step0_6_0 (step0_6_1))

def words0_7_0 := [94226212078,94091994349,93823558891,93286687975,92078728414,91944510685,91676075227,91139204311,104694670588,104426235130,103889364214]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_7_0 : segment (shape0.read 3613833) ((shape0.read 3613833).table) words0_7_0 = true := by decide +kernel

def rest0_7_0 := resume ((shape0.read 3613833).table) words0_7_0

def words0_7_1 := [104292017401,103755146485,103486711027,104963105982,104828888253,104560452795,104023581879,102949708975,100802094239,90065462479,79335261184]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_7_1 : test (shape0.read 3613833) (rest0_7_0) words0_7_1 = true := by decide +kernel

lemma part0_7 : Denied shape0 [3613833] :=
  key_proved (splice step0_7_0 (step0_7_1))

def words0_8_0 := [2841225971754748,2836827925243642,2828031832221430,2810439646177006,2834628901988089,2825832808965877,2808240622921453,2821434762454771,2803842576410347,2795046483388135,104963105982]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_8_0 : segment (shape0.read 2696329) ((shape0.read 2696329).table) words0_8_0 = true := by decide +kernel

def rest0_8_0 := resume ((shape0.read 2696329).table) words0_8_0

def words0_8_1 := [104828888253,104560452795,104023581879,102949840047,92078728414,91944510685,91676075227,91139204311,90065462479,5628575,79335261184]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_8_1 : test (shape0.read 2696329) (rest0_8_0) words0_8_1 = true := by decide +kernel

lemma part0_8 : Denied shape0 [2696329] :=
  key_proved (splice step0_8_0 (step0_8_1))

def words0_9_0 := [103889364214,102815622382,100668138718,104023516343,102949708975,100802094239,28211988566611331324,28211988566611331322,104828888253,104560452795,104157799736]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_9_0 : segment (shape0.read 3597481) ((shape0.read 3597481).table) words0_9_0 = true := by decide +kernel

def rest0_9_0 := resume ((shape0.read 3597481).table) words0_9_0

def words0_9_1 := [347197779897247959022544598601216]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_9_1 : test (shape0.read 3597481) (rest0_9_0) words0_9_1 = true := by decide +kernel

lemma part0_9 : Denied shape0 [3597481] :=
  key_proved (splice step0_9_0 (step0_9_1))

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part0_10 : Denied shape0 [2565289] := by
  apply batch_proves (data := [
    [104828888253,104560452795,104023581879,1440500225672956,1440500494108410,1440501030979318,2810439646177006,92078728414,102949840047,100802094239,347197779898428550634466051100160]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part0_11 : Denied shape0 [1647785] := by
  apply batch_proves (data := [
    [2847839822931708,2847839554496250,2847839017625334,2847837943883502,104828626109,104560190651,104023319735,102949577903,92078728414,105097061566,75040293888]])
  decide +kernel

def words0_12_0 := [96105260284,95836824826,95299953910,94226212078,95702607097,95165736181,94091994349,94897300723,93823558891,93286687975,92078728414]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_12_0 : segment (shape0.read 3744909) ((shape0.read 3744909).table) words0_12_0 = true := by decide +kernel

def rest0_12_0 := resume ((shape0.read 3744909).table) words0_12_0

def words0_12_1 := [91944510685,91676075227,91139204311,90065462479,104963105982,104828888253,104560452795,104023581879,102949840047,1024850916012086733572856,1022489732770651910966004]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_12_1 : segment (shape0.read 3744909) (rest0_12_0) words0_12_1 = true := by decide +kernel

def rest0_12_1 := resume (rest0_12_0) words0_12_1

def words0_12_2 := [1017767366285583242496748,1021309141149934499662578,1016586774664865831193322,1014225591421231985330918,1020718845339575794010865,1015996478854507125541609,1013635295610873279679205,1012454703987956845120227,7017876328794348260406409338197905408]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_12_2 : test (shape0.read 3744909) (rest0_12_1) words0_12_2 = true := by decide +kernel

lemma part0_12 : Denied shape0 [3744909] :=
  key_proved (splice step0_12_0 (splice step0_12_1 (step0_12_2)))

def words0_13_0 := [1440433657874093,1440433926309547,1440434463180455,1440435805357725,1440436073793179,1440436610664087,1440432047261369,1440432584132277,1440432852567731,104828888253,104560452795]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_13_0 : segment (shape0.read 3613869) ((shape0.read 3613869).table) words0_13_0 = true := by decide +kernel

def rest0_13_0 := resume ((shape0.read 3613869).table) words0_13_0

def words0_13_1 := [104023581879,94226212078,92078728414,102949708975,100802094239,104694670588,104426235130,103889364214,428367168096436882597492828409344]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_13_1 : test (shape0.read 3613869) (rest0_13_0) words0_13_1 = true := by decide +kernel

lemma part0_13 : Denied shape0 [3613869] :=
  key_proved (splice step0_13_0 (step0_13_1))

def words0_14_0 := [1440435805357788,1440436073793242,1440436610664150,1440437684405966,92078728414,1299694558906104,1299695095777012,1299696169518828,1299695364212466,1299696437954282,1299696974825190]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_14_0 : segment (shape0.read 2696365) ((shape0.read 2696365).table) words0_14_0 = true := by decide +kernel

def rest0_14_0 := resume ((shape0.read 2696365).table) words0_14_0

def words0_14_1 := [104694670588,104426235130,103889364214,102815622382,347182827901530301606202726944256]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_14_1 : test (shape0.read 2696365) (rest0_14_0) words0_14_1 = true := by decide +kernel

lemma part0_14 : Denied shape0 [2696365] :=
  key_proved (splice step0_14_0 (step0_14_1))

def words0_15_0 := [96105260284,95836824826,95299953910,94226212078,92078728414,95702607097,95165736181,94091994349,91944510685,94897300723,93823558891]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_15_0 : segment (shape0.read 4793489) ((shape0.read 4793489).table) words0_15_0 = true := by decide +kernel

def rest0_15_0 := resume ((shape0.read 4793489).table) words0_15_0

def words0_15_1 := [91676075227,93286687975,91139204311,90065462479,1721914535970492,1721914535970490,1721914535970486,1721914535970478,1721914535970462,1721914535970489,1721914535970485]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_15_1 : segment (shape0.read 4793489) (rest0_15_0) words0_15_1 = true := by decide +kernel

def rest0_15_1 := resume (rest0_15_0) words0_15_1

def words0_15_2 := [1721914535970477,1721914535970461,1721914535970483,1721914535970475,1721914535970459,1721914535970471,1721914535970455,1721914535970447,1062595009455640536943352,1060233682099017638480628,1055511027385771841555180]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_15_2 : segment (shape0.read 4793489) (rest0_15_1) words0_15_2 = true := by decide +kernel

def rest0_15_2 := resume (rest0_15_1) words0_15_2

def words0_15_3 := [1046065717959280247704284,1059053018420706189249266,1054330363707460392323818,1044885054280968798472922,1051969036350837493861094,1042523726924345900010198,1037801072211100103084750,1058462686581550464633585,1053740031868304667708137,1044294722441813073857241,1051378704511681769245413]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_15_3 : segment (shape0.read 4793489) (rest0_15_2) words0_15_3 = true := by decide +kernel

def rest0_15_3 := resume (rest0_15_2) words0_15_3

def words0_15_4 := [1041933395085190175394517,1037210740371944378469069,1050198040833370320014051,1040752731406878726163155,1036030076693632929237707,1033668749337010030774983,27863482424820850797152748042879187816960]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_15_4 : test (shape0.read 4793489) (rest0_15_3) words0_15_4 = true := by decide +kernel

lemma part0_15 : Denied shape0 [4793489] :=
  key_proved (splice step0_15_0 (splice step0_15_1 (splice step0_15_2 (splice step0_15_3 (step0_15_4)))))

def words0_16_0 := [96105260284,95836824826,95299953910,94226212078,1440432047261432,1440432584132340,1440433657874156,1440432852567794,1440433926309610,1440434463180518,104828888253]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_16_0 : segment (shape0.read 3744945) ((shape0.read 3744945).table) words0_16_0 = true := by decide +kernel

def rest0_16_0 := resume ((shape0.read 3744945).table) words0_16_0

def words0_16_1 := [104560452795,104023581879,102949840047,87916807353,87916807349,87916807341,87916807347,87916807339,87916807335,92078728414,184944055360967310646526634626560]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_16_1 : test (shape0.read 3744945) (rest0_16_0) words0_16_1 = true := by decide +kernel

lemma part0_16 : Denied shape0 [3744945] :=
  key_proved (splice step0_16_0 (step0_16_1))

def words0_17_0 := [2841294682466044,102949577903,100802225311,104560452795,104023581879,105096914110,105096922301,87916807339,87916807335,87916807323,87916807319]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_17_0 : segment (shape0.read 3614129) ((shape0.read 3614129).table) words0_17_0 = true := by decide +kernel

def rest0_17_0 := resume ((shape0.read 3614129).table) words0_17_0

def words0_17_1 := [1440431506196204,1440431506196188,49641429293270171910935882194416771797504]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_17_1 : test (shape0.read 3614129) (rest0_17_0) words0_17_1 = true := by decide +kernel

lemma part0_17 : Denied shape0 [3614129] :=
  key_proved (splice step0_17_0 (step0_17_1))

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part0_18 : Denied shape0 [2696625,3613905,2696401] := by
  apply batch_proves (data := [
    [104699389180,1440431506196216,1440431506196212,1440431506196204,1440431506196188,266053886132806803951952800517632],
    [94226212078,92078728414,87916963068,87916979450,87917012214,4193188065178629214043192408972201984],
    [3030113563924434463617773026748141568]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part0_19 : Denied shape0 [4793525,3745205,3744981] := by
  apply batch_proves (data := [
    [1440432047261432,1440432584132340,1440433657874156,1440435805357788,1440432852567794,1440433926309610,1440436073793242,1440434463180518,1440436610664150,1440437684405966,87916807168],
    [1440432047261432,1440432584132340,1440433657874156,27868799742793874839763647935887334969856],
    [3030193133721225784338364092771209216]])
  decide +kernel

def words0_20_0 := [103486710963,102412969131,100265485467,101876098215,99728614551,98654872719,2832498598471416,2823702505449204,2806110319404780,2770925947315932,87916963002]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_20_0 : segment (shape0.read 3595394) ((shape0.read 3595394).table) words0_20_0 = true := by decide +kernel

def rest0_20_0 := resume ((shape0.read 3595394).table) words0_20_0

def words0_20_1 := [87916963001,87916962998,87916962997,87916962990,87916962989,87916962974,87916962973,2566331417232896]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_20_1 : test (shape0.read 3595394) (rest0_20_0) words0_20_1 = true := by decide +kernel

lemma part0_20 : Denied shape0 [3595394] :=
  key_proved (splice step0_20_0 (step0_20_1))

def words0_21_0 := [87917126904,45794129488906938535,99728614551,98654872719,87916979382,87916987573,87916987571,87916979374,87916987565,87916987563,87916979358]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_21_0 : segment (shape0.read 2548866) ((shape0.read 2548866).table) words0_21_0 = true := by decide +kernel

def rest0_21_0 := resume ((shape0.read 2548866).table) words0_21_0

def words0_21_1 := [87916987549,87916987547,3692231860946432]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_21_1 : test (shape0.read 2548866) (rest0_21_0) words0_21_1 = true := by decide +kernel

lemma part0_21 : Denied shape0 [2548866] :=
  key_proved (splice step0_21_0 (step0_21_1))

def words0_22_0 := [98654872719,102949708911,100802094175,87917012142,87917020333,87917036715,87917036711,87917012126,87917020317,87917036699,87917036695]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_22_0 : segment (shape0.read 2434178) ((shape0.read 2434178).table) words0_22_0 = true := by decide +kernel

def rest0_22_0 := resume ((shape0.read 2434178).table) words0_22_0

def words0_22_1 := [2566333032179342,2566333032187533,2566333032203915,2566333032236679,87917061120]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step0_22_1 : test (shape0.read 2434178) (rest0_22_0) words0_22_1 = true := by decide +kernel

lemma part0_22 : Denied shape0 [2434178] :=
  key_proved (splice step0_22_0 (step0_22_1))

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part0_23 : Denied shape0 [1516674,3597446,2565254,1647750,3613834,2696330] := by
  apply batch_proves (data := [
    [87917012142,87917020333,87917036715,87917036711,100668138654,100533920925,100265485467,99728614551,90065462415,97387067669143881728],
    [104166188280,1440439559259648],
    [2566335171134976],
    [156636292096],
    [105097061487,105097192543,3692232938882560],
    [156636292096]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part0_24 : Denied shape0 [3597482,2565290,1647786,3744910,3613870,2696366] := by
  apply batch_proves (data := [
    [87916979200],
    [3692232934688256],
    [156636292096],
    [156636292096],
    [3692232939021824],
    [156636292096]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part0_25 : Denied shape0 [4793490,3744946,3614130,2696626,3613906,2696402] := by
  apply batch_proves (data := [
    [5366272],
    [156636292096],
    [156636537856],
    [156636292096],
    [1440439563593216],
    [156636292096]])
  decide +kernel

lemma checked0 : Denied shape0 keys0 :=
  Denied.join part0_0 (Denied.join part0_1 (Denied.join part0_2 (Denied.join part0_3 (Denied.join part0_4 (Denied.join part0_5 (Denied.join part0_6 (Denied.join part0_7 (Denied.join part0_8 (Denied.join part0_9 (Denied.join part0_10 (Denied.join part0_11 (Denied.join part0_12 (Denied.join part0_13 (Denied.join part0_14 (Denied.join part0_15 (Denied.join part0_16 (Denied.join part0_17 (Denied.join part0_18 (Denied.join part0_19 (Denied.join part0_20 (Denied.join part0_21 (Denied.join part0_22 (Denied.join part0_23 (Denied.join part0_24 (part0_25)))))))))))))))))))))))))

def shape1 : Shape := ⟨16384,⟨66,112118421642993248255473846780947321404240931515708623213,[(1,0)]⟩,1,[144712,146056,153224,174280,177416,178312,181448,181889]⟩

def keys1 := [4792641,3744321,3744097,3613281,2695777,3597153,2564961,1647457,4792901,4792677,
    3744357,3613541,2696037,4794953,4794729,4792937,3746409,3744617,3615593,2698089,
    4792713,3744393,3613577,2696073,4794989,4793197,3746669,4792973,3744653,4811377,
    4797041,4795249,3763057,3748721,4795025,4793233,3746705,4793009,4811637,4797301,
    4795285,4792642,3744322,3744098,3613282,2695778,3597154,2564962,1647458,4792902,
    4792678,3744358,3613542,2696038,4794954,4794730,4792938,3746410,3744618,3615594,
    2698090,4792714,3744394,4794990,4793198,3746670,4792974,4811378,4797042,4795250,
    3763058,3748722,4795026,4811638,4797302,4942714,4813690]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma partition1 : scan shape1 keys1 [
    [194,202,210,2,218,2,226,2,234,2,193,201,2,182145,201,211,2,219,2,227,2,235,2,0,211,
    219,2,181704,219,227,2,178568,227,235,2,153480,235,0,1,182145,202,209,2,217,2,225,2,233,2,201,
    210,2,218,2,226,2,234,2,211,219,2,181704,219,227,2,178568,227,235,2,153480,235,0,1,211,218,
    2,226,2,234,2,210,181704,219,227,2,178568,181704,219,226,2,234,2,218,178568,227,235,2,153480,178568,227,
    234,2,226,153480,235,0,1,234,0,1,210,218,2,181704,211,217,2,225,2,233,2,219,226,2,234,
    2,218,178568,227,235,2,153480,178568,181704,218,226,2,178568,219,225,2,233,2,227,234,2,226,153480,235,0,
    1,178568,226,234,2,153480,234,227,233,2,0,233,0,1,1],
    [209,2,217,2,225,2,233,2,194,201,2,193,182145,202,211,2,219,2,227,2,235,2,0,182145,202,
    210,2,218,2,226,2,234,2,201,211,2,219,2,227,2,235,2,0,211,219,2,181704,219,227,2,
    178568,227,235,2,153480,235,0,1,211,218,2,226,2,234,2,210,181704,219,227,2,178568,181704,219,226,2,
    234,2,218,178568,227,235,2,153480,178568,227,234,2,226,153480,235,0,1,234,0,1],
    [194,201,189,202,211,189,219,189,227,189,235,189,193,189,212,220,228,236,2,153480,178568,181704,220,228,236,
    0,1,1,1,182145,195,203,209,189,217,189,225,189,233,189,202,210,189,218,189,226,189,234,189,201,
    211,189,219,189,227,189,235,189,212,220,228,236,2,153480,178568,181704,220,228,236,0,1,1,1,212,220,
    228,235,2,211,144968,219,146312,227,153480,236,0,1,177672,181704,220,228,236,219,227,2,178568,227,235,2,153480,
    235,0,1,125,125,125,211,218,189,226,189,234,189,219,227,2,174536,181704,212,220,228,234,2,218,146312,
    236,226,2,219,227,2,178568,227,235,2,153480,235,0,1,146312,178568,181704,220,228,236,219,226,2,234,2,
    218,178568,227,235,2,153480,178568,227,234,2,226,153480,235,0,1,234,0,1,125,125,125,182145,203,209,189,
    217,189,225,189,233,189,212,220,228,236,202,210,2,218,2,226,2,234,2,201,211,2,219,2,227,
    2,235,2,0,211,219,2,181704,219,227,2,178568,227,235,2,153480,235,0,1,211,218,2,226,2,234,
    2,210,181704,219,227,2,178568,181704,219,226,2,234,2,218,178568,227,235,2,153480,178568,227,234,2,226,153480,
    235,0,1,234,0,1,125,125,125,125,11],
    [193,190,201,189,209,189,217,189,225,189,233,189,195,203,210,189,218,189,226,189,234,189,194,202,189,
    182145,202,211,189,219,189,227,189,235,189,212,220,228,236,2,153480,178568,181704,220,228,236,0,1,1,1,
    212,220,228,235,2,211,144968,219,146312,227,153480,236,0,1,177672,181704,220,228,236,219,227,2,178568,227,235,
    2,153480,235,0,1,125,125,125,182145,203,210,189,218,189,226,189,234,189,212,220,228,236,202,211,2,
    219,2,227,2,235,2,0,211,219,2,181704,219,227,2,178568,227,235,2,153480,235,0,1,125,125,125,
    125,11],
    [193,190,201,189,195,203,210,189,218,189,226,189,234,189,194,202,11,182145,202,211,189,219,189,227,189,
    235,189,213,221,229,237,212,220,228,2,178568,181704,220,228,236,2,153480,178568,228,236,0,1,1,144968,177672,
    181704,220,228,236,0,1,1,1,212,220,228,236,2,144968,177672,181704,221,229,237,213,220,228,235,2,219,
    146312,227,153480,236,0,1,178568,228,236,227,235,2,153480,235,0,1,1,1,220,228,236,219,227,2,178568,
    227,235,2,153480,235,0,1,125,125,125,125,125,125,182145,203,210,189,218,189,226,189,234,189,213,221,
    229,237,196,202,211,189,219,189,227,189,235,189,212,220,228,236,2,153480,178568,181704,220,228,236,0,1,
    1,1,212,220,228,235,2,211,144968,219,146312,227,153480,236,0,1,177672,181704,220,228,236,219,227,2,178568,
    227,235,2,153480,235,0,1,125,125,125,202,211,189,219,189,227,189,235,189,212,220,228,236,0,1,
    1,1,1,11,125,125,125,125,11],
    [194,190,202,189,196,210,190,218,190,226,190,234,190,204,195,203,211,189,219,189,227,189,235,189,213,
    221,229,237,212,220,228,2,178568,181704,220,228,236,2,153480,178568,228,236,0,1,1,144968,177672,181704,220,228,
    236,0,1,1,1,182145,203,211,189,219,189,227,189,235,189,213,221,229,237,212,220,228,236,2,153480,
    178568,181704,220,228,236,0,1,1,1,1,1,1,1,11,11,11],
    [194,202,210,2,218,2,226,2,234,2,193,201,2,182145,201,211,2,219,2,227,2,235,2,0,211,
    219,2,181704,219,227,2,178568,227,235,2,153480,235,0,1,182145,202,209,2,217,2,225,2,233,2,201,
    210,2,218,2,226,2,234,2,211,219,2,181704,219,227,2,178568,227,235,2,153480,235,0,1,211,218,
    2,226,2,234,2,210,181704,219,227,2,178568,181704,219,226,2,234,2,218,178568,227,235,2,153480,178568,227,
    234,2,226,153480,235,0,1,234,0,1,210,218,2,181704,211,217,2,225,2,233,2,219,226,2,234,
    2,218,178568,227,235,2,153480,178568,181704,218,226,2,178568,219,225,2,233,2,227,234,2,226,153480,235,0,
    1,178568,226,234,2,153480,234,227,233,2,0,233,0,1,1],
    [209,2,217,2,225,2,233,2,194,201,2,193,182145,202,211,2,219,2,227,2,235,2,0,182145,202,
    210,2,218,2,226,2,234,2,201,211,2,219,2,227,2,235,2,0,211,219,2,181704,219,227,2,
    178568,227,235,2,153480,235,0,1,211,218,2,226,2,234,2,210,181704,219,227,2,178568,181704,219,226,2,
    234,2,218,178568,227,235,2,153480,178568,227,234,2,226,153480,235,0,1,234,0,1],
    [194,201,189,202,211,189,219,189,227,189,235,189,193,189,212,220,228,236,2,153480,178568,181704,220,228,236,
    0,1,1,1,182145,203,209,189,217,189,225,189,233,189,195,202,210,189,218,189,226,189,234,189,201,
    211,189,219,189,227,189,235,189,212,220,228,236,2,153480,178568,181704,220,228,236,0,1,1,1,212,220,
    228,235,2,211,144968,219,146312,227,153480,236,0,1,177672,181704,220,228,236,219,227,2,178568,227,235,2,153480,
    235,0,1,125,125,125,211,218,189,226,189,234,189,219,227,2,174536,181704,212,220,228,234,2,218,146312,
    236,226,2,219,227,2,178568,227,235,2,153480,235,0,1,146312,178568,181704,220,228,236,219,226,2,234,2,
    218,178568,227,235,2,153480,178568,227,234,2,226,153480,235,0,1,234,0,1,125,125,125,202,210,189,218,
    189,226,189,234,189,212,220,228,236,201,211,2,219,2,227,2,235,2,0,211,219,2,181704,219,227,
    2,178568,227,235,2,153480,235,0,1,125,125,125,125,11,11],
    [193,190,201,189,209,189,217,189,225,189,233,189,195,203,210,189,218,189,226,189,234,189,194,202,189,
    182145,202,211,189,219,189,227,189,235,189,212,220,228,236,2,153480,178568,181704,220,228,236,0,1,1,1,
    212,220,228,235,2,211,144968,219,146312,227,153480,236,0,1,177672,181704,220,228,236,219,227,2,178568,227,235,
    2,153480,235,0,1,125,125,125,182145,202,211,189,219,189,227,189,235,189,212,220,228,236,0,1,1,
    1,1,11],
    [193,190,201,189,196,204,209,189,217,189,225,189,233,189,195,203,210,189,218,189,226,189,234,189,194,
    202,189,182145,202,211,189,219,189,227,189,235,189,213,221,229,237,212,220,228,2,178568,181704,220,228,236,
    2,153480,178568,228,236,0,1,1,144968,177672,181704,220,228,236,0,1,1,1,212,220,228,236,2,144968,177672,
    181704,221,229,237,213,220,228,235,2,219,146312,227,153480,236,0,1,178568,228,236,227,235,2,153480,235,0,
    1,1,1,220,228,236,219,227,2,178568,227,235,2,153480,235,0,1,125,125,125,125,125,125,182145,202,
    211,189,219,189,227,189,235,189,213,221,229,237,212,220,228,236,2,153480,178568,181704,220,228,236,0,1,
    1,1,1,1,1,1,11,11,11],
    [194,190,202,189,195,211,190,219,190,227,190,235,190,203,213,221,229,237,212,220,228,2,178568,181704,220,
    228,236,2,153480,178568,228,236,0,1,1,144968,177672,181704,220,228,236,0,1,1,1,11,11],
    [194,190,202,189,195,211,190,219,190,227,190,235,190,203,213,221,229,237,212,220,2,181704,220,228,2,
    178568,228,236,2,153480,236,0,1,144968,177672,181704,221,229,237,220,228,236,2,153480,178568,228,236,0,1,1,
    1,1,1,11,11]] = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_0 : Denied shape1 [4792641,3744321] := by
  apply batch_proves (data := [
    [104292009209,103755138293,102681396461,100533912797,96105260284,65070431155028756730,65070431155565627638,65070431156639369454,65070431158786853086,174629519309168837429655572057600],
    [28177085669239163130,28177085669776034038,28177085670849775854,28141056872354416889,28141056872891287797,28141056873965029613,442761566044602855590622,442171234207646154230493,104694670588,20571992628485649830651104256]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_1 : Denied shape1 [3744097] := by
  apply batch_proves (data := [
    [1436171032856313,1436171569727221,1436172643469037,100533904605,71408026841,71944897749,73018639565,1047226815533429265795806,20243164805550470695118441472]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_2 : Denied shape1 [3613281] := by
  apply batch_proves (data := [
    [122036305585994626836005128245042,1056081252759316176308973,1046636519793576885881565,1056653101829999080508142,1047208368864259790080734,1172219124254458,1181015217276662,462222841642399649762041,462222841651195742784245,173547955389,1691128214587185,1531811565188279288294823568429027328]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_3 : Denied shape1 [2695777] := by
  apply batch_proves (data := [
    [462222841646728976796409,462222841655525069818613,462222841673117255863021,100533904605,173548364989,1172219124254458,1181015217276662,1198607403321070,1721940171925182,100668122334,20071457430154774528]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_4 : Denied shape1 [3597153] := by
  apply batch_proves (data := [
    [27851700596287473909,27563470220135762157,26987009467832338653,27707319325865019697,27419088949713307945,26842628197409884441,27887729393172220150,27599499017020508398,27023038264717084894,27743345923726510386,27455115547574798634,26878654795271375130,15020611721209477517650430976]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_5 : Denied shape1 [2564961,1647457] := by
  apply batch_proves (data := [
    [27707308468187695409,27746714758768757042,1647156335462109,1649355358709470,139859068153,139859068149,1541930047506157,139724850426,139724850422,1544128936543982,15020611721281535111419923456],
    [19927339904270338298,19783224716194482422,19494994340042770670,19963370900312557817,19819255712236701941,19531025336084990189,100533920989,100668138718,15020611721281530713373412352]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_6 : Denied shape1 [4792901,4792677] := by
  apply batch_proves (data := [
    [461046717722125576235769,461046573606937500379893,461046285376561348668141,461045708915809045236445,461637049561281166633722,461636905446093090777846,461636617215716939066094,461636040754964635634398,336740254214074123200077620055552],
    [104292001017,103755130101,102681388269,100533904605,761523642264284567702266,759162459022849745095414,754440092539980099881710,744995359574240809454302,139724850366,79062631424]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_7 : Denied shape1 [3744357] := by
  apply batch_proves (data := [
    [459292187237344532761338,456931004004705803176694,452208637539428344007406,1669988897784239128316665,1669988897784239665187573,1669988897784240738929389,27022895331443525854,104828880061,100533904605,104963089598,79331066880]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_8 : Denied shape1 [3613541] := by
  apply batch_proves (data := [
    [139859068153,139859068149,27707444599587907889,139724850426,139724850422,27743473396606871858,1682340707550957,1647156335462109,1684539730798318,1649355358709470,139859068093,139724850366,79331066880]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_9 : Denied shape1 [2696037,4794953,4794729] := by
  apply batch_proves (data := [
    [139724850426,139724850422,139724850414,139859068153,139859068149,139859068141,100533920989,104828880061,104963089598,100668122334,79331066880],
    [1700570557652041813209350585802821632],
    [104292001017,79066825969,79066825961,79066825945,10648826070666441139416992768]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_10 : Denied shape1 [4792937,3746409] := by
  apply batch_proves (data := [
    [104292017401,103755146485,102681404653,100533920989,123919752207708563708873006911226,123919713522082336040739416313590,123919636150829880704472235118318,123919481408324970031937738510046,104963089598,104828880061,79335261184],
    [65035670858343155961,28177085669234968826,104962630846,104828413117,79335261184]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_11 : Denied shape1 [3744617,3615593,2698089] := by
  apply batch_proves (data := [
    [1708728986715897,1699932893660917,1682340707550957,1710928009963258,1702131916908278,1684539730798318,100668138718,100533920989,104828880061,104963089598,79335261184],
    [2300316305327921,105096914110,105096922301,71542244658,246731566426626753853030934777344],
    [104962630846,25054735975585209766142718013231301923328]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_12 : Denied shape1 [4792713,3744393] := by
  apply batch_proves (data := [
    [95702607097,95165736181,94091994349,91944510685,28031703850755877114,27887588662143150326,27599358284917696750,27022897530466781406,104963089598,79066825728],
    [28031703911942326522,27887588723866470646,27599358347714758894,95702607097,95165736181,94091994349,91944510685,27023038199218972894,104963089598,104828880061,79335261184]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_13 : Denied shape1 [3613577] := by
  apply batch_proves (data := [
    [2834697613338361,2825901520316149,94091994349,91944510685,1684539730798318,1649355358709470,3973722944022206,71542244602,72079115510,103352493362,1721914535970493,79335261184]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_14 : Denied shape1 [2696073,4794989] := by
  apply batch_proves (data := [
    [1708728986715897,1699932893660917,1682340707550957,104829150397,1710928009963258,1702131916908278,1684539730798318,91944510685,100668138718,104963105982,79335261184],
    [95702607097,104430953722,93494928832745443280352962416128]])
  decide +kernel

def words1_15_0 := [95836824826,95299953910,94226212078,92078728414,95702607097,95165736181,94091994349,91944510685,104963097790,104828880061,1440431778825914,1440432315696822,1440433389438638,1440435536922270,416770066624120480598770]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step1_15_0 : segment (shape1.read 4793197) ((shape1.read 4793197).table) words1_15_0 = true := by decide +kernel

def rest1_15_0 := resume ((shape1.read 4793197).table) words1_15_0

def words1_15_1 := [412047700141250835385066,402602967175511544957658,409686516899816012778214,400241783934076722350806,395519417451207077137102,103814368892758410821704209141248]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step1_15_1 : test (shape1.read 4793197) (rest1_15_0) words1_15_1 = true := by decide +kernel

lemma part1_15 : Denied shape1 [4793197] :=
  key_proved (splice step1_15_0 (step1_15_1))

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_16 : Denied shape1 [3746669] := by
  apply batch_proves (data := [
    [104828429501,104962647230,1710928009996026,1708728986748665,1440434995857078,1440434995857070,1440435130074805,1440435130074797,5387302874340864955972062208]])
  decide +kernel

def words1_17_0 := [6819596019823402787169897713,6742224767368066520122920169,6587482262457391786871491801,6703539141176427183551286501,6548796636265752450299858133,6471425383846442781114371277,95702607097,95165736181,94091994349,91944510685,2836827925489402,2828031832467190,2810439646422766,2775255274333918,104963089598]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step1_17_0 : segment (shape1.read 4792973) ((shape1.read 4792973).table) words1_17_0 = true := by decide +kernel

def rest1_17_0 := resume ((shape1.read 4792973).table) words1_17_0

def words1_17_1 := [20552648044520415683902704640]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step1_17_1 : test (shape1.read 4792973) (rest1_17_0) words1_17_1 = true := by decide +kernel

lemma part1_17 : Denied shape1 [4792973] :=
  key_proved (splice step1_17_0 (step1_17_1))

def words1_18_0 := [104828871869,95702607097,95165736181,94091994349,104963105982,92078728414,91944510685,1440431913043641,1440432449914549,1440433523656365,25403849129324447985,25115618753172736233,24971503565096880357,2836896635954938,2828100542932726]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step1_18_0 : segment (shape1.read 3744653) ((shape1.read 3744653).table) words1_18_0 = true := by decide +kernel

def rest1_18_0 := resume ((shape1.read 3744653).table) words1_18_0

def words1_18_1 := [2810508356888302,1497614168114905,1488818075092693,1471225889048269,5697391775188046095868496896]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step1_18_1 : test (shape1.read 3744653) (rest1_18_0) words1_18_1 = true := by decide +kernel

lemma part1_18 : Denied shape1 [3744653] :=
  key_proved (splice step1_18_0 (step1_18_1))

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_19 : Denied shape1 [4811377,4797041,4795249,3763057,3748721,4795025] := by
  apply batch_proves (data := [
    [93494928833335773987080564116992],
    [11288054433740930658152221696],
    [104296735993,104430953722,1440432852567734,1440433926309550,1440436073793182,104963097790,1529619024721026440849819429580574720],
    [1534574256447987796895634644394840064],
    [93657795329198990923335339085312],
    [2836896635954938,95702607097,23600157478549981425,23600157478549981417,23600157478549981401,336928413242728692568381011791360]])
  decide +kernel

def words1_20_0 := [2836896635954938,2828100542932726,2810508356888302,2775323984799454,95702607097,95165736181,94091994349,91944510685,718448188848564540033777,713725822365695029037801,704281089399955872828121,711364639126459229686501,701919906160720073476821,697197539680049451518669,23601124911213447345]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step1_20_0 : segment (shape1.read 4793233) ((shape1.read 4793233).table) words1_20_0 = true := by decide +kernel

def rest1_20_0 := resume ((shape1.read 4793233).table) words1_20_0

def words1_20_1 := [23601127110236702889,23601129309259958425,23601127110236702885,23601129309259958421,23601129309259958413,953346331350637322701554,953346331350637456919274,953346331350637591136986,953346367379434475883238,953346367379434610100950,953346403408231629064910,15619928450589954951467764736]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma step1_20_1 : test (shape1.read 4793233) (rest1_20_0) words1_20_1 = true := by decide +kernel

lemma part1_20 : Denied shape1 [4793233] :=
  key_proved (splice step1_20_0 (step1_20_1))

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_21 : Denied shape1 [3746705,4793009,4811637,4797301] := by
  apply batch_proves (data := [
    [104296735993,1710928009996026,104963105982,23605621913771051249,23605621913771051241,1440432043067128,1295431128581849,23600051788133173490,23600069380319217898,1440436073793242,1700570889411199974101393576019628032],
    [3971609166194426,3971608629323510,3971607555581678,3971605408098014,104963105982,93663288979747825930153255505408],
    [6335379336613278932621331456],
    [6335680996184217874572774400]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_22 : Denied shape1 [4795285,4792642,3744322] := by
  apply batch_proves (data := [
    [1295362409105137,1295362409105129,1295362409105113,1440432852567794,1440433926309610,1440436073793242,95702607097,104430953722,15619929040921796305812982784],
    [104828871865,104828871861,104828871853,104828871837,87917233338,87917266102,87917331630,87917331614,2566339197666816],
    [28176027886700570782,87917102265,87917135029,87917135021,28139996890658359453,87917102266,87917135030,87917135022,2566339474490880]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_23 : Denied shape1 [3744098,3613282] := by
  apply batch_proves (data := [
    [104828871865,104828871861,104828871853,104828871837,87917102266,87917135030,87917135022,63918778352614246558,2561941159544545,1436033191249408],
    [753849796729481803598509,744405063763742513171101,25294781975904651438,24718321223601227934,87917036730,87917036726,12399160015306644197084237042,87917036729,87917036725,1691136800958193,2566332625192448]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_24 : Denied shape1 [2695778,3597154] := by
  apply batch_proves (data := [
    [87917102265,87917135029,87917135021,100533920925,105097307261,45470908310274181278,71408026777,71944897685,73018639501,23600086974380115968],
    [1559264133039797,1541671946995373,1506487574906525,7438634666363208726327856369,7361258691541389589635665129,7206506741897751316117064921,7486123295679639191073852658,7408747320857820054381661418,7253995371214181780863061210,1561463156287158,1543870970242734,1508686598153886,1440431640413696]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_25 : Denied shape1 [2564962,1647458,4792902] := by
  apply batch_proves (data := [
    [25437771332784752882,87917036730,87917036726,25401742535900006641,87917036729,87917036725,24681166458085968029,1541671947028141,1543870970275502,24717195254970714270,2566332625192448],
    [87917102266,87917135030,87917135022,100668138654,87917102265,87917135029,87917135021,100533920925,42046833247112923136],
    [104292009145,103755138229,102681396397,100533912733,104426218682,103889347766,102815605934,100668122270,2566339470296576]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_26 : Denied shape1 [4792678,3744358,3613542] := by
  apply batch_proves (data := [
    [104292009145,103755138229,102681396397,100533912733,104426218682,103889347766,102815605934,100668122270,42047042162375264256],
    [104292017337,103755146421,102681404589,1440431774631610,1440432311502518,1440433385244334,100668122270,100533912733,42046905813546567680],
    [102815622318,100668138654,1440431908849337,1440432445720245,102681404589,100533920925,1440431774631610,1440432311502518,1693335824213746,1691136800966385,105097323645,266058827925210515947898120703488]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_27 : Denied shape1 [2696038,4794954,4794730,4792938,3746410] := by
  apply batch_proves (data := [
    [1440431774631610,1440432311502518,1440433385244334,100668122270,1440431908849337,1440432445720245,1440433519462061,100533912733,97387133641733179618,97387135840890652672],
    [115833877719876274176],
    [115833879918765312000],
    [1710928010258106,1702131917235894,1684539731191470,1649355359102622,104292017337,103755146421,102681404589,100533920925,2566339470296576],
    [105097323645,40997440689405836116417899520]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_28 : Denied shape1 [3744618,3615594,2698090] := by
  apply batch_proves (data := [
    [1708797710681785,1700001617659573,1682409431615149,1710996733929146,1702200640906934,1684608454862510,100668138654,100533920925,105097323646,105097323645,79335261184],
    [23600053987554887905,23600053987689105617,1691205524637425,1440431774631650,1440431774631634,1693404547884786,42046778272202622976],
    [104963097726,671702058583228398857434490269184]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_29 : Denied shape1 [4792714,3744394,4794990,4793198,3746670,4792974] := by
  apply batch_proves (data := [
    [105101501626,105101501622,105101501614,105101501598,23711766646209120578,5366272],
    [1649355359102622,91944510621,156636652730,156636652726,156636652718,104292017337,103755146421,102681404589,105097036926,428323046837271433780162086309376],
    [78940391771329431552],
    [4818128814999040],
    [104963097726,104828871805,1440429098665472],
    [2566339197683200]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_30 : Denied shape1 [4811378,4797042,4795250,3763058,3748722,4795026] := by
  apply batch_proves (data := [
    [2566339466331648],
    [2566339340436992],
    [4818128814999040],
    [2200072227320907362789888],
    [42046901425029679104],
    [2566339197683200]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part1_31 : Denied shape1 [4811638,4797302,4942714,4813690] := by
  apply batch_proves (data := [
    [60493645498730907648],
    [23600034198493071360],
    [87917446144],
    [156644901888]])
  decide +kernel

lemma checked1 : Denied shape1 keys1 :=
  Denied.join part1_0 (Denied.join part1_1 (Denied.join part1_2 (Denied.join part1_3 (Denied.join part1_4 (Denied.join part1_5 (Denied.join part1_6 (Denied.join part1_7 (Denied.join part1_8 (Denied.join part1_9 (Denied.join part1_10 (Denied.join part1_11 (Denied.join part1_12 (Denied.join part1_13 (Denied.join part1_14 (Denied.join part1_15 (Denied.join part1_16 (Denied.join part1_17 (Denied.join part1_18 (Denied.join part1_19 (Denied.join part1_20 (Denied.join part1_21 (Denied.join part1_22 (Denied.join part1_23 (Denied.join part1_24 (Denied.join part1_25 (Denied.join part1_26 (Denied.join part1_27 (Denied.join part1_28 (Denied.join part1_29 (Denied.join part1_30 (part1_31)))))))))))))))))))))))))))))))

def shape2 : Shape := ⟨16896,⟨1081410,112118421629947312314333385894673855369939484950123398948,[(1,0),(3,2)]⟩,2,[153224,180755,180762,181448,181889]⟩

def keys2 := [4758113,4756321,4741985,3709793,3595105,2677601,4758373,3726181,4889449,4774761,
    3857257,4774537,4758409,3726217,4905837,4774797,5954417,5036913,4905873,4776849,
    4758114,4756322,4741986,3709794,3595106,2677602,4758374,3726182,4889450,4774762,
    3857258,4774538,4905838,5954418,5036914]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma partition2 : scan shape2 keys2 [
    [225,2,233,2,194,201,2,209,2,217,2,193,182145,202,227,2,235,2,210,2,181018,182145,202,209,2,
    217,2,226,2,234,2,201,210,2,181018,210,218,2,181704,218,227,2,235,2,0,181018,210,217,2,209,
    181704,218,227,2,235,2,0,181704,218,226,2,234,2,217,227,2,235,2,0,227,235,2,153480,235,0,
    1,227,234,2,226,153480,235,0,1,234,0,1],
    [226,2,234,2,193,2,201,2,209,2,217,2,194,202,2,182145,202,210,2,218,2,181018,210,218,2,
    181704,218,227,2,235,2,0,227,235,2,153480,235,0,1],
    [194,201,181,210,186,181018,195,209,186,217,182,211,201,185,226,186,234,186,203,219,202,210,181,218,181,
    181018,210,218,181,181704,218,227,2,235,2,228,236,2,153480,236,0,1,228,235,2,227,153480,236,0,1,
    235,0,1,181011,182145,181018,203,209,185,217,181,225,181,233,181,211,226,185,234,185,201,185,219,228,236,
    202,210,2,218,2,227,2,235,2,0,210,218,2,181704,218,227,2,235,2,0,227,235,2,153480,235,
    0,1,117,117,121,117,11],
    [193,182,201,181,209,185,217,181,225,181,233,181,195,210,186,218,182,202,181018,194,182145,203,211,227,185,
    235,185,219,228,236,2,153480,236,0,1,181704,181018,182145,203,210,185,218,181,226,181,234,181,211,227,185,
    235,185,202,185,219,228,236,0,1,1,1,117,11],
    [195,210,186,218,182,202,181018,194,182145,203,211,227,185,235,185,219,229,236,2,228,153480,237,0,1,236,
    0,1,181704,181018,182145,203,210,185,218,181,225,181,233,181,212,226,185,234,185,201,185,220,229,237,196,
    202,211,185,181018,211,219,227,2,235,2,228,236,2,153480,236,0,1,181704,219,227,181,235,181,228,236,
    0,1,1,29,202,227,181,235,181,211,185,117,11,117,117,29,29,11],
    [193,182,201,181,209,185,217,181,195,202,11,211,186,181018,203,211,185,226,181,234,181,219,181,29,11],
    [225,2,233,2,194,201,2,209,2,217,2,193,182145,202,227,2,235,2,210,2,181018,182145,202,209,2,
    217,2,226,2,234,2,201,210,2,181018,210,218,2,181704,218,227,2,235,2,0,181018,210,217,2,209,
    181704,218,227,2,235,2,0,181704,218,226,2,234,2,217,227,2,235,2,0,227,235,2,153480,235,0,
    1,227,234,2,226,153480,235,0,1,234,0,1],
    [226,2,234,2,193,2,201,2,209,2,217,2,194,202,2,182145,202,210,2,218,2,181018,210,218,2,
    181704,218,227,2,235,2,0,227,235,2,153480,235,0,1],
    [194,201,181,210,186,181018,203,209,185,217,181,225,181,233,181,195,211,201,185,219,226,2,234,2,202,
    210,181,218,181,181018,210,218,181,181704,218,227,2,235,2,228,236,2,153480,236,0,1,228,235,2,227,
    153480,236,0,1,235,0,1,181011,181018,202,210,185,218,181,226,181,234,181,211,227,185,235,185,201,185,
    219,228,236,0,1,1,1,29,11,11],
    [193,182,201,181,209,185,217,181,225,181,233,181,195,210,186,218,182,202,181018,194,182145,203,211,227,185,
    235,185,219,228,236,2,153480,236,0,1,29,29,11,202,227,181,235,181,211,185,117,11],
    [195,210,186,218,182,202,181018,194,182145,203,211,227,185,235,185,219,229,236,2,228,153480,237,0,1,236,
    0,1,29,29,11,202,211,185,219,181,29,11],
    [193,182,201,181,196,210,186,218,182,211,203,185,227,186,235,186,195,186,11,29,11],
    [193,182,201,181,196,210,186,218,182,211,203,185,227,186,235,186,195,186,11,29,11]] = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part2_0 : Denied shape2 [4758113,4756321,4741985,3709793] := by
  apply batch_proves (data := [
    [103755146485,1568112705013497,1570311589857018,1561516037900022,79062631424],
    [1570242866185978,1561447310034678,1568043977148153,1559248420996853,71273808896],
    [2694150046615289,103755080949,2696348935653114,103889298678,71273808896],
    [1559250576869109,1664738723366693,1561449465906934,1711051225695994,1666937612404518,1675867403061034,27419192303802124585,1568112700819193,71273808896]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part2_1 : Denied shape2 [3595105] := by
  apply batch_proves (data := [
    [1702116083287846,1702116083287830,1568112700819193,27887469908562282742,102144533801,99997050137,1699985238476581,1699985238476565,1710911639471914,1710911639471898,27852558147174533365,28031576301081987322,1172151608542720]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part2_2 : Denied shape2 [2677601,4758373,3726181] := by
  apply batch_proves (data := [
    [1561449457518326,45722887647402133797,1666928489793318,1570245013669626,45866994039921838377,1568043977148153,1559250568480501,1675724582815530,72481768448],
    [1570242866185978,6205859596642038,6203660707612405,1568043977148153,68870472704],
    [170327139621,1568046128826105,102144533801,170998228266,170461357350,1561447310034678,1559248420996853,1570242866185978,72888615936]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part2_3 : Denied shape2 [4889449,4774761,3857257,4774537,4758409] := by
  apply batch_proves (data := [
    [21114152961450182656],
    [2825832804992757,2834628897982201,2828031828240118,2836827921229562,18664058217755052032],
    [74092381477,73555510570,73287075113,74092381478,23600069385566291968],
    [103755146485,104292017401,72079115510,71542244602,19204529824307611648],
    [71542244602,2828091147855606,103755146485,1708788046382841,19348636216290445312]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part2_4 : Denied shape2 [3726217,4905837,4774797,5954417,5036913,4905873] := by
  apply batch_proves (data := [
    [170998228266,170461357350,1567991498327801,1559195405338357,72079115510,71542244602,1174350501774848],
    [92068782957984235771255259663872],
    [25115614492560984297,24539153740257560793,24971490508392106213,24395029756088682709,95165736181,95702607097,2836827921229562,2828031828240118,5619432569729784438342028288],
    [5619432553587905221497981952],
    [1207338132309504],
    [10571495013703594051706555392]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part2_5 : Denied shape2 [4776849,4758114,4756322,4741986] := by
  apply batch_proves (data := [
    [95702607097,95165736181,95299953910,104430347514,713723772106362027248361,704279039142821760076505,76374082790,74226599126,1524002447197925,1488818075109077,15524122333836141398769798410,75837211882,73689728218,21294158201917278208],
    [2825823547729589,1568043985536697,25725827986652924090,1561447318423222,79062631424],
    [27995664119945496761,27887566733638109366,1559248429385397,1570242874574522,71273808896],
    [25690091934198007993,25726122930106009786,1702321708861110,1700122819823285,71273808896]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part2_6 : Denied shape2 [3709794,3595106] := by
  apply batch_proves (data := [
    [1700125516760757,1664803156264677,1702324405798582,1667002045302502,1535127221962474,1570242874574522,1532928332924649,1568043985536697,71273808896],
    [2652231564265190,2617047192176342,2650032675227365,2614848303138517,27455115480059087082,26878654727755663578,27419095478596274409,26842634726292850905,462229474329815244868277,462229510349816707680950,462229654473800339688122,462229618436207764572857,1180947164694016]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part2_7 : Denied shape2 [2677602,4758374,3726182,4889450] := by
  apply batch_proves (data := [
    [28212116180701284537,27420221378503117033,711971436163235999386342,1561378590557878,28212107385145133237,28212118379590322362,27276097394871109861,27455115548778563818,72481768448],
    [2825901528630965,2828100551878326,760953885113911164799673,761544216950867731942074,78261519360],
    [456325938630574246775525,27998195471144192185,5051381782750953,459277595574690495122154,1570174146709178,1559179701520053,27890102483420186806,5044784712959718,72888616057,72888615936],
    [1440429098665472]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part2_8 : Denied shape2 [4774762,3857258,4774538,4905838,5954418,5036914] := by
  apply batch_proves (data := [
    [27852945259695261877,27997069243864107193,27888976255737473206,28033100239906318522,1440429098665472],
    [73555510506,73287075049,74092381414,74092381413,1440429098665472],
    [72079115446,103755146421,71542244538,104292017337,1440429098665472],
    [266053789155453233543929770544640],
    [5619432553587905221497981952],
    [1207338132309504]])
  decide +kernel

lemma checked2 : Denied shape2 keys2 :=
  Denied.join part2_0 (Denied.join part2_1 (Denied.join part2_2 (Denied.join part2_3 (Denied.join part2_4 (Denied.join part2_5 (Denied.join part2_6 (Denied.join part2_7 (part2_8))))))))

def shape3 : Shape := ⟨16897,⟨17717821506,112118421629947312314333385894673855369939444739412440283,[(1,0),(3,2),(5,4)]⟩,3,[107052,109320,153224,180762,181448,181889]⟩

def keys3 := [2546529,3595109,3595145,2546530,3595110]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma partition3 : scan shape3 keys3 [
    [193,2,201,2,209,2,217,2,225,2,233,2,194,202,2,182145,202,210,2,218,2,181018,210,218,2,
    181704,218,226,2,234,2,109576,226,234,2,153480,234,0,1],
    [194,2,202,2,210,2,218,2,226,2,234,2,0],
    [194,201,149,210,154,181018,195,209,154,217,150,225,166,233,150,211,226,170,234,154,202,107308,203,218,109576,
    210,181704,219,227,235,2,153480,109576,181704,182145,181018,203,209,153,217,149,225,165,233,149,211,226,169,234,153,
    227,202,169,218,165,210,169,219,235,0,1,1,85,85,11],
    [193,150,201,149,209,153,217,149,225,165,233,149,195,210,154,218,150,202,181018,226,166,234,150,194,182145,
    203,211,219,227,2,109576,181704,181018,182145,203,210,153,218,149,226,165,234,149,211,202,153,219,227,165,85,
    89,85,11],
    [195,201,11,209,154,217,150,225,166,233,150,203,211,227,169,107308,181018,182145,203,209,153,217,149,225,165,
    233,149,212,226,169,234,153,228,218,165,201,169,210,169,220,236,196,202,211,153,181018,211,219,227,2,
    109576,181704,219,227,165,85,29,202,211,153,85,11,47,29,47,85,11],
    [],
    [193,2,201,2,209,2,217,2,225,2,233,2,194,202,2,182145,202,210,2,218,2,181018,210,218,2,
    181704,218,226,2,234,2,109576,226,234,2,153480,234,0,1],
    [194,2,202,2,210,2,218,2,226,2,234,2,0],
    [],
    [],
    [],
    [],
    []] = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part3_0 : Denied shape3 [2546529,3595109,3595145] := by
  apply batch_proves (data := [
    [102278317354,101741413670,102144091433,99459761429,99996632345,99593979158,101607187749,100130850074,72481768448],
    [99594044694,101607441701,99996730649,100130948378,102278563114,99459826965,101741659430,102144345385,68862084096],
    [99594233110,102278579498,101741700390,100131087642,68866278400]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part3_1 : Denied shape3 [2546530,3595110] := by
  apply batch_proves (data := [
    [93688341738,93151503590,93554132201,100130850010,101607187685,1534989774620330,99996632281,99593979094,76512494592],
    [102144345321,99996730585,101607441637,102278563050,99459826901,100130948314,99594044630,101741659366,68862084096]])
  decide +kernel

lemma checked3 : Denied shape3 keys3 :=
  Denied.join part3_0 (part3_1)

def shape4 : Shape := ⟨24576,⟨4166,112094476398739970964285440926752492843563217678909983021,[(1,0),(2,0)]⟩,2,[146056,153224,178312,181840]⟩

def keys4 := [4789025,3742497,4788801,4787009,3740481,3611457,2693953,4791077,4789061,3742533,
    4807465,4791337,4805449,4791113,3758921,4789321,3742793,4789097,3742569,4787305,
    3740777,3611753,2694249,4807501,4791373,4791149,4789357,3742829,4938577,4823889,
    4807761,4793425,4791633,4807537,4805745,4791409,3759217,3744881,4791185,4807797,
    4793461,4789026,3742498,4788802,4787010,3740482,3611458,2693954,4791078,4789062,
    3742534,4807466,4791338,4805450,4791114,3758922,4789322,3742794,4789098,3742570,
    4807502,4791374,4791150,4938578,4823890,4807762,4793426,4807538]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma partition4 : scan shape4 keys4 [
    [217,2,225,2,233,2,193,201,2,209,2,218,2,226,2,234,2,202,210,2,182096,210,219,2,227,
    2,235,2,0,219,227,2,178568,227,235,2,153480,235,0,1,202,209,2,201,182096,210,219,2,227,2,
    235,2,0,182096,210,218,2,226,2,234,2,209,219,2,227,2,235,2,0,219,227,2,178568,227,235,
    2,153480,235,0,1,219,226,2,234,2,218,178568,227,235,2,153480,178568,227,234,2,226,153480,235,0,1,
    234,0,1],
    [218,2,226,2,234,2,201,2,209,2,193,202,2,210,2,219,2,227,2,235,2,0,202,210,2,
    182096,210,219,2,227,2,235,2,0,219,227,2,178568,227,235,2,153480,235,0,1],
    [217,190,225,190,233,190,194,201,190,209,190,218,190,226,190,234,190,193,202,190,210,190,219,190,227,
    190,235,190,203,211,220,228,236,2,153480,178568,228,236,0,1,1,182096,211,220,228,236,0,1,1,1,
    1,203,211,202,210,185,182096,210,219,185,227,185,235,185,220,228,236,2,153480,178568,228,236,0,1,1,
    220,228,235,2,219,146312,227,153480,236,0,1,178568,228,236,227,235,2,153480,235,0,1,1,1,182096,211,
    220,228,236,210,219,2,227,2,235,2,0,219,227,2,178568,227,235,2,153480,235,0,1,126,126,126,
    126,220,228,236,219,226,190,234,190,201,2,209,2,218,227,190,235,190,202,2,210,2,203,211,2,
    178568,211,178568,1,227,235,190,202,2,210,2,203,211,2,153480,211,153480,1,235,202,2,210,2,203,211,
    2,178568,211,178568,1,203,210,2,202,182096,211,178568,1,210,178568,1,227,234,190,201,2,209,2,226,235,
    190,202,2,210,2,203,211,2,153480,211,153480,1,235,202,2,210,2,203,211,2,182096,211,0,1,203,
    210,2,202,182096,211,153480,1,210,153480,1,235,201,2,209,2,234,202,2,210,2,203,211,2,182096,211,
    0,1,203,210,2,202,182096,211,0,1,210,0,1,202,210,2,182096,210,203,209,2,0,209,0,1,
    1,121,121,121],
    [218,190,226,190,234,190,193,190,201,185,209,185,194,202,190,210,190,219,190,227,190,235,190,203,211,
    220,228,236,2,153480,178568,228,236,0,1,1,182096,211,220,228,236,0,1,1,1,1,220,228,236,219,
    227,190,235,190,202,2,210,2,203,211,2,178568,211,178568,1,227,235,190,202,2,210,2,203,211,2,
    153480,211,153480,1,235,202,2,210,2,203,211,2,182096,211,0,1,203,210,2,202,182096,211,0,1,210,
    0,1,121,121,121],
    [193,190,217,190,225,190,233,190,195,201,190,209,190,218,190,226,190,234,190,194,202,190,210,190,219,
    190,227,190,235,190,204,212,203,211,221,229,237,220,228,2,178568,228,236,2,153480,236,0,1,146312,178568,
    228,236,0,1,1,182096,221,229,237,211,220,228,236,2,153480,178568,228,236,0,1,1,220,228,236,0,
    1,1,1,1,1,1,182096,211,220,228,236,0,1,1,1,1,204,212,221,229,237,203,210,185,202,
    182096,211,219,185,227,185,235,185,220,228,236,2,153480,178568,228,236,0,1,1,182096,211,210,219,185,227,
    185,235,185,220,228,236,2,153480,178568,228,236,0,1,1,220,228,235,2,219,146312,227,153480,236,0,1,
    178568,228,236,227,235,2,153480,235,0,1,1,1,220,228,236,219,227,2,178568,227,235,2,153480,235,0,
    1,126,126,126,121,121,121,19,11,203,210,185,202,182096,211,219,185,227,185,235,185,220,228,236,0,
    1,1,1,19,11],
    [194,190,218,190,226,190,234,190,201,185,209,185,204,210,185,212,202,185,221,229,237,195,219,190,227,
    190,235,190,203,211,185,182096,211,220,228,236,2,153480,178568,228,236,0,1,1,220,228,236,0,1,1,
    1,203,219,185,227,185,235,185,211,185,19,11,121,121,121,19,11],
    [217,2,225,2,233,2,193,201,2,209,2,218,2,226,2,234,2,202,210,2,182096,210,219,2,227,
    2,235,2,0,219,227,2,178568,227,235,2,153480,235,0,1,202,209,2,201,182096,210,219,2,227,2,
    235,2,0,182096,210,218,2,226,2,234,2,209,219,2,227,2,235,2,0,219,227,2,178568,227,235,
    2,153480,235,0,1,219,226,2,234,2,218,178568,227,235,2,153480,178568,227,234,2,226,153480,235,0,1,
    234,0,1],
    [218,2,226,2,234,2,201,2,209,2,193,202,2,210,2,219,2,227,2,235,2,0,202,210,2,
    182096,210,219,2,227,2,235,2,0,219,227,2,178568,227,235,2,153480,235,0,1],
    [217,190,225,190,233,190,194,201,190,209,190,218,190,226,190,234,190,193,202,190,210,190,219,190,227,
    190,235,190,203,211,220,228,236,2,153480,178568,228,236,0,1,1,182096,211,220,228,236,0,1,1,1,
    1,203,211,202,210,185,182096,210,219,185,227,185,235,185,220,228,236,2,153480,178568,228,236,0,1,1,
    220,228,235,2,219,146312,227,153480,236,0,1,178568,228,236,227,235,2,153480,235,0,1,1,1,182096,211,
    220,228,236,210,219,2,227,2,235,2,0,219,227,2,178568,227,235,2,153480,235,0,1,126,126,126,
    126,203,209,185,201,182096,211,218,185,226,185,234,185,220,228,236,202,210,2,182096,210,219,2,227,2,
    235,2,0,219,227,2,178568,227,235,2,153480,235,0,1,121,121,121,19,11],
    [218,190,226,190,234,190,193,190,201,185,209,185,194,202,190,210,190,219,190,227,190,235,190,203,211,
    220,228,236,2,153480,178568,228,236,0,1,1,182096,211,220,228,236,0,1,1,1,1,203,210,185,202,
    182096,211,219,185,227,185,235,185,220,228,236,0,1,1,1,19,11],
    [193,190,204,209,185,212,201,185,217,185,225,185,233,185,195,218,190,226,190,234,190,194,202,190,210,
    190,219,190,227,190,235,190,203,211,221,229,237,220,228,2,178568,228,236,2,153480,236,0,1,146312,178568,
    228,236,0,1,1,182096,221,229,237,211,220,228,236,2,153480,178568,228,236,0,1,1,220,228,236,0,
    1,1,1,1,1,1,203,210,185,202,182096,211,219,185,227,185,235,185,221,229,237,220,228,236,2,
    153480,178568,228,236,0,1,1,1,1,1,19,11,202,219,185,227,185,235,185,211,185,19,11,19,11],
    [194,190,201,185,209,185,218,190,226,190,234,190,203,211,185,19,11],
    [194,190,201,185,209,185,203,211,185,19,11]] = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_0 : Denied shape4 [4789025,3742497,4788801,4787009] := by
  apply batch_proves (data := [
    [1297701966710518,1297703040452334,1297705187935966,104426226938,104292009209,21261533700406904832],
    [1438369787676412,1438370056111866,1719715378636510,1702131782715126,1684539596670702,104292009209,101741872422,79196849152],
    [104292009209,71944897777,73018639593,75166123225,5707986459772005268085279744],
    [1719914431776502,1719915505518318,1719917653001950,104291984633,5706744385147660339710528512]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_1 : Denied shape4 [3740481,3611457] := by
  apply batch_proves (data := [
    [104292009209,27311125772539791654,1719779131918070,1719779131918062,1719715378636510,5706445160944384062148054016],
    [1708851271304953,64492844503351167214,63916383751047743710,447483935905034782378790,438039202939295626169110,27707336847062468913,173682181310,319996283075352632232448]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_2 : Denied shape4 [2693953,4791077,4789061] := by
  apply batch_proves (data := [
    [1216199585171190,1216199585171182,1719715378636510,104962835646,1708715971585785,27311055269590468902,20106369260794677248],
    [104694662396,104426226938,7331828902471414,7314236716426990,7279052344338142,104292009209,79196849152],
    [101966171240241563894,101966171241315305710,101966171243462789342,5086557442811641,1713118308869882,102001073800458938620,5706744385147660339714722816]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_3 : Denied shape4 [3742533,4807465,4791337,4805449] := by
  apply batch_proves (data := [
    [101966170967498557686,101966170967498557678,461638635952041216756518,27022895327668603102,1708720262358777,28211845561250359548,28211845561250359546,5706744385219715734595177472],
    [28177083539329648886,79201043456],
    [1719715378644732,103889356022,102815614190,100668130526,71676462329,104426226938,79201043456],
    [5706749125998044178750114816]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_4 : Denied shape4 [4791113,3758921,4789321] := by
  apply batch_proves (data := [
    [101966170834350582006,101966170834350647534,101966170834350778590,1708720262358777,28103759177042684156,28031701583004756218,79201043697,79201043689,79201043673,2861210545136271073459791285207437312],
    [105097012414,72079115558,72079115510,19529914966507259904],
    [3971583916451574,3971583916451566,3971583916451550,1708720266569465,462222877792003629837052,104963597502,2836827921262330,6335119590386789117341993984]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_5 : Denied shape4 [3742793,4789097] := by
  apply batch_proves (data := [
    [21258206645057489142,21258206645057489134,71676462329,1721914401908476,1649355358807774,462229652479079400614650,104962639038,6335119590386789117341993984],
    [27887586731005839606,27599356354854127854,27022895602550704350,1708720262375161,1297493119731441,1297493253949161,1297493388166873,5707381978414327979881532416]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_6 : Denied shape4 [3742569,4787305,3740777] := by
  apply batch_proves (data := [
    [3960726234334969,21259279700085180668,21259279700085180666,173682533566,1649355358807774,72079115510,73152857326,1666938954581798,6335119590386789117341993984],
    [2828159875573494,2810567689529070,2775383317440222,104291984633,75434558705,75434558697,73287075033,5707381978413202011255213056],
    [64782343379433629942,64494113003281918190,104963073214,46442559865589229817,5027123815868126,6335119590386789117341993984]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_7 : Denied shape4 [3611753,2694249,4807501] := by
  apply batch_proves (data := [
    [2669702157575918,2634517785487070,71676462329,242405852350,72079115510,103218267441,72079115572,1174418147509760],
    [71676462329,27887850355826174198,27599602387488418030,104962647230,92078728414,1174418147509760],
    [5097552542770934,5706777478644811438953073664]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_8 : Denied shape4 [4791373,4791149,4789357] := by
  apply batch_proves (data := [
    [2828169128781558,2810576942737134,2775392570648286,1708720262375161,21258129473080920294,21258131672104175830,21258131672104175822,1531890634788081871243051148865703936],
    [173019874553,1363662262320380848384758,1358939895837511203105518,1349495162871771912547038,104963105982,21261654919567378673,21261654919567378665,21261654919567378649,15562505101385841298125097984],
    [26627241833289362207756258545,26549870580834028139598318825,26395128075923357804124966105,104292009209,2828100542932726,2810508356888302,2775323984799454,336928393899915578725518526123520]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_9 : Denied shape4 [3742829,4938577,4823889,4807761] := by
  apply batch_proves (data := [
    [2828100542932726,2810508356888302,24539089696397986009,2834628898047737,104963097790,92078728414,24433325883674069206,24145095507522357454,1440432315696822,1440433389438638,1440434735810278,329404122550745337694720],
    [5706777478679710006872378368],
    [650619302602931091540480],
    [3971583916451574,93494890147709546316679230787072]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_10 : Denied shape4 [4793425,4791633,4807537,4805745] := by
  apply batch_proves (data := [
    [9583981028714230,9566388842669806,9531204470580958,173019874553,58158368759740369126,58158368759874586838,58158368759874586830,1531890634788081280983269587179016192],
    [1708720262375161,1531890634788081871243051148865703936],
    [2828169262999286,39705021087381194993,5707381978450358906935839744],
    [25582858487260555510,93494890147709546316679230787072]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_11 : Denied shape4 [4791409,3759217] := by
  apply batch_proves (data := [
    [25581745575469017334,25293515199317305582,24717054447013882078,173019874553,21258127205875058873,416198252300066304822001,411475885819395682863849,402031152855855415691993,386665014013656211393254,386665013978471839304406,386665013960879653259982,1531971769378558884969041737096892416],
    [27887729395860809974,104962679998,2423530201286358,169558413392404525913988390718976]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_12 : Denied shape4 [3744881] := by
  apply batch_proves (data := [
    [25581886316849694966,25293655939624241390,2834628898047737,1508617870255838,104963630270,20562321222000785992963853494,20562321221964757195944889518,1440432584132340,1440432852567794,1440433657874156,1440433926309610,173816161468,173816161466,42880070094944209110,42591839718792497358,11664669194326910495134584038,1701458145101021958154824431102332928]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_13 : Denied shape4 [4791185,4807797,4793461] := by
  apply batch_proves (data := [
    [721365080407091500329718,716642713924221855124206,707197980958482564704990,173019874553,1550390726248177,1532798540203753,1497614168114905,104963105982,103819311283758898199401322253824],
    [348295105065068974312166,348294528604316670888662,1561394428454646,1532215331614777435411860726432665600],
    [43850595402459924721,43562365026442430697,42985904274273224921,2423599046592244,2423598912374514,2423599046592236,2423598912374506,2423599046592220,2423598912374490,173019874553,39704873684363643110,39704875883386898646,39704875883386898638,1561385842542326,1543793656497902,1508609284409054,1700895412220578945442607894653571072]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_14 : Denied shape4 [4789026,3742498,4788802,4787010] := by
  apply batch_proves (data := [
    [28212267849946900662,28212267849946900654,28212267849946900638,104426226874,27995672778599704761,1698055706641957073509919977455489024],
    [28176236853904689340,28176232455858194618,1066729599960381301271198,28212267849946900662,28212267849946900654,1973404652128049454688998,46444668721391732921,2564140317017600],
    [5086557434422969,71944897713,73018639529,75166123161,103660853457589639881331774066176],
    [1719983155447478,1719984229189294,1719986376672926,27997792774318459065,5706744385147660339710528512]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_15 : Denied shape4 [3740482,3611458] := by
  apply batch_proves (data := [
    [27997792774318459065,104962737278,43451945748061489382,72079115446,73152857262,1508673981515422,1174418143315456],
    [104962688126,1543924925597358,1508742700992158,1526331665811174,1491147293722326,760914901858435312126649,1691196808234737,319996283075352632232448]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_16 : Denied shape4 [2693954,4791078,4789062,3742534] := by
  apply batch_proves (data := [
    [27023035999658887326,28212256850552432825,173682312318,1216129523517110,1216129523517102,27311268575504763110,20106369260794677248],
    [104963097782,104963097774,104963097758,104292009145,16229572977056622656025005056],
    [104292009145,28175816764629715126,28175816765703456942,28175816767850940574,42046903684584966144],
    [461632581869633921878710,461632581887226107923118,282375507227175814103681464274662,138857618495026833566,760935438521096493599417,5706758552321416280783457280]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_17 : Denied shape4 [4807466,4791338,4805450,4791114,3758922,4789322] := by
  apply batch_proves (data := [
    [4359107842220623142713351222671183872],
    [3973920373868217,104963097782,104963097774,104963097758,184770733178491755843821999492608],
    [6335119608835749942560558080],
    [120123701706632014006,119835471330480302254,119259010578176878750,1708720262358713,105097315454,1440429098665472],
    [28175959708255201462,105097315558,5706749107586200940568382464],
    [46335599374439229622,46047368998287583406,45470908245984290974,1708728991205049,3029879845893492787196237419217162240]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_18 : Denied shape4 [3742794,4789098,3742570,4807502] := by
  apply batch_proves (data := [
    [46625076674233182390,46625059082047137966,1440431908849337,1368348852350885288290974,173682312318,1440429098665472],
    [458685534621428237888185,23600159549944760497,23600159549944760489,23600159549944760473,103814358919101948870650954255872],
    [27023106450817099934,46628333688870406326,46628333688870406318,65105755993071233150,157133285783756982457,2260913306087308688698086,1440429098665472],
    [1719724102657718,5706777478644811438953073664]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_19 : Denied shape4 [4791374,4791150,4938578,4823890,4807762] := by
  apply batch_proves (data := [
    [87917282484,87917348012,87917347996,46335599374439229622,46047368998287583406,45470908245984290974,104296203449,42046903613982247078,42046903613982247062,42046903613982247054,15610257634364870476724964352],
    [46442687348951599289,62296356453865244849,62008126077713533097,61431665325410109593,1702131916613302,1684539730568878,1649355358480030,1700651870459029809455755425923207168],
    [8195907598755328],
    [21259402776672266240],
    [1719724102657718,26142462504054616624809905152]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part4_20 : Denied shape4 [4793426,4807538] := by
  apply batch_proves (data := [
    [46442687348951599289,1561394428454582,1543802242475694,1508617870517918,87917282484,87917298866,87917348012,87917364394,87917347996,87917364378,25006551470501300390,24430090718197876886,24141860342046165134,3711268667466123980048896],
    [114975766258495591193776016226953581302272]])
  decide +kernel

lemma checked4 : Denied shape4 keys4 :=
  Denied.join part4_0 (Denied.join part4_1 (Denied.join part4_2 (Denied.join part4_3 (Denied.join part4_4 (Denied.join part4_5 (Denied.join part4_6 (Denied.join part4_7 (Denied.join part4_8 (Denied.join part4_9 (Denied.join part4_10 (Denied.join part4_11 (Denied.join part4_12 (Denied.join part4_13 (Denied.join part4_14 (Denied.join part4_15 (Denied.join part4_16 (Denied.join part4_17 (Denied.join part4_18 (Denied.join part4_19 (part4_20))))))))))))))))))))

def shape5 : Shape := ⟨24608,⟨138416198,112094476398739970964095551224387242363757579183659529956,[(1,0),(2,0),(4,3)]⟩,3,[178312,181840]⟩

def keys5 := [4643617,4641601,4512577,3595073,4643653,5692233,4660041,4643913,4643689,4641897,
    4512873,3595369,4643949,5692529,4660337,4646001,4643618,4641602,4512578,3595074,
    4643654,5692234,4643914,4643690]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma partition5 : scan shape5 keys5 [
    [234,2,201,2,209,2,217,2,225,2,193,202,2,210,2,218,2,226,2,235,2,0,202,210,2,
    182096,210,218,2,226,2,235,2,0,218,226,2,178568,226,235,2,0,235,0,1],
    [235,2,202,2,210,2,218,2,226,2,193,2,0],
    [217,182,225,174,233,174,194,218,182,226,174,201,174,209,174,234,174,193,219,182,202,174,210,174,235,
    174,203,211,227,169,38,110,110,219,202,182,210,182,235,182,203,211,227,236,2,0,178568,182096,211,227,
    236,0,1,1,1,227,202,174,210,174,235,174,203,211,236,0,1,1,1,38,219,234,182,227,236,
    201,2,209,2,218,226,174,235,174,202,2,210,2,203,211,2,178568,211,178568,1,226,235,174,202,2,
    210,2,203,211,2,182096,211,0,1,235,202,2,210,2,203,211,2,182096,211,0,1,203,210,2,202,
    182096,211,0,1,210,0,1,105,113,105],
    [218,182,226,174,234,174,193,174,201,169,209,169,194,219,182,202,174,210,174,235,174,203,211,227,169,
    38,110,110,219,235,182,227,236,202,2,210,2,203,211,2,182096,211,0,1,105,113,105],
    [217,182,225,174,194,219,182,227,174,38,220,233,182,228,204,209,169,212,201,169,237,195,218,182,226,
    174,234,174,219,202,177,210,177,235,182,203,211,177,182096,211,227,236,2,0,178568,227,236,0,1,1,
    227,235,174,236,202,2,210,2,203,211,2,182096,211,0,1,105,38,203,210,169,218,177,226,169,234,
    169,202,182096,211,235,169,219,177,105,19,11,105,19,11,113,105],
    [218,182,226,174,220,194,182,234,182,201,177,209,177,228,204,210,169,212,202,169,237,195,219,182,235,
    174,227,174,38,203,235,169,211,169,19,11,105,19,11,38,38],
    [234,2,201,2,209,2,217,2,225,2,193,202,2,210,2,218,2,226,2,235,2,0,202,210,2,
    182096,210,218,2,226,2,235,2,0,218,226,2,178568,226,235,2,0,235,0,1],
    [235,2,202,2,210,2,218,2,226,2,193,2,0],
    [217,182,225,174,233,174,194,218,182,226,174,219,202,182,210,182,235,182,193,182,227,203,211,236,2,
    0,182096,211,236,0,1,1,38,38,219,201,177,209,177,234,182,203,210,177,202,182096,211,226,169,235,
    177,218,177,227,236,0,1,1,19,11,105],
    [218,182,226,174,234,174,219,194,182,202,177,210,177,235,182,203,211,177,19,11,38],
    [217,182,225,174,220,193,182,228,204,209,169,212,201,169,233,169,195,218,182,226,174,219,235,182,194,
    182,202,177,210,177,203,211,177,19,11,38,202,235,169,211,169,19,11,19,11,38,38],
    [218,182,226,174,219,195,182,235,182,202,177,11,38],
    [218,182,226,174,219,195,182,202,177,11,38]] = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part5_0 : Denied shape5 [4643617,4641601,4512577,3595073] := by
  apply batch_proves (data := [
    [2740198542731022,2757789655033622,2810489297962734,2828081484007158,74092381184],
    [1702116083386134,103893378294,1684592746833678,102819701998,71273808896],
    [25113333901299812585,26267370311783549193,1543860501087982,26446399327646517518,1262448875144704],
    [1691189682112305,27599338420140247278,1614161188488974,27887551205179656438,1631752300791574,1673598569809705,19348638350754973696]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part5_1 : Denied shape5 [4643653,5692233,4660041,4643913,4643689,4641897] := by
  apply batch_proves (data := [
    [26734629699499067670,26446416916607142158,1543856197732078,1561447310034678,79201043456],
    [75300340736],
    [1684529937393390,72079115510,2757654355363606,1297494734538240],
    [2828020956473078,2810429844236014,1297494734538240],
    [1543929216370414,1561520328673014,4991999421712142,5009591607756566,1297494734538240],
    [94225507566,95299314934,1183147668538880]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part5_2 : Denied shape5 [4512873,3595369,4643949,5692529,4660337,4646001] := by
  apply batch_proves (data := [
    [25581714791961987318,94225507566,1297494734538240],
    [1691117741410097,1673525555365673,2687484932654838,2669893820352238,72213333300,73287075116,1192012489426432],
    [95299314934,94225507566,2658833600087785,2676426859874033,172094150421263699907507629592064],
    [641100670066232817355264],
    [171543438574,103893394678,118792709889819937041,2658833600087785,6054331669284593,21260440718211549184],
    [44714125311873181961,45002373281284679953,10194289423844610340202482688]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part5_3 : Denied shape5 [4643618,4641602,4512578,3595074] := by
  apply batch_proves (data := [
    [2740198542730958,1543924787185326,1702326406481590,1491151454471894,74092381184],
    [2599524799350478,1543787478255278,2617115911653078,1561378590557878,71273808896],
    [1702257825416886,46046082498820253870,1491151601272534,26446399323347355854,79196849152],
    [27707695497220196593,26446329024400591054,1561516033705654,27599250529007437998,2617047192176342,1532930492991209,19528806522958120960]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part5_4 : Denied shape5 [4643654,5692234,4643914,4643690] := by
  apply batch_proves (data := [
    [27599338425508956334,27887551208400881846,1614162262288078,1631754448332502,79201043456],
    [75300340736],
    [2828039214319286,2810445954598574,1297494734538240],
    [27599602445742770350,27887850413006784694,62007965478534777001,62296178261426702513,75300340736]])
  decide +kernel

lemma checked5 : Denied shape5 keys5 :=
  Denied.join part5_0 (Denied.join part5_1 (Denied.join part5_2 (Denied.join part5_3 (part5_4))))

def shape6 : Shape := ⟨24610,⟨8736739398,112094476398739970964095551224387241689133836127278315236,[(1,0),(2,0),(4,3),(5,3)]⟩,4,[69987,153224,181840]⟩

def keys6 := [3578689,3578985,3726449,3578690]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma partition6 : scan shape6 keys6 [
    [202,2,210,2,226,2,234,2,193,2,217,2,0],
    [2],
    [193,182,217,182,201,177,209,177,225,142,233,142,194,218,182,70243,218,226,182,234,182,227,235,202,2,
    210,2,203,211,2,182096,211,0,1,113,113,73],
    [194,182,226,142,234,142,218,182,73],
    [193,182,217,182,195,218,182,201,182,209,182,225,142,233,142,194,70243,219,202,182,210,182,226,182,234,
    182,204,212,228,236,203,211,177,182096,211,227,235,2,153480,235,0,1,78,46,38,19,11,73,218,202,
    177,210,177,226,182,234,182,203,212,177,19,11,73],
    [194,182,218,182,201,177,209,177,225,142,233,142,195,202,182,210,182,226,142,234,142,219,182,73,73],
    [202,2,210,2,226,2,234,2,193,2,217,2,0],
    [2],
    [193,182,217,182,201,177,209,177,225,142,233,142,194,218,182,70243,218,202,177,210,177,226,182,234,182,
    203,211,177,19,11,73],
    [194,182,202,177,210,177,226,142,234,142,218,182,73],
    [193,182,217,182,204,209,177,212,201,177,228,233,137,236,225,137,195,218,182,226,142,234,142,194,70243,
    202,70243,203,210,137,211,219,177,46,19,11,202,211,137,19,11,46,38,19,11],
    [194,182,218,182,201,177,209,177,225,142,233,142,203,211,177,19,11],
    [194,182,201,177,209,177,203,211,177,19,11]] = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part6_0 : Denied shape6 [3578689,3578985,3726449,3578690] := by
  apply batch_proves (data := [
    [1691195730503473,1702122123110134,1614229916559118,2405940959643136],
    [103218201905,81610921065150679305,72079115264],
    [103888725238,1473423700469454,2588465929856777,72347550720],
    [26446416916208888014,27887568796291958966,1691258409977585,2405940959643136]])
  decide +kernel

lemma checked6 : Denied shape6 keys6 :=
  part6_0

def shape7 : Shape := ⟨25600,⟨528966,112094475667788445592044609355153524969548663695684520228,[(1,0),(2,0),(3,1)]⟩,3,[153224,181441]⟩

def keys7 := [4774209,4758081,3725889,4774469,4905545,4776521,4776297,4774505,4760169,3727977,
    4758377,3726185,4776557,4774765,4907633,4792945,4905841,4776817,3744625,4774801,
    4793205,4774210,4758082,3725890,4774470,4905546,4776522,4774506,4758378,3726186,
    4774766,4905842]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma partition7 : scan shape7 keys7 [
    [226,2,234,2,209,2,217,2,193,201,2,181697,201,210,2,218,2,227,2,235,2,0,210,218,2,
    181697,218,227,2,235,2,0,227,235,2,153480,235,0,1],
    [227,2,235,2,210,2,218,2,193,2,201,2,0],
    [209,185,217,182,225,182,233,182,194,201,188,193,181697,202,227,188,235,188,210,185,218,182,211,219,228,
    236,2,153480,236,0,1,181697,219,228,236,0,1,1,1,181697,219,226,182,234,182,228,236,218,227,182,
    235,182,201,2,210,2,202,211,2,0,211,0,1,227,235,182,201,2,210,2,202,211,2,153480,211,
    153480,1,235,201,2,210,2,202,211,2,0,211,0,1,202,210,2,201,211,2,0,211,0,1,210,
    181697,1,121,121,121],
    [210,185,218,182,226,182,234,182,193,182,201,185,194,202,188,181697,219,227,182,235,182,228,236,202,211,
    2,0,211,0,1,121,121,121],
    [209,185,217,182,194,202,188,181697,212,225,185,233,185,201,185,220,229,237,195,203,210,185,218,182,226,
    182,234,182,202,211,185,227,185,235,185,219,228,236,2,153480,236,0,1,228,236,0,1,1,211,219,
    227,2,235,2,228,236,2,153480,236,0,1,181697,228,236,219,227,2,235,2,0,227,235,2,153480,235,
    0,1,118,118,181697,203,210,185,226,185,234,185,211,218,185,227,185,235,185,202,185,219,228,236,0,
    1,1,1,19,11,121,121,121,19],
    [210,185,218,182,193,182,201,185,225,182,233,182,195,202,188,219,182,226,182,234,182,194,181697,228,236,
    203,211,185,212,220,227,2,235,2,0,28,19,28,121,121,211,227,185,235,185,203,185,11,19],
    [226,2,234,2,209,2,217,2,193,201,2,181697,201,210,2,218,2,227,2,235,2,0,210,218,2,
    181697,218,227,2,235,2,0,227,235,2,153480,235,0,1],
    [227,2,235,2,210,2,218,2,193,2,201,2,0],
    [209,185,217,182,225,182,233,182,194,201,188,193,181697,202,227,188,235,188,210,185,218,182,211,219,228,
    236,2,153480,236,0,1,181697,219,228,236,0,1,1,1,181697,211,226,185,234,185,201,185,219,228,236,
    202,210,2,218,2,227,2,235,2,0,210,218,2,181697,218,227,2,235,2,0,227,235,2,153480,235,
    0,1,121,121,121,19],
    [210,185,218,182,226,182,234,182,193,182,201,185,194,202,188,181697,211,227,185,235,185,202,185,219,228,
    236,0,1,1,1,19],
    [209,185,217,182,194,202,188,181697,211,202,185,226,185,234,185,219,195,227,182,235,182,203,210,182,218,
    182,229,237,228,236,2,153480,236,0,1,1,1,11,11,28,19],
    [210,185,193,182,218,182,201,185,195,202,188,226,182,234,182,219,182,28,19],
    [210,185,193,182,218,182,201,185,195,202,188,219,182,28,19]] = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part7_0 : Denied shape7 [4774209,4758081,3725889,4774469,4905545,4776521] := by
  apply batch_proves (data := [
    [104292001017,103889347830,1174418143315456],
    [1561447310034678,1568043981342457,20972175088016164864],
    [1702186945873654,1708783612987129,27419201099895146793,27311108111634270502,71273808896],
    [1568043977148153,1561447310034678,1163354441778688],
    [21078047061178320896],
    [71676462329,1702122521519862,3967253914109692,1180947168888320]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part7_1 : Denied shape7 [4776297,4774505,4760169,3727977,4758377,3726185] := by
  apply batch_proves (data := [
    [1702122521503478,28069126906369444089,1719732294723324,5629106319022072933218520064],
    [1702123058390774,1165622050293500,3960587726464761,1174350501774848],
    [71676462329,1702122521519862,19240540960689489920],
    [27887584189052127478,71676462329,1673535755913001,19240540960689489920],
    [1708719188633337,1702122521519862,1167752354072316,1180947168888320],
    [64312698046091626793,64204613854460643622,1568114848302841,73287075116,1561518181189366,139993285884,1180947168888320]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part7_2 : Denied shape7 [4776557,4774765,4907633,4792945,4905841] := by
  apply batch_proves (data := [
    [2834687815034617,1702122521519862,1279969514751718,1279969514751702,343571222001553430809088],
    [1708720262375161,411475710284563906300649,402030977283640378002137,78525760742,78525760726,2293650918737596,1702123058390774,10609874813632204336141437952],
    [5629106337504843604919585792],
    [164421551353,172617213174,43563489139097602281,42987028386794178777,1518910051107741237328237827543011328],
    [92702579508919045231529487764992]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part7_3 : Denied shape7 [4776817,3744625,4774801,4793205,4774210] := by
  apply batch_proves (data := [
    [164018889974,104296137977,43454276436362299622,42877815684193093846,73421292780,75568776412,5697104301200463260588968960],
    [232742561014,233145222393,72750204089,1015938797931424622054121,1497677380454105,19348638346862659584],
    [96238879993,1286566316082921,1286566316082905,1702139303405302,5658086301535823228211039232],
    [711917826562248010656486,702473093596508720229078,411457403081709863308009,402012670115970707098329,164421551353,164018889974,4177457358079983564149614747829932032],
    [25869846417156081846,2834756546995897,1174418143315456]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part7_4 : Denied shape7 [4758082,3725890,4774470,4905546,4776522,4774506] := by
  apply batch_proves (data := [
    [1702122521511606,1708719188616889,20972175088016164864],
    [1568112700819129,1532930492991209,24536820303718779033,1561516033705654,19674012425230747648],
    [1702122525705910,1708719192811193,1163354441778688],
    [42046892627862751232],
    [3953991599965878,71676462265,23600141951043635200],
    [759182888621734285683382,101784045667425134777,23600141951043635200]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part7_5 : Denied shape7 [4758378,3726186,4774766,4905842] := by
  apply batch_proves (data := [
    [1568043981342393,27887575392556599478,23600148547710748672],
    [458687265995992701389545,341493638403981625526,1568043981342393,451607775471791843558,1180947168888320],
    [27888976255737473206,27997069243864107193,23601268054151923878,23601268054151923862,949862273502281799305926,343571222001553430809088],
    [92702579508919045231529487764992]])
  decide +kernel

lemma checked7 : Denied shape7 keys7 :=
  Denied.join part7_0 (Denied.join part7_1 (Denied.join part7_2 (Denied.join part7_3 (Denied.join part7_4 (part7_5)))))

def shape8 : Shape := ⟨25601,⟨17717269062,112094475667788445592044609355153524969548623484973561563,[(1,0),(2,0),(3,1),(5,4)]⟩,4,[181441]⟩

def keys8 := [3594817,3596905,3595113,3613553,3594818,3595114]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma partition8 : scan shape8 keys8 [
    [210,2,218,2,226,2,234,2,193,2,201,2,0],
    [2],
    [209,153,217,150,225,166,233,150,194,201,156,193,181697,202,227,172,210,153,218,150,235,156,47,181697,219,
    226,166,234,150,227,218,166,235,201,2,210,2,202,211,2,0,211,0,1,105,89,89],
    [210,153,218,150,226,166,234,150,193,150,201,153,194,202,156,181697,219,227,166,89,89],
    [194,201,156,202,228,172,210,153,218,150,236,156,47,181697,212,225,169,233,153,228,217,166,201,169,209,
    169,220,236,195,203,210,153,218,150,226,166,234,150,202,211,153,227,169,219,235,2,47,89,211,219,
    227,2,235,2,47,181697,227,219,166,235,0,1,86,181697,203,210,153,226,169,234,153,211,218,153,202,
    153,219,227,169,89,89,19,11,105,89,89,19],
    [209,153,217,150,225,166,233,150,194,202,156,181697,212,226,169,234,153,228,202,169,218,166,210,169,220,
    236,195,203,211,153,219,150,227,166,86,181697,203,211,153,19,11,47,28,47,19],
    [210,2,218,2,226,2,234,2,193,2,201,2,0],
    [2],
    [209,153,217,150,225,166,233,150,194,201,156,193,181697,202,227,172,210,153,218,150,235,156,47,181697,211,
    226,169,234,153,227,202,169,218,166,210,169,219,235,0,1,1,47,19],
    [],
    [],
    [],
    []] = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part8_0 : Denied shape8 [3594817,3596905,3595113,3613553,3594818,3595114] := by
  apply batch_proves (data := [
    [101741413670,102144091433,99593930006,99996607769,71273808896],
    [99996575001,102144058665,68866278400],
    [101741389094,102144091433,99593905430,99996607769,68866278400],
    [168766470566970243609788772519424],
    [93151569126,1526195292210854,93554230505,99593929942,75975623680],
    [99996607705,102144091369,99593905366,101741389030,1209539168830976]])
  decide +kernel

lemma checked8 : Denied shape8 keys8 :=
  part8_0

def shape9 : Shape := ⟨25664,⟨67703366,112094475667788444899516782352567847769209636638029891356,[(1,0),(2,0),(3,1),(4,2)]⟩,4,[178256]⟩

def keys9 := [4641345,4657993,4641641,4791121,4660081,4643729,4641346,4641642]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma partition9 : scan shape9 keys9 [
    [235,2,218,2,226,2,193,2,201,2,209,2,0],
    [2],
    [234,185,201,185,209,185,217,166,225,166,202,210,185,193,172,218,185,235,185,194,178512,178512,210,226,185,
    235,185,227,236,193,2,218,2,194,219,2,0,219,0,1,102,114,102],
    [235,185,202,185,226,166,210,185,102],
    [201,185,209,185,233,185,203,210,185,217,185,225,172,234,185,220,228,193,166,237,202,194,172,195,178512,
    178512,211,235,185,236,218,185,226,185,219,194,2,195,227,2,178512,227,0,1,195,194,227,2,0,227,
    0,1,1,102,102,102,37,108,210,218,178,226,185,235,185,219,195,178,11,28,102],
    [202,185,210,185,234,185,236,217,166,225,166,203,218,185,226,172,211,185,102,102,102],
    [235,2,218,2,226,2,193,2,201,2,209,2,0],
    [2],
    [234,185,201,185,209,185,217,166,225,166,202,210,185,193,172,218,185,226,172,235,185,194,178512,178512,210,
    218,178,226,185,235,185,219,194,178,227,236,0,1,1,28,102],
    [235,185,202,185,218,166,226,166,210,185,102],
    [201,185,209,185,220,225,166,228,193,166,217,166,233,166,195,218,166,203,210,185,226,166,234,166,211,
    235,185,202,185,236,219,194,2,227,2,37,28,102,37,28,202,235,185,211,185,19,11,37,28],
    [202,185,210,185,234,185,217,166,225,166,219,194,166,227,166,37,28],
    [202,185,217,166,210,185,225,166,234,185,219,194,166,227,166,37,28]] = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part9_0 : Denied shape9 [4641345,4657993,4641641,4791121,4660081,4643729] := by
  apply batch_proves (data := [
    [104296006905,1638350846953241,78529954816],
    [95701976313,1286500285154816],
    [1638346552166169,2834618697303801,1286500285154816],
    [104296137977,1526200661559014,26158193136048802054,326452823642936904256000],
    [104296072441,6586573227440226379795270873,1286566316082961,647592193478343954270720],
    [173019686137,73421292780,6030143889868518,428575836338896192408326,72615986418,1286569004631552]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part9_1 : Denied shape9 [4641346,4641642] := by
  apply batch_proves (data := [
    [25006397535647959206,1708717041329849,2412541934306816],
    [1638346552166105,1568043981342393,1286500285154816]])
  decide +kernel

lemma checked9 : Denied shape9 keys9 :=
  Denied.join part9_0 (part9_1)

def shape10 : Shape := ⟨25696,⟨206115398,112094475667788444899329529997276372120673812033798256347,[(1,0),(2,0),(3,1),(4,2),(4,3)]⟩,5,[181441]⟩

def keys10 := [4643697]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma partition10 : scan shape10 keys10 [
    [2],
    [2],
    [234,166,193,166,201,169,209,169,217,166,225,166,194,202,172,181697,218,235,166,202,177,210,177,102,105],
    [235,166,194,166,202,169,210,169,102],
    [194,202,172,181697,219,225,166,233,166,227,234,166,217,166,201,169,209,169,237,195,202,172,210,178,235,
    166,203,211,218,166,226,166,236,0,1,102,102,218,202,177,210,177,235,166,203,211,177,19,11,105,
    105,113,105],
    [193,166,201,169,209,169,217,166,225,166,233,166,195,202,172,210,178,234,166,218,166,226,166,236,194,
    181697,203,211,219,177,105,102,102,102,218,235,166,203,177,11,105],
    [2],
    [2],
    [234,166,193,166,201,169,209,169,217,166,225,166,194,202,172,181697,218,235,166,202,177,210,177,102,105],
    [235,166,194,166,202,169,210,169,102],
    [],
    [],
    []] = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part10_0 : Denied shape10 [4643697] := by
  apply batch_proves (data := [
    [68857889792]])
  decide +kernel

lemma checked10 : Denied shape10 keys10 :=
  part10_0

def shape11 : Shape := ⟨26112,⟨1610310,112094475656370464050396889741868029910467739522044118820,[(1,0),(2,0),(3,1),(3,2)]⟩,4,[180363,181441,181840]⟩

def keys11 := [4756033,4756329,4774769,4758417,4756034,4756330,4774770]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma partition11 : scan shape11 keys11 [
    [227,2,235,2,193,2,201,2,209,2,217,2,0],
    [2],
    [226,182,234,182,193,182,201,185,209,185,217,182,194,202,210,185,182096,181697,218,227,182,235,182,228,236,
    202,210,2,182096,210,0,1,121,121,121],
    [227,182,235,182,194,182,202,185,210,185,118],
    [193,182,201,185,209,185,217,182,225,182,233,182,195,218,182,226,182,234,182,194,180619,228,236,219,227,
    182,235,182,203,210,2,202,182096,211,0,1,181697,121,121,121,218,227,182,235,182,228,236,203,210,2,
    202,182096,211,0,1,11,121,121,121],
    [194,182,218,182,226,182,234,182,202,185,210,185,228,236,195,203,211,185,118,118,121,118,118],
    [227,2,235,2,193,2,201,2,209,2,217,2,0],
    [2],
    [226,182,234,182,193,182,201,185,209,185,217,182,194,202,210,185,182096,181697,218,227,182,235,182,228,236,
    202,210,2,182096,210,0,1,121,121,121],
    [227,182,235,182,194,182,202,185,210,185,118],
    [193,182,201,185,209,185,217,182,225,182,233,182,195,218,182,226,182,234,182,194,180619,228,236,219,227,
    182,235,182,203,210,2,202,182096,211,0,1,28,121,121,121,202,227,185,235,185,211,185,19,11],
    [194,182,202,185,210,185,226,182,234,182,218,182,228,236,195,203,211,185,29,28,19,118,118],
    [194,182,202,185,210,185,218,182,226,182,234,182,195,227,182,235,182,203,211,185,29,28,19]] = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part11_0 : Denied shape11 [4756033,4756329,4774769,4758417,4756034,4756330] := by
  apply batch_proves (data := [
    [104291943673,103889315062,1286506731800064],
    [1708719188633337,1702122521519862,1180947168888320],
    [104296137977,103893509366,6741617964094030886425595113,6586875459183360551086460121,20969976062881564902,20970011247253653718,105403873665737495783865210375945,647573745606240566774272],
    [95702009081,1702122521552630,2658834686461673,2623650314381017,647573745606240566774272],
    [1708719188682425,1702122521544374,1286506731800064],
    [1708719188682425,1702122521544374,1180947168888320]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part11_1 : Denied shape11 [4774770] := by
  apply batch_proves (data := [
    [27995943334154602681,27887850346430597302,409704817259310036847270,400260084293570880637590,104908697952199454967641866768070,645802966261555506711040]])
  decide +kernel

lemma checked11 : Denied shape11 keys11 :=
  Denied.join part11_0 (part11_1)

def shape12 : Shape := ⟨26624,⟨266318,112094470552733421640652998924579022594130040775024462125,[(1,0),(2,0),(3,0)]⟩,3,[153224,181336,181448,181840]⟩

def keys12 := [4758305,3726113,4774693,4905769,4774953,4774729,4758601,3726409,4774989,4906065,
    4777041,4775249,4775025,4760689,3728497,4777077,4758306,3726114,4774694,4905770,
    4774954,4774730,4758602,3726410,4774990,4906066,4777042]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma partition12 : scan shape12 keys12 [
    [226,2,234,2,201,2,209,2,217,2,202,210,2,182096,210,218,2,181704,218,227,2,235,2,0,227,
    235,2,153480,235,0,1],
    [227,2,235,2,202,2,210,2,218,2,0],
    [226,190,234,190,201,190,209,190,217,190,193,202,190,210,190,218,190,227,190,235,190,203,211,219,228,
    236,2,153480,236,0,1,181704,182096,211,219,228,236,0,1,1,1,1,228,236,227,235,190,202,190,210,
    190,218,190,203,211,219,2,153480,182096,211,219,153480,1,1,235,202,190,210,190,218,190,203,211,219,2,
    181704,182096,211,219,0,1,1,203,211,218,2,202,181592,210,181704,219,0,1,182096,211,219,210,218,2,181704,
    218,0,1,1,1,113,113],
    [227,190,235,190,202,190,210,190,218,190,193,190,228,236,203,211,219,2,181704,182096,211,219,0,1,1,
    113,113],
    [226,190,234,190,193,190,229,237,201,190,209,190,217,190,194,227,190,235,190,202,190,210,190,218,190,
    228,236,204,212,220,203,211,2,182096,211,219,2,181704,219,0,1,181592,182096,211,219,0,1,1,204,212,
    220,203,211,219,2,153480,182096,211,219,153480,1,1,1,1,1,236,204,212,220,203,211,219,2,181704,182096,
    211,219,0,1,1,1,1,1,113,228,236,204,212,220,227,235,190,202,2,210,2,218,2,203,211,
    2,182096,211,219,2,153480,219,153480,1,235,202,2,210,2,218,2,203,211,2,182096,211,219,2,181704,219,
    0,1,203,210,2,218,2,202,182096,211,219,2,181704,182096,211,218,2,210,181704,219,0,1,218,0,1,
    27,19,11,113,113,113,113],
    [227,190,235,190,194,190,202,190,210,190,218,190,228,236,204,212,220,203,211,2,182096,211,219,2,181704,
    219,0,1,27,19,11,113,113],
    [226,2,234,2,201,2,209,2,217,2,202,210,2,182096,210,218,2,181704,218,227,2,235,2,0,227,
    235,2,153480,235,0,1],
    [227,2,235,2,202,2,210,2,218,2,0],
    [226,190,234,190,201,190,209,190,217,190,193,202,190,210,190,218,190,227,190,235,190,203,211,219,228,
    236,2,153480,236,0,1,181704,182096,211,219,228,236,0,1,1,1,1,228,236,227,235,190,202,190,210,
    190,218,190,203,211,219,2,153480,182096,211,219,153480,1,1,235,202,190,210,190,218,190,203,211,219,2,
    181704,182096,211,219,0,1,1,203,211,218,2,202,181592,210,181704,219,0,1,182096,211,219,210,218,2,181704,
    218,0,1,1,1,113,113],
    [227,190,235,190,202,190,210,190,218,190,193,190,228,236,203,211,219,2,181704,182096,211,219,0,1,1,
    113,113],
    [226,190,234,190,193,190,201,190,209,190,217,190,204,212,220,229,237,194,202,190,210,190,218,190,227,
    190,235,190,203,211,219,177,181704,182096,211,219,228,236,2,153480,236,0,1,181704,219,228,236,0,1,1,
    1,203,210,177,218,177,202,182096,211,227,177,235,177,219,177,27,19,11,113,113,27,19,11],
    [227,190,235,190,194,190,202,190,210,190,218,190,203,211,220,177,27,19,11],
    [227,190,235,190,194,190,202,190,210,190,218,190,203,211,220,177,27,19,11]] = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part12_0 : Denied shape12 [4758305,3726113,4774693,4905769,4774953] := by
  apply batch_proves (data := [
    [1037761296258860301945614,102819701998,100672218334,21259308495022327808],
    [1719715379029726,63342174662188599566,38556479762884200448],
    [1684608320546542,1649423948457694,98520646926,1717524945716988,1713126899222266,1704330806232822,79196849152],
    [1614162262501134,933996736032207278180864],
    [1684539596891886,1649355224803038,104426226938,103889356022,2845615290074876,79201043456]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part12_1 : Denied shape12 [4774729,4758601,3726409] := by
  apply batch_proves (data := [
    [65111381442480711932,65111377044434200826,65111368248341178614,83518301065831303406,83518301065831311582,7099765187722138393698692366,104963097790,1297494730343936],
    [75434558705,46623686808039327982,46623686810186811614,1702131782919926,1719715378652924,174628988598371014676026140659200],
    [25293513276916762862,1710919285614330,1702123192592118,24717193124662741214,73152857388,1719715378652924,104962614462,1297494730343936]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part12_2 : Denied shape12 [4774989,4906065,4777041,4775249,4775025] := by
  apply batch_proves (data := [
    [1684539596875502,1649355224786654,416272046031898719292145,2861201973648202593162786116353396736],
    [28177329914496182510,5706753829952677144554376192],
    [101963180369565460718,101963145185193371870,2841354690397948,2836956643878650,21258127274191882476,21258127274057664746,21258127274191882460,21258127274057664730,99197582893677283569,650561504526265514724088,4190268041926032708712167308141793280],
    [1719715378652924,93494367589505499091550984998400],
    [25295736281399085294,24719275529095669982,1711054988011258,1702258894989046,21259385321392441585,462229796453598976158460,104963097790,1297700892968448]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part12_3 : Denied shape12 [4760689,3728497] := by
  apply batch_proves (data := [
    [25403833598714317041,25295736350517004526,24719275598347798750,2408480761710332,2408480627492602,87786816758,1297700892968625,77447824609,77447824593,255793239459412711536163599420928],
    [2423873924499196,2423873790281466,24717054448762923230,104962647230,7409533521089087205428694254,2353367741368054,1438438377129660,1438438377129658,38553075811920906460,38553075811786688730,4928365190448881,1297700888774392,329404122546347022748160]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part12_4 : Denied shape12 [4777077,4758306,3726114,4774694,4905770] := by
  apply batch_proves (data := [
    [39709374878675110124,39709374878809327850,39709374878675110108,39709374878809327834,3802327840458481,952792962807691252599502,763870380212051345705710,763869803751299042282206,1531971922873451777986241303213510656],
    [1721983133951670,416198256842013421865649,23564113290381494272],
    [416215549556687116438193,17466965242870941861195811998,39706088234148694016],
    [46623686812334295214,46623686812334295198,461637772386812802689742,28176236853904689340,28176232455858194618,28176223659765205174,16229572976984567261010332672],
    [28212971527867508942,78904363174571542528]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part12_5 : Denied shape12 [4774954,4774730,4758602,3726410,4774990,4906066] := by
  apply batch_proves (data := [
    [1684539596981934,1649355224893086,1719715378636474,1719715378636470,1719715378644668,1698055696621163280878717488072757248],
    [1719715378636476,1719715378636474,1719715378636470,1368349430920361714002606,1368348854459609410448030,461656219130955235912398,104963097726,1297494730343936],
    [1579107141813934,1579107141813918,5706744385183682539663920128],
    [1719865723463326,65070677247113046190,104963097726,1297494730343936],
    [25403994206340384945,2845769913132718,2845769913132702,3027283707367746277888771532422909952],
    [93171110533894418850782357014326219379200]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part12_6 : Denied shape12 [4777042] := by
  apply batch_proves (data := [
    [46046243098380740782,45469782346077448350,106177025857803604334352455962254,173690963116,173690963114,173690963100,173690963098,4356917346395090702551441445572579328]])
  decide +kernel

lemma checked12 : Denied shape12 keys12 :=
  Denied.join part12_0 (Denied.join part12_1 (Denied.join part12_2 (Denied.join part12_3 (Denied.join part12_4 (Denied.join part12_5 (part12_6))))))

def shape13 : Shape := ⟨26625,⟨17717006414,112094470552733421640652998924579022594130000564313503460,[(1,0),(2,0),(3,0),(5,4)]⟩,4,[181448,181840]⟩

def keys13 := [3595041,3595337,3597425,3595042,3595338]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma partition13 : scan shape13 keys13 [
    [202,2,210,2,218,2,226,2,234,2,0],
    [2],
    [226,174,234,158,201,158,209,158,217,158,193,227,174,202,158,210,158,218,158,203,211,219,235,2,47,
    94,94,94,227,235,202,158,210,158,218,158,203,211,219,2,181704,182096,211,219,0,1,1,97,81],
    [227,174,202,158,210,158,218,158,235,158,47],
    [226,174,234,158,228,193,174,236,201,158,209,158,217,158,194,227,174,202,158,210,158,218,158,235,158,
    47,227,202,174,210,174,218,174,235,204,212,220,203,211,2,182096,211,219,2,181704,219,0,1,27,19,
    11,97,81,47,47],
    [227,174,235,158,47],
    [202,2,210,2,218,2,226,2,234,2,0],
    [2],
    [226,174,234,158,227,202,174,210,174,218,174,193,174,235,203,211,219,2,181704,182096,211,219,0,1,1,
    47,47],
    [227,174,202,158,210,158,218,158,235,158,47],
    [226,174,234,158,227,194,174,202,174,210,174,218,174,203,211,220,161,27,19,11,47],
    [227,174,235,158,47],
    [227,174,235,158,47]] = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part13_0 : Denied shape13 [3595041,3595337,3597425,3595042,3595338] := by
  apply batch_proves (data := [
    [2775446668691166,2810564070221550,79196988416],
    [1543925189838574,1508742965233374,88423900621342528973386845023744],
    [2634503013517022,2669689130329838,38552046737895196892,38552046737895196890,19638082790148278508,19638082790148278506,5396966609105886832140225536],
    [2775446668691102,2810564070221486,79196988416],
    [64496151560804772014,3901215180220062,88423900621342528973386845023744]])
  decide +kernel

lemma checked13 : Denied shape13 keys13 :=
  part13_0

def shape14 : Shape := ⟨26752,⟨33821774,112094470552733378072544059702355067957125938670182709540,[(1,0),(2,0),(3,0),(4,1)]⟩,4,[181448]⟩

def keys14 := [4643361,4774697,4645449,4643657,4776785,4661873,4645745,4643953,4643362,4645450,
    4643658]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma partition14 : scan shape14 keys14 [
    [235,2,210,2,218,2,226,2,201,2,0],
    [2],
    [226,174,234,174,201,188,209,174,217,174,193,202,188,210,174,218,174,235,174,211,219,227,174,236,0,
    1,110,110,227,235,174,236,210,174,218,174,202,211,219,2,181704,219,0,1,211,219,0,1,1,113,
    113],
    [227,174,235,174,210,174,218,174,202,188,193,174,113],
    [226,174,201,188,233,174,194,202,188,227,174,209,174,217,174,234,174,203,210,188,218,188,235,188,193,
    188,236,228,212,220,211,219,2,181704,219,0,1,1,1,36,113,36,227,235,174,210,174,218,174,236,
    212,220,211,202,2,203,219,2,181704,219,0,1,203,202,219,2,0,219,0,1,1,27,19,113,113],
    [227,174,202,188,234,174,193,174,236,209,174,217,174,194,210,174,218,174,203,188,36,113,113],
    [235,2,210,2,218,2,226,2,201,2,0],
    [2],
    [226,174,234,174,201,188,209,174,217,174,193,202,188,210,174,218,174,235,174,211,219,227,174,36,110,
    110,227,235,174,236,210,174,218,174,202,211,219,2,181704,219,0,1,211,219,0,1,1,113,113],
    [227,174,235,174,210,174,218,174,202,188,36],
    [226,174,201,188,203,234,188,193,188,209,177,217,177,228,212,218,177,220,210,177,237,194,202,188,227,
    174,36,211,235,177,202,177,219,177,27,19,113,27,19,36,36],
    [227,174,202,188,36],
    [227,174,202,188,36]] = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part14_0 : Denied shape14 [4643361,4774697,4645449,4643657,4776785,4661873] := by
  apply batch_proves (data := [
    [27708539852487133425,1684539601069806,20790907333179869184],
    [1684531006940910,98520646926,39132976043022878720],
    [1684529261758190,19240540960689489920],
    [1543860496893678,1614162262230798,1262516785121020,75300341020,1297494734538240],
    [102819734766,697769282971185530800846,1262377194489610,73689728234,5551709093587103083202087936],
    [1167754501555960,1167754501555956,1684530872346350,1293163788502762,1293163654285030,90959617659831492215393923108352]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part14_1 : Denied shape14 [4645745,4643953,4643362,4645450,4643658] := by
  apply batch_proves (data := [
    [2810430783760110,20685106068873808145,6054331669284593,19531027744768919552],
    [1167750475040256],
    [25407097022101588145,1543854188930734,20214446583023929344],
    [2670028834997934,19240540960689489920],
    [2599316770531022,1543856201926318,1715315184658108,75300340956,1297494734538240]])
  decide +kernel

lemma checked14 : Denied shape14 keys14 :=
  Denied.join part14_0 (part14_1)

def shape15 : Shape := ⟨26880,⟨17043550,112094470552733073191509271883592436098532026246329420077,[(1,0),(2,0),(3,0),(4,0)]⟩,4,[177248,178312,181336,181448,181840]⟩

def keys15 := [4643881,4645969,4644177,4643882,4645970]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma partition15 : scan shape15 keys15 [
    [97],
    [2],
    [235,190,202,190,210,190,218,190,226,190,236,203,211,219,227,2,178568,181704,182096,211,219,227,0,1,1,
    1,97],
    [190],
    [235,190,202,190,210,190,218,190,226,190,193,190,236,204,212,220,228,203,211,219,2,181704,182096,211,219,
    227,2,178568,181704,219,227,0,1,1,177504,181592,182096,211,219,227,0,1,1,1,97],
    [190],
    [97],
    [2],
    [235,190,202,190,210,190,218,190,226,190,236,203,211,219,227,2,178568,181704,182096,211,219,227,0,1,1,
    1,97],
    [190],
    [235,190,202,190,210,190,218,190,226,190,193,190,236,204,212,220,228,203,211,219,2,181704,182096,211,219,
    227,2,178568,181704,219,227,0,1,1,35,27,19,11,97],
    [190],
    [190]] = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part15_0 : Denied shape15 [4643881,4645969,4644177,4643882] := by
  apply batch_proves (data := [
    [104426226938,103889356022,102815614190,1649355224671966,39707154141943957504],
    [1719715378652924,1719715378669306,1702123192592118,1684531006547694,21258224168922515700,21258224168922515698,21258224168788297964,21258224168788297962,63917509444259424478,348294742529697151716088,5706442153728778881963396096],
    [1167750475040256],
    [79201068218,79201068214,79201068206,46622772020405233822,952793471742967724116480]])
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma part15_1 : Denied shape15 [4645970] := by
  apply batch_proves (data := [
    [79201076412,79201068218,79201076406,79201076398,404964184059734686485150,23564130812371667100,23564130812371667098,23564130812103231638,23564130812103231630,11278115180892409063740017664]])
  decide +kernel

lemma checked15 : Denied shape15 keys15 :=
  Denied.join part15_0 (part15_1)

end Six

namespace Six

theorem table : ∀ i ∈ forms, Solved i := by
  apply solved_cons (solveShape checked0 partition0)
  apply solved_cons (solveShape checked1 partition1)
  apply solved_cons (solveShape checked2 partition2)
  apply solved_cons (solveShape checked3 partition3)
  apply solved_cons (solveShape checked4 partition4)
  apply solved_cons (solveShape checked5 partition5)
  apply solved_cons (solveShape checked6 partition6)
  apply solved_cons (solveShape checked7 partition7)
  apply solved_cons (solveShape checked8 partition8)
  apply solved_cons (solveShape checked9 partition9)
  apply solved_cons (solveShape checked10 partition10)
  apply solved_cons (solveShape checked11 partition11)
  apply solved_cons (solveShape checked12 partition12)
  apply solved_cons (solveShape checked13 partition13)
  apply solved_cons (solveShape checked14 partition14)
  apply solved_cons (solveShape checked15 partition15)
  simp

end Six

lemma solve : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 :=
  solveUsing Six.table

end SharedCase

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := SharedCase.solve
