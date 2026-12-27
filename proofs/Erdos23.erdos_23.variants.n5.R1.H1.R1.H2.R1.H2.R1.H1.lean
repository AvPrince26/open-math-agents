import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379710
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381822

/- Choose a maximum independent set of size eleven. Group the vertices
   outside it into centers with full support and the remaining rows.
   A degree sum bound on edges and a pair of cuts first bound the number
   of centers and the slack of the cut. For two centers and zero slack
   we get a 4-regular graph on ten rows and an explicit better cut.
   Six finite arrays of integer multipliers exclude the other cases.
   Each is checked in Lean, including the coverage of all row types. -/
open Finset
namespace ElevenRows
open SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1

/- The independent side A has a points. O consists of all k vertices
   that have neighborhood A. Removing A
   and O leaves the rows C. For a row x, S x is its support in A
   and D x its neighborhood in C. -/
abbrev Points := Finset (Fin 23)
def minor (d s : ℕ) := d - 2*s

structure Frame where
  A : Points
  C : Points
  S : Fin 23 → Points
  D : Fin 23 → Points
  d : Fin 23 → ℕ
  a : ℕ
  k : ℕ
  m : ℕ
  q : ℕ
  side : a = 11
  na : A.card = a
  nc : C.card + a + k = 23
  lo : 88 ≤ m
  hi : m ≤ 94
  qlo : 20 ≤ q
  limit : ∀ x, d x ≤ if k = 0 then 10 else 11
  positive : ∀ x, 3 ≤ d x
  defA : (∑ p ∈ A, d p) + q = m
  defC : (∑ x ∈ C, d x) + k*a = m + q
  rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧
    (S x).card + (D x).card = d x ∧ 1 ≤ (S x).card ∧
    1 ≤ (D x).card
  cols : ∀ p ∈ A, (C.filter fun x => p ∈ S x).card + k = d p ∧ (1 ≤ k → d p ≤ 7)
  inner : ∀ x ∈ C, x ∉ D x ∧ (D x).card + a ≤ 19
  edge : ∀ x ∈ C, ∀ y ∈ D x, x ∈ D y ∧
    Disjoint (S x) (S y) ∧ Disjoint (D x) (D y)
  pair : ∀ x ∈ C, ∀ y ∈ D x, d x + d y ≤ 18
  wt : ∀ x ∈ C, (∑ p ∈ S x, d p) + (∑ y ∈ D x, d y) + 20 ≤ m
  left : ∀ x ∈ C, ∀ y ∈ D x, 1 ≤ k →
    let z := 11 - ((S x).card + (S y).card)
    40 + 2 * (k*z) ≤ 11 * (12 - ((D x).card + (D y).card)) + 7*z
  budget : ∀ U T : Points, U ⊆ A → T ⊆ C →
    (∑ x ∈ T, (d x + 2 * (S x ∩ U).card)) + k * (2*U.card - a) ≤
      q - 20 + (∑ p ∈ U, d p) +
        (∑ x ∈ T, (2 * (S x).card + (D x ∩ T).card))

abbrev Frame.g (b : Frame) := b.q - 20
abbrev Frame.t (b : Frame) (x : Fin 23) := (b.D x).card
abbrev Frame.s (b : Frame) (x : Fin 23) := (b.S x).card
abbrev Frame.col (b : Frame) (a : Fin 23) := b.C.filter (fun x => a ∈ b.S x)
abbrev Frame.p (b : Frame) (x : Fin 23) := minor (b.d x) (b.s x)
abbrev Frame.i (b : Frame) (U : Points) (x : Fin 23) := (b.S x ∩ U).card
abbrev Frame.over (b : Frame) (x y) := b.i (b.S x) y
abbrev Frame.center (b : Frame) (u : ℕ) := b.k * (2*u - b.a)

structure Layout (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj] where
  A : Points
  O : Points
  ai : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y
  center : ∀ v ∈ O, G.neighborFinset v = A
  allCenters : ∀ v, G.neighborFinset v = A → v ∈ O
  hits : ∀ x ∈ Aᶜ \ O, 1 ≤ (G.neighborFinset x ∩ A).card

abbrev Layout.C {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj] (L : Layout G) : Points := L.Aᶜ \ L.O

lemma layout_geom (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj] (L : Layout G) :
    Disjoint L.A L.O ∧ Disjoint L.A L.C ∧ Disjoint L.O L.C ∧
    (∀ x ∈ L.O, ∀ y ∈ L.O, ¬ G.Adj x y) ∧
    (∀ x ∈ L.O, ∀ y ∈ L.C, ¬ G.Adj x y) ∧
    (∀ x ∈ L.C, G.neighborFinset x \ L.A = G.neighborFinset x ∩ L.C) := by
  have ao : Disjoint L.A L.O := by
    refine disjoint_left.mpr fun x ha ho => G.notMem_neighborFinset_self x ?_
    rwa [L.center x ho]
  have ac : Disjoint L.A L.C := disjoint_left.mpr fun _ ha hc =>
    mem_compl.mp (mem_sdiff.mp hc).1 ha
  have oc : Disjoint L.O L.C := disjoint_left.mpr fun _ ho hc => (mem_sdiff.mp hc).2 ho
  have n (x) (hx : x ∈ L.O) (y) (hy : y ∉ L.A) (e : G.Adj x y) : False := by
    apply hy
    rw [← L.center x hx]
    exact (G.mem_neighborFinset x y).mpr e
  have nc : ∀ x ∈ L.O, ∀ y ∈ L.C, ¬ G.Adj x y :=
    fun x hx y hy => n x hx y (disjoint_left.mp ac.symm hy)
  refine ⟨ao,ac,oc,fun x hx y hy => n x hx y (disjoint_left.mp ao.symm hy),nc,?_⟩
  intro x hx
  ext y
  refine ⟨fun h => ?_,fun h => mem_sdiff.mpr ⟨(mem_inter.mp h).1,
    disjoint_left.mp ac.symm (mem_inter.mp h).2⟩⟩
  obtain ⟨hy,ha⟩ := mem_sdiff.mp h
  exact mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨mem_compl.mpr ha,fun ho =>
    nc y ho x hx ((G.mem_neighborFinset x y).mp hy).symm⟩⟩

lemma layout_budget (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj] (L : Layout G)
    (bad : ∀ S : Points, (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 20 ≤ G.edgeFinset.card)
    (q : ℕ) (wt : (∑ a ∈ L.A, G.degree a) + q = G.edgeFinset.card)
    (U T : Points) (ua : U ⊆ L.A) (tc : T ⊆ L.C) :
    (∑ x ∈ T, (G.degree x + 2 * ((G.neighborFinset x ∩ L.A) ∩ U).card)) +
        L.O.card * (2*U.card - L.A.card) ≤
      q - 20 + (∑ a ∈ U, G.degree a) +
        (∑ x ∈ T, (2 * (G.neighborFinset x ∩ L.A).card +
          ((G.neighborFinset x ∩ L.C) ∩ T).card)) := by
  obtain ⟨ao,ac,oc,oi,no,_⟩ := layout_geom G L
  have at' := ac.mono_right tc
  have ot := oc.mono_right tc
  have one := move_bound G L.A L.ai bad U T ua at'
  have two := move_bound G L.A L.ai bad U (L.O ∪ T) ua (disjoint_union_right.mpr ⟨ao,at'⟩)
  have pay : (∑ x ∈ L.O, (G.degree x + 2 * (G.neighborFinset x ∩ U).card)) =
      L.O.card * (L.A.card + 2*U.card) := by
    rw [← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun x hx => ?_
    rw [← card_neighborFinset_eq_degree,L.center x hx,inter_eq_right.mpr ua]
  have cost : (∑ x ∈ L.O, (2 * (G.neighborFinset x ∩ L.A).card +
      (G.neighborFinset x ∩ (L.O ∪ T)).card)) = L.O.card * (2*L.A.card) := by
    rw [← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun x hx => ?_
    rw [L.center x hx,inter_self,disjoint_iff_inter_eq_empty.mp
      (disjoint_union_right.mpr ⟨ao,at'⟩),card_empty,add_zero]
  have keep : (∑ x ∈ T, (2 * (G.neighborFinset x ∩ L.A).card +
      (G.neighborFinset x ∩ (L.O ∪ T)).card)) =
      ∑ x ∈ T, (2 * (G.neighborFinset x ∩ L.A).card + (G.neighborFinset x ∩ T).card) := by
    refine sum_congr rfl fun x hx => ?_
    have dis : Disjoint (G.neighborFinset x) L.O := disjoint_left.mpr fun y hy ho =>
      no y ho x (tc hx) ((G.mem_neighborFinset x y).mp hy).symm
    rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp dis,empty_union]
  rw [sum_union ot,sum_union ot,pay,cost,keep,mul_add,mul_left_comm L.O.card 2 L.A.card] at two
  simp only [inter_assoc, inter_eq_right.mpr ua, inter_eq_right.mpr tc, Nat.mul_sub]
  omega

/- The two cuts X ∪ S and Y ∪ S count every crossing of the
   residual cut twice, besides the degrees of X and Y. -/
lemma exterior_bound (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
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

lemma column_low (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj] (L : Layout G)
    (pair : ∀ x y, G.Adj x y → G.degree x + G.degree y ≤ 18)
    (sz : L.A.card = 11) (pos : 1 ≤ L.O.card)
    (p) (hp : p ∈ L.A) : G.degree p ≤ 7 := by
  obtain ⟨v,hv⟩ := card_pos.mp pos
  have high : G.degree v = 11 := by rw [← card_neighborFinset_eq_degree, L.center v hv, sz]
  have h := pair v p ((G.mem_neighborFinset v p).mp (by rwa [L.center v hv]))
  omega

/- Apply the residual cut to the full group of centers. They see
   exactly the uncovered columns, and the latter have degree at most 7. -/
set_option maxHeartbeats 650000 in
lemma remaining_cols (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj] (L : Layout G)
    (tf : G.CliqueFree 3)
    (top : ∀ x, G.degree x ≤ 11)
    (pair : ∀ x y, G.Adj x y → G.degree x + G.degree y ≤ 18)
    (bad : ∀ S : Points, (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 20 ≤ G.edgeFinset.card)
    (sz : L.A.card = 11) (x) (hx : x ∈ L.C) (y) (hy : y ∈ L.C)
    (e : G.Adj x y) (pos : 1 ≤ L.O.card) :
    let z := 11 - ((G.neighborFinset x ∩ L.A).card + (G.neighborFinset y ∩ L.A).card)
    40 + 2 * (L.O.card*z) ≤
      11 * (12 - ((G.neighborFinset x ∩ L.C).card + (G.neighborFinset y ∩ L.C).card)) + 7*z := by
  intro z
  let B := G.neighborFinset x ∪ G.neighborFinset y
  let Z := L.A \ B
  let W := Bᶜ \ L.A
  obtain ⟨ao,ac,_,_,_,out⟩ := layout_geom G L
  have d := disj_edge G tf e
  have sub : L.O ⊆ Bᶜ := by
    refine fun v hv => mem_compl.mpr ?_
    intro h
    rcases mem_union.mp h with h | h
    · have h' := (G.mem_neighborFinset v x).mpr ((G.mem_neighborFinset x v).mp h).symm
      rw [L.center v hv] at h'
      exact disjoint_left.mp ac h' hx
    · have h' := (G.mem_neighborFinset v y).mpr ((G.mem_neighborFinset y v).mp h).symm
      rw [L.center v hv] at h'
      exact disjoint_left.mp ac h' hy
  have zsize : Z.card = z := by
    have split := card_sdiff_add_card_inter L.A B
    unfold B at split
    rw [inter_comm, union_inter_distrib_right,
      card_union_of_disjoint (d.mono inter_subset_left inter_subset_left), sz] at split
    dsimp only [Z,z,B]
    omega
  have wsize : W.card = 12 - ((G.neighborFinset x ∩ L.C).card +
      (G.neighborFinset y ∩ L.C).card) := by
    have split := card_sdiff_add_card_inter L.Aᶜ B
    have eq : L.Aᶜ \ B = W := by
      ext z
      simp only [W, mem_sdiff,mem_compl,and_comm]
    rw [eq,inter_comm] at split
    unfold B at split
    rw [union_inter_distrib_right,
      ← sdiff_eq_inter_compl, ← sdiff_eq_inter_compl, out x hx, out y hy,
      card_union_of_disjoint (d.mono inter_subset_left inter_subset_left), Finset.card_compl,
      Fintype.card_fin,sz] at split
    omega
  have low := exterior_bound G bad _ _ d (independent_neighbors G tf x)
    (independent_neighbors G tf y) L.O sub
  have val : (∑ v ∈ L.O, (G.neighborFinset v ∩ (Bᶜ \ L.O)).card) = L.O.card*z := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v hv => ?_
    rw [L.center v hv,← zsize]
    exact congrArg Finset.card (by
      ext w
      simp only [Z,mem_inter,mem_sdiff,mem_compl]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,disjoint_left.mp ao h.1⟩⟩)
  have byZ : Bᶜ ∩ L.A = Z := by rw [inter_comm,← sdiff_eq_inter_compl]
  have eq := sum_inter_add_sum_sdiff Bᶜ L.A (fun v => G.degree v)
  rw [byZ] at eq
  have left : ∑ v ∈ Z, G.degree v ≤ ∑ _v ∈ Z, 7 :=
    sum_le_sum fun v hv => column_low G L pair sz pos v (mem_sdiff.mp hv).1
  have right : ∑ v ∈ W, G.degree v ≤ ∑ _v ∈ W, 11 :=
    sum_le_sum fun v _ => top v
  rw [sum_const, smul_eq_mul, zsize] at left
  rw [sum_const, smul_eq_mul, wsize] at right
  change 40 + 2 * (∑ v ∈ L.O, (G.neighborFinset v ∩ (Bᶜ \ L.O)).card) ≤
      ∑ v ∈ Bᶜ, G.degree v at low
  rw [val,← eq] at low
  dsimp only [W] at right
  omega

set_option maxHeartbeats 550000 in
lemma realize (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (lo : 88 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 94)
    (pos : ∀ x, 3 ≤ G.degree x)
    (bad : ∀ S : Points, (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 20 ≤ G.edgeFinset.card)
    (L : Layout G) (a k : ℕ) (na : L.A.card = a) (nk : L.O.card = k)
    (deg : ∀ x, G.degree x ≤ if k = 0 then 10 else 11)
    (pair : ∀ x y, G.Adj x y → G.degree x + G.degree y ≤ 18)
    (q : ℕ) (weight : (∑ z ∈ L.A, G.degree z) + q = G.edgeFinset.card)
    (side : a = 11)
    (lim : ∀ x, (∑ y ∈ G.neighborFinset x, G.degree y) + 20 ≤
      G.edgeFinset.card) : Nonempty Frame := by
  obtain ⟨ao,ac,oc,_oi,no,rest⟩ := layout_geom G L
  let A := L.A
  let C := L.C
  let S (x : Fin 23) := G.neighborFinset x ∩ A
  let D (x : Fin 23) := G.neighborFinset x ∩ C
  have ai : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := L.ai
  have out (x) (hx : x ∈ C) : x ∉ A := disjoint_left.mp ac.symm hx
  have maxd (x) : G.degree x ≤ 11 := (deg x).trans (by split <;> decide)
  have wt := independent_cap G bad L.A L.ai
  have sub : L.O ⊆ L.Aᶜ := fun _ h => mem_compl.mpr (disjoint_left.mp ao.symm h)
  refine ⟨{
    A := A
    C := C
    S := S
    D := D
    d := fun x => G.degree x
    a := a
    k := k
    m := G.edgeFinset.card
    q := q
    side := side
    na := na
    nc := ?_
    lo := lo
    hi := hi
    qlo := by omega
    limit := deg
    positive := pos
    defA := weight
    defC := ?_
    rows := ?_
    cols := ?_
    inner := ?_
    edge := ?_
    pair := ?_
    wt := ?_
    left := ?_
    budget := by rw [← nk,← na]; exact layout_budget G L bad q weight
  }⟩
  · have cap := card_le_card sub
    rw [nk,Finset.card_compl,Fintype.card_fin,na] at cap
    dsimp only [C,Layout.C]
    rw [card_sdiff_of_subset sub, Finset.card_compl, Fintype.card_fin,na,nk]
    omega
  · have total := sum_add_sum_compl L.A (fun x => G.degree x)
    have centers : (∑ v ∈ L.O, G.degree v) = k*a := by
      rw [← nk, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun v hv => ?_
      rw [← card_neighborFinset_eq_degree,L.center v hv,na]
    rw [sum_degrees_eq_twice_card_edges, ← sum_sdiff sub,centers] at total
    dsimp only [C,Layout.C]
    omega
  · intro x hx
    refine ⟨inter_subset_right, inter_subset_right, ?_, L.hits x hx, ?_⟩
    · change _ + (G.neighborFinset x ∩ L.C).card = _
      rw [← rest x hx]
      exact (card_inter_add_card_sdiff (G.neighborFinset x) A).trans
        (G.card_neighborFinset_eq_degree x)
    · by_contra! hsmall
      have sub : G.neighborFinset x ⊆ A := by
        intro y hy
        by_contra hn
        have h : y ∈ D x := by
          change y ∈ G.neighborFinset x ∩ L.C
          rw [← rest x hx]
          exact mem_sdiff.mpr ⟨hy, hn⟩
        have pos : 0 < (D x).card := card_pos.mpr ⟨y, h⟩
        omega
      have allA : A ⊆ G.neighborFinset x := by
        intro a ha
        rw [mem_neighborFinset]
        by_contra hxa
        have ne : x ≠ a := fun e => out x hx (e.symm ▸ ha)
        obtain ⟨y, hxy, hay⟩ := sat x a ne hxa
        exact ai a ha y (sub ((G.mem_neighborFinset x y).mpr hxy)) hay
      exact (mem_sdiff.mp hx).2 (L.allCenters x (Subset.antisymm sub allA))
  · intro p hp
    have eq : (C.filter fun x => p ∈ S x) = G.neighborFinset p \ L.O := by
      ext x
      constructor
      · intro h
        obtain ⟨hx,hp'⟩ := mem_filter.mp h
        exact mem_sdiff.mpr ⟨(G.mem_neighborFinset p x).mpr
          ((G.mem_neighborFinset x p).mp (mem_inter.mp hp').1).symm,(mem_sdiff.mp hx).2⟩
      · intro h
        obtain ⟨hn,ho⟩ := mem_sdiff.mp h
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨all_outside G A ai p hp hn,ho⟩,
          mem_inter.mpr ⟨(G.mem_neighborFinset x p).mpr
            ((G.mem_neighborFinset p x).mp hn).symm,hp⟩⟩
    have inc : L.O ⊆ G.neighborFinset p := by
      intro v hv
      have pv : p ∈ G.neighborFinset v := by rw [L.center v hv]; exact hp
      exact (G.mem_neighborFinset p v).mpr ((G.mem_neighborFinset v p).mp pv).symm
    refine ⟨?_,fun pos => column_low G L pair (na.trans side) (by omega) p hp⟩
    rw [eq,← nk,card_sdiff_of_subset inc,Nat.sub_add_cancel (card_le_card inc),
      card_neighborFinset_eq_degree]
  · intro x hx
    refine ⟨fun h => G.notMem_neighborFinset_self x (mem_inter.mp h).1, ?_⟩
    have dis : Disjoint (D x) L.A :=
      disjoint_left.mpr fun y hyd => out y (mem_inter.mp hyd).2
    have h := two_sides G (fun z => Nat.le_trans (maxd z) (by decide)) bad _ _ dis
      (fun y hy z hz => independent_neighbors G tf x y (mem_inter.mp hy).1 z (mem_inter.mp hz).1) ai
    rwa [na] at h
  · intro x hx y hy
    have hxy := (mem_inter.mp hy).1
    have dis : Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
      refine disjoint_left.mpr fun a hax hay => ?_
      exact independent_neighbors G tf x y hxy a hax ((G.mem_neighborFinset y a).mp hay)
    have hyx := (G.mem_neighborFinset y x).mpr ((G.mem_neighborFinset x y).mp hxy).symm
    exact ⟨mem_inter.mpr ⟨hyx, hx⟩, dis.mono inter_subset_left inter_subset_left,
      dis.mono inter_subset_left inter_subset_left⟩
  · intro x _ y hy
    exact pair x y ((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1)
  · intro x hx
    have h := lim x
    have dis : Disjoint (G.neighborFinset x \ A) (S x) :=
      disjoint_sdiff_inter (G.neighborFinset x) A
    have eq : G.neighborFinset x \ A = D x := rest x hx
    rw [← eq, add_comm (∑ a ∈ S x, G.degree a), ← sum_union dis,
      show (G.neighborFinset x \ A) ∪ S x = G.neighborFinset x from sdiff_union_inter _ _]
    exact h
  · intro x hx y hy hk
    have e := (G.mem_neighborFinset x y).mp (mem_inter.mp hy).1
    rw [← nk]
    exact remaining_cols G L tf maxd pair bad (na.trans side) x hx y
      (mem_inter.mp hy).2 e (by omega)

lemma reduce_to_frame (clash : ∀ _b : Frame, False) : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro G dg tf lo hi sat maxd pair _cap bad _pin A ai size choose hits
  let O := univ.filter fun v => G.neighborFinset v = A
  let L : Layout G := {
    A := A
    O := O
    ai := ai
    center := fun _ h => (mem_filter.mp h).2
    allCenters := fun v h => mem_filter.mpr ⟨mem_univ v,h⟩
    hits := fun x hx => hits x (mem_sdiff.mp hx).1 }
  have top (x) : G.degree x ≤ if O.card = 0 then 10 else 11 := by
    split
    next none =>
      rcases choose with h | ⟨v,hv⟩
      · exact Nat.le_of_lt_succ (h x)
      · have : 0 < O.card := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ v,hv.symm⟩⟩
        omega
    next => exact maxd x
  have fit : (∑ z ∈ A, G.degree z) ≤ G.edgeFinset.card :=
    le_trans (Nat.le_add_right _ _) (independent_cap G bad A ai)
  obtain ⟨b⟩ := realize G tf sat.1 lo hi (fun x => (sat.2 x).1) bad L 11 O.card size rfl
    top pair _ (Nat.add_sub_of_le fit) rfl
    (fun x => independent_cap G bad _ (independent_neighbors G tf x))
  exact clash b

lemma edges_mono (D : Fin 23 → Points) (U T : Points) (ut : U ⊆ T) :
    (∑ x ∈ U, (D x ∩ U).card) ≤ ∑ x ∈ T, (D x ∩ T).card := by
  calc
    _ ≤ ∑ x ∈ U, (D x ∩ T).card := by
      refine sum_le_sum fun x _ => card_le_card ?_
      exact fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1, ut (mem_inter.mp h).2⟩
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ut fun _ _ _ => Nat.zero_le _

lemma take_full (b : Frame) (U T : Points) (ua : U ⊆ b.A) (tc : T ⊆ b.C) :
    (∑ x ∈ T, (b.d x + 2 * (b.S x ∩ U).card - 2 * b.s x)) + b.center U.card ≤
      b.g + (∑ a ∈ U, b.d a) + ∑ x ∈ T, (b.D x ∩ T).card := by
  let f (x : Fin 23) := b.d x + 2 * (b.S x ∩ U).card
  let V := T.filter fun x => 2 * b.s x ≤ f x
  have sub : V ⊆ T := filter_subset _ _
  have ok := b.budget U V ua (sub.trans tc)
  have eq : (∑ x ∈ T, (f x - 2 * b.s x)) + (∑ x ∈ V, 2 * b.s x) = ∑ x ∈ V, f x := by
    have same : (∑ x ∈ V, (f x - 2 * b.s x)) = ∑ x ∈ T, (f x - 2 * b.s x) := by
      refine sum_subset sub fun x hx hn => Nat.sub_eq_zero_of_le ?_
      exact le_of_not_ge (fun h => hn (mem_filter.mpr ⟨hx,h⟩))
    rw [← same, ← sum_add_distrib]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2
  have parts : (∑ x ∈ V, (2 * (b.S x).card + (b.D x ∩ V).card)) =
      (∑ x ∈ V, 2 * b.s x) + ∑ x ∈ V, (b.D x ∩ V).card := sum_add_distrib
  rw [parts] at ok
  have le := edges_mono b.D V T sub
  change (∑ x ∈ V, f x) + b.center U.card ≤ b.g + (∑ a ∈ U, b.d a) +
    ((∑ x ∈ V, 2 * b.s x) + ∑ x ∈ V, (b.D x ∩ V).card) at ok
  change (∑ x ∈ T, (f x - 2 * b.s x)) + b.center U.card ≤ _
  omega

lemma take_bound (b : Frame) (U T : Points) (ua : U ⊆ b.A) (tc : T ⊆ b.C) :
    (∑ x ∈ T, (b.d x + 2 * (b.S x ∩ U).card - 2 * b.s x)) ≤
      b.g + (∑ a ∈ U, b.d a) + ∑ x ∈ T, (b.D x ∩ T).card := by
  exact le_trans (Nat.le_add_right _ _) (take_full b U T ua tc)

lemma no_internal (b : Frame) (T : Points) (ind : ∀ x ∈ T, ∀ y ∈ T, y ∉ b.D x) :
    (∑ x ∈ T, (b.D x ∩ T).card) = 0 := by
  refine sum_eq_zero fun x hx => card_eq_zero.mpr ?_
  exact eq_empty_iff_forall_notMem.mpr fun y hy =>
    ind x hx y (mem_inter.mp hy).2 (mem_inter.mp hy).1

lemma low_budget (b : Frame) (T : Points) (tc : T ⊆ b.C) :
    (∑ x ∈ T, b.p x) ≤ b.g + ∑ x ∈ T, (b.D x ∩ T).card := by
  simpa only [inter_empty, card_empty, mul_zero, sum_empty, add_zero, Frame.p, minor] using
    take_bound b ∅ T (empty_subset _) tc

lemma nbhd_gain (b : Frame) (x : Fin 23) (hx : x ∈ b.C) :
    (∑ y ∈ b.D x, b.p y) ≤ b.g := by
  have h := low_budget b (b.D x) (b.rows x hx).2.1
  have ind : ∀ y ∈ b.D x, ∀ z ∈ b.D x, z ∉ b.D y :=
    fun y hy _ hz => disjoint_left.mp (b.edge x hx y hy).2.2 hz
  rw [no_internal b _ ind, add_zero] at h
  exact h

lemma mix_cols (b : Frame) (K : Points) (f : Fin 23 → ℕ) :
    (∑ a ∈ K, ∑ x ∈ b.col a, f x) =
      ∑ x ∈ b.C, (b.S x ∩ K).card * f x := by
  simp_rw [Frame.col, sum_filter, inter_comm (b.S _), ← filter_mem_eq_inter,
    card_filter, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by simp [ite_mul]

lemma column_total (b : Frame) (K : Points) (h : K ⊆ b.A) :
    (∑ x ∈ b.C, b.i K x) + b.k * K.card = ∑ a ∈ K, b.d a := by
  have e : (∑ a ∈ K, b.d a) = ∑ a ∈ K, ((∑ _x ∈ b.col a, 1) + b.k) := by
    refine sum_congr rfl fun a ha => ?_
    rw [sum_const, smul_eq_mul, mul_one]
    exact (b.cols a (h ha)).1.symm
  rw [e, sum_add_distrib, mix_cols]
  simp only [Frame.i, sum_const, smul_eq_mul, mul_one]
  rw [mul_comm b.k]

lemma row_totals (b : Frame) :
    (∑ x ∈ b.C, b.s x) + b.q + b.k*b.a = b.m ∧ (∑ x ∈ b.C, b.t x) = 2*b.q := by
  have allA := column_total b b.A (Subset.refl _)
  have eq : (∑ x ∈ b.C, b.i b.A x) = ∑ x ∈ b.C, b.s x := by
    refine sum_congr rfl fun x hx => ?_
    exact congrArg Finset.card (inter_eq_left.mpr (b.rows x hx).1)
  have d : (∑ x ∈ b.C, (b.s x + b.t x)) = ∑ x ∈ b.C, b.d x :=
    sum_congr rfl fun x hx => (b.rows x hx).2.2.1
  rw [eq,b.na] at allA
  rw [sum_add_distrib] at d
  have := b.defA
  have := b.defC
  omega

lemma p_bound (b : Frame) (x) (hx : x ∈ b.C) : b.p x ≤ b.g := by
  have h := low_budget b {x} (singleton_subset_iff.mpr hx)
  have eq : b.D x ∩ {x} = ∅ :=
    disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr (b.inner x hx).1)
  simpa only [sum_singleton, eq, card_empty, Nat.add_zero] using h

lemma pair_gain (b : Frame) (x y) (hx : x ∈ b.C) (hy : y ∈ b.C) (ne : x ≠ y) :
    b.p x + b.p y ≤ b.g + (if y ∈ b.D x then 2 else 0) := by
  have h := low_budget b {x,y}
    (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩)
  have no : x ∉ ({y} : Points) := by simpa using ne
  rw [sum_insert no,sum_singleton,sum_insert no,sum_singleton,
    inter_insert_of_notMem (b.inner x hx).1] at h
  have empty : b.D y ∩ {y} = ∅ :=
    disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr (b.inner y hy).1)
  by_cases e : y ∈ b.D x
  · have eq : b.D x ∩ {y} = {y} := inter_eq_right.mpr (singleton_subset_iff.mpr e)
    rw [eq,inter_insert_of_mem (b.edge x hx y e).1,empty,card_singleton,card_insert_of_notMem (notMem_empty x),card_empty] at h
    rw [if_pos e]
    exact h
  · have rev : x ∉ b.D y := fun k => e (b.edge y hy x k).1
    have eq : b.D x ∩ {y} = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr e)
    rw [eq,inter_insert_of_notMem rev,empty,card_empty] at h
    rw [if_neg e]
    exact h

lemma integrate (X Y : Points) (u v : ℕ) :
    (∑ a ∈ X, if a ∈ Y then u else v) =
      (Y ∩ X).card*u + (X.card - (Y ∩ X).card)*v := by
  have sub : Y ∩ X ⊆ X := inter_subset_right
  rw [← sum_sdiff sub, add_comm, ← card_sdiff_of_subset sub, ← smul_eq_mul, ← smul_eq_mul,
    ← sum_const, ← sum_const]
  refine congrArg₂ (· + ·) (sum_congr rfl fun a ha => ?_) (sum_congr rfl fun a ha => ?_)
  · exact if_pos (mem_inter.mp ha).1
  · exact if_neg fun h => (mem_sdiff.mp ha).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp ha).1⟩)

/- For a given set U of points, take rows containing a strict
   majority, breaking ties in favor of a chosen point of U.
   These rows form an independent set. -/
def majority (j i d s : ℕ) :=
  (if j < 2*i then 2 else if j = 2*i then 1 else 0) * (d + 2*i - 2*s)

abbrev chosen (U X : Points) (a : Fin 23) :=
  U.card < 2*(X ∩ U).card ∨ (U.card = 2*(X ∩ U).card ∧ a ∈ X)

lemma major_ind (b : Frame) (U : Points) (a : Fin 23) :
    let T := b.C.filter (fun x => chosen U (b.S x) a)
    ∀ x ∈ T, ∀ y ∈ T, y ∉ b.D x := by
  dsimp only
  intro x hx y hy adj
  obtain ⟨xc, ax⟩ := mem_filter.mp hx
  have ay := (mem_filter.mp hy).2
  have sep := disjoint_left.mp (b.edge x xc y adj).2.1
  have dis : Disjoint (b.S x ∩ U) (b.S y ∩ U) :=
    disjoint_left.mpr fun _ h h' => sep (mem_inter.mp h).1 (mem_inter.mp h').1
  have lim := card_le_card (show (b.S x ∩ U) ∪ (b.S y ∩ U) ⊆ U from
    union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint dis] at lim
  rcases ax with ax | ⟨ox, ax⟩ <;> rcases ay with ay | ⟨oy, ay⟩
  · omega
  · omega
  · omega
  · exact sep ax ay

lemma full_majority (b : Frame) (U : Points) (ua : U ⊆ b.A) (un : 0 < U.card) :
    (∑ x ∈ b.C, majority U.card (b.i U x) (b.d x) (b.s x)) + 2*b.center U.card ≤
      2 * (b.g + ∑ p ∈ U, b.d p) := by
  have h : (∑ a ∈ U, ((∑ x ∈ b.C, if chosen U (b.S x) a then
      b.d x + 2 * b.i U x - 2 * b.s x else 0) + b.center U.card)) ≤
      ∑ _a ∈ U, (b.g + ∑ p ∈ U, b.d p) := by
    refine sum_le_sum fun a _ => ?_
    let T := b.C.filter (fun x => chosen U (b.S x) a)
    have t := take_full b U T ua (filter_subset _ _)
    rw [no_internal b _ (major_ind b U a),add_zero] at t
    rw [← sum_filter]
    exact t
  rw [sum_add_distrib,sum_comm,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
  apply Nat.le_of_mul_le_mul_left _ un
  rw [mul_add,mul_left_comm U.card 2 (b.center _),mul_left_comm U.card 2]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 h)
  rw [mul_add]
  refine Nat.add_le_add_right ?_ _
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  unfold majority Frame.i chosen
  split_ifs with h₁ h₂
  · simp only [h₁, true_or, if_true, sum_const, smul_eq_mul]
    rw [mul_left_comm U.card 2]
  · simp only [h₂, lt_self_iff_false, false_or, true_and, integrate, mul_zero, add_zero,
      one_mul, Nat.mul_assoc, le_refl]
  · simp only [h₁, h₂, false_and, or_self, if_false, sum_const_zero, zero_mul, mul_zero, le_refl]

lemma support_majority (b : Frame) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, majority (b.s x) (b.over x y) (b.d y) (b.s y)) +
      2 * b.d x + 2 * b.center (b.s x) ≤ 2 * (b.g + ∑ p ∈ b.S x, b.d p) := by
  have pos : 0 < (b.S x).card := (b.rows x hx).2.2.2.1
  have h := full_majority b (b.S x) (b.rows x hx).1 pos
  have self : majority (b.s x) (b.over x x) (b.d x) (b.s x) = 2 * b.d x := by
    have same : b.over x x = b.s x := by simp [Frame.over,Frame.i,Frame.s]
    have lt : b.s x < 2 * b.s x := by dsimp only [Frame.s]; omega
    rw [same,majority,if_pos lt,Nat.add_sub_cancel]
  rw [← sum_erase_add _ _ hx] at h
  rw [← self]
  exact h

lemma edges_reverse (b : Frame) (x y) (hx : x ∈ b.C) (hy : y ∈ b.C) :
    y ∈ b.D x ↔ x ∈ b.D y :=
  ⟨fun h => (b.edge x hx y h).1,fun h => (b.edge y hy x h).1⟩

lemma swap_cost (b : Frame) (f : Fin 23 → ℕ) :
    (∑ x ∈ b.C, ∑ y ∈ b.D x, f y) = ∑ x ∈ b.C, b.t x * f x := by
  calc
    _ = ∑ x ∈ b.C, ∑ y ∈ b.C, if y ∈ b.D x then f y else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (b.rows x hx).2.1]
    _ = ∑ y ∈ b.C, ∑ x ∈ b.C, if x ∈ b.D y then f y else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun y hy => sum_congr rfl fun x hx => by
        simp only [edges_reverse b x y hx hy]
    _ = _ := by
      refine sum_congr rfl fun y hy => ?_
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (b.rows y hy).2.1,
        sum_const,smul_eq_mul]

lemma two_caps (b : Frame) (x) (hx : x ∈ b.C) (y) (hy : y ∈ b.D x) :
    b.s x + b.s y ≤ 11 ∧ b.t x + b.t y + b.k ≤ 12 := by
  have yc := (b.rows x hx).2.1 hy
  have s := card_le_card (union_subset (b.rows x hx).1 (b.rows y yc).1)
  have t := card_le_card (union_subset (b.rows x hx).2.1 (b.rows y yc).2.1)
  rw [card_union_of_disjoint (b.edge x hx y hy).2.1, b.na, b.side] at s
  rw [card_union_of_disjoint (b.edge x hx y hy).2.2] at t
  refine ⟨s,?_⟩
  have nc := b.nc
  rw [b.side] at nc
  dsimp only [Frame.t]
  omega

lemma sum_limit (b : Frame) (x) (hx : x ∈ b.C) :
    1 ≤ b.t x ∧ b.t x ≤ 8 ∧ b.t x < b.d x ∧ 2*b.t x ≤ b.d x+b.g := by
  obtain ⟨_,_,st,pos,ne⟩ := b.rows x hx
  have p := p_bound b x hx
  have cap := (b.inner x hx).2
  rw [b.side] at cap
  dsimp only [Frame.p, minor, Frame.s] at p
  dsimp only [Frame.t]
  omega

/- The integer budget is distributed among the two endpoints of every
   edge on the rows. The coefficient can be larger than the maximum
   degree because here every row has positive internal degree. -/
lemma sum_cap (b : Frame) (D : ℕ) (top : ∀ x, b.d x ≤ D)
    (test : ∀ x ∈ b.C, ∀ y ∈ b.D x,
       (D*b.C.card+11*b.k-88)*30+1 ≤
         b.q * (30 + 30*(D-b.d x)/b.t x + 30*(D-b.d y)/b.t y)) : False := by
  let p (x : Fin 23) := b.q * (15 + 30*(D-b.d x)/b.t x)
  let k := (D*b.C.card+11*b.k-88)*30+1
  have lower : (∑ x ∈ b.C, ∑ _y ∈ b.D x, k) ≤
      ∑ x ∈ b.C, ∑ y ∈ b.D x, (p x + p y) := by
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    dsimp only [p]
    rw [← Nat.mul_add]
    refine le_trans (test x hx y hy) (Nat.mul_le_mul_left b.q ?_)
    omega
  have inside := (row_totals b).2
  have inc : (∑ x ∈ b.C, (b.D x).card) = 2*b.q := inside
  simp_rw [sum_add_distrib] at lower
  rw [swap_cost b p] at lower
  simp only [sum_const, smul_eq_mul, ← sum_mul, inc] at lower
  have twice : (2*b.q)*k ≤ 2 * ∑ x ∈ b.C, b.t x * p x := by
    rw [two_mul (∑ x ∈ b.C, b.t x * p x)]
    exact lower
  have upper : (∑ x ∈ b.C, b.t x * p x) ≤
      ∑ x ∈ b.C, b.q * (15 * b.t x + 30 * (D-b.d x)) := by
    refine sum_le_sum fun x _ => ?_
    dsimp only [p]
    rw [Nat.mul_left_comm, Nat.mul_add (b.t x), Nat.mul_comm (b.t x) 15,
      Nat.mul_comm (b.t x) (_ / _)]
    exact Nat.mul_le_mul_left b.q (Nat.add_le_add_left (Nat.div_mul_le_self _ _) _)
  have both := le_trans twice (Nat.mul_le_mul_left 2 upper)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, inside, ← mul_assoc 2 b.q (_ + _)] at both
  have slack : (∑ x ∈ b.C, (D-b.d x)) + (∑ x ∈ b.C, b.d x) = D*b.C.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ b.C, D := sum_congr rfl fun x _ => Nat.sub_add_cancel (top x)
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  have weight := b.defC
  rw [b.side,mul_comm b.k] at weight
  have qpos := b.qlo
  have low := b.lo
  have c := Nat.le_of_mul_le_mul_left both (by omega : 0 < 2*b.q)
  dsimp only [k] at c
  omega

/- Retain the number of centers, truncated at three. The first
   test excludes at least three, and limits the slack for zero to two. -/
def upper (j : ℕ) := if j = 0 then 10 else 11
def bench (j : ℕ) := if j = 0 then 10 else if j = 1 then 14 else if j = 2 then 15 else 19
def minimum (j : ℕ) := if j ≤ 1 then 5 else if j = 2 then 2 else 0
def edgeMax (j h : ℕ) :=
  if j = 0 then 18 else
  if j = 1 then (if 11 ≤ h then 16 else if 10 ≤ h then 17 else 18) else
  if j = 2 then (if 10 ≤ h then 15 else if 9 ≤ h then 17 else 18) else
  if 9 ≤ h then 13 else 18

lemma improved (b : Frame) (j : ℕ) (tag : j = min b.k 3)
    (x) (hx : x ∈ b.C) (y) (hy : y ∈ b.D x) :
    b.d x + b.d y ≤ edgeMax j (b.t x+b.t y) := by
  have yc := (b.rows x hx).2.1 hy
  have deg := b.pair x hx y hy
  have sx : b.s x+b.t x = b.d x := (b.rows x hx).2.2.1
  have sy : b.s y+b.t y = b.d y := (b.rows y yc).2.2.1
  have cap := (two_caps b x hx y hy).1
  by_cases zero : b.k = 0
  · have hj : j = 0 := by omega
    rw [hj]
    exact deg
  let z := 11-(b.s x+b.s y)
  have pay : 40+2*(j*z) ≤ 11*(12-(b.t x+b.t y))+7*z := by
    refine le_trans ?_ (b.left x hx y hy (by omega))
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right z (by omega))) 40
  dsimp only [z] at pay
  have size := (two_caps b x hx y hy).2
  have alts : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases alts with rfl | rfl | rfl <;> simp [edgeMax] <;> split_ifs <;> omega

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 3000 in
lemma fee_grid :
    ((List.range 4).all fun j =>
      (List.range (upper j+1)).all fun d =>
        (List.range 8).all fun a =>
          (List.range 8).all fun c =>
            let t := a+1
            let u := c+1
            let e := min (upper j) (edgeMax j (t+u)-d)
            let D := bench j
            let g := max (minimum j) (max (2*t-d) (2*u-e))
            decide (t < d → u < e → t+u+j ≤ 12 →
              (D*(12-j)+11*j-88)*30+1 ≤
                (20+g)*(30+30*(D-d)/t+30*(D-e)/u))) = true := by
  decide +kernel

lemma pair_charge (j d e t u g : ℕ)
    (jj : j ≤ 3) (hd : d ≤ upper j) (he : e ≤ upper j)
    (p : 1 ≤ t ∧ t ≤ 8 ∧ t < d ∧ 2*t ≤ d+g)
    (r : 1 ≤ u ∧ u ≤ 8 ∧ u < e ∧ 2*u ≤ e+g)
    (cap : t+u+j ≤ 12) (sumD : d+e ≤ edgeMax j (t+u)) (high : minimum j ≤ g) :
    (bench j*(12-j)+11*j-88)*30+1 ≤
      (20+g)*(30+30*(bench j-d)/t+30*(bench j-e)/u) := by
  let e' := min (upper j) (edgeMax j (t+u)-d)
  have he' : e ≤ e' := by dsimp only [e']; omega
  have book := fee_grid
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at book
  have f := book j (by omega) d (by omega) (t-1) (by omega) (u-1) (by omega)
  rw [Nat.sub_add_cancel p.1,Nat.sub_add_cancel r.1] at f
  refine le_trans (f p.2.2.1 (lt_of_lt_of_le r.2.2.1 he') cap) ?_
  apply Nat.mul_le_mul (by omega)
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left 30
    (Nat.sub_le_sub_left he' (bench j)))) _

lemma tiny (b : Frame) :
    (b.k = 0 ∧ b.g ≤ 4) ∨ (b.k = 1 ∧ b.g ≤ 4) ∨ (b.k = 2 ∧ b.g ≤ 1) := by
  let j := min b.k 3
  have tag : j = min b.k 3 := rfl
  have choices : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  by_contra! h
  have high : minimum j ≤ b.g := by
    unfold minimum
    split_ifs <;> omega
  have bound (x) : b.d x ≤ upper j := by
    have := b.limit x
    unfold upper
    split_ifs at * <;> omega
  have top (x) : b.d x ≤ bench j := by
    have := bound x
    unfold upper at this
    unfold bench
    split_ifs at * <;> omega
  have good : bench j*b.C.card + 11*b.k ≤ bench j*(12-j) + 11*j := by
    have nc := b.nc
    rw [b.side] at nc
    rcases choices with h0 | h1 | h2 | h3
    · rw [h0]; change 10*b.C.card + 11*b.k ≤ 10*(12-0) + 11*0; omega
    · rw [h1]; change 14*b.C.card + 11*b.k ≤ 14*(12-1) + 11*1; omega
    · rw [h2]; change 15*b.C.card + 11*b.k ≤ 15*(12-2) + 11*2; omega
    · rw [h3]; change 19*b.C.card + 11*b.k ≤ 19*(12-3) + 11*3; omega
  refine sum_cap b _ top ?_
  intro x hx y hy
  have cap := (two_caps b x hx y hy).2
  have yc := (b.rows x hx).2.1 hy
  have bill := pair_charge j _ _ _ _ b.g (by omega) (bound x) (bound y)
    (sum_limit b x hx) (sum_limit b y yc) (by omega) (improved b j tag x hx y hy) high
  have eq : b.q = 20 + b.g := by
    have := b.qlo
    dsimp only [Frame.g]
    omega
  rw [eq]
  exact le_trans (by omega) bill

/- The extremal case with two centers is 4-regular on the ten rows.
   Two neighbors have internal degrees summing to at most eight.
   Summing this bounds the second moment by four times the first. -/
lemma four_regular (b : Frame) (hk : b.k = 2) (hg : b.g = 0)
    (x) (hx : x ∈ b.C) : b.t x = 4 := by
  have two (u) (hu : u ∈ b.C) (v) (hv : v ∈ b.D u) : b.t u + b.t v ≤ 8 := by
    have vc := (b.rows u hu).2.1 hv
    have left := b.left u hu v hv (by omega)
    rw [hk] at left
    have hu' := (sum_limit b u hu).2.2.2
    have hv' := (sum_limit b v vc).2.2.2
    have su := (b.rows u hu).2.2.1
    have sv := (b.rows v vc).2.2.1
    have cap := (two_caps b u hu v hv).1
    dsimp only [Frame.t] at hu' hv' ⊢
    dsimp only [Frame.s] at cap
    omega
  have ht : (∑ u ∈ b.C, (b.D u).card) = 40 := by
    refine (row_totals b).2.trans ?_
    have := b.qlo
    dsimp only [Frame.g] at hg
    omega
  have moment : (∑ u ∈ b.C, ∑ v ∈ b.D u, (b.t u + b.t v)) ≤
      ∑ u ∈ b.C, ∑ _v ∈ b.D u, 8 :=
    sum_le_sum fun u hu => sum_le_sum fun v hv => two u hu v hv
  simp_rw [sum_add_distrib] at moment
  rw [swap_cost b b.t] at moment
  simp only [sum_const, smul_eq_mul, ← sum_mul, ht, Frame.t] at moment
  by_contra ne
  have strict : (∑ u ∈ b.C, 8 * b.t u) < ∑ u ∈ b.C, (16 + b.t u * b.t u) := by
    refine sum_lt_sum (fun u _ => ?_) ⟨x,hx,?_⟩
    · nlinarith [sq_nonneg ((b.t u : ℤ)-4)]
    · rcases lt_or_gt_of_ne ne with h | h <;> nlinarith
  have nc := b.nc
  rw [b.side,hk] at nc
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at strict
  dsimp only [Frame.t] at strict
  rw [ht] at strict
  omega

lemma column_max (b : Frame) (hk : b.k = 2)
    (a) (ha : a ∈ b.A) : (b.col a).card ≤ 5 := by
  obtain ⟨eq,h⟩ := b.cols a ha
  have cap := h (by omega)
  dsimp only [Frame.col]
  omega

lemma many_cols (b : Frame) (hk : b.k = 2) (hg : b.g = 0) :
    46 ≤ ∑ a ∈ b.A, (b.col a).card := by
  have total : (∑ a ∈ b.A, ((b.col a).card + 2)) = ∑ a ∈ b.A, b.d a :=
    sum_congr rfl fun a ha => by rw [← hk]; exact (b.cols a ha).1
  rw [sum_add_distrib, sum_const, smul_eq_mul, b.na, b.side] at total
  have m := b.lo
  have pay := b.defA
  dsimp only [Frame.g] at hg
  omega

lemma split_cols (b : Frame) (hk : b.k = 2) (hg : b.g = 0) :
    ∃ X : Points, X ⊆ b.C ∧ X.card = 5 ∧
      (∀ u ∈ X, ∀ v ∈ X, v ∉ b.D u) ∧ (∀ v ∈ b.C \ X, b.D v ⊆ X) := by
  have full : ∃ a ∈ b.A, (b.col a).card = 5 := by
    by_contra! h
    have low := many_cols b hk hg
    have cap : (∑ a ∈ b.A, (b.col a).card) ≤ ∑ _a ∈ b.A, 4 :=
      sum_le_sum fun a ha => by
        have := h a ha
        have := column_max b hk a ha
        omega
    rw [sum_const, smul_eq_mul, b.na, b.side] at cap
    omega
  obtain ⟨a,ha,sz⟩ := full
  let X := b.col a
  have sub : X ⊆ b.C := filter_subset _ _
  have ind (u) (hu : u ∈ X) (v) (hv : v ∈ X) (e : v ∈ b.D u) : False :=
    disjoint_left.mp (b.edge u (sub hu) v e).2.1 (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have reg := four_regular b hk hg
  refine ⟨X,sub,sz,ind,?_⟩
  let f (z : Fin 23) : ℕ := if z ∈ X then 1 else 0
  have eq : (∑ z ∈ b.C, (b.D z ∩ X).card) = 20 := by
    calc
      _ = ∑ z ∈ b.C, ∑ u ∈ b.D z, f u := by
          refine sum_congr rfl fun z _ => ?_
          rw [← filter_mem_eq_inter, card_filter]
      _ = ∑ z ∈ b.C, if z ∈ X then b.t z else 0 := by
          rw [swap_cost b f]
          simp [f,mul_ite]
      _ = ∑ _z ∈ X, 4 := by
          rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
          exact sum_congr rfl fun z hz => reg z (sub hz)
      _ = 20 := by rw [sum_const,smul_eq_mul,show X.card = 5 from sz]
  have zero := no_internal b X ind
  rw [← sum_sdiff sub,zero,add_zero] at eq
  have nc : (b.C \ X).card = 5 := by
    rw [card_sdiff_of_subset sub, show X.card = 5 from sz]
    have := b.nc
    have := b.side
    omega
  intro v hv
  have vt : (b.D v).card = 4 := reg v (mem_sdiff.mp hv).1
  by_contra ne
  have strict : (∑ z ∈ b.C \ X, (b.D z ∩ X).card) < ∑ _z ∈ b.C \ X, 4 := by
    refine sum_lt_sum (fun z hz => le_trans (card_le_card inter_subset_left)
      (le_of_eq (reg z (mem_sdiff.mp hz).1))) ⟨v,hv,?_⟩
    rw [← vt]
    exact card_lt_card ⟨inter_subset_left,fun h => ne (h.trans inter_subset_right)⟩
  rw [eq, sum_const,smul_eq_mul,nc] at strict
  omega

lemma column_split (b : Frame) (hk : b.k = 2) (hg : b.g = 0)
    (X : Points) (sub : X ⊆ b.C) (sz : X.card = 5)
    (xi : ∀ u ∈ X, ∀ v ∈ X, v ∉ b.D u)
    (all : ∀ v ∈ b.C \ X, b.D v ⊆ X)
    (a) (ha : a ∈ b.A) :
    3 * min (b.col a ∩ X).card (b.col a \ X).card + (b.col a).card ≤ 5 := by
  have cap := column_max b hk a ha
  have eq := card_inter_add_card_sdiff (b.col a) X
  by_cases one : (b.col a ∩ X).Nonempty
  · by_cases two : (b.col a \ X).Nonempty
    · have reg := four_regular b hk hg
      obtain ⟨u,hu⟩ := one
      obtain ⟨v,hv⟩ := two
      obtain ⟨cu,ux⟩ := mem_inter.mp hu
      obtain ⟨cv,vx⟩ := mem_sdiff.mp hv
      have uc := sub ux
      have vc := (mem_filter.mp cv).1
      have dis (z) (hz : z ∈ b.col a) : Disjoint (b.D z) (b.col a) :=
        disjoint_left.mpr fun w h hw => disjoint_left.mp
          (b.edge z (mem_filter.mp hz).1 w h).2.1 (mem_filter.mp hz).2 (mem_filter.mp hw).2
      have left := card_le_card (union_subset (all v (mem_sdiff.mpr ⟨vc,vx⟩))
        (show b.col a ∩ X ⊆ X from inter_subset_right))
      rw [card_union_of_disjoint ((dis v cv).mono_right inter_subset_left),
        show (b.D v).card = 4 from reg v vc,sz] at left
      have opp : b.D u ⊆ b.C \ X := fun w hw => mem_sdiff.mpr
        ⟨(b.rows u uc).2.1 hw,fun hx => xi u ux w hx hw⟩
      have rhs : b.col a \ X ⊆ b.C \ X := fun w hw =>
        mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw).1).1,(mem_sdiff.mp hw).2⟩
      have right := card_le_card (union_subset opp rhs)
      rw [card_union_of_disjoint ((dis u cu).mono_right sdiff_subset),
        show (b.D u).card = 4 from reg u uc,card_sdiff_of_subset sub,sz] at right
      have := b.nc
      have := b.side
      omega
    · rw [not_nonempty_iff_eq_empty.mp two, card_empty]
      omega
  · rw [not_nonempty_iff_eq_empty.mp one, card_empty]
    omega

lemma sum_hits (b : Frame) (X : Points) (sub : X ⊆ b.C) (U : Points) :
    (∑ a ∈ U, (b.col a ∩ X).card) = ∑ x ∈ X, (b.S x ∩ U).card := by
  let f (z : Fin 23) : ℕ := if z ∈ X then 1 else 0
  calc
    _ = ∑ a ∈ U, ∑ x ∈ b.col a, f x := by
      refine sum_congr rfl fun a _ => ?_
      rw [← filter_mem_eq_inter, card_filter]
    _ = _ := by
      rw [mix_cols]
      simp only [f,mul_ite,mul_one,mul_zero, ← sum_filter,filter_mem_eq_inter,
        inter_eq_right.mpr sub]

/- Split the rows into two independent five-sets. A column meeting
   both sides has only one neighbor in each, so there can be at most
   three such columns. Place each column opposite its larger side. -/
lemma no_twins_at_twenty (b : Frame) (hk : b.k = 2) (hg : b.g = 0) : False := by
  obtain ⟨X,sub,sz,ind,all⟩ := split_cols b hk hg
  let l (a) := (b.col a ∩ X).card
  let r (a) := (b.col a \ X).card
  let f (a) := min (l a) (r a)
  let U := b.A.filter fun a => r a ≤ l a
  have ua : U ⊆ b.A := filter_subset _ _
  have small : (∑ a ∈ b.A, f a) ≤ 3 := by
    have low := many_cols b hk hg
    have cap : (∑ a ∈ b.A, (3 * f a + (b.col a).card)) ≤ ∑ _a ∈ b.A, 5 :=
      sum_le_sum fun a ha => column_split b hk hg X sub sz ind all a ha
    rw [sum_add_distrib, ← mul_sum,sum_const,smul_eq_mul,b.na,b.side] at cap
    omega
  have D : (∑ x ∈ X, b.d x) = (∑ x ∈ X, b.s x) + 20 := by
    have t : (∑ _x ∈ X, (4 : ℕ)) = 20 := by rw [sum_const,smul_eq_mul,sz]
    rw [← t,← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have eq : b.s x + b.t x = b.d x := (b.rows x (sub hx)).2.2.1
    rwa [four_regular b hk hg x (sub hx),eq_comm] at eq
  have hit : (∑ a ∈ b.A, l a) = ∑ x ∈ X, b.s x := by
    rw [show (∑ a ∈ b.A, l a) = _ from sum_hits b X sub b.A]
    exact sum_congr rfl fun x hx => congrArg card (inter_eq_left.mpr (b.rows x (sub hx)).1)
  have pay : (∑ a ∈ b.A, f a) + (∑ a ∈ U, l a) =
      (∑ x ∈ X, b.s x) + ∑ a ∈ U, r a := by
    rw [← hit, ← sum_sdiff ua, ← sum_sdiff ua, add_assoc, add_assoc]
    refine congrArg₂ (· + ·) (sum_congr rfl fun a ha => min_eq_left ?_) ?_
    · have h : ¬ r a ≤ l a := fun p => (mem_sdiff.mp ha).2
        (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,p⟩)
      omega
    · rw [add_comm (∑ a ∈ U, f a)]
      exact congrArg ((∑ a ∈ U, l a) + ·) (sum_congr rfl fun a ha =>
        min_eq_right (mem_filter.mp ha).2)
  have price : (∑ a ∈ U, b.d a) =
      ((∑ a ∈ U, l a) + ∑ a ∈ U, r a) + 2*U.card := by
    rw [mul_comm 2, ← smul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    dsimp only [l,r]
    rw [card_inter_add_card_sdiff, ← hk]
    exact (b.cols a (ua ha)).1.symm
  have cost := b.budget U X ua sub
  simp only [sum_add_distrib,← mul_sum, no_internal b X ind, D,price,hk,b.side,
    show b.q - 20 = 0 from hg,← sum_hits b X sub U] at cost
  dsimp only [l,Frame.s] at pay cost
  omega

abbrev Frame.e (b : Frame) (x y) := decide (y ∈ b.D x)
def mult (s i : ℕ) := if s < 2*i then 2 else if s = 2*i then 1 else 0
def net (s t d i : ℕ) (e : Bool) :=
  d - 2*i - (if s < t ∧ e then 2 else 0)

abbrev Frame.out (b : Frame) (x) := b.A \ b.S x
abbrev Frame.revenue (b : Frame) (x y) :=
  net (b.s x) (b.t x) (b.d y) (b.over x y) (b.e x y)
abbrev Frame.base (b : Frame) (x) := b.p x + b.center (b.out x).card
abbrev Frame.fund (b : Frame) (x) := b.g + ∑ p ∈ b.out x, b.d p

lemma outside_size (b : Frame) (x) (hx : x ∈ b.C) :
    (b.out x).card = 11-b.s x ∧ 0 < (b.out x).card := by
  have t := (sum_limit b x hx).1
  have d := b.limit x
  have e := (b.rows x hx).2.2.1
  rw [Frame.out,card_sdiff_of_subset (b.rows x hx).1,b.na,b.side]
  dsimp only [Frame.s,Frame.t] at *
  split at d <;> omega

lemma outside_support (b : Frame) (x y) (hy : y ∈ b.C) :
    b.i (b.out x) y = b.s y-b.over x y := by
  have sy := (b.rows y hy).1
  have eq : b.S y ∩ (b.A \ b.S x) = b.S y \ b.S x := by
    ext z
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sy h.1,h.2⟩⟩
  have := card_sdiff_add_card_inter (b.S y) (b.S x)
  dsimp only [Frame.s,Frame.over,Frame.i,Frame.out]
  rw [eq]
  omega

/- Move the columns outside the support of x. Add x if profitable.
   Its neighbors lose two units of revenue in the latter case. -/
set_option maxHeartbeats 550000 in
lemma add_row (b : Frame) (x) (hx : x ∈ b.C)
    (T : Points) (tc : T ⊆ b.C) (absent : x ∉ T)
    (ind : ∀ y ∈ T, ∀ z ∈ T, z ∉ b.D y) :
    (∑ y ∈ T, b.revenue x y) + b.base x ≤ b.fund x := by
  let U := b.out x
  let pay (y) := b.d y + 2 * b.i U y - 2*b.s y
  have diff (y) (hy : y ∈ b.C) : pay y = b.d y - 2*b.over x y := by
    dsimp only [pay,U]
    rw [outside_support b x y hy]
    have le : b.over x y ≤ b.s y := card_le_card inter_subset_left
    omega
  by_cases pos : b.s x < b.t x
  · let loss (y) : ℕ := if y ∈ b.D x then 2 else 0
    let V := T.filter (fun y => loss y ≤ pay y)
    have sub : V ⊆ T := filter_subset _ _
    have vc := sub.trans tc
    have xv : x ∉ V := fun h => absent (sub h)
    have cost : (∑ y ∈ T, b.revenue x y) + (∑ y ∈ V, loss y) = ∑ y ∈ V, pay y := by
      have drop : (∑ y ∈ V, (pay y - loss y)) = ∑ y ∈ T, b.revenue x y := by
        have h : (∑ y ∈ V, (pay y - loss y)) = ∑ y ∈ T, (pay y - loss y) := by
          refine sum_subset sub fun y hy hn => Nat.sub_eq_zero_of_le ?_
          exact le_of_not_ge (fun e => hn (mem_filter.mpr ⟨hy,e⟩))
        rw [h]
        refine sum_congr rfl fun y hy => ?_
        simp [Frame.revenue,Frame.e,net,diff y (tc hy),loss,pos]
      rw [← drop, ← sum_add_distrib]
      exact sum_congr rfl fun y hy => Nat.sub_add_cancel (mem_filter.mp hy).2
    have edges : (∑ y ∈ insert x V, (b.D y ∩ insert x V).card) = ∑ y ∈ V, loss y := by
      rw [sum_insert xv,inter_insert_of_notMem (b.inner x hx).1,inter_comm (b.D x) V,
        ← filter_mem_eq_inter (s := V) (t := b.D x),card_filter,← sum_add_distrib]
      refine sum_congr rfl fun y hy => ?_
      have empty : b.D y ∩ V = ∅ := disjoint_iff_inter_eq_empty.mp
        (disjoint_left.mpr fun z hz hv => ind y (sub hy) z (sub hv) hz)
      by_cases e : y ∈ b.D x
      · rw [inter_insert_of_mem (b.edge x hx y e).1,empty]
        simp [loss,e]
      · have rev : x ∉ b.D y := fun k => e (b.edge y (vc hy) x k).1
        rw [inter_insert_of_notMem rev,empty]
        simp [loss,e]
    have h := take_full b U (insert x V) sdiff_subset (insert_subset_iff.mpr ⟨hx,vc⟩)
    have arg : (∑ y ∈ insert x V, pay y) + b.center U.card ≤
        b.fund x + ∑ y ∈ V, loss y := by rwa [edges] at h
    have same : b.over x x = b.s x := by simp [Frame.over,Frame.i,Frame.s]
    rw [sum_insert xv,diff x hx,same,← cost] at arg
    dsimp only [U] at arg
    dsimp only [Frame.base,Frame.p,minor]
    omega
  · have zero : b.p x = 0 := by
      have st : b.s x + b.t x = b.d x := (b.rows x hx).2.2.1
      unfold Frame.p minor
      omega
    have h := take_full b U T sdiff_subset tc
    have eq : (∑ y ∈ T, b.revenue x y) = ∑ y ∈ T, pay y := by
      refine sum_congr rfl fun y hy => ?_
      simp [Frame.revenue,net,diff y (tc hy),pos]
    rw [eq, Frame.base,zero,zero_add]
    rw [no_internal b _ ind,add_zero] at h
    exact h

lemma column_pay (b : Frame) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, (b.s y - b.over x y) * b.revenue x y) +
      (11-b.s x) * b.base x ≤ (11-b.s x) * b.fund x := by
  let U := b.out x
  have one (a) (ha : a ∈ U) :
      (∑ y ∈ b.col a, b.revenue x y) + b.base x ≤ b.fund x := by
    refine add_row b x hx _ (filter_subset _ _) ?_ ?_
    · exact fun h => (mem_sdiff.mp ha).2 (mem_filter.mp h).2
    · exact fun y hy z hz e => disjoint_left.mp (b.edge y (mem_filter.mp hy).1 z e).2.1
        (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have h := sum_le_sum one
  rw [sum_add_distrib, mix_cols, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    (outside_size b x hx).1] at h
  have eq : (∑ y ∈ b.C, (b.S y ∩ U).card * b.revenue x y) =
      ∑ y ∈ b.C.erase x, (b.s y - b.over x y) * b.revenue x y := by
    rw [← sum_erase_add _ _ hx]
    have empty : b.S x ∩ U = ∅ := by simp [U,Frame.out]
    rw [empty,card_empty,zero_mul,add_zero]
    exact sum_congr rfl fun y hy => congrArg (· * b.revenue x y)
      (outside_support b x y (mem_erase.mp hy).2)
  rwa [eq] at h

lemma majority_pay (b : Frame) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x,
      mult (11-b.s x) (b.s y-b.over x y) * b.revenue x y) + 2*b.base x ≤
      2*b.fund x := by
  let U := b.out x
  have un : 0 < U.card := (outside_size b x hx).2
  have empty : b.S x ∩ U = ∅ := by simp [U,Frame.out]
  have no (a) : ¬chosen U (b.S x) a := by
    simp only [chosen,empty,card_empty,mul_zero]
    omega
  have h : (∑ a ∈ U, ((∑ y ∈ b.C, if chosen U (b.S y) a then
      b.revenue x y else 0) + b.base x)) ≤ ∑ _a ∈ U, b.fund x := by
    refine sum_le_sum fun a _ => ?_
    rw [← sum_filter]
    exact add_row b x hx _ (filter_subset _ _) (fun h => no a (mem_filter.mp h).2)
      (major_ind b U a)
  rw [sum_add_distrib,sum_comm,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    ← sum_erase_add _ _ hx] at h
  simp only [no, if_false, sum_const_zero, add_zero] at h
  apply Nat.le_of_mul_le_mul_left _ un
  rw [mul_add,mul_left_comm U.card 2 (b.base _),mul_left_comm U.card 2]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 h)
  rw [mul_add 2 (∑ _y ∈ _, _) _]
  refine Nat.add_le_add_right ?_ _
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun y hy => ?_
  have eff : (b.S y ∩ U).card = b.s y-b.over x y :=
    outside_support b x y (mem_erase.mp hy).2
  have size : U.card = 11-b.s x := (outside_size b x hx).1
  rw [← eff,← size]
  unfold mult chosen
  split_ifs with h₁ h₂
  · simp only [h₁,true_or,if_true,sum_const,smul_eq_mul]
    rw [mul_left_comm U.card 2]
  · simp only [h₂,lt_self_iff_false,false_or,true_and,integrate,mul_zero,add_zero,
      one_mul,Nat.mul_assoc,le_refl]
  · simp only [h₁,h₂,false_and,or_self,if_false,sum_const_zero,zero_mul,mul_zero,le_refl]

/- The first three entries multiply equalities. The other five
   entries, all nonnegative, multiply upper bounds. -/
structure Rates where
  c : ℤ
  a : ℤ
  j : ℤ
  w : ℕ
  p : ℕ
  m : ℕ
  n : ℕ
  l : ℕ

def face (s t : ℕ) (r : Rates) (u v i : ℕ) (e : Bool) : ℤ :=
  let d := u+v
  let z := u-i
  let y := net s t d i e
  r.c + r.a*((if e then 1 else 0 : ℕ) : ℤ) + r.j*v +
    (r.w:ℤ)*((i:ℤ)+((if e then d else 0 : ℕ):ℤ)-u) +
    (r.p:ℤ)*((if e then minor d u else 0 : ℕ):ℤ) +
    (r.m:ℤ)*((majority s i d u:ℤ)-2*i) +
    (r.n:ℤ)*(((mult (11-s) z*y:ℕ):ℤ)-2*z) +
    (r.l:ℤ)*(((z*y:ℕ):ℤ)-((11-s:ℕ):ℤ)*z)

def price (k g s t : ℕ) (r : Rates) : ℤ :=
  let I := (g:ℤ) + ((k*s:ℕ):ℤ) - ((k*(2*s-11):ℕ):ℤ) - t
  let O := (g:ℤ) + ((k*(11-s):ℕ):ℤ) - ((k*(2*(11-s)-11):ℕ):ℤ) - minor (s+t) s
  (11-(k:ℤ))*r.c + r.a*t + r.j*(40+2*(g:ℤ)-t) +
    (r.w:ℤ)*((g:ℤ)+((k*(11-s):ℕ):ℤ)) + (r.p:ℤ)*g +
    (r.m:ℤ)*(2*I) + (r.n:ℤ)*(2*O) + (r.l:ℤ)*(((11-s:ℕ):ℤ)*O)

abbrev Frame.val (b : Frame) (x) (r : Rates) (y) :=
  face (b.s x) (b.t x) r (b.s y) (b.t y) (b.over x y) (b.e x y)

lemma e_sum (b : Frame) (x) (hx : x ∈ b.C) (f : Fin 23 → ℕ) :
    (∑ y ∈ b.C.erase x, if b.e x y then f y else 0) = ∑ y ∈ b.D x, f y := by
  have eq : (b.C.erase x).filter (fun y => b.e x y = true) = b.D x := by
    ext y
    simp only [mem_filter, mem_erase, Frame.e, decide_eq_true_eq]
    exact ⟨fun h => h.2,fun hy =>
      ⟨⟨fun e => (b.inner x hx).1 (e ▸ hy), (b.rows x hx).2.1 hy⟩, hy⟩⟩
  rw [← sum_filter, eq]

lemma elided (b : Frame) (x) (hx : x ∈ b.C) :
    ((b.C.erase x).card : ℤ) = 11 - (b.k : ℤ) ∧
    (∑ y ∈ b.C.erase x, (b.s y : ℤ)) = (b.m:ℤ) - b.q - ((b.k*11:ℕ):ℤ) - b.s x ∧
    (∑ y ∈ b.C.erase x, (b.t y : ℤ)) = 2*(b.q:ℤ) - b.t x ∧
    (∑ y ∈ b.C.erase x, (b.over x y : ℤ)) =
      (∑ a ∈ b.S x, (b.d a : ℤ)) - (((b.k*b.s x:ℕ):ℤ)+b.s x) := by
  have h := column_total b (b.S x) (b.rows x hx).1
  have self : b.over x x = b.s x := by simp [Frame.over,Frame.i,Frame.s]
  have sub := sum_erase_add b.C (b.over x) hx
  rw [self] at sub
  have ss := sum_erase_add b.C b.s hx
  have ts := sum_erase_add b.C b.t hx
  obtain ⟨totS,totT⟩ := row_totals b
  rw [b.side] at totS
  have n := b.nc
  have hc := card_pos.mpr ⟨x,hx⟩
  have side := b.side
  simp only [← Nat.cast_sum,card_erase_of_mem hx]
  change (∑ y ∈ b.C, b.over x y) + b.k*b.s x = _ at h
  refine ⟨?_,?_,?_,?_⟩ <;> omega

lemma support_bounds (b : Frame) (x) (hx : x ∈ b.C) :
    let Q := b.C.erase x
    let J := ∑ y ∈ Q, (b.over x y:ℤ)
    let L := ∑ y ∈ Q, ((b.s y-b.over x y:ℕ):ℤ)
    let I := (b.g:ℤ)+((b.k*b.s x:ℕ):ℤ)-((b.k*(2*b.s x-11):ℕ):ℤ)-b.t x
    let O := (b.g:ℤ)+((b.k*(11-b.s x):ℕ):ℤ)-((b.k*(2*(11-b.s x)-11):ℕ):ℤ)-b.p x
    ((∑ y ∈ Q, (majority (b.s x) (b.over x y) (b.d y) (b.s y):ℤ)) - 2*J ≤ 2*I) ∧
    ((∑ y ∈ Q, ((mult (11-b.s x) (b.s y-b.over x y)*b.revenue x y:ℕ):ℤ)) - 2*L ≤ 2*O) ∧
    ((∑ y ∈ Q, (((b.s y-b.over x y)*b.revenue x y:ℕ):ℤ)) -
      ((11-b.s x:ℕ):ℤ)*L ≤ ((11-b.s x:ℕ):ℤ)*O) := by
  intro Q J L I O
  have si : b.s x+b.t x = b.d x := (b.rows x hx).2.2.1
  have h := support_majority b x hx
  have col := (elided b x hx).2.2.2
  have inside : (∑ y ∈ Q, (majority (b.s x) (b.over x y) (b.d y) (b.s y):ℤ)) -
      2*J ≤ 2*I := by
    rw [Frame.center,b.side] at h
    dsimp only [J,I,Q]
    rw [← Nat.cast_sum]
    rw [← Nat.cast_sum (s := b.S x)] at col
    omega
  have out := column_total b (b.out x) sdiff_subset
  have zero : b.i (b.out x) x = 0 := by simp [Frame.i,Frame.out]
  have size := (outside_size b x hx).1
  have cost : (∑ y ∈ Q, (b.s y-b.over x y)) + b.k*(11-b.s x) =
      ∑ a ∈ b.out x, b.d a := by
    rw [← sum_erase_add _ _ hx,zero,add_zero,size] at out
    have same : (∑ y ∈ Q, (b.s y-b.over x y)) = ∑ y ∈ Q, b.i (b.out x) y :=
      sum_congr rfl fun y hy => (outside_support b x y (mem_erase.mp hy).2).symm
    rw [same]
    exact out
  have budget : (b.fund x:ℤ) - b.base x = L + O := by
    dsimp only [L,O,Frame.fund,Frame.base,Frame.center]
    rw [size,b.side,← Nat.cast_sum]
    omega
  refine ⟨inside,?_,?_⟩
  · have m := majority_pay b x hx
    dsimp only [Q]
    rw [← Nat.cast_sum]
    omega
  · have c := column_pay b x hx
    dsimp only [Q]
    rw [← Nat.cast_sum]
    have eq := congrArg (fun z : ℤ => ((11-b.s x:ℕ):ℤ)*z) budget
    rw [mul_sub,mul_add,← Nat.cast_mul,← Nat.cast_mul] at eq
    omega

lemma adjacent_bounds (b : Frame) (x) (hx : x ∈ b.C) :
    let Q := b.C.erase x
    (∑ y ∈ Q, ((if b.e x y then 1 else 0 : ℕ):ℤ)) = (b.t x:ℤ) ∧
    (∑ y ∈ Q, ((if b.e x y then b.p y else 0 : ℕ):ℤ)) ≤ (b.g:ℤ) ∧
    (∑ y ∈ Q, (b.over x y:ℤ)) + (∑ y ∈ Q, ((if b.e x y then b.d y else 0 : ℕ):ℤ))
      - (∑ y ∈ Q, (b.s y:ℤ)) ≤ (b.g:ℤ)+((b.k*(11-b.s x):ℕ):ℤ) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [← Nat.cast_sum, e_sum b x hx (fun _ => 1),sum_const,smul_eq_mul,mul_one]
  · rw [← Nat.cast_sum,e_sum b x hx b.p]
    exact Int.ofNat_le.mpr (nbhd_gain b x hx)
  · obtain ⟨_,ss,_,os⟩ := elided b x hx
    have le : b.s x ≤ 11 := (card_le_card (b.rows x hx).1).trans_eq (b.na.trans b.side)
    have ks : b.k*b.s x + b.k*(11-b.s x) = b.k*11 := by
      rw [← Nat.mul_add,Nat.add_sub_of_le le]
    have h := b.wt x hx
    rw [os,ss,← Nat.cast_sum (s := b.C.erase x),e_sum b x hx b.d,← Nat.cast_sum]
    dsimp only [Frame.g]
    omega

set_option maxHeartbeats 850000 in
lemma row_bound (b : Frame) (x) (hx : x ∈ b.C) (r : Rates) :
    (∑ y ∈ b.C.erase x, b.val x r y) ≤ price b.k b.g (b.s x) (b.t x) r := by
  have st : b.s x + b.t x = b.d x := (b.rows x hx).2.2.1
  obtain ⟨nc,_,ts,_⟩ := elided b x hx
  obtain ⟨ad,p,w⟩ := adjacent_bounds b x hx
  obtain ⟨m,n,l⟩ := support_bounds b x hx
  have eq : (∑ y ∈ b.C.erase x, b.val x r y) =
      ∑ y ∈ b.C.erase x, (r.c + r.a*((if b.e x y then 1 else 0 : ℕ):ℤ) + r.j*b.t y +
        (r.w:ℤ)*((b.over x y:ℤ)+((if b.e x y then b.d y else 0 : ℕ):ℤ)-b.s y) +
        (r.p:ℤ)*((if b.e x y then b.p y else 0 : ℕ):ℤ) +
        (r.m:ℤ)*((majority (b.s x) (b.over x y) (b.d y) (b.s y):ℤ)-2*b.over x y) +
        (r.n:ℤ)*(((mult (11-b.s x) (b.s y-b.over x y)*b.revenue x y:ℕ):ℤ)
          - 2*((b.s y-b.over x y:ℕ):ℤ)) +
        (r.l:ℤ)*((((b.s y-b.over x y)*b.revenue x y:ℕ):ℤ) -
          ((11-b.s x:ℕ):ℤ)*((b.s y-b.over x y:ℕ):ℤ))) := by
    refine sum_congr rfl fun y hy => ?_
    have d : b.s y+b.t y = b.d y := (b.rows y (mem_erase.mp hy).2).2.2.1
    simp only [Frame.val,face,d,Frame.p,Frame.revenue]
  have qt : (40:ℤ)+2*(b.g:ℤ) = 2*(b.q:ℤ) := by
    have := b.qlo
    dsimp only [Frame.g]
    omega
  rw [eq,price,st]
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    nc,ad,ts,qt,Frame.p]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left w (Int.natCast_nonneg r.w)))
    (mul_le_mul_of_nonneg_left p (Int.natCast_nonneg r.p)))
    (mul_le_mul_of_nonneg_left m (Int.natCast_nonneg r.m)))
    (mul_le_mul_of_nonneg_left n (Int.natCast_nonneg r.n)))
    (mul_le_mul_of_nonneg_left l (Int.natCast_nonneg r.l))

lemma sum_pairs (C : Points) (F : Fin 23 → Fin 23 → ℤ)
    (ok : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 0 ≤ F x y + F y x) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C.erase x, F x y := by
  have erase (x) : C.erase x = C.filter (fun y => y ≠ x) := by
    ext y
    simp only [mem_erase, mem_filter, and_comm]
  have rev : (∑ x ∈ C, ∑ y ∈ C.erase x, F x y) = ∑ x ∈ C, ∑ y ∈ C.erase x, F y x := by
    simp_rw [erase, sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [ne_comm]
  have h : 0 ≤ ∑ x ∈ C, ∑ y ∈ C.erase x, (F x y + F y x) := by
    exact sum_nonneg fun x hx => sum_nonneg fun y hy =>
      ok x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
  simp only [sum_add_distrib] at h
  rw [← rev] at h
  omega

lemma column_swap (b : Frame) (K : Points) (_sub : K ⊆ b.A) :
    (∑ a ∈ K, (b.col a).card) = ∑ x ∈ b.C, b.i K x := by
  simpa only [Frame.i, sum_const, smul_eq_mul, mul_one] using mix_cols b K (fun _ => 1)

lemma count_overlap (b : Frame) :
    (∑ a ∈ b.A, (b.col a).card * (b.col a).card) =
      (∑ x ∈ b.C, ∑ y ∈ b.C.erase x, b.over x y) + ∑ x ∈ b.C, b.s x := by
  have eq : (∑ a ∈ b.A, ∑ _x ∈ b.col a, (b.col a).card) =
      ∑ x ∈ b.C, ∑ a ∈ b.S x, (b.col a).card := by
    simp_rw [Frame.col,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (b.rows x hx).1]
  simp only [sum_const,smul_eq_mul] at eq
  rw [eq,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have self : b.over x x = b.s x := by simp [Frame.over,Frame.i,Frame.s]
  rw [← self,sum_erase_add _ _ hx]
  exact column_swap b _ (b.rows x hx).1

lemma square_bound (b : Frame) (h : ℕ) :
    (2*(h:ℤ))*(∑ x ∈ b.C, (b.s x:ℤ)) ≤
      11*(h:ℤ)*(h+1) + ∑ x ∈ b.C, ∑ y ∈ b.C.erase x, (b.over x y:ℤ) := by
  have tot : (∑ a ∈ b.A, (b.col a).card) = ∑ x ∈ b.C, b.s x := by
    rw [column_swap b b.A (Subset.refl _)]
    exact sum_congr rfl fun x hx => congrArg card (inter_eq_left.mpr (b.rows x hx).1)
  have cap : (∑ a ∈ b.A, (2*h+1)*(b.col a).card) ≤
      ∑ a ∈ b.A, (h*(h+1) + (b.col a).card*(b.col a).card) := by
    refine sum_le_sum fun a _ => ?_
    rcases le_or_gt (b.col a).card h with l | l
    · nlinarith
    · nlinarith
  rw [← mul_sum,tot,sum_add_distrib,count_overlap,sum_const,smul_eq_mul,b.na,b.side,
    add_mul,one_mul] at cap
  have z : 2*h*(∑ x ∈ b.C, b.s x) ≤
      11*(h*(h+1)) + ∑ x ∈ b.C, ∑ y ∈ b.C.erase x, b.over x y := by omega
  have z' := Int.ofNat_le.mpr z
  push_cast at z'
  simpa only [mul_assoc] using z'

structure Plane where
  u : ℤ
  v : ℤ
  mass : ℕ
  h : ℕ

def limitPrice (z : ℕ) (u : Plane) (s t : ℕ) : ℤ :=
  u.u + u.v*t - (u.mass:ℤ)*s + 2*(u.h:ℤ)*z*s

def margin (k g z : ℕ) (u : Plane) : ℤ :=
  (u.mass:ℤ)*(68-(g:ℤ)-11*k) - (12-(k:ℤ))*u.u - (40+2*(g:ℤ))*u.v -
    11*(u.h:ℤ)*(u.h+1)*z

set_option maxHeartbeats 850000 in
lemma combine (b : Frame) (z : ℕ) (u : Plane) (R : Fin 23 → Rates)
    (strict : 0 < margin b.k b.g z u)
    (localBound : ∀ x ∈ b.C, price b.k b.g (b.s x) (b.t x) (R x) ≤
      limitPrice z u (b.s x) (b.t x))
    (pairs : ∀ x ∈ b.C, ∀ y ∈ b.C, x ≠ y →
      2*(z:ℤ)*b.over x y ≤ b.val x (R x) y + b.val y (R y) x) : False := by
  let value := fun x y => b.val x (R x) y - (z:ℤ)*b.over x y
  have bal : 0 ≤ ∑ x ∈ b.C, ∑ y ∈ b.C.erase x, value x y := by
    refine sum_pairs b.C value ?_
    intro x hx y hy ne
    have rev : b.over y x = b.over x y := congrArg Finset.card (inter_comm _ _)
    dsimp only [value]
    rw [rev]
    linarith only [pairs x hx y hy ne]
  have pay : (∑ x ∈ b.C, ∑ y ∈ b.C.erase x, b.val x (R x) y) ≤
      ∑ x ∈ b.C, limitPrice z u (b.s x) (b.t x) :=
    sum_le_sum fun x hx => (row_bound b x hx _).trans (localBound x hx)
  have size : (b.C.card:ℤ) = 12 - (b.k:ℤ) := by
    have := b.nc
    have := b.side
    omega
  have inc : (∑ x ∈ b.C, (b.t x:ℤ)) = 40 + 2*(b.g:ℤ) := by
    have := b.qlo
    rw [← Nat.cast_sum,(row_totals b).2]
    dsimp only [Frame.g]
    omega
  have wt : 68 - (b.g:ℤ) - 11*b.k ≤ ∑ x ∈ b.C, (b.s x:ℤ) := by
    have := b.lo
    have := b.qlo
    have s := (row_totals b).1
    rw [b.side] at s
    rw [← Nat.cast_sum]
    dsimp only [Frame.g]
    omega
  have w := mul_le_mul_of_nonneg_left wt (Int.natCast_nonneg u.mass)
  have sq := mul_le_mul_of_nonneg_left (square_bound b u.h) (Int.natCast_nonneg z)
  simp only [value,sum_sub_distrib,← mul_sum] at bal
  simp only [limitPrice,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,
    nsmul_eq_mul,size,inc] at pay
  unfold margin at strict
  linarith only [strict,bal,pay,w,sq]

/- The checker reads only integer tables. Compute one orientation of
   every unordered pair and include the reverse price in the test. -/
structure Entry where
  s : ℕ
  t : ℕ
  r : Rates

def through (lo : ℕ) (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f (lo+n) && through lo f n

lemma through_get (lo : ℕ) (f : ℕ → Bool) (n i : ℕ) (l : lo ≤ i) (h : i < lo+n)
    (test : through lo f n = true) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [through,Bool.and_eq_true] at test
    rcases eq_or_ne i (lo+n) with rfl | ne
    · exact test.1
    · exact ih (by omega) test.2

def both (x y : Entry) (i : ℕ) (e : Bool) :=
  face x.s x.t x.r y.s y.t i e + face y.s y.t y.r x.s x.t i e

abbrev Entry.profit (x : Entry) := minor (x.s+x.t) x.s

abbrev allowed (k : ℕ) (x y : Entry) : Prop :=
  x.s+y.s ≤ 11 ∧ x.t+y.t+k ≤ 12 ∧ x.s+x.t+(y.s+y.t) ≤ 18 ∧
  (1 ≤ k → 40+2*(k*(11-(x.s+y.s))) ≤ 11*(12-(x.t+y.t))+7*(11-(x.s+y.s)))

def comparePair (k g coeff : ℕ) (x y : Entry) : Bool :=
  let lo := x.s + y.s - 11
  let hi := min x.s y.s
  (if x.profit+y.profit ≤ g then through lo (fun i => decide (2*(coeff:ℤ)*i ≤ both x y i false)) (hi+1-lo) else true) &&
  (if allowed k x y ∧ x.profit+y.profit ≤ g+2 then
    decide (0 ≤ both x y 0 true) else true)

def allPairs (k g coeff : ℕ) : List Entry → Bool
  | [] => true
  | x :: xs => comparePair k g coeff x x && xs.all (comparePair k g coeff x) && allPairs k g coeff xs

lemma found_pair (k g coeff : ℕ) (xs : List Entry) (ok : allPairs k g coeff xs = true) (x y : Entry)
    (hx : x ∈ xs) (hy : y ∈ xs) : comparePair k g coeff x y = true ∨ comparePair k g coeff y x = true := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [allPairs,Bool.and_eq_true,List.all_eq_true] at ok
    rcases List.mem_cons.mp hx with rfl | tx <;> rcases List.mem_cons.mp hy with rfl | ty
    · exact Or.inl ok.1.1
    · exact Or.inl (ok.1.2 y ty)
    · exact Or.inr (ok.1.2 x tx)
    · exact ih ok.2 tx ty

lemma read_pair (k g coeff : ℕ) (x y : Entry) (i : ℕ) (e : Bool)
    (small : i ≤ x.s) (small' : i ≤ y.s) (large : x.s+y.s ≤ 11+i)
    (adj : e = true → i = 0 ∧ allowed k x y)
    (amount : x.profit+y.profit ≤ g + if e then 2 else 0)
    (ok : comparePair k g coeff x y = true) : 2*(coeff:ℤ)*i ≤ both x y i e := by
  simp only [comparePair,Bool.and_eq_true] at ok
  cases e with
  | false =>
    have h := ok.1
    rw [if_pos (show x.profit+y.profit ≤ g from amount)] at h
    exact of_decide_eq_true (through_get _ _ _ i (by omega) (by omega) h)
  | true =>
    obtain ⟨rfl,deg⟩ := adj rfl
    have h := ok.2
    rw [if_pos (show allowed k x y ∧ x.profit+y.profit ≤ g+2 from ⟨deg,amount⟩)] at h
    simpa only [Nat.cast_zero,mul_zero] using of_decide_eq_true h

lemma pair_valid (b : Frame) (g coeff : ℕ) (hg : b.g ≤ g) (xs : List Entry) (ok : allPairs b.k g coeff xs = true)
    (R : Fin 23 → Rates) (entries : ∀ x ∈ b.C, (⟨b.s x,b.t x,R x⟩ : Entry) ∈ xs)
    (x) (hx : x ∈ b.C) (y) (hy : y ∈ b.C) (ne : x ≠ y) :
    2*(coeff:ℤ)*b.over x y ≤ b.val x (R x) y + b.val y (R y) x := by
  have orient (z) (hz : z ∈ b.C) (w) (hw : w ∈ b.C) (nw : z ≠ w)
      (test : comparePair b.k g coeff ⟨b.s z,b.t z,R z⟩ ⟨b.s w,b.t w,R w⟩ = true)
      (sub : b.S w ⊆ b.A) :
      2*(coeff:ℤ)*b.over z w ≤ both ⟨b.s z,b.t z,R z⟩ ⟨b.s w,b.t w,R w⟩ (b.over z w) (b.e z w) := by
    refine read_pair b.k g coeff _ _ _ _ (card_le_card inter_subset_right)
      (card_le_card inter_subset_left) ?_ ?_ ?_ test
    · have h := card_le_card (union_subset sub (b.rows z hz).1)
      rw [b.na,b.side] at h
      have u := card_union_add_card_inter (b.S w) (b.S z)
      dsimp only [Frame.s, Frame.over, Frame.i]
      omega
    · intro adj
      have e : w ∈ b.D z := of_decide_eq_true adj
      have dis := (b.edge z hz w e).2.1.symm
      have deg := b.pair z hz w e
      have cap := two_caps b z hz w e
      refine ⟨card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp dis), cap.1,cap.2,?_,b.left z hz w e⟩
      dsimp only [Frame.s,Frame.t]
      rw [(b.rows z hz).2.2.1,(b.rows w hw).2.2.1]
      exact deg
    · dsimp only [Entry.profit,Frame.s,Frame.t]
      rw [(b.rows z hz).2.2.1,(b.rows w hw).2.2.1]
      simp only [Frame.e,decide_eq_true_eq]
      exact (pair_gain b z w hz hw nw).trans (Nat.add_le_add_right hg _)
  have inter : b.over y x = b.over x y := congrArg Finset.card (inter_comm _ _)
  have sym : b.e y x = b.e x y := by
    simp only [Frame.e,decide_eq_decide]
    exact ⟨fun h => (b.edge y hy x h).1,fun h => (b.edge x hx y h).1⟩
  unfold Frame.val
  rcases found_pair b.k g coeff xs ok _ _ (entries x hx) (entries y hy) with t | t
  · rw [inter,sym]
    exact orient x hx y hy ne t (b.rows y hy).1
  · rw [← inter,← sym,add_comm]
    exact orient y hy x hx ne.symm t (b.rows x hx).1

def legal (k g : ℕ) : List (ℕ × ℕ) :=
  ((List.range 11).flatMap fun s => (List.range 9).map fun t => (s,t)).filter
    (fun p => decide (1 ≤ p.1 ∧ 1 ≤ p.2 ∧ 3 ≤ p.1+p.2 ∧ p.1+p.2 ≤ upper k ∧
      minor (p.1+p.2) p.1 ≤ g))

lemma row_legal (b : Frame) (g : ℕ) (hg : b.g ≤ g) (x) (hx : x ∈ b.C) :
    (b.s x,b.t x) ∈ legal b.k g := by
  have ad : b.d x ≤ upper b.k := b.limit x
  have ld := b.positive x
  obtain ⟨lo,hi,_,_⟩ := sum_limit b x hx
  have pos : 1 ≤ b.s x := (b.rows x hx).2.2.2.1
  have d : b.s x+b.t x = b.d x := (b.rows x hx).2.2.1
  have sz : b.s x < 11 := by unfold upper at ad; split at ad <;> omega
  refine List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩
  · exact List.mem_flatMap.mpr ⟨b.s x,List.mem_range.mpr sz,
      List.mem_map.mpr ⟨b.t x,List.mem_range.mpr (by omega),rfl⟩⟩
  · exact ⟨pos,lo,ld.trans_eq d.symm,d.trans_le ad,
      by rw [show (b.s x,b.t x).1 + (b.s x,b.t x).2 = b.d x from d]
         exact (p_bound b x hx).trans hg⟩

def keys (xs : List Entry) := xs.map fun x => (x.s,x.t)

lemma represented (b : Frame) (g : ℕ) (hg : b.g ≤ g) (xs : List Entry)
    (covers : keys xs = legal b.k g) :
    ∃ R : Fin 23 → Rates, ∀ x ∈ b.C, (⟨b.s x,b.t x,R x⟩ : Entry) ∈ xs := by
  have one (x : Fin 23) : ∃ r : Rates, x ∈ b.C → (⟨b.s x,b.t x,r⟩ : Entry) ∈ xs := by
    by_cases hx : x ∈ b.C
    · have h := row_legal b g hg x hx
      rw [← covers] at h
      obtain ⟨⟨s,t,r⟩,mem,e⟩ := List.mem_map.mp h
      have eq : (s,t) = (b.s x,b.t x) := e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨r,fun _ => mem⟩
    · exact ⟨⟨0,0,0,0,0,0,0,0⟩,fun h => False.elim (hx h)⟩
  exact ⟨fun x => Classical.choose (one x), fun x => Classical.choose_spec (one x)⟩

def priced (k g z : ℕ) (xs : List Entry) (u : Plane) :=
  decide (0 < margin k g z u) &&
  xs.all fun x =>
    if x.profit ≤ g then decide (price k g x.s x.t x.r ≤ limitPrice z u x.s x.t)
    else true

lemma exclusion (b : Frame) (k g hi z : ℕ) (xs : List Entry) (u : Plane)
    (covers : keys xs = legal k hi)
    (ok : allPairs k hi z xs = true) (verified : priced k g z xs u = true)
    (hk : b.k = k) (hg : b.g = g) (small : g ≤ hi) : False := by
  subst k g
  obtain ⟨R,entries⟩ := represented b hi small xs covers
  simp only [priced,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at verified
  refine combine b z u R verified.1 ?_ (pair_valid b hi z small xs ok R entries)
  intro x hx
  have fit : (⟨b.s x,b.t x,R x⟩ : Entry).profit ≤ b.g := by
    dsimp only [Entry.profit,Frame.s,Frame.t]
    rw [(b.rows x hx).2.2.1]
    exact p_bound b x hx
  have row := verified.2 _ (entries x hx)
  rw [if_pos fit] at row
  exact of_decide_eq_true row

/- Bound the memory used in reducing the integer tests by splitting the list
   of rows. The tail of each block is compared with all remaining rows. -/
def startPairs (k g z : ℕ) : ℕ → List Entry → Bool
  | 0, _ => true
  | _+1, [] => true
  | n+1, x::xs => comparePair k g z x x && xs.all (comparePair k g z x) && startPairs k g z n xs

lemma combine_pairs (k g z : ℕ) (xs : List Entry) (n : ℕ)
    (test : startPairs k g z n xs = true) (rest : allPairs k g z (xs.drop n) = true) :
    allPairs k g z xs = true := by
  induction n generalizing xs with
  | zero => exact rest
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [startPairs, Bool.and_eq_true] at test
      rw [allPairs, Bool.and_eq_true]
      exact ⟨by rw [Bool.and_eq_true]; exact test.1, ih xs test.2 rest⟩

def rows0 : List Entry :=
  [
    ⟨1,2,⟨996,9574,(-465),0,0,51,0,0⟩⟩,
    ⟨1,3,⟨2340,7462,(-742),0,0,107,0,0⟩⟩,
    ⟨1,4,⟨4198,4828,(-1010),0,0,77,0,0⟩⟩,
    ⟨1,5,⟨5039,2929,(-996),0,0,58,0,0⟩⟩,
    ⟨2,1,⟨1054,10319,(-524),0,0,0,0,9⟩⟩,
    ⟨2,2,⟨2607,10422,(-1052),0,0,6,0,21⟩⟩,
    ⟨2,3,⟨4247,8116,(-1351),0,0,72,0,0⟩⟩,
    ⟨2,4,⟨8917,3086,(-2143),0,0,333,0,0⟩⟩,
    ⟨2,5,⟨10444,456,(-2195),0,257,364,0,0⟩⟩,
    ⟨2,6,⟨9691,(-348),(-1791),0,312,167,0,0⟩⟩,
    ⟨3,1,⟨1303,3646,(-512),0,0,0,0,22⟩⟩,
    ⟨3,2,⟨2165,4183,(-687),0,0,0,0,4⟩⟩,
    ⟨3,3,⟨3929,3936,(-1101),0,0,27,0,0⟩⟩,
    ⟨3,4,⟨5560,1619,(-1235),0,0,21,0,0⟩⟩,
    ⟨3,5,⟨7036,(-199),(-1306),0,0,28,0,0⟩⟩,
    ⟨3,6,⟨11717,(-6441),(-1612),643,360,0,0,0⟩⟩,
    ⟨3,7,⟨15426,(-10251),(-1724),1027,313,0,0,0⟩⟩,
    ⟨4,1,⟨1388,0,(-526),0,0,95,0,0⟩⟩,
    ⟨4,2,⟨2054,0,(-524),0,0,12,0,0⟩⟩,
    ⟨4,3,⟨3704,0,(-812),0,0,0,45,0⟩⟩,
    ⟨4,4,⟨5955,(-166),(-1275),0,236,25,56,17⟩⟩,
    ⟨4,5,⟨7389,(-2397),(-1278),112,518,6,55,0⟩⟩,
    ⟨4,6,⟨10804,(-6708),(-1438),545,715,0,1,0⟩⟩,
    ⟨5,1,⟨1865,0,(-749),0,0,99,0,0⟩⟩,
    ⟨5,2,⟨2766,0,(-818),0,0,46,0,0⟩⟩,
    ⟨5,3,⟨4493,0,(-1134),0,146,37,51,0⟩⟩,
    ⟨5,4,⟨5968,(-1823),(-1212),0,495,25,89,0⟩⟩,
    ⟨5,5,⟨7684,(-3936),(-1268),205,600,0,36,0⟩⟩,
    ⟨6,1,⟨2409,0,(-992),0,0,79,11,11⟩⟩,
    ⟨6,2,⟨3651,0,(-1163),0,269,63,41,0⟩⟩,
    ⟨6,3,⟨4906,(-1794),(-1203),0,776,47,0,34⟩⟩,
    ⟨6,4,⟨6244,(-3369),(-1231),105,452,32,25,0⟩⟩,
    ⟨7,1,⟨3082,0,(-1271),0,482,58,0,16⟩⟩,
    ⟨7,2,⟨4058,(-2551),(-1237),0,1359,64,0,34⟩⟩,
    ⟨7,3,⟨5167,(-3322),(-1247),0,554,69,0,31⟩⟩,
    ⟨8,1,⟨3209,(-6738),(-1223),0,1894,57,74,0⟩⟩,
    ⟨8,2,⟨4319,(-5858),(-1239),0,1429,65,0,44⟩⟩,
    ⟨9,1,⟨4374,(-14056),(-1454),0,2389,22,109,0⟩⟩]

set_option maxRecDepth 3000 in
lemma keys0 : keys rows0 = legal 0 4 := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs0_0 : startPairs 0 4 262 4 rows0 = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs0_1 : startPairs 0 4 262 3 (rows0.drop 4) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs0_2 : startPairs 0 4 262 4 ((rows0.drop 4).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs0_3 : startPairs 0 4 262 3 (((rows0.drop 4).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs0_4 : startPairs 0 4 262 4 ((((rows0.drop 4).drop 3).drop 4).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs0_5 : startPairs 0 4 262 4 (((((rows0.drop 4).drop 3).drop 4).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs0_6 : startPairs 0 4 262 5 ((((((rows0.drop 4).drop 3).drop 4).drop 3).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs0_7 : allPairs 0 4 262 (((((((rows0.drop 4).drop 3).drop 4).drop 3).drop 4).drop 4).drop 5) = true := by decide +kernel

lemma pairs0 : allPairs 0 4 262 rows0 = true :=
  combine_pairs 0 4 262 rows0 4 pairs0_0 (combine_pairs 0 4 262 (rows0.drop 4) 3 pairs0_1 (combine_pairs 0 4 262 ((rows0.drop 4).drop 3) 4 pairs0_2 (combine_pairs 0 4 262 (((rows0.drop 4).drop 3).drop 4) 3 pairs0_3 (combine_pairs 0 4 262 ((((rows0.drop 4).drop 3).drop 4).drop 3) 4 pairs0_4 (combine_pairs 0 4 262 (((((rows0.drop 4).drop 3).drop 4).drop 3).drop 4) 4 pairs0_5 (combine_pairs 0 4 262 ((((((rows0.drop 4).drop 3).drop 4).drop 3).drop 4).drop 4) 5 pairs0_6 (pairs0_7)))))))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
lemma price0_0 : priced 0 0 262 rows0 ⟨334,8060,6593,6⟩ = true := by decide +kernel

lemma end0_0 (b : Frame) (hk : b.k = 0) (hg : b.g = 0) : False :=
  exclusion b 0 0 4 262 rows0 ⟨334,8060,6593,6⟩ keys0 pairs0 price0_0 hk hg (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
lemma price0_1 : priced 0 1 262 rows0 ⟨6754,6386,7032,6⟩ = true := by decide +kernel

lemma end0_1 (b : Frame) (hk : b.k = 0) (hg : b.g = 1) : False :=
  exclusion b 0 1 4 262 rows0 ⟨6754,6386,7032,6⟩ keys0 pairs0 price0_1 hk hg (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
lemma price0_2 : priced 0 2 262 rows0 ⟨7460,6017,7215,6⟩ = true := by decide +kernel

lemma end0_2 (b : Frame) (hk : b.k = 0) (hg : b.g = 2) : False :=
  exclusion b 0 2 4 262 rows0 ⟨7460,6017,7215,6⟩ keys0 pairs0 price0_2 hk hg (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
lemma price0_3 : priced 0 3 262 rows0 ⟨3415,6081,6277,5⟩ = true := by decide +kernel

lemma end0_3 (b : Frame) (hk : b.k = 0) (hg : b.g = 3) : False :=
  exclusion b 0 3 4 262 rows0 ⟨3415,6081,6277,5⟩ keys0 pairs0 price0_3 hk hg (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
lemma price0_4 : priced 0 4 262 rows0 ⟨89,6072,5935,5⟩ = true := by decide +kernel

lemma end0_4 (b : Frame) (hk : b.k = 0) (hg : b.g = 4) : False :=
  exclusion b 0 4 4 262 rows0 ⟨89,6072,5935,5⟩ keys0 pairs0 price0_4 hk hg (by decide)

def rows1 : List Entry :=
  [
    ⟨2,1,⟨1163,3414,0,0,0,0,0,37⟩⟩,
    ⟨2,2,⟨913,4061,(-163),0,0,77,0,0⟩⟩,
    ⟨3,1,⟨1565,121,0,0,0,0,0,44⟩⟩,
    ⟨3,2,⟨1004,808,0,0,0,23,0,21⟩⟩,
    ⟨3,3,⟨921,1116,(-136),0,0,79,6,0⟩⟩,
    ⟨4,1,⟨946,0,138,0,0,115,0,0⟩⟩,
    ⟨4,2,⟨593,0,186,0,0,87,0,0⟩⟩,
    ⟨4,3,⟨774,0,20,0,0,80,5,0⟩⟩,
    ⟨4,4,⟨595,(-1278),78,0,0,51,51,0⟩⟩,
    ⟨5,1,⟨1259,0,143,0,0,120,0,0⟩⟩,
    ⟨5,2,⟨1121,0,71,0,0,95,0,0⟩⟩,
    ⟨5,3,⟨987,(-1647),101,0,0,59,50,15⟩⟩,
    ⟨5,4,⟨769,(-2208),143,0,0,38,103,3⟩⟩,
    ⟨5,5,⟨974,(-2902),104,71,0,25,128,0⟩⟩,
    ⟨6,1,⟨1649,0,71,0,0,124,0,0⟩⟩,
    ⟨6,2,⟨1380,(-612),62,0,0,116,0,0⟩⟩,
    ⟨6,3,⟨1349,(-1855),53,0,0,77,21,24⟩⟩,
    ⟨6,4,⟨1530,(-2609),0,0,0,78,132,0⟩⟩,
    ⟨6,5,⟨933,(-2916),173,0,0,17,92,0⟩⟩,
    ⟨7,1,⟨2096,(-1760),44,0,0,78,0,0⟩⟩,
    ⟨7,2,⟨2159,(-2725),(-17),0,0,73,0,61⟩⟩,
    ⟨7,3,⟨2830,(-3195),(-221),0,0,88,0,88⟩⟩,
    ⟨7,4,⟨1533,(-3039),109,0,0,41,0,24⟩⟩,
    ⟨8,1,⟨2430,(-4525),64,0,0,64,0,0⟩⟩,
    ⟨8,2,⟨2257,(-2740),17,0,0,83,0,0⟩⟩,
    ⟨8,3,⟨2163,(-2940),12,0,0,71,0,0⟩⟩,
    ⟨9,1,⟨2764,(-7754),95,0,0,46,0,0⟩⟩,
    ⟨9,2,⟨2567,(-4754),76,0,0,60,0,0⟩⟩,
    ⟨10,1,⟨3106,(-11519),135,0,0,35,0,0⟩⟩]

set_option maxRecDepth 3000 in
lemma keys1 : keys rows1 = legal 1 0 := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs1_0 : startPairs 1 0 327 4 rows1 = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs1_1 : startPairs 1 0 327 4 (rows1.drop 4) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs1_2 : startPairs 1 0 327 4 ((rows1.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs1_3 : startPairs 1 0 327 6 (((rows1.drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs1_4 : allPairs 1 0 327 ((((rows1.drop 4).drop 4).drop 4).drop 6) = true := by decide +kernel

lemma pairs1 : allPairs 1 0 327 rows1 = true :=
  combine_pairs 1 0 327 rows1 4 pairs1_0 (combine_pairs 1 0 327 (rows1.drop 4) 4 pairs1_1 (combine_pairs 1 0 327 ((rows1.drop 4).drop 4) 4 pairs1_2 (combine_pairs 1 0 327 (((rows1.drop 4).drop 4).drop 4) 6 pairs1_3 (pairs1_4))))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
lemma price1_0 : priced 1 0 327 rows1 ⟨18096,(-4638),2133,5⟩ = true := by decide +kernel

lemma end1_0 (b : Frame) (hk : b.k = 1) (hg : b.g = 0) : False :=
  exclusion b 1 0 0 327 rows1 ⟨18096,(-4638),2133,5⟩ keys1 pairs1 price1_0 hk hg (by decide)

def rows2 : List Entry :=
  [
    ⟨1,2,⟨67668,1467246,(-15136),0,0,25647,0,0⟩⟩,
    ⟨2,1,⟨316377,447937,0,0,0,0,0,12199⟩⟩,
    ⟨2,2,⟨149091,661177,0,0,0,8134,0,4403⟩⟩,
    ⟨2,3,⟨608487,349992,(-132798),0,0,27019,0,0⟩⟩,
    ⟨3,1,⟨67963,0,70265,0,0,222,0,3392⟩⟩,
    ⟨3,2,⟨72121,0,46645,0,0,0,0,4990⟩⟩,
    ⟨3,3,⟨91515,0,21095,0,0,1487,2061,4409⟩⟩,
    ⟨3,4,⟨8283,128963,8081,0,0,9503,0,0⟩⟩,
    ⟨4,1,⟨95544,0,55566,0,0,16892,0,0⟩⟩,
    ⟨4,2,⟨6193,0,67670,0,0,10840,0,0⟩⟩,
    ⟨4,3,⟨6052,0,43829,0,0,7892,3968,0⟩⟩,
    ⟨4,4,⟨12758,(-32622),21437,0,0,10798,1515,0⟩⟩,
    ⟨4,5,⟨4,(-163718),17813,0,0,8825,1906,0⟩⟩,
    ⟨5,1,⟨159755,0,38148,0,0,16607,0,0⟩⟩,
    ⟨5,2,⟨94772,0,43224,0,0,12474,0,0⟩⟩,
    ⟨5,3,⟨79003,(-115408),31063,0,0,9821,5801,0⟩⟩,
    ⟨5,4,⟨88216,(-351212),27626,0,19091,4049,19062,0⟩⟩,
    ⟨5,5,⟨175295,(-575566),13348,32847,23720,3141,14129,0⟩⟩,
    ⟨5,6,⟨30540,(-355154),14194,0,120346,11378,0,0⟩⟩,
    ⟨6,1,⟨208685,0,35603,0,0,16526,0,0⟩⟩,
    ⟨6,2,⟨173914,0,21477,0,0,15118,0,0⟩⟩,
    ⟨6,3,⟨174231,(-280272),15209,0,6918,9750,11328,1017⟩⟩,
    ⟨6,4,⟨122506,(-363701),21118,0,0,10751,9841,0⟩⟩,
    ⟨6,5,⟨120241,(-513535),25792,2208,44426,2814,7403,0⟩⟩,
    ⟨7,1,⟨287836,(-92679),19620,0,0,8053,0,0⟩⟩,
    ⟨7,2,⟨278440,(-516320),14272,0,104953,7436,0,9483⟩⟩,
    ⟨7,3,⟨345150,(-552985),(-10103),0,0,6819,0,12170⟩⟩,
    ⟨7,4,⟨203865,(-540107),17520,0,2502,6202,11762,0⟩⟩,
    ⟨8,1,⟨382752,(-554789),6679,0,0,8436,0,0⟩⟩,
    ⟨8,2,⟨298334,(-575347),16966,0,0,9380,0,4646⟩⟩,
    ⟨8,3,⟨282627,(-614469),12625,0,0,8383,0,9988⟩⟩,
    ⟨9,1,⟨380281,(-1278586),24211,0,0,5757,0,0⟩⟩,
    ⟨9,2,⟨346962,(-915358),22386,0,0,6438,0,0⟩⟩,
    ⟨10,1,⟨406688,(-1994174),33858,0,0,10841,0,0⟩⟩]

set_option maxRecDepth 3000 in
lemma keys2 : keys rows2 = legal 1 1 := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs2_0 : startPairs 1 1 46222 4 rows2 = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs2_1 : startPairs 1 1 46222 3 (rows2.drop 4) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs2_2 : startPairs 1 1 46222 3 ((rows2.drop 4).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs2_3 : startPairs 1 1 46222 4 (((rows2.drop 4).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs2_4 : startPairs 1 1 46222 4 ((((rows2.drop 4).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs2_5 : startPairs 1 1 46222 7 (((((rows2.drop 4).drop 3).drop 3).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs2_6 : allPairs 1 1 46222 ((((((rows2.drop 4).drop 3).drop 3).drop 4).drop 4).drop 7) = true := by decide +kernel

lemma pairs2 : allPairs 1 1 46222 rows2 = true :=
  combine_pairs 1 1 46222 rows2 4 pairs2_0 (combine_pairs 1 1 46222 (rows2.drop 4) 3 pairs2_1 (combine_pairs 1 1 46222 ((rows2.drop 4).drop 3) 3 pairs2_2 (combine_pairs 1 1 46222 (((rows2.drop 4).drop 3).drop 3) 4 pairs2_3 (combine_pairs 1 1 46222 ((((rows2.drop 4).drop 3).drop 3).drop 4) 4 pairs2_4 (combine_pairs 1 1 46222 (((((rows2.drop 4).drop 3).drop 3).drop 4).drop 4) 7 pairs2_5 (pairs2_6))))))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
lemma price2_1 : priced 1 1 46222 rows2 ⟨5048416,(-992665),519536,5⟩ = true := by decide +kernel

lemma end2_1 (b : Frame) (hk : b.k = 1) (hg : b.g = 1) : False :=
  exclusion b 1 1 1 46222 rows2 ⟨5048416,(-992665),519536,5⟩ keys2 pairs2 price2_1 hk hg (by decide)

def rows3 : List Entry :=
  [
    ⟨1,2,⟨8,35112,530,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨6797,30633,(-1837),0,0,620,0,0⟩⟩,
    ⟨2,1,⟨9267,0,523,0,0,0,0,417⟩⟩,
    ⟨2,2,⟨9322,370,0,0,0,0,0,441⟩⟩,
    ⟨2,3,⟨8,13055,706,0,0,0,0,0⟩⟩,
    ⟨2,4,⟨4281,10631,(-1033),0,0,310,0,0⟩⟩,
    ⟨3,1,⟨8,0,3018,0,0,80,0,69⟩⟩,
    ⟨3,2,⟨8,0,2041,0,0,0,0,126⟩⟩,
    ⟨3,3,⟨8,0,1548,0,0,0,0,143⟩⟩,
    ⟨3,4,⟨(-633),5259,531,0,0,212,0,0⟩⟩,
    ⟨3,5,⟨1049,(-272),(-248),0,1999,216,0,0⟩⟩,
    ⟨4,1,⟨920,0,2478,0,0,424,0,0⟩⟩,
    ⟨4,2,⟨8,0,1831,0,0,144,0,76⟩⟩,
    ⟨4,3,⟨8,0,1329,0,0,42,0,99⟩⟩,
    ⟨4,4,⟨579,276,486,0,0,215,0,36⟩⟩,
    ⟨4,5,⟨73,(-4038),364,0,313,235,0,0⟩⟩,
    ⟨4,6,⟨134,(-7429),162,0,0,204,0,0⟩⟩,
    ⟨5,1,⟨2815,0,1797,0,0,346,0,0⟩⟩,
    ⟨5,2,⟨601,0,1852,0,0,250,0,14⟩⟩,
    ⟨5,3,⟨8,0,1266,0,0,250,0,0⟩⟩,
    ⟨5,4,⟨1076,(-7482),801,0,915,128,401,0⟩⟩,
    ⟨5,5,⟨1219,(-11871),723,0,0,54,493,0⟩⟩,
    ⟨5,6,⟨8,(-10717),503,0,0,190,0,0⟩⟩,
    ⟨6,1,⟨4189,0,1546,0,0,314,0,0⟩⟩,
    ⟨6,2,⟨2742,0,1156,0,0,327,0,0⟩⟩,
    ⟨6,3,⟨2056,(-2637),755,0,0,340,0,0⟩⟩,
    ⟨6,4,⟨3011,(-11438),514,0,1208,162,367,0⟩⟩,
    ⟨6,5,⟨2173,(-15465),797,299,0,21,206,0⟩⟩,
    ⟨7,1,⟨6438,0,899,0,0,148,0,0⟩⟩,
    ⟨7,2,⟨5309,(-5642),665,0,0,196,0,13⟩⟩,
    ⟨7,3,⟨5144,(-13403),482,0,869,176,409,0⟩⟩,
    ⟨7,4,⟨3270,(-15445),770,0,0,134,295,0⟩⟩,
    ⟨8,1,⟨9997,(-4765),0,0,0,207,0,0⟩⟩,
    ⟨8,2,⟨7329,(-15528),334,0,1293,242,0,245⟩⟩,
    ⟨8,3,⟨6246,(-17530),374,0,792,197,0,233⟩⟩,
    ⟨9,1,⟨11823,(-25243),(-111),0,0,167,0,0⟩⟩,
    ⟨9,2,⟨7865,(-23286),555,0,0,142,47,0⟩⟩,
    ⟨10,1,⟨12756,(-48505),57,0,0,16,0,0⟩⟩]

set_option maxRecDepth 3000 in
lemma keys3 : keys rows3 = legal 1 2 := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs3_0 : startPairs 1 2 1059 4 rows3 = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs3_1 : startPairs 1 2 1059 3 (rows3.drop 4) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs3_2 : startPairs 1 2 1059 3 ((rows3.drop 4).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs3_3 : startPairs 1 2 1059 3 (((rows3.drop 4).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs3_4 : startPairs 1 2 1059 3 ((((rows3.drop 4).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs3_5 : startPairs 1 2 1059 4 (((((rows3.drop 4).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs3_6 : startPairs 1 2 1059 5 ((((((rows3.drop 4).drop 3).drop 3).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs3_7 : allPairs 1 2 1059 (((((((rows3.drop 4).drop 3).drop 3).drop 3).drop 3).drop 4).drop 5) = true := by decide +kernel

lemma pairs3 : allPairs 1 2 1059 rows3 = true :=
  combine_pairs 1 2 1059 rows3 4 pairs3_0 (combine_pairs 1 2 1059 (rows3.drop 4) 3 pairs3_1 (combine_pairs 1 2 1059 ((rows3.drop 4).drop 3) 3 pairs3_2 (combine_pairs 1 2 1059 (((rows3.drop 4).drop 3).drop 3) 3 pairs3_3 (combine_pairs 1 2 1059 ((((rows3.drop 4).drop 3).drop 3).drop 3) 3 pairs3_4 (combine_pairs 1 2 1059 (((((rows3.drop 4).drop 3).drop 3).drop 3).drop 3) 4 pairs3_5 (combine_pairs 1 2 1059 ((((((rows3.drop 4).drop 3).drop 3).drop 3).drop 3).drop 4) 5 pairs3_6 (pairs3_7)))))))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
lemma price3_2 : priced 1 2 1059 rows3 ⟨190967,(-32906),18237,5⟩ = true := by decide +kernel

lemma end3_2 (b : Frame) (hk : b.k = 1) (hg : b.g = 2) : False :=
  exclusion b 1 2 2 1059 rows3 ⟨190967,(-32906),18237,5⟩ keys3 pairs3 price3_2 hk hg (by decide)

def rows4 : List Entry :=
  [
    ⟨1,2,⟨5,2348,39,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨5,2449,26,0,0,0,0,0⟩⟩,
    ⟨1,4,⟨947,1836,(-214),0,0,47,0,0⟩⟩,
    ⟨1,5,⟨2505,714,(-562),0,0,39,0,0⟩⟩,
    ⟨2,1,⟨835,0,103,0,0,0,0,45⟩⟩,
    ⟨2,2,⟨864,0,26,0,0,0,0,50⟩⟩,
    ⟨2,3,⟨5,1078,117,64,0,0,0,0⟩⟩,
    ⟨2,4,⟨5,927,49,25,0,0,0,0⟩⟩,
    ⟨2,5,⟨447,459,(-94),0,0,81,0,0⟩⟩,
    ⟨2,6,⟨1138,(-135),(-255),0,37,19,0,0⟩⟩,
    ⟨3,1,⟨73,0,269,0,0,0,0,16⟩⟩,
    ⟨3,2,⟨150,0,183,0,0,0,0,22⟩⟩,
    ⟨3,3,⟨391,18,59,0,0,0,11,22⟩⟩,
    ⟨3,4,⟨5,855,30,2,0,15,0,0⟩⟩,
    ⟨3,5,⟨29,88,16,0,0,13,0,0⟩⟩,
    ⟨3,6,⟨5,(-469),17,0,16,4,0,0⟩⟩,
    ⟨3,7,⟨5,(-763),19,0,0,0,0,0⟩⟩,
    ⟨4,1,⟨20,0,259,0,0,17,0,6⟩⟩,
    ⟨4,2,⟨58,0,183,0,0,0,0,14⟩⟩,
    ⟨4,3,⟨156,289,76,0,0,0,12,11⟩⟩,
    ⟨4,4,⟨5,360,41,0,0,18,0,0⟩⟩,
    ⟨4,5,⟨96,(-301),9,0,0,17,0,0⟩⟩,
    ⟨4,6,⟨111,(-974),12,0,242,11,0,0⟩⟩,
    ⟨4,7,⟨157,(-1329),20,0,0,0,0,0⟩⟩,
    ⟨5,1,⟨172,0,200,0,0,9,0,6⟩⟩,
    ⟨5,2,⟨153,0,132,0,0,0,0,16⟩⟩,
    ⟨5,3,⟨15,0,106,0,0,10,16,0⟩⟩,
    ⟨5,4,⟨171,(-552),37,0,77,9,30,0⟩⟩,
    ⟨5,5,⟨439,(-1270),(-10),77,23,0,0,0⟩⟩,
    ⟨5,6,⟨134,(-1416),53,0,0,0,0,0⟩⟩,
    ⟨6,1,⟨324,0,148,0,0,0,0,1⟩⟩,
    ⟨6,2,⟨229,0,101,0,0,9,1,0⟩⟩,
    ⟨6,3,⟨173,(-126),49,0,28,25,0,0⟩⟩,
    ⟨6,4,⟨221,(-878),22,0,158,20,6,0⟩⟩,
    ⟨6,5,⟨139,(-1541),66,0,167,1,0,0⟩⟩,
    ⟨7,1,⟨522,0,77,0,0,1,0,0⟩⟩,
    ⟨7,2,⟨504,0,12,0,0,13,0,0⟩⟩,
    ⟨7,3,⟨530,(-1304),(-2),0,126,10,38,0⟩⟩,
    ⟨7,4,⟨326,(-1561),28,2,190,13,0,0⟩⟩,
    ⟨8,1,⟨742,0,0,0,0,8,0,0⟩⟩,
    ⟨8,2,⟨731,(-1378),(-30),0,122,15,0,28⟩⟩,
    ⟨8,3,⟨524,(-1826),3,0,190,15,0,13⟩⟩,
    ⟨9,1,⟨1052,(-1917),(-65),0,129,9,0,0⟩⟩,
    ⟨9,2,⟨930,(-2828),(-55),0,315,5,52,0⟩⟩,
    ⟨10,1,⟨1455,(-3604),(-144),0,55,0,0,0⟩⟩]

set_option maxRecDepth 3000 in
lemma keys4 : keys rows4 = legal 1 4 := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs4_0 : startPairs 1 4 77 3 rows4 = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs4_1 : startPairs 1 4 77 3 (rows4.drop 3) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs4_2 : startPairs 1 4 77 3 ((rows4.drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs4_3 : startPairs 1 4 77 3 (((rows4.drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs4_4 : startPairs 1 4 77 3 ((((rows4.drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs4_5 : startPairs 1 4 77 3 (((((rows4.drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs4_6 : startPairs 1 4 77 3 ((((((rows4.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs4_7 : startPairs 1 4 77 4 (((((((rows4.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs4_8 : startPairs 1 4 77 4 ((((((((rows4.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs4_9 : startPairs 1 4 77 7 (((((((((rows4.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs4_10 : allPairs 1 4 77 ((((((((((rows4.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4).drop 7) = true := by decide +kernel

lemma pairs4 : allPairs 1 4 77 rows4 = true :=
  combine_pairs 1 4 77 rows4 3 pairs4_0 (combine_pairs 1 4 77 (rows4.drop 3) 3 pairs4_1 (combine_pairs 1 4 77 ((rows4.drop 3).drop 3) 3 pairs4_2 (combine_pairs 1 4 77 (((rows4.drop 3).drop 3).drop 3) 3 pairs4_3 (combine_pairs 1 4 77 ((((rows4.drop 3).drop 3).drop 3).drop 3) 3 pairs4_4 (combine_pairs 1 4 77 (((((rows4.drop 3).drop 3).drop 3).drop 3).drop 3) 3 pairs4_5 (combine_pairs 1 4 77 ((((((rows4.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) 3 pairs4_6 (combine_pairs 1 4 77 (((((((rows4.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) 4 pairs4_7 (combine_pairs 1 4 77 ((((((((rows4.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) 4 pairs4_8 (combine_pairs 1 4 77 (((((((((rows4.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) 7 pairs4_9 (pairs4_10))))))))))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
lemma price4_3 : priced 1 3 77 rows4 ⟨23082,(-3432),2114,4⟩ = true := by decide +kernel

lemma end4_3 (b : Frame) (hk : b.k = 1) (hg : b.g = 3) : False :=
  exclusion b 1 3 4 77 rows4 ⟨23082,(-3432),2114,4⟩ keys4 pairs4 price4_3 hk hg (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
lemma price4_4 : priced 1 4 77 rows4 ⟨21506,(-3131),1970,4⟩ = true := by decide +kernel

lemma end4_4 (b : Frame) (hk : b.k = 1) (hg : b.g = 4) : False :=
  exclusion b 1 4 4 77 rows4 ⟨21506,(-3131),1970,4⟩ keys4 pairs4 price4_4 hk hg (by decide)

def rows5 : List Entry :=
  [
    ⟨1,2,⟨9,0,18,2,0,0,0,0⟩⟩,
    ⟨2,1,⟨9,0,14,0,0,0,1,0⟩⟩,
    ⟨2,2,⟨9,0,13,0,0,0,4,0⟩⟩,
    ⟨2,3,⟨9,15,12,0,51,0,5,0⟩⟩,
    ⟨3,1,⟨9,0,13,0,0,0,1,0⟩⟩,
    ⟨3,2,⟨9,0,12,0,0,0,4,0⟩⟩,
    ⟨3,3,⟨9,20,9,0,56,0,4,0⟩⟩,
    ⟨3,4,⟨28,6,(-5),0,123,0,0,0⟩⟩,
    ⟨4,1,⟨9,0,14,0,0,0,0,1⟩⟩,
    ⟨4,2,⟨9,0,14,0,0,0,3,0⟩⟩,
    ⟨4,3,⟨9,60,5,0,0,0,2,0⟩⟩,
    ⟨4,4,⟨398,0,(-97),0,222,0,0,0⟩⟩,
    ⟨4,5,⟨548,(-222),(-110),0,0,0,0,0⟩⟩,
    ⟨5,1,⟨9,0,9,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨9,0,15,0,0,0,3,0⟩⟩,
    ⟨5,3,⟨24,115,(-5),0,0,0,0,0⟩⟩,
    ⟨5,4,⟨177,0,(-42),0,0,0,0,0⟩⟩,
    ⟨5,5,⟨444,(-287),(-84),0,188,0,0,0⟩⟩,
    ⟨5,6,⟨430,(-429),(-57),0,0,0,0,0⟩⟩,
    ⟨6,1,⟨9,0,8,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨9,0,4,0,0,0,0,0⟩⟩,
    ⟨6,3,⟨9,0,2,0,0,0,1,0⟩⟩,
    ⟨6,4,⟨398,0,(-97),0,0,0,0,0⟩⟩,
    ⟨6,5,⟨392,(-274),(-71),0,0,0,0,0⟩⟩,
    ⟨7,1,⟨9,0,6,0,0,0,0,0⟩⟩,
    ⟨7,2,⟨9,0,1,0,0,0,0,0⟩⟩,
    ⟨7,3,⟨9,0,0,0,0,0,0,0⟩⟩,
    ⟨7,4,⟨37,(-95),(-7),0,89,0,0,0⟩⟩,
    ⟨8,1,⟨9,0,3,0,0,0,0,0⟩⟩,
    ⟨8,2,⟨9,0,0,0,0,0,0,0⟩⟩,
    ⟨8,3,⟨13,(-9),(-1),0,0,0,0,0⟩⟩,
    ⟨9,1,⟨9,0,3,0,0,0,0,0⟩⟩,
    ⟨9,2,⟨9,0,0,0,0,0,0,0⟩⟩,
    ⟨10,1,⟨9,0,3,0,0,0,0,0⟩⟩]

set_option maxRecDepth 3000 in
lemma keys5 : keys rows5 = legal 2 1 := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs5_0 : startPairs 2 1 0 4 rows5 = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs5_1 : startPairs 2 1 0 3 (rows5.drop 4) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs5_2 : startPairs 2 1 0 3 ((rows5.drop 4).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs5_3 : startPairs 2 1 0 4 (((rows5.drop 4).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs5_4 : startPairs 2 1 0 4 ((((rows5.drop 4).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs5_5 : startPairs 2 1 0 7 (((((rows5.drop 4).drop 3).drop 3).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
lemma pairs5_6 : allPairs 2 1 0 ((((((rows5.drop 4).drop 3).drop 3).drop 4).drop 4).drop 7) = true := by decide +kernel

lemma pairs5 : allPairs 2 1 0 rows5 = true :=
  combine_pairs 2 1 0 rows5 4 pairs5_0 (combine_pairs 2 1 0 (rows5.drop 4) 3 pairs5_1 (combine_pairs 2 1 0 ((rows5.drop 4).drop 3) 3 pairs5_2 (combine_pairs 2 1 0 (((rows5.drop 4).drop 3).drop 3) 4 pairs5_3 (combine_pairs 2 1 0 ((((rows5.drop 4).drop 3).drop 3).drop 4) 4 pairs5_4 (combine_pairs 2 1 0 (((((rows5.drop 4).drop 3).drop 3).drop 4).drop 4) 7 pairs5_5 (pairs5_6))))))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
lemma price5_1 : priced 2 1 0 rows5 ⟨2049,(-370),111,4⟩ = true := by decide +kernel

lemma end5_1 (b : Frame) (hk : b.k = 2) (hg : b.g = 1) : False :=
  exclusion b 2 1 1 0 rows5 ⟨2049,(-370),111,4⟩ keys5 pairs5 price5_1 hk hg (by decide)

lemma clash (b : Frame) : False := by
  rcases tiny b with ⟨hk,stop⟩ | ⟨hk,stop⟩ | ⟨hk,stop⟩
  · rcases show b.g = 0 ∨ b.g = 1 ∨ b.g = 2 ∨ b.g = 3 ∨ b.g = 4 by omega with hg | hg | hg | hg | hg
    · exact end0_0 b hk hg
    · exact end0_1 b hk hg
    · exact end0_2 b hk hg
    · exact end0_3 b hk hg
    · exact end0_4 b hk hg
  · rcases show b.g = 0 ∨ b.g = 1 ∨ b.g = 2 ∨ b.g = 3 ∨ b.g = 4 by omega with hg | hg | hg | hg | hg
    · exact end1_0 b hk hg
    · exact end2_1 b hk hg
    · exact end3_2 b hk hg
    · exact end4_3 b hk hg
    · exact end4_4 b hk hg
  · rcases show b.g = 0 ∨ b.g = 1 by omega with hg | hg
    · exact no_twins_at_twenty b hk hg
    · exact end5_1 b hk hg

end ElevenRows

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1.H1 :=
  ElevenRows.reduce_to_frame ElevenRows.clash
