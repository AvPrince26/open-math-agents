import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378348
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378724
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379742
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379720

/- Choose a degree-nine center by neighborhood weight, then break
   ties using the degree deficit seen by other maximum-degree vertices.
   The distribution of this deficit constrains intersections of rows.
   With at most two other nines the remaining alternatives reduce to
   27 finite inequalities. Each is verified by integer arithmetic. -/
open Finset
namespace Rows
open SimpleGraph
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1

/- A is the neighborhood of a center. C consists of the remaining vertices
   other than the center. For x in C, S x is its support in A and D x its
   neighborhood in C. The parameter k counts the omitted center. -/
abbrev Points := Finset (Fin 25)
def minor (d s : ℕ) := d - 2*s
def star (d s : ℕ) := d + 2 - 2*s

structure Frame where
  A : Points
  C : Points
  S : Fin 25 → Points
  D : Fin 25 → Points
  d : Fin 25 → ℕ
  a : ℕ
  k : ℕ
  m : ℕ
  q : ℕ
  side : 8 ≤ a ∧ a ≤ 9 ∧ k = 1
  na : A.card = a
  nc : C.card + a + k = 25
  lo : 97 ≤ m
  hi : m ≤ 99
  qlo : 26 ≤ q
  qhi : q ≤ 75
  limit : ∀ x, d x ≤ 9
  positive : ∀ x, 3 ≤ d x
  defA : (∑ p ∈ A, d p) + q = m
  defC : (∑ x ∈ C, d x) + k*a = m + q
  rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧
    (S x).card + (D x).card = d x ∧ 1 ≤ (S x).card ∧
    ((D x).card = 0 → (S x).card = a)
  cols : ∀ p ∈ A, (C.filter fun x => p ∈ S x).card + k = d p ∧ d p + a ≤ 19
  inner : ∀ x ∈ C, x ∉ D x ∧ (D x).card + a ≤ 19
  edge : ∀ x ∈ C, ∀ y ∈ D x, x ∈ D y ∧
    Disjoint (S x) (S y) ∧ Disjoint (D x) (D y)
  budget : ∀ U T : Points, U ⊆ A → T ⊆ C →
    (∑ x ∈ T, (d x + 2 * (S x ∩ U).card)) + k * (2*U.card - a) ≤
      q - 26 + (∑ p ∈ U, d p) +
        (∑ x ∈ T, (2 * (S x).card + (D x ∩ T).card))

abbrev Frame.g (b : Frame) := b.q - 26
abbrev Frame.t (b : Frame) (x : Fin 25) := (b.D x).card
abbrev Frame.s (b : Frame) (x : Fin 25) := (b.S x).card
abbrev Frame.col (b : Frame) (a : Fin 25) := b.C.filter (fun x => a ∈ b.S x)
abbrev Frame.p (b : Frame) (x : Fin 25) := minor (b.d x) (b.s x)
abbrev Frame.f (b : Frame) (x : Fin 25) := star (b.d x) (b.s x)
abbrev Frame.i (b : Frame) (U : Points) (x : Fin 25) := (b.S x ∩ U).card
abbrev Frame.over (b : Frame) (x y) := b.i (b.S x) y
abbrev Frame.center (b : Frame) (u : ℕ) := b.k * (2*u - b.a)

lemma side_le (b : Frame) : b.a ≤ 11 := by
  have := b.side
  omega

structure Layout (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] where
  A : Points
  O : Points
  ai : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y
  center : ∀ v ∈ O, G.neighborFinset v = A
  hits : ∀ x ∈ Aᶜ \ O, 1 ≤ (G.neighborFinset x ∩ A).card

abbrev Layout.C {G : SimpleGraph (Fin 25)} [DecidableRel G.Adj] (L : Layout G) : Points := L.Aᶜ \ L.O

lemma layout_geom (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (L : Layout G) :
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

lemma layout_budget (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (L : Layout G)
    (bad : ∀ S : Points, (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (q : ℕ) (wt : (∑ a ∈ L.A, G.degree a) + q = G.edgeFinset.card)
    (U T : Points) (ua : U ⊆ L.A) (tc : T ⊆ L.C) :
    (∑ x ∈ T, (G.degree x + 2 * ((G.neighborFinset x ∩ L.A) ∩ U).card)) +
        L.O.card * (2*U.card - L.A.card) ≤
      q - 26 + (∑ a ∈ U, G.degree a) +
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

set_option maxHeartbeats 550000 in
lemma realize (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (lo : 97 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 99)
    (pos : ∀ x, 3 ≤ G.degree x)
    (bad : ∀ S : Points, (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (L : Layout G) (a k : ℕ) (na : L.A.card = a) (nk : L.O.card = k)
    (deg : ∀ x, G.degree x ≤ 9)
    (q : ℕ) (weight : (∑ z ∈ L.A, G.degree z) + q = G.edgeFinset.card)
    (side : 8 ≤ a ∧ a ≤ 9 ∧ k = 1) :
    ∃ b : Frame, b.A = L.A ∧ b.C = L.C ∧ b.d = (fun x => G.degree x) ∧
      b.a = a ∧ b.m = G.edgeFinset.card ∧ b.q = q ∧
      b.S = (fun x => G.neighborFinset x ∩ L.A) ∧
      b.D = (fun x => G.neighborFinset x ∩ L.C) := by
  obtain ⟨ao,ac,oc,_oi,no,rest⟩ := layout_geom G L
  let A := L.A
  let C := L.C
  let S (x : Fin 25) := G.neighborFinset x ∩ A
  let D (x : Fin 25) := G.neighborFinset x ∩ C
  have ai : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := L.ai
  have out (x) (hx : x ∈ C) : x ∉ A := disjoint_left.mp ac.symm hx
  have maxd (x) : G.degree x ≤ 11 := (deg x).trans (by omega)
  have wt := independent_cap G bad L.A L.ai
  have lower : (∑ _p ∈ L.A, 3) ≤ ∑ p ∈ L.A, G.degree p := sum_le_sum fun p _ => pos p
  rw [sum_const, smul_eq_mul, na] at lower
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
    qhi := by omega
    limit := deg
    positive := pos
    defA := weight
    defC := ?_
    rows := ?_
    cols := ?_
    inner := ?_
    edge := ?_
    budget := by rw [← nk,← na]; exact layout_budget G L bad q weight
  },rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · dsimp only [C,Layout.C]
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
    · intro empty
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
      exact (congrArg Finset.card (inter_eq_right.mpr allA)).trans na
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
    have dis : Disjoint (G.neighborFinset p) L.A := disjoint_left.mpr fun x hx =>
      mem_compl.mp (all_outside G L.A L.ai p hp hx)
    have n := two_sides G maxd bad _ _ dis (independent_neighbors G tf p) L.ai
    rw [card_neighborFinset_eq_degree,na] at n
    refine ⟨?_,n⟩
    rw [eq,← nk,card_sdiff_of_subset inc,Nat.sub_add_cancel (card_le_card inc),
      card_neighborFinset_eq_degree]
  · intro x hx
    refine ⟨fun h => G.notMem_neighborFinset_self x (mem_inter.mp h).1, ?_⟩
    have dis : Disjoint (D x) L.A :=
      disjoint_left.mpr fun y hyd => out y (mem_inter.mp hyd).2
    have h := two_sides G maxd bad _ _ dis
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

def centered (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) (v : Fin 25) : Layout G where
  A := G.neighborFinset v
  O := {v}
  ai := independent_neighbors G tf v
  center := by intro w hw; rw [mem_singleton.mp hw]
  hits := by
    intro x hx
    have ne : x ≠ v := fun e => (mem_sdiff.mp hx).2 (mem_singleton.mpr e)
    have miss : ¬ G.Adj x v := fun e =>
      mem_compl.mp (mem_sdiff.mp hx).1 ((G.mem_neighborFinset v x).mpr e.symm)
    obtain ⟨y,hxy,hvy⟩ := sat x v ne miss
    exact card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy,
      (G.mem_neighborFinset v y).mpr hvy⟩⟩

lemma peel (C : Finset (Fin 25)) (D : Fin 25 → Finset (Fin 25))
    (p : Fin 25 → ℕ) (g : ℕ)
    (sym : ∀ x ∈ C, ∀ y ∈ C, y ∈ D x ↔ x ∈ D y)
    (loop : ∀ x ∈ C, x ∉ D x)
    (tri : ∀ x ∈ C, ∀ y ∈ C, y ∈ D x → Disjoint (D x) (D y))
    (cut : ∀ T : Finset (Fin 25), T ⊆ C →
      (∑ x ∈ T, p x) ≤ g + ∑ x ∈ T, (D x ∩ T).card)
    (z : Fin 25) (hz : z ∈ C) :
    p z ≤ g ∧ (∑ y ∈ D z ∩ C, p y) ≤ g ∧
      ∀ T : Finset (Fin 25), T ⊆ C.erase z →
        (∑ x ∈ T, (p x - if x ∈ D z then 2 else 0)) ≤
          g - p z + ∑ x ∈ T, (D x ∩ T).card := by
  have one : p z ≤ g := by
    have empty : D z ∩ {z} = ∅ :=
      disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr (loop z hz))
    simpa only [sum_singleton, empty, card_empty, Nat.add_zero] using
      cut {z} (singleton_subset_iff.mpr hz)
  refine ⟨one, ?_, ?_⟩
  · have zero : (∑ y ∈ D z ∩ C, (D y ∩ (D z ∩ C)).card) = 0 := by
      refine sum_eq_zero fun y hy => ?_
      obtain ⟨hyz, hyC⟩ := mem_inter.mp hy
      have empty : D y ∩ (D z ∩ C) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        obtain ⟨hxy, hxz⟩ := mem_inter.mp hx
        exact disjoint_left.mp (tri z hz y hyC hyz) (mem_inter.mp hxz).1 hxy
      rw [empty, card_empty]
    simpa only [zero, Nat.add_zero] using cut (D z ∩ C) inter_subset_right
  · intro T ht
    let c (x : Fin 25) : ℕ := if x ∈ D z then 2 else 0
    let U := T.filter fun x => c x ≤ p x
    have ut : U ⊆ T := filter_subset _ _
    have uc : U ⊆ C := fun _ hx => (mem_erase.mp (ht (ut hx))).2
    have nz : z ∉ U := fun h => (mem_erase.mp (ht (ut h))).1 rfl
    have keep : (∑ x ∈ U, (p x - c x)) = ∑ x ∈ T, (p x - c x) := by
      refine sum_subset ut fun x hx hn => Nat.sub_eq_zero_of_le ?_
      exact le_of_not_ge (fun h => hn (mem_filter.mpr ⟨hx, h⟩))
    have split : (∑ x ∈ U, (p x - c x)) + (∑ x ∈ U, c x) = ∑ x ∈ U, p x := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2
    have edges : (D z ∩ U).card + (∑ x ∈ U, (D x ∩ insert z U).card) =
        (∑ x ∈ U, c x) + ∑ x ∈ U, (D x ∩ U).card := by
      rw [inter_comm (D z) U, ← filter_mem_eq_inter (s := U) (t := D z),
        card_filter, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      by_cases h : x ∈ D z
      · have hxz : z ∈ D x := (sym z hz x (uc hx)).mp h
        have out : z ∉ D x ∩ U := fun k => nz (mem_inter.mp k).2
        rw [inter_insert_of_mem hxz, card_insert_of_notMem out]
        simp only [c, if_pos h]
        omega
      · have hxz : z ∉ D x := fun k => h ((sym z hz x (uc hx)).mpr k)
        rw [inter_insert_of_notMem hxz]
        simp only [c, if_neg h]
    have mono : (∑ x ∈ U, (D x ∩ U).card) ≤ ∑ x ∈ T, (D x ∩ T).card := by
      calc
        _ ≤ ∑ x ∈ U, (D x ∩ T).card := by
          refine sum_le_sum fun x _ => card_le_card ?_
          exact fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1, ut (mem_inter.mp h).2⟩
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg ut fun _ _ _ => Nat.zero_le _
    have h := cut (insert z U) (insert_subset_iff.mpr ⟨hz, uc⟩)
    rw [sum_insert nz, sum_insert nz, inter_insert_of_notMem (loop z hz), edges] at h
    change (∑ x ∈ T, (p x - c x)) ≤ g - p z + ∑ x ∈ T, (D x ∩ T).card
    rw [← keep]
    omega

lemma edges_mono (D : Fin 25 → Points) (U T : Points) (ut : U ⊆ T) :
    (∑ x ∈ U, (D x ∩ U).card) ≤ ∑ x ∈ T, (D x ∩ T).card := by
  calc
    _ ≤ ∑ x ∈ U, (D x ∩ T).card := by
      refine sum_le_sum fun x _ => card_le_card ?_
      exact fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1, ut (mem_inter.mp h).2⟩
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ut fun _ _ _ => Nat.zero_le _

lemma take_full (b : Frame) (U T : Points) (ua : U ⊆ b.A) (tc : T ⊆ b.C) :
    (∑ x ∈ T, (b.d x + 2 * (b.S x ∩ U).card - 2 * b.s x)) + b.center U.card ≤
      b.g + (∑ a ∈ U, b.d a) + ∑ x ∈ T, (b.D x ∩ T).card := by
  let f (x : Fin 25) := b.d x + 2 * (b.S x ∩ U).card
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

lemma star_bound (b : Frame) (a : Fin 25) (ha : a ∈ b.A) :
    (∑ x ∈ b.col a, b.f x) ≤ b.g + b.d a := by
  have h := take_bound b {a} (b.col a) (singleton_subset_iff.mpr ha) (filter_subset _ _)
  have ind : ∀ x ∈ b.col a, ∀ y ∈ b.col a, y ∉ b.D x := by
    intro x hx y hy adj
    exact disjoint_left.mp (b.edge x (mem_filter.mp hx).1 y adj).2.1
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rw [no_internal b _ ind, add_zero, sum_singleton] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun x hx => ?_
  have eq : b.S x ∩ {a} = {a} := inter_eq_right.mpr
    (singleton_subset_iff.mpr (mem_filter.mp hx).2)
  rw [eq, card_singleton]
  rfl

lemma low_budget (b : Frame) (T : Points) (tc : T ⊆ b.C) :
    (∑ x ∈ T, b.p x) ≤ b.g + ∑ x ∈ T, (b.D x ∩ T).card := by
  simpa only [inter_empty, card_empty, mul_zero, sum_empty, add_zero, Frame.p, minor] using
    take_bound b ∅ T (empty_subset _) tc

lemma nbhd_gain (b : Frame) (x : Fin 25) (hx : x ∈ b.C) :
    (∑ y ∈ b.D x, b.p y) ≤ b.g := by
  have h := low_budget b (b.D x) (b.rows x hx).2.1
  have ind : ∀ y ∈ b.D x, ∀ z ∈ b.D x, z ∉ b.D y :=
    fun y hy _ hz => disjoint_left.mp (b.edge x hx y hy).2.2 hz
  rw [no_internal b _ ind, add_zero] at h
  exact h

lemma mix_cols (b : Frame) (K : Points) (f : Fin 25 → ℕ) :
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

lemma t_link (b : Frame) (x) (hx : x ∈ b.C) (a) (ha : a ∈ b.S x) :
    b.t x + b.d a + b.a ≤ 25 := by
  have dis : Disjoint (b.D x) (b.col a) := disjoint_left.mpr fun y hy h =>
    disjoint_left.mp (b.edge x hx y hy).2.1 ha (mem_filter.mp h).2
  have lim : (b.D x ∪ b.col a).card ≤ b.C.card :=
    card_le_card (union_subset (b.rows x hx).2.1 (filter_subset _ _))
  rw [card_union_of_disjoint dis] at lim
  have nc := b.nc
  have col : (b.col a).card + b.k = b.d a := (b.cols a ((b.rows x hx).1 ha)).1
  dsimp only [Frame.t]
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

abbrev chosen (U X : Points) (a : Fin 25) :=
  U.card < 2*(X ∩ U).card ∨ (U.card = 2*(X ∩ U).card ∧ a ∈ X)

lemma major_ind (b : Frame) (U : Points) (a : Fin 25) :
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

lemma majority_bound (b : Frame) (U : Points) (ua : U ⊆ b.A) (un : 0 < U.card) :
    (∑ x ∈ b.C, majority U.card (b.i U x) (b.d x) (b.s x)) ≤
      2 * (b.g + b.k*U.card + ∑ x ∈ b.C, b.i U x) := by
  rw [add_assoc b.g,add_comm (b.k*U.card),column_total b U ua]
  exact le_trans (Nat.le_add_right _ _) (full_majority b U ua un)

/- Coefficients for the sums over j-point subsets of a k-point set.
   For j=2 count both ways of breaking ties. -/
def aOne (j k i : ℕ) :=
  if j = 1 then i else if j = 2 then i*(k-i) else 0
def aTwo (j k i : ℕ) :=
  if j = 1 then 0 else if j = 2 then i*(i-1) else i.choose 2 * (k-i)
def aThree (j _k i : ℕ) :=
  if j = 3 then i.choose 3 else 0
def aCost (j k i : ℕ) :=
  if j = 1 then i else if j = 2 then 2*(k-1)*i else (k-1).choose 2 * i
def aCount (j k : ℕ) :=
  if j = 1 then k else if j = 2 then k*(k-1) else k.choose 3
def subtotal (j k i d s : ℕ) :=
  aOne j k i * (d+2-2*s) + aTwo j k i * (d+4-2*s) + aThree j k i * (d+6-2*s)

def doubleAt (j : ℕ) := if j = 2 then 1 else 2

lemma first_column (j i d s : ℕ) (hj : 1 ≤ j ∧ j ≤ 3) (ij : i ≤ j) :
    doubleAt j * subtotal j j i d s = majority j i d s ∧
    doubleAt j * aCost j j i = 2*i ∧ doubleAt j * aCount j j = 2 := by
  have hj' : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with rfl | rfl | rfl
  · have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;>
      simp [doubleAt, subtotal, aOne, aTwo, aThree, aCost, aCount, majority]
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;>
      simp [doubleAt, subtotal, aOne, aTwo, aThree, aCost, aCount, majority]
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp [doubleAt, subtotal, aOne, aTwo, aThree, aCost, aCount, majority, Nat.choose]

set_option maxHeartbeats 3200000 in
lemma drop_coeff (j k i : ℕ) (hj : 1 ≤ j ∧ j ≤ 3) (hk : j < k ∧ k ≤ 11) (hi : i ≤ k) :
    let E := fun f : ℕ → ℕ → ℕ → ℕ =>
      i*f j (k-1) (i-1) + (k-i)*f j (k-1) i = (k-j)*f j k i
    E aOne ∧ E aTwo ∧ E aThree ∧ E aCost ∧ k*aCount j (k-1) = (k-j)*aCount j k := by
  have h : ∀ J : Fin 4, ∀ K I : Fin 12, let j := J.val; let k := K.val; let i := I.val
      1 ≤ j ∧ j ≤ 3 → j < k ∧ k ≤ 11 → i ≤ k →
      let E := fun f : ℕ → ℕ → ℕ → ℕ =>
        i*f j (k-1) (i-1) + (k-i)*f j (k-1) i = (k-j)*f j k i
      E aOne ∧ E aTwo ∧ E aThree ∧ E aCost ∧ k*aCount j (k-1) = (k-j)*aCount j k := by decide
  exact h ⟨j, by omega⟩ ⟨k, by omega⟩ ⟨i, by omega⟩ hj hk hi

lemma drop_subtotal (j k i d s : ℕ) (hj : 1 ≤ j ∧ j ≤ 3)
    (hk : j < k ∧ k ≤ 11) (hi : i ≤ k) :
    i * subtotal j (k-1) (i-1) d s + (k-i) * subtotal j (k-1) i d s =
      (k-j) * subtotal j k i d s := by
  obtain ⟨one,two,three,_⟩ := drop_coeff j k i hj hk hi
  unfold subtotal
  simp only [mul_add, ← mul_assoc]
  rw [← one, ← two, ← three]
  simp only [add_mul]
  ac_rfl

lemma erase_sum (K X : Points) (f : ℕ → ℕ) :
    (∑ a ∈ K, f (X ∩ K.erase a).card) =
      (X ∩ K).card * f ((X ∩ K).card-1) +
        (K.card - (X ∩ K).card) * f (X ∩ K).card := by
  rw [← integrate K X]
  refine sum_congr rfl fun a ha => ?_
  have eq : X ∩ K.erase a = (X ∩ K).erase a := by
    ext z
    simp only [mem_erase, mem_inter]
    tauto
  rw [eq]
  by_cases ax : a ∈ X
  · rw [if_pos ax, card_erase_of_mem (mem_inter.mpr ⟨ax,ha⟩)]
  · rw [if_neg ax, erase_eq_of_notMem (fun h => ax (mem_inter.mp h).1)]

lemma bundle_bound (b : Frame) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ 3) (K : Points) (ka : K ⊆ b.A) :
    (∑ x ∈ b.C, subtotal j K.card (b.i K x) (b.d x) (b.s x)) ≤
      aCount j K.card * (b.g+b.k*j) + ∑ x ∈ b.C, aCost j K.card (b.i K x) := by
  suffices h : ∀ k : ℕ, ∀ U : Points, U ⊆ b.A → U.card = k →
      (∑ x ∈ b.C, subtotal j k (b.i U x) (b.d x) (b.s x)) ≤
      aCount j k * (b.g+b.k*j) + ∑ x ∈ b.C, aCost j k (b.i U x) from h _ K ka rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U ua nu
    have lim : k ≤ 11 := by
      rw [← nu]
      exact (card_le_card ua).trans (b.na.trans_le (side_le b))
    have ix (x : Fin 25) : b.i U x ≤ k := by
      rw [← nu]
      exact card_le_card inter_subset_right
    rcases lt_trichotomy k j with small | same | big
    · have h : ∀ J : Fin 4, ∀ K I : Fin 3, let j := J.val; let k := K.val; let i := I.val
          i ≤ k → k < j → aOne j k i = 0 ∧ aTwo j k i = 0 ∧ aThree j k i = 0 := by decide
      have zero : (∑ x ∈ b.C, subtotal j k (b.i U x) (b.d x) (b.s x)) = 0 := by
        refine sum_eq_zero fun x _ => ?_
        have i := ix x
        obtain ⟨h₁,h₂,h₃⟩ := h ⟨j,by omega⟩ ⟨k,by omega⟩ ⟨b.i U x, by omega⟩ i small
        simp only [subtotal,h₁,h₂,h₃,zero_mul,add_zero]
      rw [zero]
      exact Nat.zero_le _
    · rw [same] at nu ix ⊢
      have pos : 0 < doubleAt j := by unfold doubleAt; split <;> decide
      apply Nat.le_of_mul_le_mul_left _ pos
      have ac := (first_column j 0 0 0 hj (Nat.zero_le _)).2.2
      rw [mul_add, ← mul_assoc, ac, mul_sum, mul_sum]
      have h := majority_bound b U ua (by omega)
      rw [nu, mul_add 2, mul_sum] at h
      refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
      · exact sum_congr rfl fun x _ => (first_column j _ _ _ hj (ix x)).1
      · exact congrArg (_ + ·) (sum_congr rfl fun x _ =>
          (first_column j (b.i U x) 0 0 hj (ix x)).2.1.symm)
    · have h : (∑ a ∈ U, ∑ x ∈ b.C, subtotal j (k-1) (b.i (U.erase a) x) (b.d x) (b.s x)) ≤
          ∑ a ∈ U, (aCount j (k-1) * (b.g+b.k*j) +
            ∑ x ∈ b.C, aCost j (k-1) (b.i (U.erase a) x)) := by
        refine sum_le_sum fun a ha => ih (k-1) (by omega) _ ((erase_subset _ _).trans ua) ?_
        rw [card_erase_of_mem ha, nu]
      rw [sum_comm, sum_add_distrib, sum_const, smul_eq_mul, nu] at h
      conv_rhs at h => rhs; rw [sum_comm]
      apply Nat.le_of_mul_le_mul_left _ (show 0 < k-j by omega)
      rw [mul_add, mul_sum, mul_sum]
      refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
      · refine sum_congr rfl fun x _ => ?_
        rw [← drop_subtotal j k _ _ _ hj ⟨big,lim⟩ (ix x)]
        have eq := erase_sum U (b.S x) (fun i => subtotal j (k-1) i (b.d x) (b.s x))
        rw [nu] at eq
        exact eq.symm
      · refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun x _ => ?_)
        · rw [← mul_assoc, ← mul_assoc, (drop_coeff j k 0 hj ⟨big,lim⟩ (Nat.zero_le _)).2.2.2.2]
        · rw [← (drop_coeff j k (b.i U x) hj ⟨big,lim⟩ (ix x)).2.2.2.1]
          have eq := erase_sum U (b.S x) (aCost j (k-1))
          rw [nu] at eq
          exact eq

/- If x is profitable and a is outside its support, adjoining x
   first reduces the profit of its neighbors in the column of a. -/
def outsideGain (s t d z : ℕ) (e : Bool) :=
  if s < t ∧ e then minor d z else star d z

lemma star_ind (b : Frame) (a) :
    ∀ x ∈ b.col a, ∀ y ∈ b.col a, y ∉ b.D x := by
  intro x hx y hy adj
  exact disjoint_left.mp (b.edge x (mem_filter.mp hx).1 y adj).2.1
    (mem_filter.mp hx).2 (mem_filter.mp hy).2

lemma beside (b : Frame) (x) (hx : x ∈ b.C) (a) (ha : a ∈ b.A \ b.S x) :
    (∑ y ∈ b.col a, outsideGain (b.s x) (b.t x) (b.d y) (b.s y)
      (decide (y ∈ b.D x))) + b.p x ≤ b.g + b.d a := by
  obtain ⟨aa,ax⟩ := mem_sdiff.mp ha
  have st : b.s x + b.t x = b.d x := (b.rows x hx).2.2.1
  by_cases pos : b.s x < b.t x
  · let loss (y) : ℕ := if y ∈ b.D x then 2 else 0
    let V := (b.col a).filter (fun y => loss y ≤ b.f y)
    have sub : V ⊆ b.col a := filter_subset _ _
    have vc : V ⊆ b.C := sub.trans (filter_subset _ _)
    have xv : x ∉ V := fun h => ax (mem_filter.mp (sub h)).2
    have net : (∑ y ∈ b.col a, outsideGain (b.s x) (b.t x) (b.d y) (b.s y)
        (decide (y ∈ b.D x))) + (∑ y ∈ V, loss y) = ∑ y ∈ V, b.f y := by
      have drop : (∑ y ∈ V, (b.f y - loss y)) = ∑ y ∈ b.col a,
          outsideGain (b.s x) (b.t x) (b.d y) (b.s y) (decide (y ∈ b.D x)) := by
        have h : (∑ y ∈ V, (b.f y - loss y)) = ∑ y ∈ b.col a, (b.f y - loss y) := by
          refine sum_subset sub fun y hy hn => Nat.sub_eq_zero_of_le ?_
          exact le_of_not_ge (fun e => hn (mem_filter.mpr ⟨hy,e⟩))
        rw [h]
        refine sum_congr rfl fun y _ => ?_
        by_cases e : y ∈ b.D x <;> simp [outsideGain,loss,pos,e,Frame.f,minor,star]
        omega
      rw [← drop,← sum_add_distrib]
      exact sum_congr rfl fun y hy => Nat.sub_add_cancel (mem_filter.mp hy).2
    have edges : (∑ y ∈ insert x V, (b.D y ∩ insert x V).card) = ∑ y ∈ V, loss y := by
      rw [sum_insert xv,inter_insert_of_notMem (b.inner x hx).1,inter_comm (b.D x) V,
        ← filter_mem_eq_inter (s := V) (t := b.D x),card_filter,← sum_add_distrib]
      refine sum_congr rfl fun y hy => ?_
      have empty : b.D y ∩ V = ∅ := disjoint_iff_inter_eq_empty.mp
        (disjoint_left.mpr fun z hz hv => star_ind b a y (sub hy) z (sub hv) hz)
      by_cases e : y ∈ b.D x
      · rw [inter_insert_of_mem (b.edge x hx y e).1,empty]
        simp [loss,e]
      · have rev : x ∉ b.D y := fun k => e (b.edge y (vc hy) x k).1
        rw [inter_insert_of_notMem rev,empty]
        simp [loss,e]
    have cost : (∑ y ∈ insert x V, (b.d y + 2 * (b.S y ∩ {a}).card - 2*b.s y)) =
        b.p x + ∑ y ∈ V, b.f y := by
      have empty : b.S x ∩ {a} = ∅ := disjoint_iff_inter_eq_empty.mp
        (disjoint_singleton_right.mpr ax)
      rw [sum_insert xv,empty,card_empty,mul_zero,add_zero]
      refine congrArg (_ + ·) (sum_congr rfl fun y hy => ?_)
      have full : b.S y ∩ {a} = {a} := inter_eq_right.mpr
        (singleton_subset_iff.mpr (mem_filter.mp (sub hy)).2)
      rw [full,card_singleton]
      rfl
    have h := take_bound b {a} (insert x V) (singleton_subset_iff.mpr aa)
      (insert_subset_iff.mpr ⟨hx,vc⟩)
    rw [edges,cost,sum_singleton] at h
    omega
  · have zero : b.p x = 0 := by unfold Frame.p minor; omega
    simpa only [zero,add_zero,outsideGain,pos,false_and,if_false,Frame.f] using star_bound b a aa

lemma outside_row (b : Frame) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, (b.s y-b.over x y) *
      outsideGain (b.s x) (b.t x) (b.d y) (b.s y) (decide (y ∈ b.D x))) +
      (b.a-b.s x) * b.p x + (∑ a ∈ b.S x, b.d a) + b.q ≤
      (b.a-b.s x) * b.g + b.m := by
  let f (y) := outsideGain (b.s x) (b.t x) (b.d y) (b.s y) (decide (y ∈ b.D x))
  have sub := (b.rows x hx).1
  have h := sum_le_sum (beside b x hx)
  rw [sum_add_distrib,sum_add_distrib,mix_cols,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,card_sdiff_of_subset sub,b.na] at h
  have cost : (∑ y ∈ b.C, (b.S y ∩ (b.A \ b.S x)).card * f y) =
      ∑ y ∈ b.C.erase x, (b.s y-b.over x y)*f y := by
    rw [← sum_erase_add _ _ hx]
    have empty : b.S x ∩ (b.A \ b.S x) = ∅ := by ext; simp
    rw [empty,card_empty,zero_mul,add_zero]
    refine sum_congr rfl fun y hy => ?_
    have sy := (b.rows y (mem_erase.mp hy).2).1
    have eq : b.S y ∩ (b.A \ b.S x) = b.S y \ b.S x := by
      ext z
      simp only [mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sy h.1,h.2⟩⟩
    rw [eq]
    refine congrArg (· * f y) ?_
    have := card_sdiff_add_card_inter (b.S y) (b.S x)
    dsimp only [Frame.s,Frame.over,Frame.i]
    omega
  have d := b.defA
  rw [← sum_sdiff sub] at d
  change (∑ y ∈ b.C, (b.S y ∩ (b.A \ b.S x)).card * f y) +
    (b.a-b.s x) * b.p x ≤ (b.a-b.s x) * b.g + ∑ a ∈ b.A \ b.S x, b.d a at h
  rw [cost] at h
  dsimp only [f] at h
  omega

def coef (j k : ℕ) := if j = 1 then 1 else if j = 2 then 2*(k-1) else (k-1).choose 2

lemma count_coef (j k : ℕ) (hj : 1 ≤ j ∧ j ≤ 3) (hk : k ≤ 11) :
    aCount j k * j = coef j k * k ∧ ∀ i : ℕ, aCost j k i = coef j k * i := by
  constructor
  · have h : ∀ J : Fin 4, ∀ K : Fin 12, 1 ≤ J.val →
        aCount J.val K.val * J.val = coef J.val K.val * K.val := by decide
    exact h ⟨j,by omega⟩ ⟨k,by omega⟩ hj.1
  · intro i
    unfold aCost coef
    split_ifs <;> simp only [one_mul]

lemma bundle_at (b : Frame) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ 3) (K : Points) (sub : K ⊆ b.A) :
    (∑ y ∈ b.C, subtotal j K.card (b.i K y) (b.d y) (b.s y)) ≤
      aCount j K.card * b.g + coef j K.card * (∑ a ∈ K, b.d a) := by
  have hk : K.card ≤ 11 := (card_le_card sub).trans (b.na.trans_le (side_le b))
  obtain ⟨ck,cost⟩ := count_coef j K.card hj hk
  have h := bundle_bound b j hj K sub
  have iden := column_total b K sub
  simp_rw [cost] at h
  have prod : aCount j K.card * (b.k*j) = coef j K.card * (b.k*K.card) := by
    rw [mul_left_comm,ck,mul_left_comm]
  rw [mul_add,prod,← mul_sum,add_assoc,← mul_add,add_comm (b.k*K.card),iden] at h
  exact h

lemma outer_size (b : Frame) (x y) (hy : y ∈ b.C) :
    b.i (b.A \ b.S x) y = b.s y - b.over x y := by
  have sy := (b.rows y hy).1
  have eq : b.S y ∩ (b.A \ b.S x) = b.S y \ b.S x := by
    ext z
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sy h.1,h.2⟩⟩
  have := card_sdiff_add_card_inter (b.S y) (b.S x)
  dsimp only [Frame.s,Frame.over,Frame.i]
  rw [eq]
  omega

lemma sum_support (b : Frame) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, b.over x y) + 2*b.s x = ∑ a ∈ b.S x, b.d a := by
  have h := column_total b _ (b.rows x hx).1
  rw [b.side.2.2,one_mul] at h
  change (∑ y ∈ b.C, b.over x y) + b.s x = _ at h
  rw [← sum_erase_add _ _ hx,
    show b.over x x = b.s x by simp [Frame.over,Frame.i,Frame.s]] at h
  omega

lemma sum_others (b : Frame) (x) (hx : x ∈ b.C) :
    (∑ a ∈ b.A \ b.S x, b.d a) + (∑ y ∈ b.C.erase x, b.over x y) +
      2*b.s x + b.q = b.m := by
  rw [add_assoc _ _ (2*b.s x), sum_support b x hx,
    sum_sdiff (b.rows x hx).1, b.defA]

lemma column_gain (b : Frame) (K : Points) :
    (∑ y ∈ b.C, b.i K y * b.p y) ≤ K.card * b.g := by
  have e (a) (_ha : a ∈ K) : (∑ y ∈ b.col a, b.p y) ≤ b.g := by
    have ind : ∀ y ∈ b.col a, ∀ z ∈ b.col a, z ∉ b.D y := by
      intro y hy z hz adj
      exact disjoint_left.mp (b.edge y (mem_filter.mp hy).1 z adj).2.1
        (mem_filter.mp hy).2 (mem_filter.mp hz).2
    have h := low_budget b (b.col a) (filter_subset _ _)
    rw [no_internal b _ ind,add_zero] at h
    exact h
  have h := sum_le_sum e
  rw [mix_cols, sum_const, smul_eq_mul] at h
  exact h

lemma gin (b : Frame) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, b.over x y * b.p y) + b.s x * b.p x ≤ b.s x * b.g := by
  have h := column_gain b (b.S x)
  rw [← sum_erase_add _ _ hx,show b.i (b.S x) x = b.s x by simp [Frame.i,Frame.s]] at h
  exact h

lemma gout (b : Frame) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, (b.s y - b.over x y) * b.p y) ≤ (b.a-b.s x) * b.g := by
  have h := column_gain b (b.A \ b.S x)
  rw [card_sdiff_of_subset (b.rows x hx).1,b.na,← sum_erase_add _ _ hx,
    outer_size b x x hx,show b.over x x = b.s x by simp [Frame.over,Frame.i,Frame.s],
    Nat.sub_self,zero_mul,add_zero] at h
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun y hy => by rw [outer_size b x y (mem_erase.mp hy).2]

lemma inside_bundle (b : Frame) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ 3) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, subtotal j (b.s x) (b.over x y) (b.d y) (b.s y)) +
        subtotal j (b.s x) (b.s x) (b.d x) (b.s x) ≤
      aCount j (b.s x) * b.g +
        coef j (b.s x) * ((∑ y ∈ b.C.erase x, b.over x y) + 2*b.s x) := by
  have h := bundle_at b j hj _ (b.rows x hx).1
  rw [← sum_erase_add _ _ hx,show b.i (b.S x) x = b.s x by simp [Frame.i,Frame.s]] at h
  rw [sum_support b x hx]
  exact h

lemma subtotal_zero (j k d s : ℕ) : subtotal j k 0 d s = 0 := by
  simp [subtotal,aOne,aTwo,aThree]

lemma outside_bundle (b : Frame) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ 3) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, subtotal j (b.a-b.s x) (b.s y-b.over x y) (b.d y) (b.s y)) ≤
      aCount j (b.a-b.s x) * b.g + coef j (b.a-b.s x) * (∑ a ∈ b.A \ b.S x, b.d a) := by
  have h := bundle_at b j hj (b.A \ b.S x) sdiff_subset
  rw [card_sdiff_of_subset (b.rows x hx).1,b.na,← sum_erase_add _ _ hx,
    outer_size b x x hx,show b.over x x = b.s x by simp [Frame.over,Frame.i,Frame.s],
    Nat.sub_self,subtotal_zero,add_zero] at h
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun y hy => by rw [outer_size b x y (mem_erase.mp hy).2]

/- Small Ramsey bounds, including the parity argument on nine points.
   All statements apply to the graph induced on an arbitrary subset of C. -/
def limited (b : Frame) (U : Points) (r : ℕ) :=
  ∀ T : Points, T ⊆ U → (∀ x ∈ T, ∀ y ∈ T, y ∉ b.D x) → T.card ≤ r

lemma lower_order (b : Frame) (U : Points) (uc : U ⊆ b.C) :
    ∃ n : ℕ, (∑ x ∈ U, (b.D x ∩ U).card) = 2*n := by
  let f (x y : Fin 25) := if y ∈ b.D x ∧ x < y then 1 else 0
  have eq (x) (hx : x ∈ U) :
      (b.D x ∩ U).card = ∑ y ∈ U, (f x y + f y x) := by
    have h : b.D x ∩ U = U.filter (fun y => y ∈ b.D x) := by
      rw [filter_mem_eq_inter,inter_comm]
    rw [h,card_filter]
    refine sum_congr rfl fun y hy => ?_
    have sym : x ∈ b.D y ↔ y ∈ b.D x :=
      ⟨fun e => (b.edge y (uc hy) x e).1,fun e => (b.edge x (uc hx) y e).1⟩
    rcases lt_trichotomy x y with lt|rfl|gt
    · simp [f,sym,lt,not_lt_of_ge lt.le]
    · simp [f,(b.inner _ (uc hx)).1]
    · simp [f,sym,gt,not_lt_of_ge gt.le]
  refine ⟨∑ x ∈ U, ∑ y ∈ U, f x y, ?_⟩
  rw [sum_congr rfl eq]
  simp only [sum_add_distrib,two_mul]
  rw [sum_comm (s := U) (t := U) (f := fun x y => f y x)]

lemma local_limit (b : Frame) (U : Points) (uc : U ⊆ b.C) (r : ℕ)
    (bound : limited b U (r+1)) (x) (hx : x ∈ U) :
    (b.D x ∩ U).card ≤ r+1 ∧ ∃ V : Points, V ⊆ b.C ∧ limited b V r ∧
      V.card + (b.D x ∩ U).card + 1 = U.card := by
  let V := (U.erase x) \ b.D x
  have vu : V ⊆ U := (sdiff_subset.trans (erase_subset _ _))
  have nh := (b.inner x (uc hx)).1
  refine ⟨bound _ inter_subset_right ?_,V,vu.trans uc,?_,?_⟩
  · intro y hy z hz e
    exact disjoint_left.mp (b.edge x (uc hx) y (mem_inter.mp hy).1).2.2 (mem_inter.mp hz).1 e
  · intro T tv ind
    have miss (y) (hy : y ∈ T) := (mem_sdiff.mp (tv hy)).2
    have out : x ∉ T := fun h => (mem_erase.mp (mem_sdiff.mp (tv h)).1).1 rfl
    have step := bound (insert x T) (insert_subset hx (tv.trans vu)) (by
      intro y hy z hz
      rcases mem_insert.mp hy with rfl|yt <;> rcases mem_insert.mp hz with rfl|zt
      · exact nh
      · exact miss z zt
      · exact fun e => miss y yt (b.edge y (uc (vu (tv yt))) _ e).1
      · exact ind y yt z zt)
    rw [card_insert_of_notMem out] at step
    omega
  · have eq : U.erase x ∩ b.D x = b.D x ∩ U := by
      ext y
      simp only [mem_inter,mem_erase]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨fun e => nh (e ▸ h.1),h.2⟩,h.1⟩⟩
    have size := card_sdiff_add_card_inter (U.erase x) (b.D x)
    rw [eq,card_erase_of_mem hx] at size
    have := card_pos.mpr ⟨x,hx⟩
    change ((U.erase x) \ b.D x).card + _ + 1 = _
    omega

lemma ramsey1 (b : Frame) (U : Points) (uc : U ⊆ b.C) (tiny : limited b U 1) :
    U.card ≤ 2 := by
  by_contra! h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨n,V,vc,m,k⟩ := local_limit b U uc 0 tiny x hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < V.card by omega)
  have f := m {y} (singleton_subset_iff.mpr hy) (by
    simp only [mem_singleton,forall_eq]
    exact (b.inner y (vc hy)).1)
  rw [card_singleton] at f
  omega

lemma ramsey2 (b : Frame) (U : Points) (uc : U ⊆ b.C) (tiny : limited b U 2) :
    U.card ≤ 5 := by
  by_contra! h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨n,V,vc,m,k⟩ := local_limit b U uc 1 tiny x hx
  have := ramsey1 b V vc m
  omega

lemma ramsey3 (b : Frame) (U : Points) (uc : U ⊆ b.C) (tiny : limited b U 3) :
    U.card ≤ 8 := by
  by_contra! h
  have reg (x) (hx : x ∈ U) : (b.D x ∩ U).card = 3 ∧ U.card = 9 := by
    obtain ⟨n,V,vc,m,k⟩ := local_limit b U uc 2 tiny x hx
    have := ramsey2 b V vc m
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨n,hs⟩ := lower_order b U uc
  rw [sum_congr rfl (fun y hy => (reg y hy).1),sum_const,smul_eq_mul,(reg x hx).2] at hs
  omega

def countHits (k val slack : ℕ) := if slack < k*val then 1 else 0
def ramsey (k : ℕ) := if k = 2 then 2 else if k = 3 then 5 else 8

lemma high_rows (b : Frame) (T : Points) (tc : T ⊆ b.C) (p : Fin 25 → ℕ)
    (q k : ℕ) (hk : k = 2 ∨ k = 3 ∨ k = 4)
    (budget : ∀ I : Points, I ⊆ T → (∑ x ∈ I, p x) ≤ q + ∑ x ∈ I, (b.D x ∩ I).card) :
    (∑ x ∈ T, countHits k (p x) q) ≤ ramsey k := by
  let V := T.filter (fun x => q < k * p x)
  have vt : V ⊆ T := filter_subset _ _
  have small : limited b V (k-1) := by
    intro I iv ind
    have low : (∑ _x ∈ I, (q+1)) ≤ ∑ x ∈ I, k * p x :=
      sum_le_sum fun x hx => (mem_filter.mp (iv hx)).2
    have high := budget I (iv.trans vt)
    rw [no_internal b I ind,add_zero] at high
    rw [sum_const,smul_eq_mul,← mul_sum] at low
    by_contra! h
    have le : k ≤ I.card := by omega
    have zero : 0 < k := by omega
    have f := calc
      k*q < k*(q+1) := Nat.mul_lt_mul_of_pos_left (by omega) zero
      _ ≤ I.card*(q+1) := Nat.mul_le_mul_right _ le
      _ ≤ k * ∑ x ∈ I, p x := low
      _ ≤ k*q := Nat.mul_le_mul_left _ high
    exact (lt_irrefl _ f)
  have size : (∑ x ∈ T, countHits k (p x) q) = V.card := by
    simp only [V,card_filter,countHits]
  rw [size]
  rcases hk with rfl|rfl|rfl
  · exact ramsey1 b V (vt.trans tc) small
  · exact ramsey2 b V (vt.trans tc) small
  · exact ramsey3 b V (vt.trans tc) small

abbrev Frame.e (b : Frame) (x y) := decide (y ∈ b.D x)
def condHit (G k p r : ℕ) (e : Bool) :=
  countHits k (r - if e then 2 else 0) (G-p)

lemma conditional (b : Frame) (G : ℕ) (gg : b.g ≤ G) (x) (hx : x ∈ b.C)
    (k : ℕ) (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    (∑ y ∈ b.C.erase x, condHit G k (b.p x) (b.p y) (b.e x y)) ≤ ramsey k := by
  let r (y) := b.p y - if y ∈ b.D x then 2 else 0
  have pair := peel b.C b.D b.p b.g
    (fun z hz y hy => ⟨fun h => (b.edge z hz y h).1,fun h => (b.edge y hy z h).1⟩)
    (fun y hy => (b.inner y hy).1) (fun z hz y _ h => (b.edge z hz y h).2.2)
    (low_budget b) x hx
  simp only [condHit, Frame.e, decide_eq_true_eq]
  refine high_rows b _ (erase_subset _ _) r _ k hk fun T ht => ?_
  exact (pair.2.2 T ht).trans (Nat.add_le_add_right (Nat.sub_le_sub_right gg _) _)

/- Minimize the sum of column squares by taking consecutive integer
   degrees. In the proof any multiplier r between zero and nine works. -/
abbrev Frame.w (b : Frame) := b.m - b.q
abbrev Frame.n (b : Frame) := 24-b.a
def lower (r a w : ℕ) : ℤ :=
  (((2*r+1)*w + 2*a : ℕ):ℤ) - ((3*w+a*(r*(r+1)) : ℕ):ℤ)

lemma num_rows (b : Frame) : b.C.card = b.n ∧ 15 ≤ b.n ∧ b.n ≤ 16 := by
  have := b.nc
  have := b.side
  unfold Frame.n
  omega

lemma moments (b : Frame) (r : ℕ) (hr : r ≤ 9) :
    lower r b.a b.w ≤ ∑ x ∈ b.C, ∑ y ∈ b.C.erase x, (b.over x y:ℤ) := by
  have wt : (∑ a ∈ b.A, b.d a) = b.w := by
    have := b.defA
    unfold Frame.w
    omega
  have first : (∑ x ∈ b.C, ∑ a ∈ b.S x, b.d a) =
      ∑ a ∈ b.A, (b.col a).card * b.d a := by
    have eq (a) : (b.col a).card * b.d a = ∑ _x ∈ b.col a, b.d a := by
      rw [sum_const, smul_eq_mul]
    simp_rw [eq, Frame.col, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (b.rows x hx).1]
  have squares : (∑ a ∈ b.A, (2*r+1) * b.d a) ≤
      ∑ a ∈ b.A, ((b.col a).card * b.d a + b.d a + r*(r+1)) := by
    refine sum_le_sum fun a ha => ?_
    have id : (b.col a).card + 1 = b.d a := by
      simpa only [b.side.2.2] using (b.cols a ha).1
    have tri : ∀ R D : Fin 10, (2*R.val+1)*D.val ≤ D.val*D.val+R.val*(R.val+1) := by decide
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, id]
    exact tri ⟨r,by omega⟩ ⟨b.d a,by have := b.limit a; omega⟩
  have sec : (∑ x ∈ b.C, ((∑ y ∈ b.C.erase x, b.over x y) + 2*b.s x)) =
      ∑ x ∈ b.C, ∑ a ∈ b.S x, b.d a :=
    sum_congr rfl fun x hx => sum_support b x hx
  rw [sum_add_distrib,← mul_sum,first] at sec
  rw [← mul_sum,sum_add_distrib,sum_add_distrib, ← sec,sum_const,smul_eq_mul,b.na,wt] at squares
  have ss := (row_totals b).1
  rw [b.side.2.2,one_mul] at ss
  have sw : (∑ x ∈ b.C, b.s x) + b.a = b.w := by unfold Frame.w; omega
  unfold lower
  simp only [← Nat.cast_sum]
  omega

/- The local functionals are evaluated on a row with degree d and
   support size s. The four equality multipliers may have either sign. -/
structure Rates where
  size : ℤ
  d : ℤ
  s : ℤ
  adj : ℤ
  g : ℕ
  gin : ℕ
  gout : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  u1 : ℕ
  u2 : ℕ
  u3 : ℕ
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  z : ℕ

def baseFace (G p d s i : ℕ) (e : Bool) (r : Rates) : ℤ :=
  let f := minor d s
  r.size + r.d*d + r.s*s + r.adj*((if e then 1 else 0 : ℕ):ℤ) +
    (r.g:ℤ)*((if e then f else 0 : ℕ):ℤ) +
    (r.gin:ℤ)*((i*f:ℕ):ℤ) + (r.gout:ℤ)*(((s-i)*f:ℕ):ℤ) +
    (r.c2:ℤ)*condHit G 2 p f e + (r.c3:ℤ)*condHit G 3 p f e +
    (r.c4:ℤ)*condHit G 4 p f e

def baseBound (a m g d s : ℕ) (r : Rates) : ℤ :=
  let w := m - (26+g)
  let p := minor d s
  r.size*(23-(a:ℤ)) + r.d*(2*(m:ℤ)-w-a-d) + r.s*((w:ℤ)-a-s) +
    r.adj*((d-s:ℕ):ℤ) + (r.g:ℤ)*g +
    (r.gin:ℤ)*((s:ℤ)*g-(s:ℤ)*p) + (r.gout:ℤ)*(((a-s)*g:ℕ):ℤ) +
    (r.c2:ℤ)*2 + (r.c3:ℤ)*5 + (r.c4:ℤ)*8

lemma e_sum (b : Frame) (x) (hx : x ∈ b.C) (f : Fin 25 → ℕ) :
    (∑ y ∈ b.C.erase x, if b.e x y then f y else 0) = ∑ y ∈ b.D x, f y := by
  have eq : (b.C.erase x).filter (fun y => b.e x y = true) = b.D x := by
    ext y
    simp only [mem_filter, mem_erase, Frame.e, decide_eq_true_eq]
    exact ⟨fun h => h.2,fun hy =>
      ⟨⟨fun e => (b.inner x hx).1 (e ▸ hy), (b.rows x hx).2.1 hy⟩, hy⟩⟩
  rw [← sum_filter, eq]

lemma q_identity (b : Frame) : 26 + b.g = b.q := Nat.add_sub_of_le b.qlo

lemma total_degrees (b : Frame) :
    (∑ y ∈ b.C, (b.d y:ℤ)) = 2*(b.m:ℤ) - b.w - b.a ∧
    (∑ y ∈ b.C, (b.s y:ℤ)) = (b.w:ℤ) - b.a := by
  have ds := b.defC
  have ss := (row_totals b).1
  rw [b.side.2.2,one_mul] at ds ss
  simp only [← Nat.cast_sum,Frame.w]
  constructor <;> omega

lemma deleted (b : Frame) (x) (hx : x ∈ b.C) :
    ((b.C.erase x).card:ℤ) = 23-(b.a:ℤ) ∧
    (∑ y ∈ b.C.erase x, (b.d y:ℤ)) = 2*(b.m:ℤ) - b.w - b.a - b.d x ∧
    (∑ y ∈ b.C.erase x, (b.s y:ℤ)) = (b.w:ℤ) - b.a - b.s x := by
  obtain ⟨ds,ss⟩ := total_degrees b
  rw [← sum_erase_add _ _ hx] at ds ss
  have nc := b.nc
  have := b.side
  rw [card_erase_of_mem hx]
  refine ⟨?_,?_,?_⟩ <;> omega

set_option maxHeartbeats 850000 in
lemma base_bound (b : Frame) (G : ℕ) (gg : b.g ≤ G) (x) (hx : x ∈ b.C) (r : Rates) :
    (∑ y ∈ b.C.erase x, baseFace G (b.p x) (b.d y) (b.s y) (b.over x y) (b.e x y) r) ≤
      baseBound b.a b.m b.g (b.d x) (b.s x) r := by
  obtain ⟨sz,ds,ss⟩ := deleted b x hx
  have gt := gin b x hx
  have gh : (∑ y ∈ b.C.erase x, ((b.over x y*b.p y:ℕ):ℤ)) ≤
      (b.s x:ℤ)*b.g - (b.s x:ℤ)*b.p x := by
    rw [← Nat.cast_sum, ← Nat.cast_mul, ← Nat.cast_mul]
    omega
  have go : (∑ y ∈ b.C.erase x, (((b.s y-b.over x y)*b.p y:ℕ):ℤ)) ≤
      (((b.a-b.s x)*b.g:ℕ):ℤ) := by
    rw [← Nat.cast_sum]
    exact Int.ofNat_le.mpr (gout b x hx)
  have st : b.s x + b.t x = b.d x := (b.rows x hx).2.2.1
  have adj : (∑ y ∈ b.C.erase x, ((if b.e x y then 1 else 0 : ℕ):ℤ)) =
      ((b.d x-b.s x:ℕ):ℤ) := by
    rw [← Nat.cast_sum,e_sum b x hx (fun _ => 1),sum_const,smul_eq_mul,mul_one]
    dsimp only [Frame.t] at st
    omega
  have ng : (∑ y ∈ b.C.erase x, ((if b.e x y then b.p y else 0 : ℕ):ℤ)) ≤ (b.g:ℤ) := by
    rw [← Nat.cast_sum,e_sum b x hx b.p]
    exact Int.ofNat_le.mpr (nbhd_gain b x hx)
  have co (k : ℕ) (hk : k = 2 ∨ k = 3 ∨ k = 4) :
      (∑ y ∈ b.C.erase x, (condHit G k (b.p x) (b.p y) (b.e x y):ℤ)) ≤ (ramsey k:ℤ) := by
    rw [← Nat.cast_sum]
    exact Int.ofNat_le.mpr (conditional b G gg x hx k hk)
  have c2 := mul_le_mul_of_nonneg_left (co 2 (by decide)) (Int.natCast_nonneg r.c2)
  have c3 := mul_le_mul_of_nonneg_left (co 3 (by decide)) (Int.natCast_nonneg r.c3)
  have c4 := mul_le_mul_of_nonneg_left (co 4 (by decide)) (Int.natCast_nonneg r.c4)
  have g := mul_le_mul_of_nonneg_left ng (Int.natCast_nonneg r.g)
  have h := mul_le_mul_of_nonneg_left gh (Int.natCast_nonneg r.gin)
  have o := mul_le_mul_of_nonneg_left go (Int.natCast_nonneg r.gout)
  simp only [baseFace,baseBound,q_identity,show b.m-b.q = b.w from rfl,
    sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,sz,ds,ss,adj]
  rw [mul_comm (23-(b.a:ℤ))]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl g) h) o) c2) c3) c4

def insideFee (j s d z i : ℕ) : ℤ :=
  (subtotal j s i d z:ℤ) - (coef j s:ℤ)*i
def outsideFee (j k d z i : ℕ) : ℤ :=
  (subtotal j k (z-i) d z:ℤ) + (coef j k:ℤ)*i
def besideFee (s t d z i : ℕ) (e : Bool) : ℤ :=
  (((z-i)*outsideGain s t d z e : ℕ):ℤ) + i

def insideCredit (j s d g : ℕ) : ℤ :=
  (aCount j s:ℤ)*g + (coef j s:ℤ)*(2*(s:ℤ)) - subtotal j s s d s
def outsideCredit (j k s g w : ℕ) : ℤ :=
  (aCount j k:ℤ)*g + (coef j k:ℤ)*((w:ℤ)-2*s)
def besideCredit (k s d g w : ℕ) : ℤ :=
  (k:ℤ)*((g:ℤ)-minor d s) + w - 2*s

lemma inside_credit (b : Frame) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ 3) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, insideFee j (b.s x) (b.d y) (b.s y) (b.over x y)) ≤
      insideCredit j (b.s x) (b.d x) b.g := by
  have h := Int.ofNat_le.mpr (inside_bundle b j hj x hx)
  simp only [insideFee,insideCredit,sum_sub_distrib,← mul_sum]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat] at h
  linarith only [h]

lemma outside_credit (b : Frame) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ 3) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, outsideFee j (b.a-b.s x) (b.d y) (b.s y) (b.over x y)) ≤
      outsideCredit j (b.a-b.s x) (b.s x) b.g b.w := by
  have h := Int.ofNat_le.mpr (outside_bundle b j hj x hx)
  have w : (∑ a ∈ b.A \ b.S x, (b.d a:ℤ)) + (∑ y ∈ b.C.erase x, (b.over x y:ℤ)) =
      (b.w:ℤ)-2*b.s x := by
    have := sum_others b x hx
    dsimp only [Frame.w]
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    omega
  simp only [outsideFee,outsideCredit,sum_add_distrib,← mul_sum, ← w]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum] at h
  linarith only [h]

lemma beside_credit (b : Frame) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, besideFee (b.s x) (b.d x-b.s x) (b.d y) (b.s y)
      (b.over x y) (b.e x y)) ≤
    besideCredit (b.a-b.s x) (b.s x) (b.d x) b.g b.w := by
  have h := outside_row b x hx
  rw [← sum_support b x hx] at h
  have st : b.s x + b.t x = b.d x := (b.rows x hx).2.2.1
  have diff : b.d x-b.s x = b.t x := by omega
  simp only [besideFee,besideCredit,diff,sum_add_distrib, ← Nat.cast_sum,Frame.e,
    mul_sub, ← Nat.cast_mul]
  have p := b.defA
  dsimp only [Frame.p] at h
  dsimp only [Frame.w]
  omega

def bundleFace (a d s f z i : ℕ) (e : Bool) (r : Rates) : ℤ :=
  (r.u1:ℤ)*insideFee 1 s f z i +
  (r.u2:ℤ)*insideFee 2 s f z i +
  (r.u3:ℤ)*insideFee 3 s f z i +
  (r.v1:ℤ)*outsideFee 1 (a-s) f z i +
  (r.v2:ℤ)*outsideFee 2 (a-s) f z i +
  (r.v3:ℤ)*outsideFee 3 (a-s) f z i +
  (r.z:ℤ)*besideFee s (d-s) f z i e

def bundleCredit (a w g d s : ℕ) (r : Rates) : ℤ :=
  (r.u1:ℤ)*insideCredit 1 s d g +
  (r.u2:ℤ)*insideCredit 2 s d g +
  (r.u3:ℤ)*insideCredit 3 s d g +
  (r.v1:ℤ)*outsideCredit 1 (a-s) s g w +
  (r.v2:ℤ)*outsideCredit 2 (a-s) s g w +
  (r.v3:ℤ)*outsideCredit 3 (a-s) s g w +
  (r.z:ℤ)*besideCredit (a-s) s d g w

lemma bundle_credit (b : Frame) (x) (hx : x ∈ b.C) (r : Rates) :
    (∑ y ∈ b.C.erase x,
      bundleFace b.a (b.d x) (b.s x) (b.d y) (b.s y) (b.over x y) (b.e x y) r) ≤
    bundleCredit b.a b.w b.g (b.d x) (b.s x) r := by
  simp only [bundleFace,bundleCredit, sum_add_distrib,← mul_sum]
  have u1 := mul_le_mul_of_nonneg_left (inside_credit b 1 (by decide) x hx) (Int.natCast_nonneg r.u1)
  have u2 := mul_le_mul_of_nonneg_left (inside_credit b 2 (by decide) x hx) (Int.natCast_nonneg r.u2)
  have u3 := mul_le_mul_of_nonneg_left (inside_credit b 3 (by decide) x hx) (Int.natCast_nonneg r.u3)
  have v1 := mul_le_mul_of_nonneg_left (outside_credit b 1 (by decide) x hx) (Int.natCast_nonneg r.v1)
  have v2 := mul_le_mul_of_nonneg_left (outside_credit b 2 (by decide) x hx) (Int.natCast_nonneg r.v2)
  have v3 := mul_le_mul_of_nonneg_left (outside_credit b 3 (by decide) x hx) (Int.natCast_nonneg r.v3)
  have z := mul_le_mul_of_nonneg_left (beside_credit b x hx) (Int.natCast_nonneg r.z)
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add u1 u2) u3) v1) v2) v3) z

def face (a G d s f z i : ℕ) (e : Bool) (r : Rates) :=
  baseFace G (minor d s) f z i e r + bundleFace a d s f z i e r

def credit (a m g d s : ℕ) (r : Rates) :=
  baseBound a m g d s r + bundleCredit a (m-(26+g)) g d s r

lemma credit_bound (b : Frame) (G : ℕ) (gg : b.g ≤ G) (x) (hx : x ∈ b.C) (r : Rates) :
    (∑ y ∈ b.C.erase x,
      face b.a G (b.d x) (b.s x) (b.d y) (b.s y) (b.over x y) (b.e x y) r) ≤
    credit b.a b.m b.g (b.d x) (b.s x) r := by
  simp only [face,credit,sum_add_distrib,q_identity]
  exact add_le_add (base_bound b G gg x hx r) (bundle_credit b x hx r)

lemma sum_pairs (C : Points) (F : Fin 25 → Fin 25 → ℤ)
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

/- The cut condition is inherited by the profit left after a row
   is chosen. Small budgets can be handled by counting multiplicities. -/
abbrev Allowed (b : Frame) (T : Points) (p : Fin 25 → ℕ) (g : ℕ) :=
  ∀ I : Points, I ⊆ T → (∑ x ∈ I, p x) ≤ g + ∑ x ∈ I, (b.D x ∩ I).card

def mark (i p : ℕ) := if p = i then 1 else 0
def freq (T : Points) (p : Fin 25 → ℕ) (i : ℕ) := ∑ y ∈ T, mark i (p y)
def rest (b : Frame) (p : Fin 25 → ℕ) (x y : Fin 25) :=
  p y - if y ∈ b.D x then 2 else 0

lemma allowed_at (b : Frame) (T : Points) (tc : T ⊆ b.C) (p : Fin 25 → ℕ)
    (g : ℕ) (ok : Allowed b T p g) (x) (hx : x ∈ T) :
    p x ≤ g ∧ (∑ y ∈ b.D x ∩ T, p y) ≤ g ∧ Allowed b (T.erase x) (rest b p x) (g-p x) :=
  peel T b.D p g (fun z hz y hy =>
    ⟨fun h => (b.edge z (tc hz) y h).1,fun h => (b.edge y (tc hy) z h).1⟩)
    (fun z hz => (b.inner z (tc hz)).1)
    (fun z hz y _ h => (b.edge z (tc hz) y h).2.2) ok x hx

lemma occurs (T : Points) (p : Fin 25 → ℕ) (i : ℕ) (pos : 0 < freq T p i) :
    ∃ x ∈ T, p x = i := by
  by_contra! h
  have zero : freq T p i = 0 := sum_eq_zero fun x hx => if_neg (h x hx)
  omega

lemma sum_levels (T : Points) (p : Fin 25 → ℕ) (le : ∀ y ∈ T, p y ≤ 4)
    (f : ℕ → ℕ) (zero : f 0 = 0) :
    (∑ y ∈ T, f (p y)) = f 1 * freq T p 1 + f 2 * freq T p 2 +
      f 3 * freq T p 3 + f 4 * freq T p 4 := by
  simp only [freq,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  have h := le y hy
  rcases show p y = 0 ∨ p y = 1 ∨ p y = 2 ∨ p y = 3 ∨ p y = 4 by omega with
      e | e | e | e | e <;> simp [e,mark,zero]

lemma no_hits (T : Points) (p : Fin 25 → ℕ) (i : ℕ) (le : ∀ y ∈ T, p y < i) :
    freq T p i = 0 := sum_eq_zero fun y hy => if_neg (le y hy).ne

lemma sum_small (T : Points) (p : Fin 25 → ℕ) (le : ∀ y ∈ T, p y ≤ 3) :
    (∑ y ∈ T, p y) = freq T p 1 + 2 * freq T p 2 + 3 * freq T p 3 := by
  have z := sum_levels T p (fun y hy => (le y hy).trans (by decide)) (fun k => k) rfl
  rw [no_hits T p 4 (fun y hy => Nat.lt_succ_of_le (le y hy)),mul_zero,add_zero,one_mul] at z
  exact z

def smallCard (g : ℕ) := if g = 0 then 0 else if g = 1 then 2 else
  if g = 2 then 5 else if g = 3 then 8 else if g = 4 then 13 else 16

lemma active_card (b : Frame) (T : Points) (tc : T ⊆ b.C) (p : Fin 25 → ℕ)
    (g : ℕ) (ok : Allowed b T p g) : (T.filter fun x => 0 < p x).card ≤ smallCard g := by
  let V := T.filter fun x => 0 < p x
  have vt : V ⊆ T := filter_subset _ _
  have vc := vt.trans tc
  have tiny : limited b V g := by
    intro I iv ind
    have low : (∑ _y ∈ I, 1) ≤ ∑ y ∈ I, p y := sum_le_sum fun y hy => (mem_filter.mp (iv hy)).2
    rw [sum_const,smul_eq_mul,mul_one] at low
    have h := ok I (iv.trans vt)
    rw [no_internal b I ind,add_zero] at h
    exact low.trans h
  change V.card ≤ _
  by_cases z : g = 0
  · have none : V = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      have := (allowed_at b T tc p g ok x (vt hx)).1
      have := (mem_filter.mp hx).2
      omega
    rw [none,card_empty]
    exact Nat.zero_le _
  by_cases a : g = 1
  · subst g; exact ramsey1 b V vc tiny
  by_cases h : g = 2
  · subst g; exact ramsey2 b V vc tiny
  by_cases d : g = 3
  · subst g; exact ramsey3 b V vc tiny
  by_cases k : g = 4
  · subst g
    by_cases zero : V.card = 0
    · rw [zero]; exact Nat.zero_le _
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
    obtain ⟨degree,W,wc,small,card⟩ := local_limit b V vc 3 tiny x hx
    have := ramsey3 b W wc small
    change V.card ≤ 13
    omega
  · have := card_le_card vc
    have := b.nc
    have := b.side
    simp only [smallCard,if_neg z,if_neg a,if_neg h,if_neg d,if_neg k]
    omega

lemma support_freq (T : Points) (p : Fin 25 → ℕ) (le : ∀ y ∈ T, p y ≤ 3) :
    (T.filter fun x => 0 < p x).card = freq T p 1 + freq T p 2 + freq T p 3 := by
  rw [card_filter]
  simp only [freq,← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  have := le y hy
  unfold mark
  split_ifs <;> omega

lemma sum_ones (b : Frame) (T : Points) (tc : T ⊆ b.C) (p : Fin 25 → ℕ)
    (g : ℕ) (ok : Allowed b T p g) (low : g ≤ 1) : (∑ y ∈ T, p y) ≤ 2*g := by
  have act := active_card b T tc p g ok
  have h : (∑ y ∈ T, p y) = (T.filter fun x => 0 < p x).card := by
    rw [card_filter]
    refine sum_congr rfl fun y hy => ?_
    have := (allowed_at b T tc p g ok y hy).1
    split <;> omega
  rw [h]
  exact act.trans (by unfold smallCard; split_ifs <;> omega)

lemma split_residual (b : Frame) (T : Points) (tc : T ⊆ b.C) (p : Fin 25 → ℕ)
    (x) (hx : x ∈ T) :
    (∑ y ∈ T, p y) ≤ (∑ y ∈ T.erase x, rest b p x y) + (∑ y ∈ b.D x ∩ T, p y) + p x := by
  have eq : (T.erase x).filter (fun y => y ∈ b.D x) = b.D x ∩ T := by
    ext y
    simp only [mem_inter,mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨fun e => (b.inner x (tc hx)).1 (e ▸ h.1),h.2⟩,h.1⟩⟩
  rw [← sum_erase_add T p hx,← eq,sum_filter,← sum_add_distrib]
  refine Nat.add_le_add_right (sum_le_sum fun y _ => ?_) _
  unfold rest
  split <;> omega

def Shallow (g u v w : ℕ) :=
  u+v+w ≤ smallCard g ∧ v+w ≤ 2 ∧ w ≤ 1 ∧
  (g ≤ 1 → v = 0) ∧ (g ≤ 2 → w = 0) ∧
  (0 < v → u+2*v+3*w+2 ≤ 3*g) ∧ (0 < w → u+2*v+3*w+3 ≤ 3*g)

lemma shallow (b : Frame) (T : Points) (tc : T ⊆ b.C) (p : Fin 25 → ℕ)
    (g : ℕ) (ok : Allowed b T p g) (low : g ≤ 3) :
    Shallow g (freq T p 1) (freq T p 2) (freq T p 3) := by
  have one (y) (hy : y ∈ T) := (allowed_at b T tc p g ok y hy).1
  have three (y) (hy : y ∈ T) : p y ≤ 3 := (one y hy).trans low
  have large (j : ℕ) (dj : 2 ≤ j) (pos : 0 < freq T p j) :
      freq T p 1 + 2 * freq T p 2 + 3 * freq T p 3 + j ≤ 3*g := by
    obtain ⟨x,hx,eq⟩ := occurs T p j pos
    obtain ⟨cap,nb,drop⟩ := allowed_at b T tc p g ok x hx
    have r := sum_ones b _ ((erase_subset x T).trans tc) _ _ drop (by omega)
    have h := split_residual b T tc p x hx
    rw [sum_small T p three] at h
    omega
  refine ⟨?_,?_,?_,?_,?_,large 2 (by decide),large 3 (by decide)⟩
  · rw [← support_freq T p three]
    exact active_card b T tc p g ok
  · have hits := high_rows b T tc p g 2 (by decide) ok
    refine le_trans ?_ hits
    simp only [freq,← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    unfold mark countHits
    split_ifs <;> omega
  · by_cases pos : 0 < freq T p 3
    · obtain ⟨x,hx,eq⟩ := occurs T p 3 pos
      have drop := (allowed_at b T tc p g ok x hx).2.2
      have rest0 (y) (hy : y ∈ T.erase x) : p y < 3 := by
        have h := (allowed_at b _ ((erase_subset x T).trans tc) _ _ drop y hy).1
        unfold rest at h
        split at h <;> omega
      have f := no_hits _ _ _ rest0
      unfold freq at f ⊢
      rw [← sum_erase_add _ _ hx,f,eq]
      decide
    · omega
  · intro l
    exact no_hits T p _ fun y hy => (one y hy).trans_lt (by omega)
  · intro l
    exact no_hits T p _ fun y hy => (one y hy).trans_lt (by omega)

lemma double_drop (b : Frame) (T : Points) (tc : T ⊆ b.C) (p : Fin 25 → ℕ)
    (g : ℕ) (ok : Allowed b T p g) (x) (hx : x ∈ T) :
    2 * freq T p 2 ≤ 2 * freq (T.erase x) (rest b p x) 2 + g + 2 := by
  have nb := (allowed_at b T tc p g ok x hx).2.1
  have eq : (T.erase x).filter (fun y => y ∈ b.D x) = b.D x ∩ T := by
    ext y
    simp only [mem_inter,mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨fun e => (b.inner x (tc hx)).1 (e ▸ h.1),h.2⟩,h.1⟩⟩
  have t : 2 * freq (T.erase x) p 2 ≤
      2 * freq (T.erase x) (rest b p x) 2 + (∑ y ∈ b.D x ∩ T, p y) := by
    rw [← eq,sum_filter]
    simp only [freq,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    unfold mark rest
    split_ifs <;> omega
  unfold freq at t ⊢
  rw [← sum_erase_add _ _ hx]
  have l : mark 2 (p x) ≤ 1 := by unfold mark; split <;> omega
  omega

lemma four_twos (b : Frame) (T : Points) (tc : T ⊆ b.C) (p : Fin 25 → ℕ)
    (ok : Allowed b T p 4) :
    freq T p 2 = 0 ∨ (∑ y ∈ T, p y) ≤ 10 ∨
      (∑ y ∈ T, p y) ≤ 11 ∧ freq T p 2 ≤ 3 := by
  by_cases z : freq T p 2 = 0
  · exact Or.inl z
  obtain ⟨x,hx,two⟩ := occurs T p 2 (by omega)
  obtain ⟨_,nb,cut⟩ := allowed_at b T tc p 4 ok x hx
  rw [two] at cut
  let V := T.erase x
  let r := rest b p x
  have vc : V ⊆ b.C := (erase_subset _ _).trans tc
  have le (y) (hy : y ∈ V) : r y ≤ 2 := (allowed_at b V vc r 2 cut y hy).1
  have h := shallow b V vc r 2 cut (by decide)
  have f := split_residual b T tc p x hx
  have eq := sum_small V r (fun y hy => (le y hy).trans (by decide))
  have g := double_drop b T tc p 4 ok x hx
  change _ ≤ (∑ y ∈ V, r y) + _ + _ at f
  change _ ≤ 2 * freq V r 2 + _ + _ at g
  rcases h with ⟨a,_,_,_,zero,high,_⟩
  change _ ≤ 5 at a
  by_cases pos : 0 < freq V r 2
  · have := high pos
    omega
  · have := zero (by decide)
    omega

def TwoCase (u v : ℕ) :=
  u+v ≤ 16 ∧ v ≤ 8 ∧ (v ≤ 4 ∨ u+2*v ≤ 18 ∨ (u+2*v ≤ 19 ∧ v ≤ 7))

lemma six_twos (b : Frame) (T : Points) (tc : T ⊆ b.C) (p : Fin 25 → ℕ)
    (ok : Allowed b T p 6) (le : ∀ y ∈ T, p y ≤ 2) :
    TwoCase (freq T p 1) (freq T p 2) := by
  refine ⟨?_,?_,?_⟩
  · have act := active_card b T tc p 6 ok
    rw [support_freq T p (fun y hy => (le y hy).trans (by decide))] at act
    change _ ≤ 16 at act
    omega
  · have hits := high_rows b T tc p 6 4 (by decide) ok
    refine le_trans ?_ hits
    refine sum_le_sum fun y _ => ?_
    unfold mark countHits
    split_ifs <;> omega
  · by_cases z : freq T p 2 = 0
    · exact Or.inl (by omega)
    obtain ⟨x,hx,two⟩ := occurs T p 2 (by omega)
    obtain ⟨_,nb,cut⟩ := allowed_at b T tc p 6 ok x hx
    rw [two] at cut
    have low := four_twos b _ ((erase_subset x T).trans tc) _ cut
    have f := split_residual b T tc p x hx
    have g := double_drop b T tc p 6 ok x hx
    rw [sum_small T p (fun y hy => (le y hy).trans (by decide))] at f
    rcases low with small|bound|⟨bound,second⟩ <;> omega

def PriceOK (g : ℕ) (f : ℕ → ℕ) (cap : ℕ) :=
  g ≤ 6 ∧ f 0 = 0 ∧ smallCard g * f 1 ≤ cap ∧
  (g = 6 → ∀ u v, TwoCase u v → f 1*u + f 2*v ≤ cap) ∧
  ∀ P i j k l u v w : ℕ, 2 ≤ P → P ≤ g → (g = 6 → 3 ≤ P) →
    i+2*j+3*k+4*l ≤ g →
    (min P (g-P+2) < 3 → k = 0) → (min P (g-P+2) < 4 → l = 0) →
    k ≤ u → l ≤ v → (P = 2 → w = 0) → Shallow (g-P) u v w →
    f P + (f 1*i + f 2*j + f 3*k + f 4*l) + (f 1*u + f 2*v + f 3*w) ≤
      cap + (f 1*k + f 2*l)

lemma member_drop (b : Frame) (T : Points) (tc : T ⊆ b.C) (p : Fin 25 → ℕ)
    (x) (hx : x ∈ T) (j : ℕ) :
    freq (b.D x ∩ T) p (j+2) ≤ freq (T.erase x) (rest b p x) j := by
  have sub : b.D x ∩ T ⊆ T.erase x := fun y hy => mem_erase.mpr
    ⟨fun h => (b.inner x (tc hx)).1 (h ▸ (mem_inter.mp hy).1),(mem_inter.mp hy).2⟩
  refine le_trans ?_ (sum_le_sum_of_subset sub (f := fun y => mark j (rest b p x y)))
  refine sum_le_sum fun y hy => ?_
  unfold mark rest
  rw [if_pos (mem_inter.mp hy).1]
  split_ifs <;> omega

lemma recount (b : Frame) (T : Points) (tc : T ⊆ b.C) (p : Fin 25 → ℕ)
    (x) (hx : x ∈ T) (f : ℕ → ℕ) (zero : f 0 = 0)
    (le : ∀ y ∈ b.D x ∩ T, p y ≤ 4) :
    (∑ y ∈ T, f (p y)) + (f 1 * freq (b.D x ∩ T) p 3 + f 2 * freq (b.D x ∩ T) p 4) =
      f (p x) + (∑ y ∈ b.D x ∩ T, f (p y)) + ∑ y ∈ T.erase x, f (rest b p x y) := by
  have eq : (T.erase x).filter (fun y => y ∈ b.D x) = b.D x ∩ T := by
    ext y
    simp only [mem_inter,mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨fun e => (b.inner x (tc hx)).1 (e ▸ h.1),h.2⟩,h.1⟩⟩
  rw [← sum_erase_add _ _ hx,add_comm _ (f (p x)),add_assoc,add_assoc]
  apply congrArg (fun z => f (p x) + z)
  simp only [freq,← eq,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  by_cases e : y ∈ b.D x
  · have := le y (mem_inter.mpr ⟨e,(mem_erase.mp hy).2⟩)
    rcases show p y = 0 ∨ p y = 1 ∨ p y = 2 ∨ p y = 3 ∨ p y = 4 by omega with
      v | v | v | v | v <;> simp [e,rest,mark,v,zero]
  · simp [e,rest]

lemma capped (b : Frame) (T : Points) (tc : T ⊆ b.C) (p : Fin 25 → ℕ)
    (g : ℕ) (ok : Allowed b T p g) (f : ℕ → ℕ) (cap : ℕ) (valid : PriceOK g f cap) :
    (∑ y ∈ T, f (p y)) ≤ cap := by
  obtain ⟨lim,zero,one,pairs,test⟩ := valid
  by_cases z : ∃ y ∈ T, 2 ≤ p y
  case neg =>
    have eq : (∑ y ∈ T, f (p y)) = (T.filter fun x => 0 < p x).card * f 1 := by
      rw [← smul_eq_mul,← sum_const,sum_filter]
      refine sum_congr rfl fun y hy => ?_
      have : ¬ 2 ≤ p y := fun h => z ⟨y,hy,h⟩
      rcases show p y = 0 ∨ p y = 1 by omega with e|e <;> simp [e,zero]
    rw [eq]
    exact (Nat.mul_le_mul_right _ (active_card b T tc p g ok)).trans one
  obtain ⟨y,hy,py⟩ := z
  obtain ⟨x,hx,best⟩ := exists_max_image T p ⟨y,hy⟩
  have high := py.trans (best y hy)
  by_cases special : g = 6 ∧ p x = 2
  · obtain ⟨rfl,two⟩ := special
    have le (y) (hy : y ∈ T) := (best y hy).trans_eq two
    have small := six_twos b T tc p ok le
    rw [sum_levels T p (fun y hy => (le y hy).trans (by decide)) f zero,
      no_hits T p 3 (fun y hy => (le y hy).trans_lt (by decide)),
      no_hits T p 4 (fun y hy => (le y hy).trans_lt (by decide)),mul_zero,mul_zero,
      add_zero,add_zero]
    exact pairs rfl _ _ small
  obtain ⟨px,nb,drop⟩ := allowed_at b T tc p g ok x hx
  let V := b.D x ∩ T
  let U := T.erase x
  let r := rest b p x
  have small : g-p x ≤ 3 := by omega
  have uc : U ⊆ b.C := (erase_subset _ _).trans tc
  have le (y) (hy : y ∈ U) : r y ≤ 3 :=
    (allowed_at b U uc r (g-p x) drop y hy).1.trans small
  have maxD (y) (hy : y ∈ V) : p y ≤ min (p x) (g-p x+2) := by
    obtain ⟨adj,yt⟩ := mem_inter.mp hy
    have hu : y ∈ U := mem_erase.mpr ⟨fun h => (b.inner x (tc hx)).1 (h ▸ adj),yt⟩
    have h := (allowed_at b U uc r (g-p x) drop y hu).1
    dsimp only [r,rest] at h
    rw [if_pos adj] at h
    exact le_min (best y yt) (by omega)
  have four (y) (hy : y ∈ V) : p y ≤ 4 := (maxD y hy).trans (by omega)
  have counts : freq V p 1 + 2*freq V p 2 + 3*freq V p 3 + 4*freq V p 4 ≤ g := by
    have e := sum_levels V p four (fun x => x) rfl
    rw [one_mul] at e
    exact e.symm.trans_le nb
  have exclude (eq : p x = 2) : freq U r 3 = 0 := by
    refine no_hits _ _ _ fun y hy => ?_
    have h := best y (mem_erase.mp hy).2
    dsimp only [r,rest]
    omega
  have h := test (p x) _ _ _ _ _ _ _ high px (by omega) counts
    (fun h => no_hits _ _ _ fun y hy => (maxD y hy).trans_lt h)
    (fun h => no_hits _ _ _ fun y hy => (maxD y hy).trans_lt h)
    (member_drop b T tc p x hx 1) (member_drop b T tc p x hx 2) exclude
    (shallow b U uc r (g-p x) drop small)
  have eq := recount b T tc p x hx f zero four
  change (∑ y ∈ T, f (p y)) + (f 1 * freq V p 3 + f 2 * freq V p 4) =
    f (p x) + (∑ y ∈ V, f (p y)) + ∑ y ∈ U, f (r y) at eq
  rw [sum_levels V p four f zero,
    sum_levels U r (fun y hy => (le y hy).trans (by decide)) f zero,
    no_hits U r 4 (fun y hy => Nat.lt_succ_of_le (le y hy)),mul_zero,add_zero] at eq
  rw [← eq] at h
  exact Nat.le_of_add_le_add_right h

def pay6b : ℕ → ℕ
  | 0 => 0
  | 1 => 14
  | 2 => 40
  | 3 => 84
  | 4 => 135
  | 5 => 182
  | 6 => 230
  | _ => 0

set_option maxHeartbeats 6000000 in
lemma pay6b_valid : PriceOK 6 pay6b 350 := by
  refine ⟨by decide,rfl,by decide,?_,?_⟩
  · rintro _ u v h
    simp only [TwoCase,pay6b] at *
    omega
  · intro P i j k l u v w lo hi minP nb no3 no4 U V W r
    rcases show P = 3 ∨ P = 4 ∨ P = 5 ∨ P = 6 by omega with rfl | rfl | rfl | rfl <;>
      simp [Shallow,smallCard,pay6b] at no3 no4 W r ⊢ <;>
      rcases show l = 0 ∨ l = 1 by omega with rfl | rfl <;> try omega
    all_goals
      rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl <;>
        rcases show w = 0 ∨ w = 1 by omega with rfl | rfl <;> omega

def payLow : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 5
  | 3 => 9
  | _ => 0

set_option maxHeartbeats 6000000 in
lemma payLow_valid : PriceOK 2 payLow 10 := by
  refine ⟨by decide,rfl,by decide,?_,?_⟩
  · intro e; contradiction
  · intro P i j k l u v w lo hi minP nb no3 no4 U V W r
    have : P = 2 := by omega
    subst P
    simp [Shallow,smallCard,payLow] at no3 no4 W r ⊢
    omega

set_option maxHeartbeats 6000000 in
lemma payLow_valid3 : PriceOK 3 payLow 16 := by
  refine ⟨by decide,rfl,by decide,?_,?_⟩
  · intro e; contradiction
  · intro P i j k l u v w lo hi minP nb no3 no4 U V W r
    rcases show P = 2 ∨ P = 3 by omega with rfl | rfl <;>
      simp [Shallow,smallCard,payLow] at no3 no4 W r ⊢ <;> omega

def pay5b : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 6
  | 4 => 9
  | 5 => 12
  | _ => 0

set_option maxHeartbeats 6000000 in
lemma pay5b_valid : PriceOK 5 pay5b 19 := by
  refine ⟨by decide,rfl,by decide,?_,?_⟩
  · intro e; contradiction
  · intro P i j k l u v w lo hi minP nb no3 no4 U V W r
    rcases show P = 2 ∨ P = 3 ∨ P = 4 ∨ P = 5 by omega with rfl | rfl | rfl | rfl <;>
      simp [Shallow,smallCard,pay5b] at no3 no4 W r ⊢ <;> omega

lemma width (b : Frame) (P : Points) (pa : P ⊆ b.A)
    (x) (hx : x ∈ b.C) :
    b.i P x ≤ P.card ∧ b.i P x ≤ b.s x ∧ b.s x - b.i P x ≤ b.a - P.card := by
  refine ⟨card_le_card inter_subset_right,card_le_card inter_subset_left,?_⟩
  have sub : b.S x \ P ⊆ b.A \ P :=
    fun z hz => mem_sdiff.mpr ⟨(b.rows x hx).1 (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
  have lim := card_le_card sub
  rw [card_sdiff_of_subset pa,b.na] at lim
  have count := card_sdiff_add_card_inter (b.S x) P
  dsimp only [Frame.s,Frame.i]
  omega

def nine (d : ℕ) := mark 9 d
def loss (d : ℕ) := 8-d

abbrev Frame.ir (b : Frame) (x) := ∑ y ∈ b.C.erase x, b.over x y

lemma per_point (d : ℕ) (h : d ≤ 9) : d + loss d = 8 + nine d := by
  unfold loss nine mark
  split_ifs <;> omega

lemma full_row (b : Frame) (x) (hx : x ∈ b.C) : b.s x = b.a ↔ b.s x = b.d x := by
  obtain ⟨sub,dc,st,_p,empty⟩ := b.rows x hx
  dsimp only [Frame.s]
  constructor
  · intro full
    have eq := eq_of_subset_of_card_le sub (le_of_eq (b.na.trans full.symm))
    have no : b.D x = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      obtain ⟨sy,_,_,one,_⟩ := b.rows y (dc hy)
      obtain ⟨z,hz⟩ := card_pos.mp one
      exact disjoint_left.mp (b.edge x hx y hy).2.1 (by rw [eq]; exact sy hz) hz
    rw [no,card_empty,add_zero] at st
    exact st
  · intro h
    exact empty (by omega)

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

lemma pay_other (b : Frame) (g : ℕ) (eq : b.g = g) (f : ℕ → ℕ) (M : ℕ)
    (test : PriceOK g f M) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, (f (b.p y):ℤ)) ≤ (M:ℤ)-f (b.p x) := by
  subst g
  have h := capped b b.C (Subset.refl _) b.p b.g (low_budget b) f M test
  rw [← sum_erase_add _ _ hx] at h
  rw [← Nat.cast_sum]
  omega

/- The center has degree nine. H is the set of other nines, L is
   the set of columns of degree less than eight, and Y the low rows.
   We keep track of the degree deficit on either side of the cut. -/
abbrev Frame.H (b : Frame) := b.C.filter fun x => b.d x = 9
abbrev Frame.L (b : Frame) := b.A.filter fun x => b.d x < 8
abbrev Frame.Y (b : Frame) := b.C.filter fun x => b.d x < 8
abbrev Frame.J (b : Frame) := b.H.card
abbrev Frame.l (b : Frame) := b.L.card
abbrev Frame.gap (b : Frame) (T : Points) := ∑ x ∈ T, loss (b.d x)
abbrev Frame.B (b : Frame) := b.gap b.A
abbrev Frame.delta (b : Frame) := b.gap b.C
abbrev Frame.u (b : Frame) (x) := (b.D x ∩ b.H).card
abbrev Frame.low (b : Frame) (x) := b.gap (b.S x)
abbrev Frame.ext (b : Frame) (x) := b.gap (b.D x)
abbrev Frame.out (b : Frame) (x) := b.gap (b.A \ b.S x)

structure Few (b : Frame) : Prop where
  side : b.a = 9
  j : b.J ≤ 2
  start : 5 ≤ b.g
  col : ∀ a ∈ b.A, b.d a ≤ 8
  apart : ∀ x ∈ b.H, ∀ y ∈ b.H, y ∉ b.D x
  best : ∀ x ∈ b.H, b.B ≤ b.low x + b.ext x
  normal : ∀ x ∈ b.C, b.d x = 8 → b.u x + 97 ≤ b.m + b.low x + b.ext x
  cap : ∀ a ∈ b.A, b.d a = 8 →
    (b.col a ∩ b.H).card + 98 ≤ b.m + b.gap (b.col a)

lemma weight_count (b : Frame) (T : Points) :
    (∑ x ∈ T, b.d x) + b.gap T = T.card*8 + (T.filter fun x => b.d x = 9).card := by
  rw [Frame.gap,← sum_add_distrib,← smul_eq_mul,← sum_const,card_filter,← sum_add_distrib]
  exact sum_congr rfl fun x _ => per_point _ (b.limit x)

lemma gap_le (b : Frame) {T U : Points} (h : T ⊆ U) : b.gap T ≤ b.gap U :=
  sum_le_sum_of_subset h

lemma loss_le (b : Frame) {x} {T : Points} (h : x ∈ T) : loss (b.d x) ≤ b.gap T :=
  single_le_sum (f := fun z => loss (b.d z)) (fun _ _ => Nat.zero_le _) h

lemma few_card (b : Frame) (f : Few b) : b.A.card = 9 ∧ b.C.card = 15 := by
  have := b.nc
  have := b.na
  have := f.side
  have := b.side
  omega

lemma gap_columns (b : Frame) (f : Few b) (T : Points) (sub : T ⊆ b.A) :
    (∑ a ∈ T, b.d a) + b.gap T = T.card*8 := by
  have e : (T.filter fun x => b.d x = 9) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨xt,eq⟩ := mem_filter.mp hx
    have := f.col x (sub xt)
    omega
  rw [weight_count,e,card_empty,add_zero]

lemma balances (b : Frame) (f : Few b) :
    b.B + b.m = 98+b.g ∧ b.delta+b.m+b.g = 103+b.J := by
  have col := gap_columns b f b.A (Subset.refl _)
  have row := weight_count b b.C
  rw [(few_card b f).1] at col
  rw [(few_card b f).2] at row
  have d := b.defC
  rw [b.side.2.2,one_mul,f.side] at d
  have := b.defA
  have := q_identity b
  dsimp only [Frame.J,Frame.H,Frame.B,Frame.delta]
  omega

lemma gap_low (b : Frame) (T : Points) :
    b.gap T = b.gap (T.filter fun x => b.d x < 8) := by
  rw [Frame.gap,Frame.gap,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  unfold loss
  split_ifs <;> omega

lemma gap_squeeze (b : Frame) (T : Points) :
    (T.filter fun x => b.d x < 8).card ≤ b.gap T ∧
    b.gap T ≤ 5*(T.filter fun x => b.d x < 8).card := by
  rw [gap_low]
  let S := T.filter fun x => b.d x < 8
  have l : (∑ _x ∈ S, 1) ≤ b.gap S := by
    refine sum_le_sum fun x hx => ?_
    have := (mem_filter.mp hx).2
    unfold loss
    omega
  have r : b.gap S ≤ ∑ _x ∈ S, 5 := by
    refine sum_le_sum fun x _ => ?_
    have := b.positive x
    unfold loss
    omega
  rw [sum_const,smul_eq_mul,mul_one] at l
  rw [sum_const,smul_eq_mul,mul_comm] at r
  exact ⟨l,r⟩

lemma high_rows_count (b : Frame) :
    (∑ x ∈ b.C, nine (b.d x)) = b.J := by
  rw [Frame.J,Frame.H,card_filter]
  rfl

lemma low_split (b : Frame) (f : Few b) (x) (hx : x ∈ b.C) :
    b.low x + b.out x = b.B ∧ b.ir x + b.low x = 6*b.s x := by
  have sub := (b.rows x hx).1
  refine ⟨by unfold Frame.low Frame.out Frame.B Frame.gap; rw [add_comm,sum_sdiff sub],?_⟩
  have := gap_columns b f (b.S x) sub
  have r := sum_support b x hx
  dsimp only [Frame.ir,Frame.s,Frame.low] at r ⊢
  omega

lemma high_miss (b : Frame) (f : Few b) (x) (hx : x ∈ b.H) :
    b.out x ≤ b.ext x ∧ b.ext x ≤ b.delta := by
  have xc := (mem_filter.mp hx).1
  have := (low_split b f x xc).1
  have := f.best x hx
  exact ⟨by omega,gap_le b (b.rows x xc).2.1⟩

lemma high_neighbor (b : Frame) (x) (pos : 0 < b.u x) :
    ∃ z ∈ b.D x, z ∈ b.H := by
  obtain ⟨z,hz⟩ := card_pos.mp pos
  exact ⟨z,mem_inter.mp hz⟩

lemma edge_low (b : Frame) (x) (hx : x ∈ b.C) (z) (hz : z ∈ b.D x) :
    b.low x ≤ b.out z ∧ b.ext x + b.ext z ≤ b.delta := by
  obtain ⟨_,ss,dd⟩ := b.edge x hx z hz
  have sub := (b.rows x hx).2.1
  refine ⟨gap_le b fun a ha =>
    mem_sdiff.mpr ⟨(b.rows x hx).1 ha,disjoint_left.mp ss ha⟩,?_⟩
  have u := gap_le b (union_subset sub (b.rows z (sub hz)).2.1)
  unfold Frame.ext Frame.delta Frame.gap
  rw [← sum_union dd]
  exact u

lemma touch_low (b : Frame) (f : Few b) (x) (hx : x ∈ b.C) (u : 0 < b.u x) :
    b.low x + b.ext x ≤ b.delta := by
  obtain ⟨z,hz,zh⟩ := high_neighbor b x u
  obtain ⟨a,c⟩ := edge_low b x hx z hz
  have := (high_miss b f z zh).1
  omega

lemma low_sizes (b : Frame) (f : Few b) (x) (hx : x ∈ b.C) :
    b.i b.L x ≤ b.low x ∧ b.low x ≤ 5*b.s x ∧
    b.l ≤ b.s x + b.out x ∧ b.out x ≤ 5*(9-b.s x) ∧
    b.s x + b.l ≤ 9 + b.i b.L x := by
  have sub := (b.rows x hx).1
  have e : ((b.S x).filter fun z => b.d z < 8) = b.S x ∩ b.L := by
    ext z
    simp only [Frame.L,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1,sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have e' : ((b.A \ b.S x).filter fun z => b.d z < 8) = b.L \ b.S x := by
    ext z
    simp only [Frame.L,mem_filter,mem_sdiff]
    tauto
  have left := gap_squeeze b (b.S x)
  rw [e] at left
  have right := gap_squeeze b (b.A \ b.S x)
  rw [e'] at right
  have bound : (b.L \ b.S x).card ≤ 9-(b.S x).card := by
    rw [← (few_card b f).1,← card_sdiff_of_subset sub]
    exact card_le_card (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _))
  have card := card_sdiff_add_card_inter b.L (b.S x)
  rw [inter_comm] at card
  have lim := width b b.L (filter_subset _ _) x hx
  have le : b.L.card ≤ 9 := (card_le_card (filter_subset _ _)).trans (few_card b f).1.le
  rw [f.side] at lim
  dsimp only [Frame.i,Frame.s] at lim
  dsimp only [Frame.i,Frame.s,Frame.low,Frame.out,Frame.l]
  omega

def incid (d s u : ℕ) := u + nine d*s

lemma sum_high_on (b : Frame) (T : Points) (sub : T ⊆ b.C) :
    (∑ x ∈ T, nine (b.d x)) = (T ∩ b.H).card := by
  have e : (T ∩ b.H) = T.filter (fun x => b.d x = 9) := by
    ext x
    simp only [Frame.H,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩
  rw [e,card_filter]
  rfl

lemma sum_high_edges (b : Frame) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, if b.e x y then nine (b.d y) else 0) = b.u x := by
  rw [e_sum b x hx]
  exact sum_high_on b _ (b.rows x hx).2.1

lemma sum_incidence (b : Frame) :
    (∑ x ∈ b.C, incid (b.d x) (b.s x) (b.u x)) = 9*b.J := by
  have row (x) (hx : x ∈ b.C) :
      b.u x = ∑ z ∈ b.H, if x ∈ b.D z then 1 else 0 := by
    rw [← card_filter]
    have eq : b.D x ∩ b.H = b.H.filter (fun z => x ∈ b.D z) := by
      ext z
      simp only [mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.2,(b.edge x hx z h.1).1⟩,
        fun h => ⟨(b.edge z h.1.1 x h.2).1,h.1⟩⟩
    exact congrArg Finset.card eq
  have col (z) (hz : z ∈ b.H) :
      (∑ x ∈ b.C, if x ∈ b.D z then 1 else 0) = b.t z := by
    rw [← card_filter]
    have e : (b.C.filter fun x => x ∈ b.D z) = b.D z := by
      ext x
      exact ⟨fun h => (mem_filter.mp h).2,
        fun h => mem_filter.mpr ⟨(b.rows z (mem_filter.mp hz).1).2.1 h,h⟩⟩
    exact congrArg Finset.card e
  have ix : (∑ x ∈ b.C, nine (b.d x)*b.s x) = ∑ x ∈ b.H, b.s x := by
    rw [Frame.H,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    unfold nine mark
    split_ifs <;> simp
  rw [show (fun x => incid (b.d x) (b.s x) (b.u x)) =
      (fun x => b.u x + nine (b.d x)*b.s x) from rfl, sum_add_distrib,ix,
    sum_congr rfl row,sum_comm,sum_congr rfl col,← sum_add_distrib]
  rw [mul_comm,Frame.J,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨zc,dz⟩ := mem_filter.mp hz
  have : b.s z + b.t z = b.d z := (b.rows z zc).2.2.1
  omega

lemma high_once (b : Frame) (f : Few b) (x) (hx : x ∈ b.C) :
    b.u x ≤ b.J ∧ b.u x ≤ b.t x ∧
    (b.d x = 9 → b.u x = 0 ∧ 0 < b.J) := by
  refine ⟨card_le_card inter_subset_right,card_le_card inter_subset_left,fun d => ?_⟩
  have h : x ∈ b.H := mem_filter.mpr ⟨hx,d⟩
  exact ⟨card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy =>
    f.apart x h y (mem_inter.mp hy).2 (mem_inter.mp hy).1),card_pos.mpr ⟨x,h⟩⟩

lemma high_action (b : Frame) (x) (z) (hz : z ∈ b.H) :
    (z ∈ b.D x → 0 < b.u x) ∧ (z ∉ b.D x → b.u x < b.J) := by
  refine ⟨fun e => card_pos.mpr ⟨z,mem_inter.mpr ⟨e,hz⟩⟩, fun ne => ?_⟩
  exact card_lt_card ⟨inter_subset_right,fun sub => ne (mem_inter.mp (sub hz)).1⟩

def pay6c : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 3
  | 4 => 6
  | 5 => 10
  | 6 => 10
  | _ => 0

set_option maxHeartbeats 6000000 in
lemma pay6c_valid : PriceOK 6 pay6c 16 := by
  refine ⟨by decide,rfl,by decide,?_,?_⟩
  · rintro _ u v h
    simp only [TwoCase,pay6c] at *
    omega
  · intro P i j k l u v w lo hi minP nb no3 no4 U V W r
    rcases show P = 3 ∨ P = 4 ∨ P = 5 ∨ P = 6 by omega with rfl | rfl | rfl | rfl <;>
      simp [Shallow,smallCard,pay6c] at no3 no4 W r ⊢ <;>
      rcases show l = 0 ∨ l = 1 by omega with rfl | rfl <;> omega

lemma peel_two (b : Frame) (x) (hx : x ∈ b.C) (e : b.g-b.p x = 2) :
    (∑ y ∈ b.C.erase x, (payLow (b.p y - if b.e x y then 2 else 0):ℤ)) ≤ 10 := by
  have drop := (allowed_at b _ (Subset.refl b.C) b.p b.g (low_budget b) x hx).2.2
  rw [e] at drop
  have r := capped b _ (erase_subset _ _) _ _ drop _ _ payLow_valid
  simp only [Frame.e,decide_eq_true_eq,← Nat.cast_sum]
  exact Int.ofNat_le.mpr r

lemma six_profit (b : Frame) (g : b.g = 6) (hit : ∃ z ∈ b.C, b.p z = 6) :
    1 ≤ freq b.C b.p 6 ∧ (∑ y ∈ b.C, b.p y) ≤ 12 := by
  obtain ⟨z,hz,p⟩ := hit
  constructor
  · have s := single_le_sum (f := fun y => mark 6 (b.p y)) (fun _ _ => Nat.zero_le _) hz
    rw [show mark 6 (b.p z) = 1 from if_pos p] at s
    exact s
  · have nb := (allowed_at b _ (Subset.refl b.C) b.p b.g (low_budget b) z hz).2.1
    rw [inter_eq_left.mpr (b.rows z hz).2.1] at nb
    have le : (∑ y ∈ b.C.erase z, b.p y) ≤
        ∑ y ∈ b.C.erase z, if b.e z y then b.p y else 0 := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨ne,yc⟩ := mem_erase.mp hy
      have lim := pair_gain b z y hz yc ne.symm
      simp only [Frame.e,decide_eq_true_eq]
      split_ifs <;> split_ifs at lim <;> omega
    rw [e_sum b z hz] at le
    rw [← sum_erase_add _ _ hz]
    omega

lemma normal_cover (b : Frame) (f : Few b) (m : b.m = 97) (a) (ha : a ∈ b.A) :
    1 ≤ loss (b.d a) + b.gap (b.col a) := by
  by_cases d : b.d a = 8
  · have := f.cap a ha d
    omega
  · have := f.col a ha
    unfold loss
    omega

lemma row_normal (b : Frame) (f : Few b) (m : b.m = 97) (x) (hx : x ∈ b.C) :
    b.ir x ≤ (5+loss (b.d x))*b.s x +
      ∑ y ∈ b.C.erase x, b.over x y * loss (b.d y) := by
  have t : (∑ _a ∈ b.S x, 1) ≤ ∑ a ∈ b.S x, (loss (b.d a) +
      ∑ z ∈ b.col a, loss (b.d z)) :=
    sum_le_sum fun a ha => normal_cover b f m a ((b.rows x hx).1 ha)
  rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib,
      mix_cols b _ (fun z => loss (b.d z))] at t
  change b.s x ≤ b.low x + ∑ y ∈ b.C, b.over x y * loss (b.d y) at t
  rw [← sum_erase_add _ _ hx,
    show b.over x x = b.s x by simp [Frame.over,Frame.i,Frame.s]] at t
  have := (low_split b f x hx).2
  rw [add_mul,mul_comm (loss _)]
  omega

lemma total_low (b : Frame) :
    (∑ x ∈ b.C, b.low x) = ∑ a ∈ b.A, (b.col a).card*loss (b.d a) := by
  have e (a) : (b.col a).card*loss (b.d a) = ∑ _x ∈ b.col a, loss (b.d a) := by
    rw [sum_const,smul_eq_mul]
  simp_rw [e,Frame.col,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (b.rows x hx).1]

def moment9 (B t k : ℕ) : ℤ :=
  (378:ℤ) - 12*B + (2:ℤ)*t*B - ((t*(t+1)*k:ℕ):ℤ)

lemma few_moment (b : Frame) (f : Few b) (t k : ℕ) (ht : t ≤ 2) (hk : b.l ≤ k) :
    moment9 b.B t k ≤ ∑ x ∈ b.C, ∑ y ∈ b.C.erase x, (b.over x y:ℤ) := by
  have h : (∑ a ∈ b.A, ((b.col a).card * loss (b.d a) + 2*t*loss (b.d a))) ≤
      ∑ a ∈ b.A, (6*loss (b.d a) + t*(t+1)*(if b.d a < 8 then 1 else 0)) := by
    refine sum_le_sum fun a ha => ?_
    have ar : ∀ i : Fin 3, ∀ d : Fin 9, (d.val-1)*loss d.val+2*i.val*loss d.val ≤
        6*loss d.val + i.val*(i.val+1)*(if d.val < 8 then 1 else 0) := by decide
    have e : (b.col a).card + 1 = b.d a := by
      simpa only [b.side.2.2] using (b.cols a ha).1
    rw [show (b.col a).card = b.d a-1 by omega]
    exact ar ⟨t,by omega⟩ ⟨b.d a,by have := f.col a ha; omega⟩
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← card_filter,
    ← total_low] at h
  change (∑ x ∈ b.C, b.low x) + 2*t*b.B ≤ 6*b.B + t*(t+1)*b.l at h
  have bound := Nat.mul_le_mul_left (t*(t+1)) hk
  have eq : (∑ x ∈ b.C, (b.ir x + b.low x)) = ∑ x ∈ b.C, 6*b.s x :=
    sum_congr rfl fun x hx => (low_split b f x hx).2
  rw [sum_add_distrib,← mul_sum] at eq
  have ss := (row_totals b).1
  rw [b.side.2.2,one_mul,f.side] at ss
  have := q_identity b
  have := (balances b f).1
  simp only [← Nat.cast_sum]
  change moment9 _ _ _ ≤ ((∑ x ∈ b.C, b.ir x : ℕ):ℤ)
  unfold moment9
  rw [show (2:ℤ)*t*b.B = ((2*t*b.B:ℕ):ℤ) by push_cast; rfl]
  omega

lemma omitted (b : Frame) {T U : Points} (sub : T ⊆ U) {z} (hz : z ∈ U) (out : z ∉ T) :
    b.gap T + loss (b.d z) ≤ b.gap U := by
  have s : insert z T ⊆ U := insert_subset hz sub
  have h := gap_le b s
  rw [Frame.gap,sum_insert out,add_comm] at h
  exact h

lemma omit_pair (b : Frame) {T U : Points} (sub : T ⊆ U)
    {x} (hx : x ∈ U) (nx : x ∉ T) {y} (hy : y ∈ U) (ny : y ∉ T) (ne : x ≠ y) :
    b.gap T + loss (b.d x) + loss (b.d y) ≤ b.gap U := by
  have e : y ∉ insert x T := fun h =>
    (mem_insert.mp h).elim (fun k => ne k.symm) ny
  have h := omitted b (insert_subset hx sub) hy e
  rw [Frame.gap,sum_insert nx,add_comm (loss _)] at h
  exact h

lemma two_rows (b : Frame) (x) (hx : x ∈ b.C) (y) (hy : y ∈ b.C) (ne : x ≠ y) :
    nine (b.d x) + nine (b.d y) ≤ b.J ∧
    loss (b.d x) + loss (b.d y) ≤ b.delta := by
  have sub : ({x,y} : Points) ⊆ b.C := insert_subset hx (singleton_subset_iff.mpr hy)
  have high := sum_le_sum_of_subset (f := fun z => nine (b.d z)) sub
  have low := gap_le b sub
  rw [sum_pair ne,high_rows_count] at high
  rw [Frame.gap,sum_pair ne] at low
  exact ⟨high,low⟩

lemma high_out (b : Frame) (f : Few b) (x) (hx : x ∈ b.H)
    (tiny : b.m + b.delta ≤ 99) :
    b.ext x = 0 ∨ b.S x ⊆ b.L := by
  by_cases h : b.S x ⊆ b.L
  · exact Or.inr h
  obtain ⟨a,hs,miss⟩ := not_subset.mp h
  have xc := (mem_filter.mp hx).1
  have ha := (b.rows x xc).1 hs
  have d : b.d a = 8 :=
    le_antisymm (f.col a ha) (le_of_not_gt fun lt => miss (mem_filter.mpr ⟨ha,lt⟩))
  have g : 1 ≤ (b.col a ∩ b.H).card :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_filter.mpr ⟨xc,hs⟩,hx⟩⟩
  have w := f.cap a ha d
  have dis : Disjoint (b.D x) (b.col a) := disjoint_left.mpr fun y hy h =>
    disjoint_left.mp (b.edge x xc y hy).2.1 hs (mem_filter.mp h).2
  have sub : b.D x ∪ b.col a ⊆ b.C := union_subset (b.rows x xc).2.1 (filter_subset _ _)
  have pay := gap_le b sub
  rw [Frame.gap,sum_union dis] at pay
  change b.ext x + b.gap (b.col a) ≤ b.delta at pay
  exact Or.inl (by omega)

lemma one_normal (b : Frame) (f : Few b) (m : b.m = 97)
    (x) (hx : x ∈ b.C) (full : loss (b.d x) = b.delta) :
    b.A \ b.L ⊆ b.S x := by
  intro a ha
  obtain ⟨aa,al⟩ := mem_sdiff.mp ha
  have d : b.d a = 8 :=
    le_antisymm (f.col a aa) (le_of_not_gt fun lt => al (mem_filter.mpr ⟨aa,lt⟩))
  have z := normal_cover b f m a aa
  rw [d,show loss 8 = 0 from rfl] at z
  by_contra miss
  have h : b.gap (b.col a) + loss (b.d x) ≤ b.delta :=
    omitted b (filter_subset _ _) hx fun e => miss (mem_filter.mp e).2
  omega

lemma one_width (b : Frame) (f : Few b) (m : b.m = 97)
    (x) (hx : x ∈ b.C) (full : loss (b.d x) = b.delta)
    (y) (hy : y ∈ b.C) :
    9 ≤ b.s x + b.l ∧ b.s y ≤ b.over x y + b.l ∧
    (0 < b.u y → x ∉ b.D y) := by
  have inc := one_normal b f m x hx full
  have r := card_le_card inc
  rw [card_sdiff_of_subset (filter_subset _ _),(few_card b f).1] at r
  change 9-b.l ≤ b.s x at r
  have sub : b.S y \ b.S x ⊆ b.L := by
    intro a ha
    obtain ⟨sy,ns⟩ := mem_sdiff.mp ha
    by_contra na
    exact ns (inc (mem_sdiff.mpr ⟨(b.rows y hy).1 sy,na⟩))
  have w := card_le_card sub
  have eq := card_sdiff_add_card_inter (b.S y) (b.S x)
  refine ⟨by omega,
    by dsimp only [Frame.over,Frame.i,Frame.s,Frame.l]; omega,?_⟩
  intro u e
  have h := touch_low b f y hy u
  have z : loss (b.d x) ≤ b.ext y := loss_le b e
  obtain ⟨a,ha⟩ := card_pos.mp (b.rows y hy).2.2.2.1
  have n := disjoint_left.mp (b.edge y hy x e).2.1 ha
  have lt := (mem_filter.mp (sub (mem_sdiff.mpr ⟨ha,n⟩))).2
  have : loss (b.d a) ≤ b.low y := loss_le b ha
  unfold loss at *
  omega

lemma two_normal (b : Frame) (f : Few b) (m : b.m = 97)
    (x) (hx : x ∈ b.C) (y) (hy : y ∈ b.C) (ne : x ≠ y)
    (full : loss (b.d x) + loss (b.d y) = b.delta) :
    9+b.over x y ≤ b.s x + b.s y + b.l := by
  have sub : b.A \ b.L ⊆ b.S y ∪ b.S x := by
    intro a ha
    obtain ⟨aa,al⟩ := mem_sdiff.mp ha
    have d : b.d a = 8 :=
      le_antisymm (f.col a aa) (le_of_not_gt fun lt => al (mem_filter.mpr ⟨aa,lt⟩))
    have z := normal_cover b f m a aa
    rw [d,show loss 8 = 0 from rfl] at z
    by_contra miss
    have h : b.gap (b.col a) + loss (b.d x) + loss (b.d y) ≤ b.delta :=
      omit_pair b (filter_subset _ _) hx (fun e => miss (mem_union.mpr (.inr (mem_filter.mp e).2)))
        hy (fun e => miss (mem_union.mpr (.inl (mem_filter.mp e).2))) ne
    omega
  have n := card_le_card sub
  rw [card_sdiff_of_subset (filter_subset _ _),(few_card b f).1] at n
  change 9-b.l ≤ (b.S y ∪ b.S x).card at n
  have eq := card_union_add_card_inter (b.S y) (b.S x)
  dsimp only [Frame.over,Frame.i,Frame.s]
  omega

lemma missed_columns (b : Frame) (x) :
    (b.L \ b.S x).card ≤ b.out x := by
  have e : ((b.A \ b.S x).filter fun z => b.d z < 8) = b.L \ b.S x := by
    ext z
    simp only [Frame.L,mem_filter,mem_sdiff]
    tauto
  rw [← e]
  exact (gap_squeeze b _).1

lemma common_limits (b : Frame) (f : Few b) (x) (hx : x ∈ b.C)
    (y) (hy : y ∈ b.C) :
    (b.s x + b.s y ≤ 9 + b.over x y ∧ b.over x y ≤ min (b.s x) (b.s y)) ∧
    (b.s x + b.s y + b.l ≤ 9 + b.over x y + b.low x + b.low y) ∧
    b.over x y + b.l ≤ b.s y + b.low x + b.out y := by
  have a : (b.S y ∪ b.S x).card ≤ 9 :=
    (card_le_card (union_subset (b.rows y hy).1 (b.rows x hx).1)).trans (few_card b f).1.le
  have u := card_union_add_card_inter (b.S y) (b.S x)
  have w := card_sdiff_add_card_inter (b.S y) (b.S x)
  have ix : (b.S x ∩ b.L).card ≤ b.low x := (low_sizes b f x hx).1
  have iy : (b.S y ∩ b.L).card ≤ b.low y := (low_sizes b f y hy).1
  have sub : b.S y ∪ b.S x ⊆ (b.A \ b.L) ∪ (b.S x ∩ b.L) ∪ (b.S y ∩ b.L) := by
    intro z hz
    by_cases h : z ∈ b.L
    · rcases mem_union.mp hz with j | j
      · exact mem_union.mpr (.inr (mem_inter.mpr ⟨j,h⟩))
      · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_inter.mpr ⟨j,h⟩))))
    · have za := union_subset (b.rows y hy).1 (b.rows x hx).1 hz
      exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_sdiff.mpr ⟨za,h⟩))))
  have other : b.L ⊆ (b.S y \ b.S x) ∪ (b.S x ∩ b.L) ∪ (b.L \ b.S y) := by
    intro z hz
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have triple {A B C T : Points} (h : T ⊆ A ∪ B ∪ C) :
      T.card ≤ A.card + B.card + C.card :=
    (card_le_card h).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have p := triple sub
  have q := triple other
  rw [card_sdiff_of_subset (filter_subset _ _),(few_card b f).1] at p
  change (b.S y ∪ b.S x).card ≤ 9-b.L.card+(b.S x ∩ b.L).card+(b.S y ∩ b.L).card at p
  have le : b.L.card ≤ 9 := (card_le_card (filter_subset _ _)).trans (few_card b f).1.le
  have := missed_columns b y
  refine ⟨⟨?_,le_min (card_le_card inter_subset_right) (card_le_card inter_subset_left)⟩,?_,?_⟩ <;>
    dsimp only [Frame.over,Frame.i,Frame.s,Frame.l] <;> omega

/- Additional choices among the centers of maximum neighborhood weight.
   If no loss remains, the other two nines share the fewest neighbors.
   In the case of two remaining units of loss, prefer to leave a six.
   For ties minimize the sum of loss times the number of high neighbors
   over the remaining rows. -/
structure Chosen (b : Frame) : Prop where
  few : Few b
  twins : b.delta = 0 → b.J = 2 →
    ∀ x ∈ b.H, ∀ y ∈ b.H, x ≠ y → b.over x y + (b.D x ∩ b.D y).card ≤ b.s x
  short : b.delta = 2 → (∀ y ∈ b.Y, b.d y = 7) →
    ∀ x ∈ b.H, ∀ a ∈ b.L \ b.S x, b.d a = 7
  forbid : b.m + b.delta = 99 → (∀ y ∈ b.Y, b.d y = 7) →
    (b.m = 97 ∨ ∃ y ∈ b.Y, 0 < b.u y) →
    ∀ x ∈ b.C, b.d x = 8 → b.u x ≠ 2

structure Params where
  m : ℕ
  j : ℕ
  g : ℕ
  a : ℕ
  k : ℕ
  low : ℕ
  u : ℕ
  six : ℕ
  t : ℕ

abbrev Params.B (p : Params) := 98+p.g-p.m
abbrev Params.D (p : Params) := 103+p.j-p.m-p.g

def BySix (b : Frame) := ∃ x ∈ b.C, b.p x = 6

structure Fits (b : Frame) (p : Params) : Prop where
  center : Chosen b
  m : b.m = p.m
  j : b.J = p.j
  g : b.g = p.g
  le : p.a ≤ b.l
  hi : b.l ≤ p.k
  t : p.t ≤ 2
  rows : p.low ≠ 0 → ∀ y ∈ b.Y, b.d y = p.low
  tag : p.u ≠ 3 → b.delta = 1 ∧ p.m = 98 ∧ ∀ y ∈ b.Y, b.u y = p.u
  hit : p.six = 1 → BySix b ∧ b.g = 6
  miss : p.six = 0 → ¬ BySix b

lemma Fits.f {b : Frame} {p : Params} (h : Fits b p) : Few b := h.center.few

lemma Fits.B {b : Frame} {p : Params} (h : Fits b p) : b.B = p.B := by
  have := (balances b h.f).1
  unfold Params.B
  rw [← h.m,← h.g]
  omega

lemma Fits.D {b : Frame} {p : Params} (h : Fits b p) : b.delta = p.D := by
  have := (balances b h.f).2
  unfold Params.D
  rw [← h.m,← h.g,← h.j]
  omega

lemma Fits.seven {b : Frame} {p : Params} (h : Fits b p) (e : p.low = 7) :
    ∀ y ∈ b.Y, b.d y = 7 :=
  fun y hy => (h.rows (by omega) y hy).trans e

lemma Fits.witness {b : Frame} {p : Params} (h : Fits b p) (e : p.u ≠ 3) :
    ∃ y ∈ b.Y, b.u y = p.u := by
  obtain ⟨one,_,all⟩ := h.tag e
  have r : b.delta ≤ 5*b.Y.card := (gap_squeeze b _).2
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < b.Y.card by omega)
  exact ⟨y,hy,all y hy⟩

lemma zero_mode (b : Frame) (p : Params) (h : Fits b p) (u : p.u = 0)
    (x) (hx : x ∈ b.C) (pos : 0 < b.u x) : b.low x = 0 := by
  obtain ⟨z,adj,zh⟩ := high_neighbor b x pos
  have no : b.ext z = 0 := by
    refine sum_eq_zero fun y hy => ?_
    have yc := (b.rows z (mem_filter.mp zh).1).2.1 hy
    by_cases low : b.d y < 8
    · have value := (h.tag (by omega)).2.2 y (mem_filter.mpr ⟨yc,low⟩)
      have := (high_action b y z zh).1 (b.edge z (mem_filter.mp zh).1 y hy).1
      omega
    · unfold loss
      omega
  have := (edge_low b x hx z adj).1
  have := (high_miss b h.f z zh).1
  omega

lemma two_mode (b : Frame) (p : Params) (h : Fits b p) (u : p.u = 2)
    (x) (hx : x ∈ b.H) : b.S x ⊆ b.L ∧ b.out x ≤ 1 := by
  obtain ⟨one,m,_⟩ := h.tag (by omega)
  obtain ⟨y,hy,n⟩ := h.witness (by omega)
  have := h.f.j
  have adj : y ∈ b.D x := by
    by_contra miss
    have ne : x ∉ b.D y := fun e => miss (b.edge y (mem_filter.mp hy).1 x e).1
    have := (high_action b y x hx).2 ne
    omega
  have ly : 1 ≤ loss (b.d y) := by
    have := (mem_filter.mp hy).2
    unfold loss
    omega
  have gt : 1 ≤ b.ext x := ly.trans (loss_le b adj)
  have z := high_out b h.f x hx (by rw [h.m]; omega)
  have r := high_miss b h.f x hx
  exact ⟨z.resolve_left (by omega),by omega⟩

lemma blind_limit (b : Frame) (p : Params) (h : Fits b p)
    (mode : p.m = 97 ∧ p.D = 2 ∧ p.low = 7) (x) (hx : x ∈ b.H) :
    b.out x ≤ p.k - b.s x := by
  obtain ⟨m,two,sevens⟩ := mode
  have d := h.D.trans two
  rcases high_out b h.f x hx (by rw [h.m]; omega) with z | sub
  · have := (high_miss b h.f x hx).1
    omega
  · have eq : ((b.A \ b.S x).filter fun z => b.d z < 8) = b.L \ b.S x := by
      ext z
      simp only [Frame.L,mem_filter,mem_sdiff]
      tauto
    have pay : b.out x = ∑ _y ∈ b.L \ b.S x, 1 := by
      rw [Frame.out,gap_low,eq]
      refine sum_congr rfl fun y hy => ?_
      rw [h.center.short d (h.seven sevens) x hx y hy]
      rfl
    rw [pay,sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset sub]
    exact Nat.sub_le_sub_right h.hi _

def behind (k d s : ℕ) := nine d * (k-s)

lemma blind_touch (b : Frame) (p : Params) (h : Fits b p)
    (mode : p.m = 97 ∧ p.D = 2 ∧ p.low = 7) (x) (hx : x ∈ b.C) :
    b.u x * b.low x ≤
      ∑ y ∈ b.C.erase x, if b.e x y then behind p.k (b.d y) (b.s y) else 0 := by
  rw [e_sum b x hx]
  have pay : (∑ _y ∈ b.D x ∩ b.H, b.low x) ≤ ∑ y ∈ b.D x ∩ b.H, (p.k - b.s y) := by
    refine sum_le_sum fun y hy => ?_
    obtain ⟨e,yy⟩ := mem_inter.mp hy
    exact (edge_low b x hx y e).1.trans (blind_limit b p h mode y yy)
  have cut : b.D x ∩ b.H = (b.D x).filter fun y => b.d y = 9 := by
    ext y
    simp only [Frame.H,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(b.rows x hx).2.1 h.1,h.2⟩⟩
  rw [sum_const,smul_eq_mul] at pay
  refine pay.trans_eq ?_
  rw [cut,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  simp [behind,nine,mark,ite_mul]

lemma two_overlap (b : Frame) (p : Params) (h : Fits b p) (e : p.u = 2)
    (x) (hx : x ∈ b.H) (y) (hy : y ∈ b.C) :
    (b.d y = 9 → max (b.s x) (b.s y) ≤ b.over x y + 1) ∧
    (0 < b.u y → b.over x y ≤ 1) := by
  obtain ⟨sx,ex⟩ := two_mode b p h e x hx
  constructor
  · intro d
    obtain ⟨sy,ey⟩ := two_mode b p h e y (mem_filter.mpr ⟨hy,d⟩)
    have one := (card_le_card (sdiff_subset_sdiff sy (Subset.refl (b.S x)))).trans
      ((missed_columns b x).trans ex)
    have two := (card_le_card (sdiff_subset_sdiff sx (Subset.refl (b.S y)))).trans
      ((missed_columns b y).trans ey)
    have a := card_sdiff_add_card_inter (b.S y) (b.S x)
    have c := card_sdiff_add_card_inter (b.S x) (b.S y)
    rw [inter_comm] at c
    dsimp only [Frame.over,Frame.i,Frame.s]
    omega
  · intro u
    have r := touch_low b h.f y hy u
    have := (h.tag (by omega)).1
    have n : b.over x y ≤ b.i b.L y :=
      card_le_card (inter_subset_inter (Subset.refl _) sx)
    have := (low_sizes b h.f y hy).1
    omega

lemma twin_pair (b : Frame) (j : b.J = 2) (x) (hx : x ∈ b.H) :
    ∃ y ∈ b.H, x ≠ y ∧ b.H = {x,y} := by
  obtain ⟨r,s,ne,e⟩ := card_eq_two.mp j
  rw [e] at hx ⊢
  rcases mem_insert.mp hx with t | t
  · subst x
    exact ⟨s,by simp,ne,rfl⟩
  · have := mem_singleton.mp t
    subst x
    exact ⟨r,by simp,ne.symm,by rw [pair_comm]⟩

lemma twin_count (b : Frame) (j : b.J = 2)
    (x y) (pair : b.H = {x,y}) :
    (∑ z ∈ b.C, mark 2 (b.u z)) = (b.D x ∩ b.D y).card := by
  have xc : x ∈ b.C :=
    (mem_filter.mp (show x ∈ b.H by rw [pair]; simp)).1
  have yc : y ∈ b.C :=
    (mem_filter.mp (show y ∈ b.H by rw [pair]; simp)).1
  have eq : (b.C.filter fun z => b.u z = 2) = b.D x ∩ b.D y := by
    ext z
    constructor
    · intro hz
      obtain ⟨zc,two⟩ := mem_filter.mp hz
      have sub : b.H ⊆ b.D z := by
        have h : b.D z ∩ b.H = b.H :=
          eq_of_subset_of_card_le inter_subset_right (j.trans two.symm).le
        exact inter_eq_right.mp h
      rw [pair] at sub
      exact mem_inter.mpr ⟨(b.edge z zc x (sub (by simp))).1,
        (b.edge z zc y (sub (by simp))).1⟩
    · intro h
      obtain ⟨zx,zy⟩ := mem_inter.mp h
      have sub : b.H ⊆ b.D z := by
        rw [pair]
        exact insert_subset (b.edge x xc z zx).1
          (singleton_subset_iff.mpr (b.edge y yc z zy).1)
      refine mem_filter.mpr ⟨(b.rows x xc).2.1 zx,?_⟩
      rw [Frame.u,inter_eq_right.mpr sub]
      exact j
  rw [← eq,card_filter]
  rfl

lemma sum_twins (b : Frame) (x y) (ne : x ≠ y) (pair : b.H = {x,y})
    (q : Fin 25 → ℕ) :
    (∑ z ∈ b.C, nine (b.d z) * q z) = q x + q y := by
  have a : (∑ z ∈ b.C, nine (b.d z) * q z) = ∑ z ∈ b.H, q z := by
    rw [Frame.H,sum_filter]
    refine sum_congr rfl fun z _ => ?_
    simp [nine,mark,ite_mul]
  rw [a,pair,sum_pair ne]

lemma twin_upper (b : Frame) (c : Chosen b) (d : b.delta = 0) (j : b.J = 2)
    (x) (hx : x ∈ b.H) :
    (∑ z ∈ b.C.erase x, (mark 2 (b.u z) + nine (b.d z)*b.over x z)) ≤ b.s x := by
  obtain ⟨y,hy,ne,pair⟩ := twin_pair b j x hx
  obtain ⟨xc,dx⟩ := mem_filter.mp hx
  have h := c.twins d j x hx y hy ne
  have r := twin_count b j x y pair
  have q := sum_twins b x y ne pair (b.over x)
  rw [← sum_erase_add _ _ xc] at r q
  simp only [dx,show nine 9 = 1 from rfl,one_mul] at q
  rw [sum_add_distrib]
  omega

lemma twin_sparse (b : Frame) (c : Chosen b) (d : b.delta = 0) (j : b.J = 2)
    (x) (hx : x ∈ b.C) (u : b.u x = 2) :
    (∑ z ∈ b.C.erase x, (nine (b.d z)*b.s z + 2*mark 2 (b.u z))) ≤ 2*(8-b.s x) := by
  obtain ⟨y,z,ne,pair⟩ := card_eq_two.mp j
  have hy : y ∈ b.H := by rw [pair]; simp
  have hz : z ∈ b.H := by rw [pair]; simp
  have adj (a) (ha : a ∈ b.H) : a ∈ b.D x := by
    by_contra miss
    have := (high_action b x a ha).2 miss
    omega
  have dis := disjoint_union_right.mpr
    ⟨(b.edge x hx z (adj z hz)).2.1,(b.edge x hx y (adj y hy)).2.1⟩
  have lim := card_le_card (union_subset (b.rows x hx).1
    (union_subset (b.rows z (mem_filter.mp hz).1).1 (b.rows y (mem_filter.mp hy).1).1))
  rw [card_union_of_disjoint dis,(few_card b c.few).1] at lim
  have e := card_union_add_card_inter (b.S z) (b.S y)
  have a := c.twins d j y hy z hz ne
  have r := c.twins d j z hz y hy ne.symm
  rw [show b.over z y = b.over y z from congrArg Finset.card (inter_comm _ _),
    inter_comm (b.D z)] at r
  change b.s x + (b.S z ∪ b.S y).card ≤ 9 at lim
  change (b.S z ∪ b.S y).card + b.over y z = b.s z + b.s y at e
  have n := twin_count b j y z pair
  have q := sum_twins b y z ne pair b.s
  rw [← sum_erase_add _ _ hx] at n q
  rw [u,show mark 2 2 = 1 from rfl] at n
  rw [sum_add_distrib,← mul_sum]
  omega

/- Each row assigns a signed price to each equality and a
   nonnegative price to each upper bound. An inapplicable bound
   receives zero price. -/
structure Margin where
  high : ℤ
  hits : ℤ
  adj : ℤ
  large : ℕ
  small : ℕ
  weight : ℕ
  touch : ℕ
  normal : ℕ
  hip : ℕ
  near : ℕ
  zero : ℕ
  pair : ℕ
  sparse : ℕ
  six : ℕ
  all : ℕ
  mass : ℕ
  other : ℕ
  peel : ℕ

def activePrice (q : Prop) [Decidable q] (r : ℕ) : ℤ :=
  if q then (r:ℤ) else 0

lemma apply_price (q : Prop) [Decidable q] (r : ℕ) {x y : ℤ} (h : q → x ≤ y) :
    activePrice q r*x ≤ activePrice q r*y := by
  by_cases a : q
  · rw [activePrice,if_pos a]
    exact mul_le_mul_of_nonneg_left (h a) (Int.natCast_nonneg r)
  · simp [activePrice,a]

def incidentFace (d s u : ℕ) (e : Bool) (a : Margin) :=
  a.high*nine d + a.hits*incid d s u + a.adj*((if e then nine d else 0 : ℕ):ℤ)

def incidentCap (p : Params) (d s u : ℕ) (a : Margin) :=
  a.high*((p.j:ℤ)-nine d) + a.hits*(9*(p.j:ℤ)-incid d s u) + a.adj*u

lemma incident_bound (b : Frame) (p : Params) (h : Fits b p)
    (x) (hx : x ∈ b.C) (a : Margin) :
    (∑ y ∈ b.C.erase x, incidentFace (b.d y) (b.s y) (b.u y) (b.e x y) a) ≤
      incidentCap p (b.d x) (b.s x) (b.u x) a := by
  have one := high_rows_count b
  have two := sum_incidence b
  rw [← sum_erase_add _ _ hx,h.j] at one two
  have e : (∑ y ∈ b.C.erase x, (nine (b.d y):ℤ)) =
      (p.j:ℤ)-nine (b.d x) := by rw [← Nat.cast_sum]; omega
  have f : (∑ y ∈ b.C.erase x, (incid (b.d y) (b.s y) (b.u y):ℤ)) =
      9*(p.j:ℤ)-incid (b.d x) (b.s x) (b.u x) := by rw [← Nat.cast_sum]; omega
  simp only [incidentFace,incidentCap,sum_add_distrib,← mul_sum,e,f,← Nat.cast_sum,
    sum_high_edges b x hx,le_refl]

def nearFace (p : Params) (d u f i : ℕ) (e : Bool) (a : Margin) : ℤ :=
  let v : ℤ := (i:ℤ) - ((if e then loss f else 0 : ℕ):ℤ)
  (a.large:ℤ)*i + (a.small:ℤ)*(-(i:ℤ)) +
  activePrice (d = 9 ∨ d = 8) a.weight*v +
  activePrice (0 < u) a.touch*(-v) +
  activePrice (p.m = 97) a.normal*((i:ℤ)-((i*loss f:ℕ):ℤ))

def nearCap (p : Params) (d s u : ℕ) (a : Margin) : ℤ :=
  let z := max (s+p.a-9) (p.B-5*(9-s))
  let v := min p.B (min (5*s) (p.B+s-p.a))
  let w : ℤ := if d = 9 then 6*(s:ℤ)-p.B else 6*(s:ℤ)+p.m-97-u
  (a.large:ℤ)*(6*(s:ℤ)-z) + (a.small:ℤ)*((v:ℤ)-6*s) +
  activePrice (d = 9 ∨ d = 8) a.weight*w +
  activePrice (0 < u) a.touch*((p.D:ℤ)-6*s) +
  activePrice (p.m = 97) a.normal*(((5+loss d)*s:ℕ):ℤ)

lemma near_bound (b : Frame) (p : Params) (h : Fits b p)
    (x) (hx : x ∈ b.C) (a : Margin) :
    (∑ y ∈ b.C.erase x,
      nearFace p (b.d x) (b.u x) (b.d y) (b.over x y) (b.e x y) a) ≤
      nearCap p (b.d x) (b.s x) (b.u x) a := by
  have r := low_split b h.f x hx
  have s := low_sizes b h.f x hx
  have := h.B
  have := h.le
  have := h.hi
  have ir : (∑ y ∈ b.C.erase x, (b.over x y:ℤ)) = b.ir x := by rw [← Nat.cast_sum]
  have eg : (∑ y ∈ b.C.erase x, ((if b.e x y then loss (b.d y) else 0 : ℕ):ℤ)) =
      b.ext x := by rw [← Nat.cast_sum,e_sum b x hx]
  simp only [nearFace,nearCap,sum_add_distrib,← mul_sum,sum_neg_distrib,sum_sub_distrib,
    ir,eg]
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
  · exact mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
  · exact mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
  · apply apply_price
    intro hd
    have := h.m
    rcases hd with eq | eq
    · have := h.f.best x (mem_filter.mpr ⟨hx,eq⟩)
      rw [if_pos eq]
      omega
    · have := h.f.normal x hx eq
      rw [if_neg (show b.d x ≠ 9 by omega)]
      omega
  · apply apply_price
    intro pos
    have := touch_low b h.f x hx pos
    have := h.D
    omega
  · apply apply_price
    intro m
    have := row_normal b h.f (h.m.trans m) x hx
    rw [← Nat.cast_sum]
    omega

def narrowFace (p : Params) (d u f s v i : ℕ) (e : Bool) (a : Margin) : ℤ :=
  let mode := p.m = 97 ∧ p.D = 2 ∧ p.low = 7
  activePrice (mode ∧ d = 9) a.hip*i +
  activePrice (mode ∧ 0 < u) a.near*
    (-((u:ℤ)*i)-((if e then behind p.k f s else 0 : ℕ):ℤ)) +
  activePrice (p.u = 0 ∧ 0 < u) a.zero*(-(i:ℤ)) +
  activePrice (p.D = 0 ∧ p.j = 2 ∧ d = 9) a.pair*((mark 2 v + nine f*i:ℕ):ℤ) +
  activePrice (p.D = 0 ∧ p.j = 2 ∧ u = 2) a.sparse*((nine f*s + 2*mark 2 v:ℕ):ℤ)

def narrowCap (p : Params) (d s u : ℕ) (a : Margin) : ℤ :=
  let mode := p.m = 97 ∧ p.D = 2 ∧ p.low = 7
  activePrice (mode ∧ d = 9) a.hip*(6*(s:ℤ)-p.B+((p.k-s:ℕ):ℤ)) +
  activePrice (mode ∧ 0 < u) a.near*(-((u:ℤ)*(6*(s:ℤ)))) +
  activePrice (p.u = 0 ∧ 0 < u) a.zero*(-(6*(s:ℤ))) +
  activePrice (p.D = 0 ∧ p.j = 2 ∧ d = 9) a.pair*s +
  activePrice (p.D = 0 ∧ p.j = 2 ∧ u = 2) a.sparse*((2*(8-s):ℕ):ℤ)

lemma narrow_bound (b : Frame) (p : Params) (h : Fits b p)
    (x) (hx : x ∈ b.C) (a : Margin) :
    (∑ y ∈ b.C.erase x, narrowFace p (b.d x) (b.u x) (b.d y) (b.s y) (b.u y)
      (b.over x y) (b.e x y) a) ≤ narrowCap p (b.d x) (b.s x) (b.u x) a := by
  have r := low_split b h.f x hx
  have ir : (∑ y ∈ b.C.erase x, (b.over x y:ℤ)) = b.ir x := by rw [← Nat.cast_sum]
  simp only [narrowFace,narrowCap,sum_add_distrib,← mul_sum,sum_neg_distrib,
    sum_sub_distrib,ir]
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
  · apply apply_price
    rintro ⟨mode,eq⟩
    have := blind_limit b p h mode x (mem_filter.mpr ⟨hx,eq⟩)
    have := h.B
    omega
  · apply apply_price
    rintro ⟨mode,_⟩
    have bound := Int.ofNat_le.mpr (blind_touch b p h mode x hx)
    have rel := congrArg (fun z : ℕ => ((b.u x*z:ℕ):ℤ)) r.2
    rw [← Nat.cast_sum]
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,mul_add] at bound rel
    omega
  · apply apply_price
    rintro ⟨u,pos⟩
    have := zero_mode b p h u x hx pos
    omega
  · apply apply_price
    rintro ⟨z,two,eq⟩
    rw [← Nat.cast_sum]
    exact Int.ofNat_le.mpr
      (twin_upper b h.center (h.D.trans z) (h.j.trans two) x (mem_filter.mpr ⟨hx,eq⟩))
  · apply apply_price
    rintro ⟨z,two,eq⟩
    rw [← Nat.cast_sum]
    exact Int.ofNat_le.mpr
      (twin_sparse b h.center (h.D.trans z) (h.j.trans two) x hx eq)

def gainFace (p : Params) (v w : ℕ) (e : Bool) (a : Margin) :=
  activePrice (p.six = 1) a.six*(-(mark 6 w:ℤ)) +
  activePrice (p.six = 1) a.all*w +
  activePrice (p.g = 5) a.mass*pay5b w +
  activePrice (p.g = 6) a.mass*pay6b w +
  activePrice (p.g = 6) a.other*pay6c w +
  activePrice (p.g-v = 2) a.peel*payLow (w - if e then 2 else 0)

def gainCap (p : Params) (v : ℕ) (a : Margin) :=
  activePrice (p.six = 1) a.six*((mark 6 v:ℤ)-1) +
  activePrice (p.six = 1) a.all*((12:ℤ)-v) +
  activePrice (p.g = 5) a.mass*((19:ℤ)-pay5b v) +
  activePrice (p.g = 6) a.mass*((350:ℤ)-pay6b v) +
  activePrice (p.g = 6) a.other*((16:ℤ)-pay6c v) +
  activePrice (p.g-v = 2) a.peel*10

lemma gain_bound (b : Frame) (p : Params) (h : Fits b p)
    (x) (hx : x ∈ b.C) (a : Margin) :
    (∑ y ∈ b.C.erase x, gainFace p (b.p x) (b.p y) (b.e x y) a) ≤
      gainCap p (b.p x) a := by
  simp only [gainFace,gainCap,sum_add_distrib,← mul_sum,sum_neg_distrib]
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
  · apply apply_price
    intro eq
    have r := (six_profit b (h.hit eq).2 (h.hit eq).1).1
    rw [freq,← sum_erase_add _ _ hx] at r
    rw [← Nat.cast_sum]
    omega
  · apply apply_price
    intro eq
    have r := (six_profit b (h.hit eq).2 (h.hit eq).1).2
    rw [← sum_erase_add _ _ hx] at r
    rw [← Nat.cast_sum]
    omega
  · exact apply_price _ _ fun eq => pay_other b 5 (h.g.trans eq) _ _ pay5b_valid x hx
  · exact apply_price _ _ fun eq => pay_other b 6 (h.g.trans eq) _ _ pay6b_valid x hx
  · exact apply_price _ _ fun eq => pay_other b 6 (h.g.trans eq) _ _ pay6c_valid x hx
  · exact apply_price _ _ fun eq => peel_two b x hx (by rwa [h.g])

def charge9 (p : Params) (d s u f z v i : ℕ) (e : Bool) (r : Rates) (a : Margin) :=
  face 9 p.g d s f z i e r + incidentFace f z v e a +
  nearFace p d u f i e a + narrowFace p d u f z v i e a +
  gainFace p (minor d s) (minor f z) e a

def budget9 (p : Params) (d s u : ℕ) (r : Rates) (a : Margin) :=
  credit 9 p.m p.g d s r + incidentCap p d s u a +
  nearCap p d s u a + narrowCap p d s u a + gainCap p (minor d s) a

lemma charge_limit (b : Frame) (p : Params) (h : Fits b p)
    (x) (hx : x ∈ b.C) (r : Rates) (a : Margin) :
    (∑ y ∈ b.C.erase x, charge9 p (b.d x) (b.s x) (b.u x) (b.d y) (b.s y) (b.u y)
      (b.over x y) (b.e x y) r a) ≤ budget9 p (b.d x) (b.s x) (b.u x) r a := by
  have e := credit_bound b b.g le_rfl x hx r
  rw [h.f.side,h.m,h.g] at e
  simp only [charge9,budget9,sum_add_distrib]
  exact add_le_add (add_le_add (add_le_add (add_le_add e (incident_bound b p h x hx a))
    (near_bound b p h x hx a)) (narrow_bound b p h x hx a)) (gain_bound b p h x hx a)

structure Ledger where
  d : ℤ
  s : ℤ
  high : ℤ
  hits : ℤ
  moment : ℕ

def net9 (p : Params) (v : Ledger) (d s u : ℕ) :=
  let w := p.m-(26+p.g)
  v.d*(15*(d:ℤ)-(2*(p.m:ℤ)-w-9)) + v.s*(15*(s:ℤ)-((w:ℤ)-9)) +
  v.high*(15*(nine d:ℤ)-p.j) + v.hits*(15*(incid d s u:ℤ)-9*p.j) +
  (v.moment:ℤ)*moment9 p.B p.t p.k

def transfer (v : Ledger) (i : ℕ) := 15*(v.moment:ℤ)*i

set_option maxHeartbeats 650000 in
lemma total_net (b : Frame) (p : Params) (h : Fits b p) (v : Ledger) :
    (∑ x ∈ b.C, net9 p v (b.d x) (b.s x) (b.u x)) ≤
      ∑ x ∈ b.C, ∑ y ∈ b.C.erase x, transfer v (b.over x y) := by
  have nc : (b.C.card:ℤ) = 15 := by rw [(few_card b h.f).2]; rfl
  have one : (∑ x ∈ b.C, (nine (b.d x):ℤ)) = p.j := by
    rw [← Nat.cast_sum,high_rows_count,h.j]
  have two : (∑ x ∈ b.C, (incid (b.d x) (b.s x) (b.u x):ℤ)) = 9*(p.j:ℤ) := by
    rw [← Nat.cast_sum,sum_incidence,h.j,Nat.cast_mul]
    rfl
  have mo := few_moment b h.f p.t p.k h.t h.hi
  rw [h.B] at mo
  have pay := mul_le_mul_of_nonneg_left mo
    (mul_nonneg (show (0:ℤ) ≤ 15 by decide) (Int.natCast_nonneg v.moment))
  obtain ⟨ds,ss⟩ := total_degrees b
  have w : p.m-(26+p.g) = b.w := by rw [← h.g,← h.m,q_identity]
  rw [h.m,h.f.side] at ds
  rw [h.f.side] at ss
  simp only [net9,transfer,sum_add_distrib,sum_sub_distrib,← mul_sum,
    sum_const,nsmul_eq_mul,nc,w,one,two,ds,ss,Nat.cast_ofNat]
  linarith only [pay]

lemma price_clash (b : Frame) (p : Params) (h : Fits b p) (v : Ledger)
    (val : Fin 25 → ℤ) (cost : Fin 25 → Fin 25 → ℤ)
    (row : ∀ x ∈ b.C, (∑ y ∈ b.C.erase x, cost x y) + 14*val x <
      net9 p v (b.d x) (b.s x) (b.u x))
    (pair : ∀ x ∈ b.C, ∀ y ∈ b.C, x ≠ y →
      0 ≤ (cost x y + val x - transfer v (b.over x y)) +
          (cost y x + val y - transfer v (b.over y x))) : False := by
  have lo : 0 < b.C.card := by rw [(few_card b h.f).2]; decide
  have sr := sum_lt_sum_of_nonempty (card_pos.mp lo) row
  have sp := sum_pairs b.C
    (fun x y => cost x y + val x - transfer v (b.over x y)) pair
  have vs : (∑ x ∈ b.C, ((b.C.erase x).card:ℤ) * val x) =
      ∑ x ∈ b.C, 14*val x := by
    refine sum_congr rfl fun x hx => ?_
    rw [(deleted b x hx).1,h.f.side]
    rfl
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,vs] at sp sr
  have hi := total_net b p h v
  omega

structure Ticket where
  d : ℕ
  s : ℕ
  u : ℕ
  off : ℤ
  r : Rates
  a : Margin

abbrev Ticket.t (x : Ticket) := x.d-x.s
abbrev Ticket.p (x : Ticket) := minor x.d x.s

def admissible (p : Params) (d s u : ℕ) : Prop :=
  3 ≤ d ∧ 1 ≤ s ∧ s ≤ d ∧ (s = d ↔ s = 9) ∧ minor d s ≤ p.g ∧
  loss d ≤ p.D ∧ u ≤ p.j ∧ u ≤ d-s ∧
  (d = 9 → u = 0 ∧ 0 < p.j ∧ p.a ≤ s+p.D) ∧
  (d = 8 → u+97 ≤ p.m+p.D) ∧
  (0 < u → s+p.a ≤ 9+p.D) ∧
  (d < 8 → (p.low ≠ 0 → d = p.low) ∧ (p.u ≠ 3 → u = p.u)) ∧
  (p.six = 0 → minor d s ≠ 6) ∧
  (p.m = 97 → d < 8 → loss d = p.D → 9 ≤ s+p.k) ∧
  (d = 8 → p.low = 7 → p.m + p.D = 99 → p.m = 97 ∨ p.u = 1 ∨ p.u = 2 → u ≠ 2)

set_option synthInstance.maxSize 512 in
instance (p : Params) (d s u : ℕ) : Decidable (admissible p d s u) := by
  unfold admissible
  infer_instance

def listed (p : Params) : List (ℕ × ℕ × ℕ) :=
  ((List.range 10).flatMap fun d => (List.range 10).flatMap fun s =>
    (List.range 3).map fun u => (d,s,u)).filter fun t =>
      decide (admissible p t.1 t.2.1 t.2.2)

lemma valid_type (b : Frame) (p : Params) (h : Fits b p) (x) (hx : x ∈ b.C) :
    (b.d x,b.s x,b.u x) ∈ listed p := by
  have f := h.f
  have hi := b.limit x
  have st : b.s x + b.t x = b.d x := (b.rows x hx).2.2.1
  obtain ⟨uj,ut,only⟩ := high_once b f x hx
  have tj := f.j
  have l := h.le
  have k := h.hi
  have m := h.m
  have dd := h.D
  have j := h.j
  have a := low_sizes b f x hx
  have n : b.d x = 8 → b.u x+97 ≤ p.m+p.D := by
    intro dx
    by_cases pos : 0 < b.u x
    · have := touch_low b f x hx pos
      have := f.normal x hx dx
      omega
    · have := b.lo
      omega
  refine List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩
  · exact List.mem_flatMap.mpr ⟨b.d x,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨b.s x,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨b.u x,List.mem_range.mpr (by omega),rfl⟩⟩⟩
  change admissible p (b.d x) (b.s x) (b.u x)
  refine ⟨b.positive x,(b.rows x hx).2.2.2.1,by omega,?_,
    (p_bound b x hx).trans h.g.le,(loss_le b hx).trans dd.le,
    uj.trans j.le,by omega,?_,n,?_,?_,?_,?_,?_⟩
  · rw [← f.side]
    exact (full_row b x hx).symm
  · intro dx
    have := only dx
    have := high_miss b f x (mem_filter.mpr ⟨hx,dx⟩)
    omega
  · intro pos
    have := touch_low b f x hx pos
    omega
  · intro low
    have hy : x ∈ b.Y := mem_filter.mpr ⟨hx,low⟩
    exact ⟨fun z => h.rows z x hy,fun z => (h.tag z).2.2 x hy⟩
  · exact fun z e => h.miss z ⟨x,hx,e⟩
  · intro eq _ full
    have := (one_width b f (m.trans eq) x hx (full.trans dd.symm) x hx).1
    omega
  · intro dx seven sum q two
    refine h.center.forbid (by omega) (h.seven seven) ?_ x hx dx two
    rcases q with eq | pos
    · exact Or.inl (m.trans eq)
    · obtain ⟨y,hy,n⟩ := h.witness (by omega)
      exact Or.inr ⟨y,hy,by omega⟩

def ticketKeys (xs : List Ticket) := xs.map fun x => (x.d,x.s,x.u)

abbrev Compatible (b : Frame) (R : Fin 25 → Ticket) :=
  ∀ x ∈ b.C, (R x).d = b.d x ∧ (R x).s = b.s x ∧ (R x).u = b.u x

lemma pick_ticket (b : Frame) (p : Params) (h : Fits b p) (xs : List Ticket)
    (cover : ticketKeys xs = listed p) :
    ∃ R : Fin 25 → Ticket, Compatible b R ∧ ∀ x ∈ b.C, R x ∈ xs := by
  have ex (x : Fin 25) : ∃ t : Ticket, x ∈ b.C →
      (t.d = b.d x ∧ t.s = b.s x ∧ t.u = b.u x) ∧ t ∈ xs := by
    by_cases hx : x ∈ b.C
    · have mem := valid_type b p h x hx
      rw [← cover] at mem
      obtain ⟨t,mt,e⟩ := List.mem_map.mp mem
      have eq : (t.d,t.s,t.u) = (b.d x,b.s x,b.u x) := e
      simp only [Prod.mk.injEq] at eq
      exact ⟨t,fun _ => ⟨eq,mt⟩⟩
    · exact ⟨⟨0,0,0,0,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,
        ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,fun h => False.elim (hx h)⟩
  exact ⟨fun x => Classical.choose (ex x),fun x hx => (Classical.choose_spec (ex x) hx).1,
    fun x hx => (Classical.choose_spec (ex x) hx).2⟩

def row9 (p : Params) (v : Ledger) (x : Ticket) : Bool :=
  decide (budget9 p x.d x.s x.u x.r x.a + 14*x.off < net9 p v x.d x.s x.u)

def fee9 (p : Params) (v : Ledger) (x y : Ticket) (i : ℕ) (e : Bool) :=
  charge9 p x.d x.s x.u y.d y.s y.u i e x.r x.a + x.off - transfer v i

def both9 (p : Params) (v : Ledger) (x y : Ticket) (i : ℕ) (e : Bool) :=
  fee9 p v x y i e + fee9 p v y x i e

def lower9 (p : Params) (x y : Ticket) : ℕ :=
  let v := x.s+y.s-9
  let v := if 0 < x.u ∧ 0 < y.u then max v (x.s+y.s+p.a-9-2*p.D) else v
  let v := if p.m = 97 ∧ 0 < p.D ∧ loss x.d = p.D then max v (y.s-p.k) else v
  let v := if p.m = 97 ∧ 0 < p.D ∧ loss y.d = p.D then max v (x.s-p.k) else v
  if p.u = 2 ∧ x.d = 9 ∧ y.d = 9 then max v (max x.s y.s-1) else v

def upper9 (p : Params) (x y : Ticket) : ℕ :=
  let v := min x.s y.s
  let v := if 0 < x.u ∧ y.d = 9 then min v (y.s+2*p.D-p.a) else v
  let v := if 0 < y.u ∧ x.d = 9 then min v (x.s+2*p.D-p.a) else v
  let v := if p.m = 97 ∧ p.D = 2 ∧ x.d = 7 ∧ y.d = 7 then min v (x.s+y.s+p.k-9) else v
  if p.u = 2 ∧ ((x.d = 9 ∧ 0 < y.u) ∨ (y.d = 9 ∧ 0 < x.u)) then min v 1 else v

def allowed9 (p : Params) (x y : Ticket) : Prop :=
  nine x.d + nine y.d ≤ p.j ∧ loss x.d + loss y.d ≤ p.D ∧
  (p.m = 97 → p.D = 2 → x.d = 7 → y.d = 7 → 9 ≤ x.s+y.s+p.k)

def apart9 (p : Params) (x y : Ticket) : Prop :=
  (x.d = 9 → y.u < p.j) ∧ (y.d = 9 → x.u < p.j) ∧ x.p+y.p ≤ p.g

def leads9 (p : Params) (x y : Ticket) : Prop :=
  (x.d = 9 → 0 < y.u) ∧
  (p.m+p.D ≤ 99 → x.d = 9 → y.d < 8 → x.s ≤ p.k) ∧
  (p.m = 97 → 0 < p.D → loss x.d = p.D → y.u = 0)

def meets9 (p : Params) (x y : Ticket) : Prop :=
  0 < x.t ∧ 0 < y.t ∧ x.t+y.t ≤ 15 ∧ x.u+y.u ≤ p.j ∧
  x.p+y.p ≤ p.g+2 ∧ leads9 p x y ∧ leads9 p y x

instance (p : Params) (x y : Ticket) : Decidable (allowed9 p x y) := by
  unfold allowed9
  infer_instance

instance (p : Params) (x y : Ticket) : Decidable (apart9 p x y) := by
  unfold apart9
  infer_instance

instance (p : Params) (x y : Ticket) : Decidable (leads9 p x y) := by
  unfold leads9
  infer_instance

instance (p : Params) (x y : Ticket) : Decidable (meets9 p x y) := by
  unfold meets9
  infer_instance

def compare9 (p : Params) (v : Ledger) (x y : Ticket) : Bool :=
  if allowed9 p x y then
    let lo := lower9 p x y
    let hi := upper9 p x y
    (if apart9 p x y then through lo (fun i => decide (0 ≤ both9 p v x y i false))
      (hi+1-lo) else true) &&
    (if lo = 0 ∧ meets9 p x y then decide (0 ≤ both9 p v x y 0 true) else true)
  else true

lemma read9 (p : Params) (v : Ledger) (x y : Ticket) (i : ℕ) (e : Bool)
    (can : allowed9 p x y) (lo : lower9 p x y ≤ i) (hi : i ≤ upper9 p x y)
    (apart : e = false → apart9 p x y) (adj : e = true → i = 0 ∧ meets9 p x y)
    (ok : compare9 p v x y = true) : 0 ≤ both9 p v x y i e := by
  simp only [compare9,if_pos can,Bool.and_eq_true] at ok
  cases e with
  | false =>
    have h := ok.1
    rw [if_pos (apart rfl)] at h
    exact of_decide_eq_true (through_get _ _ _ i lo (by omega) h)
  | true =>
    obtain ⟨rfl,m⟩ := adj rfl
    have h := ok.2
    rw [if_pos (show lower9 p x y = 0 ∧ meets9 p x y from ⟨by omega,m⟩)] at h
    exact of_decide_eq_true h

def allPairs9 (p : Params) (v : Ledger) : List Ticket → Bool
  | [] => true
  | x :: xs => compare9 p v x x && xs.all (compare9 p v x) && allPairs9 p v xs

lemma found9 (p : Params) (v : Ledger) (xs : List Ticket) (ok : allPairs9 p v xs = true) (x y : Ticket)
    (hx : x ∈ xs) (hy : y ∈ xs) : compare9 p v x y = true ∨ compare9 p v y x = true := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [allPairs9,Bool.and_eq_true,List.all_eq_true] at ok
    rcases List.mem_cons.mp hx with rfl | tx <;> rcases List.mem_cons.mp hy with rfl | ty
    · exact Or.inl ok.1.1
    · exact Or.inl (ok.1.2 y ty)
    · exact Or.inr (ok.1.2 x tx)
    · exact ih ok.2 tx ty

/- Bound the memory used in reducing the integer tests by splitting the list
   of rows. The tail of each block is compared with all remaining rows. -/
def startPairs9 (p : Params) (v : Ledger) : ℕ → List Ticket → Bool
  | 0, _ => true
  | _+1, [] => true
  | n+1, x::xs => compare9 p v x x && xs.all (compare9 p v x) && startPairs9 p v n xs

lemma join_pairs (p : Params) (v : Ledger) (xs : List Ticket) (n : ℕ)
    (test : startPairs9 p v n xs = true) (rest : allPairs9 p v (xs.drop n) = true) :
    allPairs9 p v xs = true := by
  induction n generalizing xs with
  | zero => exact rest
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [startPairs9, Bool.and_eq_true] at test
      rw [allPairs9, Bool.and_eq_true]
      exact ⟨by rw [Bool.and_eq_true]; exact test.1, ih xs test.2 rest⟩

lemma join_tests (xs : List Ticket) (f : Ticket → Bool) (n : ℕ)
    (test : (xs.take n).all f = true) (rest : (xs.drop n).all f = true) :
    xs.all f = true := by
  rw [← List.take_append_drop n xs,List.all_append,test,rest]
  rfl

lemma raise_le (q : Prop) [Decidable q] {x v i : ℕ} (a : q → v ≤ i) (b : x ≤ i) :
    (if q then max x v else x) ≤ i := by
  by_cases h : q
  · rw [if_pos h]
    exact max_le b (a h)
  · rwa [if_neg h]

lemma lower_ge (q : Prop) [Decidable q] {x v i : ℕ} (a : q → i ≤ v) (b : i ≤ x) :
    i ≤ (if q then min x v else x) := by
  by_cases h : q
  · rw [if_pos h]
    exact le_min b (a h)
  · rwa [if_neg h]

lemma interval9 (b : Frame) (p : Params) (h : Fits b p)
    (R : Fin 25 → Ticket) (mt : Compatible b R)
    (x) (hx : x ∈ b.C) (y) (hy : y ∈ b.C) (ne : x ≠ y) :
    allowed9 p (R x) (R y) ∧ lower9 p (R x) (R y) ≤ b.over x y ∧
    b.over x y ≤ upper9 p (R x) (R y) := by
  obtain ⟨dx,sx,ux⟩ := mt x hx
  obtain ⟨dy,sy,uy⟩ := mt y hy
  have two := two_rows b x hx y hy ne
  have dd := h.D
  have j := h.j
  have l := h.le
  have k := h.hi
  have rev : b.over y x = b.over x y := congrArg Finset.card (inter_comm _ _)
  have both (m : p.m = 97) (e : p.D = 2) (r : b.d x = 7) (s : b.d y = 7) :
      9 + b.over x y ≤ b.s x + b.s y + p.k := by
    have := two_normal b h.f (h.m.trans m) x hx y hy ne
      (by rw [r,s,dd,e]; rfl)
    omega
  have a := common_limits b h.f x hx y hy
  simp only [allowed9,lower9,upper9,dx,sx,ux,dy,sy,uy]
  refine ⟨⟨by omega,by omega,fun m e r s => by have := both m e r s; omega⟩,?_,?_⟩
  · refine raise_le _ ?_ (raise_le _ ?_ (raise_le _ ?_ (raise_le _ ?_ ?_)))
    · rintro ⟨u,r,s⟩
      have := (two_overlap b p h u x (mem_filter.mpr ⟨hx,r⟩) y hy).1 s
      omega
    · rintro ⟨m,_,e⟩
      have := (one_width b h.f (h.m.trans m) y hy (e.trans dd.symm) x hx).2.1
      omega
    · rintro ⟨m,_,e⟩
      have := (one_width b h.f (h.m.trans m) x hx (e.trans dd.symm) y hy).2.1
      omega
    · rintro ⟨u,v⟩
      have := touch_low b h.f x hx u
      have := touch_low b h.f y hy v
      omega
    · omega
  · refine lower_ge _ ?_ (lower_ge _ ?_ (lower_ge _ ?_ (lower_ge _ ?_ a.1.2)))
    · rintro ⟨u,⟨r,s⟩|⟨r,s⟩⟩
      · exact (two_overlap b p h u x (mem_filter.mpr ⟨hx,r⟩) y hy).2 s
      · rw [← rev]
        exact (two_overlap b p h u y (mem_filter.mpr ⟨hy,r⟩) x hx).2 s
    · rintro ⟨m,e,r,s⟩
      have := both m e r s
      omega
    · rintro ⟨u,r⟩
      have := touch_low b h.f y hy u
      have := high_miss b h.f x (mem_filter.mpr ⟨hx,r⟩)
      have := (common_limits b h.f y hy x hx).2.2
      omega
    · rintro ⟨u,r⟩
      have := touch_low b h.f x hx u
      have := high_miss b h.f y (mem_filter.mpr ⟨hy,r⟩)
      omega

lemma to_high (b : Frame) (p : Params) (h : Fits b p)
    (R : Fin 25 → Ticket) (mt : Compatible b R)
    (x) (hx : x ∈ b.C) (y) (e : y ∈ b.D x) :
    leads9 p (R x) (R y) := by
  have hy := (b.rows x hx).2.1 e
  have z := (b.edge x hx y e).1
  obtain ⟨dx,sx,_⟩ := mt x hx
  obtain ⟨dy,_,uy⟩ := mt y hy
  have m := h.m
  have dd := h.D
  simp only [leads9,dx,sx,dy,uy]
  refine ⟨fun d => (high_action b y x (mem_filter.mpr ⟨hx,d⟩)).1 z,?_,?_⟩
  · intro small d low
    have mx := high_out b h.f x (mem_filter.mpr ⟨hx,d⟩) (by omega)
    have gt : 0 < b.ext x :=
      lt_of_lt_of_le (show 0 < loss (b.d y) by unfold loss; omega) (loss_le b e)
    exact (card_le_card (mx.resolve_left (by omega))).trans h.hi
  · intro n _ eq
    by_contra miss
    exact (one_width b h.f (h.m.trans n) x hx (eq.trans dd.symm) y hy).2.2
      (by omega) z

lemma observed9 (b : Frame) (p : Params) (h : Fits b p)
    (R : Fin 25 → Ticket) (mt : Compatible b R)
    (x) (hx : x ∈ b.C) (y) (hy : y ∈ b.C) (ne : x ≠ y) :
    (b.e x y = false → apart9 p (R x) (R y)) ∧
    (b.e x y = true → b.over x y = 0 ∧ meets9 p (R x) (R y)) := by
  obtain ⟨dx,sx,ux⟩ := mt x hx
  obtain ⟨dy,sy,uy⟩ := mt y hy
  have ix : (R x).p = b.p x := by rw [Ticket.p,dx,sx]
  have iy : (R y).p = b.p y := by rw [Ticket.p,dy,sy]
  have gain := pair_gain b x y hx hy ne
  have j := h.j
  have g := h.g
  constructor
  · intro z
    have no : y ∉ b.D x := of_decide_eq_false z
    have rev : x ∉ b.D y := fun e => no (b.edge y hy x e).1
    rw [if_neg no] at gain
    rw [apart9,dx,dy,ux,uy,ix,iy,← j]
    exact ⟨fun d => (high_action b y x (mem_filter.mpr ⟨hx,d⟩)).2 rev,
      fun d => (high_action b x y (mem_filter.mpr ⟨hy,d⟩)).2 no,by omega⟩
  · intro z
    have e : y ∈ b.D x := of_decide_eq_true z
    obtain ⟨rev,ss,dd⟩ := b.edge x hx y e
    rw [if_pos e] at gain
    have limit := card_le_card (union_subset (b.rows x hx).2.1 (b.rows y hy).2.1)
    rw [card_union_of_disjoint dd, (few_card b h.f).2] at limit
    have small : ((b.D x ∩ b.H) ∪ (b.D y ∩ b.H)).card ≤ b.J :=
      card_le_card (union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint (dd.mono inter_subset_left inter_subset_left)] at small
    change b.u x + b.u y ≤ b.J at small
    have px : 0 < b.t x := card_pos.mpr ⟨y,e⟩
    have py : 0 < b.t y := card_pos.mpr ⟨x,rev⟩
    have ax : b.s x + b.t x = b.d x := (b.rows x hx).2.2.1
    have ay : b.s y + b.t y = b.d y := (b.rows y hy).2.2.1
    change b.t x + b.t y ≤ 15 at limit
    refine ⟨card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp ss.symm),?_,?_,?_,?_,?_,
      to_high b p h R mt x hx y e,to_high b p h R mt y hy x rev⟩
    all_goals try dsimp only [Ticket.t]
    all_goals omega

def Confirmed (p : Params) (v : Ledger) (xs : List Ticket) : Prop :=
  ticketKeys xs = listed p ∧ allPairs9 p v xs = true ∧ xs.all (row9 p v) = true

lemma contradiction9 (b : Frame) (p : Params) (v : Ledger) (xs : List Ticket)
    (test : Confirmed p v xs) (h : Fits b p) : False := by
  obtain ⟨R,mt,mem⟩ := pick_ticket b p h xs test.1
  let cost (x y) := charge9 p (R x).d (R x).s (R x).u (R y).d (R y).s (R y).u
    (b.over x y) (b.e x y) (R x).r (R x).a
  refine price_clash b p h v (fun x => (R x).off) cost ?_ ?_
  · intro x hx
    have row : budget9 p (R x).d (R x).s (R x).u (R x).r (R x).a + 14*(R x).off <
        net9 p v (R x).d (R x).s (R x).u :=
      of_decide_eq_true (List.all_eq_true.mp test.2.2 (R x) (mem x hx))
    obtain ⟨dx,sx,ux⟩ := mt x hx
    rw [dx,sx,ux] at row
    have e : (∑ y ∈ b.C.erase x, cost x y) ≤
        budget9 p (b.d x) (b.s x) (b.u x) (R x).r (R x).a := by
      refine le_trans (le_of_eq ?_) (charge_limit b p h x hx (R x).r (R x).a)
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨dy,sy,uy⟩ := mt y (mem_erase.mp hy).2
      simp only [cost,dx,sx,ux,dy,sy,uy]
    exact lt_of_le_of_lt (add_le_add e le_rfl) row
  · intro x hx y hy ne
    have one (a) (ha : a ∈ b.C) (z) (hz : z ∈ b.C) (az : a ≠ z)
        (ok : compare9 p v (R a) (R z) = true) :
        0 ≤ both9 p v (R a) (R z) (b.over a z) (b.e a z) := by
      obtain ⟨can,lo,hi⟩ := interval9 b p h R mt a ha z hz az
      obtain ⟨ap,adj⟩ := observed9 b p h R mt a ha z hz az
      exact read9 p v _ _ _ _ can lo hi ap adj ok
    have inter : b.over y x = b.over x y := congrArg Finset.card (inter_comm _ _)
    have sym : b.e y x = b.e x y := by
      simp only [Frame.e,decide_eq_decide]
      exact ⟨fun h => (b.edge y hy x h).1,fun h => (b.edge x hx y h).1⟩
    change 0 ≤ fee9 p v (R x) (R y) (b.over x y) (b.e x y) +
      fee9 p v (R y) (R x) (b.over y x) (b.e y x)
    rcases found9 p v xs test.2.1 _ _ (mem x hx) (mem y hy) with t|t
    · rw [inter,sym]
      exact one x hx y hy ne t
    · rw [← inter,← sym,add_comm]
      exact one y hy x hx ne.symm t

lemma loss_in_rows (b : Frame) (y) (hy : y ∈ b.Y) :
    0 < loss (b.d y) ∧ loss (b.d y) ≤ b.delta := by
  obtain ⟨yc,d⟩ := mem_filter.mp hy
  exact ⟨by unfold loss; omega,loss_le b yc⟩

lemma sole_low (b : Frame) (f : Few b) (one : b.delta = 1) :
    (∀ y ∈ b.Y, b.d y = 7) ∧ ∃ u ≤ 2, ∀ y ∈ b.Y, b.u y = u := by
  constructor
  · intro y hy
    have := loss_in_rows b y hy
    unfold loss at *
    omega
  · have lo : b.delta ≤ 5*b.Y.card := (gap_squeeze b _).2
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < b.Y.card by omega)
    have xc := (mem_filter.mp hx).1
    refine ⟨b.u x,(high_once b f x xc).1.trans f.j,?_⟩
    intro y hy
    by_cases ne : x = y
    · exact congrArg b.u ne.symm
    have := (two_rows b x xc y (mem_filter.mp hy).1 ne).2
    have := loss_in_rows b x hx
    have := loss_in_rows b y hy
    omega

lemma double_low (b : Frame) (two : b.delta = 2) :
    (∀ y ∈ b.Y, b.d y = 6) ∨ (∀ y ∈ b.Y, b.d y = 7) := by
  by_cases some6 : ∃ y ∈ b.Y, b.d y = 6
  · obtain ⟨x,hx,d⟩ := some6
    left
    intro y hy
    by_cases e : x = y
    · rwa [← e]
    have := (two_rows b x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 e).2
    have := loss_in_rows b y hy
    unfold loss at *
    omega
  · push Not at some6
    right
    intro y hy
    have := loss_in_rows b y hy
    have := some6 y hy
    unfold loss at *
    omega

structure Handles (b : Frame) : Prop where
  h0 : Fits b ⟨97,0,6,2,7,0,3,2,0⟩ → False
  h1 : Fits b ⟨97,1,7,2,8,0,3,2,0⟩ → False
  h2 : Fits b ⟨97,2,8,2,9,0,3,2,0⟩ → False
  h3 : Fits b ⟨98,1,6,2,6,0,3,2,0⟩ → False
  h4 : Fits b ⟨98,2,7,2,7,0,3,2,0⟩ → False
  h5 : Fits b ⟨99,2,6,1,5,0,3,1,0⟩ → False
  h6 : Fits b ⟨99,2,6,1,2,0,3,0,2⟩ → False
  h7 : Fits b ⟨99,2,6,3,5,0,3,0,0⟩ → False
  h8 : Fits b ⟨97,1,6,2,7,7,3,2,0⟩ → False
  h9 : Fits b ⟨97,2,7,2,8,7,3,2,0⟩ → False
  h10 : Fits b ⟨98,2,6,2,6,7,0,2,0⟩ → False
  h11 : Fits b ⟨98,2,6,2,4,7,1,2,1⟩ → False
  h12 : Fits b ⟨98,2,6,5,6,7,1,2,0⟩ → False
  h13 : Fits b ⟨98,2,6,2,6,7,2,2,0⟩ → False
  h14 : Fits b ⟨97,2,6,2,6,6,3,2,1⟩ → False
  h15 : Fits b ⟨97,2,6,7,7,6,3,2,0⟩ → False
  h16 : Fits b ⟨97,2,6,2,5,7,3,2,1⟩ → False
  h17 : Fits b ⟨97,2,6,6,6,7,3,2,1⟩ → False
  h18 : Fits b ⟨97,2,6,7,7,7,3,2,0⟩ → False
  h19 : Fits b ⟨97,0,5,2,6,0,3,2,0⟩ → False
  h20 : Fits b ⟨97,1,5,2,6,0,3,2,0⟩ → False
  h21 : Fits b ⟨97,2,5,2,6,0,3,2,0⟩ → False
  h22 : Fits b ⟨98,0,5,1,5,0,3,2,0⟩ → False
  h23 : Fits b ⟨98,1,5,1,5,0,3,2,0⟩ → False
  h24 : Fits b ⟨98,2,5,1,5,0,3,2,0⟩ → False
  h25 : Fits b ⟨99,1,5,1,4,0,3,2,0⟩ → False
  h26 : Fits b ⟨99,2,5,1,4,0,3,2,0⟩ → False

lemma from_table (b : Frame) (c : Chosen b) {m j g a k l u s t : ℕ}
    (no : Fits b ⟨m,j,g,a,k,l,u,s,t⟩ → False)
    (bounds : b.m=m ∧ b.J=j ∧ b.g=g ∧ a≤b.l ∧ b.l≤k)
    (t2 : t≤2) (low : l ≠ 0 → ∀ y ∈ b.Y, b.d y = l)
    (tag : u ≠ 3 → b.delta=1 ∧ m=98 ∧ ∀ y ∈ b.Y, b.u y=u)
    (yes : s=1 → BySix b ∧ b.g=6) (miss : s=0 → ¬ BySix b) : False := by
  obtain ⟨em,ej,eg,lo,hi⟩ := bounds
  exact no ⟨c,em,ej,eg,lo,hi,t2,low,tag,yes,miss⟩

lemma narrow_range (b : Frame) (c : Chosen b) :
    97 ≤ b.m ∧ b.m ≤ 99 ∧ b.J ≤ 2 ∧ 5 ≤ b.g ∧
    b.delta + b.m + b.g = 103 + b.J ∧
    98+b.g ≤ 5*b.l+b.m ∧ b.l+b.m ≤ 98+b.g := by
  have f := c.few
  have h : b.l ≤ b.B ∧ b.B ≤ 5*b.l := gap_squeeze b _
  have := balances b f
  exact ⟨b.lo,b.hi,f.j,f.start,this.2,by omega⟩

lemma handle_five (b : Frame) (c : Chosen b) (r : Handles b) (g : b.g = 5) : False := by
  have n := narrow_range b c
  rcases show b.m = 97 ∨ b.m = 98 ∨ b.m = 99 by omega with m | m | m
  · rcases show b.J = 0 ∨ b.J = 1 ∨ b.J = 2 by omega with j | j | j
    · exact from_table b c r.h19 (by omega) (by decide)
        (fun e => False.elim (e rfl)) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
    · exact from_table b c r.h20 (by omega) (by decide)
        (fun e => False.elim (e rfl)) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
    · exact from_table b c r.h21 (by omega) (by decide)
        (fun e => False.elim (e rfl)) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
  · rcases show b.J = 0 ∨ b.J = 1 ∨ b.J = 2 by omega with j | j | j
    · exact from_table b c r.h22 (by omega) (by decide)
        (fun e => False.elim (e rfl)) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
    · exact from_table b c r.h23 (by omega) (by decide)
        (fun e => False.elim (e rfl)) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
    · exact from_table b c r.h24 (by omega) (by decide)
        (fun e => False.elim (e rfl)) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
  · rcases show b.J = 1 ∨ b.J = 2 by omega with j | j
    · exact from_table b c r.h25 (by omega) (by decide)
        (fun e => False.elim (e rfl)) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
    · exact from_table b c r.h26 (by omega) (by decide)
        (fun e => False.elim (e rfl)) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)

lemma handle_empty (b : Frame) (c : Chosen b) (r : Handles b)
    (g : 6 ≤ b.g) (d : b.delta = 0) : False := by
  have n := narrow_range b c
  rcases show b.m = 97 ∨ b.m = 98 ∨ b.m = 99 by omega with m | m | m
  · rcases show b.J = 0 ∨ b.J = 1 ∨ b.J = 2 by omega with j | j | j
    · exact from_table b c r.h0 (by omega) (by decide)
        (fun e => False.elim (e rfl)) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
    · exact from_table b c r.h1 (by omega) (by decide)
        (fun e => False.elim (e rfl)) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
    · exact from_table b c r.h2 (by omega) (by decide)
        (fun e => False.elim (e rfl)) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
  · rcases show b.J = 1 ∨ b.J = 2 by omega with j | j
    · exact from_table b c r.h3 (by omega) (by decide)
        (fun e => False.elim (e rfl)) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
    · exact from_table b c r.h4 (by omega) (by decide)
        (fun e => False.elim (e rfl)) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
  · by_cases yes : BySix b
    · exact from_table b c r.h5 (by omega) (by decide)
        (fun e => False.elim (e rfl)) (fun e => False.elim (e rfl))
        (fun _ => ⟨yes,by omega⟩) (by intro e; contradiction)
    by_cases small : b.l ≤ 2
    · exact from_table b c r.h6 (by omega) (by decide)
        (fun e => False.elim (e rfl)) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (fun _ => yes)
    · exact from_table b c r.h7 (by omega) (by decide)
        (fun e => False.elim (e rfl)) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (fun _ => yes)

lemma handle_one (b : Frame) (c : Chosen b) (r : Handles b)
    (g : 6 ≤ b.g) (one : b.delta = 1) : False := by
  have n := narrow_range b c
  obtain ⟨lo,u,h,ut⟩ := sole_low b c.few one
  rcases show b.m = 97 ∨ b.m = 98 by omega with m | m
  · rcases show b.J = 1 ∨ b.J = 2 by omega with j | j
    · exact from_table b c r.h8 (by omega) (by decide)
        (fun _ => lo) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
    · exact from_table b c r.h9 (by omega) (by decide)
        (fun _ => lo) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
  · rcases show u = 0 ∨ u = 1 ∨ u = 2 by omega with rfl | rfl | rfl
    · exact from_table b c r.h10 (by omega) (by decide)
        (fun _ => lo) (fun _ => ⟨one,rfl,ut⟩)
        (by intro e; contradiction) (by intro e; contradiction)
    · by_cases small : b.l ≤ 4
      · exact from_table b c r.h11 (by omega) (by decide)
          (fun _ => lo) (fun _ => ⟨one,rfl,ut⟩)
          (by intro e; contradiction) (by intro e; contradiction)
      · exact from_table b c r.h12 (by omega) (by decide)
          (fun _ => lo) (fun _ => ⟨one,rfl,ut⟩)
          (by intro e; contradiction) (by intro e; contradiction)
    · exact from_table b c r.h13 (by omega) (by decide)
        (fun _ => lo) (fun _ => ⟨one,rfl,ut⟩)
        (by intro e; contradiction) (by intro e; contradiction)

lemma handle_two (b : Frame) (c : Chosen b) (r : Handles b)
    (g : 6 ≤ b.g) (two : b.delta = 2) : False := by
  have n := narrow_range b c
  rcases double_low b two with lo | lo
  · by_cases small : b.l ≤ 6
    · exact from_table b c r.h14 (by omega) (by decide)
        (fun _ => lo) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
    · exact from_table b c r.h15 (by omega) (by decide)
        (fun _ => lo) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
  · by_cases small : b.l ≤ 5
    · exact from_table b c r.h16 (by omega) (by decide)
        (fun _ => lo) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
    by_cases mid : b.l ≤ 6
    · exact from_table b c r.h17 (by omega) (by decide)
        (fun _ => lo) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)
    · exact from_table b c r.h18 (by omega) (by decide)
        (fun _ => lo) (fun e => False.elim (e rfl))
        (by intro e; contradiction) (by intro e; contradiction)

lemma handle_all (b : Frame) (c : Chosen b) (r : Handles b) : False := by
  have n := narrow_range b c
  by_cases g : b.g = 5
  · exact handle_five b c r g
  rcases show b.delta = 0 ∨ b.delta = 1 ∨ b.delta = 2 by omega with d | d | d
  · exact handle_empty b c r (by omega) d
  · exact handle_one b c r (by omega) d
  · exact handle_two b c r (by omega) d

/- Apply the sharpened tests to actual neighborhoods. -/
abbrev weight (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (x : Fin 25) :=
  ∑ y ∈ G.neighborFinset x, G.degree y

lemma col_description (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (c : Fin 25) (b : Frame) (side : b.A = G.neighborFinset c)
    (out : c ∉ b.C)
    (column : ∀ x, b.S x = G.neighborFinset x ∩ G.neighborFinset c)
    (degree : ∀ x, b.d x = G.degree x)
    (a) (ha : a ∈ b.A) :
    b.col a = (G.neighborFinset a).erase c := by
  have adj : c ∈ G.neighborFinset a := (G.mem_neighborFinset a c).mpr
    ((G.mem_neighborFinset c a).mp (side ▸ ha)).symm
  have sub : b.col a ⊆ (G.neighborFinset a).erase c := by
    intro x hx
    obtain ⟨xc,hs⟩ := mem_filter.mp hx
    rw [column] at hs
    exact mem_erase.mpr ⟨fun h => out (h ▸ xc), (G.mem_neighborFinset a x).mpr
      ((G.mem_neighborFinset x a).mp (mem_inter.mp hs).1).symm⟩
  apply eq_of_subset_of_card_le sub
  have eq : (b.col a).card + 1 = b.d a := by
    simpa only [b.side.2.2] using (b.cols a ha).1
  rw [card_erase_of_mem adj,card_neighborFinset_eq_degree,← degree]
  omega

abbrev nines (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] :=
  univ.filter fun z => G.degree z = 9

abbrev avoid (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (x : Fin 25) :=
  (G.neighborFinset x)ᶜ

abbrev missedCost (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (x : Fin 25) :=
  loss (G.degree x) * (G.neighborFinset x ∩ nines G).card

abbrev outsideCost (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (x : Fin 25) :=
  ∑ z ∈ avoid G x, missedCost G z

abbrev overlapScore (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (x : Fin 25) :=
  ∑ z ∈ nines G, (G.neighborFinset x ∩ G.neighborFinset z).card

def RegularOutside (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (x : Fin 25) :=
  ∀ z ∈ avoid G x, 7 ≤ G.degree z

structure Favorite (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (c : Fin 25) : Prop where
  top : c ∈ nines G
  best : ∀ z ∈ nines G, weight G z ≤ weight G c
  ties : RegularOutside G c → ∀ r ∈ nines G, weight G r = weight G c →
    RegularOutside G r ∧ outsideCost G c ≤ outsideCost G r ∧
    (outsideCost G r = outsideCost G c → overlapScore G r ≤ overlapScore G c)

lemma select_favorite (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (v) (hv : v ∈ nines G) (best : ∀ z ∈ nines G, weight G z ≤ weight G v) :
    ∃ c, Favorite G c := by
  let T := (nines G).filter fun z => weight G z = weight G v
  have vt : v ∈ T := mem_filter.mpr ⟨hv,rfl⟩
  have top (c) (hc : c ∈ T) : c ∈ nines G ∧ ∀ z ∈ nines G, weight G z ≤ weight G c := by
    obtain ⟨h,w⟩ := mem_filter.mp hc
    exact ⟨h,fun z hz => (best z hz).trans_eq w.symm⟩
  by_cases low : ∃ z ∈ T, ¬ RegularOutside G z
  · obtain ⟨c,hc,no⟩ := low
    exact ⟨c,(top c hc).1,(top c hc).2,fun e => False.elim (no e)⟩
  push Not at low
  obtain ⟨w,hw,minw⟩ := exists_min_image T (outsideCost G) ⟨v,vt⟩
  let U := T.filter fun z => outsideCost G z = outsideCost G w
  have wu : w ∈ U := mem_filter.mpr ⟨hw,rfl⟩
  obtain ⟨c,hc,maxc⟩ := exists_max_image U (overlapScore G) ⟨w,wu⟩
  obtain ⟨ct,e⟩ := mem_filter.mp hc
  refine ⟨c,(top c ct).1,(top c ct).2,?_⟩
  intro _ r hr eq
  have rt : r ∈ T := mem_filter.mpr ⟨hr,eq.trans (mem_filter.mp ct).2⟩
  exact ⟨low r rt,e.trans_le (minw r rt),
    fun t => maxc r (mem_filter.mpr ⟨rt,t.trans e⟩)⟩

structure Sight (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (b : Frame) (c : Fin 25) : Prop where
  chosen : Favorite G c
  degree : ∀ x, b.d x = G.degree x
  side : b.A = G.neighborFinset c
  ext : b.C = (avoid G c).erase c
  col : ∀ x, b.S x = G.neighborFinset x ∩ G.neighborFinset c
  adj : ∀ x, b.D x = G.neighborFinset x ∩ b.C
  apart : ∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8

section
variable {G : SimpleGraph (Fin 25)} [DecidableRel G.Adj] {b : Frame} {c : Fin 25}

lemma Sight.dc (m : Sight G b c) : G.degree c = 9 := (mem_filter.mp m.chosen.top).2

lemma Sight.inner (m : Sight G b c) : c ∉ b.C := by
  rw [m.ext]
  exact notMem_erase _ _

lemma Sight.dis (m : Sight G b c) : Disjoint b.A b.C := by
  rw [m.ext,m.side]
  exact disjoint_left.mpr fun x hx hy => mem_compl.mp (mem_erase.mp hy).2 hx

lemma Sight.hi (m : Sight G b c) {r} (hr : r ∈ b.H) : r ∈ nines G :=
  mem_filter.mpr ⟨mem_univ _,(m.degree r).symm.trans (mem_filter.mp hr).2⟩

lemma Sight.all (m : Sight G b c) : nines G = insert c b.H := by
  ext z
  constructor
  · intro h
    have d := (mem_filter.mp h).2
    by_cases eq : z = c
    · exact mem_insert.mpr (.inl eq)
    have miss : z ∉ G.neighborFinset c := by
      intro hz
      have := m.apart c z ((G.mem_neighborFinset c z).mp hz) m.dc
      omega
    exact mem_insert.mpr (.inr (mem_filter.mpr
      ⟨by rw [m.ext]; exact mem_erase.mpr ⟨eq,mem_compl.mpr miss⟩,(m.degree z).trans d⟩))
  · intro h
    rcases mem_insert.mp h with eq|hz
    · rw [eq]; exact m.chosen.top
    · exact m.hi hz

end

section
variable {G : SimpleGraph (Fin 25)} [DecidableRel G.Adj] {b : Frame} {c : Fin 25}

lemma Sight.partition (m : Sight G b c) (x) (hx : x ∈ b.C) :
    b.S x ∪ b.D x = G.neighborFinset x := by
  apply eq_of_subset_of_card_le
  · rw [m.col,m.adj]
    exact union_subset inter_subset_left inter_subset_left
  rw [card_union_of_disjoint (m.dis.mono (b.rows x hx).1 (b.rows x hx).2.1),
    card_neighborFinset_eq_degree,← m.degree]
  exact (b.rows x hx).2.2.1.ge

lemma Sight.rows_weight (m : Sight G b c) (x) (hx : x ∈ b.C) :
    weight G x + b.low x + b.ext x = 8*b.d x + b.u x := by
  have none : ((b.S x).filter fun z => b.d z = 9) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    obtain ⟨ys,dy⟩ := mem_filter.mp hy
    have mem := (b.rows x hx).1 ys
    rw [m.side] at mem
    have := m.apart c y ((G.mem_neighborFinset c y).mp mem) m.dc
    rw [← m.degree] at this
    omega
  have e : ((b.D x).filter fun z => b.d z = 9) = b.D x ∩ b.H := by
    ext z
    simp only [Frame.H,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,(b.rows x hx).2.1 h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have left := weight_count b (b.S x)
  have right := weight_count b (b.D x)
  rw [none,card_empty] at left
  rw [e] at right
  have wt : weight G x = (∑ z ∈ b.S x, b.d z) + ∑ z ∈ b.D x, b.d z := by
    rw [← sum_union (m.dis.mono (b.rows x hx).1 (b.rows x hx).2.1),m.partition x hx]
    simp only [m.degree,weight]
  have := (b.rows x hx).2.2.1
  dsimp only [Frame.low,Frame.ext,Frame.u]
  omega

lemma Sight.outside (m : Sight G b c) : b.gap (avoid G c) = b.delta := by
  have mem : c ∈ avoid G c := mem_compl.mpr (G.notMem_neighborFinset_self c)
  have z : loss (b.d c) = 0 := by rw [m.degree,m.dc]; rfl
  rw [Frame.delta,m.ext,Frame.gap,Frame.gap,← sum_erase_add _ _ mem,z,add_zero]

lemma Sight.switch (m : Sight G b c) (r) (hr : r ∈ b.H) :
    b.gap (avoid G r) ≤ b.delta ∧
    (b.delta ≤ b.gap (avoid G r) → weight G r = weight G c) := by
  have each (x) (hx : x ∈ nines G) :
      weight G x + b.gap univ = 72+b.gap (avoid G x) := by
    have d := (mem_filter.mp hx).2
    have v := weight_count b (G.neighborFinset x)
    have none : ((G.neighborFinset x).filter fun z => b.d z = 9) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      obtain ⟨adj,dy⟩ := mem_filter.mp hy
      have := m.apart x y ((G.mem_neighborFinset x y).mp adj) d
      rw [m.degree] at dy
      omega
    rw [none,card_empty,card_neighborFinset_eq_degree,d] at v
    have eq : (∑ y ∈ G.neighborFinset x, b.d y) = weight G x := by
      simp only [m.degree,weight]
    rw [eq] at v
    have e : b.gap (G.neighborFinset x) + b.gap (avoid G x) = b.gap univ :=
      sum_add_sum_compl _ _
    omega
  have left := each c m.chosen.top
  rw [m.outside] at left
  have right := each r (m.hi hr)
  have := m.chosen.best r (m.hi hr)
  omega

lemma Sight.clean (m : Sight G b c) (ok : ∀ y ∈ b.Y, b.d y = 7) :
    RegularOutside G c := by
  intro z hz
  by_cases e : z = c
  · rw [e,m.dc]
    decide
  have zc : z ∈ b.C := by rw [m.ext]; exact mem_erase.mpr ⟨e,hz⟩
  rw [← m.degree]
  by_cases low : b.d z < 8
  · exact (ok z (mem_filter.mpr ⟨zc,low⟩)).ge
  · omega

lemma Sight.short (m : Sight G b c) (d : b.delta = 2)
    (ok : ∀ y ∈ b.Y, b.d y = 7) (x) (hx : x ∈ b.H)
    (a) (ha : a ∈ b.L \ b.S x) : b.d a = 7 := by
  obtain ⟨hl,miss⟩ := mem_sdiff.mp ha
  obtain ⟨ac,da⟩ := mem_filter.mp hl
  have out : a ∈ avoid G x := by
    rw [m.side] at ac
    rw [m.col] at miss
    exact mem_compl.mpr fun adj => miss (mem_inter.mpr ⟨adj,ac⟩)
  by_contra ng
  have w : b.delta ≤ b.gap (avoid G x) :=
    le_trans (show b.delta ≤ loss (b.d a) by unfold loss; omega) (loss_le b out)
  have eq := (m.switch x hx).2 w
  have := (m.chosen.ties (m.clean ok) x (m.hi hx) eq).1 a out
  rw [← m.degree] at this
  omega

end

section
variable {G : SimpleGraph (Fin 25)} [DecidableRel G.Adj] {b : Frame} {c : Fin 25}

lemma Sight.few (m : Sight G b c) (a : b.a = 9) (edge : b.m = G.edgeFinset.card)
    (hi : (nines G).card ≤ 3) (slack : 5 ≤ b.g)
    (cap : ∀ x, G.degree x = 8 → weight G x + 33 ≤ G.edgeFinset.card) :
    Few b := by
  have side (z) (hz : z ∈ b.A) : b.d z ≤ 8 := by
    rw [m.degree]
    rw [m.side] at hz
    exact m.apart c z ((G.mem_neighborFinset c z).mp hz) m.dc
  have nine : b.A.card = 9 := b.na.trans a
  refine ⟨a,?_,slack,side,?_,?_,?_,?_⟩
  · have out : c ∉ b.H := fun e => m.inner (mem_filter.mp e).1
    rw [m.all,card_insert_of_notMem out] at hi
    unfold Frame.J
    omega
  · intro x hx y hy adj
    rw [m.adj] at adj
    have := m.apart x y ((G.mem_neighborFinset x y).mp (mem_inter.mp adj).1)
      (mem_filter.mp (m.hi hx)).2
    exact (by have := (mem_filter.mp (m.hi hy)).2; omega)
  · intro x hx
    have wt : weight G c + b.B = 72 := by
      have z := weight_count b b.A
      have no : (b.A.filter fun x => b.d x = 9) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
        obtain ⟨ya,dy⟩ := mem_filter.mp hy
        have := side y ya
        omega
      have e : (∑ z ∈ b.A, b.d z) = weight G c := by simp only [m.degree,m.side,weight]
      rw [no,card_empty,e,nine] at z
      exact z
    have z := m.rows_weight x (mem_filter.mp hx).1
    rw [(mem_filter.mp hx).2] at z
    have := m.chosen.best x (m.hi hx)
    omega
  · intro x hx dx
    have z := m.rows_weight x hx
    have := cap x ((m.degree x).symm.trans dx)
    omega
  · intro z hz dz
    have adj : c ∈ G.neighborFinset z := (G.mem_neighborFinset z c).mpr
      ((G.mem_neighborFinset c z).mp (m.side ▸ hz)).symm
    have nc : (b.col z).card + 1 = b.d z := by
      simpa only [b.side.2.2] using (b.cols z hz).1
    have wt : (∑ x ∈ b.col z, b.d x) + 9 = weight G z := by
      rw [col_description G c b m.side m.inner m.col m.degree z hz]
      simp only [m.degree,← m.dc,weight,sum_erase_add _ _ adj]
    have w := weight_count b (b.col z)
    have eq : ((b.col z).filter fun z => b.d z = 9) = b.col z ∩ b.H := by
      ext y
      simp only [Frame.H,Frame.col,mem_inter,mem_filter]
      tauto
    rw [eq] at w
    have := cap z ((m.degree z).symm.trans dz)
    omega

end

section
variable {G : SimpleGraph (Fin 25)} [DecidableRel G.Adj] {b : Frame} {c : Fin 25}

lemma Sight.free (m : Sight G b c) (x) (z : b.gap (avoid G x) = 0) :
    outsideCost G x = 0 := by
  refine sum_eq_zero fun y hy => ?_
  have h := (loss_le b hy).trans z.le
  rw [m.degree] at h
  unfold missedCost
  rw [Nat.eq_zero_of_le_zero h,zero_mul]

lemma Sight.layer (m : Sight G b c) (r) (_rh : r ∈ b.H) :
    (G.neighborFinset c ∩ G.neighborFinset r).card = b.s r := by
  rw [inter_comm,← m.col]

lemma Sight.full_overlap (m : Sight G b c) (x) (hx : x ∈ b.C)
    (y) (hy : y ∈ b.C) :
    (G.neighborFinset y ∩ G.neighborFinset x).card =
      b.over x y + (b.D x ∩ b.D y).card := by
  have eq : G.neighborFinset y ∩ G.neighborFinset x =
      (b.S y ∩ b.S x) ∪ (b.D x ∩ b.D y) := by
    refine le_antisymm ?_ ?_
    · intro z hz
      rw [← m.partition x hx,← m.partition y hy] at hz
      have dis (s t) (hs : s ∈ b.C) (ht : t ∈ b.C) :
          z ∈ b.S s → z ∈ b.D t → False := fun a r =>
        disjoint_left.mp m.dis ((b.rows s hs).1 a) ((b.rows t ht).2.1 r)
      have := dis x y hx hy
      have := dis y x hy hx
      simp only [mem_union,mem_inter] at hz ⊢
      tauto
    · intro z hz
      rw [← m.partition x hx,← m.partition y hy]
      simp only [mem_union,mem_inter] at hz ⊢
      tauto
  rw [eq,card_union_of_disjoint]
  exact m.dis.mono (inter_subset_left.trans (b.rows y hy).1)
      (inter_subset_left.trans (b.rows x hx).2.1)

lemma Sight.twins (m : Sight G b c) (z : b.delta = 0) (two : b.J = 2)
    (x) (hx : x ∈ b.H) (y) (hy : y ∈ b.H) (ne : x ≠ y) :
    b.over x y + (b.D x ∩ b.D y).card ≤ b.s x := by
  have ok : RegularOutside G c := by
    intro w hw
    have := loss_le b hw
    rw [m.outside,m.degree] at this
    unfold loss at this
    omega
  have r := m.switch y hy
  have cost : outsideCost G y = outsideCost G c := by
    rw [m.free y (by omega),m.free c (m.outside.trans z)]
  have score := (m.chosen.ties ok y (m.hi hy) (r.2 (by omega))).2.2 cost
  have pair : b.H = {x,y} := by
    refine (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy)) ?_).symm
    rw [card_pair ne]
    exact two.le
  have out : c ∉ b.H := fun e => m.inner (mem_filter.mp e).1
  have dy := (mem_filter.mp (m.hi hy)).2
  have rev : (G.neighborFinset y ∩ G.neighborFinset c).card = b.s y := by
    rw [inter_comm,m.layer y hy]
  simp only [overlapScore,m.all,sum_insert out] at score
  simp only [pair,sum_pair ne,inter_self,
    card_neighborFinset_eq_degree,m.dc,dy,rev,m.layer x hx,m.layer y hy,
    m.full_overlap x (mem_filter.mp hx).1 y (mem_filter.mp hy).1] at score
  omega

end

section
variable {G : SimpleGraph (Fin 25)} [DecidableRel G.Adj] {b : Frame} {c : Fin 25}

lemma Sight.marked (m : Sight G b c) (x) (hx : x ∈ b.C) :
    missedCost G x = loss (b.d x) * b.u x := by
  have nc : c ∉ G.neighborFinset x := by
    intro q
    rw [m.ext] at hx
    exact mem_compl.mp (mem_erase.mp hx).2
      ((G.mem_neighborFinset c x).mpr ((G.mem_neighborFinset x c).mp q).symm)
  have e : G.neighborFinset x ∩ nines G = b.D x ∩ b.H := by
    rw [m.all,m.adj]
    ext y
    simp only [mem_inter,mem_insert]
    exact ⟨fun h => ⟨⟨h.1,(mem_filter.mp
      (h.2.resolve_left (fun e => nc (e ▸ h.1)))).1⟩,
      h.2.resolve_left (fun e => nc (e ▸ h.1))⟩,fun h => ⟨h.1.1,.inr h.2⟩⟩
  rw [missedCost,e,m.degree]

lemma Sight.full_cost (m : Sight G b c) {T U : Points} (sub : T ⊆ U)
    (sat : b.gap U ≤ b.gap T) :
    (∑ z ∈ U, missedCost G z) = ∑ z ∈ T, missedCost G z := by
  have ex : (∑ z ∈ U \ T, missedCost G z) = 0 := by
    refine sum_eq_zero fun z hz => ?_
    have l := omitted b sub (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2
    have e : loss (b.d z) = 0 := by omega
    rw [missedCost,← m.degree,e,zero_mul]
  have z := sum_sdiff sub (f := missedCost G)
  rwa [ex,zero_add,eq_comm] at z

lemma Sight.cost_change (m : Sight G b c) (f : Few b) (x) (hx : x ∈ b.C)
    (u : b.u x = 2) (full : b.delta = b.low x + b.ext x) (r) (rh : r ∈ b.H) :
    weight G r = weight G c ∧ outsideCost G r ≤ b.low x ∧
    ∀ y ∈ b.C \ b.D x, 0 < loss (b.d y) → r ∈ b.D y := by
  have j := f.j
  have all (z) (hz : z ∈ b.H) : z ∈ b.D x := by
    by_contra miss
    have := (high_action b x z hz).2 miss
    omega
  have sub : G.neighborFinset x ⊆ avoid G r := by
    have dis : Disjoint (b.S x ∪ b.D x) (b.S r ∪ b.D r) := by
      have rc := (mem_filter.mp rh).1
      refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨?_,?_⟩,
        disjoint_union_right.mpr ⟨?_,?_⟩⟩
      · exact (b.edge x hx r (all r rh)).2.1
      · exact m.dis.mono (b.rows x hx).1 (b.rows r rc).2.1
      · exact m.dis.symm.mono (b.rows x hx).2.1 (b.rows r rc).1
      · exact (b.edge x hx r (all r rh)).2.2
    rw [m.partition x hx,m.partition r (mem_filter.mp rh).1] at dis
    exact fun _ h => mem_compl.mpr (disjoint_left.mp dis h)
  have div := m.dis.mono (b.rows x hx).1 (b.rows x hx).2.1
  have g : b.gap (G.neighborFinset x) = b.delta := by
    rw [← m.partition x hx,Frame.gap,sum_union div]
    exact full.symm
  have w := m.switch r rh
  refine ⟨w.2 (g.ge.trans (gap_le b sub)),?_,?_⟩
  · rw [outsideCost,m.full_cost sub (w.1.trans_eq g.symm),← m.partition x hx,sum_union div]
    have zero : (∑ y ∈ b.D x, missedCost G y) = 0 := by
      refine sum_eq_zero fun y hy => ?_
      have e : b.D y ∩ b.H = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun t ht => ?_
        exact disjoint_left.mp (b.edge x hx y hy).2.2 (all t (mem_inter.mp ht).2)
          (mem_inter.mp ht).1
      rw [m.marked y ((b.rows x hx).2.1 hy),Frame.u,e,card_empty,mul_zero]
    rw [zero,add_zero]
    refine sum_le_sum fun y hy => ?_
    have single : G.neighborFinset y ∩ nines G ⊆ ({c} : Points) := by
      rw [m.all]
      intro z hz
      obtain ⟨yz,high⟩ := mem_inter.mp hz
      rcases mem_insert.mp high with eq|zh
      · exact mem_singleton.mpr eq
      have inc : y ∈ b.S z := by
        rw [m.col]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset z y).mpr ((G.mem_neighborFinset y z).mp yz).symm,
          (mem_inter.mp (m.col x ▸ hy)).2⟩
      exact False.elim (disjoint_left.mp (b.edge x hx z (all z zh)).2.1 hy inc)
    have one := card_le_card single
    rw [card_singleton] at one
    rw [missedCost,← m.degree]
    exact (Nat.mul_le_mul_left _ one).trans_eq (mul_one _)
  · intro y hy pos
    obtain ⟨yc,ny⟩ := mem_sdiff.mp hy
    by_contra miss
    have ac : y ∈ avoid G r := by
      rw [m.adj] at miss
      exact mem_compl.mpr fun e => miss (mem_inter.mpr ⟨(G.mem_neighborFinset y r).mpr
        ((G.mem_neighborFinset r y).mp e).symm,(mem_filter.mp rh).1⟩)
    have no : y ∉ G.neighborFinset x := by
      rw [m.adj] at ny
      exact fun q => ny (mem_inter.mpr ⟨q,yc⟩)
    have := omitted b sub ac no
    omega

end

section
variable {G : SimpleGraph (Fin 25)} [DecidableRel G.Adj] {b : Frame} {c : Fin 25}

lemma Sight.concentrated (m : Sight G b c) (f : Few b) (x) (hx : x ∈ b.C)
    (u : b.u x = 2) (full : b.delta = b.low x + b.ext x)
    (reg : RegularOutside G c) :
    b.low x = 0 ∧ outsideCost G c = 0 := by
  have up := (high_once b f x hx).1
  have j := f.j
  have two : b.J = 2 := by omega
  have lower : (∑ y ∈ b.C \ b.D x, 2 * loss (b.d y)) ≤ outsideCost G c := by
    have s : b.C \ b.D x ⊆ avoid G c := by
      exact sdiff_subset.trans (by rw [m.ext]; exact erase_subset _ _)
    refine le_trans ?_ (sum_le_sum_of_subset (f := missedCost G) s)
    refine sum_le_sum fun y hy => ?_
    have yc := (mem_sdiff.mp hy).1
    rw [m.marked y yc]
    by_cases zero : loss (b.d y) = 0
    · simp [zero]
    have sub : b.H ⊆ b.D y := fun r rh =>
      (m.cost_change f x hx u full r rh).2.2 y hy (Nat.pos_of_ne_zero zero)
    rw [Frame.u,inter_eq_right.mpr sub,mul_comm]
    exact Nat.mul_le_mul_left _ two.ge
  obtain ⟨r,rh⟩ := card_pos.mp (show 0 < b.J by omega)
  obtain ⟨w,upper,_⟩ := m.cost_change f x hx u full r rh
  have ord := (m.chosen.ties reg r (m.hi rh) w).2.1
  rw [← mul_sum] at lower
  have eq : b.gap (b.C \ b.D x) + b.ext x = b.delta := sum_sdiff (b.rows x hx).2.1
  change 2 * b.gap (b.C \ b.D x) ≤ outsideCost G c at lower
  omega

lemma Sight.forbid (m : Sight G b c) (f : Few b) (sum : b.m + b.delta = 99)
    (ok : ∀ y ∈ b.Y, b.d y = 7) (q : b.m = 97 ∨ ∃ y ∈ b.Y, 0 < b.u y)
    (x) (hx : x ∈ b.C) (d : b.d x = 8) (u : b.u x = 2) : False := by
  have full : b.delta = b.low x + b.ext x := by
    have a := f.normal x hx d
    have := touch_low b f x hx (by omega)
    omega
  obtain ⟨empty,cheap⟩ := m.concentrated f x hx u full (m.clean ok)
  rcases q with eq | ⟨y,hy,pos⟩
  · obtain ⟨a,hs⟩ := card_pos.mp (b.rows x hx).2.2.2.1
    have col : loss (b.d a) ≤ b.low x := loss_le b hs
    have normal := normal_cover b f eq a ((b.rows x hx).1 hs)
    have dis : Disjoint (b.D x) (b.col a) := disjoint_left.mpr fun y hy h =>
      disjoint_left.mp (b.edge x hx y hy).2.1 hs (mem_filter.mp h).2
    have sub : b.D x ∪ b.col a ⊆ b.C := union_subset (b.rows x hx).2.1 (filter_subset _ _)
    have w := gap_le b sub
    rw [Frame.gap,sum_union dis] at w
    change b.ext x + b.gap (b.col a) ≤ b.delta at w
    omega
  · have yc := (mem_filter.mp hy).1
    have ac : y ∈ avoid G c := (mem_erase.mp (m.ext ▸ yc)).2
    have h : missedCost G y ≤ outsideCost G c :=
      single_le_sum (f := missedCost G) (fun _ _ => Nat.zero_le _) ac
    rw [m.marked y yc] at h
    have := Nat.mul_pos (loss_in_rows b y hy).1 pos
    omega

end

lemma reduce_few (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (lo : 97 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 99)
    (deg : ∀ x, 3 ≤ G.degree x ∧ G.degree x ≤ 9)
    (bad : ∀ S : Points, (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (ind : ∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8)
    (cap : ∀ x, (G.degree x = 9 → weight G x + 31 ≤ G.edgeFinset.card) ∧
      (G.degree x = 8 → weight G x + 33 ≤ G.edgeFinset.card))
    (small : (nines G).card ≤ 3) (v) (hv : v ∈ nines G)
    (best : ∀ z ∈ nines G, weight G z ≤ weight G v) :
    ∃ b : Frame, Chosen b := by
  obtain ⟨c,hc⟩ := select_favorite G v hv best
  have dc := (mem_filter.mp hc.top).2
  have w := (cap c).1 dc
  let L := centered G tf sat c
  obtain ⟨b,side,rows,deg',a,edges,q,s,d⟩ :=
    realize G tf sat lo hi (fun x => (deg x).1) bad L 9 1
      ((G.card_neighborFinset_eq_degree c).trans dc) (card_singleton c)
      (fun x => (deg x).2) (G.edgeFinset.card-weight G c)
      (Nat.add_sub_of_le (show weight G c ≤ G.edgeFinset.card by omega)) (by decide)
  have ext : b.C = (avoid G c).erase c := by
    rw [rows]
    ext x
    simp only [Layout.C,L,centered,avoid,mem_sdiff,mem_erase,mem_singleton]
    tauto
  have m : Sight G b c := by
    refine ⟨hc,fun x => by rw [deg'],side,ext,fun x => ?_,fun x => ?_,ind⟩
    · rw [s]
      rfl
    · rw [d,rows]
  have slack : 5 ≤ b.g := by
    rw [Frame.g,q]
    omega
  have f := m.few a edges small slack (fun x => (cap x).2)
  exact ⟨b,f,m.twins,m.short,m.forbid f⟩

def par0 : Params := ⟨97,0,6,2,7,0,3,2,0⟩
def plane0 : Ledger := ⟨0,261,0,0,30⟩

def entries0 : List Ticket :=
  [⟨8,1,0,7,⟨0,(-318),570,0,0,0,0,0,0,0,372,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,0,0⟩⟩,
   ⟨8,2,0,0,⟨0,(-485),826,(-513),0,0,0,0,0,0,0,128,0,116,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0⟩⟩,
   ⟨8,3,0,6,⟨0,(-143),205,0,0,0,0,0,0,0,46,0,0,34,0,0,0⟩,⟨0,0,0,0,0,0,0,410,0,0,0,0,0,0,0,2,33,0⟩⟩,
   ⟨8,4,0,12,⟨0,0,(-6),0,0,0,0,0,0,0,18,0,0,6,0,0,0⟩,⟨0,0,0,0,0,0,0,435,0,0,0,0,0,0,0,1,0,0⟩⟩,
   ⟨8,5,0,4,⟨0,36,(-52),0,0,0,0,0,0,0,12,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,460,0,0,0,0,0,0,0,1,0,0⟩⟩,
   ⟨8,6,0,17,⟨0,(-533),1155,(-1494),0,0,0,0,0,0,36,0,28,138,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,0,0⟩⟩,
   ⟨8,7,0,8,⟨0,(-104),702,(-1267),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs0 : allPairs9 par0 plane0 entries0 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds0 : entries0.all (row9 par0 plane0) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved0 : Confirmed par0 plane0 entries0 :=
  ⟨by decide +kernel,pairs0,funds0⟩

def par1 : Params := ⟨97,1,7,2,8,0,3,2,0⟩
def plane1 : Ledger := ⟨683,(-8),0,0,0⟩

def entries1 : List Ticket :=
  [⟨8,1,0,2,⟨0,(-137),242,213,0,0,0,0,0,0,0,0,0,0,0,0,24⟩,⟨(-1156),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,0,11,⟨0,(-26),48,(-10),13,0,0,36,0,0,2,0,0,2,0,0,0⟩,⟨(-580),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,3,0,(-6),⟨0,(-5),7,(-10),8,0,0,0,5,0,2,0,0,2,0,0,0⟩,⟨(-583),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,4,0,9,⟨0,(-11),13,10,0,0,0,0,0,0,4,0,0,4,0,0,0⟩,⟨(-786),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,0,6,⟨0,(-28),46,10,0,0,0,0,0,0,8,0,0,8,0,0,0⟩,⟨(-1118),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,0,0,⟨0,0,4,10,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-1190),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,(-2),⟨0,1,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-1185),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,2,0,1191,⟨0,0,0,(-988),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,3,0,1187,⟨0,0,0,(-1163),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,4,0,1187,⟨0,0,0,(-1421),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,5,0,1187,⟨0,0,0,(-1807),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,6,0,1188,⟨0,0,0,(-2452),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,7,0,1188,⟨0,0,0,(-3741),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,1189,⟨0,0,0,(-7608),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,(-1),⟨0,0,194,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs1 : allPairs9 par1 plane1 entries1 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds1 : entries1.all (row9 par1 plane1) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved1 : Confirmed par1 plane1 entries1 :=
  ⟨by decide +kernel,pairs1,funds1⟩

def par2 : Params := ⟨97,2,8,2,9,0,3,2,0⟩
def plane2 : Ledger := ⟨102,0,0,0,0⟩

def entries2 : List Ticket :=
  [⟨8,1,0,3,⟨0,(-5),6,(-13),0,0,0,0,0,0,0,0,0,0,0,0,2⟩,⟨(-45),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2⟩⟩,
   ⟨8,2,0,2,⟨0,0,0,(-24),6,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-72),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,3,0,7,⟨0,(-1),1,(-14),6,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-109),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,4,0,2,⟨0,0,0,4,5,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-145),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,0,0,⟨0,2,(-3),15,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-172),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,0,1,⟨0,0,6,13,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-271),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,(-2),⟨0,0,2,252,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-266),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,2,0,267,⟨0,0,0,(-344),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-9),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,3,0,265,⟨0,0,0,(-392),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-44),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,4,0,264,⟨0,0,0,(-459),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-79),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,5,0,262,⟨0,0,0,(-559),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-114),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,6,0,261,⟨0,0,0,(-727),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-149),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,7,0,259,⟨0,0,0,(-1062),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-184),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,258,⟨0,0,0,(-2068),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-219),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,(-1),⟨0,0,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-327),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs2_0 : startPairs9 par2 plane2 10 entries2 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs2_1 : allPairs9 par2 plane2 (entries2.drop 10) = true := by decide +kernel

lemma pairs2 : allPairs9 par2 plane2 entries2 = true :=
  join_pairs par2 plane2 entries2 10 pairs2_0 (pairs2_1)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds2 : entries2.all (row9 par2 plane2) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved2 : Confirmed par2 plane2 entries2 :=
  ⟨by decide +kernel,pairs2,funds2⟩

def par3 : Params := ⟨98,1,6,2,6,0,3,2,0⟩
def plane3 : Ledger := ⟨0,5159,(-19802),6324,32⟩

def entries3 : List Ticket :=
  [⟨8,1,0,10,⟨(-56544),0,9297,(-3833),0,0,0,0,0,0,2212,0,0,0,0,0,0⟩,⟨15505,0,0,0,0,0,0,0,0,0,0,0,0,0,0,318,0,0⟩⟩,
   ⟨8,1,1,11,⟨(-50839),0,10131,(-3833),0,0,0,0,0,0,5348,0,0,0,0,0,0⟩,⟨0,574,(-2146),0,0,0,3710,0,0,0,0,0,0,0,0,348,0,0⟩⟩,
   ⟨8,2,0,12,⟨0,(-2727),2605,(-3383),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨47090,(-7680),0,0,0,0,0,0,0,0,0,0,0,0,0,188,0,0⟩⟩,
   ⟨8,2,1,16,⟨0,1490,(-3575),(-2611),314,0,0,0,0,0,66,0,0,0,0,0,0⟩,⟨0,(-6703),22146,0,0,0,38,0,0,0,0,0,0,0,0,8,0,0⟩⟩,
   ⟨8,3,0,11,⟨3685,0,(-2175),(-1982),991,0,0,0,0,0,158,0,0,0,0,0,0⟩,⟨43188,(-9418),0,0,0,0,0,0,0,0,0,0,0,0,0,0,1436,0⟩⟩,
   ⟨8,3,1,2,⟨(-22811),0,6149,(-11626),1372,0,0,0,0,0,0,768,1154,1486,0,0,0⟩,⟨0,(-9418),20262,0,0,0,5869,0,0,0,0,0,0,0,0,122,0,0⟩⟩,
   ⟨8,4,0,21,⟨17457,0,(-4251),(-846),780,0,0,0,0,0,0,0,106,52,0,0,0⟩,⟨32938,(-9039),0,0,0,0,0,0,0,0,0,0,0,0,0,25,0,0⟩⟩,
   ⟨8,4,1,12,⟨0,(-8413),18072,(-30485),0,0,0,0,0,0,0,330,2584,3192,0,188,0⟩,⟨0,(-9039),10076,0,0,0,12561,0,0,0,0,0,0,0,0,337,0,0⟩⟩,
   ⟨8,5,0,12,⟨0,2178,(-3421),(-2098),0,0,0,0,0,0,0,0,88,256,0,42,0⟩,⟨282,(-3603),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,1,9,⟨0,0,3542,(-17335),0,0,0,0,0,0,0,0,704,2114,0,0,0⟩,⟨(-19668),(-3600),0,0,0,0,5861,0,0,0,0,0,0,0,0,77,0,0⟩⟩,
   ⟨8,6,0,(-5),⟨(-84866),0,17010,(-11783),0,0,0,0,0,0,2012,0,188,2952,333,0,0⟩,⟨(-24240),(-397),0,0,0,0,0,0,0,0,0,0,0,0,0,241,0,0⟩⟩,
   ⟨8,6,1,13,⟨0,1866,(-1291),(-10868),0,0,0,0,0,0,0,0,176,1412,103,0,0⟩,⟨(-50895),299,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,11,⟨11925,0,1678,500,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-31205),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,1,6,⟨0,3074,1815,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-73162),(-6234),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,2,0,9,⟨0,(-14206),21540,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,17270,0,0,0,0,0,0,0,0,0,0,0,0,0,68,0,0⟩⟩,
   ⟨9,3,0,7,⟨0,(-9188),15377,0,0,0,0,0,0,0,106,0,0,0,0,0,0⟩,⟨0,3758,0,0,0,0,0,0,0,0,0,0,0,0,0,276,0,0⟩⟩,
   ⟨9,4,0,8,⟨0,(-1921),4584,0,1740,0,0,0,0,0,106,18,0,0,0,0,0⟩,⟨0,3301,0,0,0,141,0,0,0,0,0,0,0,0,0,0,623,0⟩⟩,
   ⟨9,5,0,27,⟨0,(-1909),0,0,0,0,0,0,0,0,0,0,0,0,728,248,0⟩,⟨0,0,0,0,0,4577,0,0,0,0,0,0,0,0,0,5,0,0⟩⟩,
   ⟨9,6,0,11,⟨0,124,4817,(-6902),0,0,0,0,0,0,0,0,134,2110,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,7,0,9,⟨0,326,4542,(-29242),0,0,0,0,0,0,0,0,208,4718,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,10,⟨0,0,16420,(-45176),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,12,⟨0,2624,13286,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs3_0 : startPairs9 par3 plane3 7 entries3 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs3_1 : allPairs9 par3 plane3 (entries3.drop 7) = true := by decide +kernel

lemma pairs3 : allPairs9 par3 plane3 entries3 = true :=
  join_pairs par3 plane3 entries3 7 pairs3_0 (pairs3_1)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds3 : entries3.all (row9 par3 plane3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved3 : Confirmed par3 plane3 entries3 :=
  ⟨by decide +kernel,pairs3,funds3⟩

def par4 : Params := ⟨98,2,7,2,7,0,3,2,0⟩
def plane4 : Ledger := ⟨0,6079,6585,9741,0⟩

def entries4 : List Ticket :=
  [⟨8,1,0,(-5),⟨0,(-20671),33953,(-5248),16316,0,0,0,0,0,6248,0,0,882,0,0,0⟩,⟨17999,(-9627),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,1,1,1,⟨(-208044),0,49446,(-5248),25655,0,0,0,0,0,16872,0,0,0,0,0,0⟩,⟨(-3577),(-10059),(-11099),0,0,0,11505,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,0,6,⟨(-72166),0,13017,(-5206),6372,0,0,18306,0,0,1614,0,0,842,0,0,112⟩,⟨0,(-11151),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,1,1,⟨0,(-10000),25729,(-29552),14578,0,0,26664,0,0,0,4576,0,0,0,0,0⟩,⟨6418,(-11264),(-3205),0,0,0,22791,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,3,0,1,⟨0,907,(-3367),(-3330),3693,0,0,0,2858,0,210,0,0,0,0,0,0⟩,⟨3245,(-11474),0,0,631,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,3,1,(-2),⟨0,1177,288,(-8294),4759,0,0,0,5241,0,0,338,500,0,0,0,0⟩,⟨(-2875),(-11474),(-658),0,0,0,4884,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,4,0,19,⟨30172,0,(-7643),943,717,0,0,0,0,0,272,0,56,0,0,8,0⟩,⟨4851,(-12245),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,4,1,(-3),⟨0,4465,(-4929),(-6750),1884,0,0,0,0,0,0,72,636,258,0,0,0⟩,⟨(-8151),(-11814),0,0,0,0,3641,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,0,1,⟨0,0,(-486),(-5090),0,0,0,0,0,0,522,0,246,1312,0,164,0⟩,⟨(-4209),(-11707),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,1,12,⟨15504,0,948,(-12933),0,0,0,0,0,0,16,0,578,1582,0,0,0⟩,⟨(-11342),(-11349),(-631),0,0,0,4049,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,0,8,⟨(-66634),0,16961,3330,0,0,0,0,0,0,3154,0,56,2376,6,0,0⟩,⟨(-9938),(-13549),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,1,(-1),⟨0,(-8713),14175,(-4195),0,0,0,0,0,0,3538,0,0,3744,395,0,0⟩,⟨(-31553),(-7402),1620,2114,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,4,⟨(-43058),0,18881,(-8430),0,0,0,0,0,0,1198,0,0,0,0,0,0⟩,⟨0,(-15561),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,1,6,⟨0,(-4644),20484,(-6393),0,0,0,0,0,0,1450,0,0,0,0,0,0⟩,⟨1991,(-17076),(-17565),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,2,0,(-5),⟨(-99263),0,23006,2575,2241,0,0,0,0,0,1196,345,0,2098,0,0,0⟩,⟨(-4467),(-7383),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4380⟩⟩,
   ⟨9,3,0,6,⟨22365,0,2611,(-9816),3450,0,0,0,4403,0,0,393,0,164,0,0,0⟩,⟨2183,(-8717),0,0,4958,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,4,0,(-8),⟨0,8095,(-4573),(-4401),0,0,0,0,0,0,0,0,328,0,0,16,0⟩,⟨(-26829),(-6089),0,0,2246,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,5,0,(-2),⟨24414,0,1854,(-8891),0,0,0,0,0,0,1460,0,0,392,702,154,0⟩,⟨(-33952),(-6297),0,0,0,2613,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,6,0,(-2),⟨51530,0,(-3397),(-71974),0,0,0,0,0,0,158,0,146,1594,2332,0,0⟩,⟨(-41023),(-4082),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,7,0,(-1),⟨0,13192,0,(-90426),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-78892),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,(-2),⟨50669,0,22815,(-143485),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-21681),(-17106),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,(-1),⟨0,0,36620,0,0,0,0,0,0,0,1650,0,0,0,0,0,0⟩,⟨(-45592),(-11516),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs4_0 : startPairs9 par4 plane4 6 entries4 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs4_1 : startPairs9 par4 plane4 9 (entries4.drop 6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs4_2 : allPairs9 par4 plane4 ((entries4.drop 6).drop 9) = true := by decide +kernel

lemma pairs4 : allPairs9 par4 plane4 entries4 = true :=
  join_pairs par4 plane4 entries4 6 pairs4_0 (join_pairs par4 plane4 (entries4.drop 6) 9 pairs4_1 (pairs4_2))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds4 : entries4.all (row9 par4 plane4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved4 : Confirmed par4 plane4 entries4 :=
  ⟨by decide +kernel,pairs4,funds4⟩

def par5 : Params := ⟨99,2,6,1,5,0,3,1,0⟩
def plane5 : Ledger := ⟨0,242101,728103,(-204585),95⟩

def entries5 : List Ticket :=
  [⟨8,1,0,(-6),⟨0,(-17446),(-199068),5494,0,0,0,0,0,0,3802,0,0,0,0,0,0⟩,⟨(-3929413),722353,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,1,1,(-1),⟨(-922467),0,(-76637),(-152),0,0,0,0,0,0,18682,0,0,0,0,0,0⟩,⟨(-3741031),717301,1408252,0,0,0,9828,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,1,2,(-1),⟨(-1701144),0,48337,(-14541),0,0,0,0,0,0,32308,0,0,0,0,0,0⟩,⟨0,681031,(-2007908),0,0,0,1573,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,0,3,⟨0,36463,(-231585),(-4855),0,0,0,0,0,0,5020,0,0,848,0,0,0⟩,⟨(-3124072),566865,0,0,0,0,0,0,0,0,0,0,0,27472,0,920,0,8389⟩⟩,
   ⟨8,2,1,(-3),⟨(-362674),0,(-137761),(-12158),0,0,0,0,0,0,2526,0,0,0,0,0,0⟩,⟨(-2883098),567587,1342024,0,0,0,7101,0,0,0,0,0,0,17938,0,452,0,4502⟩⟩,
   ⟨8,2,2,4,⟨0,(-133034),(-36362),(-9325),0,0,0,0,0,0,158,0,0,0,0,0,0⟩,⟨0,548502,(-1122024),0,0,0,0,0,0,0,0,0,0,0,0,238,0,1441⟩⟩,
   ⟨8,3,0,(-3),⟨0,95599,(-269728),(-3478),17747,0,0,0,0,0,476,0,0,0,0,0,0⟩,⟨(-2426694),421248,0,0,0,0,0,0,0,0,0,0,0,0,22213,0,0,0⟩⟩,
   ⟨8,3,1,(-8),⟨11144,0,(-149743),(-23594),5376,0,0,0,0,0,1080,1558,3412,82,0,0,0⟩,⟨(-2137397),421248,1356967,0,0,0,17225,0,0,0,0,0,0,2041,3608,538,0,0⟩⟩,
   ⟨8,3,2,8,⟨(-698463),0,(-41741),(-38515),713,0,0,0,0,0,0,2801,2246,0,0,0,0⟩,⟨0,413942,(-559022),0,0,0,25009,0,0,0,0,0,9,0,0,332,0,0⟩⟩,
   ⟨8,4,0,1,⟨1170521,0,(-292029),152,0,0,0,0,0,0,0,0,296,0,0,0,0⟩,⟨(-1643697),293171,0,0,56,0,0,0,0,0,0,0,0,11817,11539,0,0,0⟩⟩,
   ⟨8,4,1,(-8),⟨0,57025,(-180007),(-29306),1263,0,0,0,0,0,0,0,3664,0,0,0,0⟩,⟨(-1512839),293171,1375015,0,0,0,16888,0,0,0,0,0,0,56767,3511,0,0,0⟩⟩,
   ⟨8,4,2,(-12),⟨(-410405),0,(-43584),(-98269),0,0,0,0,0,0,0,0,8500,4838,0,1156,0⟩,⟨0,293171,0,0,0,0,36238,0,0,0,0,0,18135,17812,2847,0,0,0⟩⟩,
   ⟨8,5,0,1,⟨0,181168,(-291487),(-22086),0,0,0,0,0,0,0,0,636,1206,0,774,0⟩,⟨(-1283730),195447,0,0,0,0,0,0,0,0,0,0,0,15931,0,0,0,0⟩⟩,
   ⟨8,5,1,(-1),⟨0,75918,(-149192),(-65365),0,0,0,0,0,0,0,0,3006,5146,208,0,0⟩,⟨(-1007584),195447,1366383,0,0,0,22171,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,2,(-2),⟨0,(-31436),(-41415),(-121856),0,0,0,0,0,0,0,0,3318,3790,4414,0,0⟩,⟨498529,194725,0,0,0,0,9713,0,0,0,0,0,26315,0,0,0,0,0⟩⟩,
   ⟨8,6,0,(-16),⟨(-1223598),0,201753,(-795954),0,0,0,0,0,0,0,0,682,125724,1481,0,0⟩,⟨(-948077),102346,0,120847,0,0,0,0,0,0,0,0,0,11407,354713,0,0,0⟩⟩,
   ⟨8,6,1,(-8),⟨0,76635,(-122195),(-251493),0,0,0,0,0,0,0,0,1522,21674,3855,0,0⟩,⟨(-538049),103012,1249538,0,0,0,0,0,0,0,0,0,0,0,19959,52,0,0⟩⟩,
   ⟨8,6,2,(-16),⟨0,0,(-19624),(-98697),0,0,0,0,0,0,0,0,1156,14350,0,0,0⟩,⟨980089,115334,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,23,⟨0,0,138763,(-5494),0,0,0,0,0,0,45790,0,338,44112,0,0,0⟩,⟨(-297377),0,0,0,0,0,0,0,0,0,0,0,0,0,0,4528,0,0⟩⟩,
   ⟨8,7,1,(-15),⟨(-1483),0,110583,(-5494),0,0,0,0,0,0,24660,0,0,23550,0,0,0⟩,⟨0,0,1260318,0,0,0,0,0,0,0,0,0,0,0,0,2232,0,0⟩⟩,
   ⟨9,2,0,0,⟨0,333123,(-562930),(-1316378),0,0,0,0,0,0,3802,0,0,0,0,0,0⟩,⟨(-3027073),381625,0,0,0,0,0,0,0,0,0,0,0,0,0,1613,0,0⟩⟩,
   ⟨9,3,0,0,⟨0,268425,(-442682),(-1375481),0,0,0,5420,0,0,8932,0,0,7984,0,0,0⟩,⟨(-2136592),240800,0,0,1896,0,0,0,0,0,0,18872,0,0,25295,1850,0,0⟩⟩,
   ⟨9,4,0,(-17),⟨2180005,0,(-428743),(-1397220),14890,0,0,0,0,0,0,249,1578,0,0,462,0⟩,⟨(-927119),106583,0,0,9244,0,0,0,0,0,0,6794,0,0,23807,0,0,0⟩⟩,
   ⟨9,5,0,(-2),⟨1808064,0,(-346453),(-1407484),0,0,0,0,0,0,0,0,334,0,1428,202,0⟩,⟨(-128600),0,0,0,0,4145,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,6,0,(-3),⟨0,147837,(-197304),(-1508923),0,0,0,0,0,0,0,0,1000,11234,898,0,0⟩,⟨384794,(-85089),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,7,0,(-13),⟨0,63526,(-49816),(-1776936),0,0,0,0,0,0,0,0,1264,31208,0,0,0⟩,⟨1107071,(-163446),0,0,0,0,0,0,0,0,0,0,0,0,0,478,0,0⟩⟩,
   ⟨9,8,0,4,⟨0,0,121401,(-1696100),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨1947073,(-268294),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,2249,⟨0,(-72972),265487,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨2772556,(-374022),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_0 : startPairs9 par5 plane5 6 entries5 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_1 : startPairs9 par5 plane5 5 (entries5.drop 6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_2 : startPairs9 par5 plane5 9 ((entries5.drop 6).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_3 : allPairs9 par5 plane5 (((entries5.drop 6).drop 5).drop 9) = true := by decide +kernel

lemma pairs5 : allPairs9 par5 plane5 entries5 = true :=
  join_pairs par5 plane5 entries5 6 pairs5_0 (join_pairs par5 plane5 (entries5.drop 6) 5 pairs5_1 (join_pairs par5 plane5 ((entries5.drop 6).drop 5) 9 pairs5_2 (pairs5_3)))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds5 : entries5.all (row9 par5 plane5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved5 : Confirmed par5 plane5 entries5 :=
  ⟨by decide +kernel,pairs5,funds5⟩

def par6 : Params := ⟨99,2,6,1,2,0,3,0,2⟩
def plane6 : Ledger := ⟨0,18659,(-22638),7949,206⟩

def entries6 : List Ticket :=
  [⟨8,2,0,10,⟨0,(-4873),(-1402),(-9945),9531,0,0,0,0,0,1012,0,0,0,0,0,0⟩,⟨27319,(-150),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2728⟩⟩,
   ⟨8,2,1,10,⟨0,(-5752),6995,(-22979),11263,1606,0,0,0,0,0,2637,0,0,0,0,0⟩,⟨12425,0,(-17544),0,0,0,12022,0,0,0,0,0,0,0,0,0,0,2027⟩⟩,
   ⟨8,2,2,6,⟨(-37994),0,8876,(-24998),9811,0,0,0,0,0,0,3142,0,0,0,0,0⟩,⟨0,(-301),(-23697),0,0,0,14041,0,0,0,0,0,0,0,0,0,0,1939⟩⟩,
   ⟨8,3,0,1,⟨37563,0,(-14299),(-6434),2777,0,0,0,0,0,632,92,92,0,0,0,0⟩,⟨51150,(-8739),0,0,0,0,0,0,0,0,0,0,0,0,0,120,748,0⟩⟩,
   ⟨8,3,1,(-7),⟨14721,0,(-5347),(-15194),2475,425,0,0,0,0,0,586,1672,1142,0,0,0⟩,⟨33270,(-8702),(-16539),0,0,0,5219,0,0,0,0,0,0,0,0,137,571,0⟩⟩,
   ⟨8,3,2,(-1),⟨12993,0,(-1572),(-17883),2176,223,0,0,0,0,0,772,2160,1496,0,0,0⟩,⟨0,(-9039),2319,0,0,0,7067,0,0,0,0,0,187,0,0,100,396,0⟩⟩,
   ⟨8,4,0,7,⟨0,9823,(-18625),(-4102),2216,0,0,0,0,0,176,78,460,90,0,0,0⟩,⟨45439,(-13523),0,0,0,0,0,0,0,0,0,0,0,0,0,55,0,0⟩⟩,
   ⟨8,4,1,17,⟨10933,0,954,(-22431),0,0,0,0,0,0,0,294,2416,2872,0,0,0⟩,⟨29098,(-13372),(-13400),0,0,0,9129,0,0,0,0,0,0,0,0,183,851,0⟩⟩,
   ⟨8,4,2,16,⟨1380,0,6515,(-27526),0,0,0,0,0,0,0,388,2828,3540,0,0,0⟩,⟨0,(-13823),(-14304),0,0,0,11320,0,0,0,0,0,3365,0,0,193,0,0⟩⟩,
   ⟨8,5,0,7,⟨85080,0,(-15708),(-12121),0,0,0,0,0,0,0,0,488,1186,0,14,0⟩,⟨31604,(-13157),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,1,(-1),⟨0,8729,(-7681),(-25399),0,0,0,0,0,0,0,0,908,2316,0,0,0⟩,⟨5241,(-13083),(-13172),0,0,0,4705,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,2,18,⟨0,6733,(-5065),(-32023),0,0,0,0,0,0,0,0,1022,2496,504,0,0⟩,⟨(-49195),(-13233),0,0,0,0,3159,0,0,0,0,0,5669,0,0,0,0,0⟩⟩,
   ⟨8,6,0,17,⟨22474,0,(-2675),4763,0,0,0,0,0,0,2822,0,0,2808,0,226,0⟩,⟨7072,(-13731),0,7220,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,1,19,⟨0,0,8045,(-26115),0,0,0,0,0,0,2274,0,466,5110,0,0,0⟩,⟨(-14093),(-13393),(-36280),0,0,0,0,0,0,0,0,0,0,0,0,103,0,0⟩⟩,
   ⟨8,6,2,28,⟨0,8333,(-2101),0,0,0,0,0,0,0,0,0,536,3792,0,0,0⟩,⟨(-97864),(-14031),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,(-16),⟨48244,0,6819,(-3076),0,0,0,0,0,0,1404,0,88,0,0,0,0⟩,⟨0,(-16064),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,1,35,⟨49993,0,9841,(-10720),0,0,0,0,0,0,1058,0,116,0,0,0,0⟩,⟨(-13761),(-15914),(-35925),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,2,0,16,⟨0,(-22642),25705,7229,0,0,0,0,0,0,2050,0,0,198,0,0,0⟩,⟨(-5655),16590,0,0,0,0,0,0,0,0,0,0,0,0,0,770,0,0⟩⟩,
   ⟨9,3,0,13,⟨0,(-17402),22048,7803,2449,0,0,0,0,0,2428,0,0,1686,0,0,0⟩,⟨7318,6397,0,0,0,0,0,0,0,0,0,765,0,0,0,549,0,0⟩⟩,
   ⟨9,4,0,32,⟨0,0,0,9789,2853,0,0,0,0,0,294,0,302,0,0,12,0⟩,⟨0,(-178),0,0,0,428,0,0,0,0,0,1065,0,0,0,151,0,0⟩⟩,
   ⟨9,5,0,8,⟨0,1867,2640,0,0,0,0,0,0,0,122,0,398,1304,0,364,0⟩,⟨(-31387),(-1071),0,0,0,686,0,0,0,0,0,0,0,0,0,0,723,0⟩⟩,
   ⟨9,6,0,10,⟨0,599,5094,(-73519),0,0,0,0,0,0,134,0,352,2700,2315,706,0⟩,⟨(-74324),153,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,7,0,5,⟨(-2626),0,21641,(-76001),0,0,0,0,0,0,0,0,450,5424,0,0,0⟩,⟨(-112905),1226,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,155826,⟨0,0,0,(-303159),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-103874),(-3402),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,7097,⟨(-1957),0,47481,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-86418),(-19164),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs6_0 : startPairs9 par6 plane6 5 entries6 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs6_1 : startPairs9 par6 plane6 6 (entries6.drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs6_2 : allPairs9 par6 plane6 ((entries6.drop 5).drop 6) = true := by decide +kernel

lemma pairs6 : allPairs9 par6 plane6 entries6 = true :=
  join_pairs par6 plane6 entries6 5 pairs6_0 (join_pairs par6 plane6 (entries6.drop 5) 6 pairs6_1 (pairs6_2))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds6 : entries6.all (row9 par6 plane6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved6 : Confirmed par6 plane6 entries6 :=
  ⟨by decide +kernel,pairs6,funds6⟩

def par7 : Params := ⟨99,2,6,3,5,0,3,0,0⟩
def plane7 : Ledger := ⟨0,3692,(-6235),37233,7⟩

def entries7 : List Ticket :=
  [⟨8,2,0,1,⟨(-40919),0,6644,(-2785),5102,0,0,0,0,0,680,0,0,0,0,0,372⟩,⟨178426,(-54129),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1411⟩⟩,
   ⟨8,2,1,2,⟨(-10329),0,18881,(-29097),13383,5128,0,0,0,0,0,5382,0,0,0,0,0⟩,⟨122615,(-53528),(-118666),0,0,0,23505,0,0,0,0,0,0,0,0,0,0,457⟩⟩,
   ⟨8,2,2,5,⟨0,7329,15946,(-33189),12937,0,0,0,0,0,0,6288,0,12,0,0,0⟩,⟨0,(-54164),(-50454),0,0,0,27351,0,0,0,0,0,0,0,0,0,0,2040⟩⟩,
   ⟨8,3,0,(-4),⟨1615,0,(-1570),(-1418),822,0,0,0,0,0,0,0,46,0,0,0,0⟩,⟨166302,(-55320),0,0,0,0,0,0,0,0,0,0,0,0,0,82,0,0⟩⟩,
   ⟨8,3,1,1,⟨48629,0,0,(-9490),1786,94,0,0,0,0,188,338,780,770,0,0,0⟩,⟨115164,(-55259),(-115082),0,0,0,4308,0,0,0,0,0,0,0,0,0,1664,0⟩⟩,
   ⟨8,3,2,0,⟨95729,0,1320,(-14880),1539,0,0,0,0,0,0,787,1648,1550,0,0,0⟩,⟨0,(-56260),(-52076),0,0,0,7803,0,0,0,0,0,819,0,0,0,1900,0⟩⟩,
   ⟨8,4,0,(-18),⟨9344,0,(-2643),(-179),1441,0,0,0,0,0,216,0,68,0,0,38,0⟩,⟨136980,(-53228),0,0,0,0,0,0,0,0,0,0,0,0,0,0,1106,0⟩⟩,
   ⟨8,4,1,(-9),⟨(-25256),0,18823,(-26515),0,0,0,0,0,0,0,458,2276,3724,0,0,0⟩,⟨67409,(-53089),(-105184),0,0,0,12423,0,0,0,0,0,0,0,0,302,0,0⟩⟩,
   ⟨8,4,2,(-12),⟨0,0,24797,(-34795),0,0,0,0,0,0,0,758,2862,5216,0,0,0⟩,⟨0,(-53952),(-129735),0,0,0,16271,0,0,0,0,0,8394,0,0,365,0,0⟩⟩,
   ⟨8,5,0,(-3),⟨14546,0,(-2777),256,0,0,0,0,0,0,0,0,106,108,0,0,0⟩,⟨88042,(-46847),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,1,(-12),⟨49516,0,1940,(-19440),0,0,0,0,0,0,0,0,660,1592,110,0,0⟩,⟨24255,(-45983),(-106895),0,0,0,6105,0,0,0,0,0,0,0,0,69,0,0⟩⟩,
   ⟨8,5,2,(-5),⟨0,15284,(-3445),(-16704),0,0,0,0,0,0,0,0,748,2160,0,0,0⟩,⟨(-171040),(-47271),0,0,0,0,5471,0,0,0,0,0,7065,0,0,0,0,0⟩⟩,
   ⟨8,6,0,6,⟨0,47,(-2287),(-3485),0,0,0,0,0,0,134,0,0,152,442,104,0⟩,⟨44198,(-41178),0,2601,0,0,0,0,0,0,0,0,0,0,0,0,327,0⟩⟩,
   ⟨8,6,1,(-19),⟨0,5742,(-1139),(-14227),0,0,0,0,0,0,1034,0,40,824,734,0,0⟩,⟨(-20362),(-40601),(-120260),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,2,15,⟨0,16884,(-9200),0,0,0,0,0,0,0,0,0,216,1314,412,0,0⟩,⟨(-213726),(-42756),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,(-2),⟨10401,0,372,(-13900),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,(-35147),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,3,0,(-10),⟨0,(-14148),31844,112587,584,0,0,0,0,0,312,0,0,294,0,0,0⟩,⟨23393,(-5194),0,0,0,0,0,0,0,0,0,570,0,0,0,257,0,0⟩⟩,
   ⟨9,4,0,(-1),⟨0,0,19430,108975,2552,0,0,0,0,0,0,0,126,0,0,54,0⟩,⟨(-57020),(-6149),0,0,1547,0,0,0,0,0,0,2937,0,0,0,56,0,0⟩⟩,
   ⟨9,5,0,14,⟨0,7667,12056,86209,0,0,0,0,0,0,0,0,0,456,379,1028,0⟩,⟨(-156594),0,0,0,0,725,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,6,0,2,⟨108277,0,5118,0,0,0,0,0,0,0,0,0,0,5616,1300,5796,0⟩,⟨(-254371),7541,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0⟩⟩,
   ⟨9,7,0,(-6),⟨0,30937,0,11723,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-392445),18833,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,302332,⟨0,0,0,(-30612),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-418713),16451,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,2184,⟨305063,0,13286,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-452667),6878,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs7_0 : startPairs9 par7 plane7 5 entries7 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs7_1 : startPairs9 par7 plane7 8 (entries7.drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs7_2 : allPairs9 par7 plane7 ((entries7.drop 5).drop 8) = true := by decide +kernel

lemma pairs7 : allPairs9 par7 plane7 entries7 = true :=
  join_pairs par7 plane7 entries7 5 pairs7_0 (join_pairs par7 plane7 (entries7.drop 5) 8 pairs7_1 (pairs7_2))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds7 : entries7.all (row9 par7 plane7) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved7 : Confirmed par7 plane7 entries7 :=
  ⟨by decide +kernel,pairs7,funds7⟩

def par8 : Params := ⟨97,1,6,2,7,7,3,2,0⟩
def plane8 : Ledger := ⟨(-1587),(-22098),(-24855),1595,0⟩

def entries8 : List Ticket :=
  [⟨7,2,0,10,⟨0,(-6142),24461,(-179),0,312,0,0,0,0,90,0,0,0,0,0,0⟩,⟨(-1531),(-3551),0,0,0,0,0,0,0,0,0,0,0,0,0,52,0,0⟩⟩,
   ⟨7,2,1,6,⟨(-37854),0,22170,0,282,0,0,1127,0,0,0,0,0,0,0,0,0⟩,⟨0,(-3042),(-14150),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,3,0,9,⟨0,(-8877),23973,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨23214,(-3060),0,0,0,0,0,0,0,0,0,0,0,0,0,42,0,0⟩⟩,
   ⟨7,3,1,7,⟨0,(-7360),21512,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,(-3520),20908,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,4,0,2,⟨0,(-11699),23592,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨44056,(-1497),0,0,0,0,0,0,0,0,0,0,0,0,0,30,0,0⟩⟩,
   ⟨7,4,1,11,⟨0,(-10637),22019,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,(-2136),43756,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,0,16,⟨(-132686),0,27398,(-610),0,0,0,0,0,0,0,0,30,130,0,0,0⟩,⟨56235,(-1918),0,0,0,0,0,0,0,0,0,0,0,0,0,68,0,0⟩⟩,
   ⟨7,5,1,20,⟨0,(-16042),25678,(-1873),0,0,0,0,0,0,0,0,116,770,0,0,0⟩,⟨0,(-1733),67994,0,0,0,0,0,0,0,0,0,0,0,0,56,0,0⟩⟩,
   ⟨7,6,0,8,⟨0,(-19175),26689,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨87666,1268,0,0,0,0,0,0,0,0,0,0,0,0,0,46,0,0⟩⟩,
   ⟨7,6,1,11,⟨0,(-17250),23193,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨62628,4214,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,1,0,8,⟨(-95970),7612,26476,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-54990),0,0,0,0,0,0,0,0,0,0,0,0,0,0,52,0,0⟩⟩,
   ⟨8,1,1,8,⟨(-86135),5271,29273,0,0,0,0,0,0,0,2544,0,0,0,0,0,0⟩,⟨0,0,(-58354),0,0,0,2544,0,0,0,0,0,0,0,0,141,0,0⟩⟩,
   ⟨8,2,0,10,⟨(-81809),3613,25180,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-12581),(-2851),0,0,0,0,0,0,0,0,0,0,0,0,0,19,0,0⟩⟩,
   ⟨8,2,1,8,⟨(-72375),0,29074,0,0,0,0,0,0,0,722,0,0,722,0,0,0⟩,⟨0,(-2851),(-17386),0,0,0,0,0,0,0,0,0,0,0,0,70,0,0⟩⟩,
   ⟨8,3,0,3,⟨(-89043),1784,24691,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨14069,(-3070),0,0,0,0,0,0,0,0,0,0,0,0,0,0,376,0⟩⟩,
   ⟨8,3,1,(-11),⟨(-61848),(-10514),41984,(-12920),975,0,0,0,0,0,0,1077,1178,2154,0,0,0⟩,⟨0,(-3070),9748,0,0,0,7639,0,0,0,0,0,0,0,0,207,0,0⟩⟩,
   ⟨8,4,0,15,⟨(-102352),643,24315,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨35903,(-2292),0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0⟩⟩,
   ⟨8,4,1,(-5),⟨543,(-28537),56987,(-30432),0,0,0,0,0,0,0,632,2434,3860,0,36,0⟩,⟨0,(-2292),40644,0,0,0,17635,3004,0,0,0,0,0,0,0,463,0,0⟩⟩,
   ⟨8,5,0,5,⟨(-121524),0,24315,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨51826,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,1,9,⟨0,(-20168),33527,(-21702),0,83,0,0,0,0,0,0,576,1396,329,0,0⟩,⟨0,0,57995,0,0,0,9309,3803,0,0,0,0,0,0,0,155,0,0⟩⟩,
   ⟨8,6,0,4,⟨(-130566),(-6568),31898,0,0,0,0,0,0,0,866,0,0,866,0,0,0⟩,⟨77005,1643,0,0,0,0,0,0,0,0,0,0,0,0,0,94,0,0⟩⟩,
   ⟨8,6,1,1,⟨(-126052),(-1985),23912,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨61371,1643,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,4,⟨(-143644),(-3848),25630,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨94969,2088,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,1,7,⟨(-137885),(-4193),25512,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨80517,2614,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,2,0,7,⟨216339,(-28871),7409,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,1716,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,3,0,10,⟨2817,(-4509),6973,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,(-2597),0,0,0,0,0,0,0,0,0,0,0,0,0,134,0,0⟩⟩,
   ⟨9,4,0,6,⟨(-27461),0,0,0,924,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,5,0,14,⟨9042,(-9804),(-37),0,0,0,0,0,0,0,0,0,76,0,568,88,0⟩,⟨0,(-8203),0,0,0,1613,0,0,0,0,0,0,0,0,0,64,0,0⟩⟩,
   ⟨9,6,0,5,⟨13591,(-10846),(-841),0,0,0,0,0,0,0,0,0,46,922,0,0,0⟩,⟨0,(-6233),0,0,0,0,0,0,0,0,0,0,0,0,0,19,0,0⟩⟩,
   ⟨9,7,0,13,⟨0,(-13448),2004,0,0,0,0,0,0,0,770,0,0,770,0,0,0⟩,⟨0,630,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,289,⟨(-95832),0,(-4898),(-36305),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,4,⟨(-96914),(-5674),699,0,0,0,0,0,0,0,516,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs8_0 : startPairs9 par8 plane8 5 entries8 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs8_1 : startPairs9 par8 plane8 5 (entries8.drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs8_2 : startPairs9 par8 plane8 7 ((entries8.drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs8_3 : allPairs9 par8 plane8 (((entries8.drop 5).drop 5).drop 7) = true := by decide +kernel

lemma pairs8 : allPairs9 par8 plane8 entries8 = true :=
  join_pairs par8 plane8 entries8 5 pairs8_0 (join_pairs par8 plane8 (entries8.drop 5) 5 pairs8_1 (join_pairs par8 plane8 ((entries8.drop 5).drop 5) 7 pairs8_2 (pairs8_3)))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds8 : entries8.all (row9 par8 plane8) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved8 : Confirmed par8 plane8 entries8 :=
  ⟨by decide +kernel,pairs8,funds8⟩

def par9 : Params := ⟨97,2,7,2,8,7,3,2,0⟩
def plane9 : Ledger := ⟨(-16144),22196,(-306844),(-5151),0⟩

def entries9 : List Ticket :=
  [⟨7,1,0,1,⟨0,4538,(-21001),(-3436),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨370212,(-2127),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1205⟩⟩,
   ⟨7,1,1,(-3),⟨0,2664,(-19624),(-625),0,0,0,0,0,0,746,0,0,0,0,0,0⟩,⟨369563,0,1307,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1747⟩⟩,
   ⟨7,1,2,4,⟨0,816,(-17214),(-2995),717,0,0,0,0,0,3134,0,0,0,0,0,18⟩,⟨0,(-2370),389668,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2267⟩⟩,
   ⟨7,2,0,(-1),⟨75108,0,(-25214),(-2506),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨358628,(-560),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,2,1,3,⟨0,7894,(-23942),(-2013),280,0,0,0,0,0,134,342,0,0,0,0,0⟩,⟨355284,(-387),1818,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,2,2,1,⟨0,6080,(-21080),(-6496),1658,0,0,0,863,0,910,1318,0,0,0,0,0⟩,⟨0,(-3438),378465,0,0,0,2165,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,3,0,3,⟨0,11780,(-22607),(-8439),0,0,0,0,0,0,0,140,0,0,0,0,0⟩,⟨353246,(-5691),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,3,1,4,⟨0,10149,(-22894),(-17),0,0,0,0,0,0,0,385,0,0,0,0,0⟩,⟨338575,580,(-1873),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,3,2,1,⟨70325,0,(-20533),(-1716),0,0,0,0,0,0,0,785,608,0,0,0,0⟩,⟨0,(-746),354245,0,0,0,2955,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,4,0,0,⟨102924,0,(-20480),265,0,0,0,0,0,0,0,330,208,0,0,0,0⟩,⟨352356,(-3590),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,4,1,(-3),⟨0,10096,(-18022),329,0,0,0,0,0,0,0,375,284,770,0,0,0⟩,⟨337867,(-1324),(-2737),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,4,2,7,⟨62401,0,(-14646),(-1227),0,0,0,0,0,0,0,551,460,1150,0,0,0⟩,⟨0,(-266),341073,0,0,0,2265,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,0,12,⟨0,12315,(-17576),(-5933),0,0,0,0,0,0,406,0,406,934,254,0,0⟩,⟨309619,2049,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,1,11,⟨79061,0,(-14827),(-5584),0,0,0,0,0,0,858,0,398,1496,225,0,0⟩,⟨323732,2380,(-3945),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,2,4,⟨0,7110,(-12424),311234,0,0,0,0,0,0,1642,0,256,1498,359,0,0⟩,⟨0,2469,0,1131,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,6,0,16,⟨93794,0,(-7878),(-1160),0,0,0,0,0,0,1740,0,82,0,438,0,0⟩,⟨329857,(-3747),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,6,1,9,⟨0,9471,(-7573),(-569),0,70,0,0,0,0,1730,0,210,1950,0,424,0⟩,⟨309198,1543,(-2626),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,1,0,10,⟨(-52492),(-9690),9130,5355,8729,0,0,0,0,0,4426,0,0,1430,0,0,1474⟩,⟨321663,8508,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,1,1,(-2),⟨8455,(-12408),3357,(-6383),12315,0,0,0,0,0,9520,0,0,268,0,0,0⟩,⟨340111,8449,(-8236),0,0,0,7672,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,0,(-1),⟨(-55261),3018,(-6975),(-1727),4869,0,0,11254,0,0,1662,0,0,1166,0,0,442⟩,⟨314976,6717,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,1,(-3),⟨(-33248),0,(-5187),(-13635),6175,0,0,11628,0,0,172,2123,0,1404,0,0,0⟩,⟨321605,7037,(-1963),0,0,0,7414,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,3,0,(-2),⟨(-64503),15941,(-21509),(-2773),2260,0,0,0,1515,0,90,0,0,0,0,0,0⟩,⟨306619,5486,0,0,208,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,3,1,(-3),⟨(-18689),8706,(-19132),(-5949),2914,0,0,0,1264,0,0,304,28,86,0,0,0⟩,⟨317501,5545,(-3937),0,0,0,4655,2338,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,4,0,9,⟨(-50759),17979,(-23382),(-116),1093,0,0,0,0,0,0,0,14,72,0,0,0⟩,⟨300464,4990,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,4,1,9,⟨48827,4328,(-22194),(-1470),1100,0,0,0,0,0,0,0,184,226,0,0,0⟩,⟨318411,4990,(-4575),0,0,0,5131,4439,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,0,(-4),⟨0,13297,(-21689),(-1483),0,0,0,0,0,0,126,0,64,352,0,126,0⟩,⟨298430,5098,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,1,(-4),⟨167373,(-8474),(-20649),(-4196),0,0,0,0,0,0,0,0,174,506,0,90,0⟩,⟨324652,5128,(-3087),0,0,0,6880,5620,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,0,(-3),⟨101095,406,(-18020),276,0,0,0,0,0,0,964,0,0,0,498,44,0⟩,⟨304883,5011,0,0,0,0,0,1385,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,1,25,⟨243741,(-19288),(-16572),107,0,0,0,0,0,0,1226,0,0,124,606,22,0⟩,⟨329032,4830,(-2422),0,0,0,3741,5530,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,3,⟨106406,4155,(-16831),2094,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨301024,4269,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,1,1,⟨140305,0,(-18683),(-27960),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨305643,5434,11871,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,1,0,2,⟨(-404645),0,0,6797,3985,0,0,0,0,0,550,0,0,0,0,0,1432⟩,⟨320296,5184,0,0,0,932,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,2,0,8,⟨(-419739),9286,(-8618),(-197),2837,0,0,0,0,0,550,0,0,386,0,0,240⟩,⟨321022,2635,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,1750⟩⟩,
   ⟨9,3,0,2,⟨(-424380),17040,(-17008),0,811,0,0,548,77,0,0,0,0,0,0,0,0⟩,⟨319919,941,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,4,0,9,⟨(-431372),19809,(-17056),2456,0,0,0,0,0,0,0,0,82,326,0,18,0⟩,⟨318094,47,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,5,0,(-8),⟨(-359574),10231,(-15363),(-1437),0,0,0,0,0,0,504,0,0,0,496,66,0⟩,⟨324278,0,0,0,0,1734,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,6,0,4,⟨(-252801),0,(-17435),(-14487),0,0,0,0,0,0,0,0,18,698,692,0,0⟩,⟨333276,582,0,0,0,2147,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,7,0,4,⟨0,(-30038),(-10628),(-24628),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨364151,556,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,2,⟨392476,(-80014),(-5311),(-67761),0,0,0,0,0,0,616,0,0,516,0,0,0⟩,⟨415069,(-120),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,7,⟨68706,(-39285),0,0,0,0,0,0,0,0,568,0,0,0,0,0,0⟩,⟨385675,(-3969),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_0 : startPairs9 par9 plane9 7 entries9 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_1 : startPairs9 par9 plane9 4 (entries9.drop 7) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_2 : startPairs9 par9 plane9 5 ((entries9.drop 7).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_3 : startPairs9 par9 plane9 6 (((entries9.drop 7).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_4 : startPairs9 par9 plane9 5 ((((entries9.drop 7).drop 4).drop 5).drop 6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_5 : allPairs9 par9 plane9 (((((entries9.drop 7).drop 4).drop 5).drop 6).drop 5) = true := by decide +kernel

lemma pairs9 : allPairs9 par9 plane9 entries9 = true :=
  join_pairs par9 plane9 entries9 7 pairs9_0 (join_pairs par9 plane9 (entries9.drop 7) 4 pairs9_1 (join_pairs par9 plane9 ((entries9.drop 7).drop 4) 5 pairs9_2 (join_pairs par9 plane9 (((entries9.drop 7).drop 4).drop 5) 6 pairs9_3 (join_pairs par9 plane9 ((((entries9.drop 7).drop 4).drop 5).drop 6) 5 pairs9_4 (pairs9_5)))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds9 : entries9.all (row9 par9 plane9) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved9 : Confirmed par9 plane9 entries9 :=
  ⟨by decide +kernel,pairs9,funds9⟩

def par10 : Params := ⟨98,2,6,2,6,7,0,2,0⟩
def plane10 : Ledger := ⟨13924,(-12664),(-37169),45837,44⟩

def entries10 : List Ticket :=
  [⟨7,1,0,6,⟨0,(-20268),51916,(-1992),13289,0,0,0,0,0,1458,0,0,0,0,0,0⟩,⟨305382,(-94722),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,2,0,4,⟨(-158852),0,45327,(-2423),5407,0,0,9573,0,0,0,251,0,0,0,0,0⟩,⟨254168,(-83784),0,0,0,0,0,0,0,0,0,0,0,0,0,269,0,0⟩⟩,
   ⟨7,3,0,2,⟨(-169710),0,41720,(-1161),1029,0,0,0,0,0,196,14,52,0,0,0,0⟩,⟨208437,(-69326),0,0,0,0,0,0,0,0,0,0,0,0,0,419,0,0⟩⟩,
   ⟨7,4,0,12,⟨0,(-23330),39621,410,0,0,0,0,0,0,0,0,132,0,0,0,0⟩,⟨164818,(-50065),0,0,0,0,0,0,0,0,0,0,0,0,0,366,0,0⟩⟩,
   ⟨7,5,0,9,⟨0,(-26391),39408,(-1174),0,0,0,0,0,0,0,0,54,0,0,0,0⟩,⟨92849,(-29349),0,0,0,0,0,0,0,0,0,0,0,0,0,318,0,0⟩⟩,
   ⟨7,6,0,(-17),⟨(-240896),0,40718,(-780),0,0,0,0,0,0,0,0,6,0,0,0,0⟩,⟨(-9622),(-8833),0,0,0,0,0,0,0,0,0,0,0,0,0,274,0,0⟩⟩,
   ⟨8,1,0,11,⟨(-173419),7737,46374,(-2820),9683,0,0,0,0,0,6894,0,0,0,0,0,0⟩,⟨251079,(-100185),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,1,1,4,⟨(-119375),15950,31302,(-2820),10683,0,0,0,0,0,10494,0,0,0,0,0,0⟩,⟨203258,(-100576),(-142021),0,0,0,2013,0,0,0,803,0,0,0,0,0,0,0⟩⟩,
   ⟨8,1,2,5,⟨(-33129),17057,22390,(-2820),14762,0,0,0,0,0,16780,0,0,0,0,0,0⟩,⟨0,(-100576),16632,0,0,0,0,0,0,0,9103,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,0,4,⟨(-6628),(-9286),33172,(-2806),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨252620,(-89669),0,0,0,0,0,0,0,0,0,0,0,0,0,158,0,0⟩⟩,
   ⟨8,2,1,2,⟨61667,0,12259,(-2994),314,0,0,0,0,0,228,0,0,0,0,0,0⟩,⟨205744,(-89606),(-141664),0,0,0,0,0,0,0,370,0,0,0,0,64,0,0⟩⟩,
   ⟨8,2,2,5,⟨132098,8046,(-5741),(-6729),1319,0,0,0,0,0,264,772,0,0,0,0,0⟩,⟨0,(-89606),14973,0,0,0,0,0,0,0,3748,0,0,0,0,0,0,0⟩⟩,
   ⟨8,3,0,0,⟨146599,(-29298),28681,(-2366),1183,0,0,0,0,0,220,0,0,0,0,0,0⟩,⟨237942,(-76525),0,0,0,0,0,0,0,0,0,0,0,0,0,45,0,0⟩⟩,
   ⟨8,3,1,(-2),⟨227007,(-25604),16017,(-8877),1654,0,0,0,0,0,0,586,538,832,0,0,0⟩,⟨191505,(-76525),(-143820),0,0,0,0,0,0,0,4217,0,0,0,0,33,313,0⟩⟩,
   ⟨8,3,2,13,⟨303390,(-21569),3124,(-14280),1747,0,0,0,0,0,0,994,1204,1802,0,0,0⟩,⟨0,(-76525),0,0,0,537,0,0,0,0,8025,0,0,0,0,51,0,0⟩⟩,
   ⟨8,4,0,18,⟨132589,(-29787),26702,(-1056),646,0,0,0,0,0,0,0,132,0,0,0,0⟩,⟨182346,(-59454),0,0,0,0,0,0,0,0,0,0,0,0,0,22,0,0⟩⟩,
   ⟨8,4,1,(-11),⟨233939,(-31777),20002,(-15051),0,0,0,0,0,0,0,133,1580,1784,0,12,0⟩,⟨136939,(-59454),(-142315),0,0,0,0,0,0,0,6791,0,0,0,0,109,555,0⟩⟩,
   ⟨8,4,2,11,⟨333325,(-30146),6609,(-21059),0,0,0,0,0,0,0,307,2044,2704,0,0,0⟩,⟨0,(-59454),(-50492),0,0,4484,0,0,0,0,14409,0,0,0,0,130,0,0⟩⟩,
   ⟨8,5,0,7,⟨0,(-17480),28031,(-3447),0,0,0,0,0,0,0,0,132,348,0,72,0⟩,⟨89954,(-37967),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,1,(-13),⟨83171,(-14392),16361,(-15765),0,0,0,0,0,0,0,0,610,1744,24,0,0⟩,⟨42382,(-37967),(-143109),0,0,0,0,0,0,0,4792,0,0,0,0,47,0,0⟩⟩,
   ⟨8,5,2,18,⟨159969,(-8371),77,(-21442),0,0,0,0,0,0,0,0,870,2548,0,0,0⟩,⟨0,(-37967),(-148828),0,0,2078,0,0,0,0,9188,0,0,0,0,27,0,0⟩⟩,
   ⟨8,6,0,(-3),⟨(-131470),(-9262),36270,(-3531),0,0,0,0,0,0,966,0,78,1150,87,0,0⟩,⟨0,(-16913),0,0,0,0,0,0,0,0,0,0,0,0,0,34,78,0⟩⟩,
   ⟨8,6,1,0,⟨(-62298),0,14845,(-9581),0,0,0,0,0,0,326,0,202,1042,265,0,0⟩,⟨(-43594),(-17894),(-153780),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,2,6,⟨0,9012,(-4299),(-11893),0,0,0,0,0,0,0,0,244,1748,176,0,0⟩,⟨(-251794),(-17801),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,3,⟨(-193872),(-2524),35270,(-1414),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-65847),551,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,1,5,⟨(-225407),16302,21087,(-1964),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-124776),0,(-160846),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,2,0,6,⟨(-349825),11376,69137,147164,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨139253,(-48097),0,0,0,0,0,0,0,0,0,0,0,0,0,227,0,0⟩⟩,
   ⟨9,3,0,5,⟨(-138181),0,47353,142184,0,0,0,0,0,0,112,0,0,0,0,0,0⟩,⟨81020,(-36376),0,0,0,0,0,0,0,0,0,0,0,0,0,386,0,0⟩⟩,
   ⟨9,4,0,10,⟨0,909,19585,141213,1263,0,0,0,0,0,0,0,60,0,0,0,0⟩,⟨(-7254),(-20036),0,0,0,222,0,0,0,0,0,0,0,0,0,123,0,0⟩⟩,
   ⟨9,5,0,25,⟨(-27638),18899,(-2553),141169,0,0,0,0,0,0,0,0,0,0,71,100,0⟩,⟨(-134991),0,0,0,0,1448,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,6,0,12,⟨(-90663),37560,(-17662),118082,0,0,0,0,0,0,0,0,172,1442,354,0,0⟩,⟨(-281497),22830,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,7,0,17,⟨(-150586),56056,(-33065),91617,0,0,0,0,0,0,0,0,198,4028,0,0,0⟩,⟨(-416044),43402,0,0,0,0,0,0,0,0,0,0,0,0,0,27,0,0⟩⟩,
   ⟨9,8,0,9,⟨400108,0,(-44496),60186,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-437866),55909,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,5,⟨311544,22711,(-59588),0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-528828),64897,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs10_0 : startPairs9 par10 plane10 4 entries10 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs10_1 : startPairs9 par10 plane10 4 (entries10.drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs10_2 : startPairs9 par10 plane10 5 ((entries10.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs10_3 : startPairs9 par10 plane10 5 (((entries10.drop 4).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs10_4 : startPairs9 par10 plane10 9 ((((entries10.drop 4).drop 4).drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs10_5 : allPairs9 par10 plane10 (((((entries10.drop 4).drop 4).drop 5).drop 5).drop 9) = true := by decide +kernel

lemma pairs10 : allPairs9 par10 plane10 entries10 = true :=
  join_pairs par10 plane10 entries10 4 pairs10_0 (join_pairs par10 plane10 (entries10.drop 4) 4 pairs10_1 (join_pairs par10 plane10 ((entries10.drop 4).drop 4) 5 pairs10_2 (join_pairs par10 plane10 (((entries10.drop 4).drop 4).drop 5) 5 pairs10_3 (join_pairs par10 plane10 ((((entries10.drop 4).drop 4).drop 5).drop 5) 9 pairs10_4 (pairs10_5)))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds10 : entries10.all (row9 par10 plane10) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved10 : Confirmed par10 plane10 entries10 :=
  ⟨by decide +kernel,pairs10,funds10⟩

def par11 : Params := ⟨98,2,6,2,4,7,1,2,1⟩
def plane11 : Ledger := ⟨(-47189),91810,(-42021),(-201925),1704⟩

def entries11 : List Ticket :=
  [⟨7,1,1,8,⟨(-1548029),0,273871,(-30251),135587,0,0,0,0,0,91994,0,0,8614,0,0,348⟩,⟨(-106916),181298,(-199894),0,0,0,0,0,0,0,0,0,0,0,0,419,0,0⟩⟩,
   ⟨7,2,1,8,⟨(-588191),0,76811,(-85118),73282,0,0,100845,0,0,14942,0,0,4604,0,0,0⟩,⟨(-53962),179634,(-112854),0,0,0,10282,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,3,1,(-9),⟨(-159344),0,(-12033),(-39867),13135,0,0,0,0,0,3588,1968,1244,0,0,0,0⟩,⟨(-17874),200862,(-123886),0,0,0,0,0,0,0,0,0,0,0,0,1365,0,0⟩⟩,
   ⟨7,4,1,(-9),⟨(-9429),0,(-30021),(-50790),0,0,0,0,0,0,0,650,4582,0,0,0,0⟩,⟨5363,218992,(-137474),0,0,0,0,0,0,0,0,0,0,0,0,986,0,0⟩⟩,
   ⟨7,5,1,(-15),⟨(-178675),0,16582,(-70202),0,0,0,0,0,0,5448,0,3234,5502,0,0,0⟩,⟨(-53098),245510,(-117063),7565,0,0,0,0,0,0,0,0,0,0,0,797,0,0⟩⟩,
   ⟨7,6,1,16,⟨(-477504),0,111194,(-52570),0,0,0,0,0,0,13338,0,2212,6220,0,0,0⟩,⟨(-119173),271947,(-242600),0,0,0,0,0,0,0,0,0,0,0,0,1007,0,0⟩⟩,
   ⟨8,1,0,2,⟨(-1066817),0,215920,(-33832),114074,0,0,0,0,0,81020,0,0,0,0,0,0⟩,⟨0,157465,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,1,1,2,⟨(-2100054),48913,329592,(-42384),183287,0,0,0,0,0,152224,0,0,0,0,0,0⟩,⟨(-168218),166017,(-64480),0,0,0,79755,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,0,0,⟨(-403619),11030,54946,(-68410),54284,0,0,0,0,0,15546,0,0,0,0,0,0⟩,⟨73701,162283,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15156⟩⟩,
   ⟨8,2,1,3,⟨(-965400),78506,29504,(-133887),49664,0,0,0,0,0,0,10362,0,0,0,0,0⟩,⟨(-1085),164254,(-67687),0,0,0,49931,0,0,0,0,0,0,0,0,0,0,9870⟩⟩,
   ⟨8,3,0,2,⟨178680,(-20864),(-10668),(-47065),21164,0,0,0,0,0,6468,474,474,0,0,0,0⟩,⟨184738,171043,0,0,0,0,0,0,0,0,0,0,0,0,0,625,0,0⟩⟩,
   ⟨8,3,1,2,⟨(-317841),33901,(-34713),(-79730),20665,0,0,0,0,0,0,3047,5028,0,0,0,0⟩,⟨114165,171043,(-98461),0,0,0,19998,0,0,0,0,0,0,0,0,454,0,0⟩⟩,
   ⟨8,4,0,0,⟨188795,4781,(-46627),(-37770),14162,0,0,0,0,0,248,0,5064,0,0,0,0⟩,⟨195475,187245,0,0,0,0,0,0,0,0,0,0,0,0,0,99,0,0⟩⟩,
   ⟨8,4,1,(-1),⟨(-139007),18316,(-38598),(-74372),12895,0,0,0,0,0,0,567,8164,4254,0,0,0⟩,⟨144080,187245,(-128206),0,0,0,16667,0,0,0,0,0,0,0,0,320,0,0⟩⟩,
   ⟨8,5,0,16,⟨0,18710,(-16775),(-88040),0,0,0,0,0,0,0,0,3586,6042,0,98,0⟩,⟨148621,214658,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1157,0⟩⟩,
   ⟨8,5,1,2,⟨(-351710),46340,(-29181),(-109206),0,0,0,0,0,0,0,0,4452,7950,0,0,0⟩,⟨92135,215979,(-133750),0,0,0,9103,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,0,5,⟨544100,(-1083130),1667391,(-124207),13440,0,0,0,0,0,210600,0,1160,191342,5705,0,0⟩,⟨119116,239746,0,0,0,0,0,0,0,0,0,0,0,0,0,20349,0,0⟩⟩,
   ⟨8,6,1,(-13),⟨(-478235),(-256616),501660,(-100115),0,0,0,0,0,0,68186,0,2466,69096,0,0,0⟩,⟨71633,239746,(-329323),0,0,0,0,0,0,0,0,0,0,0,0,5637,0,0⟩⟩,
   ⟨8,7,0,23,⟨(-778400),(-23135),273415,71167,0,0,0,0,0,0,34920,0,780,16920,0,0,0⟩,⟨0,262784,0,0,0,0,0,0,0,0,0,0,0,0,0,1070,0,0⟩⟩,
   ⟨8,7,1,17,⟨(-1133421),0,284192,69196,0,0,0,0,0,0,32632,0,384,7672,0,0,0⟩,⟨(-32487),262784,(-247206),0,0,0,0,0,0,0,0,0,0,0,0,1789,0,0⟩⟩,
   ⟨9,2,0,(-8),⟨0,(-146404),108194,44887,0,0,0,0,0,0,20654,0,0,7588,0,0,432⟩,⟨125915,186019,0,0,0,0,0,0,0,0,0,0,0,0,0,3508,0,0⟩⟩,
   ⟨9,3,0,4,⟨352060,(-153102),5592,60890,7195,0,0,0,0,0,15978,0,0,7330,0,0,0⟩,⟨219383,189796,0,0,8991,0,0,0,0,0,0,0,0,0,0,1766,0,0⟩⟩,
   ⟨9,4,0,(-2),⟨0,(-50620),(-129144),89231,1623,0,0,0,0,0,2094,844,1944,0,0,0,0⟩,⟨181133,204398,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,5,0,0,⟨(-551956),(-78475),(-82068),0,0,0,0,0,0,0,17604,0,0,0,11383,0,0⟩,⟨87829,229873,0,0,0,63292,0,0,0,0,0,0,0,0,0,1122,0,0⟩⟩,
   ⟨9,6,0,(-13),⟨(-1267591),52408,(-149727),(-421319),0,0,0,0,0,0,0,0,3318,10236,15913,0,0⟩,⟨(-114626),274509,0,0,0,0,0,0,0,0,0,0,0,0,0,187,0,0⟩⟩,
   ⟨9,7,0,(-1),⟨(-1587492),0,(-13787),(-990763),0,0,0,0,0,0,0,0,4740,76608,0,0,0⟩,⟨(-147482),288243,0,0,0,0,0,0,0,0,0,0,0,0,0,3730,0,0⟩⟩,
   ⟨9,8,0,4,⟨(-2772168),239242,(-90692),(-1308640),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,227674,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,3,⟨(-3565639),267385,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-440096),363238,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs11_0 : startPairs9 par11 plane11 5 entries11 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs11_1 : startPairs9 par11 plane11 6 (entries11.drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs11_2 : startPairs9 par11 plane11 6 ((entries11.drop 5).drop 6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs11_3 : allPairs9 par11 plane11 (((entries11.drop 5).drop 6).drop 6) = true := by decide +kernel

lemma pairs11 : allPairs9 par11 plane11 entries11 = true :=
  join_pairs par11 plane11 entries11 5 pairs11_0 (join_pairs par11 plane11 (entries11.drop 5) 6 pairs11_1 (join_pairs par11 plane11 ((entries11.drop 5).drop 6) 6 pairs11_2 (pairs11_3)))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds11 : entries11.all (row9 par11 plane11) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved11 : Confirmed par11 plane11 entries11 :=
  ⟨by decide +kernel,pairs11,funds11⟩

def par12 : Params := ⟨98,2,6,5,6,7,1,2,0⟩
def plane12 : Ledger := ⟨9045,(-13097),(-24419),(-848),57⟩

def entries12 : List Ticket :=
  [⟨7,1,1,16,⟨0,(-19354),52554,(-2699),5118,0,0,0,0,0,12826,0,0,0,0,0,0⟩,⟨149576,(-31979),(-121087),0,0,0,0,0,0,0,0,0,0,0,0,0,12586,0⟩⟩,
   ⟨7,2,1,16,⟨0,(-7695),25610,(-1068),4291,0,0,11465,0,0,362,0,0,0,0,0,0⟩,⟨157331,(-29319),(-115571),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,3,1,8,⟨(-67981),0,22282,(-3547),788,0,0,0,0,0,332,0,236,0,0,0,0⟩,⟨176980,(-28950),(-114196),0,0,0,0,0,0,0,0,0,0,0,0,254,0,0⟩⟩,
   ⟨7,4,1,20,⟨(-86511),0,21521,(-3378),0,0,0,0,0,0,146,23,208,0,0,0,0⟩,⟨163316,(-20307),(-110128),0,0,0,0,0,0,0,0,0,0,0,0,215,426,0⟩⟩,
   ⟨7,5,1,21,⟨(-117130),0,23820,(-4646),0,0,0,0,0,0,84,0,266,0,0,0,0⟩,⟨138946,(-9045),(-130604),0,0,0,0,0,0,0,0,0,0,0,0,222,0,0⟩⟩,
   ⟨8,1,0,19,⟨(-242369),13830,46865,(-4298),0,0,0,0,0,0,7272,0,0,0,0,0,0⟩,⟨0,(-11018),0,0,0,0,0,0,0,0,0,0,0,0,0,472,0,0⟩⟩,
   ⟨8,1,1,19,⟨(-241048),4205,67854,(-2063),22374,0,0,0,0,0,24636,0,0,0,0,0,0⟩,⟨(-1059),(-12113),(-126854),0,0,0,15129,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,0,20,⟨(-30931),(-8343),34126,(-5144),0,0,0,0,0,0,574,0,0,0,0,0,0⟩,⟨69661,(-13562),0,0,0,0,0,0,0,0,0,0,0,0,0,270,0,0⟩⟩,
   ⟨8,2,1,19,⟨0,(-8046),32419,(-22210),7542,0,0,0,0,0,0,5583,0,0,0,0,0⟩,⟨64387,(-13562),(-122231),0,0,0,16493,0,0,0,0,0,0,0,0,0,0,1039⟩⟩,
   ⟨8,3,0,14,⟨(-4081),(-9606),25574,419,1177,0,0,0,0,0,282,0,0,0,0,0,0⟩,⟨111275,(-15399),0,0,0,0,0,0,0,0,0,0,0,0,0,107,0,0⟩⟩,
   ⟨8,3,1,18,⟨135755,(-22397),19306,(-13224),3583,0,0,0,0,0,0,554,684,596,0,0,0⟩,⟨122762,(-15529),(-121521),0,0,0,4952,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,4,0,22,⟨0,(-11232),22908,3159,0,0,0,0,0,0,0,0,214,0,0,0,0⟩,⟨112472,(-9414),0,0,220,0,0,0,0,0,0,0,0,0,0,54,0,0⟩⟩,
   ⟨8,4,1,18,⟨147774,(-29382),24659,(-19860),2272,0,0,0,0,0,0,328,1218,1640,0,0,0⟩,⟨121064,(-9414),(-114002),0,0,0,6881,0,0,0,0,0,0,0,0,67,0,0⟩⟩,
   ⟨8,5,0,20,⟨(-115374),0,23734,224,0,0,0,0,0,0,74,0,146,0,0,0,0⟩,⟨63365,4194,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,1,7,⟨38768,(-16853),21148,(-22056),0,0,0,0,0,0,0,0,706,1904,0,0,0⟩,⟨73809,4324,(-125784),0,0,0,5245,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,0,31,⟨(-116111),(-61877),116343,(-2257),0,0,0,0,0,0,11946,0,0,9724,748,288,0⟩,⟨44093,14922,0,2748,0,0,0,0,0,0,0,0,0,0,0,1140,0,0⟩⟩,
   ⟨8,7,0,20,⟨(-310101),16374,29743,(-5695),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,25181,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,4,0,32,⟨(-111668),0,13467,115944,2693,0,0,0,0,0,0,377,130,0,0,24,0⟩,⟨102174,(-10257),0,0,14529,10743,0,0,0,0,0,0,0,0,0,280,0,0⟩⟩,
   ⟨9,5,0,16,⟨(-96486),5069,(-9995),108730,0,0,0,0,0,0,0,0,6,0,407,450,0⟩,⟨67171,2025,0,0,0,2660,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,6,0,7,⟨215815,(-38848),(-26395),0,0,0,0,0,0,0,0,0,0,20,5443,1346,0⟩,⟨58071,17724,0,0,0,8091,0,0,0,0,0,0,0,0,0,119,0,0⟩⟩,
   ⟨9,7,0,38,⟨(-41028),(-2658),(-16871),11585,0,0,0,0,0,0,0,0,240,6194,0,0,0⟩,⟨(-10655),30724,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,2740,⟨0,0,(-27242),(-118370),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,32988,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,14,⟨117458,(-31612),0,0,0,0,0,0,0,0,3244,0,0,0,0,0,0⟩,⟨(-12420),42291,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs12_0 : startPairs9 par12 plane12 7 entries12 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs12_1 : startPairs9 par12 plane12 7 (entries12.drop 7) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs12_2 : allPairs9 par12 plane12 ((entries12.drop 7).drop 7) = true := by decide +kernel

lemma pairs12 : allPairs9 par12 plane12 entries12 = true :=
  join_pairs par12 plane12 entries12 7 pairs12_0 (join_pairs par12 plane12 (entries12.drop 7) 7 pairs12_1 (pairs12_2))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds12 : entries12.all (row9 par12 plane12) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved12 : Confirmed par12 plane12 entries12 :=
  ⟨by decide +kernel,pairs12,funds12⟩

def par13 : Params := ⟨98,2,6,2,6,7,2,2,0⟩
def plane13 : Ledger := ⟨(-7603),5778,69566,(-10671),0⟩

def entries13 : List Ticket :=
  [⟨7,1,2,1,⟨0,(-5385),3374,(-1442),417,0,0,0,0,0,1326,0,0,0,0,0,0⟩,⟨0,12730,(-81069),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,2,2,(-1),⟨(-31887),0,2106,(-343),0,0,0,0,0,0,102,0,0,0,0,0,0⟩,⟨0,9459,(-60591),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,3,2,(-12),⟨(-25567),0,1995,(-98),0,0,0,0,0,0,50,0,30,40,0,0,0⟩,⟨0,5634,(-31179),0,0,0,0,0,0,0,0,0,0,0,0,10,0,0⟩⟩,
   ⟨7,4,2,(-18),⟨(-17566),0,1589,25,0,0,0,0,0,0,0,0,2,0,0,0,0⟩,⟨0,2057,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0⟩⟩,
   ⟨7,5,2,(-5),⟨0,(-1876),2253,0,0,0,0,0,0,0,78,0,4,38,10,0,0⟩,⟨31786,(-1183),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,1,0,(-4),⟨(-78993),9265,(-3791),1734,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-165650),22685,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,1,1,1,⟨(-41759),527,1737,1369,0,0,0,0,0,0,1092,0,0,0,0,0,154⟩,⟨(-164217),22071,12777,0,0,0,0,0,0,0,0,0,0,0,0,55,0,0⟩⟩,
   ⟨8,2,0,0,⟨(-24927),4067,(-5043),(-400),0,0,0,0,0,0,68,0,0,0,0,0,0⟩,⟨(-113847),16419,0,0,0,0,0,0,0,0,0,0,0,0,0,26,0,0⟩⟩,
   ⟨8,2,1,1,⟨(-11703),(-556),(-1450),(-609),187,0,0,0,0,0,46,0,0,0,0,0,0⟩,⟨(-120416),17023,3705,0,0,0,186,0,0,0,0,0,0,0,0,14,0,0⟩⟩,
   ⟨8,3,0,(-11),⟨(-31569),5939,(-5567),(-142),71,0,0,0,0,0,0,4,10,0,0,0,0⟩,⟨(-85775),12685,0,0,0,0,0,0,0,0,0,0,0,0,0,20,0,0⟩⟩,
   ⟨8,3,1,(-9),⟨0,(-1252),(-1474),(-660),61,0,0,0,0,0,40,35,82,138,0,0,0⟩,⟨(-89663),12685,3807,0,0,0,295,0,0,0,0,0,0,0,0,17,0,0⟩⟩,
   ⟨8,4,0,(-8),⟨(-29790),6598,(-5790),(-74),39,0,0,0,0,0,0,0,12,34,0,0,0⟩,⟨(-56505),8977,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0⟩⟩,
   ⟨8,4,1,(-5),⟨3944,(-1269),(-837),(-1661),0,0,0,0,0,0,0,39,132,286,0,0,0⟩,⟨(-60627),8996,4815,0,0,0,764,0,0,0,0,0,0,0,0,20,0,0⟩⟩,
   ⟨8,5,0,(-1),⟨(-36591),8307,(-5966),77,0,0,0,0,0,0,0,0,0,4,0,0,0⟩,⟨(-30134),6005,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,1,0,⟨41690,(-12480),10629,(-34908),0,0,0,0,0,0,0,0,728,856,850,0,0⟩,⟨(-44931),6005,14825,0,0,0,6924,0,0,0,0,0,0,0,0,238,0,0⟩⟩,
   ⟨8,6,0,(-4),⟨(-31478),4009,1348,(-288),0,0,0,0,0,0,756,0,0,770,0,46,0⟩,⟨0,2430,0,0,0,0,0,0,0,0,0,0,0,0,0,93,0,0⟩⟩,
   ⟨8,6,1,1,⟨0,0,(-1206),(-10818),0,0,0,0,0,0,0,0,16,0,475,0,0⟩,⟨(-9658),2430,9083,0,0,0,0,0,0,0,0,0,0,0,0,58,0,0⟩⟩,
   ⟨8,7,0,(-2),⟨(-42602),10307,(-5553),(-122),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨27183,(-386),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,1,(-5),⟨0,0,8799,(-1744),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨12299,(-336),(-279201),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,2,0,18067,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-3478533),233715,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,3,0,(-51),⟨(-277012),49581,(-25597),(-5056),0,0,0,0,0,0,0,0,0,62,0,4,0⟩,⟨(-157611),21841,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,4,0,(-1),⟨(-240201),42219,(-21631),(-5952),0,0,0,0,0,0,0,0,22,240,0,72,0⟩,⟨(-129134),18221,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0⟩⟩,
   ⟨9,5,0,17,⟨0,0,(-8423),(-26759),0,0,0,0,0,0,0,0,258,0,1515,562,0⟩,⟨5816,(-2988),0,0,0,0,0,0,0,0,0,0,0,0,0,364,0,0⟩⟩,
   ⟨9,6,0,(-3),⟨(-135979),25232,(-16009),(-8767),0,0,0,0,0,0,0,0,0,0,374,0,0⟩,⟨(-49837),8032,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,7,0,(-2),⟨(-484430),64979,(-6324),(-4182),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-95783),6511,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,672,⟨0,2486,(-4258),(-20418),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,1470,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,1,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨108335,(-12029),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs13_0 : startPairs9 par13 plane13 7 entries13 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs13_1 : startPairs9 par13 plane13 5 (entries13.drop 7) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs13_2 : allPairs9 par13 plane13 ((entries13.drop 7).drop 5) = true := by decide +kernel

lemma pairs13 : allPairs9 par13 plane13 entries13 = true :=
  join_pairs par13 plane13 entries13 7 pairs13_0 (join_pairs par13 plane13 (entries13.drop 7) 5 pairs13_1 (pairs13_2))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds13 : entries13.all (row9 par13 plane13) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved13 : Confirmed par13 plane13 entries13 :=
  ⟨by decide +kernel,pairs13,funds13⟩

def par14 : Params := ⟨97,2,6,2,6,6,3,2,1⟩
def plane14 : Ledger := ⟨(-20592),21994,(-99636),11218,333⟩

def entries14 : List Ticket :=
  [⟨6,3,0,1,⟨137435,0,(-31514),5199,0,0,0,0,0,0,0,232,580,28,0,0,0⟩,⟨108074,(-4297),0,2721,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,3,1,(-9),⟨0,21318,(-36226),5238,0,0,0,0,0,0,0,230,574,22,0,0,0⟩,⟨77249,(-4297),(-43793),2743,0,0,0,0,0,0,0,0,0,0,0,38,0,0⟩⟩,
   ⟨6,3,2,(-12),⟨0,25402,(-40835),5206,0,0,0,0,0,0,0,232,578,28,0,0,0⟩,⟨0,(-4297),19756,2726,0,0,0,0,0,0,0,0,0,0,0,77,0,0⟩⟩,
   ⟨6,4,0,(-2),⟨147578,0,(-27143),(-3538),0,0,0,0,0,0,0,0,874,0,0,0,0⟩,⟨63115,(-6),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,4,1,0,⟨185988,0,(-33040),(-3816),0,0,0,0,0,0,0,0,826,0,0,0,0⟩,⟨54281,0,(-43203),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,4,2,(-4),⟨222473,0,(-38424),(-3703),0,0,0,0,0,0,0,0,768,0,0,0,0⟩,⟨0,281,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,5,0,(-9),⟨0,19734,(-24129),(-10260),0,0,0,0,0,0,0,0,454,0,0,0,0⟩,⟨(-4649),4819,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,5,1,(-6),⟨193960,0,(-29456),(-9923),0,0,0,0,0,0,0,0,466,0,0,0,0⟩,⟨5072,4832,(-42239),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,1,0,0,⟨(-266541),11078,31335,(-5199),0,0,0,0,0,0,20350,0,0,0,0,0,0⟩,⟨266575,(-36546),0,0,0,0,0,0,0,0,0,0,0,0,0,1022,0,0⟩⟩,
   ⟨8,1,1,(-4),⟨(-291611),18024,27272,(-6781),13406,0,0,0,0,0,20942,0,0,0,0,0,0⟩,⟨252406,(-37138),(-33449),0,0,0,0,0,0,0,0,0,0,0,0,445,0,0⟩⟩,
   ⟨8,1,2,0,⟨(-309237),26565,18158,(-7011),20953,0,0,0,0,0,19208,0,0,0,0,0,0⟩,⟨0,(-38128),204278,0,0,2724,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,0,(-8),⟨(-174591),(-29564),75774,(-16119),17864,0,0,0,0,0,11948,1140,0,10184,0,0,0⟩,⟨224256,(-28859),0,0,0,0,0,659,0,0,0,0,0,0,0,428,121,4718⟩⟩,
   ⟨8,2,1,1,⟨(-229271),0,41981,(-17043),18983,0,0,0,0,0,8836,0,0,6092,0,0,0⟩,⟨205883,(-28859),(-37807),0,0,0,0,0,0,0,0,0,0,0,0,128,0,4981⟩⟩,
   ⟨8,2,2,(-2),⟨(-253517),(-5820),59100,(-18341),18904,0,0,0,0,0,11720,0,0,8326,0,0,0⟩,⟨0,(-28859),149237,0,0,0,1948,0,0,0,0,0,0,0,0,0,9833,4689⟩⟩,
   ⟨8,3,0,0,⟨(-109725),18430,(-12614),(-12929),4227,0,0,0,0,0,0,441,458,260,0,0,0⟩,⟨176432,(-20443),0,0,0,0,0,0,0,0,0,0,0,0,0,38,0,0⟩⟩,
   ⟨8,3,1,(-2),⟨(-135080),25552,(-16988),(-13083),4216,0,0,0,0,0,0,452,484,294,0,0,0⟩,⟨159575,(-20443),(-43909),0,0,0,93,0,0,0,0,0,0,0,0,81,0,0⟩⟩,
   ⟨8,3,2,(-1),⟨(-160815),32402,(-20916),(-12929),4227,0,0,0,0,0,126,441,458,386,0,0,0⟩,⟨0,(-20443),98775,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0⟩⟩,
   ⟨8,4,0,10,⟨(-26280),9562,(-12399),(-9852),2810,0,0,0,0,0,0,61,1110,1158,0,0,0⟩,⟨132123,(-14245),0,0,0,0,0,0,0,0,0,0,0,0,0,24,0,0⟩⟩,
   ⟨8,4,1,4,⟨(-50611),15954,(-15599),(-11066),2810,0,0,0,0,0,0,91,1202,1340,0,0,0⟩,⟨115232,(-14245),(-43573),0,0,0,577,0,0,0,0,0,0,0,0,81,0,0⟩⟩,
   ⟨8,4,2,(-25),⟨(-75441),23387,(-20953),(-10701),1952,0,0,0,0,0,0,19,1310,1312,0,42,0⟩,⟨0,(-14245),54088,0,0,0,436,0,0,0,0,0,0,0,0,125,0,0⟩⟩,
   ⟨8,5,0,5,⟨49021,1651,(-10068),(-13418),0,0,0,0,0,0,202,0,592,1646,0,0,0⟩,⟨91692,(-9590),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,1,13,⟨24218,9494,(-15798),(-14852),0,0,0,0,0,0,0,0,618,1432,49,0,0⟩,⟨74993,(-9590),(-44432),0,0,0,235,0,0,0,0,0,0,0,0,33,0,0⟩⟩,
   ⟨8,5,2,18,⟨0,15875,(-20036),(-17547),0,0,0,0,0,0,0,0,636,1290,220,0,0⟩,⟨12810,(-9590),0,0,0,0,16,0,0,0,0,0,0,0,0,96,0,0⟩⟩,
   ⟨8,6,0,3,⟨116291,(-14579),8462,(-11713),0,0,0,0,0,0,2724,0,438,3138,0,0,0⟩,⟨49154,(-5039),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,1,10,⟨100343,0,(-10278),(-16222),0,0,0,0,0,0,496,0,466,1512,0,0,0⟩,⟨35285,(-4713),(-61437),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,2,16,⟨73050,10642,(-18593),(-10546),0,0,0,0,0,0,0,0,358,0,0,0,0⟩,⟨(-40018),(-4713),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,(-3),⟨172434,(-12502),5158,(-96941),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨19690,(-1965),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,1,(-4),⟨152140,(-3415),(-5946),(-118355),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,4176,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,2,0,(-2),⟨(-212834),(-20309),53814,24579,10508,0,0,0,0,0,4524,0,0,2248,0,0,0⟩,⟨248584,(-21222),0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0⟩⟩,
   ⟨9,3,0,(-7),⟨(-183205),(-14391),40629,31660,675,0,0,0,0,0,1494,697,566,3000,0,0,0⟩,⟨173502,(-12686),0,0,0,0,0,0,0,0,0,0,0,0,0,280,0,0⟩⟩,
   ⟨9,4,0,(-3),⟨(-128992),0,10796,35898,3944,0,0,0,0,0,0,125,356,126,0,0,0⟩,⟨109281,(-5241),0,0,0,1967,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,5,0,14,⟨(-80223),1057,2857,38758,0,0,0,0,0,0,0,0,118,370,0,318,0⟩,⟨51211,0,0,0,0,4686,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,6,0,(-5),⟨2254,(-10624),6755,(-2337),0,0,0,0,0,0,604,0,356,0,2305,0,0⟩,⟨(-3956),4716,0,0,0,1904,0,1886,0,0,0,0,0,0,0,108,0,0⟩⟩,
   ⟨9,7,0,1925,⟨0,7419,(-4525),(-64613),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-75390),11270,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,0,⟨64892,0,4995,(-40075),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-76463),1455,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,1,⟨117142,(-1546),3533,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-120510),3390,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs14_0 : startPairs9 par14 plane14 4 entries14 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs14_1 : startPairs9 par14 plane14 3 (entries14.drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs14_2 : startPairs9 par14 plane14 5 ((entries14.drop 4).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs14_3 : startPairs9 par14 plane14 5 (((entries14.drop 4).drop 3).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs14_4 : startPairs9 par14 plane14 5 ((((entries14.drop 4).drop 3).drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs14_5 : allPairs9 par14 plane14 (((((entries14.drop 4).drop 3).drop 5).drop 5).drop 5) = true := by decide +kernel

lemma pairs14 : allPairs9 par14 plane14 entries14 = true :=
  join_pairs par14 plane14 entries14 4 pairs14_0 (join_pairs par14 plane14 (entries14.drop 4) 3 pairs14_1 (join_pairs par14 plane14 ((entries14.drop 4).drop 3) 5 pairs14_2 (join_pairs par14 plane14 (((entries14.drop 4).drop 3).drop 5) 5 pairs14_3 (join_pairs par14 plane14 ((((entries14.drop 4).drop 3).drop 5).drop 5) 5 pairs14_4 (pairs14_5)))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds14 : entries14.all (row9 par14 plane14) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved14 : Confirmed par14 plane14 entries14 :=
  ⟨by decide +kernel,pairs14,funds14⟩

def par15 : Params := ⟨97,2,6,7,7,6,3,2,0⟩
def plane15 : Ledger := ⟨(-6266),(-3778),0,(-996),23⟩

def entries15 : List Ticket :=
  [⟨6,2,0,1,⟨0,(-10535),25260,(-674),1098,0,0,0,0,0,892,389,0,0,0,0,0⟩,⟨(-9366),(-5482),0,0,0,0,0,0,0,0,0,0,0,0,0,810,0,0⟩⟩,
   ⟨6,2,1,10,⟨(-67725),0,20153,(-674),0,0,0,0,0,0,892,389,0,0,0,0,0⟩,⟨1137,(-5482),69186,0,0,0,0,0,0,0,0,0,0,0,0,548,0,0⟩⟩,
   ⟨6,2,2,6,⟨20185,0,(-2777),457,0,0,0,0,0,0,832,404,0,0,0,0,0⟩,⟨0,(-5482),107994,0,0,0,0,0,0,0,0,0,0,0,0,0,593,0⟩⟩,
   ⟨6,3,0,13,⟨(-71125),0,20405,(-892),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨18093,(-7735),0,0,0,0,0,0,0,0,0,0,0,0,0,783,0,0⟩⟩,
   ⟨6,3,1,3,⟨(-68428),0,18662,(-490),0,0,0,0,0,0,0,49,0,0,0,0,0⟩,⟨(-5916),(-2374),72093,0,0,0,0,0,0,0,0,0,0,0,0,537,0,0⟩⟩,
   ⟨6,3,2,8,⟨0,2628,(-4791),1653,0,0,0,0,0,0,172,0,0,0,0,0,0⟩,⟨98754,(-1869),0,171,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,4,0,15,⟨(-44939),0,11723,(-1921),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨9406,(-1285),0,0,0,0,0,0,0,0,0,0,0,0,0,643,0,0⟩⟩,
   ⟨6,4,1,0,⟨(-28303),0,6596,(-1921),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨18047,788,64219,0,0,0,0,0,0,0,0,0,0,0,0,360,0,0⟩⟩,
   ⟨6,4,2,14,⟨0,501,(-2790),0,0,0,0,0,0,0,128,0,70,0,0,0,0⟩,⟨91630,3765,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0⟩⟩,
   ⟨6,5,0,1,⟨0,(-2010),5476,(-9750),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,5582,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,1,0,12,⟨(-557927),(-306758),757713,(-3119),0,0,0,0,0,0,382562,0,0,0,0,0,0⟩,⟨(-370469),55316,0,0,363816,0,0,0,0,0,0,0,0,0,0,18827,0,0⟩⟩,
   ⟨8,1,1,6,⟨(-295538),(-111237),300106,(-3119),0,0,0,0,0,0,187698,0,0,0,0,0,0⟩,⟨(-193881),24171,(-109842),0,106661,0,0,0,0,0,0,0,0,0,0,7472,0,0⟩⟩,
   ⟨8,1,2,10,⟨(-479724),(-33732),190174,(-3119),0,0,0,0,0,0,110114,0,0,0,0,0,0⟩,⟨0,49581,(-382414),0,79898,0,0,0,0,0,0,0,0,0,0,4808,0,0⟩⟩,
   ⟨8,2,0,1,⟨(-69630),4587,12992,(-7901),3722,0,0,0,0,0,28,1990,0,0,0,0,0⟩,⟨(-20658),(-997),0,0,4133,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,1,8,⟨(-55767),0,16608,(-12610),3569,0,0,0,0,0,0,3014,0,1150,0,0,0⟩,⟨0,(-997),(-4413),0,7665,0,0,0,0,0,0,0,0,0,0,0,1352,0⟩⟩,
   ⟨8,2,2,8,⟨(-37323),2950,5566,(-8485),2561,0,0,0,0,0,402,870,0,416,0,0,0⟩,⟨0,(-997),17406,0,4677,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,3,0,2,⟨(-49387),2220,10002,(-682),112,0,0,0,0,0,0,46,46,0,0,0,0⟩,⟨(-19744),489,0,0,252,0,0,0,0,0,0,0,0,0,0,0,1057,0⟩⟩,
   ⟨8,3,1,12,⟨(-30468),521,7290,(-1913),112,0,0,0,0,0,138,114,250,342,0,0,0⟩,⟨1692,489,(-3656),0,0,0,935,0,0,0,0,0,0,0,0,2,734,0⟩⟩,
   ⟨8,3,2,4,⟨(-13722),375,2572,(-2977),0,0,0,0,0,0,0,199,466,420,0,0,0⟩,⟨18932,489,0,0,0,0,1703,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,4,0,5,⟨(-37705),0,9572,(-549),611,0,0,0,0,0,0,0,68,0,0,0,0⟩,⟨(-24058),3872,0,0,0,0,0,0,0,0,0,0,0,0,0,0,934,0⟩⟩,
   ⟨8,4,1,10,⟨73207,(-42068),62281,(-45299),0,0,0,0,0,0,0,1355,2954,6958,0,0,0⟩,⟨2087,3872,882,0,0,0,21010,0,0,0,0,0,0,0,0,0,15083,0⟩⟩,
   ⟨8,4,2,9,⟨479733,(-218084),314515,(-222470),0,0,0,0,0,0,0,8150,15144,31340,0,0,0⟩,⟨(-13258),3872,0,0,0,0,125538,0,0,0,0,0,0,0,0,0,79586,0⟩⟩,
   ⟨8,5,0,20,⟨(-32869),(-2076),9862,(-108),0,0,0,0,0,0,116,0,0,0,12,0,0⟩,⟨(-31466),9458,0,434,0,0,0,0,0,0,0,0,0,0,0,0,885,0⟩⟩,
   ⟨8,6,0,9,⟨(-18540),(-14259),25659,499,0,0,0,0,0,0,1846,0,0,1488,0,0,0⟩,⟨(-41164),15136,0,0,0,0,0,0,0,0,0,0,0,0,0,241,0,0⟩⟩,
   ⟨8,7,0,3,⟨0,(-7573),9003,(-9750),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-33983),17684,0,0,0,0,0,0,0,0,0,0,0,0,0,17,0,0⟩⟩,
   ⟨9,5,0,24,⟨47306,(-6847),(-431),(-11390),0,0,0,0,0,0,0,0,418,1598,31,24,0⟩,⟨74959,(-12059),0,0,38363,35545,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,6,0,18,⟨0,(-11304),(-4814),(-109231),0,0,0,0,0,0,1642,0,0,2236,4171,1838,0⟩,⟨83941,(-6952),0,0,0,1588,0,0,0,0,0,0,0,0,0,310,0,0⟩⟩,
   ⟨9,7,0,(-20),⟨(-41483),(-7076),13142,(-44759),0,0,0,0,0,0,980,0,80,2440,0,0,0⟩,⟨85000,(-3420),0,0,0,0,0,0,0,0,0,0,0,0,0,475,0,0⟩⟩,
   ⟨9,8,0,9,⟨(-264094),36489,0,(-775262),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,(-844),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,11,⟨0,0,(-13900),0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨131024,2210,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs15_0 : startPairs9 par15 plane15 6 entries15 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs15_1 : startPairs9 par15 plane15 6 (entries15.drop 6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs15_2 : startPairs9 par15 plane15 8 ((entries15.drop 6).drop 6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs15_3 : allPairs9 par15 plane15 (((entries15.drop 6).drop 6).drop 8) = true := by decide +kernel

lemma pairs15 : allPairs9 par15 plane15 entries15 = true :=
  join_pairs par15 plane15 entries15 6 pairs15_0 (join_pairs par15 plane15 (entries15.drop 6) 6 pairs15_1 (join_pairs par15 plane15 ((entries15.drop 6).drop 6) 8 pairs15_2 (pairs15_3)))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds15 : entries15.all (row9 par15 plane15) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved15 : Confirmed par15 plane15 entries15 :=
  ⟨by decide +kernel,pairs15,funds15⟩

def par16 : Params := ⟨97,2,6,2,5,7,3,2,1⟩
def plane16 : Ledger := ⟨773,(-6807),(-4006),(-3026),25⟩

def entries16 : List Ticket :=
  [⟨7,1,0,10,⟨(-109953),5257,22768,(-1703),1843,0,0,0,0,0,930,0,0,0,0,0,700⟩,⟨(-29309),1709,0,0,0,0,0,0,0,0,0,0,0,0,0,40,0,0⟩⟩,
   ⟨7,1,1,1,⟨(-98982),6456,18206,(-4471),3662,0,0,0,0,0,2998,0,0,0,0,0,0⟩,⟨(-37037),1779,(-7417),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,1,2,8,⟨(-114337),10648,13670,(-4965),1774,0,0,0,0,0,3518,0,0,0,0,0,0⟩,⟨(-55745),764,0,0,0,0,0,0,0,0,0,0,0,0,0,42,0,0⟩⟩,
   ⟨7,2,0,4,⟨(-11317),(-5608),17901,(-3674),342,0,0,0,0,0,0,48,0,0,0,0,0⟩,⟨3773,580,0,0,0,0,0,0,0,0,0,0,0,0,0,221,0,0⟩⟩,
   ⟨7,2,1,(-1),⟨(-35685),0,12596,(-3405),542,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-13103),580,(-1008),0,0,0,0,269,0,0,0,0,0,0,0,140,0,0⟩⟩,
   ⟨7,2,2,0,⟨(-55253),4779,8034,(-4272),1366,0,0,1721,0,0,0,0,0,0,0,0,0⟩,⟨0,185,(-29145),0,0,0,0,0,0,102,0,0,0,0,0,44,0,0⟩⟩,
   ⟨7,3,0,(-5),⟨11626,(-8074),14375,1076,104,0,0,0,0,0,0,0,120,0,0,0,0⟩,⟨19916,1010,0,0,0,0,0,0,0,0,0,0,0,0,0,171,0,0⟩⟩,
   ⟨7,3,1,(-8),⟨(-5907),(-3443),9377,286,756,0,0,0,0,0,0,12,90,0,0,0,0⟩,⟨3689,1052,(-638),0,0,0,0,0,0,0,0,0,0,0,0,94,0,0⟩⟩,
   ⟨7,3,2,11,⟨(-24036),1279,4361,(-2224),1258,0,0,0,0,0,0,12,98,0,0,0,0⟩,⟨0,1054,(-11247),0,0,0,0,0,0,14,0,0,0,0,0,29,0,0⟩⟩,
   ⟨7,4,0,10,⟨12928,(-7993),11378,219,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨31076,3695,0,0,0,0,0,0,0,0,0,0,0,0,0,92,0,0⟩⟩,
   ⟨7,4,1,3,⟨13124,(-6022),7273,3649,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨17838,2764,112,0,0,0,0,0,0,0,0,0,0,0,0,30,0,0⟩⟩,
   ⟨7,4,2,4,⟨(-7688),(-2319),4864,1086,0,0,0,0,0,0,0,0,32,0,0,0,0⟩,⟨0,3304,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,0,8,⟨(-3480),(-7134),11067,2011,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨19427,9453,0,0,0,0,0,0,0,0,0,0,0,0,0,18,0,0⟩⟩,
   ⟨7,5,1,2,⟨156200,(-25946),8659,2011,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨33760,6826,(-522),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,2,5,⟨(-30708),(-1913),7206,330,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-6559),8074,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,6,0,6,⟨(-53292),(-3216),13411,2283,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨9089,13627,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,6,1,6,⟨(-54413),(-470),7962,(-5277),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,12223,(-4307),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,1,0,1,⟨(-109951),8143,19999,(-3635),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-35422),(-1520),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,1,1,(-1),⟨(-146511),12581,19360,(-4400),0,0,0,0,0,0,1638,0,0,0,0,0,0⟩,⟨(-60561),0,19998,0,0,0,0,0,0,0,0,0,0,0,0,107,0,0⟩⟩,
   ⟨8,2,0,1,⟨(-7055),(-4621),16586,(-3282),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨14292,(-3550),0,0,0,0,0,0,0,0,0,0,0,0,0,105,0,0⟩⟩,
   ⟨8,2,1,(-4),⟨9408,(-11094),23325,(-4073),0,0,0,0,0,0,1314,0,0,924,0,0,0⟩,⟨14827,(-6632),8342,0,0,0,0,0,0,0,0,0,0,0,0,240,0,0⟩⟩,
   ⟨8,3,0,9,⟨6953,(-6218),13503,(-2809),1344,0,0,0,0,0,74,0,30,0,0,0,0⟩,⟨24597,(-1997),0,0,0,0,0,60,0,0,0,0,0,0,0,61,0,0⟩⟩,
   ⟨8,3,1,0,⟨3896,(-13914),29167,(-17678),2591,0,0,0,0,0,0,1212,1596,2048,0,0,0⟩,⟨6852,(-1997),9969,0,0,0,0,0,0,9228,0,0,0,0,0,247,0,0⟩⟩,
   ⟨8,4,0,6,⟨12949,(-7466),11617,96,640,0,0,0,0,0,0,0,104,148,0,0,0⟩,⟨30913,453,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0⟩⟩,
   ⟨8,4,1,13,⟨31561,(-22318),35793,(-26070),0,0,0,0,0,0,0,402,2454,3684,0,0,0⟩,⟨13940,453,15339,0,0,0,0,0,0,12235,0,0,0,0,0,378,0,0⟩⟩,
   ⟨8,5,0,(-4),⟨(-3515),(-7746),12890,(-2352),0,0,0,0,0,0,0,0,118,434,0,82,0⟩,⟨26487,5015,0,0,0,0,0,184,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,1,23,⟨0,(-12575),22090,(-22121),0,0,0,0,0,0,0,0,818,2430,65,0,0⟩,⟨8174,5488,8734,0,0,0,0,299,0,7388,0,0,0,0,0,158,0,0⟩⟩,
   ⟨8,6,0,13,⟨(-15673),(-8573),15927,1132,0,0,0,0,0,0,0,0,20,0,0,0,0⟩,⟨27723,8880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,1,21,⟨(-18390),(-7543),13456,(-2443),0,0,0,0,0,0,0,0,84,540,27,0,0⟩,⟨16168,8132,(-5260),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,3613,⟨108611,(-27407),20461,1013,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨79610,4000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,1,5,⟨(-96191),0,16738,(-2403),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-6084),15533,(-32059),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,2,0,3,⟨(-13071),(-14206),26322,12981,0,0,0,3697,0,0,0,60,0,2082,0,0,0⟩,⟨13041,1756,0,0,0,4038,0,0,0,0,0,0,0,0,0,428,0,0⟩⟩,
   ⟨9,3,0,(-5),⟨0,(-4061),4505,1166,2462,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-5691),8176,0,0,0,192,0,0,0,0,0,0,0,0,0,118,0,0⟩⟩,
   ⟨9,4,0,(-17),⟨(-11189),0,(-3661),(-3309),2307,0,0,0,0,0,0,0,16,0,0,4,0⟩,⟨(-25799),12908,0,0,0,0,0,0,320,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,5,0,(-21),⟨52898,(-9742),(-7652),(-21125),0,0,0,0,0,0,0,0,0,626,228,418,0⟩,⟨(-33050),17349,0,0,0,0,0,0,2449,0,0,0,0,0,0,0,753,0⟩⟩,
   ⟨9,6,0,(-5),⟨(-104822),11199,(-9599),(-36512),0,0,0,0,0,0,0,0,106,728,115,0,0⟩,⟨(-86016),25509,0,0,0,0,0,0,0,0,0,0,0,0,0,35,0,0⟩⟩,
   ⟨9,7,0,(-37),⟨(-111246),6619,0,(-27165),0,0,0,0,0,0,0,0,14,0,0,0,0⟩,⟨(-80554),26045,0,0,0,0,0,0,0,0,0,0,0,0,0,104,0,0⟩⟩,
   ⟨9,8,0,3749,⟨0,(-8132),(-38),(-21023),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,9567,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,6,⟨(-155409),12292,(-6120),0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-94348),29821,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs16_0 : startPairs9 par16 plane16 5 entries16 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs16_1 : startPairs9 par16 plane16 3 (entries16.drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs16_2 : startPairs9 par16 plane16 3 ((entries16.drop 5).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs16_3 : startPairs9 par16 plane16 3 (((entries16.drop 5).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs16_4 : startPairs9 par16 plane16 5 ((((entries16.drop 5).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs16_5 : startPairs9 par16 plane16 5 (((((entries16.drop 5).drop 3).drop 3).drop 3).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs16_6 : startPairs9 par16 plane16 8 ((((((entries16.drop 5).drop 3).drop 3).drop 3).drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs16_7 : allPairs9 par16 plane16 (((((((entries16.drop 5).drop 3).drop 3).drop 3).drop 5).drop 5).drop 8) = true := by decide +kernel

lemma pairs16 : allPairs9 par16 plane16 entries16 = true :=
  join_pairs par16 plane16 entries16 5 pairs16_0 (join_pairs par16 plane16 (entries16.drop 5) 3 pairs16_1 (join_pairs par16 plane16 ((entries16.drop 5).drop 3) 3 pairs16_2 (join_pairs par16 plane16 (((entries16.drop 5).drop 3).drop 3) 3 pairs16_3 (join_pairs par16 plane16 ((((entries16.drop 5).drop 3).drop 3).drop 3) 5 pairs16_4 (join_pairs par16 plane16 (((((entries16.drop 5).drop 3).drop 3).drop 3).drop 5) 5 pairs16_5 (join_pairs par16 plane16 ((((((entries16.drop 5).drop 3).drop 3).drop 3).drop 5).drop 5) 8 pairs16_6 (pairs16_7)))))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds16 : entries16.all (row9 par16 plane16) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved16 : Confirmed par16 plane16 entries16 :=
  ⟨by decide +kernel,pairs16,funds16⟩

def par17 : Params := ⟨97,2,6,6,6,7,3,2,1⟩
def plane17 : Ledger := ⟨(-4141790),(-4180791),11750761,1675843,7512⟩

def entries17 : List Ticket :=
  [⟨7,1,0,14,⟨(-184619196),22531195,5581241,(-647486),273977,0,0,0,0,0,584500,0,0,0,0,0,0⟩,⟨(-50226633),(-234224),0,0,0,0,0,0,0,0,0,0,0,0,0,98532,590645,0⟩⟩,
   ⟨7,1,1,9,⟨(-169048011),20920235,5262045,(-178469),2831859,0,0,0,0,0,1058606,0,0,0,0,0,0⟩,⟨(-48307061),(-239313),4210274,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,1,2,3,⟨(-58096304),0,18363283,(-178469),8063346,0,0,0,0,0,6035028,0,0,735120,0,0,0⟩,⟨0,(-4480615),(-13756854),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,2,0,8,⟨(-101034953),11806455,4687590,(-299793),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-27588759),(-1455832),0,0,0,0,0,0,0,0,0,0,0,0,0,110886,0,0⟩⟩,
   ⟨7,2,1,13,⟨(-96547188),12011585,3576075,(-257612),503933,0,0,1033117,0,0,28170,0,0,0,0,0,0⟩,⟨(-26754149),(-1503890),2550480,0,0,0,0,0,0,0,0,0,0,0,0,68866,0,0⟩⟩,
   ⟨7,2,2,15,⟨(-42914736),1419468,9950826,(-355201),3365702,0,0,6674652,0,0,984752,0,0,940996,0,0,0⟩,⟨0,(-1503890),(-18533553),0,0,0,0,0,0,31171,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,3,0,11,⟨(-35679114),3024963,4432082,(-195883),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-10883793),(-1956761),0,0,0,0,0,0,0,0,0,0,0,0,0,110808,0,0⟩⟩,
   ⟨7,3,1,2,⟨(-35783070),3742856,3462235,(-163280),168770,0,0,0,0,0,37908,0,13866,0,0,0,0⟩,⟨(-11060439),(-1951636),1757214,0,0,0,0,0,0,0,0,0,0,0,0,85940,0,0⟩⟩,
   ⟨7,3,2,18,⟨(-35813782),4720372,1989824,(-186369),111976,0,0,0,0,0,0,18779,0,0,0,0,0⟩,⟨0,(-1947247),(-9184191),0,0,0,0,0,0,0,0,0,0,0,0,55096,0,0⟩⟩,
   ⟨7,4,0,15,⟨(-15711006),0,4101603,(-96922),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-5496281),(-1324262),0,0,0,0,0,0,0,0,0,0,0,0,0,102146,0,0⟩⟩,
   ⟨7,4,1,4,⟨(-12256134),190079,3307563,(-488813),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-4801328),(-1428192),3013850,0,0,0,0,0,0,0,0,0,0,0,0,84418,0,0⟩⟩,
   ⟨7,4,2,14,⟨(-11256205),563073,2694313,256290,0,0,0,0,0,0,81804,11703,216,0,0,0,0⟩,⟨(-2419297),(-1428192),0,0,0,0,0,0,0,33229,0,0,0,0,0,66649,0,0⟩⟩,
   ⟨7,5,0,12,⟨3402779,(-2900807),3781356,(-1226948),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨1242527,(-739518),0,0,0,0,0,0,0,0,0,0,0,0,0,90948,0,0⟩⟩,
   ⟨7,5,1,7,⟨0,(-1711093),2681052,(-1033012),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,(-577501),935261,0,0,0,0,0,0,0,0,0,0,0,0,68441,0,0⟩⟩,
   ⟨7,5,2,12,⟨(-1676420),(-815098),1705426,(-579406),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-355634),(-290806),0,0,0,0,0,0,0,0,0,0,0,0,0,47560,0,0⟩⟩,
   ⟨7,6,0,(-3),⟨30568702,(-6588641),3100367,(-2019232),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨11549431,(-836838),0,0,0,0,0,0,0,0,0,0,0,0,0,68733,0,0⟩⟩,
   ⟨8,1,0,11,⟨(-234083486),27170360,8505317,(-250921),1529352,0,0,0,0,0,1330080,0,0,0,0,0,0⟩,⟨(-60577245),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,1,1,8,⟨(-245883070),29020116,8224635,(-250921),1542662,0,0,0,0,0,1820898,0,0,0,0,0,0⟩,⟨(-62160549),0,3646718,0,0,0,490819,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,0,12,⟨(-138108037),12064335,11990785,(-406359),1867094,0,0,0,0,0,683748,0,0,679400,0,0,0⟩,⟨(-33862842),(-1630938),0,0,0,0,0,554,0,0,0,0,0,0,0,0,0,766128⟩⟩,
   ⟨8,2,1,8,⟨(-136973308),10611832,14397274,(-1342849),2277074,612571,0,0,0,0,922396,217312,0,1138346,0,0,0⟩,⟨(-34301764),(-1572889),1246613,0,0,0,0,0,0,715638,0,0,0,0,0,0,0,686286⟩⟩,
   ⟨8,3,0,12,⟨(-63500312),5689021,6011503,(-256290),104977,0,0,0,0,0,6668,11584,0,0,0,0,0⟩,⟨(-16321038),(-2183035),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,3,1,9,⟨(-61649488),5245812,6788981,(-1766398),188643,0,0,0,0,0,0,113731,176682,240686,0,0,0⟩,⟨(-16371489),(-2183035),1438724,0,0,0,115366,0,0,717258,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,4,0,(-3),⟨(-24441441),76383,5999164,(-183793),72452,0,0,0,0,0,0,0,22974,2194,0,0,0⟩,⟨(-6978478),(-1875734),0,0,0,0,0,0,0,0,0,0,0,0,0,2231,0,0⟩⟩,
   ⟨8,4,1,21,⟨(-15011455),(-2458162),9015831,(-3819504),0,0,0,0,0,0,0,73467,330504,538586,0,0,0⟩,⟨(-6409280),(-1875734),3700726,0,0,0,0,217591,0,1953517,0,0,0,0,0,35313,0,0⟩⟩,
   ⟨8,5,0,16,⟨(-18117614),(-1523828),6087932,(-602480),0,0,0,0,0,0,0,0,17312,58562,0,5044,0⟩,⟨(-5581690),(-613414),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,1,5,⟨(-16538514),(-1953283),6693225,(-1052150),0,0,0,0,0,0,190142,0,34396,292272,0,0,0⟩,⟨(-5491609),(-613414),(-184255),0,0,0,195824,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,0,13,⟨(-1038510),(-5346307),7301193,(-1418749),0,0,0,0,0,0,225804,0,0,0,139587,0,0⟩,⟨(-130866),188238,0,0,0,0,0,159291,0,0,0,0,0,0,0,11862,0,0⟩⟩,
   ⟨8,7,0,10,⟨2188856,(-5610376),6478969,(-1529699),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨721441,1335190,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,4,0,6,⟨10416089,0,1021145,0,6138,0,0,0,0,0,0,3829,16014,6722,0,0,0⟩,⟨(-4383152),(-2502190),0,0,6914098,6894351,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,5,0,0,⟨(-10941804),1841115,54819,(-3617047),0,0,0,0,0,0,0,0,0,0,147421,47012,0⟩,⟨(-5609125),(-1370685),0,0,0,0,0,0,899339,0,0,0,0,0,0,8954,0,0⟩⟩,
   ⟨9,6,0,5,⟨12582697,(-1623723),63222,(-10508930),0,0,0,0,0,0,15336,0,61800,243804,315449,0,0⟩,⟨(-2933069),(-54749),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,7,0,6,⟨864424,260384,0,(-7253579),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-556244),714084,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,6,⟨0,0,70597,(-24093504),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,1692672,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,1,⟨42364170,(-6691953),2056848,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨23358842,(-1297175),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs17_0 : startPairs9 par17 plane17 5 entries17 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs17_1 : startPairs9 par17 plane17 4 (entries17.drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs17_2 : startPairs9 par17 plane17 4 ((entries17.drop 5).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs17_3 : startPairs9 par17 plane17 6 (((entries17.drop 5).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs17_4 : startPairs9 par17 plane17 7 ((((entries17.drop 5).drop 4).drop 4).drop 6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs17_5 : allPairs9 par17 plane17 (((((entries17.drop 5).drop 4).drop 4).drop 6).drop 7) = true := by decide +kernel

lemma pairs17 : allPairs9 par17 plane17 entries17 = true :=
  join_pairs par17 plane17 entries17 5 pairs17_0 (join_pairs par17 plane17 (entries17.drop 5) 4 pairs17_1 (join_pairs par17 plane17 ((entries17.drop 5).drop 4) 4 pairs17_2 (join_pairs par17 plane17 (((entries17.drop 5).drop 4).drop 4) 6 pairs17_3 (join_pairs par17 plane17 ((((entries17.drop 5).drop 4).drop 4).drop 6) 7 pairs17_4 (pairs17_5)))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds17 : entries17.all (row9 par17 plane17) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved17 : Confirmed par17 plane17 entries17 :=
  ⟨by decide +kernel,pairs17,funds17⟩

def par18 : Params := ⟨97,2,6,7,7,7,3,2,0⟩
def plane18 : Ledger := ⟨9422,(-84606),211821,75739,13⟩

def entries18 : List Ticket :=
  [⟨7,1,0,8,⟨(-1352469),87844,234088,(-14766),3752,0,0,0,0,0,14528,0,0,0,0,0,0⟩,⟨(-186445),(-134019),0,0,0,0,0,0,0,0,0,0,0,0,0,3062,0,0⟩⟩,
   ⟨7,1,1,1,⟨(-504061),0,208013,511,27802,0,0,0,0,0,29804,0,0,0,0,0,0⟩,⟨0,(-134019),68644,0,0,0,0,0,0,0,0,0,0,0,0,1825,0,0⟩⟩,
   ⟨7,1,2,6,⟨635934,(-118105),173381,511,0,0,0,0,0,0,51802,0,0,0,0,0,0⟩,⟨0,(-156016),388614,0,0,0,0,0,0,0,0,0,0,0,0,657,46181,0⟩⟩,
   ⟨7,2,0,16,⟨(-427816),(-24556),204835,(-343),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨18923,(-150297),0,0,0,0,0,0,0,0,0,0,0,0,0,2434,0,0⟩⟩,
   ⟨7,2,1,17,⟨30701,(-51497),156237,(-343),114,0,0,0,0,0,0,25,0,0,0,0,0⟩,⟨127114,(-144874),53973,0,0,0,0,0,0,0,0,0,0,0,0,1952,0,0⟩⟩,
   ⟨7,2,2,7,⟨1027497,(-142740),103095,(-1480),26675,0,0,51721,0,0,568,49,0,0,0,0,0⟩,⟨0,(-143094),377306,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,3,0,(-7),⟨(-136757),(-69055),196611,4274,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨76676,(-151773),0,0,0,0,0,0,0,0,0,0,0,0,0,2575,0,0⟩⟩,
   ⟨7,3,1,13,⟨518482,(-118761),145092,9448,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨204906,(-146663),62748,0,0,0,0,0,0,0,0,0,0,0,0,1775,0,0⟩⟩,
   ⟨7,3,2,12,⟨1184831,(-165621),86831,(-60),0,0,0,0,0,0,112,0,172,0,0,0,0⟩,⟨445893,(-149024),0,0,0,0,0,0,0,0,0,0,0,0,0,875,0,0⟩⟩,
   ⟨7,4,0,16,⟨(-745750),0,186845,640,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-178846),(-108896),0,0,0,0,0,0,0,0,0,0,0,0,0,2221,0,0⟩⟩,
   ⟨7,4,1,(-5),⟨0,(-60555),134584,640,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,(-111633),100363,0,0,0,0,0,0,0,0,0,0,0,0,1466,0,0⟩⟩,
   ⟨7,4,2,14,⟨792633,(-129968),87239,32,0,0,0,0,0,0,112,3,0,0,0,0,0⟩,⟨285105,(-111915),0,0,0,0,0,0,0,22,0,0,0,0,0,353,9790,0⟩⟩,
   ⟨7,5,0,2,⟨(-1283572),60600,176465,(-24595),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-400762),(-64508),0,0,0,0,0,0,0,0,0,0,0,0,0,1721,0,0⟩⟩,
   ⟨7,6,0,12,⟨(-1933587),138379,161022,(-13629),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-588023),(-31870),0,0,0,0,0,0,0,0,0,0,0,0,0,984,0,0⟩⟩,
   ⟨8,1,0,10,⟨(-2165529),130491,349118,511,121373,0,0,0,0,0,107088,0,0,0,0,0,0⟩,⟨(-746452),(-32512),0,0,93440,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,1,1,11,⟨(-1483950),132000,189863,511,0,0,0,0,0,0,55774,0,0,0,0,0,0⟩,⟨(-582771),(-32512),(-28700),0,42127,0,0,0,0,0,0,0,0,0,0,2704,0,0⟩⟩,
   ⟨8,2,0,16,⟨(-1014380),76857,145783,(-12944),18597,0,0,0,0,0,1804,3363,0,1870,0,0,0⟩,⟨(-440209),(-67506),0,0,6241,0,0,0,0,0,0,0,0,0,0,0,0,4820⟩⟩,
   ⟨8,2,1,13,⟨(-341412),12883,113539,(-12897),8721,0,0,0,0,0,4864,3328,0,4918,0,0,0⟩,⟨(-277552),(-67506),0,0,0,0,6206,0,0,0,0,0,0,0,0,0,0,879⟩⟩,
   ⟨8,3,0,(-6),⟨(-226866),(-14575),110852,(-149),0,0,0,0,0,0,0,15,14,0,0,0,0⟩,⟨(-270617),(-81313),0,0,0,0,0,0,0,0,0,0,0,0,0,278,0,0⟩⟩,
   ⟨8,3,1,12,⟨469113,(-93268),101195,(-18114),2174,0,0,0,0,0,2898,1295,1498,5582,0,0,0⟩,⟨(-107196),(-81313),6849,0,0,0,9201,0,0,0,0,0,0,0,0,0,787,0⟩⟩,
   ⟨8,4,0,2,⟨(-321819),(-14402),108631,(-511),0,0,0,0,0,0,0,0,128,446,0,0,0⟩,⟨(-374359),(-56629),0,0,0,0,0,0,0,0,0,0,0,0,0,218,0,0⟩⟩,
   ⟨8,4,1,11,⟨384372,(-91887),99649,(-41915),0,0,0,0,0,0,0,1008,3160,6274,0,0,0⟩,⟨(-217764),(-56629),41367,0,0,0,19408,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,0,13,⟨(-1190599),82733,105808,(-1579),0,0,0,0,0,0,0,0,44,194,0,0,0⟩,⟨(-699423),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,0,7,⟨(-1932181),158331,114560,(-530),0,0,0,0,0,0,114,0,12,80,0,0,0⟩,⟨(-990981),49950,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,10,⟨(-2767956),244899,125910,(-7321),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-1330808),105171,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,5,0,3,⟨169901,0,89351,(-93449),0,0,0,0,0,0,0,0,1740,8538,0,1094,0⟩,⟨(-77872),(-113877),0,0,58870,46679,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,6,0,1,⟨0,5592,58226,(-238316),0,0,0,0,0,0,4148,0,1196,9300,8319,3370,0⟩,⟨(-282262),(-49604),0,0,0,0,0,0,6641,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,7,0,3,⟨(-130273),37948,61579,(-139249),0,0,0,0,0,0,5478,0,0,5330,0,0,0⟩,⟨(-427457),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,26724,⟨174200,0,73205,(-564674),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-207216),(-34548),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,4,⟨194592,0,56562,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-275410),(-3438),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs18_0 : startPairs9 par18 plane18 5 entries18 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs18_1 : startPairs9 par18 plane18 4 (entries18.drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs18_2 : startPairs9 par18 plane18 5 ((entries18.drop 5).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs18_3 : startPairs9 par18 plane18 9 (((entries18.drop 5).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs18_4 : allPairs9 par18 plane18 ((((entries18.drop 5).drop 4).drop 5).drop 9) = true := by decide +kernel

lemma pairs18 : allPairs9 par18 plane18 entries18 = true :=
  join_pairs par18 plane18 entries18 5 pairs18_0 (join_pairs par18 plane18 (entries18.drop 5) 4 pairs18_1 (join_pairs par18 plane18 ((entries18.drop 5).drop 4) 5 pairs18_2 (join_pairs par18 plane18 (((entries18.drop 5).drop 4).drop 5) 9 pairs18_3 (pairs18_4))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds18 : entries18.all (row9 par18 plane18) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved18 : Confirmed par18 plane18 entries18 :=
  ⟨by decide +kernel,pairs18,funds18⟩

def par19 : Params := ⟨97,0,5,2,6,0,3,2,0⟩
def plane19 : Ledger := ⟨(-18),(-4),0,0,0⟩

def entries19 : List Ticket :=
  [⟨7,3,0,1,⟨0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,4,0,5,⟨0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,0,0,⟨0,0,2,34,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,6,0,1,⟨0,0,1,44,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,0,(-2),⟨(-155),16,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0⟩⟩,
   ⟨8,3,0,0,⟨(-26),(-120),200,0,0,0,0,0,0,0,24,0,0,24,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,0,0⟩⟩,
   ⟨8,4,0,2,⟨0,(-124),200,0,0,0,0,0,0,0,24,0,0,24,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,0,0⟩⟩,
   ⟨8,5,0,(-1),⟨(-77),5,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0⟩⟩,
   ⟨8,6,0,1,⟨(-58),3,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,2,⟨(-35),0,5,(-5),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs19 : allPairs9 par19 plane19 entries19 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds19 : entries19.all (row9 par19 plane19) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved19 : Confirmed par19 plane19 entries19 :=
  ⟨by decide +kernel,pairs19,funds19⟩

def par20 : Params := ⟨97,1,5,2,6,0,3,2,0⟩
def plane20 : Ledger := ⟨778,(-4952),5236,2801,21⟩

def entries20 : List Ticket :=
  [⟨6,3,0,(-1),⟨0,(-2373),4992,(-435),0,0,0,0,0,0,0,6,102,14,0,0,0⟩,⟨(-27528),4257,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,3,1,2,⟨(-17503),0,5165,(-504),0,0,0,0,0,0,142,11,114,212,0,0,0⟩,⟨0,4257,(-33706),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,4,0,(-3),⟨(-22993),0,4647,(-1088),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-31469),5317,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,4,1,4,⟨0,(-2311),4360,(-529),0,0,0,0,0,0,0,0,10,0,0,0,0⟩,⟨0,5520,(-32801),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,5,0,(-3),⟨(-28247),0,4579,(-2446),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-33565),6408,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,5,1,(-1),⟨0,(-2694),3743,(-2215),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,6330,(-32334),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,1,0,(-6),⟨20877,(-3843),5723,484,0,0,0,0,0,0,1500,0,0,0,0,0,0⟩,⟨(-16278),179,0,0,0,0,0,0,0,0,0,0,0,0,0,367,0,0⟩⟩,
   ⟨7,1,1,0,⟨(-12179),1082,4997,729,498,0,0,0,0,0,1924,0,0,0,0,0,0⟩,⟨0,0,(-22299),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,2,0,(-8),⟨9979,(-3628),6437,(-877),116,0,0,0,0,0,162,117,0,304,0,0,0⟩,⟨(-13742),(-185),0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0⟩⟩,
   ⟨7,2,1,2,⟨(-17257),0,6538,(-877),116,0,0,0,0,0,350,117,0,490,0,0,0⟩,⟨0,(-185),(-21331),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,3,0,1,⟨77,(-2606),5922,(-639),120,0,0,0,0,0,0,47,66,114,0,0,0⟩,⟨(-13154),(-116),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,3,1,0,⟨(-28114),1110,6073,(-639),120,0,0,0,0,0,194,47,66,308,0,0,0⟩,⟨0,(-116),(-20706),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,4,0,(-3),⟨713,(-3095),5503,(-58),0,0,0,0,0,0,0,0,38,0,0,0,0⟩,⟨(-12951),831,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,4,1,(-6),⟨(-29382),1470,4769,(-164),0,0,0,0,0,0,0,0,48,0,0,0,0⟩,⟨0,914,(-21699),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,0,2,⟨1866,(-3856),5347,(-284),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-13559),1972,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,1,0,⟨(-30052),957,4629,(-1194),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,1929,(-22243),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,6,0,97,⟨(-3458),(-3896),5440,(-864),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-13873),2486,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,6,1,3,⟨(-36117),833,5104,(-1382),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-21955),2376,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,0,(-5),⟨13554,(-3523),6141,(-944),0,0,0,0,0,0,138,26,0,152,0,0,0⟩,⟨125,(-4151),0,0,0,0,0,0,0,0,0,0,0,0,0,190,0,0⟩⟩,
   ⟨8,2,1,(-10),⟨(-12843),410,5525,(-1034),0,0,0,0,0,0,140,76,0,300,0,0,0⟩,⟨0,(-4113),(-7461),0,0,0,0,0,0,0,0,0,0,0,0,7,0,0⟩⟩,
   ⟨8,3,0,0,⟨1850,(-2942),6711,(-773),123,0,0,0,0,0,0,53,52,122,0,0,0⟩,⟨1124,(-4313),0,0,0,0,0,0,0,0,0,0,0,0,0,206,0,0⟩⟩,
   ⟨8,3,1,(-6),⟨(-26037),1245,6059,(-811),123,0,0,0,0,0,84,57,56,214,0,0,0⟩,⟨0,(-4313),(-6622),0,0,0,27,0,0,0,0,0,0,0,0,75,0,0⟩⟩,
   ⟨8,4,0,(-7),⟨(-1874),(-3309),6993,(-729),0,0,0,0,0,0,0,0,92,140,0,0,0⟩,⟨762,(-3692),0,0,0,0,0,0,0,0,0,0,0,0,0,359,0,0⟩⟩,
   ⟨8,4,1,(-5),⟨(-29631),1089,6037,(-1076),0,0,0,0,0,0,0,9,116,194,0,0,0⟩,⟨0,(-3692),(-6943),0,0,0,161,0,0,0,0,0,0,0,0,176,0,0⟩⟩,
   ⟨8,5,0,(-11),⟨412,(-4272),6834,(-937),0,0,0,0,0,0,0,0,32,98,15,0,0⟩,⟨(-948),(-2296),0,0,0,0,0,0,0,0,0,0,0,0,0,506,0,0⟩⟩,
   ⟨8,5,1,20,⟨(-26429),(-189),6167,(-1845),0,0,0,0,0,0,0,0,64,220,24,0,0⟩,⟨0,(-2296),(-8844),0,0,0,236,0,0,0,0,0,0,0,0,437,0,0⟩⟩,
   ⟨8,6,0,(-6),⟨0,(-4522),6349,(-272),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-765),(-1409),0,0,0,0,0,0,0,0,0,0,0,0,0,292,0,0⟩⟩,
   ⟨8,6,1,4,⟨(-28003),11,5207,(-400),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-8958),(-1421),0,0,0,0,0,0,0,0,0,0,0,0,0,89,0,0⟩⟩,
   ⟨8,7,0,1,⟨(-3069),(-4649),6070,(-220),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,(-845),0,0,0,0,0,0,0,0,0,0,0,0,0,125,0,0⟩⟩,
   ⟨8,7,1,(-2),⟨(-33388),0,5274,(-400),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-8631),(-767),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,2,0,(-3),⟨67709,(-8369),4784,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,(-816),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,3,0,(-7),⟨35709,(-4190),4121,0,0,0,0,0,0,0,0,8,0,0,0,0,0⟩,⟨0,(-1522),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,4,0,(-13),⟨0,0,3960,0,0,0,0,0,0,0,0,0,88,136,0,8,0⟩,⟨0,(-1305),0,0,0,62,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,5,0,(-9),⟨(-21989),1873,3921,0,0,0,0,0,0,0,0,0,92,122,199,0,0⟩,⟨0,(-4017),0,0,0,0,0,0,0,0,0,0,0,0,0,443,0,0⟩⟩,
   ⟨9,6,0,17,⟨(-53836),7243,1933,0,0,0,0,0,0,0,0,0,18,158,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,7,0,4,⟨(-84139),10847,2126,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,895,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,609,⟨7586,0,(-2),(-23533),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,(-1),⟨0,535,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs20_0 : startPairs9 par20 plane20 5 entries20 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs20_1 : startPairs9 par20 plane20 5 (entries20.drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs20_2 : startPairs9 par20 plane20 3 ((entries20.drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs20_3 : startPairs9 par20 plane20 4 (((entries20.drop 5).drop 5).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs20_4 : startPairs9 par20 plane20 6 ((((entries20.drop 5).drop 5).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs20_5 : allPairs9 par20 plane20 (((((entries20.drop 5).drop 5).drop 3).drop 4).drop 6) = true := by decide +kernel

lemma pairs20 : allPairs9 par20 plane20 entries20 = true :=
  join_pairs par20 plane20 entries20 5 pairs20_0 (join_pairs par20 plane20 (entries20.drop 5) 5 pairs20_1 (join_pairs par20 plane20 ((entries20.drop 5).drop 5) 3 pairs20_2 (join_pairs par20 plane20 (((entries20.drop 5).drop 5).drop 3) 4 pairs20_3 (join_pairs par20 plane20 ((((entries20.drop 5).drop 5).drop 3).drop 4) 6 pairs20_4 (pairs20_5)))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds20 : entries20.all (row9 par20 plane20) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved20 : Confirmed par20 plane20 entries20 :=
  ⟨by decide +kernel,pairs20,funds20⟩

def par21 : Params := ⟨97,2,5,2,6,0,3,2,0⟩
def plane21 : Ledger := ⟨(-7640),3783,(-684),5951,138⟩

def entries21 : List Ticket :=
  [⟨5,3,0,144,⟨47592,0,(-5672),(-3547),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨31719,(-10618),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨5,3,1,(-3),⟨50154,0,(-4872),(-5625),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨27306,(-10618),14612,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨5,3,2,(-2),⟨0,6425,(-3875),(-5096),0,0,0,0,0,0,0,44,0,0,0,0,0⟩,⟨0,(-10618),30545,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨5,4,0,(-3),⟨50498,0,(-5525),(-10188),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨27693,(-9740),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨5,4,1,(-4),⟨47102,0,(-3235),(-9703),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨23281,(-9740),14055,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,1,0,1,⟨(-9697),3249,(-3301),1191,0,0,0,1796,0,0,2960,0,0,0,0,0,0⟩,⟨20486,(-6837),0,2505,0,0,0,0,0,0,0,0,0,0,0,717,0,0⟩⟩,
   ⟨6,1,1,(-2),⟨24117,(-190),(-4191),4214,396,0,0,0,0,0,2980,0,0,0,0,0,0⟩,⟨25057,(-6839),14012,5511,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,1,2,(-4),⟨37985,(-2638),(-1321),4214,1597,0,0,0,0,0,4876,0,0,0,0,0,0⟩,⟨0,(-6834),35887,3608,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,2,0,2,⟨(-36024),4706,326,545,791,0,0,0,0,0,1126,0,0,804,0,0,0⟩,⟨18749,(-8795),0,3369,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,2,1,(-1),⟨(-10507),546,2786,842,939,0,0,0,0,0,1624,0,0,1228,0,0,0⟩,⟨16729,(-8795),13371,3592,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,2,2,(-4),⟨13375,(-3168),4800,1436,642,0,0,0,0,0,1972,0,0,1652,0,0,0⟩,⟨0,(-8795),27559,3815,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,3,0,(-1),⟨(-30080),7058,(-2365),(-1826),0,0,0,0,0,0,0,176,0,0,0,0,0⟩,⟨15809,(-9305),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,3,1,(-3),⟨(-12962),5885,(-2954),(-2498),0,0,0,0,0,0,0,140,40,0,0,0,0⟩,⟨13018,(-9296),13016,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,3,2,(-6),⟨5647,4335,(-3212),(-2637),0,0,0,0,0,0,0,78,458,0,0,0,0⟩,⟨0,(-9296),23899,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,4,0,1,⟨(-14023),6283,(-3943),(-6161),0,0,0,0,0,0,0,0,102,0,0,0,0⟩,⟨12803,(-8414),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,4,1,(-3),⟨(-4734),4811,(-1990),(-4230),0,0,0,0,0,0,0,0,140,0,0,0,0⟩,⟨9799,(-8414),14772,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,4,2,(-7),⟨12454,3028,(-1370),(-4135),0,0,0,0,0,0,0,0,170,0,0,0,0⟩,⟨0,(-8414),21117,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,5,0,0,⟨(-12942),5428,(-1715),(-6531),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨12544,(-7524),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,5,1,(-8),⟨13882,3794,(-3770),(-12496),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨7828,(-7594),14408,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,1,0,(-7),⟨(-22350),2093,94,(-357),0,0,0,0,0,0,4430,0,0,0,0,0,0⟩,⟨9643,(-4060),0,0,0,0,0,0,0,0,0,0,0,0,0,1972,0,0⟩⟩,
   ⟨7,1,1,(-3),⟨(-12625),0,2834,1493,0,0,0,0,0,0,6280,0,0,0,0,0,0⟩,⟨6091,(-4093),21308,0,0,0,0,0,0,0,0,0,0,0,0,2718,0,0⟩⟩,
   ⟨7,1,2,0,⟨0,(-2901),6364,3682,2862,0,0,0,0,0,8514,0,0,0,0,0,0⟩,⟨0,(-4103),23977,0,0,0,0,0,0,0,0,0,0,0,0,1842,0,0⟩⟩,
   ⟨7,2,0,(-10),⟨(-13187),(-17253),29848,(-4556),417,0,0,0,0,0,3618,639,0,4482,0,0,0⟩,⟨11970,(-6072),0,0,0,0,0,0,0,0,0,0,0,0,0,5463,0,0⟩⟩,
   ⟨7,2,1,(-2),⟨7807,(-18706),28940,(-4556),621,0,0,0,0,0,3620,690,0,4484,0,0,0⟩,⟨9547,(-6072),13007,0,0,0,0,0,0,0,0,0,0,0,0,4867,0,0⟩⟩,
   ⟨7,2,2,(-3),⟨15978,(-11294),16414,(-4556),4557,0,0,0,0,0,2170,690,0,3034,0,0,0⟩,⟨0,(-6072),17460,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1481⟩⟩,
   ⟨7,3,0,(-5),⟨(-45218),5143,2080,(-3496),519,0,0,0,0,0,72,248,414,556,0,0,0⟩,⟨6647,(-7541),0,0,0,0,0,0,0,0,0,0,0,0,0,1008,0,0⟩⟩,
   ⟨7,3,1,(-7),⟨(-25216),3536,1617,(-3501),532,0,0,0,0,0,116,257,408,616,0,0,0⟩,⟨4001,(-7538),13130,0,0,0,0,0,0,0,0,0,0,0,0,600,0,0⟩⟩,
   ⟨7,3,2,(-1),⟨(-4486),1445,1760,(-3633),508,32,0,0,0,0,124,305,380,780,0,0,0⟩,⟨0,(-7538),14492,0,0,0,0,0,0,0,0,0,0,0,0,289,0,0⟩⟩,
   ⟨7,4,0,(-5),⟨(-29754),5372,(-544),(-899),0,0,0,0,0,0,0,0,330,0,0,0,0⟩,⟨4909,(-7088),0,0,0,0,0,0,0,0,0,0,0,0,0,585,0,0⟩⟩,
   ⟨7,4,1,(-1),⟨(-9638),4109,(-1560),(-792),0,0,0,0,0,0,0,0,314,0,0,0,0⟩,⟨2434,(-7088),10824,0,0,0,0,0,0,0,0,0,0,0,0,58,0,0⟩⟩,
   ⟨7,4,2,(-2),⟨4341,2834,(-1026),(-1990),0,0,0,0,0,0,0,0,302,0,0,0,0⟩,⟨0,(-7088),10829,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,0,(-8),⟨(-13305),3470,(-118),(-1030),0,0,0,0,0,0,0,0,150,0,0,0,0⟩,⟨3101,(-6187),0,0,0,0,0,0,0,0,0,0,0,0,0,559,0,0⟩⟩,
   ⟨7,5,1,(-4),⟨7158,2295,(-1325),(-1280),0,0,0,0,0,0,0,0,130,0,0,0,0⟩,⟨823,(-6204),8471,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,2,(-3),⟨18126,1827,(-1492),(-5136),0,0,0,0,0,0,0,0,52,0,0,0,0⟩,⟨7110,(-6176),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,6,0,(-3),⟨(-7845),3691,(-788),(-3401),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨3288,(-5458),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,6,1,(-4),⟨(-247),3023,418,(-4059),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,(-6115),9164,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,0,(-6),⟨(-34160),1488,2171,(-4988),393,0,0,0,0,0,172,300,0,954,0,0,0⟩,⟨3030,(-3349),0,0,0,0,0,0,0,0,0,0,0,0,0,914,0,0⟩⟩,
   ⟨8,2,1,(-8),⟨(-17991),969,782,(-4692),106,0,0,0,0,0,190,232,0,852,0,0,0⟩,⟨0,(-3349),12789,0,0,0,0,0,0,0,0,0,0,0,0,565,0,0⟩⟩,
   ⟨8,2,2,(-10),⟨1143,(-314),(-38),(-4429),0,0,0,0,0,0,184,240,0,878,0,0,0⟩,⟨0,(-3349),9859,0,0,0,0,0,0,0,0,0,0,0,0,73,0,0⟩⟩,
   ⟨8,3,0,(-8),⟨(-53289),4556,3000,(-3850),565,0,0,0,0,0,144,237,318,564,0,0,0⟩,⟨(-2033),(-5294),0,0,0,0,0,0,0,0,0,0,0,0,0,1274,0,0⟩⟩,
   ⟨8,3,1,2,⟨(-33193),3082,2304,(-3859),577,10,0,0,0,0,166,239,318,594,0,0,0⟩,⟨(-4663),(-5294),12935,0,0,0,0,0,0,0,0,0,0,0,0,835,0,0⟩⟩,
   ⟨8,3,2,(-4),⟨(-13210),1780,1342,(-3969),565,24,0,0,0,0,118,250,332,610,0,0,0⟩,⟨0,(-5294),5624,0,0,0,0,0,0,0,0,0,0,0,0,357,0,0⟩⟩,
   ⟨8,4,0,(-1),⟨(-47802),4570,2749,(-4214),0,0,0,0,0,0,0,4,518,560,0,0,0⟩,⟨(-5046),(-5763),0,0,0,0,0,0,0,0,0,0,0,0,0,1582,0,0⟩⟩,
   ⟨8,4,1,2,⟨(-27768),3149,1999,(-4293),0,0,0,0,0,0,4,10,516,582,0,0,0⟩,⟨(-7675),(-5763),13041,0,0,0,33,0,0,0,0,0,0,0,0,1133,0,0⟩⟩,
   ⟨8,4,2,6,⟨(-7912),1825,1111,(-4287),0,0,0,0,0,0,0,15,510,590,0,0,0⟩,⟨0,(-5763),2690,0,0,0,34,0,0,0,0,0,0,0,0,661,0,0⟩⟩,
   ⟨8,5,0,(-4),⟨(-32426),2723,3014,(-5607),0,0,0,0,0,0,0,0,230,676,11,0,0⟩,⟨(-7600),(-4835),0,0,0,0,0,0,0,0,0,0,0,0,0,2062,0,0⟩⟩,
   ⟨8,5,1,13,⟨(-12482),1353,2188,(-5589),0,6,0,0,0,0,12,0,228,700,8,0,0⟩,⟨(-10244),(-4835),12945,0,0,0,0,0,0,0,0,0,0,0,0,1600,0,0⟩⟩,
   ⟨8,5,2,10,⟨7600,6,1251,(-5785),0,18,0,0,0,0,0,0,232,702,16,0,0⟩,⟨0,(-4835),0,0,0,0,0,0,0,0,0,0,0,0,0,1133,0,0⟩⟩,
   ⟨8,6,0,(-8),⟨0,(-6355),10396,(-16497),0,0,0,0,0,0,908,0,144,2370,0,0,0⟩,⟨7813,(-3983),0,0,0,0,0,738,0,0,0,0,0,0,0,3596,0,0⟩⟩,
   ⟨8,6,1,4,⟨1023,183,2317,(-5693),0,0,0,0,0,0,0,0,118,224,45,0,0⟩,⟨51,(-3983),(-4540),0,0,0,0,0,0,0,0,0,0,0,0,1360,0,0⟩⟩,
   ⟨8,6,2,2,⟨21399,0,0,(-3035),0,0,0,0,0,0,0,0,48,0,0,0,0⟩,⟨(-5873),(-3983),0,0,0,0,0,0,0,0,0,0,0,0,0,289,0,0⟩⟩,
   ⟨8,7,0,(-8),⟨(-4056),1930,451,(-3209),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-8457),(-3163),0,0,0,0,0,0,0,0,0,0,0,0,0,399,0,0⟩⟩,
   ⟨8,7,1,(-5),⟨15961,377,67,(-3209),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-11226),(-3053),8659,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,2,0,3,⟨(-79866),8273,2443,(-13047),0,0,0,0,0,0,178,0,0,0,0,0,526⟩,⟨(-20183),2059,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,3,0,(-4),⟨(-69372),9231,1584,(-14899),0,0,0,0,0,0,0,183,0,0,0,0,0⟩,⟨(-16967),57,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,4,0,(-14),⟨(-52720),7254,3166,(-18622),0,0,0,0,0,0,0,31,490,594,0,54,0⟩,⟨(-24186),(-1351),0,0,0,0,0,0,0,0,0,0,0,0,0,56,0,0⟩⟩,
   ⟨9,5,0,(-5),⟨172847,(-62021),49803,(-114999),0,0,0,0,0,0,1012,0,1998,4564,4511,52,0⟩,⟨(-12945),(-877),0,0,0,0,0,0,0,0,0,0,0,0,0,16961,0,0⟩⟩,
   ⟨9,6,0,1,⟨24399,0,1442,(-29139),0,0,0,0,0,0,0,0,144,1046,208,12,0⟩,⟨(-27574),0,0,0,0,0,0,572,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,7,0,(-16),⟨40070,(-1311),4680,(-20586),0,0,0,0,0,0,0,0,88,0,0,0,0⟩,⟨(-38890),829,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,1836,⟨65977,(-4780),8414,(-19844),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-26805),(-3280),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,4573,⟨109997,(-6042),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-43798),763,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs21_0 : startPairs9 par21 plane21 4 entries21 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs21_1 : startPairs9 par21 plane21 4 (entries21.drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs21_2 : startPairs9 par21 plane21 3 ((entries21.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs21_3 : startPairs9 par21 plane21 2 (((entries21.drop 4).drop 4).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs21_4 : startPairs9 par21 plane21 2 ((((entries21.drop 4).drop 4).drop 3).drop 2) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs21_5 : startPairs9 par21 plane21 2 (((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs21_6 : startPairs9 par21 plane21 2 ((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs21_7 : startPairs9 par21 plane21 4 (((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2).drop 2) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs21_8 : startPairs9 par21 plane21 3 ((((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2).drop 2).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs21_9 : startPairs9 par21 plane21 3 (((((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2).drop 2).drop 4).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs21_10 : startPairs9 par21 plane21 3 ((((((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2).drop 2).drop 4).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs21_11 : startPairs9 par21 plane21 3 (((((((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2).drop 2).drop 4).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs21_12 : startPairs9 par21 plane21 5 ((((((((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2).drop 2).drop 4).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs21_13 : startPairs9 par21 plane21 5 (((((((((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2).drop 2).drop 4).drop 3).drop 3).drop 3).drop 3).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs21_14 : startPairs9 par21 plane21 9 ((((((((((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2).drop 2).drop 4).drop 3).drop 3).drop 3).drop 3).drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs21_15 : allPairs9 par21 plane21 (((((((((((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2).drop 2).drop 4).drop 3).drop 3).drop 3).drop 3).drop 5).drop 5).drop 9) = true := by decide +kernel

lemma pairs21 : allPairs9 par21 plane21 entries21 = true :=
  join_pairs par21 plane21 entries21 4 pairs21_0 (join_pairs par21 plane21 (entries21.drop 4) 4 pairs21_1 (join_pairs par21 plane21 ((entries21.drop 4).drop 4) 3 pairs21_2 (join_pairs par21 plane21 (((entries21.drop 4).drop 4).drop 3) 2 pairs21_3 (join_pairs par21 plane21 ((((entries21.drop 4).drop 4).drop 3).drop 2) 2 pairs21_4 (join_pairs par21 plane21 (((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2) 2 pairs21_5 (join_pairs par21 plane21 ((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2) 2 pairs21_6 (join_pairs par21 plane21 (((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2).drop 2) 4 pairs21_7 (join_pairs par21 plane21 ((((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2).drop 2).drop 4) 3 pairs21_8 (join_pairs par21 plane21 (((((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2).drop 2).drop 4).drop 3) 3 pairs21_9 (join_pairs par21 plane21 ((((((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2).drop 2).drop 4).drop 3).drop 3) 3 pairs21_10 (join_pairs par21 plane21 (((((((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2).drop 2).drop 4).drop 3).drop 3).drop 3) 3 pairs21_11 (join_pairs par21 plane21 ((((((((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2).drop 2).drop 4).drop 3).drop 3).drop 3).drop 3) 5 pairs21_12 (join_pairs par21 plane21 (((((((((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2).drop 2).drop 4).drop 3).drop 3).drop 3).drop 3).drop 5) 5 pairs21_13 (join_pairs par21 plane21 ((((((((((((((entries21.drop 4).drop 4).drop 3).drop 2).drop 2).drop 2).drop 2).drop 4).drop 3).drop 3).drop 3).drop 3).drop 5).drop 5) 9 pairs21_14 (pairs21_15)))))))))))))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds21_0 : (entries21.take 60).all (row9 par21 plane21) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds21_1 : (entries21.drop 60).all (row9 par21 plane21) = true := by decide +kernel

lemma funds21 : entries21.all (row9 par21 plane21) = true :=
  join_tests entries21 _ 60 funds21_0 (funds21_1)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved21 : Confirmed par21 plane21 entries21 :=
  ⟨by decide +kernel,pairs21,funds21⟩

def par22 : Params := ⟨98,0,5,1,5,0,3,2,0⟩
def plane22 : Ledger := ⟨0,829,0,0,26⟩

def entries22 : List Ticket :=
  [⟨8,2,0,(-6),⟨0,(-811),1257,(-801),611,0,0,0,0,0,0,38,0,74,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,3,0,(-9),⟨0,(-302),431,(-653),513,0,0,825,0,0,0,45,46,64,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,4,0,(-11),⟨0,0,(-10),(-805),0,0,0,0,0,0,0,6,90,108,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,0⟩⟩,
   ⟨8,5,0,(-13),⟨0,109,7,(-1044),0,0,0,0,0,0,0,0,44,130,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,0,(-3),⟨0,(-16),682,(-1398),0,0,0,0,0,0,0,0,22,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,(-11),⟨0,(-425),1899,(-1867),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs22 : allPairs9 par22 plane22 entries22 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds22 : entries22.all (row9 par22 plane22) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved22 : Confirmed par22 plane22 entries22 :=
  ⟨by decide +kernel,pairs22,funds22⟩

def par23 : Params := ⟨98,1,5,1,5,0,3,2,0⟩
def plane23 : Ledger := ⟨(-1676),570,3753,(-627),32⟩

def entries23 : List Ticket :=
  [⟨7,1,0,0,⟨(-9221),0,2337,(-382),0,0,0,0,0,0,838,0,0,0,0,0,0⟩,⟨(-10347),2115,0,0,0,0,0,0,0,0,0,0,0,0,0,311,0,0⟩⟩,
   ⟨7,1,1,4,⟨0,(-1416),2687,296,0,0,0,0,0,0,1822,0,0,0,0,0,0⟩,⟨0,1314,(-9241),495,0,0,0,0,0,0,0,0,0,0,0,580,0,0⟩⟩,
   ⟨7,2,0,4,⟨0,(-198),694,(-815),0,0,0,0,0,0,122,0,0,0,0,0,0⟩,⟨(-3371),952,0,0,0,0,0,0,0,0,0,0,0,0,0,237,0,0⟩⟩,
   ⟨7,2,1,9,⟨(-201),0,253,(-784),0,0,0,0,0,0,192,0,0,40,0,0,0⟩,⟨0,952,(-8024),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,3,0,3,⟨0,28,350,7,0,0,0,0,0,0,80,35,22,0,0,0,0⟩,⟨(-2193),845,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,3,1,5,⟨0,(-330),731,(-633),0,0,0,0,0,0,212,46,28,166,0,0,0⟩,⟨0,1024,(-7133),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,4,0,1,⟨0,233,178,(-1559),0,0,0,0,0,0,0,0,54,0,0,0,0⟩,⟨0,640,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,4,1,3,⟨3510,0,(-391),(-955),0,0,0,0,0,0,0,0,104,0,0,0,0⟩,⟨0,439,(-2283),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,0,(-1),⟨1423,0,401,(-2313),0,0,0,0,0,0,0,0,24,0,0,0,0⟩,⟨1358,786,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,1,7,⟨0,387,(-164),(-1751),0,0,0,0,0,0,0,0,46,0,0,0,0⟩,⟨(-2887),632,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,6,0,18,⟨0,(-196),1373,(-2758),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨5004,411,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,6,1,7,⟨0,0,916,(-3621),0,0,0,0,0,0,0,0,8,0,0,0,0⟩,⟨(-2968),411,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,0,3,⟨13731,(-2526),1549,(-898),325,0,0,0,0,0,180,0,0,0,0,0,0⟩,⟨1876,24,0,0,0,0,0,0,0,0,0,0,0,0,0,130,0,0⟩⟩,
   ⟨8,2,1,2,⟨(-6210),0,1401,(-1268),507,0,0,0,0,0,172,0,0,84,0,0,0⟩,⟨0,24,(-5483),0,0,0,278,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,3,0,0,⟨(-2533),(-69),848,(-725),752,0,0,837,0,0,68,23,0,0,0,0,0⟩,⟨2245,(-431),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,3,1,(-5),⟨(-10529),14,2568,(-2611),332,36,0,511,0,0,0,140,350,290,0,0,0⟩,⟨0,(-431),(-4141),0,0,0,1178,0,0,0,0,0,0,0,0,476,0,0⟩⟩,
   ⟨8,4,0,6,⟨(-8252),865,465,(-802),101,0,0,0,0,0,0,0,104,40,0,0,0⟩,⟨457,25,0,0,0,0,0,0,0,0,0,0,0,0,0,170,0,0⟩⟩,
   ⟨8,4,1,(-22),⟨(-2464),(-2798),5917,(-8477),0,0,0,0,0,0,0,69,686,740,0,78,0⟩,⟨0,25,(-5178),0,0,0,2902,0,0,0,0,0,0,0,0,1398,0,0⟩⟩,
   ⟨8,5,0,(-4),⟨(-3580),114,774,(-1578),0,0,0,0,0,0,0,0,60,60,11,0,0⟩,⟨(-494),842,0,0,0,0,0,0,0,0,0,0,0,0,0,134,0,0⟩⟩,
   ⟨8,5,1,2,⟨3026,(-4359),7738,(-10412),0,0,0,0,0,0,0,0,432,1392,0,0,0⟩,⟨(-7720),885,0,0,0,0,3193,0,0,0,0,0,0,0,0,1847,0,0⟩⟩,
   ⟨8,6,0,17,⟨7107,(-4200),5213,(-6862),0,0,0,0,0,0,320,0,90,1016,36,0,0⟩,⟨3860,1232,0,0,0,0,0,0,0,0,0,0,0,0,0,995,0,0⟩⟩,
   ⟨8,6,1,5,⟨(-6602),3,1272,(-4679),0,0,0,0,0,0,16,0,76,514,0,0,0⟩,⟨0,1326,(-7795),0,0,0,0,0,0,0,0,0,0,0,0,157,0,0⟩⟩,
   ⟨8,7,0,(-20),⟨6622,(-2005),2768,641,0,0,0,0,0,0,192,0,18,0,0,0,0⟩,⟨4253,953,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,1,(-1),⟨0,(-768),2003,(-1312),0,0,0,0,0,0,0,0,32,0,0,0,0⟩,⟨(-5317),953,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,2,0,2,⟨22862,(-3946),1671,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,4682,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,3,0,3,⟨(-1709),0,0,0,0,0,0,0,0,0,94,0,0,0,0,0,0⟩,⟨0,4356,0,0,0,0,0,0,0,0,0,0,0,0,0,367,0,0⟩⟩,
   ⟨9,4,0,24,⟨(-11078),1932,(-1408),0,89,0,0,0,0,0,0,0,86,0,0,8,0⟩,⟨0,3659,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,5,0,14,⟨(-8392),(-941),640,0,0,0,0,0,0,0,0,0,178,0,457,0,0⟩,⟨0,(-4513),0,0,0,0,0,0,0,0,0,0,0,0,0,914,0,0⟩⟩,
   ⟨9,6,0,(-2),⟨(-18511),2636,(-1386),0,0,0,0,0,0,0,0,0,56,496,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,7,0,25,⟨0,0,(-1811),(-8891),0,0,0,0,0,0,0,0,68,934,270,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,7,⟨737,0,80,(-11097),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,9,⟨(-43369),5491,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs23_0 : startPairs9 par23 plane23 7 entries23 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs23_1 : startPairs9 par23 plane23 5 (entries23.drop 7) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs23_2 : startPairs9 par23 plane23 7 ((entries23.drop 7).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs23_3 : allPairs9 par23 plane23 (((entries23.drop 7).drop 5).drop 7) = true := by decide +kernel

lemma pairs23 : allPairs9 par23 plane23 entries23 = true :=
  join_pairs par23 plane23 entries23 7 pairs23_0 (join_pairs par23 plane23 (entries23.drop 7) 5 pairs23_1 (join_pairs par23 plane23 ((entries23.drop 7).drop 5) 7 pairs23_2 (pairs23_3)))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds23 : entries23.all (row9 par23 plane23) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved23 : Confirmed par23 plane23 entries23 :=
  ⟨by decide +kernel,pairs23,funds23⟩

def par24 : Params := ⟨98,2,5,1,5,0,3,2,0⟩
def plane24 : Ledger := ⟨(-15739),23255,(-62769),(-29033),589⟩

def entries24 : List Ticket :=
  [⟨6,1,0,(-3),⟨0,(-25281),46806,7410,7431,0,0,0,0,0,7932,0,0,0,0,0,0⟩,⟨305361,(-13309),0,0,0,0,0,0,0,0,0,0,0,0,0,6847,0,0⟩⟩,
   ⟨6,1,1,(-7),⟨(-170723),0,32086,8189,8596,0,0,0,0,0,7672,0,0,0,0,0,0⟩,⟨366060,(-13309),(-225923),0,0,0,0,0,0,0,0,0,0,0,0,6192,0,0⟩⟩,
   ⟨6,1,2,(-8),⟨(-140800),0,17721,8871,7559,0,0,0,0,0,7590,0,0,0,0,0,0⟩,⟨0,(-13309),224452,0,0,0,0,0,0,0,0,0,0,0,0,7215,0,0⟩⟩,
   ⟨6,2,0,(-9),⟨0,(-4765),10674,(-5345),0,0,0,0,0,0,0,787,0,0,0,0,0⟩,⟨214354,4740,0,2601,0,0,0,0,0,0,0,0,0,0,0,4592,0,0⟩⟩,
   ⟨6,2,1,(-9),⟨(-17687),0,(-3449),1511,2135,0,0,0,0,0,2130,0,0,0,0,0,0⟩,⟨292577,4740,(-210141),8911,0,0,0,0,0,0,0,0,0,0,0,4364,0,0⟩⟩,
   ⟨6,2,2,(-9),⟨0,0,(-14514),2557,10165,0,0,17106,0,0,2652,0,0,0,0,0,0⟩,⟨0,4740,161624,7343,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,3,0,(-10),⟨0,2792,342,(-3511),0,0,0,0,0,0,0,1065,476,0,0,0,0⟩,⟨134484,20864,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,3,1,(-4),⟨0,6278,(-13762),(-1700),0,0,0,0,0,0,0,946,1284,0,0,0,0⟩,⟨214742,20912,(-214300),0,0,0,0,0,0,0,0,0,0,0,0,562,0,0⟩⟩,
   ⟨6,3,2,(-6),⟨82751,0,(-28801),(-4334),0,0,0,0,0,0,0,723,2134,0,0,0,0⟩,⟨0,20864,90915,0,0,0,0,0,0,0,0,0,0,0,0,1311,0,0⟩⟩,
   ⟨6,4,0,(-7),⟨0,0,10057,(-17126),0,0,0,0,0,0,0,0,2280,0,0,0,0⟩,⟨75175,35066,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,4,1,(-2),⟨0,4864,(-6704),(-17253),0,0,0,0,0,0,0,0,2322,0,0,0,0⟩,⟨155715,35066,(-211902),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,4,2,(-4),⟨52788,0,(-16966),(-5778),0,0,0,0,0,0,0,442,1400,0,0,0,0⟩,⟨0,35066,17236,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,5,0,(-8),⟨(-123789),0,36115,(-39236),0,0,0,0,0,0,2246,0,1894,5524,0,0,0⟩,⟨0,49267,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨6,5,1,(-9),⟨0,(-12103),24871,(-17548),0,0,0,0,0,0,3950,0,1572,3354,0,0,0⟩,⟨99067,49267,(-226973),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,1,0,(-7),⟨53531,(-44638),67307,5607,0,0,0,0,0,0,13506,0,0,0,0,0,256⟩,⟨336079,(-18955),0,0,0,0,0,0,0,0,0,0,0,0,0,21222,0,0⟩⟩,
   ⟨7,1,1,(-11),⟨0,(-34224),53106,5013,0,0,0,0,0,0,13952,0,0,0,0,0,108⟩,⟨410228,(-18955),(-213960),0,0,0,0,0,0,0,0,0,0,0,0,22160,0,0⟩⟩,
   ⟨7,1,2,(-5),⟨(-8546),(-29892),38904,8087,0,0,0,0,0,0,14276,0,0,0,0,0,0⟩,⟨0,(-18955),276575,3505,0,0,0,0,0,0,0,0,0,0,0,23017,0,0⟩⟩,
   ⟨7,2,0,(-9),⟨(-4832),(-7121),13223,(-5565),238,0,0,0,0,0,0,24,0,0,0,0,0⟩,⟨234419,(-907),0,4129,0,0,0,0,0,0,0,0,0,0,0,5908,0,0⟩⟩,
   ⟨7,2,1,(-4),⟨(-23947),(-1029),(-1125),(-5418),213,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨312790,(-907),(-220701),4276,0,0,0,0,0,0,0,0,0,0,0,6517,0,0⟩⟩,
   ⟨7,2,2,(-7),⟨(-30887),3487,(-15326),(-5418),5321,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,(-907),170295,4276,0,0,0,0,0,0,0,0,0,0,0,3753,0,2043⟩⟩,
   ⟨7,3,0,(-4),⟨10195,(-1421),2658,(-10649),1939,0,0,0,0,0,0,838,954,0,0,0,0⟩,⟨150142,16500,0,0,0,0,0,0,0,0,0,0,0,0,0,2922,0,0⟩⟩,
   ⟨7,3,1,(-2),⟨(-6888),3004,(-9125),(-9454),2750,0,0,0,0,0,722,783,484,0,0,0,0⟩,⟨229379,16500,(-220897),0,0,0,0,0,0,0,0,0,0,0,0,3828,0,0⟩⟩,
   ⟨7,3,2,(-9),⟨(-7488),6728,(-23326),(-4895),470,0,0,0,0,0,722,783,484,0,0,0,0⟩,⟨0,16500,84614,0,0,0,0,0,0,0,0,0,0,0,0,4469,0,0⟩⟩,
   ⟨7,4,0,(-5),⟨0,4938,(-2867),(-18277),0,0,0,0,0,0,0,0,1954,0,0,0,0⟩,⟨79344,31342,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,4,1,(-9),⟨(-8),9105,(-18234),(-16586),0,0,0,0,0,0,0,0,1998,0,0,0,0⟩,⟨160593,31342,(-213656),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,4,2,(-6),⟨1683,12448,(-32466),(-10008),0,0,0,0,0,0,0,179,1712,0,0,0,0⟩,⟨0,31342,22332,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,0,(-5),⟨25992,(-11544),20189,(-36641),0,0,0,0,0,0,1106,0,1638,4856,0,0,0⟩,⟨23654,45544,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,1,0,⟨40445,(-6846),495,(-39143),0,0,0,0,0,0,58,0,1742,5058,0,0,0⟩,⟨105400,45544,(-225137),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,2,(-6),⟨29171,0,(-16188),(-37838),0,0,0,0,0,0,0,0,1688,4348,0,0,0⟩,⟨(-38674),45544,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,6,0,15,⟨88932,(-43567),61996,(-14378),0,0,0,0,0,0,8388,0,732,9082,0,0,0⟩,⟨(-29755),59745,0,3715,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,6,1,(-14),⟨90614,(-34241),37393,(-43066),0,0,0,0,0,0,6314,0,1032,10188,0,0,0⟩,⟨48114,59745,(-250188),922,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,0,(-11),⟨13021,(-20825),30897,(-11587),14214,0,0,7901,0,0,0,919,0,1894,0,0,0⟩,⟨258746,(-6554),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,1,(-10),⟨12421,(-17102),16696,(-11587),5900,2224,0,0,0,0,0,570,0,1894,0,0,0⟩,⟨339929,(-6554),(-225968),0,0,0,0,0,0,0,0,0,0,0,0,6184,0,0⟩⟩,
   ⟨8,2,2,(-9),⟨12733,(-13628),2695,(-11507),3289,0,0,0,0,0,0,1031,0,1934,0,0,0⟩,⟨0,(-6554),195528,0,0,0,0,0,0,0,0,0,0,0,0,8539,0,0⟩⟩,
   ⟨8,3,0,(-4),⟨(-10959),333,1646,(-10458),2339,1101,0,0,0,0,292,259,1056,0,0,0,0⟩,⟨161635,11494,0,0,0,0,0,0,0,0,0,0,0,0,0,3052,0,0⟩⟩,
   ⟨8,3,1,(-9),⟨(-14508),4642,(-12766),(-11349),2175,1238,0,0,0,0,0,326,1156,0,0,0,0⟩,⟨241960,11494,(-222578),0,0,0,499,0,0,0,0,0,0,0,0,3732,0,0⟩⟩,
   ⟨8,3,2,(-24),⟨(-9683),7054,(-26237),(-12494),2489,1464,0,238,0,0,0,331,1146,0,0,46,0⟩,⟨0,11494,100163,0,0,0,742,0,0,0,0,0,0,0,0,4560,0,0⟩⟩,
   ⟨8,4,0,(-5),⟨(-24436),9028,(-8406),(-13290),0,0,0,0,0,0,0,0,1768,0,0,0,0⟩,⟨84506,27619,0,0,0,0,0,0,0,0,0,0,0,0,0,976,0,0⟩⟩,
   ⟨8,4,1,(-4),⟨(-25036),12751,(-22607),(-13290),0,0,0,0,0,0,0,0,1768,0,0,0,0⟩,⟨165206,27619,(-223196),0,0,0,0,0,0,0,0,0,0,0,0,1617,0,0⟩⟩,
   ⟨8,4,2,(-8),⟨(-25636),16475,(-36809),(-13290),0,0,0,0,0,0,0,0,1768,0,0,0,0⟩,⟨0,27619,22711,0,0,0,0,0,0,0,0,0,0,0,0,2259,0,0⟩⟩,
   ⟨8,5,0,(-3),⟨(-29654),4143,3566,(-30748),0,0,0,0,0,0,0,0,1246,2570,0,0,0⟩,⟨23658,41820,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,1,(-1),⟨(-30255),7866,(-10635),(-30748),0,0,0,0,0,0,0,0,1246,2570,0,0,0⟩,⟨104359,41820,(-223196),0,0,0,0,0,0,0,0,0,0,0,0,641,0,0⟩⟩,
   ⟨8,5,2,(-4),⟨(-30855),11590,(-24837),(-30748),0,0,0,0,0,0,0,0,1246,2570,0,0,0⟩,⟨(-38136),41820,0,0,0,0,0,0,0,0,0,0,0,0,0,1282,0,0⟩⟩,
   ⟨8,6,0,(-10),⟨224563,(-131200),167470,(-115302),0,0,0,0,0,0,18854,0,1152,29504,335,0,0⟩,⟨(-9105),56022,0,0,0,0,0,0,0,0,0,0,0,0,0,27051,0,0⟩⟩,
   ⟨8,6,1,(-1),⟨48362,(-43068),56018,(-74497),0,0,0,0,0,0,7860,0,996,15412,0,0,0⟩,⟨51695,56022,(-277931),0,0,0,0,0,0,0,0,0,0,0,0,8455,0,0⟩⟩,
   ⟨8,6,2,(-6),⟨(-25031),6187,(-16907),(-75472),0,0,0,0,0,0,208,0,1038,8590,0,0,0⟩,⟨(-148478),56022,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,(-6),⟨63684,(-58807),82979,5418,0,0,0,0,0,0,14334,0,66,14496,0,0,0⟩,⟨(-86500),70223,0,15048,0,0,0,0,0,0,0,0,0,0,0,1153,0,0⟩⟩,
   ⟨8,7,1,12,⟨32057,(-45000),60462,4198,0,0,0,0,0,0,13218,0,34,13402,0,0,0⟩,⟨(-8937),70223,(-249514),13445,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,2,0,2,⟨(-185336),(-42083),79522,236487,16515,0,0,0,0,0,9578,0,0,1560,0,0,0⟩,⟨439124,(-92901),0,0,0,14966,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,3,0,(-7),⟨(-265052),(-11411),39674,215146,0,0,0,0,0,0,3420,0,0,1776,0,0,0⟩,⟨427635,(-74853),0,0,0,0,0,0,0,0,0,0,0,0,0,5118,0,0⟩⟩,
   ⟨9,4,0,(-24),⟨(-300746),15045,(-5019),205483,0,0,0,0,0,0,292,0,1440,0,0,258,0⟩,⟨419026,(-57446),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,5,0,(-16),⟨(-276709),0,555,154529,0,479,0,0,0,0,0,0,1678,2276,2102,0,0⟩,⟨434829,(-42594),0,0,0,0,0,0,0,0,0,0,0,0,0,4646,0,0⟩⟩,
   ⟨9,6,0,(-15),⟨0,(-31888),(-21279),0,0,0,0,0,0,0,142,0,914,7066,5419,2862,0⟩,⟨493493,(-28061),0,0,0,0,0,0,0,0,0,0,0,0,0,5538,0,0⟩⟩,
   ⟨9,7,0,(-4),⟨(-157620),(-25292),(-8904),167728,0,0,0,0,0,0,7974,0,0,12650,4093,0,0⟩,⟨501698,(-14201),0,0,0,22356,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,(-9),⟨(-217911),(-29894),45147,183656,0,0,0,0,0,0,11576,0,0,6782,0,0,0⟩,⟨515715,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,(-4),⟨(-465933),29403,0,0,0,0,0,0,0,0,2112,0,0,0,0,0,0⟩,⟨512461,15872,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs24_0 : startPairs9 par24 plane24 6 entries24 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs24_1 : startPairs9 par24 plane24 4 (entries24.drop 6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs24_2 : startPairs9 par24 plane24 4 ((entries24.drop 6).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs24_3 : startPairs9 par24 plane24 4 (((entries24.drop 6).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs24_4 : startPairs9 par24 plane24 3 ((((entries24.drop 6).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs24_5 : startPairs9 par24 plane24 3 (((((entries24.drop 6).drop 4).drop 4).drop 4).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs24_6 : startPairs9 par24 plane24 3 ((((((entries24.drop 6).drop 4).drop 4).drop 4).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs24_7 : startPairs9 par24 plane24 3 (((((((entries24.drop 6).drop 4).drop 4).drop 4).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs24_8 : startPairs9 par24 plane24 5 ((((((((entries24.drop 6).drop 4).drop 4).drop 4).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs24_9 : startPairs9 par24 plane24 5 (((((((((entries24.drop 6).drop 4).drop 4).drop 4).drop 3).drop 3).drop 3).drop 3).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs24_10 : startPairs9 par24 plane24 9 ((((((((((entries24.drop 6).drop 4).drop 4).drop 4).drop 3).drop 3).drop 3).drop 3).drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs24_11 : allPairs9 par24 plane24 (((((((((((entries24.drop 6).drop 4).drop 4).drop 4).drop 3).drop 3).drop 3).drop 3).drop 5).drop 5).drop 9) = true := by decide +kernel

lemma pairs24 : allPairs9 par24 plane24 entries24 = true :=
  join_pairs par24 plane24 entries24 6 pairs24_0 (join_pairs par24 plane24 (entries24.drop 6) 4 pairs24_1 (join_pairs par24 plane24 ((entries24.drop 6).drop 4) 4 pairs24_2 (join_pairs par24 plane24 (((entries24.drop 6).drop 4).drop 4) 4 pairs24_3 (join_pairs par24 plane24 ((((entries24.drop 6).drop 4).drop 4).drop 4) 3 pairs24_4 (join_pairs par24 plane24 (((((entries24.drop 6).drop 4).drop 4).drop 4).drop 3) 3 pairs24_5 (join_pairs par24 plane24 ((((((entries24.drop 6).drop 4).drop 4).drop 4).drop 3).drop 3) 3 pairs24_6 (join_pairs par24 plane24 (((((((entries24.drop 6).drop 4).drop 4).drop 4).drop 3).drop 3).drop 3) 3 pairs24_7 (join_pairs par24 plane24 ((((((((entries24.drop 6).drop 4).drop 4).drop 4).drop 3).drop 3).drop 3).drop 3) 5 pairs24_8 (join_pairs par24 plane24 (((((((((entries24.drop 6).drop 4).drop 4).drop 4).drop 3).drop 3).drop 3).drop 3).drop 5) 5 pairs24_9 (join_pairs par24 plane24 ((((((((((entries24.drop 6).drop 4).drop 4).drop 4).drop 3).drop 3).drop 3).drop 3).drop 5).drop 5) 9 pairs24_10 (pairs24_11)))))))))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds24 : entries24.all (row9 par24 plane24) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved24 : Confirmed par24 plane24 entries24 :=
  ⟨by decide +kernel,pairs24,funds24⟩

def par25 : Params := ⟨99,1,5,1,4,0,3,2,0⟩
def plane25 : Ledger := ⟨0,501,(-3360),889,13⟩

def entries25 : List Ticket :=
  [⟨8,2,0,(-1),⟨(-3962),0,769,(-128),201,0,0,0,0,0,0,0,0,18,0,0,20⟩,⟨7945,(-1624),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,1,(-1),⟨0,(-227),569,(-736),308,0,0,0,0,0,0,78,0,56,0,0,0⟩,⟨0,(-1624),5790,0,0,0,329,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,3,0,(-2),⟨0,(-158),269,(-257),387,0,0,514,0,0,54,3,0,0,0,0,0⟩,⟨6651,(-1491),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,3,1,(-9),⟨(-2416),0,822,(-1220),297,0,0,522,0,0,0,66,176,132,0,0,0⟩,⟨0,(-1491),3846,0,0,0,601,0,0,0,0,0,0,0,0,156,0,0⟩⟩,
   ⟨8,4,0,(-6),⟨616,0,(-101),(-279),0,0,0,0,0,0,0,0,44,20,0,0,0⟩,⟨4643,(-1144),0,0,0,0,0,0,0,0,0,0,0,0,0,71,0,0⟩⟩,
   ⟨8,4,1,(-6),⟨(-6544),0,1922,(-2693),0,0,0,0,0,0,0,40,248,330,0,0,0⟩,⟨0,(-1144),1190,0,0,0,1108,0,0,0,0,0,0,0,0,494,0,0⟩⟩,
   ⟨8,5,0,(-16),⟨461,0,16,(-669),0,0,0,0,0,0,0,0,26,34,0,4,0⟩,⟨2148,(-536),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,1,(-5),⟨0,(-627),1625,(-3407),0,0,0,0,0,0,0,0,134,380,5,0,0⟩,⟨(-1023),(-523),0,0,0,0,983,0,0,0,0,0,0,0,0,422,0,0⟩⟩,
   ⟨8,6,0,3,⟨(-1635),0,361,(-2838),0,0,0,0,0,0,0,0,22,208,22,0,0⟩,⟨0,(-10),0,0,0,0,0,0,0,0,0,0,0,0,0,18,0,0⟩⟩,
   ⟨8,6,1,8,⟨0,120,4,(-2584),0,0,0,0,0,0,0,0,30,254,0,0,0⟩,⟨(-2630),(-126),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,(-23),⟨0,(-274),1025,(-845),0,0,0,0,0,0,0,0,8,0,0,0,0⟩,⟨2026,(-399),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,1,(-28),⟨0,0,783,(-1196),0,0,0,0,0,0,0,0,6,0,0,0,0⟩,⟨(-2223),(-399),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,2,0,(-8),⟨0,(-1283),1812,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,273,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,3,0,(-11),⟨0,(-693),984,0,0,0,0,0,0,0,28,4,8,0,0,0,0⟩,⟨0,375,0,0,0,0,0,0,0,0,0,0,0,0,0,165,0,27⟩⟩,
   ⟨9,4,0,19,⟨0,0,0,0,0,0,0,0,0,0,0,0,56,0,0,10,0⟩,⟨0,0,0,0,109,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,5,0,11,⟨0,(-75),(-122),0,0,0,0,0,0,0,0,0,48,6,97,2,0⟩,⟨0,(-1137),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,6,0,(-14),⟨0,441,(-469),(-1969),0,0,0,0,0,0,0,0,28,308,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,7,0,(-26),⟨0,226,0,(-4260),0,0,0,0,0,0,0,0,36,572,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,6778,⟨0,0,0,(-8403),0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,4702,⟨0,0,830,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs25_0 : startPairs9 par25 plane25 7 entries25 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs25_1 : allPairs9 par25 plane25 (entries25.drop 7) = true := by decide +kernel

lemma pairs25 : allPairs9 par25 plane25 entries25 = true :=
  join_pairs par25 plane25 entries25 7 pairs25_0 (pairs25_1)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds25 : entries25.all (row9 par25 plane25) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved25 : Confirmed par25 plane25 entries25 :=
  ⟨by decide +kernel,pairs25,funds25⟩

def par26 : Params := ⟨99,2,5,1,4,0,3,2,0⟩
def plane26 : Ledger := ⟨(-22886),34465,(-7004),(-17463),403⟩

def entries26 : List Ticket :=
  [⟨7,1,0,4,⟨(-252945),0,41848,15092,0,0,0,0,0,0,17124,0,0,0,0,0,918⟩,⟨303030,(-26148),0,0,0,0,0,0,0,0,0,0,0,0,0,19785,0,0⟩⟩,
   ⟨7,1,1,7,⟨(-215469),0,32288,9518,0,0,0,0,0,0,19876,0,0,0,0,0,0⟩,⟨319844,(-26148),(-201243),0,0,0,1903,0,0,0,0,0,0,0,0,21620,0,0⟩⟩,
   ⟨7,1,2,3,⟨(-183566),0,22729,9518,32431,0,0,0,0,0,19876,0,0,0,0,0,0⟩,⟨0,(-26148),123687,0,0,0,1903,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,2,0,5,⟨12110,0,(-10472),(-6887),162,0,0,0,0,0,0,492,0,0,0,0,0⟩,⟨254454,(-16588),0,0,0,0,0,0,0,0,0,0,0,0,0,5896,0,0⟩⟩,
   ⟨7,2,1,6,⟨44012,0,(-20032),(-7721),580,0,0,0,0,0,0,492,0,0,0,0,0⟩,⟨270350,(-16588),(-209966),0,0,0,0,0,0,0,0,0,0,0,0,5896,0,0⟩⟩,
   ⟨7,2,2,8,⟨0,9958,(-30842),(-6520),396,0,0,0,0,0,0,283,0,0,0,0,0⟩,⟨0,(-16588),66832,1250,0,0,0,0,0,0,0,0,0,0,0,5618,0,0⟩⟩,
   ⟨7,3,0,9,⟨46478,0,(-12575),(-3564),0,0,0,0,0,0,1060,570,434,810,0,0,0⟩,⟨180261,(-7029),0,0,0,0,0,0,0,0,0,0,0,0,0,4221,0,0⟩⟩,
   ⟨7,3,1,9,⟨78381,0,(-22135),(-3564),0,0,0,0,0,0,1060,570,434,810,0,0,0⟩,⟨196157,(-7029),(-212053),0,0,0,0,0,0,0,0,0,0,0,0,4221,0,0⟩⟩,
   ⟨7,3,2,10,⟨110283,0,(-31695),(-3564),0,0,0,0,0,0,1060,570,434,810,0,0,0⟩,⟨0,(-7029),0,0,0,0,0,0,0,0,0,0,0,0,0,4221,0,0⟩⟩,
   ⟨7,4,0,5,⟨0,17414,(-25110),(-7034),0,0,0,0,0,0,0,0,1172,0,0,0,0⟩,⟨102523,2531,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0⟩⟩,
   ⟨7,4,1,5,⟨0,21493,(-34789),(-7475),0,0,0,0,0,0,0,0,1152,0,0,0,0⟩,⟨114430,2531,(-213961),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,4,2,6,⟨203258,0,(-44143),(-7297),0,0,0,0,0,0,0,0,1132,0,0,0,0⟩,⟨0,2531,(-62761),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,0,15,⟨128941,0,(-15910),(-17556),0,0,0,0,0,0,0,0,946,892,0,0,0⟩,⟨52455,12091,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,1,15,⟨161391,0,(-25504),(-17180),0,0,0,0,0,0,0,0,940,824,0,0,0⟩,⟨68505,12091,(-213137),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,5,2,1,⟨0,24250,(-35107),0,0,0,0,0,0,0,0,0,934,736,0,0,0⟩,⟨(-169638),12091,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,6,0,6,⟨51053,0,3236,(-27839),0,0,0,0,0,0,2896,0,600,5374,0,0,0⟩,⟨(-27570),21650,0,2213,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨7,6,1,6,⟨0,11954,(-7772),(-37076),0,0,0,0,0,0,2172,0,736,5328,0,0,0⟩,⟨(-22767),21650,(-225409),175,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,2,0,12,⟨(-155282),14347,(-5117),(-8568),8001,1868,0,1619,0,0,0,0,0,454,0,0,0⟩,⟨253075,(-12783),0,0,0,0,0,0,0,0,0,0,0,0,0,1239,0,0⟩⟩,
   ⟨8,2,1,(-2),⟨(-82139),9285,(-14814),(-8540),4648,0,0,0,0,0,0,280,0,428,0,0,0⟩,⟨275096,(-12783),(-214519),0,0,0,0,0,0,0,0,0,0,0,0,3465,0,0⟩⟩,
   ⟨8,2,2,7,⟨0,3625,(-25293),(-6321),5729,0,0,0,0,0,0,0,0,244,0,0,0⟩,⟨0,(-12783),81211,0,0,0,0,0,0,0,0,0,0,0,0,2005,0,0⟩⟩,
   ⟨8,3,0,6,⟨(-108575),21204,(-21165),(-8359),2576,707,0,1621,0,0,0,183,932,0,0,0,0⟩,⟨175938,(-3223),0,0,0,0,0,0,0,0,0,0,0,0,0,1888,0,0⟩⟩,
   ⟨8,3,1,6,⟨(-44456),16853,(-30043),(-8495),2917,707,0,2030,0,0,0,252,796,0,0,0,0⟩,⟨196048,(-3223),(-212258),0,0,0,273,0,0,0,0,0,0,0,0,1888,0,0⟩⟩,
   ⟨8,3,2,6,⟨14821,13627,(-39943),(-8700),2440,877,0,1008,0,0,0,183,932,0,0,0,0⟩,⟨0,(-3223),3185,0,0,0,341,0,0,0,0,0,0,0,0,2093,0,0⟩⟩,
   ⟨8,4,0,11,⟨(-78090),23639,(-25882),(-9518),0,0,0,0,0,0,0,0,1278,342,0,0,0⟩,⟨103980,6336,0,0,0,0,0,0,0,0,0,0,0,0,0,1343,0,0⟩⟩,
   ⟨8,4,1,13,⟨(-15744),19833,(-35441),(-9518),0,0,0,0,0,0,0,0,1278,342,0,0,0⟩,⟨123681,6336,(-212053),0,0,0,0,0,0,0,0,0,0,0,0,1343,0,0⟩⟩,
   ⟨8,4,2,10,⟨46602,16028,(-45001),(-9518),0,0,0,0,0,0,0,0,1278,342,0,0,0⟩,⟨0,6336,(-68671),0,0,0,0,0,0,0,0,0,0,0,0,1343,0,0⟩⟩,
   ⟨8,5,0,0,⟨(-62346),22605,(-20594),(-19304),0,0,0,0,0,0,0,0,776,1392,0,0,0⟩,⟨37550,15896,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,1,(-3),⟨0,18800,(-30154),(-19304),0,0,0,0,0,0,0,0,776,1392,0,0,0⟩,⟨57251,15896,(-212053),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,5,2,(-2),⟨62346,14994,(-39713),(-19304),0,0,0,0,0,0,0,0,776,1392,0,0,0⟩,⟨(-135101),15896,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,6,0,5,⟨181632,(-150935),197980,(-81722),0,0,0,0,0,0,28084,0,0,34180,1577,0,0⟩,⟨0,25456,0,14007,0,0,0,0,0,0,0,0,0,0,0,40344,0,0⟩⟩,
   ⟨8,6,1,(-20),⟨27758,0,(-2111),(-72062),0,0,0,0,0,0,2210,0,742,9124,106,0,0⟩,⟨(-8032),25456,(-253929),0,0,0,0,0,0,0,0,0,0,0,0,4973,0,0⟩⟩,
   ⟨8,6,2,17,⟨72669,14007,(-34998),(-55361),0,0,0,0,0,0,0,0,630,4700,0,0,0⟩,⟨(-230221),25456,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,0,28,⟨(-21868),(-1875),15003,6520,0,0,0,0,0,0,7012,0,56,7122,0,0,0⟩,⟨(-91843),35015,0,12691,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨8,7,1,16,⟨38563,(-3831),3196,(-1674),0,0,0,0,0,0,6188,0,182,7106,0,0,0⟩,⟨(-71816),35015,(-223735),11428,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,2,0,2,⟨(-324464),(-9771),48428,209587,0,0,0,0,0,0,2794,1817,0,60,0,0,0⟩,⟨300840,(-28679),0,0,0,3254,0,0,0,0,0,0,0,0,0,6836,0,0⟩⟩,
   ⟨9,3,0,3,⟨(-257065),(-7774),33000,205536,1514,0,0,0,0,0,2518,75,0,1266,0,0,0⟩,⟨246843,(-19119),0,0,0,0,0,0,0,0,0,0,0,0,0,4288,0,0⟩⟩,
   ⟨9,4,0,17,⟨(-150039),0,0,200627,36,0,0,0,0,0,0,0,1022,0,0,106,0⟩,⟨193567,(-9560),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,5,0,2,⟨(-25603),(-21043),5320,158051,0,0,0,0,0,0,0,0,1212,864,1806,0,0⟩,⟨148010,0,0,0,750,0,0,0,0,0,0,0,0,0,0,3571,0,0⟩⟩,
   ⟨9,6,0,4,⟨72375,(-20800),(-10010),125947,0,0,0,0,0,0,0,0,586,4984,995,1308,0⟩,⟨106725,9560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,7,0,16,⟨433613,(-62736),(-24170),8316,0,0,0,0,0,0,0,0,424,13402,4268,0,0⟩,⟨98799,19119,0,0,0,4332,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,8,0,5,⟨0,(-3519),2117,43153,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,28560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨9,9,0,9,⟨70808,(-9199),0,0,0,0,0,0,0,0,596,0,0,0,0,0,0⟩,⟨(-45151),38239,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs26_0 : startPairs9 par26 plane26 6 entries26 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs26_1 : startPairs9 par26 plane26 4 (entries26.drop 6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs26_2 : startPairs9 par26 plane26 4 ((entries26.drop 6).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs26_3 : startPairs9 par26 plane26 4 (((entries26.drop 6).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs26_4 : startPairs9 par26 plane26 5 ((((entries26.drop 6).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs26_5 : startPairs9 par26 plane26 5 (((((entries26.drop 6).drop 4).drop 4).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs26_6 : allPairs9 par26 plane26 ((((((entries26.drop 6).drop 4).drop 4).drop 4).drop 5).drop 5) = true := by decide +kernel

lemma pairs26 : allPairs9 par26 plane26 entries26 = true :=
  join_pairs par26 plane26 entries26 6 pairs26_0 (join_pairs par26 plane26 (entries26.drop 6) 4 pairs26_1 (join_pairs par26 plane26 ((entries26.drop 6).drop 4) 4 pairs26_2 (join_pairs par26 plane26 (((entries26.drop 6).drop 4).drop 4) 4 pairs26_3 (join_pairs par26 plane26 ((((entries26.drop 6).drop 4).drop 4).drop 4) 5 pairs26_4 (join_pairs par26 plane26 (((((entries26.drop 6).drop 4).drop 4).drop 4).drop 5) 5 pairs26_5 (pairs26_6))))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds26 : entries26.all (row9 par26 plane26) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma approved26 : Confirmed par26 plane26 entries26 :=
  ⟨by decide +kernel,pairs26,funds26⟩

lemma all_certificates (b : Frame) : Handles b :=
  ⟨contradiction9 b par0 plane0 entries0 approved0,
   contradiction9 b par1 plane1 entries1 approved1,
   contradiction9 b par2 plane2 entries2 approved2,
   contradiction9 b par3 plane3 entries3 approved3,
   contradiction9 b par4 plane4 entries4 approved4,
   contradiction9 b par5 plane5 entries5 approved5,
   contradiction9 b par6 plane6 entries6 approved6,
   contradiction9 b par7 plane7 entries7 approved7,
   contradiction9 b par8 plane8 entries8 approved8,
   contradiction9 b par9 plane9 entries9 approved9,
   contradiction9 b par10 plane10 entries10 approved10,
   contradiction9 b par11 plane11 entries11 approved11,
   contradiction9 b par12 plane12 entries12 approved12,
   contradiction9 b par13 plane13 entries13 approved13,
   contradiction9 b par14 plane14 entries14 approved14,
   contradiction9 b par15 plane15 entries15 approved15,
   contradiction9 b par16 plane16 entries16 approved16,
   contradiction9 b par17 plane17 entries17 approved17,
   contradiction9 b par18 plane18 entries18 approved18,
   contradiction9 b par19 plane19 entries19 approved19,
   contradiction9 b par20 plane20 entries20 approved20,
   contradiction9 b par21 plane21 entries21 approved21,
   contradiction9 b par22 plane22 entries22 approved22,
   contradiction9 b par23 plane23 entries23 approved23,
   contradiction9 b par24 plane24 entries24 approved24,
   contradiction9 b par25 plane25 entries25 approved25,
   contradiction9 b par26 plane26 entries26 approved26⟩

end Rows

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro G _ tf sat lo hi deg _ bad ind cap
  dsimp only
  intro _ small v hv best _
  obtain ⟨b,h⟩ := Rows.reduce_few G tf sat lo hi deg bad ind cap small v hv best
  exact Rows.handle_all b h (Rows.all_certificates b)
