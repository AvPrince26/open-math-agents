import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378348
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378724

/- Start with the neighborhood of a vertex of degree eight or nine.
   For each tentative value of its weight, bound the total gains of
   moves on other subsets. The gain estimates are proved by peeling a
   vertex of largest gain. At slack six we also count how much degree
   deficit is seen by columns of degree nine. In all thirteen tables
   the integer tests for every allowable pair are checked by the kernel. -/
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

structure Plane where
  d : ℤ
  s : ℤ
  c : ℕ
  z : ℕ
  r : ℕ

def subsidy (a m g G d s : ℕ) (u : Plane) : ℤ :=
  let n : ℤ := 24 - (a:ℤ)
  let w := m-(26+g)
  u.d * (n*d - (2*(m:ℤ)-w-a)) + u.s * (n*s - ((w:ℤ)-a)) +
    (u.c:ℤ)*(n*countHits 2 (minor d s) G-2) + (u.z:ℤ)*lower u.r a w

def deduct (a i : ℕ) (u : Plane) : ℤ := (24-(a:ℤ))*u.z*i

abbrev Frame.total (b : Frame) (G : ℕ) (u : Plane) (x) :=
  subsidy b.a b.m b.g G (b.d x) (b.s x) u
abbrev Frame.charge (b : Frame) (u : Plane) (x y) :=
  deduct b.a (b.over x y) u

set_option maxHeartbeats 650000 in
lemma balance (b : Frame) (G : ℕ) (gg : b.g ≤ G) (u : Plane) (hr : u.r ≤ 9) :
    (∑ x ∈ b.C, b.total G u x) ≤ ∑ x ∈ b.C, ∑ y ∈ b.C.erase x, b.charge u x y := by
  have nc : (b.C.card:ℤ) = 24-(b.a:ℤ) := by
    have := b.nc
    have := b.side
    omega
  have pos : 0 ≤ 24-(b.a:ℤ) := by rw [← nc]; exact Int.natCast_nonneg _
  have small : (∑ x ∈ b.C, (countHits 2 (b.p x) G:ℤ)) ≤ 2 := by
    rw [← Nat.cast_sum]
    exact Int.ofNat_le.mpr (high_rows b b.C (Subset.refl _) b.p G 2 (by decide)
      (fun I ic => (low_budget b I ic).trans (Nat.add_le_add_right gg _)))
  have rows := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small pos)
    (Int.natCast_nonneg u.c)
  have pay := mul_le_mul_of_nonneg_left (moments b u.r hr)
    (mul_nonneg pos (Int.natCast_nonneg u.z))
  obtain ⟨ds,ss⟩ := total_degrees b
  simp only [Frame.total,Frame.charge,subsidy,deduct,q_identity,show b.m-b.q = b.w from rfl,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,nsmul_eq_mul,nc,ds,ss]
  dsimp only [Frame.p] at rows
  linarith only [rows,pay]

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

/- The surplus at each row must dominate its charges. A nonnegative
   symmetric charge for every pair forces a strictly positive correction.
   In the first five tables there is no correction. -/
lemma sum_forces (b : Frame) (G : ℕ) (gg : b.g ≤ G) (u : Plane) (hr : u.r ≤ 9)
    (val aff : Fin 25 → ℤ) (cost adj : Fin 25 → Fin 25 → ℤ)
    (row : ∀ x ∈ b.C, (∑ y ∈ b.C.erase x, cost x y) + ((23-(b.a:ℤ))*val x)
      < b.total G u x + aff x)
    (pair : ∀ x ∈ b.C, ∀ y ∈ b.C, x ≠ y →
      0 ≤ (cost x y + val x - b.charge u x y + adj x y) +
          (cost y x + val y - b.charge u y x + adj y x)) :
    0 < (∑ x ∈ b.C, aff x) + ∑ x ∈ b.C, ∑ y ∈ b.C.erase x, adj x y := by
  have lo : 0 < b.C.card := by have := num_rows b; omega
  have sr := sum_lt_sum_of_nonempty (card_pos.mp lo) row
  have sp := sum_pairs b.C
    (fun x y => cost x y + val x - b.charge u x y + adj x y) pair
  have valSum : (∑ x ∈ b.C, ((b.C.erase x).card:ℤ) * val x) =
      ∑ x ∈ b.C, (23-(b.a:ℤ))*val x := by
    refine sum_congr rfl fun x hx => ?_
    rw [(deleted b x hx).1]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,valSum] at sp sr
  have hi := balance b G gg u hr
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

def pay4 : ℕ → ℕ
  | 0 => 0
  | 1 => 5
  | 2 => 13
  | 3 => 25
  | 4 => 39
  | _ => 0

set_option maxHeartbeats 6000000 in
lemma pay4_valid : PriceOK 4 pay4 65 := by
  refine ⟨by decide,rfl,by decide,?_,?_⟩
  · intro e; contradiction
  · intro P i j k l u v w lo hi minP nb no3 no4 U V W r
    rcases show P = 2 ∨ P = 3 ∨ P = 4 by omega with rfl | rfl | rfl <;>
      simp [Shallow,smallCard,pay4] at no3 no4 W r ⊢ <;> omega

def pay5 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | 4 => 8
  | 5 => 11
  | _ => 0

set_option maxHeartbeats 6000000 in
lemma pay5_valid : PriceOK 5 pay5 16 := by
  refine ⟨by decide,rfl,by decide,?_,?_⟩
  · intro e; contradiction
  · intro P i j k l u v w lo hi minP nb no3 no4 U V W r
    rcases show P = 2 ∨ P = 3 ∨ P = 4 ∨ P = 5 by omega with rfl | rfl | rfl | rfl <;>
      simp [Shallow,smallCard,pay5] at no3 no4 W r ⊢ <;> omega

def pay6 : ℕ → ℕ
  | 0 => 0
  | 1 => 9
  | 2 => 21
  | 3 => 43
  | 4 => 75
  | 5 => 106
  | 6 => 129
  | _ => 0

set_option maxHeartbeats 6000000 in
lemma pay6_valid : PriceOK 6 pay6 192 := by
  refine ⟨by decide,rfl,by decide,?_,?_⟩
  · rintro _ u v h
    simp only [TwoCase,pay6] at *
    omega
  · intro P i j k l u v w lo hi minP nb no3 no4 U V W r
    rcases show P = 3 ∨ P = 4 ∨ P = 5 ∨ P = 6 by omega with rfl | rfl | rfl | rfl <;>
      simp [Shallow,smallCard,pay6] at no3 no4 W r ⊢ <;>
      rcases show l = 0 ∨ l = 1 by omega with rfl | rfl <;> omega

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

/- Removing a marked column, if present, turns the intersection
   constraints into the ordinary upper and lower bounds on two sets. -/
lemma mark_product (P X Y : Points) (h : P.card ≤ 1) :
    (Y ∩ X ∩ P).card = (X ∩ P).card * (Y ∩ P).card := by
  rcases Nat.eq_zero_or_pos P.card with zero|pos
  · rw [card_eq_zero.mp zero]
    simp
  obtain ⟨p,rfl⟩ := card_eq_one.mp (show P.card = 1 by omega)
  by_cases hx : p ∈ X <;> by_cases hy : p ∈ Y <;> simp [hx,hy]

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

lemma overlap (b : Frame) (P : Points) (pa : P ⊆ b.A) (small : P.card ≤ 1)
    (x) (hx : x ∈ b.C) (y) (hy : y ∈ b.C) :
    (b.s x-b.i P x)+(b.s y-b.i P y)-(b.a-P.card)+b.i P x*b.i P y ≤ b.over x y ∧
    b.over x y ≤ min (b.s x-b.i P x) (b.s y-b.i P y) + b.i P x*b.i P y := by
  have sub (z) (hz : z ∈ b.C) : b.S z \ P ⊆ b.A \ P :=
    fun w hw => mem_sdiff.mpr ⟨(b.rows z hz).1 (mem_sdiff.mp hw).1,(mem_sdiff.mp hw).2⟩
  have n := card_le_card (union_subset (sub y hy) (sub x hx))
  rw [card_sdiff_of_subset pa,b.na] at n
  have lim := card_union_add_card_inter (b.S y \ P) (b.S x \ P)
  have l : ((b.S y \ P) ∩ (b.S x \ P)).card ≤ (b.S y \ P).card := card_le_card inter_subset_left
  have r : ((b.S y \ P) ∩ (b.S x \ P)).card ≤ (b.S x \ P).card := card_le_card inter_subset_right
  have eq : (b.S y ∩ b.S x) \ P = (b.S y \ P) ∩ (b.S x \ P) := by
    ext z
    simp only [mem_sdiff,mem_inter]
    tauto
  have e := card_sdiff_add_card_inter (b.S y ∩ b.S x) P
  rw [eq,mark_product P _ _ small] at e
  have one := card_sdiff_add_card_inter (b.S x) P
  have two := card_sdiff_add_card_inter (b.S y) P
  dsimp only [Frame.s,Frame.over,Frame.i]
  omega

/- The expensive case has eight columns and slack six. Columns of
   degree nine see no row of degree nine. The upper bounds on
   neighborhood weights will also give the last three fields. -/
def tax (d : ℕ) := if d = 9 then 31 else if d = 8 then 32 else 26
def nine (d : ℕ) := mark 9 d
def loss (d : ℕ) := 8-d
abbrev Frame.tall (b : Frame) := b.A.filter fun a => b.d a = 9
abbrev Frame.crowd (b : Frame) := ∑ x ∈ b.C, nine (b.d x)
abbrev Frame.ir (b : Frame) (x) := ∑ y ∈ b.C.erase x, b.over x y
abbrev Frame.icut (b : Frame) (x) := b.i b.tall x

structure Strong (b : Frame) : Prop where
  eight : b.a = 8
  six : b.g = 6
  separate : ∀ x ∈ b.C, b.d x = 9 → ∀ a ∈ b.S x, b.d a ≤ 8
  row : ∀ x ∈ b.C, (∑ a ∈ b.S x, b.d a) + (∑ y ∈ b.D x, b.d y) + tax (b.d x) ≤ b.m
  column : ∀ a ∈ b.A, (∑ x ∈ b.col a, (b.d x-1)) + 47 ≤ b.m
  shortage : ∀ a ∈ b.tall, 103-b.m ≤ ∑ x ∈ b.col a, loss (b.d x)

lemma per_point (d : ℕ) (h : d ≤ 9) : d + loss d = 8 + nine d := by
  unfold loss nine mark
  split_ifs <;> omega

lemma masses (b : Frame) (s : Strong b) :
    b.C.card = 16 ∧ b.m-96 + (∑ a ∈ b.A, loss (b.d a)) = b.tall.card ∧
    (∑ x ∈ b.C, loss (b.d x)) = 104-b.m + b.crowd := by
  have add (T : Points) : (∑ x ∈ T, b.d x) + (∑ x ∈ T, loss (b.d x)) =
      T.card * 8 + ∑ x ∈ T, nine (b.d x) := by
    rw [← sum_add_distrib,← smul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_congr rfl fun x _ => per_point _ (b.limit x)
  have col := add b.A
  have row := add b.C
  rw [b.na,s.eight] at col
  have ha := b.defA
  have hc := b.defC
  have nc := b.nc
  have q := q_identity b
  have eight := s.eight
  have six := s.six
  have lo := b.lo
  have hi := b.hi
  rw [b.side.2.2,one_mul] at hc
  rw [b.side.2.2] at nc
  simp only [Frame.crowd,Frame.tall,nine,mark,card_filter] at *
  refine ⟨?_,?_,?_⟩ <;> omega

lemma small_ir (b : Frame) (x) (hx : x ∈ b.C) (h : ∀ a ∈ b.S x, b.d a ≤ 8) :
    b.ir x ≤ 6*b.s x := by
  have z := sum_le_sum h
  rw [sum_const,smul_eq_mul,← sum_support b x hx] at z
  change b.ir x + 2*b.s x ≤ b.s x * 8 at z
  omega

lemma force_tall (b : Frame) (s : Strong b) (x) (hx : x ∈ b.C) (high : b.d x = 9) :
    b.s x + b.tall.card ≤ 8 ∧ b.ir x ≤ 6*b.s x := by
  have h := s.separate x hx high
  have dj : Disjoint (b.S x) b.tall := disjoint_left.mpr fun a ha ht =>
    (show b.d a ≠ 9 by have := h a ha; omega) (mem_filter.mp ht).2
  have eq := card_le_card (union_subset (b.rows x hx).1
    (show b.tall ⊆ b.A from filter_subset _ _))
  rw [card_union_of_disjoint dj,b.na,s.eight] at eq
  exact ⟨eq,small_ir b x hx h⟩

lemma W_term (b : Frame) (s : Strong b) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, (b.over x y + if b.e x y then b.d y else 0)) +
      tax (b.d x) + 2*b.s x ≤ b.m := by
  rw [sum_add_distrib,e_sum b x hx b.d]
  have z := s.row x hx
  rw [← sum_support b x hx] at z
  omega

lemma G_term (b : Frame) (s : Strong b) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, b.over x y * (b.d y-1)) ≤ b.s x * (b.m-46-b.d x) := by
  have lim : (∑ a ∈ b.S x, ∑ y ∈ b.col a, (b.d y-1)) ≤
      ∑ _a ∈ b.S x, (b.m-47) := sum_le_sum fun a ha =>
    Nat.le_sub_of_add_le (s.column a ((b.rows x hx).1 ha))
  rw [mix_cols b (b.S x) (fun y => b.d y-1),sum_const,smul_eq_mul,
    ← sum_erase_add _ _ hx,inter_self] at lim
  change (∑ y ∈ b.C.erase x, b.over x y * (b.d y-1)) + b.s x * (b.d x-1) ≤
    b.s x * (b.m-47) at lim
  have eq : b.m-47 = b.m-46-b.d x + (b.d x-1) := by
    have := b.lo
    have := b.positive x
    have := b.limit x
    omega
  rw [eq,mul_add] at lim
  exact Nat.le_of_add_le_add_right lim

/- The loss of row degree missed by k tall columns. A tall column
   accounts for at least 103-m units, out of 104-m+crowd. -/
def missed (k d r : ℕ) : ℤ := (((k-r)*loss d:ℕ):ℤ) - ((k*nine d:ℕ):ℤ)

lemma tall_loss (b : Frame) (s : Strong b) (A : Points) (sub : A ⊆ b.tall) :
    A.card * (103-b.m) ≤ ∑ x ∈ b.C, b.i A x * loss (b.d x) := by
  have z : (∑ _a ∈ A, (103-b.m)) ≤ ∑ a ∈ A, ∑ x ∈ b.col a, loss (b.d x) :=
    sum_le_sum fun a ha => s.shortage a (sub ha)
  rw [mix_cols b A (fun x => loss (b.d x)),sum_const,smul_eq_mul] at z
  exact z

lemma missed_cap (b : Frame) (s : Strong b) (k : ℕ) (hk : k ≤ b.tall.card) :
    (∑ x ∈ b.C, missed k (b.d x) (b.s x)) ≤ (k:ℤ) := by
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq hk
  have eat := tall_loss b s A sub
  have ap : A ⊆ b.A := sub.trans (filter_subset _ _)
  have pay : (∑ x ∈ b.C, ((k-b.s x)*loss (b.d x) + b.i A x*loss (b.d x))) ≤
      ∑ x ∈ b.C, k*loss (b.d x) := by
    refine sum_le_sum fun x hx => ?_
    have h := width b A ap x hx
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [sum_add_distrib,← mul_sum,(masses b s).2.2,
    show 104-b.m + b.crowd = 103-b.m + 1 + b.crowd by have := b.hi; omega,
    mul_add,mul_add,mul_one,← sz] at pay
  simp only [missed,sum_sub_distrib,← Nat.cast_sum,← mul_sum]
  dsimp only [Frame.crowd] at pay
  rw [sz] at pay eat
  omega

lemma packed (b : Frame) (s : Strong b) (tight : b.tall.card = b.m-96)
    (x) (hx : x ∈ b.C) :
    b.ir x = 6*b.s x + b.icut x ∧ b.icut x ≤ min (b.s x) b.tall.card ∧
    b.s x + b.tall.card - 8 ≤ b.icut x := by
  have total := (masses b s).2.1
  have eq (a) (ha : a ∈ b.S x) : b.d a = 8 + nine (b.d a) := by
    have le : loss (b.d a) ≤ ∑ z ∈ b.A, loss (b.d z) :=
      single_le_sum (f := fun z => loss (b.d z)) (fun _ _ => Nat.zero_le _)
        ((b.rows x hx).1 ha)
    have h := per_point _ (b.limit a)
    omega
  have n : b.icut x = ∑ a ∈ b.S x, nine (b.d a) := by
    have same : b.S x ∩ b.tall = (b.S x).filter (fun a => b.d a = 9) := by
      ext a
      simp only [Frame.tall,mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(b.rows x hx).1 h.1,h.2⟩⟩
    rw [Frame.icut,Frame.i,same,card_filter]
    rfl
  have z := sum_support b x hx
  rw [sum_congr rfl eq,sum_add_distrib,sum_const,smul_eq_mul,← n] at z
  change b.ir x + 2*b.s x = b.s x*8 + b.icut x at z
  have wide := width b b.tall (filter_subset _ _) x hx
  change b.icut x ≤ b.tall.card ∧ b.icut x ≤ b.s x ∧ b.s x - b.icut x ≤ b.a-b.tall.card at wide
  have ht := card_le_card (show b.tall ⊆ b.A from filter_subset _ _)
  rw [b.na] at ht
  have := s.eight
  refine ⟨by omega,le_min wide.2.1 wide.1,by omega⟩

lemma packed_total (b : Frame) (s : Strong b) (tight : b.tall.card = b.m-96) :
    (∑ x ∈ b.C, (6*b.s x)*loss (b.d x)) + b.tall.card*(103-b.m) ≤
      ∑ x ∈ b.C, b.ir x * loss (b.d x) := by
  have e := tall_loss b s b.tall (Subset.refl _)
  refine le_trans (Nat.add_le_add_left e _) ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [(packed b s tight x hx).1, add_mul]

/- The parameters record how many tall columns are being used, whether
   every other column has degree eight, and a signed bound on the number
   of rows of degree nine. A zero multiplier discards any unused term. -/
structure Scheme where
  k : ℕ
  tight : Bool
  sign : ℤ
  lim : ℤ
  z : ℕ
  t : ℕ
  c : ℕ

structure Ready (b : Frame) (u : Scheme) : Prop where
  strong : Strong b
  sub : u.k ≤ b.tall.card
  tight : u.tight = true → u.k = b.tall.card ∧ b.tall.card = b.m-96
  count : u.sign*b.crowd ≤ u.lim

structure Bonus where
  mass : ℕ
  spare : ℕ
  peel : ℕ
  weight : ℕ
  col : ℕ
  cap : ℕ
  upper : ℕ
  lower : ℕ
  miss : ℕ
  rows : ℕ

def sharp (g : ℕ) (b : Frame) (u : Scheme) : Prop :=
  b.g = g ∧ 4 ≤ g ∧ g ≤ 6 ∧
  (g = 4 → ∀ a ∈ b.A, b.d a ≤ 8) ∧ (g = 6 → Ready b u)

/- The first tables only use the basic rates. The others also carry
   charges for the gain caps, neighborhood weights and tall columns. -/
structure Entry where
  tag : ℕ
  d : ℕ
  s : ℕ
  off : ℤ
  r : Rates
  h : Bonus

abbrev Entry.res (x : Entry) := x.s-x.tag
abbrev Entry.t (x : Entry) := x.d-x.s
abbrev Entry.p (x : Entry) := minor x.d x.s
def defect (v d : ℕ) := (1-v)*(9-d)

def legal (a k G cap : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range (k+1)).flatMap fun v => (List.range 10).flatMap fun d =>
    (List.range 10).map fun s => (v,d,s)).filter fun t =>
      let v := t.1
      let d := t.2.1
      let s := t.2.2
      decide (3 ≤ d ∧ 1 ≤ s ∧ v ≤ s ∧ s ≤ d ∧ s-v ≤ a-k ∧
        (s = a ↔ s = d) ∧ minor d s ≤ G ∧ defect v d ≤ cap)

def keys (xs : List Entry) := xs.map fun x => (x.tag,x.d,x.s)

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

lemma row_key (b : Frame) (G : ℕ) (gg : b.g ≤ G) (x) (hx : x ∈ b.C)
    (v k cap : ℕ) (vk : v ≤ k) (vs : v ≤ b.s x)
    (room : b.s x - v ≤ b.a - k) (lim : defect v (b.d x) ≤ cap) :
    (v,b.d x,b.s x) ∈ legal b.a k G cap := by
  have pos := b.positive x
  have high := b.limit x
  have st : b.s x + b.t x = b.d x := (b.rows x hx).2.2.1
  refine List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩
  · exact List.mem_flatMap.mpr ⟨v,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨b.d x,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨b.s x,List.mem_range.mpr (by omega),rfl⟩⟩⟩
  · exact ⟨pos,(b.rows x hx).2.2.2.1,vs,Nat.le.intro st,room,full_row b x hx,
      (p_bound b x hx).trans gg,lim⟩

abbrev Matches (b : Frame) (tag : Fin 25 → ℕ) (R : Fin 25 → Entry) :=
  ∀ x ∈ b.C, (R x).tag = tag x ∧ (R x).d = b.d x ∧ (R x).s = b.s x

lemma represent (b : Frame) (tag : Fin 25 → ℕ) (xs : List Entry)
    (cover : ∀ x ∈ b.C, (tag x,b.d x,b.s x) ∈ keys xs) :
    ∃ R : Fin 25 → Entry, Matches b tag R ∧ ∀ x ∈ b.C, R x ∈ xs := by
  have ex (x : Fin 25) : ∃ t : Entry, x ∈ b.C →
      (t.tag = tag x ∧ t.d = b.d x ∧ t.s = b.s x) ∧ t ∈ xs := by
    by_cases hx : x ∈ b.C
    · obtain ⟨t,mem,e⟩ := List.mem_map.mp (cover x hx)
      have eq : (t.tag,t.d,t.s) = (tag x,b.d x,b.s x) := e
      simp only [Prod.mk.injEq] at eq
      exact ⟨t,fun _ => ⟨eq,mem⟩⟩
    · exact ⟨⟨0,0,0,0,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
        fun h => False.elim (hx h)⟩
  exact ⟨fun x => Classical.choose (ex x),fun x hx => (Classical.choose_spec (ex x) hx).1,
    fun x hx => (Classical.choose_spec (ex x) hx).2⟩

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

abbrev Fee := Entry → Entry → ℕ → Bool → ℤ

def both (F : Fee) (x y : Entry) (i : ℕ) (e : Bool) :=
  F x y i e + F y x i e

def comparePair (a k g : ℕ) (F : Fee) (x y : Entry) : Bool :=
  let lo := x.res+y.res-(a-k)+x.tag*y.tag
  let hi := min x.res y.res + x.tag*y.tag
  (if x.p+y.p ≤ g then through lo (fun i => decide (0 ≤ both F x y i false))
    (hi+1-lo) else true) &&
  (if lo = 0 ∧ 0 < x.t ∧ 0 < y.t ∧ x.t+y.t ≤ 24-a ∧ x.p+y.p ≤ g+2
    then decide (0 ≤ both F x y 0 true) else true)

def allPairs (a k g : ℕ) (F : Fee) : List Entry → Bool
  | [] => true
  | x :: xs => comparePair a k g F x x && xs.all (comparePair a k g F x) && allPairs a k g F xs

lemma found_pair (a k g : ℕ) (F : Fee) (xs : List Entry) (ok : allPairs a k g F xs = true) (x y : Entry)
    (hx : x ∈ xs) (hy : y ∈ xs) : comparePair a k g F x y = true ∨ comparePair a k g F y x = true := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [allPairs,Bool.and_eq_true,List.all_eq_true] at ok
    rcases List.mem_cons.mp hx with rfl | tx <;> rcases List.mem_cons.mp hy with rfl | ty
    · exact Or.inl ok.1.1
    · exact Or.inl (ok.1.2 y ty)
    · exact Or.inr (ok.1.2 x tx)
    · exact ih ok.2 tx ty

/- Bound the memory used in reducing the integer tests by splitting the list
   of rows. The tail of each block is compared with all remaining rows. -/
def startPairs (a k g : ℕ) (F : Fee) : ℕ → List Entry → Bool
  | 0, _ => true
  | _+1, [] => true
  | n+1, x::xs => comparePair a k g F x x && xs.all (comparePair a k g F x) && startPairs a k g F n xs

lemma combine_pairs (a k g : ℕ) (F : Fee) (xs : List Entry) (n : ℕ)
    (test : startPairs a k g F n xs = true) (rest : allPairs a k g F (xs.drop n) = true) :
    allPairs a k g F xs = true := by
  induction n generalizing xs with
  | zero => exact rest
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [startPairs, Bool.and_eq_true] at test
      rw [allPairs, Bool.and_eq_true]
      exact ⟨by rw [Bool.and_eq_true]; exact test.1, ih xs test.2 rest⟩

lemma read_pair (a k g : ℕ) (F : Fee) (x y : Entry) (i : ℕ) (e : Bool)
    (lo : x.res+y.res-(a-k)+x.tag*y.tag ≤ i)
    (hi : i ≤ min x.res y.res + x.tag*y.tag)
    (adj : e = true → i = 0 ∧ 0 < x.t ∧ 0 < y.t ∧ x.t+y.t ≤ 24-a)
    (amount : x.p+y.p ≤ g + if e then 2 else 0)
    (ok : comparePair a k g F x y = true) : 0 ≤ both F x y i e := by
  simp only [comparePair,Bool.and_eq_true] at ok
  cases e with
  | false =>
    have h := ok.1
    rw [if_pos (show x.p+y.p ≤ g from amount)] at h
    exact of_decide_eq_true (through_get _ _ _ i lo (by omega) h)
  | true =>
    obtain ⟨rfl,deg⟩ := adj rfl
    have h := ok.2
    change x.p+y.p ≤ g+2 at amount
    have yes : x.res+y.res-(a-k)+x.tag*y.tag = 0 ∧ 0 < x.t ∧ 0 < y.t ∧
        x.t+y.t ≤ 24-a ∧ x.p+y.p ≤ g+2 := by omega
    rw [if_pos yes] at h
    exact of_decide_eq_true h

lemma combine_tests (xs : List Entry) (f : Entry → Bool) (n : ℕ)
    (test : (xs.take n).all f = true) (rest : (xs.drop n).all f = true) :
    xs.all f = true := by
  rw [← List.take_append_drop n xs,List.all_append,test,rest]
  rfl

lemma valid_pairs (b : Frame) (P : Points) (pa : P ⊆ b.A) (small : P.card ≤ 1)
    (G : ℕ) (gg : b.g ≤ G) (F : Fee) (xs : List Entry)
    (ok : allPairs b.a P.card G F xs = true)
    (R : Fin 25 → Entry) (mt : Matches b (b.i P) R) (inlist : ∀ x ∈ b.C, R x ∈ xs)
    (x) (hx : x ∈ b.C) (y) (hy : y ∈ b.C) (ne : x ≠ y) :
    0 ≤ F (R x) (R y) (b.over x y) (b.e x y) + F (R y) (R x) (b.over y x) (b.e y x) := by
  have one (z) (hz : z ∈ b.C) (w) (hw : w ∈ b.C) (nw : z ≠ w)
      (test : comparePair b.a P.card G F (R z) (R w) = true) :
      0 ≤ both F (R z) (R w) (b.over z w) (b.e z w) := by
    obtain ⟨tz,dz,sz⟩ := mt z hz
    obtain ⟨tw,dw,sw⟩ := mt w hw
    have zw := overlap b P pa small z hz w hw
    refine read_pair _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ test
    · simp only [Entry.res,tz,tw,sz,sw]
      exact zw.1
    · simp only [Entry.res,tz,tw,sz,sw]
      exact zw.2
    · intro adj
      have e : w ∈ b.D z := of_decide_eq_true adj
      obtain ⟨rev,ss,dd⟩ := b.edge z hz w e
      have lim := card_le_card (union_subset (b.rows z hz).2.1 (b.rows w hw).2.1)
      rw [card_union_of_disjoint dd, (num_rows b).1] at lim
      have tr : b.t z + b.t w ≤ 24-b.a := lim
      have pz : 0 < b.t z := card_pos.mpr ⟨w,e⟩
      have pw : 0 < b.t w := card_pos.mpr ⟨z,rev⟩
      have eq : b.s z + b.t z = b.d z := (b.rows z hz).2.2.1
      have eq' : b.s w + b.t w = b.d w := (b.rows w hw).2.2.1
      simp only [Entry.t,sz,sw,dz,dw]
      exact ⟨card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp ss.symm),by omega⟩
    · simp only [Entry.p,sz,sw,dz,dw,Frame.e,decide_eq_true_eq]
      exact (pair_gain b z w hz hw nw).trans (Nat.add_le_add_right gg _)
  have inter : b.over y x = b.over x y := congrArg Finset.card (inter_comm _ _)
  have sym : b.e y x = b.e x y := by
    simp only [Frame.e,decide_eq_decide]
    exact ⟨fun h => (b.edge y hy x h).1,fun h => (b.edge x hx y h).1⟩
  rcases found_pair _ _ _ _ _ ok _ _ (inlist x hx) (inlist y hy) with t|t
  · rw [inter,sym]
    exact one x hx y hy ne t
  · rw [← inter,← sym,add_comm]
    exact one y hy x hx ne.symm t

def ordinary (a G : ℕ) (u : Plane) (x y : Entry) (i : ℕ) (e : Bool) : ℤ :=
  face a G x.d x.s y.d y.s i e x.r + x.off - deduct a i u

def paid (a m g G : ℕ) (u : Plane) (x : Entry) :=
  decide (credit a m g x.d x.s x.r + (23-(a:ℤ))*x.off <
    subsidy a m g G x.d x.s u)

def paidAt (a lo hi gl G : ℕ) (u : Plane) (x : Entry) :=
  through lo (fun m => through gl (fun g => paid a m g G u x) (G+1-gl)) (hi+1-lo)

abbrev regular (a lo hi gl G : ℕ) (u : Plane) (xs : List Entry) :=
  u.r ≤ 9 ∧ keys xs = legal a 0 G 9 ∧
    allPairs a 0 G (ordinary a G u) xs = true ∧ xs.all (paidAt a lo hi gl G u) = true

lemma ordinary_clash (b : Frame) (a lo hi gl G : ℕ) (u : Plane) (xs : List Entry)
    (test : regular a lo hi gl G u xs)
    (ha : b.a = a) (bot : lo ≤ b.m) (top : b.m ≤ hi) (lb : gl ≤ b.g) (gg : b.g ≤ G) :
    False := by
  subst a
  obtain ⟨hr,cover,pairs,pay⟩ := test
  obtain ⟨R,mt,mem⟩ := represent b (b.i ∅) xs (by
    intro x hx
    rw [cover]
    have w := width b ∅ (empty_subset _) x hx
    rw [card_empty] at w
    exact row_key b G gg x hx _ _ _ w.1 w.2.1 w.2.2 (by
      simp only [Frame.i,inter_empty,card_empty,defect,tsub_zero,one_mul]
      omega))
  let cost (x y) := face b.a G (R x).d (R x).s (R y).d (R y).s (b.over x y) (b.e x y) (R x).r
  have row (x) (hx : x ∈ b.C) :
      (∑ y ∈ b.C.erase x, cost x y) + (23-(b.a:ℤ))*(R x).off < b.total G u x + 0 := by
    obtain ⟨_,dx,sx⟩ := mt x hx
    have eq : (∑ y ∈ b.C.erase x, cost x y) =
        ∑ y ∈ b.C.erase x,
          face b.a G (b.d x) (b.s x) (b.d y) (b.s y) (b.over x y) (b.e x y) (R x).r := by
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨_,dy,sy⟩ := mt y (mem_erase.mp hy).2
      simp only [cost,dx,sx,dy,sy]
    have h := List.all_eq_true.mp pay _ (mem x hx)
    have h' := through_get _ _ _ b.m bot (by omega) h
    have cap := of_decide_eq_true (through_get _ _ _ b.g lb (by omega) h')
    rw [dx,sx] at cap
    rw [eq,add_zero]
    exact lt_of_le_of_lt (add_le_add (credit_bound b G gg x hx (R x).r) le_rfl) cap
  have p := valid_pairs b ∅ (empty_subset _) (by simp) G gg _ _ pairs R mt mem
  have result := sum_forces b G gg u hr (fun x => (R x).off) (fun _ => 0)
    cost (fun _ _ => 0) row (by
      intro x hx y hy ne
      simp only [add_zero]
      exact p x hx y hy ne)
  simp at result

/- The preliminary five tables give both neighborhood bounds without
   requiring an independence-number hypothesis. -/
lemma weight_cap (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (lo : 97 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 99)
    (deg : ∀ x, 3 ≤ G.degree x ∧ G.degree x ≤ 9)
    (bad : ∀ S : Points, (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (excluded : ∀ b : Frame, b.g ≤ 12-b.a → False)
    (v) (large : 8 ≤ G.degree v) :
    (∑ y ∈ G.neighborFinset v, G.degree y) + (39-G.degree v) ≤ G.edgeFinset.card := by
  let L := centered G tf sat v
  let W := ∑ y ∈ G.neighborFinset v, G.degree y
  let m := G.edgeFinset.card
  have w : W + 26 ≤ m := independent_cap G bad L.A L.ai
  obtain ⟨b,_,_,_,ha,hm,hq,_⟩ := realize G tf sat lo hi (fun x => (deg x).1) bad L
    (G.degree v) 1 (G.card_neighborFinset_eq_degree v) (card_singleton v)
    (fun x => (deg x).2) (m-W) (Nat.add_sub_of_le (show W ≤ m by omega))
    ⟨large,(deg v).2,rfl⟩
  have dg := (deg v).2
  change W+(39-G.degree v) ≤ m
  by_contra! h
  exact excluded b (by unfold Frame.g; omega)

def tariff (g : ℕ) := if g = 4 then pay4 else if g = 5 then pay5 else pay6
def purse (g : ℕ) := if g = 4 then 65 else if g = 5 then 16 else 192

lemma purse_ok (g : ℕ) (lo : 4 ≤ g) (hi : g ≤ 6) : PriceOK g (tariff g) (purse g) := by
  rcases show g = 4 ∨ g = 5 ∨ g = 6 by omega with rfl | rfl | rfl
  · exact pay4_valid
  · exact pay5_valid
  · exact pay6_valid

lemma pay_other (b : Frame) (g : ℕ) (eq : b.g = g) (f : ℕ → ℕ) (M : ℕ)
    (test : PriceOK g f M) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, (f (b.p y):ℤ)) ≤ (M:ℤ)-f (b.p x) := by
  subst g
  have h := capped b b.C (Subset.refl _) b.p b.g (low_budget b) f M test
  rw [← sum_erase_add _ _ hx] at h
  rw [← Nat.cast_sum]
  omega

def remain (p q : ℕ) (e : Bool) : ℕ :=
  if p = 3 ∨ p = 4 then payLow (q - if e then 2 else 0) else 0

def allowance (p : ℕ) := if p = 3 then 16 else if p = 4 then 10 else 0

lemma pay_rest (b : Frame) (s : Strong b) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, (remain (b.p x) (b.p y) (b.e x y):ℤ)) ≤
      (allowance (b.p x):ℤ) := by
  by_cases pair : b.p x = 3 ∨ b.p x = 4
  · have drop := (allowed_at b _ (Subset.refl b.C) b.p b.g (low_budget b) x hx).2.2
    have test : PriceOK (b.g-b.p x) payLow (allowance (b.p x)) := by
      rw [s.six]
      rcases pair with h | h <;> rw [h]
      · exact payLow_valid3
      · exact payLow_valid
    have r := capped b _ (erase_subset _ _) _ _ drop _ _ test
    simp only [remain,if_pos pair,Frame.e,decide_eq_true_eq,← Nat.cast_sum]
    exact Int.ofNat_le.mpr r
  · simp [remain,allowance,show b.p x ≠ 3 from fun e => pair (Or.inl e),
      show b.p x ≠ 4 from fun e => pair (Or.inr e)]

lemma each_missed (b : Frame) (u : Scheme) (h : Ready b u) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, missed u.k (b.d y) (b.s y)) ≤
      (u.k:ℤ) - missed u.k (b.d x) (b.s x) := by
  have z := missed_cap b h.strong _ h.sub
  rw [← sum_erase_add _ _ hx] at z
  exact le_sub_iff_add_le.mpr z

lemma each_nine (b : Frame) (u : Scheme) (h : Ready b u) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, u.sign*nine (b.d y)) ≤ u.lim - u.sign*nine (b.d x) := by
  have z := h.count
  rw [Frame.crowd,← sum_erase_add _ _ hx,Nat.cast_add,mul_add] at z
  rw [← mul_sum,← Nat.cast_sum]
  exact le_sub_iff_add_le.mpr z

def sixFee (u : Scheme) (d s f z i : ℕ) (e : Bool) (r : Bonus) : ℤ :=
  (r.spare:ℤ)*pay6b (minor f z) +
  (r.peel:ℤ)*remain (minor d s) (minor f z) e +
  (r.weight:ℤ)*((i + if e then f else 0 : ℕ):ℤ) +
  (r.col:ℤ)*((i*(f-1):ℕ):ℤ) +
  (r.cap:ℤ)*((if d = 9 then i else 0 : ℕ):ℤ) +
  (r.upper:ℤ)*((if u.tight then i else 0 : ℕ):ℤ) +
  (r.lower:ℤ)*(-((if u.tight then i else 0 : ℕ):ℤ)) +
  (r.miss:ℤ)*missed u.k f z + (r.rows:ℤ)*(u.sign*nine f)

def sixCredit (u : Scheme) (m d s : ℕ) (r : Bonus) : ℤ :=
  (r.spare:ℤ)*(350-(pay6b (minor d s):ℤ)) +
  (r.peel:ℤ)*allowance (minor d s) +
  (r.weight:ℤ)*((m:ℤ)-tax d-2*s) +
  (r.col:ℤ)*((s*(m-46-d):ℕ):ℤ) +
  (r.cap:ℤ)*((if d = 9 then 6*s else 0 : ℕ):ℤ) +
  (r.upper:ℤ)*((if u.tight then 6*s+min s u.k else 0 : ℕ):ℤ) +
  (r.lower:ℤ)*(-((if u.tight then 6*s+(s+u.k-8) else 0 : ℕ):ℤ)) +
  (r.miss:ℤ)*((u.k:ℤ)-missed u.k d s) + (r.rows:ℤ)*(u.lim-u.sign*nine d)

lemma six_extremes (b : Frame) (u : Scheme) (h : Ready b u) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, ((if b.d x = 9 then b.over x y else 0 : ℕ):ℤ)) ≤
      ((if b.d x = 9 then 6*b.s x else 0 : ℕ):ℤ) ∧
    (∑ y ∈ b.C.erase x, ((if u.tight then b.over x y else 0 : ℕ):ℤ)) ≤
      ((if u.tight then 6*b.s x+min (b.s x) u.k else 0 : ℕ):ℤ) ∧
    (∑ y ∈ b.C.erase x, -((if u.tight then b.over x y else 0 : ℕ):ℤ)) ≤
      -((if u.tight then 6*b.s x+(b.s x+u.k-8) else 0 : ℕ):ℤ) := by
  constructor
  · by_cases eq : b.d x = 9
    · simp only [eq,if_true,← Nat.cast_sum]
      exact Int.ofNat_le.mpr (force_tall b h.strong x hx eq).2
    · simp [eq]
  · by_cases t : u.tight = true
    · obtain ⟨eq,lim⟩ := h.tight t
      obtain ⟨ir,upper,lower⟩ := packed b h.strong lim x hx
      unfold Frame.ir at ir
      simp only [t,if_true,eq,sum_neg_distrib,← Nat.cast_sum,ir]
      omega
    · simp [t]

set_option maxHeartbeats 850000 in
lemma six_bound (b : Frame) (u : Scheme) (h : Ready b u) (x) (hx : x ∈ b.C) (r : Bonus) :
    (∑ y ∈ b.C.erase x, sixFee u (b.d x) (b.s x) (b.d y) (b.s y)
      (b.over x y) (b.e x y) r) ≤ sixCredit u b.m (b.d x) (b.s x) r := by
  obtain ⟨only9,upper,lower⟩ := six_extremes b u h x hx
  have cost : (∑ y ∈ b.C.erase x, ((b.over x y + if b.e x y then b.d y else 0 : ℕ):ℤ)) ≤
      (b.m:ℤ)-tax (b.d x)-2*b.s x := by
    rw [← Nat.cast_sum]
    have := W_term b h.strong x hx
    omega
  have col : (∑ y ∈ b.C.erase x, ((b.over x y*(b.d y-1) : ℕ):ℤ)) ≤
      ((b.s x*(b.m-46-b.d x):ℕ):ℤ) := by
    rw [← Nat.cast_sum]
    exact Int.ofNat_le.mpr (G_term b h.strong x hx)
  have f1 := pay_other b 6 h.strong.six pay6b 350 pay6b_valid x hx
  have f2 := pay_rest b h.strong x hx
  have f8 := each_missed b u h x hx
  have f9 := each_nine b u h x hx
  rw [← mul_sum] at f9
  simp only [sixFee,sixCredit,sum_add_distrib,← mul_sum]
  have mul {x y : ℤ} (le : x ≤ y) (n : ℕ) := mul_le_mul_of_nonneg_left le (Int.natCast_nonneg n)
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (mul f1 r.spare) (mul f2 r.peel)) (mul cost r.weight))
    (mul col r.col)) (mul only9 r.cap)) (mul upper r.upper)) (mul lower r.lower))
    (mul f8 r.miss)) (mul f9 r.rows)

def bonusFee (u : Scheme) (g d s f z i : ℕ) (e : Bool) (r : Bonus) : ℤ :=
  (r.mass:ℤ)*tariff g (minor f z) +
  if g = 4 then (r.cap:ℤ)*i else if g = 6 then sixFee u d s f z i e r else 0

def bonusCredit (u : Scheme) (g m d s : ℕ) (r : Bonus) : ℤ :=
  (r.mass:ℤ)*((purse g:ℤ)-tariff g (minor d s)) +
  if g = 4 then (r.cap:ℤ)*((6*s:ℕ):ℤ) else if g = 6 then sixCredit u m d s r else 0

lemma bonus_bound (b : Frame) (u : Scheme) (g : ℕ) (h : sharp g b u) (x) (hx : x ∈ b.C)
    (r : Bonus) :
    (∑ y ∈ b.C.erase x, bonusFee u g (b.d x) (b.s x) (b.d y) (b.s y)
      (b.over x y) (b.e x y) r) ≤ bonusCredit u g b.m (b.d x) (b.s x) r := by
  obtain ⟨eq,lo,hi,four,six⟩ := h
  have pay := pay_other b g eq (tariff g) (purse g) (purse_ok g lo hi) x hx
  simp only [bonusFee,bonusCredit,sum_add_distrib,← mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left pay (Int.natCast_nonneg r.mass)) ?_
  by_cases g4 : g = 4
  · simp only [g4,if_true,← mul_sum,← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr
      (small_ir b x hx fun a ha => four g4 a ((b.rows x hx).1 ha))) (Int.natCast_nonneg r.cap)
  by_cases g6 : g = 6
  · simp only [if_neg g4,if_pos g6]
    exact six_bound b u (six g6) x hx r
  · simp [g4,g6]

def surcharge (u : Scheme) (g m d s : ℕ) : ℤ :=
  if g = 6 then
    (u.z:ℤ)*((if d = 9 ∧ 8 < s+u.k then 16 else 0 : ℕ):ℤ) +
    (u.c:ℤ)*(16*(u.sign*nine d)-u.lim) +
    (if u.tight then (u.t:ℤ)*(16*((6*s*loss d:ℕ):ℤ) + ((u.k*(103-m):ℕ):ℤ)) else 0)
  else 0

def penalty (u : Scheme) (g d i : ℕ) : ℤ :=
  if g = 6 ∧ u.tight = true then (u.t:ℤ)*(16*((i*loss d:ℕ):ℤ)) else 0

lemma packing_cost (b : Frame) (u : Scheme) (h : Ready b u) :
    (∑ x ∈ b.C, if u.tight then
        (u.t:ℤ)*(16*((6*b.s x*loss (b.d x):ℕ):ℤ) + ((u.k*(103-b.m):ℕ):ℤ)) else 0) ≤
      ∑ x ∈ b.C, ∑ y ∈ b.C.erase x, penalty u 6 (b.d x) (b.over x y) := by
  by_cases t : u.tight = true
  · obtain ⟨eq,tight⟩ := h.tight t
    have z := Int.ofNat_le.mpr (packed_total b h.strong tight)
    simp only [Nat.cast_add,Nat.cast_sum] at z
    have sz := (masses b h.strong).1
    simp only [penalty,t,and_self,if_true,eq,← mul_sum,sum_add_distrib,
      sum_const,nsmul_eq_mul,sz,Nat.cast_ofNat]
    have right (x) : (∑ y ∈ b.C.erase x, ((b.over x y*loss (b.d x):ℕ):ℤ)) =
        ((b.ir x * loss (b.d x):ℕ):ℤ) := by rw [← Nat.cast_sum,← sum_mul]
    simp_rw [right]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z (by decide : (0:ℤ) ≤ 16))
      (Int.natCast_nonneg u.t)
  · simp [t,penalty]

lemma surcharge_bound (b : Frame) (u : Scheme) (g : ℕ) (h : sharp g b u) :
    (∑ x ∈ b.C, surcharge u g b.m (b.d x) (b.s x)) ≤
      ∑ x ∈ b.C, ∑ y ∈ b.C.erase x, penalty u g (b.d x) (b.over x y) := by
  by_cases six : g = 6
  case neg => simp [surcharge,penalty,six]
  subst g
  have r := h.2.2.2.2 rfl
  have zeros : (∑ x ∈ b.C, (u.z:ℤ)*((if b.d x = 9 ∧ 8 < b.s x+u.k then 16 else 0 : ℕ):ℤ)) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have no : ¬ (b.d x = 9 ∧ 8 < b.s x+u.k) := by
      rintro ⟨high,gt⟩
      have := (force_tall b r.strong x hx high).1
      have := r.sub
      omega
    simp [no]
  have count : (∑ x ∈ b.C, (u.c:ℤ)*(16*(u.sign*nine (b.d x))-u.lim)) ≤ 0 := by
    have sz := (masses b r.strong).1
    simp only [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,sz,Nat.cast_ofNat,← Nat.cast_sum]
    apply mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg u.c)
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left r.count (by decide))
  simp only [surcharge,if_true,sum_add_distrib,zeros,zero_add]
  exact (add_le_of_nonpos_left count).trans (packing_cost b u r)

def boosted (a g : ℕ) (u : Plane) (v : Scheme) (x y : Entry) (i : ℕ) (e : Bool) : ℤ :=
  face a g x.d x.s y.d y.s i e x.r +
    bonusFee v g x.d x.s y.d y.s i e x.h +
    x.off - deduct a i u + -penalty v g x.d i

def priced (a m g : ℕ) (u : Plane) (v : Scheme) (x : Entry) :=
  decide (credit a m g x.d x.s x.r + bonusCredit v g m x.d x.s x.h + (23-(a:ℤ))*x.off <
    subsidy a m g g x.d x.s u + surcharge v g m x.d x.s)

def paidRange (a lo hi g : ℕ) (u : Plane) (v : Scheme) (x : Entry) :=
  through lo (fun m => priced a m g u v x) (hi+1-lo)

abbrev sharpened (a lo hi g : ℕ) (u : Plane) (v : Scheme) (xs : List Entry) :=
  u.r ≤ 9 ∧ keys xs = legal a 0 g 9 ∧
    allPairs a 0 g (boosted a g u v) xs = true ∧ xs.all (paidRange a lo hi g u v) = true

set_option maxHeartbeats 850000 in
lemma boosted_clash (b : Frame) (a lo hi g : ℕ) (u : Plane) (v : Scheme) (xs : List Entry)
    (test : sharpened a lo hi g u v xs)
    (ha : b.a = a) (bot : lo ≤ b.m) (top : b.m ≤ hi) (h : sharp g b v) :
    False := by
  subst a
  obtain ⟨hr,cover,pairs,pay⟩ := test
  obtain ⟨R,mt,mem⟩ := represent b (b.i ∅) xs (by
    intro x hx
    rw [cover]
    have w := width b ∅ (empty_subset _) x hx
    rw [card_empty] at w
    exact row_key b g h.1.le x hx _ _ _ w.1 w.2.1 w.2.2 (by
      simp only [Frame.i,inter_empty,card_empty,defect,tsub_zero,one_mul]
      omega))
  let cost (x y) :=
    face b.a g (b.d x) (b.s x) (b.d y) (b.s y) (b.over x y) (b.e x y) (R x).r +
    bonusFee v g (b.d x) (b.s x) (b.d y) (b.s y) (b.over x y) (b.e x y) (R x).h
  have row (x) (hx : x ∈ b.C) :
      (∑ y ∈ b.C.erase x, cost x y) + (23-(b.a:ℤ))*(R x).off <
        b.total g u x + surcharge v g b.m (b.d x) (b.s x) := by
    obtain ⟨_,dx,sx⟩ := mt x hx
    have ok := List.all_eq_true.mp pay _ (mem x hx)
    have cap := of_decide_eq_true (through_get _ _ _ b.m bot (by omega) ok)
    rw [dx,sx,← h.1] at cap
    dsimp only [cost,Frame.total]
    rw [sum_add_distrib]
    apply lt_of_le_of_lt (add_le_add (add_le_add (credit_bound b g h.1.le x hx (R x).r)
      (bonus_bound b v g h x hx (R x).h)) le_rfl)
    rw [← h.1]
    exact cap
  have p := valid_pairs b ∅ (empty_subset _) (by simp) g h.1.le _ _ pairs R mt mem
  have result := sum_forces b g h.1.le u hr (fun x => (R x).off)
    (fun x => surcharge v g b.m (b.d x) (b.s x)) cost
    (fun x y => -penalty v g (b.d x) (b.over x y)) row (by
      intro x hx y hy ne
      have z := p x hx y hy ne
      obtain ⟨_,dx,sx⟩ := mt x hx
      obtain ⟨_,dy,sy⟩ := mt y hy
      simp only [boosted,dx,sx,dy,sy] at z
      exact z)
  simp only [sum_neg_distrib] at result
  have := surcharge_bound b v g h
  omega

def plane0 : Plane := ⟨(-10274),15862,2612,302,7⟩

def entries0 : List Entry :=
  [⟨0,3,1,319,⟨0,(-2639),5402,11029,0,0,3236,0,0,0,3880,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,3,2,322,⟨0,1005,2869,0,0,0,134,0,0,0,3026,347,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,1,318,⟨0,(-2953),4772,8546,976,21502,523,0,0,0,3576,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,2,323,⟨0,(-532),3080,6346,0,0,2288,0,0,0,3098,380,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,3,311,⟨0,1343,3305,0,0,0,0,0,0,0,912,1173,604,0,0,14,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,2,317,⟨0,(-2684),4744,660,0,355,3032,0,0,0,3822,463,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,3,322,⟨0,0,3456,2613,0,0,771,0,0,0,2322,815,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,4,308,⟨0,1883,0,0,0,0,0,0,0,0,622,14,1450,154,431,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,2,321,⟨(-14836),460,1168,(-1186),5462,6285,0,0,0,0,2106,490,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,3,322,⟨1286,(-1526),3359,6247,0,369,2431,0,0,0,3258,322,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,4,319,⟨0,2244,0,0,0,1738,0,0,0,0,878,90,1344,692,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,5,327,⟨0,2856,0,0,0,517,0,0,0,0,66,0,728,0,544,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,3,323,⟨(-15163),2880,(-2744),(-1821),3105,911,704,1122,0,0,2230,0,142,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,4,323,⟨318,734,0,(-1419),0,1560,0,0,0,0,1450,232,724,1014,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,5,323,⟨118,979,3108,0,0,1651,0,0,0,0,958,0,830,1100,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,6,336,⟨0,2183,1295,0,0,43,0,0,0,0,384,0,494,0,1091,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,3,297,⟨(-8769),0,(-2122),(-5905),5725,2255,0,0,0,0,1418,0,986,254,0,140,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,4,318,⟨0,2918,(-5185),(-4999),0,0,783,0,0,0,1700,0,624,300,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,5,315,⟨17998,0,(-3037),(-28028),0,690,0,0,0,0,0,0,916,1574,358,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,6,325,⟨0,3426,673,(-29044),0,292,699,0,0,0,80,0,496,1438,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,7,318,⟨0,(-2760),13838,(-11691),0,2184,0,0,0,0,538,0,514,2082,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,4,338,⟨(-5037),0,(-3558),(-11769),7101,0,0,1980,0,0,2170,0,666,510,0,410,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,5,296,⟨14279,272,(-5300),(-24473),285,748,0,0,0,0,192,0,736,1822,289,166,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,6,315,⟨22642,(-1458),0,(-54859),5018,416,2355,0,0,0,0,0,604,3176,0,1326,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,7,331,⟨0,2510,4366,(-46506),3519,0,2539,0,0,0,114,0,394,1154,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,8,302,⟨(-5277),(-35),14682,(-21323),0,0,0,0,0,0,1314,0,170,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,9,5986,⟨0,8329,0,0,0,0,0,0,0,0,0,0,136,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs0_0 : startPairs 9 0 2 (ordinary 9 2 plane0) 5 entries0 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs0_1 : startPairs 9 0 2 (ordinary 9 2 plane0) 5 (entries0.drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs0_2 : startPairs 9 0 2 (ordinary 9 2 plane0) 6 ((entries0.drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs0_3 : allPairs 9 0 2 (ordinary 9 2 plane0) (((entries0.drop 5).drop 5).drop 6) = true := by decide +kernel

lemma pairs0 : allPairs 9 0 2 (ordinary 9 2 plane0) entries0 = true :=
  combine_pairs 9 0 2 (ordinary 9 2 plane0) entries0 5 pairs0_0 (combine_pairs 9 0 2 (ordinary 9 2 plane0) (entries0.drop 5) 5 pairs0_1 (combine_pairs 9 0 2 (ordinary 9 2 plane0) ((entries0.drop 5).drop 5) 6 pairs0_2 (pairs0_3)))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds0_0 : (entries0.take 20).all (paidAt 9 97 99 0 2 plane0) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds0_1 : (entries0.drop 20).all (paidAt 9 97 99 0 2 plane0) = true := by decide +kernel

lemma funds0 : entries0.all (paidAt 9 97 99 0 2 plane0) = true :=
  combine_tests entries0 _ 20 funds0_0 (funds0_1)

lemma approved0 : regular 9 97 99 0 2 plane0 entries0 :=
  ⟨by decide +kernel,by decide +kernel,pairs0,funds0⟩

def plane1 : Plane := ⟨(-10203990),858904,4017197,415905,7⟩

def entries1 : List Entry :=
  [⟨0,3,1,4983,⟨0,(-859799),10815063,36536502,0,0,4671407,0,0,0,10751300,0,0,0,0,0,1098708⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,3,2,4984,⟨0,6011773,0,0,0,0,1777071,0,0,0,5681582,0,0,833062,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,1,4982,⟨(-5529145),(-8488592),27100591,24129256,11193570,0,0,35853023,0,0,11796132,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,2,4978,⟨0,0,8646173,5913289,981827,0,5297724,0,0,0,7712550,0,0,243910,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,3,5007,⟨0,218650,7907966,0,0,0,0,0,0,0,4267524,1131362,2173100,1231854,0,35038,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,1,4979,⟨(-74393985),(-9530745),44148862,10438748,15394732,0,0,0,0,0,12741612,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,2,4984,⟨(-57294147),(-3231377),23580960,(-3233339),17665163,0,0,0,11910577,0,7339262,0,0,2396422,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,3,4947,⟨0,411355,5396598,1243320,0,0,1345787,0,0,0,4781994,357312,677310,0,0,150040,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,4,4982,⟨20891564,(-2783891),5992353,0,0,0,0,0,0,0,3144024,0,2578460,1647226,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,2,4981,⟨(-70771321),599455,22208003,(-5602610),17119596,0,0,21796571,0,0,3724852,735289,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,3,4981,⟨(-50181074),9093936,(-195983),10648508,0,0,1346416,0,0,0,3760424,300556,425312,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,4,4980,⟨8903825,(-8737174),16347970,0,0,0,0,0,0,0,4238966,0,1980680,3028702,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,5,4976,⟨26187421,(-21248112),30720496,0,0,0,0,0,0,0,7342066,0,1364020,6695814,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,2,4980,⟨(-117665083),698907,32485825,(-10478748),6792559,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,3,4978,⟨(-90187672),7870478,10245243,(-6171624),11246530,0,0,0,6037325,0,2293510,130897,288956,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,4,4977,⟨(-8533779),(-4809695),11322924,(-4697239),0,0,0,0,0,0,3153288,0,1599120,1912872,0,186712,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,5,4972,⟨21317034,(-18350182),26230474,(-30098518),0,0,0,0,0,0,3818336,0,1440848,5875954,0,193236,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,6,4974,⟨24847839,(-39856760),66619747,0,0,0,0,0,0,0,11144678,0,591248,4924652,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,3,4968,⟨(-90542509),0,22999304,(-14177214),15358820,0,0,17411372,0,0,0,0,2015564,425816,0,88754,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,4,4982,⟨(-67436696),6884518,5113977,(-7309046),1682061,0,648209,0,0,0,1178984,0,1011920,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,5,4981,⟨18936986,(-17813712),23813732,(-44269960),0,0,0,0,0,0,419784,0,1411158,3528000,801322,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,6,4984,⟨63047881,(-44001611),56880059,(-74522339),0,0,0,0,0,0,4887634,0,863274,12593666,0,1060940,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,7,4999,⟨19141223,(-65336555),105650060,0,0,0,0,0,0,0,14717606,0,271456,8233020,2838296,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,3,4987,⟨(-70709132),(-17592751),47402927,(-22499715),9189935,0,0,0,0,0,0,0,4921636,1214690,0,294232,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,4,5004,⟨(-100758962),5063272,13398798,(-14089739),9699049,0,0,0,4778161,0,0,0,1085606,0,0,183366,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,5,4968,⟨(-28532178),(-7240045),16929462,(-31222392),0,242909,0,0,0,0,0,0,944796,2574330,97819,495098,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,6,4984,⟨42805515,(-30067364),34814246,(-95718293),0,357180,0,0,0,0,0,0,1007876,9980162,337331,3293390,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,7,4995,⟨68541918,(-49096199),55330232,(-139545987),3310200,0,0,0,0,0,2955456,0,921976,14192680,4190148,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,8,4986,⟨0,(-54320646),103295280,0,0,0,0,0,0,0,13178972,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,9,4981,⟨16125864,(-39454068),69886501,0,0,0,0,0,0,0,11544636,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs1_0 : startPairs 9 0 3 (ordinary 9 3 plane1) 4 entries1 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs1_1 : startPairs 9 0 3 (ordinary 9 3 plane1) 5 (entries1.drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs1_2 : startPairs 9 0 3 (ordinary 9 3 plane1) 5 ((entries1.drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs1_3 : startPairs 9 0 3 (ordinary 9 3 plane1) 7 (((entries1.drop 4).drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs1_4 : allPairs 9 0 3 (ordinary 9 3 plane1) ((((entries1.drop 4).drop 5).drop 5).drop 7) = true := by decide +kernel

lemma pairs1 : allPairs 9 0 3 (ordinary 9 3 plane1) entries1 = true :=
  combine_pairs 9 0 3 (ordinary 9 3 plane1) entries1 4 pairs1_0 (combine_pairs 9 0 3 (ordinary 9 3 plane1) (entries1.drop 4) 5 pairs1_1 (combine_pairs 9 0 3 (ordinary 9 3 plane1) ((entries1.drop 4).drop 5) 5 pairs1_2 (combine_pairs 9 0 3 (ordinary 9 3 plane1) (((entries1.drop 4).drop 5).drop 5) 7 pairs1_3 (pairs1_4))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds1 : entries1.all (paidAt 9 97 99 3 3 plane1) = true := by decide +kernel

lemma approved1 : regular 9 97 99 3 3 plane1 entries1 :=
  ⟨by decide +kernel,by decide +kernel,pairs1,funds1⟩

def plane2 : Plane := ⟨(-5636),7372,1531,121,8⟩

def entries2 : List Entry :=
  [⟨0,3,1,285,⟨0,(-2694),4648,30871,0,0,2143,0,430,0,4736,0,0,0,0,0,286⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,3,2,279,⟨0,0,2818,12568,0,0,1020,0,0,0,2076,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,1,285,⟨0,(-6526),11298,8957,4159,0,2197,8614,0,0,9606,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,2,279,⟨0,0,679,19741,0,0,2674,0,0,0,1486,124,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,3,267,⟨0,589,0,2188,0,1640,1,0,0,0,972,216,152,0,0,360,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,1,277,⟨(-9352),(-6977),14280,5787,943,22178,0,0,0,0,9456,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,2,280,⟨(-2328),(-2199),3565,14105,0,0,1518,0,0,0,2330,438,0,0,0,0,526⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,3,281,⟨0,201,0,2517,0,919,715,0,0,0,1506,84,0,0,0,238,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,4,273,⟨0,0,0,0,0,0,0,0,0,0,552,181,316,0,537,132,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,2,280,⟨(-14908),(-867),4274,0,7049,1973,0,8806,0,0,2278,455,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,3,283,⟨4240,(-168),(-527),5746,0,0,1834,0,0,0,1776,9,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,4,276,⟨3772,0,0,0,0,594,317,0,0,0,916,0,562,270,143,92,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,5,283,⟨0,440,0,0,0,0,0,0,0,0,614,0,284,0,838,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,2,269,⟨(-17204),(-390),2871,(-4460),0,5073,0,0,0,0,140,1319,0,236,0,34,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,3,276,⟨(-10998),600,558,811,3376,0,507,0,3608,0,1514,29,648,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,4,282,⟨1769,0,(-437),(-148),0,0,450,0,0,0,996,44,406,982,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,5,276,⟨2140,185,554,(-10180),0,371,0,0,0,0,684,0,386,1272,0,374,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,6,288,⟨(-1359),0,3107,0,0,0,0,0,0,0,792,0,186,1872,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,3,293,⟨(-7796),0,0,(-4084),6123,786,0,8057,0,0,0,215,1300,22,0,38,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,4,271,⟨0,973,(-3404),(-7350),0,0,0,0,0,0,0,73,434,1614,6,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,5,290,⟨18393,(-2101),(-2721),(-32290),668,0,104,0,0,0,0,0,476,2402,78,2060,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,6,278,⟨2712,690,0,(-40054),0,0,2173,0,0,0,76,0,178,2278,207,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,7,277,⟨(-10730),0,7407,(-37012),0,0,306,0,0,0,944,0,148,970,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,8,283,⟨0,2076,3661,0,0,0,0,0,0,0,1004,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,3,281,⟨0,(-2511),1718,(-7271),0,3957,0,0,0,0,0,0,3188,0,0,122,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,4,284,⟨0,(-1675),(-912),(-11314),6068,0,0,0,1676,0,0,0,896,1318,162,106,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,5,278,⟨13588,(-1371),(-2920),(-22385),219,11,645,0,0,0,0,0,406,1552,318,500,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,6,289,⟨13239,(-1314),(-1439),(-47207),3916,0,432,0,0,0,0,0,232,2402,1085,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,7,271,⟨0,122,2727,(-57132),0,0,7149,0,0,0,0,0,194,2576,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs2_0 : startPairs 8 0 3 (ordinary 8 3 plane2) 5 entries2 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs2_1 : startPairs 8 0 3 (ordinary 8 3 plane2) 5 (entries2.drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs2_2 : startPairs 8 0 3 (ordinary 8 3 plane2) 6 ((entries2.drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs2_3 : allPairs 8 0 3 (ordinary 8 3 plane2) (((entries2.drop 5).drop 5).drop 6) = true := by decide +kernel

lemma pairs2 : allPairs 8 0 3 (ordinary 8 3 plane2) entries2 = true :=
  combine_pairs 8 0 3 (ordinary 8 3 plane2) entries2 5 pairs2_0 (combine_pairs 8 0 3 (ordinary 8 3 plane2) (entries2.drop 5) 5 pairs2_1 (combine_pairs 8 0 3 (ordinary 8 3 plane2) ((entries2.drop 5).drop 5) 6 pairs2_2 (pairs2_3)))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds2_0 : (entries2.take 15).all (paidAt 8 97 99 0 3 plane2) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds2_1 : (entries2.drop 15).all (paidAt 8 97 99 0 3 plane2) = true := by decide +kernel

lemma funds2 : entries2.all (paidAt 8 97 99 0 3 plane2) = true :=
  combine_tests entries2 _ 15 funds2_0 (funds2_1)

lemma approved2 : regular 8 97 99 0 3 plane2 entries2 :=
  ⟨by decide +kernel,by decide +kernel,pairs2,funds2⟩

def plane3 : Plane := ⟨(-351860),445886,0,7715,8⟩

def entries3 : List Entry :=
  [⟨0,3,1,4366,⟨48089,(-170167),291144,1945212,0,0,7345,737196,0,0,120034,0,0,0,0,0,54642⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,3,2,4373,⟨0,(-36081),333447,108719,0,0,0,0,0,0,58062,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,1,4366,⟨380561,(-781388),1147586,1371766,296041,0,0,857309,132515,0,220318,0,0,0,0,0,151896⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,2,4376,⟨39022,169891,(-258350),1643052,0,0,0,0,0,0,78676,15453,0,8368,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,3,4331,⟨0,0,70138,8835,0,0,0,0,0,0,56680,8337,79346,0,17131,3986,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,1,4376,⟨(-536930),(-1018975),1781046,426008,883805,0,0,1129585,0,0,489084,0,0,94522,0,0,9532⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,2,4371,⟨(-6097),(-219102),333202,807005,0,0,41554,660866,0,0,139068,6328,0,0,0,0,59736⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,3,4372,⟨0,0,0,0,0,0,0,0,0,0,34398,16300,33808,0,15068,4440,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,4,4371,⟨0,(-112761),281618,0,0,0,0,0,0,0,160644,0,44946,143416,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,1,4373,⟨(-597457),(-1042373),1841178,349758,922738,0,0,0,0,0,464052,0,0,58590,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,2,4374,⟨(-508776),(-335088),591676,242942,343153,0,0,652600,141569,0,108934,8990,0,38080,0,0,29642⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,3,4373,⟨(-292499),280849,(-415979),482100,0,0,0,0,0,0,27488,2249,38736,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,4,4368,⟨63545,(-119408),241910,(-155179),0,0,0,0,0,0,112540,0,39342,117954,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,5,4374,⟨0,(-679266),1311479,0,0,0,0,0,0,0,284886,0,15148,224586,0,2364,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,2,4366,⟨(-889512),(-540794),987954,(-6145),629624,0,0,530678,0,0,125156,0,0,75460,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,3,4374,⟨(-420565),54331,(-45973),148452,12002,0,59388,277260,0,0,91414,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,4,4363,⟨0,43102,(-85636),(-104903),0,0,0,0,0,0,74742,0,28018,52954,0,8762,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,5,4362,⟨221212,(-326964),590883,(-1130207),0,0,0,0,0,0,138984,0,21708,170844,0,6998,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,6,4360,⟨0,(-1063697),2080370,0,0,0,0,0,0,0,368998,0,4308,244126,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,2,4373,⟨(-1003044),(-849066),1463279,(-97137),678373,0,0,0,0,0,101854,10772,0,122718,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,3,4369,⟨(-643464),(-137101),256575,(-33749),272149,15929,44188,423079,0,0,83514,0,0,23528,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,4,4374,⟨(-582879),350464,(-539483),(-349758),0,0,0,0,0,0,0,0,23952,5004,5142,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,5,4365,⟨720420,(-32512),(-172073),(-1677038),0,0,0,0,0,0,0,0,31492,108022,10863,67094,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,6,4371,⟨872447,(-631583),686894,(-3570497),114142,0,0,0,0,0,88446,0,21104,371362,109255,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,7,4372,⟨0,(-1368547),2696402,(-251298),0,0,0,0,0,0,406222,0,5080,260514,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,8,4372,⟨0,(-1212361),2785828,0,0,0,0,0,0,0,445530,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,3,4364,⟨(-139865),(-404463),504351,(-205563),310590,6826,38933,355578,0,0,18020,0,51450,52400,0,3610,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,4,4383,⟨0,(-31665),(-214661),(-776375),241591,83537,0,316433,0,0,0,0,35948,28338,25613,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,5,4363,⟨141460,153581,(-430100),(-1509766),175711,9142,0,0,0,0,0,0,20976,44032,24847,39876,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,6,4367,⟨932079,(-215933),0,(-3118998),84125,0,53061,0,0,0,0,0,25216,169800,122933,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,7,4389,⟨1044329,(-944036),1287637,(-3839520),0,0,116434,0,0,0,156372,0,18744,574474,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs3_0 : startPairs 8 0 4 (ordinary 8 4 plane3) 4 entries3 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs3_1 : startPairs 8 0 4 (ordinary 8 4 plane3) 5 (entries3.drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs3_2 : startPairs 8 0 4 (ordinary 8 4 plane3) 6 ((entries3.drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs3_3 : startPairs 8 0 4 (ordinary 8 4 plane3) 10 (((entries3.drop 4).drop 5).drop 6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs3_4 : allPairs 8 0 4 (ordinary 8 4 plane3) ((((entries3.drop 4).drop 5).drop 6).drop 10) = true := by decide +kernel

lemma pairs3 : allPairs 8 0 4 (ordinary 8 4 plane3) entries3 = true :=
  combine_pairs 8 0 4 (ordinary 8 4 plane3) entries3 4 pairs3_0 (combine_pairs 8 0 4 (ordinary 8 4 plane3) (entries3.drop 4) 5 pairs3_1 (combine_pairs 8 0 4 (ordinary 8 4 plane3) ((entries3.drop 4).drop 5) 6 pairs3_2 (combine_pairs 8 0 4 (ordinary 8 4 plane3) (((entries3.drop 4).drop 5).drop 6) 10 pairs3_3 (pairs3_4))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds3 : entries3.all (paidAt 8 97 98 4 4 plane3) = true := by decide +kernel

lemma approved3 : regular 8 97 98 4 4 plane3 entries3 :=
  ⟨by decide +kernel,by decide +kernel,pairs3,funds3⟩

def plane4 : Plane := ⟨(-49838),74490,0,671,8⟩

def entries4 : List Entry :=
  [⟨0,3,1,279,⟨41079,(-37612),46502,328145,0,0,2146,74759,0,0,14140,0,0,0,0,0,7704⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,3,2,285,⟨0,0,23963,145390,0,0,4304,0,0,0,8360,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,1,290,⟨78016,(-109563),146597,178675,29024,0,0,105784,33107,0,33400,0,0,0,0,0,18686⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,2,286,⟨15459,11538,(-22786),225294,0,0,7711,0,0,0,7920,1527,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,3,261,⟨0,1240,472,0,0,0,0,0,0,0,15758,0,5058,0,0,3958,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,1,280,⟨(-5615),(-100999),153085,80392,72947,0,0,117138,0,0,56276,0,0,4266,0,0,3586⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,2,276,⟨26363,(-31515),32289,135543,0,0,0,80196,0,15188,12878,2466,0,0,0,0,8748⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,3,302,⟨0,0,(-117),24555,0,0,3588,0,0,0,15062,0,0,0,1325,548,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,4,279,⟨0,0,0,0,0,0,0,0,0,0,13884,0,2772,0,5131,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,1,281,⟨0,(-103571),153778,47312,81952,0,0,0,0,0,56814,0,0,1696,0,0,1800⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,2,280,⟨(-15306),(-35431),40780,64765,24633,0,0,62253,19477,0,9574,3115,0,0,0,0,8076⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,3,287,⟨0,28593,(-53560),66314,0,0,5280,0,0,0,3378,500,1726,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,4,297,⟨0,3716,0,0,0,0,0,0,0,0,10802,0,2148,6378,963,550,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,5,287,⟨0,(-22051),52552,0,0,0,0,0,0,0,11194,0,3108,26380,0,1030,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,2,283,⟨(-48886),(-30539),38100,(-5294),61183,0,0,61681,0,0,11966,928,0,1752,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,3,290,⟨94,10305,(-31481),30474,0,0,7403,23203,0,0,9066,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,4,283,⟨0,17599,(-32411),0,0,0,0,0,0,0,4942,1282,1176,7192,0,142,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,5,292,⟨1547,0,11153,(-111811),0,0,0,0,0,0,9892,0,2220,15686,0,2252,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,6,297,⟨0,(-72666),150302,0,0,0,0,0,0,0,30362,0,912,32058,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,2,281,⟨(-72357),(-46350),59506,(-19014),59665,0,0,0,0,0,6404,3126,0,5018,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,3,302,⟨(-46320),493,(-14184),(-3092),29037,0,7631,32340,6492,0,9234,0,1610,0,0,8,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,4,287,⟨(-14507),42142,(-82216),(-32917),0,0,0,0,0,0,0,0,2464,4894,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,5,281,⟨83101,16391,(-56432),(-202672),0,0,0,0,0,0,0,0,2962,13046,979,10248,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,6,285,⟨49209,0,(-30061),(-436506),0,0,0,0,0,0,312,0,2214,30056,16357,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,7,284,⟨(-75512),(-82874),198095,(-116991),0,0,0,0,0,0,35564,0,600,32744,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,8,280,⟨0,(-86023),240286,0,0,0,0,0,0,0,39492,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,3,296,⟨(-10397),(-21771),0,(-20744),52016,0,0,54555,0,0,2206,222,8200,3194,0,440,1320⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,4,292,⟨80143,2831,(-62881),(-99314),27735,2255,0,32628,0,0,0,0,5414,3946,3224,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,5,281,⟨67937,28609,(-82908),(-180982),14895,311,0,0,0,0,0,0,2178,12030,0,10348,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,6,293,⟨74364,12202,(-49232),(-360167),2459,0,11423,0,0,0,0,0,2294,17554,12063,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,7,267,⟨(-50086),(-49939),131638,(-444280),0,0,85886,0,0,0,26826,0,604,23478,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs4_0 : startPairs 8 0 4 (ordinary 8 4 plane4) 4 entries4 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs4_1 : startPairs 8 0 4 (ordinary 8 4 plane4) 5 (entries4.drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs4_2 : startPairs 8 0 4 (ordinary 8 4 plane4) 6 ((entries4.drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs4_3 : startPairs 8 0 4 (ordinary 8 4 plane4) 10 (((entries4.drop 4).drop 5).drop 6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs4_4 : allPairs 8 0 4 (ordinary 8 4 plane4) ((((entries4.drop 4).drop 5).drop 6).drop 10) = true := by decide +kernel

lemma pairs4 : allPairs 8 0 4 (ordinary 8 4 plane4) entries4 = true :=
  combine_pairs 8 0 4 (ordinary 8 4 plane4) entries4 4 pairs4_0 (combine_pairs 8 0 4 (ordinary 8 4 plane4) (entries4.drop 4) 5 pairs4_1 (combine_pairs 8 0 4 (ordinary 8 4 plane4) ((entries4.drop 4).drop 5) 6 pairs4_2 (combine_pairs 8 0 4 (ordinary 8 4 plane4) (((entries4.drop 4).drop 5).drop 6) 10 pairs4_3 (pairs4_4))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds4 : entries4.all (paidAt 8 99 99 4 4 plane4) = true := by decide +kernel

lemma approved4 : regular 8 99 99 4 4 plane4 entries4 :=
  ⟨by decide +kernel,by decide +kernel,pairs4,funds4⟩

def plane5 : Plane := ⟨(-184468),311634,0,10436,7⟩
def scheme5 : Scheme := ⟨0,false,0,0,0,0,0⟩

def entries5 : List Entry :=
  [⟨0,3,1,322,⟨0,(-122096),267765,98888,0,0,0,0,0,0,105682,0,0,0,0,0,0⟩,⟨22474,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,3,2,290,⟨0,45825,0,0,0,0,0,0,0,0,4006,40626,0,0,2086,0,0⟩,⟨0,0,0,0,0,22146,0,0,0,0⟩⟩,
   ⟨0,4,1,318,⟨0,(-230358),361702,359128,0,0,0,0,0,0,203892,0,0,0,0,0,33814⟩,⟨32665,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,2,318,⟨0,0,77028,0,0,0,0,0,0,0,54300,16609,0,0,0,0,0⟩,⟨3828,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,3,333,⟨0,41219,0,0,0,0,0,0,0,0,0,20113,38002,0,519,3530,0⟩,⟨0,0,0,0,0,73832,0,0,0,0⟩⟩,
   ⟨0,5,1,316,⟨16930,(-235897),319085,410723,0,0,0,0,0,0,89294,0,0,0,0,0,45402⟩,⟨11862,0,0,0,0,49252,0,0,0,0⟩⟩,
   ⟨0,5,2,319,⟨0,(-42898),105218,36674,0,0,0,0,0,0,85434,0,0,0,0,0,0⟩,⟨12078,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,3,319,⟨0,50036,6390,0,0,0,0,0,0,0,1060,22757,23412,0,0,0,0⟩,⟨0,0,0,0,0,14286,0,0,0,0⟩⟩,
   ⟨0,5,4,295,⟨0,31828,0,0,0,0,0,0,0,0,0,0,39462,0,8122,1118,0⟩,⟨3794,0,0,0,0,74461,0,0,0,0⟩⟩,
   ⟨0,6,1,321,⟨0,(-171587),230016,81172,0,0,0,0,0,0,115762,0,0,0,0,0,0⟩,⟨25355,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,2,316,⟨(-40886),(-105445),151090,0,0,0,0,0,0,0,58158,20396,0,24054,0,0,0⟩,⟨13765,0,0,0,0,26050,0,0,0,0⟩⟩,
   ⟨0,6,3,322,⟨(-60627),(-31312),119985,1507,0,0,0,0,0,0,65654,10252,11054,1798,0,0,0⟩,⟨11758,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,4,320,⟨0,39284,0,0,0,0,0,0,0,0,25240,5256,21580,0,0,0,0⟩,⟨8639,0,0,0,0,106527,0,0,0,0⟩⟩,
   ⟨0,6,5,315,⟨0,22449,0,0,0,0,0,0,0,0,0,0,19844,642,13125,0,0⟩,⟨2459,0,0,0,0,138077,0,0,0,0⟩⟩,
   ⟨0,7,2,308,⟨(-136508),(-50615),41321,35132,0,0,0,0,0,0,43660,0,0,7358,0,0,0⟩,⟨11979,0,0,0,0,65862,0,0,0,0⟩⟩,
   ⟨0,7,3,316,⟨(-184267),26431,5049,(-43711),0,0,0,0,0,0,42804,6183,8584,0,0,0,0⟩,⟨10250,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,4,312,⟨0,22543,0,0,0,0,0,0,0,0,37214,5569,11138,5100,0,0,0⟩,⟨4892,0,0,0,0,73006,0,0,0,0⟩⟩,
   ⟨0,7,5,320,⟨0,30837,0,0,0,0,0,0,0,0,21860,0,14978,20708,0,0,0⟩,⟨3850,0,0,0,0,133799,0,0,0,0⟩⟩,
   ⟨0,7,6,324,⟨0,63877,0,0,0,0,0,0,0,0,0,0,11692,7986,1531,0,0⟩,⟨0,0,0,0,0,150586,0,0,0,0⟩⟩,
   ⟨0,8,2,321,⟨0,(-76396),44223,(-26720),0,0,0,0,0,0,14288,14142,0,0,0,0,0⟩,⟨11802,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,3,321,⟨(-239545),21654,(-15369),(-81758),0,0,0,0,0,0,33858,0,20440,2118,0,0,0⟩,⟨12981,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,4,320,⟨(-14593),47088,(-44298),(-215143),0,0,0,0,0,0,18802,4254,20146,5540,0,0,0⟩,⟨8619,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,5,322,⟨600357,(-9374),(-17135),(-578878),0,0,0,0,0,0,0,0,22042,24354,0,72,0⟩,⟨6155,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,6,315,⟨131151,(-321859),415822,(-555486),0,0,0,0,0,0,70072,0,2066,138198,0,8760,0⟩,⟨26431,0,0,0,0,309478,0,0,0,0⟩⟩,
   ⟨0,8,7,340,⟨0,5573,0,0,0,0,0,0,0,0,13268,0,3856,21596,3584,0,0⟩,⟨2993,0,0,0,0,311401,0,0,0,0⟩⟩,
   ⟨0,9,3,340,⟨0,(-46692),0,(-96672),0,0,0,0,0,0,20752,0,22868,4336,0,1052,282⟩,⟨14942,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,4,343,⟨(-123712),37572,(-51371),(-192709),0,0,0,0,0,0,27296,0,17484,0,0,1976,0⟩,⟨14324,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,5,305,⟨413969,(-20950),(-22578),(-590307),0,0,0,0,0,0,1648,0,19946,12586,6944,0,0⟩,⟨12789,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,6,319,⟨1571997,(-508294),510198,(-1858599),0,0,0,0,0,0,10098,0,22972,189532,556,46042,0⟩,⟨45822,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,7,313,⟨0,(-652394),794674,(-779156),0,0,0,0,0,0,125288,0,0,210580,52234,0,0⟩,⟨55768,0,0,0,0,437152,0,0,0,0⟩⟩,
   ⟨0,9,8,314,⟨0,0,0,0,0,0,0,0,0,0,27700,0,0,19180,0,0,0⟩,⟨1620,0,0,0,0,353491,0,0,0,0⟩⟩,
   ⟨0,9,9,313,⟨0,217750,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_0 : startPairs 9 0 4 (boosted 9 4 plane5 scheme5) 4 entries5 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_1 : startPairs 9 0 4 (boosted 9 4 plane5 scheme5) 4 (entries5.drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_2 : startPairs 9 0 4 (boosted 9 4 plane5 scheme5) 5 ((entries5.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_3 : startPairs 9 0 4 (boosted 9 4 plane5 scheme5) 5 (((entries5.drop 4).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_4 : startPairs 9 0 4 (boosted 9 4 plane5 scheme5) 11 ((((entries5.drop 4).drop 4).drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_5 : allPairs 9 0 4 (boosted 9 4 plane5 scheme5) (((((entries5.drop 4).drop 4).drop 5).drop 5).drop 11) = true := by decide +kernel

lemma pairs5 : allPairs 9 0 4 (boosted 9 4 plane5 scheme5) entries5 = true :=
  combine_pairs 9 0 4 (boosted 9 4 plane5 scheme5) entries5 4 pairs5_0 (combine_pairs 9 0 4 (boosted 9 4 plane5 scheme5) (entries5.drop 4) 4 pairs5_1 (combine_pairs 9 0 4 (boosted 9 4 plane5 scheme5) ((entries5.drop 4).drop 4) 5 pairs5_2 (combine_pairs 9 0 4 (boosted 9 4 plane5 scheme5) (((entries5.drop 4).drop 4).drop 5) 5 pairs5_3 (combine_pairs 9 0 4 (boosted 9 4 plane5 scheme5) ((((entries5.drop 4).drop 4).drop 5).drop 5) 11 pairs5_4 (pairs5_5)))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds5 : entries5.all (paidRange 9 97 99 4 plane5 scheme5) = true := by decide +kernel

lemma approved5 : sharpened 9 97 99 4 plane5 scheme5 entries5 :=
  ⟨by decide +kernel,by decide +kernel,pairs5,funds5⟩

def plane6 : Plane := ⟨(-1358423),1507545,0,33418,8⟩
def scheme6 : Scheme := ⟨0,false,0,0,0,0,0⟩

def entries6 : List Entry :=
  [⟨0,3,1,4365,⟨0,(-208220),445490,8946373,0,0,0,0,558371,0,545386,0,0,0,0,0,171728⟩,⟨447426,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,3,2,4360,⟨0,276338,532036,2802122,0,0,0,0,0,0,400172,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,1,4362,⟨1605236,(-1740582),2481539,5234249,0,0,0,1214154,0,0,1141030,0,0,0,0,0,400000⟩,⟨288297,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,2,4403,⟨0,193866,0,5267377,0,0,0,0,0,0,509468,0,0,107504,0,1336,0⟩,⟨215,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,3,4352,⟨0,220765,0,0,0,0,0,0,0,0,289490,70243,44488,0,46416,25302,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,1,4367,⟨(-617004),(-915192),1455343,3171344,0,0,0,2027889,0,0,1190808,0,0,0,0,0,188758⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,2,4364,⟨62374,(-954303),1492952,3643842,0,0,0,0,978149,0,628196,42549,0,0,0,0,282904⟩,⟨394649,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,3,4358,⟨0,0,0,0,0,0,0,0,0,0,303514,68400,0,0,68003,8394,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,4,4366,⟨0,147446,0,0,0,0,0,0,0,0,187346,18471,122038,0,114150,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,1,4357,⟨0,(-1329694),1997655,2232734,0,0,0,513890,0,0,1811794,0,0,11040,0,0,0⟩,⟨410760,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,2,4360,⟨(-4286882),666357,(-217143),650544,0,0,0,650544,0,0,90808,131134,0,0,0,0,0⟩,⟨36242,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,3,4374,⟨0,(-75107),0,0,0,0,0,0,0,0,379304,0,43534,4786,28512,26826,0⟩,⟨271111,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,4,4379,⟨0,189671,0,0,0,0,0,0,0,0,165836,0,148700,161420,18366,0,0⟩,⟨184199,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,5,4364,⟨0,361831,0,0,0,0,0,0,0,0,150788,0,58220,0,99292,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,1,4368,⟨(-80935),(-2121326),3166823,1322911,1525422,0,0,0,0,0,2262462,0,0,30158,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,2,4359,⟨(-2716361),(-198815),617957,(-175797),783299,0,0,1490727,0,0,269592,120427,0,36100,0,0,0⟩,⟨109330,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,3,4365,⟨(-4015858),759753,(-480355),36330,0,0,0,0,33621,0,232948,0,0,10288,0,0,0⟩,⟨314175,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,4,4372,⟨0,6766,0,0,0,0,0,0,0,0,142378,0,142028,238638,5446,0,0⟩,⟨224074,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,5,4361,⟨778980,0,370584,(-399828),0,0,0,0,0,0,159450,0,81792,167760,0,0,0⟩,⟨70738,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,6,4351,⟨0,474894,294768,0,0,0,0,0,0,0,78032,0,35414,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,2,4363,⟨0,(-739740),802991,(-836716),885933,0,0,0,0,0,193054,60792,0,0,0,0,0⟩,⟨184,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,3,4365,⟨(-5155429),796837,(-478104),(-1009760),554058,0,0,637145,0,0,0,23745,99080,0,0,0,0⟩,⟨58344,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,4,4368,⟨(-888015),(-102527),(-218019),(-2942229),0,0,0,0,0,0,0,0,163150,161998,88053,0,0⟩,⟨418447,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,5,4361,⟨6065794,(-2086322),1513445,(-7953936),0,0,0,0,0,0,0,0,159776,585590,189259,39254,0⟩,⟨1032480,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,6,4372,⟨1361981,(-494114),472469,(-7432997),0,0,0,0,0,0,324642,0,6562,566286,264068,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,7,4377,⟨0,(-310550),1821092,0,0,0,0,0,0,0,281416,0,21744,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,8,494898,⟨0,807375,0,0,0,0,0,0,0,0,0,0,12984,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,2,4364,⟨0,(-1442300),1761033,(-802679),1479312,0,0,0,0,0,23558,222839,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,3,4361,⟨(-2747036),(-315758),463289,(-1720099),0,0,0,0,0,0,0,0,279126,133238,0,0,0⟩,⟨1239275,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,4,4364,⟨0,(-869587),512838,(-3936406),0,0,0,0,0,0,0,0,231794,309572,90513,0,0⟩,⟨794385,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,5,4362,⟨3075992,(-1214832),598119,(-7029920),158060,0,0,0,0,0,0,0,122368,301812,192217,104080,0⟩,⟨786046,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,6,4370,⟨3319504,(-948395),71681,(-13592248),1045533,0,0,0,0,0,0,0,61484,629744,538950,0,0⟩,⟨582659,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,7,4343,⟨134482,0,156425,(-15021445),1730027,0,0,0,0,0,32180,0,46230,901302,0,0,0⟩,⟨105787,0,0,0,0,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs6_0 : startPairs 8 0 5 (boosted 8 5 plane6 scheme6) 4 entries6 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs6_1 : startPairs 8 0 5 (boosted 8 5 plane6 scheme6) 4 (entries6.drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs6_2 : startPairs 8 0 5 (boosted 8 5 plane6 scheme6) 5 ((entries6.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs6_3 : startPairs 8 0 5 (boosted 8 5 plane6 scheme6) 6 (((entries6.drop 4).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs6_4 : allPairs 8 0 5 (boosted 8 5 plane6 scheme6) ((((entries6.drop 4).drop 4).drop 5).drop 6) = true := by decide +kernel

lemma pairs6 : allPairs 8 0 5 (boosted 8 5 plane6 scheme6) entries6 = true :=
  combine_pairs 8 0 5 (boosted 8 5 plane6 scheme6) entries6 4 pairs6_0 (combine_pairs 8 0 5 (boosted 8 5 plane6 scheme6) (entries6.drop 4) 4 pairs6_1 (combine_pairs 8 0 5 (boosted 8 5 plane6 scheme6) ((entries6.drop 4).drop 4) 5 pairs6_2 (combine_pairs 8 0 5 (boosted 8 5 plane6 scheme6) (((entries6.drop 4).drop 4).drop 5) 6 pairs6_3 (pairs6_4))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds6 : entries6.all (paidRange 8 97 99 5 plane6 scheme6) = true := by decide +kernel

lemma approved6 : sharpened 8 97 99 5 plane6 scheme6 entries6 :=
  ⟨by decide +kernel,by decide +kernel,pairs6,funds6⟩

def plane7 : Plane := ⟨(-110581),164269,0,2331,8⟩
def scheme7 : Scheme := ⟨1,false,0,0,0,0,0⟩

def entries7 : List Entry :=
  [⟨0,3,1,266,⟨0,(-5455),22191,356179,0,0,0,0,0,0,21582,0,0,0,0,0,0⟩,⟨1857,0,0,5654,0,0,0,0,0,0⟩⟩,
   ⟨0,3,2,266,⟨0,0,67496,262631,0,0,0,0,0,0,18218,0,0,0,0,0,0⟩,⟨0,374,0,6219,0,0,0,0,0,0⟩⟩,
   ⟨0,4,1,275,⟨297291,(-211250),241945,438242,0,0,0,0,19906,0,31052,0,0,0,0,0,39074⟩,⟨0,3868,0,0,16904,0,0,0,0,0⟩⟩,
   ⟨0,4,2,294,⟨0,0,27421,369029,0,0,0,0,0,0,24908,0,0,0,0,12,0⟩,⟨0,1297,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,4,3,268,⟨0,0,0,0,0,0,0,0,0,0,21838,1346,0,0,5700,2678,0⟩,⟨0,2,0,0,4000,0,0,0,0,0⟩⟩,
   ⟨0,5,1,265,⟨84270,(-147973),156188,391148,0,0,0,0,0,0,17384,0,0,0,0,0,28144⟩,⟨0,0,43131,0,23783,0,0,0,0,0⟩⟩,
   ⟨0,5,2,271,⟨75500,(-81510),115358,178968,0,0,0,0,2264,0,35494,3954,0,0,0,0,14988⟩,⟨0,2709,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,3,285,⟨0,0,0,0,0,0,0,0,0,0,8644,5461,0,0,4892,0,0⟩,⟨0,776,0,0,2090,0,0,0,0,0⟩⟩,
   ⟨0,5,4,250,⟨0,0,0,0,0,0,0,0,0,0,0,8602,0,0,11241,0,0⟩,⟨0,317,0,0,4359,0,0,0,0,0⟩⟩,
   ⟨0,6,1,270,⟨30074,(-95731),104384,80821,53255,0,0,0,0,0,73398,0,0,0,0,0,0⟩,⟨0,0,40030,0,6289,0,0,0,0,0⟩⟩,
   ⟨0,6,2,274,⟨(-80339),11135,(-21358),0,0,2057,0,0,0,0,6080,8478,0,0,0,0,0⟩,⟨0,1406,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,3,296,⟨0,(-13625),0,0,0,0,0,0,0,0,24496,0,14846,0,4160,0,0⟩,⟨3305,106,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,4,264,⟨0,0,0,0,0,0,0,0,0,0,22192,5,5598,0,7503,0,0⟩,⟨0,789,0,0,2523,0,0,0,0,0⟩⟩,
   ⟨0,6,5,265,⟨0,0,0,0,0,0,0,0,0,0,13866,0,0,11648,8901,0,0⟩,⟨0,1376,0,0,14175,0,0,0,0,0⟩⟩,
   ⟨0,7,1,274,⟨0,(-121020),114607,141645,64614,0,0,155313,0,0,72196,0,0,0,0,0,0⟩,⟨0,0,0,0,18860,0,0,0,0,0⟩⟩,
   ⟨0,7,2,265,⟨(-90507),17218,(-63770),(-12971),3660,0,0,0,0,0,0,4939,0,0,0,0,0⟩,⟨0,1185,0,0,3415,0,0,0,0,0⟩⟩,
   ⟨0,7,3,265,⟨(-130602),61215,(-94631),(-3512),0,0,0,0,0,0,8426,552,6410,0,0,0,0⟩,⟨712,381,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,4,273,⟨0,(-5045),0,(-11163),0,0,0,0,0,0,19202,0,6864,26920,0,246,0⟩,⟨2438,0,0,0,790,0,0,0,0,0⟩⟩,
   ⟨0,7,5,266,⟨0,0,0,0,0,0,0,0,0,0,26326,0,0,21856,2743,3162,0⟩,⟨722,34,0,0,8596,0,0,0,0,0⟩⟩,
   ⟨0,7,6,278,⟨0,0,0,0,0,0,0,0,0,0,23448,0,0,29816,8147,0,0⟩,⟨0,152,0,0,15664,0,0,0,0,0⟩⟩,
   ⟨0,8,1,273,⟨(-27043),(-238240),327167,128186,0,0,0,0,0,0,178694,0,0,0,0,0,0⟩,⟨17010,0,0,995,6429,0,0,0,0,0⟩⟩,
   ⟨0,8,2,267,⟨26586,(-119755),100034,(-15516),89941,0,0,0,0,0,16796,0,0,21458,0,0,0⟩,⟨0,0,32873,0,7428,0,0,0,0,0⟩⟩,
   ⟨0,8,3,279,⟨(-136742),64082,(-127252),(-60474),17651,0,0,0,0,0,2192,874,4982,0,0,0,0⟩,⟨0,775,0,0,1005,0,0,0,0,0⟩⟩,
   ⟨0,8,4,258,⟨(-61882),51482,(-122238),(-180139),0,0,0,0,0,0,0,0,8402,8542,4308,0,0⟩,⟨1353,219,0,5499,993,0,0,0,0,0⟩⟩,
   ⟨0,8,5,270,⟨124910,(-23342),(-16002),(-444687),0,0,0,0,0,0,0,0,9632,35850,7904,7794,0⟩,⟨0,2456,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,6,286,⟨36381,(-242744),397759,(-278935),4602,0,0,0,0,0,78606,0,0,89048,10398,0,0⟩,⟨10,5289,0,0,3611,0,0,0,0,0⟩⟩,
   ⟨0,8,7,272,⟨0,0,0,0,0,0,0,0,0,0,34716,0,0,61670,0,0,0⟩,⟨0,0,0,0,12004,0,0,0,0,0⟩⟩,
   ⟨0,8,8,271,⟨0,0,0,0,0,0,0,0,0,0,16900,4271,0,0,0,0,0⟩,⟨0,0,0,0,23917,0,0,0,0,0⟩⟩,
   ⟨0,9,2,261,⟨0,(-209194),257827,(-84637),76382,0,0,497,0,0,22642,11705,0,24948,0,0,0⟩,⟨11369,0,0,0,927,0,0,0,0,0⟩⟩,
   ⟨0,9,3,273,⟨(-13530),(-63425),0,(-27430),54033,0,0,0,0,0,13744,0,1008,24254,0,0,0⟩,⟨1597,299,19482,0,8114,0,0,0,0,0⟩⟩,
   ⟨0,9,4,256,⟨0,28200,(-126602),(-212688),1360,0,0,0,0,0,0,0,9040,19352,1507,0,0⟩,⟨2935,0,0,13535,1970,0,0,0,0,0⟩⟩,
   ⟨0,9,5,277,⟨99957,10291,(-96238),(-353862),14812,0,0,0,0,0,0,0,6972,30650,4946,8546,0⟩,⟨1812,878,0,0,2654,0,0,0,0,0⟩⟩,
   ⟨0,9,6,258,⟨689945,(-42982),(-355621),(-1176891),132022,0,0,0,0,0,0,0,0,23300,92826,0,0⟩,⟨0,0,0,0,29949,0,0,0,0,0⟩⟩,
   ⟨0,9,7,269,⟨0,(-5904),0,(-452283),0,0,0,0,0,0,31140,0,0,71084,0,0,0⟩,⟨0,776,0,0,9530,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs7_0 : startPairs 8 0 6 (boosted 8 6 plane7 scheme7) 4 entries7 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs7_1 : startPairs 8 0 6 (boosted 8 6 plane7 scheme7) 4 (entries7.drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs7_2 : startPairs 8 0 6 (boosted 8 6 plane7 scheme7) 4 ((entries7.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs7_3 : startPairs 8 0 6 (boosted 8 6 plane7 scheme7) 6 (((entries7.drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs7_4 : startPairs 8 0 6 (boosted 8 6 plane7 scheme7) 11 ((((entries7.drop 4).drop 4).drop 4).drop 6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs7_5 : allPairs 8 0 6 (boosted 8 6 plane7 scheme7) (((((entries7.drop 4).drop 4).drop 4).drop 6).drop 11) = true := by decide +kernel

lemma pairs7 : allPairs 8 0 6 (boosted 8 6 plane7 scheme7) entries7 = true :=
  combine_pairs 8 0 6 (boosted 8 6 plane7 scheme7) entries7 4 pairs7_0 (combine_pairs 8 0 6 (boosted 8 6 plane7 scheme7) (entries7.drop 4) 4 pairs7_1 (combine_pairs 8 0 6 (boosted 8 6 plane7 scheme7) ((entries7.drop 4).drop 4) 4 pairs7_2 (combine_pairs 8 0 6 (boosted 8 6 plane7 scheme7) (((entries7.drop 4).drop 4).drop 4) 6 pairs7_3 (combine_pairs 8 0 6 (boosted 8 6 plane7 scheme7) ((((entries7.drop 4).drop 4).drop 4).drop 6) 11 pairs7_4 (pairs7_5)))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds7 : entries7.all (paidRange 8 97 97 6 plane7 scheme7) = true := by decide +kernel

lemma approved7 : sharpened 8 97 97 6 plane7 scheme7 entries7 :=
  ⟨by decide +kernel,by decide +kernel,pairs7,funds7⟩

def plane8 : Plane := ⟨(-4301517),5588484,0,65912,8⟩
def scheme8 : Scheme := ⟨2,true,0,0,0,87578,0⟩

def entries8 : List Entry :=
  [⟨0,3,1,4360,⟨0,0,2241698,622708,0,0,0,0,0,0,3310656,0,0,21862,0,0,0⟩,⟨11904,0,0,5206,0,0,0,0,0,0⟩⟩,
   ⟨0,3,2,4344,⟨0,0,2768030,0,0,0,0,0,0,0,1764254,1081009,0,0,0,26720,0⟩,⟨0,0,0,223122,0,0,3721477,0,0,0⟩⟩,
   ⟨0,4,1,4372,⟨229831,(-2824357),3658432,11094006,0,0,0,0,1880371,0,2260536,0,0,0,0,0,934660⟩,⟨0,44754,0,0,893986,0,0,0,0,0⟩⟩,
   ⟨0,4,2,4362,⟨0,0,2459107,0,0,0,0,0,0,0,1645692,794778,0,84296,0,1246,0⟩,⟨41210,0,0,0,0,0,868473,0,0,0⟩⟩,
   ⟨0,4,3,4378,⟨0,362299,0,0,0,0,0,0,0,0,1533974,22611,445028,0,148598,50806,0⟩,⟨0,0,0,0,38274,0,5953704,0,0,0⟩⟩,
   ⟨0,5,1,4372,⟨1397142,(-2855422),2768968,9278531,403814,0,0,1663795,0,0,1803356,0,0,0,0,0,670436⟩,⟨0,0,566114,0,642092,0,967171,0,0,0⟩⟩,
   ⟨0,5,2,4372,⟨(-1789307),0,1354844,0,0,0,0,0,0,0,1220736,643137,0,194738,0,0,54378⟩,⟨46324,0,0,0,110377,0,0,0,0,0⟩⟩,
   ⟨0,5,3,4365,⟨0,0,0,0,0,0,0,0,0,0,1281506,161962,252614,0,177817,0,0⟩,⟨0,8235,0,0,213127,0,2507142,0,0,0⟩⟩,
   ⟨0,5,4,4377,⟨0,0,0,0,0,0,0,0,0,0,1519544,0,210764,0,307816,0,0⟩,⟨0,0,0,0,246495,0,4155764,0,0,0⟩⟩,
   ⟨0,6,1,4363,⟨1441956,(-4895026),5464790,5150704,1680468,0,0,0,0,0,2451348,0,0,532954,0,0,127424⟩,⟨0,0,1911927,0,590229,0,0,0,0,0⟩⟩,
   ⟨0,6,2,4367,⟨(-6968589),1567498,(-1628875),484482,0,220318,0,0,0,0,571512,245354,0,0,0,0,0⟩,⟨0,20534,0,0,242241,0,0,0,0,0⟩⟩,
   ⟨0,6,3,4375,⟨(-2617752),581205,601849,(-1690359),0,0,0,0,0,0,803120,296119,583230,357940,0,0,0⟩,⟨70074,0,0,0,0,0,36645,0,0,0⟩⟩,
   ⟨0,6,4,4387,⟨803057,0,(-1004217),0,0,0,0,0,0,0,1145918,0,100636,353866,152058,140862,0⟩,⟨18848,0,0,0,0,0,4435902,0,0,0⟩⟩,
   ⟨0,6,5,4376,⟨0,0,0,0,0,0,0,0,0,0,1444546,0,46548,0,330109,164124,0⟩,⟨0,0,0,0,317632,0,3505220,0,0,0⟩⟩,
   ⟨0,7,1,4366,⟨1365399,(-5837804),6879066,4197062,3609745,0,0,6618234,0,0,3560614,0,0,236262,0,0,0⟩,⟨0,0,0,0,257480,0,0,0,0,0⟩⟩,
   ⟨0,7,2,4370,⟨(-5715604),(-583430),708429,(-753337),1586306,0,0,0,0,0,446698,359778,0,303074,0,0,0⟩,⟨0,0,673222,0,15838,0,0,0,0,0⟩⟩,
   ⟨0,7,3,4372,⟨(-8463550),2421651,(-2375280),(-743418),0,0,0,0,0,0,495592,104434,254432,0,0,0,0⟩,⟨0,22004,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,7,4,4365,⟨(-3791099),804063,(-2286647),(-3938751),0,0,0,0,0,0,774808,0,74198,57316,280131,48712,0⟩,⟨55862,0,0,0,0,0,2622121,0,0,0⟩⟩,
   ⟨0,7,5,4368,⟨0,(-557965),0,0,0,0,0,0,0,0,1126890,0,0,998536,127608,44558,0⟩,⟨29466,0,0,0,0,0,4262564,0,0,0⟩⟩,
   ⟨0,7,6,4381,⟨0,0,0,0,0,0,0,0,0,0,1215732,0,0,0,663024,0,0⟩,⟨0,0,0,0,477620,0,1677608,0,0,0⟩⟩,
   ⟨0,8,1,4376,⟨3725092,(-7524433),8961564,4070147,5139228,0,0,0,0,0,4645646,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,658315,0,0⟩⟩,
   ⟨0,8,2,4372,⟨(-2974063),(-1958655),1415048,0,2450506,0,0,0,0,0,680622,0,0,178088,0,0,0⟩,⟨0,0,1077099,0,481235,0,0,3804202,0,0⟩⟩,
   ⟨0,8,3,4370,⟨(-11679480),2262425,(-2534248),(-1633250),574384,0,0,0,0,0,415152,48448,48448,0,0,0,0⟩,⟨0,41683,0,0,0,0,0,820695,0,0⟩⟩,
   ⟨0,8,4,4392,⟨(-8746558),2697289,(-3996139),(-5085460),0,0,0,0,0,0,189568,0,207812,0,150478,0,0⟩,⟨41257,12412,0,126914,0,0,0,0,0,0⟩⟩,
   ⟨0,8,5,4374,⟨8848306,(-1352299),(-662901),(-16886510),0,0,0,0,0,0,0,0,349624,1060540,264064,348190,0⟩,⟨0,92789,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,6,4375,⟨0,(-595251),0,(-7983069),0,0,0,0,0,0,937046,0,0,1037392,534035,0,0⟩,⟨0,14110,0,0,0,0,2966089,0,0,0⟩⟩,
   ⟨0,8,7,4375,⟨0,0,0,0,0,0,0,0,0,0,1073422,0,0,1137816,0,0,0⟩,⟨0,0,0,0,567098,0,0,0,0,0⟩⟩,
   ⟨0,8,8,4359,⟨0,0,0,0,0,0,0,0,0,0,723472,69521,0,0,0,0,0⟩,⟨0,26187,0,0,840306,0,0,0,0,0⟩⟩,
   ⟨0,9,2,4371,⟨0,(-7343671),9070470,(-946397),6249331,0,0,4559517,0,0,1375854,136774,0,783256,0,0,0⟩,⟨0,0,0,0,420161,0,0,4095976,0,0⟩⟩,
   ⟨0,9,3,4369,⟨0,(-4740332),4965173,(-2632382),3489719,0,0,0,0,0,794996,85771,448760,1212876,0,0,0⟩,⟨0,0,1586981,0,747661,0,0,6073942,0,0⟩⟩,
   ⟨0,9,4,4384,⟨(-12261784),3266380,(-4706464),(-5185728),0,0,0,0,0,0,0,0,175524,215730,2155,0,0⟩,⟨14013,35821,0,392252,58952,0,0,474386,0,0⟩⟩,
   ⟨0,9,5,4365,⟨4081914,(-778416),(-1089336),(-13883680),21736,0,0,0,0,0,0,0,306568,1033748,151208,364520,0⟩,⟨3519,108649,0,0,72062,0,0,702687,0,0⟩⟩,
   ⟨0,9,6,4378,⟨10514663,939841,(-9323874),(-27904958),3099581,0,0,0,0,0,0,0,0,87892,2137215,0,0⟩,⟨0,0,0,0,316566,2350757,0,0,0,0⟩⟩,
   ⟨0,9,7,4390,⟨0,0,375390,(-6041692),0,0,0,0,0,0,847040,0,0,1424712,0,0,0⟩,⟨0,0,0,0,51277,1890077,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs8_0 : startPairs 8 0 6 (boosted 8 6 plane8 scheme8) 4 entries8 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs8_1 : startPairs 8 0 6 (boosted 8 6 plane8 scheme8) 4 (entries8.drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs8_2 : startPairs 8 0 6 (boosted 8 6 plane8 scheme8) 4 ((entries8.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs8_3 : startPairs 8 0 6 (boosted 8 6 plane8 scheme8) 6 (((entries8.drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs8_4 : startPairs 8 0 6 (boosted 8 6 plane8 scheme8) 11 ((((entries8.drop 4).drop 4).drop 4).drop 6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs8_5 : allPairs 8 0 6 (boosted 8 6 plane8 scheme8) (((((entries8.drop 4).drop 4).drop 4).drop 6).drop 11) = true := by decide +kernel

lemma pairs8 : allPairs 8 0 6 (boosted 8 6 plane8 scheme8) entries8 = true :=
  combine_pairs 8 0 6 (boosted 8 6 plane8 scheme8) entries8 4 pairs8_0 (combine_pairs 8 0 6 (boosted 8 6 plane8 scheme8) (entries8.drop 4) 4 pairs8_1 (combine_pairs 8 0 6 (boosted 8 6 plane8 scheme8) ((entries8.drop 4).drop 4) 4 pairs8_2 (combine_pairs 8 0 6 (boosted 8 6 plane8 scheme8) (((entries8.drop 4).drop 4).drop 4) 6 pairs8_3 (combine_pairs 8 0 6 (boosted 8 6 plane8 scheme8) ((((entries8.drop 4).drop 4).drop 4).drop 6) 11 pairs8_4 (pairs8_5)))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds8 : entries8.all (paidRange 8 98 98 6 plane8 scheme8) = true := by decide +kernel

lemma approved8 : sharpened 8 98 98 6 plane8 scheme8 entries8 :=
  ⟨by decide +kernel,by decide +kernel,pairs8,funds8⟩

def plane9 : Plane := ⟨(-183020),324927,0,3304,8⟩
def scheme9 : Scheme := ⟨3,false,0,0,1174644,0,0⟩

def entries9 : List Entry :=
  [⟨0,3,1,277,⟨0,(-8685),0,174300,0,0,0,0,0,0,5118,0,0,0,0,0,0⟩,⟨0,2612,0,13638,0,0,0,0,11133,0⟩⟩,
   ⟨0,3,2,266,⟨0,0,0,0,0,0,0,0,0,0,7822,13455,0,0,0,6724,0⟩,⟨0,1432,0,0,5298,0,0,0,0,0⟩⟩,
   ⟨0,4,1,288,⟨0,(-85774),104857,200821,0,0,0,0,0,0,28924,0,0,0,0,0,0⟩,⟨4031,3013,0,0,0,0,0,0,6091,0⟩⟩,
   ⟨0,4,2,251,⟨0,3916,0,0,0,0,0,0,0,0,14520,4687,0,0,0,1566,0⟩,⟨2,2963,0,7016,0,0,0,0,0,0⟩⟩,
   ⟨0,4,3,293,⟨0,0,0,0,0,0,0,0,0,0,48006,1042,8184,0,6210,7528,0⟩,⟨0,57,0,0,2700,0,0,0,0,0⟩⟩,
   ⟨0,5,1,271,⟨0,(-178928),218960,209224,0,0,0,0,0,0,54010,0,0,0,0,0,8652⟩,⟨2139,3634,29905,0,4131,0,0,0,0,0⟩⟩,
   ⟨0,5,2,283,⟨0,(-13503),0,0,0,0,0,0,0,0,22956,0,0,0,0,0,0⟩,⟨2150,2743,0,6946,0,0,0,0,3254,0⟩⟩,
   ⟨0,5,3,283,⟨0,0,0,0,0,0,0,0,0,0,27934,6361,0,0,6805,0,0⟩,⟨0,1503,0,0,1228,0,0,0,0,0⟩⟩,
   ⟨0,5,4,274,⟨0,0,0,0,0,0,0,0,0,0,11060,11284,0,0,19688,0,0⟩,⟨0,0,0,0,5284,0,0,0,0,0⟩⟩,
   ⟨0,6,1,284,⟨(-159771),(-253769),347393,157762,168364,0,0,0,0,0,69132,0,0,0,0,0,19414⟩,⟨0,0,85224,0,838,0,0,0,0,0⟩⟩,
   ⟨0,6,2,274,⟨73054,(-28970),(-29630),5758,0,0,0,0,0,0,16216,4984,0,0,0,0,0⟩,⟨0,4001,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,3,274,⟨(-32742),73297,(-123177),54434,0,0,0,0,0,0,27038,0,12910,0,0,68,0⟩,⟨3725,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,4,267,⟨0,6609,0,(-7831),0,0,0,0,0,0,38294,0,10184,40518,0,6502,0⟩,⟨2398,0,0,0,2903,0,0,0,0,0⟩⟩,
   ⟨0,6,5,274,⟨0,0,0,0,0,0,0,0,0,0,31520,0,0,12454,22772,550,0⟩,⟨0,0,0,0,21601,0,0,0,0,0⟩⟩,
   ⟨0,7,1,285,⟨(-303788),(-314447),462238,58768,272904,0,0,333614,0,0,141792,0,0,8628,0,0,0⟩,⟨0,0,0,0,661,0,0,0,8939,0⟩⟩,
   ⟨0,7,2,291,⟨9033,(-78165),24215,(-40711),120412,0,0,0,0,0,16014,6914,0,6680,0,0,0⟩,⟨0,128,45789,0,0,0,0,0,11,0⟩⟩,
   ⟨0,7,3,281,⟨(-46399),89662,(-195171),9083,0,0,0,0,0,0,18822,0,6086,0,0,0,0⟩,⟨2842,0,0,0,0,0,0,0,9813,0⟩⟩,
   ⟨0,7,4,279,⟨6205,95788,(-182740),(-110239),0,0,0,0,0,0,11844,0,13214,27658,0,4110,0⟩,⟨1457,0,0,0,0,0,0,0,1703,0⟩⟩,
   ⟨0,7,5,268,⟨0,(-7929),0,(-26982),0,0,0,0,0,0,52212,0,0,52206,5835,4060,0⟩,⟨0,0,0,0,15211,0,0,0,0,0⟩⟩,
   ⟨0,7,6,286,⟨0,(-13570),31327,0,0,0,0,0,0,0,49266,0,0,108014,0,0,0⟩,⟨0,0,0,0,21532,0,0,0,0,0⟩⟩,
   ⟨0,8,1,284,⟨(-202590),(-413057),589992,115576,357017,0,0,0,0,0,220488,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,2,279,⟨0,(-149863),84370,0,8923,33222,0,0,0,0,2988,8739,0,20602,0,0,3550⟩,⟨9795,0,10234,0,2824,0,0,0,0,0⟩⟩,
   ⟨0,8,3,287,⟨0,80816,(-235714),(-66134),30188,7057,0,0,0,0,10420,576,576,0,0,0,0⟩,⟨0,1659,0,0,0,0,0,0,3865,0⟩⟩,
   ⟨0,8,4,272,⟨16080,127375,(-293279),(-208595),0,0,0,0,0,0,0,117,14446,9144,5698,0,0⟩,⟨1449,441,0,0,0,0,0,0,9619,0⟩⟩,
   ⟨0,8,5,295,⟨90336,94730,(-194736),(-573053),0,0,0,0,0,0,0,0,12524,43350,5971,16706,0⟩,⟨0,961,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,6,278,⟨(-419407),(-18588),110108,(-425270),0,0,0,0,0,0,74372,0,0,88442,25284,0,0⟩,⟨0,0,0,0,13098,0,0,0,27887,0⟩⟩,
   ⟨0,8,7,284,⟨0,(-71225),19465,0,0,0,0,0,0,0,70048,0,0,188728,0,0,0⟩,⟨0,0,0,0,32157,0,0,0,0,0⟩⟩,
   ⟨0,8,8,280,⟨0,0,0,0,0,0,0,0,0,0,38886,1848,0,0,0,0,0⟩,⟨0,0,0,0,54891,0,0,0,0,0⟩⟩,
   ⟨0,9,2,290,⟨0,(-251910),204525,(-29759),9674,60364,0,5532,0,0,3376,12582,0,44968,0,0,0⟩,⟨12673,0,0,0,2628,0,0,0,0,0⟩⟩,
   ⟨0,9,3,280,⟨0,0,(-157515),(-84524),100253,13120,0,0,0,0,18738,0,0,19992,0,0,0⟩,⟨0,0,25355,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,4,289,⟨165718,119149,(-365778),(-365908),3170,0,0,0,0,0,0,0,11250,26440,0,0,0⟩,⟨0,912,0,34489,0,0,0,0,0,0⟩⟩,
   ⟨0,9,5,282,⟨332742,54446,(-248814),(-581478),0,0,0,0,0,0,1098,0,13562,48842,9680,12378,0⟩,⟨720,1901,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,6,1174921,⟨0,(-18388),0,(-282128),0,0,0,0,0,0,57352,0,0,77842,9010,0,0⟩,⟨933,915,0,0,16074,0,0,0,0,0⟩⟩,
   ⟨0,9,7,1174929,⟨0,(-42174),0,(-133649),0,0,0,0,0,0,68268,0,0,171540,0,0,0⟩,⟨0,0,0,0,23765,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_0 : startPairs 8 0 6 (boosted 8 6 plane9 scheme9) 4 entries9 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_1 : startPairs 8 0 6 (boosted 8 6 plane9 scheme9) 4 (entries9.drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_2 : startPairs 8 0 6 (boosted 8 6 plane9 scheme9) 4 ((entries9.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_3 : startPairs 8 0 6 (boosted 8 6 plane9 scheme9) 6 (((entries9.drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_4 : startPairs 8 0 6 (boosted 8 6 plane9 scheme9) 11 ((((entries9.drop 4).drop 4).drop 4).drop 6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_5 : allPairs 8 0 6 (boosted 8 6 plane9 scheme9) (((((entries9.drop 4).drop 4).drop 4).drop 6).drop 11) = true := by decide +kernel

lemma pairs9 : allPairs 8 0 6 (boosted 8 6 plane9 scheme9) entries9 = true :=
  combine_pairs 8 0 6 (boosted 8 6 plane9 scheme9) entries9 4 pairs9_0 (combine_pairs 8 0 6 (boosted 8 6 plane9 scheme9) (entries9.drop 4) 4 pairs9_1 (combine_pairs 8 0 6 (boosted 8 6 plane9 scheme9) ((entries9.drop 4).drop 4) 4 pairs9_2 (combine_pairs 8 0 6 (boosted 8 6 plane9 scheme9) (((entries9.drop 4).drop 4).drop 4) 6 pairs9_3 (combine_pairs 8 0 6 (boosted 8 6 plane9 scheme9) ((((entries9.drop 4).drop 4).drop 4).drop 6) 11 pairs9_4 (pairs9_5)))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds9 : entries9.all (paidRange 8 98 98 6 plane9 scheme9) = true := by decide +kernel

lemma approved9 : sharpened 8 98 98 6 plane9 scheme9 entries9 :=
  ⟨by decide +kernel,by decide +kernel,pairs9,funds9⟩

def plane10 : Plane := ⟨(-4699358),8092593,0,152886,8⟩
def scheme10 : Scheme := ⟨3,false,(-1),(-2),43908863,0,0⟩

def entries10 : List Entry :=
  [⟨0,3,1,4356,⟨0,(-5014658),9535143,2144610,0,0,0,0,0,0,1017896,0,0,0,0,0,0⟩,⟨13146,274831,0,144044,0,0,0,0,491169,0⟩⟩,
   ⟨0,3,2,4355,⟨0,(-4231761),9221734,0,0,0,0,0,0,0,894354,174005,0,0,0,0,0⟩,⟨0,290534,0,829072,0,0,0,0,0,0⟩⟩,
   ⟨0,4,1,4349,⟨5269027,(-4664736),6001739,7420090,0,0,0,0,0,0,1783180,0,0,0,0,0,199064⟩,⟨0,217105,0,0,0,0,0,0,46976,0⟩⟩,
   ⟨0,4,2,4369,⟨0,(-3423627),7255745,0,0,0,0,0,0,0,520444,365836,0,0,0,0,0⟩,⟨340369,66950,0,162528,0,0,0,0,311523,0⟩⟩,
   ⟨0,4,3,4363,⟨0,(-767079),4018011,0,0,458643,0,0,0,0,0,0,677206,0,0,3600,0⟩,⟨352981,0,0,83359,161079,0,0,0,0,0⟩⟩,
   ⟨0,5,1,4358,⟨(-417528),(-4425124),3520641,18385894,0,0,0,263521,0,0,169882,0,0,0,0,0,960792⟩,⟨0,0,1694997,0,1077468,0,0,0,0,0⟩⟩,
   ⟨0,5,2,4367,⟨0,(-2054313),3603076,511782,0,0,0,0,0,0,926486,22513,0,0,0,0,0⟩,⟨140475,95911,0,135841,0,0,0,0,412680,0⟩⟩,
   ⟨0,5,3,4370,⟨0,(-570670),2729535,481755,0,0,0,0,0,0,346742,0,1049388,0,0,0,0⟩,⟨0,163744,0,0,85855,0,0,0,0,0⟩⟩,
   ⟨0,5,4,4354,⟨0,0,1073015,0,0,160641,0,0,0,0,368002,0,0,168784,0,351122,0⟩,⟨0,145652,0,0,469015,0,0,0,0,0⟩⟩,
   ⟨0,6,1,4354,⟨(-25906024),(-309109),2520942,6617112,1993719,0,0,0,0,0,2752112,0,0,0,0,0,395230⟩,⟨0,0,1813367,0,339388,0,0,0,0,345968⟩⟩,
   ⟨0,6,2,4360,⟨1049359,(-1158399),617077,634620,0,51316,0,0,0,0,685278,334347,0,0,0,0,0⟩,⟨5663,113699,0,0,36234,0,0,0,0,0⟩⟩,
   ⟨0,6,3,4356,⟨5361879,(-2693751),3826596,1872652,0,0,0,0,0,0,1090252,143089,350938,206248,0,0,0⟩,⟨337360,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,4,4361,⟨0,(-2221002),5375044,1628439,0,0,0,0,0,0,947588,0,494566,758178,0,38366,0⟩,⟨360702,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,6,5,4371,⟨0,0,0,0,0,0,0,0,0,0,108130,98031,0,0,403591,0,0⟩,⟨0,130587,0,0,759011,0,0,0,0,0⟩⟩,
   ⟨0,7,1,4359,⟨(-37482457),2137518,296806,2956444,2920165,0,0,3945525,0,0,3990872,0,0,0,0,0,0⟩,⟨0,0,0,0,253350,0,0,0,0,144350⟩⟩,
   ⟨0,7,2,4360,⟨(-11648630),1559884,(-2345469),(-1301597),1839149,0,0,0,0,0,533254,293634,0,0,0,0,0⟩,⟨0,0,602264,0,0,0,0,0,0,365697⟩⟩,
   ⟨0,7,3,4365,⟨3936770,0,(-1398788),70426,0,0,0,0,0,0,826424,19294,255594,0,0,0,0⟩,⟨123930,11040,0,0,0,0,0,0,0,621531⟩⟩,
   ⟨0,7,4,4365,⟨7486583,(-2909017),2614541,(-5178723),0,0,0,0,0,0,848076,0,550152,1358996,0,184908,0⟩,⟨294398,0,0,0,6125,0,0,0,0,0⟩⟩,
   ⟨0,7,5,4356,⟨0,123941,0,(-1393173),0,0,0,0,0,0,1192296,0,0,1179420,0,0,0⟩,⟨112469,29015,0,0,434237,0,0,0,0,0⟩⟩,
   ⟨0,7,6,4367,⟨0,0,0,0,0,0,0,0,0,0,818754,8063,0,714696,513893,0,0⟩,⟨0,91289,0,0,813748,0,0,0,0,0⟩⟩,
   ⟨0,8,1,4354,⟨(-51903057),3017494,330077,6222456,2173843,0,0,0,0,0,5259750,0,0,0,0,0,0⟩,⟨126316,0,0,0,757305,0,0,0,0,0⟩⟩,
   ⟨0,8,2,4354,⟨(-13230708),32171,(-1507957),(-3186104),0,0,0,0,0,0,661314,642781,0,859558,0,0,0⟩,⟨171123,0,37176,0,53935,0,0,0,0,0⟩⟩,
   ⟨0,8,3,4360,⟨0,2017897,(-5100895),(-2514642),837075,6127,0,0,0,0,447096,84049,84050,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,719570⟩⟩,
   ⟨0,8,4,4354,⟨9539952,786747,(-4997505),(-12195627),0,0,0,0,0,0,0,0,480414,315374,171138,0,0⟩,⟨72365,0,0,701765,0,0,0,0,0,573558⟩⟩,
   ⟨0,8,5,4355,⟨12012012,(-1909413),(-27221),(-24008371),0,0,0,0,0,0,0,0,508306,1804036,153233,778142,0⟩,⟨64598,112069,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,6,4363,⟨(-23059622),7354578,(-7231101),(-17126520),0,0,0,0,0,0,265260,0,0,1362548,291771,0,0⟩,⟨0,0,0,0,441138,0,0,0,0,3726332⟩⟩,
   ⟨0,8,7,4367,⟨0,(-2437352),0,(-6306611),0,0,0,0,0,0,1733122,0,0,4830928,0,0,0⟩,⟨197303,0,0,0,1055349,0,0,0,0,1329288⟩⟩,
   ⟨0,8,8,4331,⟨0,0,0,0,0,0,0,0,0,0,626434,147394,0,0,0,0,0⟩,⟨0,47496,0,0,1259339,0,0,0,0,0⟩⟩,
   ⟨0,9,2,4364,⟨(-19945329),(-750631),0,(-4496500),890662,0,0,0,0,0,1563366,761252,0,1289526,0,0,0⟩,⟨203847,0,0,0,17945,0,0,0,0,0⟩⟩,
   ⟨0,9,3,4384,⟨5303920,(-1686344),(-2457753),(-5149838),1439825,85911,0,2285782,0,0,840126,74428,763842,1122866,0,54926,0⟩,⟨0,0,30147,0,0,0,0,0,0,0⟩⟩,
   ⟨0,9,4,4354,⟨13176853,482965,(-6360097),(-13459406),0,0,0,0,0,0,0,0,575792,1052192,12781,0,0⟩,⟨0,0,0,993352,0,0,0,0,0,0⟩⟩,
   ⟨0,9,5,4364,⟨17605064,(-2050496),(-2155247),(-21179486),0,0,0,0,0,0,36318,0,509490,1859922,219133,461570,0⟩,⟨0,104116,0,0,0,0,0,0,0,34963⟩⟩,
   ⟨0,9,6,43913205,⟨0,0,0,(-14095917),0,0,0,0,0,0,805854,0,102656,2047346,53542,0,0⟩,⟨0,102564,0,0,408716,0,0,0,0,0⟩⟩,
   ⟨0,9,7,43913229,⟨0,0,0,(-8165278),0,0,0,0,0,0,1535304,0,0,2847340,0,0,0⟩,⟨69662,0,0,0,435877,1109296,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs10_0 : startPairs 8 0 6 (boosted 8 6 plane10 scheme10) 4 entries10 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs10_1 : startPairs 8 0 6 (boosted 8 6 plane10 scheme10) 4 (entries10.drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs10_2 : startPairs 8 0 6 (boosted 8 6 plane10 scheme10) 4 ((entries10.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs10_3 : startPairs 8 0 6 (boosted 8 6 plane10 scheme10) 6 (((entries10.drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs10_4 : startPairs 8 0 6 (boosted 8 6 plane10 scheme10) 11 ((((entries10.drop 4).drop 4).drop 4).drop 6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs10_5 : allPairs 8 0 6 (boosted 8 6 plane10 scheme10) (((((entries10.drop 4).drop 4).drop 4).drop 6).drop 11) = true := by decide +kernel

lemma pairs10 : allPairs 8 0 6 (boosted 8 6 plane10 scheme10) entries10 = true :=
  combine_pairs 8 0 6 (boosted 8 6 plane10 scheme10) entries10 4 pairs10_0 (combine_pairs 8 0 6 (boosted 8 6 plane10 scheme10) (entries10.drop 4) 4 pairs10_1 (combine_pairs 8 0 6 (boosted 8 6 plane10 scheme10) ((entries10.drop 4).drop 4) 4 pairs10_2 (combine_pairs 8 0 6 (boosted 8 6 plane10 scheme10) (((entries10.drop 4).drop 4).drop 4) 6 pairs10_3 (combine_pairs 8 0 6 (boosted 8 6 plane10 scheme10) ((((entries10.drop 4).drop 4).drop 4).drop 6) 11 pairs10_4 (pairs10_5)))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds10 : entries10.all (paidRange 8 99 99 6 plane10 scheme10) = true := by decide +kernel

lemma approved10 : sharpened 8 99 99 6 plane10 scheme10 entries10 :=
  ⟨by decide +kernel,by decide +kernel,pairs10,funds10⟩

def plane11 : Plane := ⟨(-4581937),5456537,0,71799,8⟩
def scheme11 : Scheme := ⟨3,true,1,1,22974836,181359,0⟩

def entries11 : List Entry :=
  [⟨0,3,1,4375,⟨2348808,0,2344006,0,0,0,0,0,0,0,3244564,0,0,0,0,0,0⟩,⟨2144,0,0,0,0,0,5359651,0,0,0⟩⟩,
   ⟨0,3,2,4330,⟨0,1088437,428681,0,0,0,0,0,0,0,814190,965608,0,0,0,38102,0⟩,⟨0,0,0,357094,0,0,11892455,0,0,0⟩⟩,
   ⟨0,4,1,4381,⟨13500529,(-2809448),722043,15935821,0,0,0,0,363653,0,828212,0,0,0,0,0,763362⟩,⟨0,0,0,0,2053108,0,0,0,0,0⟩⟩,
   ⟨0,4,2,4372,⟨0,1191299,227643,0,0,0,0,0,0,0,250638,1230579,0,0,0,0,0⟩,⟨5807,0,0,0,247149,0,6692275,0,0,0⟩⟩,
   ⟨0,4,3,4360,⟨2302086,0,2383037,648225,0,0,0,0,0,0,558140,556671,476506,0,0,23450,0⟩,⟨0,33889,0,150815,0,0,9713153,0,0,0⟩⟩,
   ⟨0,5,1,4380,⟨0,(-2016083),2647309,7594264,0,0,0,4286432,0,0,3747918,0,0,0,0,0,133726⟩,⟨0,0,417120,0,1237931,0,0,0,0,439372⟩⟩,
   ⟨0,5,2,4378,⟨0,668568,64705,0,0,0,0,0,0,0,530660,844776,0,0,0,0,0⟩,⟨30862,0,0,0,501547,0,2377171,0,0,0⟩⟩,
   ⟨0,5,3,4400,⟨0,491118,1385740,0,0,0,0,0,0,0,441642,492552,487816,0,0,25304,0⟩,⟨0,24747,0,0,77259,0,5878566,0,0,0⟩⟩,
   ⟨0,5,4,4371,⟨0,0,0,0,0,0,0,0,0,0,1233542,0,266482,0,121762,288526,0⟩,⟨0,23737,0,0,256507,0,9110888,0,0,0⟩⟩,
   ⟨0,6,1,4380,⟨(-3225965),(-4568593),5445567,10458127,1688699,0,0,0,0,0,3259216,0,0,40328,0,0,770054⟩,⟨0,0,2100706,0,1350000,0,0,0,0,1677038⟩⟩,
   ⟨0,6,2,4376,⟨(-346528),345111,(-564010),(-499435),274693,0,0,0,0,0,590336,417079,0,0,0,0,0⟩,⟨0,15256,0,0,628150,0,0,0,0,761646⟩⟩,
   ⟨0,6,3,4384,⟨(-2815809),685017,1145625,(-1662776),0,0,0,0,0,0,579930,369684,848036,14932,0,0,0⟩,⟨0,51440,0,0,0,0,2453577,0,0,603708⟩⟩,
   ⟨0,6,4,4369,⟨4002215,0,(-2046533),883756,0,0,0,0,0,0,943480,0,0,673894,0,289878,0⟩,⟨38083,0,0,0,0,0,7999802,0,0,2591438⟩⟩,
   ⟨0,6,5,4365,⟨0,0,0,0,0,0,0,0,0,0,1152186,0,204742,0,233318,698256,0⟩,⟨0,4518,0,0,134399,0,7161887,0,0,0⟩⟩,
   ⟨0,7,1,4377,⟨0,(-4536390),5878302,849297,3998759,0,0,2562603,0,0,5824128,0,0,0,0,0,0⟩,⟨80234,0,0,0,0,0,0,0,0,773281⟩⟩,
   ⟨0,7,2,4384,⟨(-2857288),(-585892),610893,(-3299911),2055140,0,0,0,0,0,587748,630301,0,224140,0,0,0⟩,⟨0,0,388371,0,117532,0,0,0,0,791871⟩⟩,
   ⟨0,7,3,4373,⟨(-4706184),1605230,(-1220957),(-2285454),0,0,0,0,0,0,184290,230822,534360,0,0,0,0⟩,⟨0,30361,0,0,81166,0,0,0,0,0⟩⟩,
   ⟨0,7,4,4383,⟨0,426867,(-983942),(-3434912),0,0,0,0,0,0,540408,0,339662,576586,0,161128,0⟩,⟨82889,0,0,0,0,0,2548152,0,0,1881276⟩⟩,
   ⟨0,7,5,4380,⟨0,(-827693),(-552701),(-2121562),0,0,0,0,0,0,1000480,0,0,621936,292062,333878,0⟩,⟨0,46376,0,0,0,0,6367980,0,0,214868⟩⟩,
   ⟨0,7,6,4364,⟨0,0,0,0,0,0,0,0,0,0,1527378,0,13084,231716,469989,0,0⟩,⟨0,0,0,0,298410,0,3963831,0,0,0⟩⟩,
   ⟨0,8,1,4386,⟨0,(-6312645),7371736,4297698,6163396,0,0,0,0,0,6863748,0,0,0,0,0,0⟩,⟨0,0,0,0,67533,0,0,0,0,0⟩⟩,
   ⟨0,8,2,4380,⟨2757901,(-4044714),3264589,(-2876530),3431110,0,0,0,0,0,1044650,357707,0,881288,0,0,0⟩,⟨0,0,927636,0,0,0,0,834822,0,1263547⟩⟩,
   ⟨0,8,3,4384,⟨(-9434537),2454650,(-3526787),(-1388226),669138,0,0,0,0,0,414028,0,12488,0,0,0,0⟩,⟨0,10691,0,0,0,0,0,130769,0,0⟩⟩,
   ⟨0,8,4,4377,⟨(-7211989),2041741,(-3058346),(-4297698),0,0,0,0,0,0,0,0,333498,315002,101857,0,0⟩,⟨77411,0,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,5,4367,⟨6060108,(-1914628),0,(-22192324),0,0,0,0,0,0,0,0,364952,1585344,201188,1091622,0⟩,⟨0,131722,0,0,0,0,0,0,0,700504⟩⟩,
   ⟨0,8,6,4381,⟨(-510815),1347825,(-5764373),(-18254622),0,0,0,0,0,0,403064,0,0,623928,1557078,0,0⟩,⟨0,0,0,0,0,0,3892369,0,0,0⟩⟩,
   ⟨0,8,7,4378,⟨0,0,0,0,0,0,0,0,0,0,1017818,0,0,1031996,0,0,0⟩,⟨0,0,0,0,509814,0,379121,0,0,0⟩⟩,
   ⟨0,8,8,4390,⟨0,0,0,0,0,0,0,0,0,0,203984,148013,0,0,0,0,0⟩,⟨0,601,0,0,796359,0,0,0,0,0⟩⟩,
   ⟨0,9,2,4375,⟨0,(-6391323),5751452,(-1473279),2842053,0,0,0,0,0,1622754,0,0,1518554,0,0,4842⟩,⟨210606,0,0,0,87655,0,0,0,0,244031⟩⟩,
   ⟨0,9,3,4376,⟨0,(-2311564),0,(-1301158),1429624,0,0,0,0,0,864226,0,130612,1030398,0,0,0⟩,⟨0,31146,466634,0,48769,646168,0,0,0,79915⟩⟩,
   ⟨0,9,4,4369,⟨0,(-1296727),78081,(-15426327),0,0,0,0,0,0,0,0,722188,1357214,0,0,0⟩,⟨0,97047,0,1176173,0,0,0,2053910,0,1531947⟩⟩,
   ⟨0,9,5,4394,⟨0,(-867538),(-406605),(-11806448),0,0,0,0,0,0,227172,0,283266,1324436,95113,301220,0⟩,⟨68614,79086,0,0,0,121526,0,0,0,1541504⟩⟩,
   ⟨0,9,6,22979208,⟨0,0,(-489359),(-9046373),0,0,0,0,0,0,560240,0,0,1067178,8142,0,0⟩,⟨114564,30862,0,0,0,2188560,0,0,0,1419829⟩⟩,
   ⟨0,9,7,22979217,⟨0,32482,0,0,0,0,0,0,0,0,915130,0,0,1257438,0,0,0⟩,⟨0,14484,0,0,193532,1223450,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs11_0 : startPairs 8 0 6 (boosted 8 6 plane11 scheme11) 4 entries11 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs11_1 : startPairs 8 0 6 (boosted 8 6 plane11 scheme11) 4 (entries11.drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs11_2 : startPairs 8 0 6 (boosted 8 6 plane11 scheme11) 4 ((entries11.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs11_3 : startPairs 8 0 6 (boosted 8 6 plane11 scheme11) 6 (((entries11.drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs11_4 : startPairs 8 0 6 (boosted 8 6 plane11 scheme11) 11 ((((entries11.drop 4).drop 4).drop 4).drop 6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs11_5 : allPairs 8 0 6 (boosted 8 6 plane11 scheme11) (((((entries11.drop 4).drop 4).drop 4).drop 6).drop 11) = true := by decide +kernel

lemma pairs11 : allPairs 8 0 6 (boosted 8 6 plane11 scheme11) entries11 = true :=
  combine_pairs 8 0 6 (boosted 8 6 plane11 scheme11) entries11 4 pairs11_0 (combine_pairs 8 0 6 (boosted 8 6 plane11 scheme11) (entries11.drop 4) 4 pairs11_1 (combine_pairs 8 0 6 (boosted 8 6 plane11 scheme11) ((entries11.drop 4).drop 4) 4 pairs11_2 (combine_pairs 8 0 6 (boosted 8 6 plane11 scheme11) (((entries11.drop 4).drop 4).drop 4) 6 pairs11_3 (combine_pairs 8 0 6 (boosted 8 6 plane11 scheme11) ((((entries11.drop 4).drop 4).drop 4).drop 6) 11 pairs11_4 (pairs11_5)))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds11 : entries11.all (paidRange 8 99 99 6 plane11 scheme11) = true := by decide +kernel

lemma approved11 : sharpened 8 99 99 6 plane11 scheme11 entries11 :=
  ⟨by decide +kernel,by decide +kernel,pairs11,funds11⟩

def plane12 : Plane := ⟨(-769937),1296835,0,16415,8⟩
def scheme12 : Scheme := ⟨4,false,1,1,7510744,0,33113⟩

def entries12 : List Entry :=
  [⟨0,3,1,4376,⟨0,1299,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,9032,0,69617,0,0,0,0,4178,0⟩⟩,
   ⟨0,3,2,4369,⟨0,129354,0,0,0,0,0,0,0,0,108202,0,0,0,0,11154,0⟩,⟨0,0,0,49770,0,0,0,0,0,0⟩⟩,
   ⟨0,4,1,4359,⟨0,(-332137),486283,480948,0,0,0,0,0,0,234258,0,0,0,0,0,0⟩,⟨28488,0,0,0,0,0,0,0,20336,0⟩⟩,
   ⟨0,4,2,4371,⟨0,83360,0,0,0,0,0,0,0,0,83622,0,0,0,0,0,0⟩,⟨0,9819,0,31275,0,0,0,0,0,0⟩⟩,
   ⟨0,4,3,4338,⟨0,76273,0,0,0,0,0,0,0,0,190964,4024,28622,0,6927,37224,0⟩,⟨0,0,0,0,21204,0,0,0,0,0⟩⟩,
   ⟨0,5,1,4377,⟨0,(-840717),1121761,910927,0,0,0,0,0,0,516346,0,0,0,0,0,67078⟩,⟨33210,0,95458,0,0,0,0,0,51031,410037⟩⟩,
   ⟨0,5,2,4368,⟨0,(-28528),0,0,0,0,0,0,0,0,112398,0,0,13922,0,0,0⟩,⟨13114,3223,0,22902,0,0,0,0,0,0⟩⟩,
   ⟨0,5,3,4341,⟨0,0,0,0,0,0,0,0,0,0,203634,10605,28498,0,16305,18142,0⟩,⟨0,6816,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,5,4,4361,⟨0,30212,0,0,0,0,0,0,0,0,131368,0,0,0,40496,17394,0⟩,⟨0,3800,0,0,82560,0,0,0,0,0⟩⟩,
   ⟨0,6,1,4371,⟨0,(-1298828),1719265,1165012,483554,0,0,0,0,0,671258,0,0,0,0,0,120366⟩,⟨2909,0,303396,0,0,0,0,0,126305,676564⟩⟩,
   ⟨0,6,2,4371,⟨(-1366833),79336,(-63310),104925,2815,0,0,0,0,0,109744,21980,0,0,0,0,0⟩,⟨28785,0,0,0,0,0,0,0,103237,296171⟩⟩,
   ⟨0,6,3,4369,⟨0,155817,(-275198),508963,0,0,0,0,0,0,193754,0,40418,0,0,0,0⟩,⟨23322,0,0,0,0,0,0,0,0,75033⟩⟩,
   ⟨0,6,4,4381,⟨605692,(-543763),900311,0,0,0,0,0,0,0,260132,0,47556,245826,0,530,0⟩,⟨27045,0,0,0,10715,0,0,0,63576,578821⟩⟩,
   ⟨0,6,5,4373,⟨0,0,0,0,0,0,0,0,0,0,170246,9016,0,0,102465,0,0⟩,⟨0,0,0,0,78571,0,0,0,0,0⟩⟩,
   ⟨0,7,1,4367,⟨0,(-1612111),2241650,711185,1096908,0,0,1772953,0,0,1199370,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,206988⟩⟩,
   ⟨0,7,2,4368,⟨(-1694859),0,0,(-274299),467196,0,0,0,0,0,39874,34383,0,0,0,0,0⟩,⟨0,0,161041,0,0,0,0,0,122743,284504⟩⟩,
   ⟨0,7,3,4378,⟨(-550801),360692,(-676463),104987,0,0,0,0,0,0,87772,7685,10246,0,0,0,0⟩,⟨7948,3210,0,0,0,0,0,0,20839,0⟩⟩,
   ⟨0,7,4,4377,⟨903757,(-165251),(-4506),(-541278),0,0,0,0,0,0,170158,0,46720,158754,9388,7290,0⟩,⟨18710,0,0,0,0,0,0,0,0,237935⟩⟩,
   ⟨0,7,5,4364,⟨0,(-51515),0,0,0,0,0,0,0,0,230646,0,54,217350,0,71552,0⟩,⟨0,0,0,0,76804,0,0,0,20058,0⟩⟩,
   ⟨0,7,6,4360,⟨0,(-94281),0,0,0,0,0,0,0,0,229710,0,0,502502,0,0,0⟩,⟨0,0,0,0,104353,0,0,0,0,0⟩⟩,
   ⟨0,8,1,4366,⟨(-816072),(-1890468),2726321,1020303,1323146,0,0,0,0,0,1192098,0,0,0,0,0,0⟩,⟨0,0,0,0,65110,0,0,0,0,0⟩⟩,
   ⟨0,8,2,4364,⟨0,(-463655),175063,(-176800),71813,0,0,0,0,0,45732,0,0,32228,0,0,0⟩,⟨44934,0,0,0,28049,0,0,0,14631,0⟩⟩,
   ⟨0,8,3,4373,⟨(-732406),395884,(-872288),(-445838),138224,19155,0,0,0,0,1374,16939,16938,0,0,0,0⟩,⟨15365,723,0,0,0,0,0,0,31628,0⟩⟩,
   ⟨0,8,4,4373,⟨455592,360574,(-1015840),(-1020303),0,0,0,0,0,0,0,0,75166,60820,26186,0,0⟩,⟨9621,1539,0,0,0,0,0,0,0,0⟩⟩,
   ⟨0,8,5,4374,⟨723793,(-240055),(-28906),(-3699666),0,0,0,0,0,0,0,0,80754,289496,81814,22618,0⟩,⟨35973,0,0,0,0,0,0,0,143598,221776⟩⟩,
   ⟨0,8,6,4374,⟨(-4142232),189354,(-188737),(-4712903),0,0,0,0,0,0,288348,0,0,383060,378268,0,0⟩,⟨0,0,0,0,84710,0,0,0,374966,0⟩⟩,
   ⟨0,8,7,4378,⟨0,(-543561),0,0,0,0,0,0,0,0,360994,0,0,1014898,0,0,0⟩,⟨0,0,0,0,169535,0,0,0,0,0⟩⟩,
   ⟨0,8,8,4355,⟨0,0,0,0,0,0,0,0,0,0,187920,1715,0,0,0,0,0⟩,⟨0,0,0,0,218753,0,0,0,0,0⟩⟩,
   ⟨0,9,2,4376,⟨0,(-1373437),1430096,(-150616),45629,0,0,0,0,0,120684,0,0,212468,0,0,0⟩,⟨78587,0,0,0,35325,0,0,0,18349,0⟩⟩,
   ⟨0,9,3,4364,⟨0,(-340958),(-109127),(-135572),247237,15467,0,0,0,0,96000,0,22476,118386,0,0,0⟩,⟨23718,0,119100,0,0,168564,0,0,24384,0⟩⟩,
   ⟨0,9,4,4372,⟨214718,295864,(-990403),(-1345131),0,0,0,0,0,0,0,0,67644,128414,2716,0,0⟩,⟨0,11747,0,67649,0,0,0,0,3229,51405⟩⟩,
   ⟨0,9,5,7515130,⟨0,(-8859),0,0,0,0,0,0,0,0,202062,0,22858,142594,0,21472,0⟩,⟨0,13603,0,0,0,24691,0,0,0,0⟩⟩,
   ⟨0,9,6,7515105,⟨0,29504,0,(-149075),0,0,0,0,0,0,194380,0,0,224274,9330,0,0⟩,⟨0,3188,0,0,0,456506,0,0,0,0⟩⟩,
   ⟨0,9,7,7515109,⟨0,(-148173),0,0,0,0,0,0,0,0,264134,0,0,649604,0,0,0⟩,⟨0,0,0,0,98974,0,0,0,0,0⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs12_0 : startPairs 8 0 6 (boosted 8 6 plane12 scheme12) 4 entries12 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs12_1 : startPairs 8 0 6 (boosted 8 6 plane12 scheme12) 4 (entries12.drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs12_2 : startPairs 8 0 6 (boosted 8 6 plane12 scheme12) 4 ((entries12.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs12_3 : startPairs 8 0 6 (boosted 8 6 plane12 scheme12) 6 (((entries12.drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs12_4 : startPairs 8 0 6 (boosted 8 6 plane12 scheme12) 11 ((((entries12.drop 4).drop 4).drop 4).drop 6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs12_5 : allPairs 8 0 6 (boosted 8 6 plane12 scheme12) (((((entries12.drop 4).drop 4).drop 4).drop 6).drop 11) = true := by decide +kernel

lemma pairs12 : allPairs 8 0 6 (boosted 8 6 plane12 scheme12) entries12 = true :=
  combine_pairs 8 0 6 (boosted 8 6 plane12 scheme12) entries12 4 pairs12_0 (combine_pairs 8 0 6 (boosted 8 6 plane12 scheme12) (entries12.drop 4) 4 pairs12_1 (combine_pairs 8 0 6 (boosted 8 6 plane12 scheme12) ((entries12.drop 4).drop 4) 4 pairs12_2 (combine_pairs 8 0 6 (boosted 8 6 plane12 scheme12) (((entries12.drop 4).drop 4).drop 4) 6 pairs12_3 (combine_pairs 8 0 6 (boosted 8 6 plane12 scheme12) ((((entries12.drop 4).drop 4).drop 4).drop 6) 11 pairs12_4 (pairs12_5)))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds12 : entries12.all (paidRange 8 99 99 6 plane12 scheme12) = true := by decide +kernel

lemma approved12 : sharpened 8 99 99 6 plane12 scheme12 entries12 :=
  ⟨by decide +kernel,by decide +kernel,pairs12,funds12⟩

lemma exclude_low (b : Frame) (low : b.g ≤ 12-b.a) : False := by
  have side := b.side
  have lo := b.lo
  have hi := b.hi
  by_cases a : b.a = 9
  · by_cases bot : b.g ≤ 2
    · exact ordinary_clash b _ _ _ _ _ _ _ approved0 a lo hi (by omega) bot
    · exact ordinary_clash b _ _ _ _ _ _ _ approved1 a lo hi (by omega) (by omega)
  have eight : b.a = 8 := by omega
  by_cases bot : b.g ≤ 3
  · exact ordinary_clash b _ _ _ _ _ _ _ approved2 eight lo hi (by omega) bot
  by_cases mid : b.m ≤ 98
  · exact ordinary_clash b _ _ _ _ _ _ _ approved3 eight lo mid (by omega) (by omega)
  · exact ordinary_clash b _ _ _ _ _ _ _ approved4 eight (by omega) hi (by omega) (by omega)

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

lemma column_limit (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (lo : 97 ≤ G.edgeFinset.card)
    (deg : ∀ x, G.degree x ≤ 9)
    (cap : ∀ x, weight G x + tax (G.degree x) ≤ G.edgeFinset.card) (a) :
    weight G a + 40 ≤ G.edgeFinset.card + G.degree a := by
  by_cases large : 8 ≤ G.degree a
  · have := cap a
    unfold tax at this
    have := deg a
    split_ifs at * <;> omega
  have z : weight G a ≤ ∑ _x ∈ G.neighborFinset a, 9 :=
    sum_le_sum fun x _ => deg x
  rw [sum_const,smul_eq_mul,card_neighborFinset_eq_degree] at z
  omega

set_option maxHeartbeats 850000 in
lemma strong_frame (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (ind : ∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8)
    (cap : ∀ x, weight G x + tax (G.degree x) ≤ G.edgeFinset.card)
    (c : Fin 25) (dc : G.degree c = 8) (b : Frame) (ha : b.a = 8) (g : b.g = 6)
    (side : b.A = G.neighborFinset c) (out : c ∉ b.C)
    (dis : Disjoint b.A b.C) (degree : ∀ x, b.d x = G.degree x) (edges : b.m = G.edgeFinset.card)
    (col : ∀ x, b.S x = G.neighborFinset x ∩ G.neighborFinset c)
    (adj : ∀ x, b.D x = G.neighborFinset x ∩ b.C) :
    Strong b := by
  have each (a) (ha : a ∈ b.A) :
      (∑ x ∈ b.col a, b.d x) + 8 = weight G a ∧ (b.col a).card+1 = G.degree a := by
    have rev : c ∈ G.neighborFinset a := (G.mem_neighborFinset a c).mpr
      ((G.mem_neighborFinset c a).mp (side ▸ ha)).symm
    refine ⟨?_,?_⟩
    · rw [col_description G c b side out col degree a ha]
      simp only [degree,← dc,weight,sum_erase_add _ _ rev]
    · rw [← degree]
      simpa only [b.side.2.2] using (b.cols a ha).1
  refine ⟨ha,g,?_,?_,?_,?_⟩
  · intro x _ dx a ax
    rw [col] at ax
    rw [degree] at dx ⊢
    exact ind x a ((G.mem_neighborFinset x a).mp (mem_inter.mp ax).1) dx
  · intro x hx
    have dj : Disjoint (b.S x) (b.D x) := dis.mono (b.rows x hx).1 (b.rows x hx).2.1
    have eq : b.S x ∪ b.D x = G.neighborFinset x := by
      apply eq_of_subset_of_card_le
      · rw [col,adj]
        exact union_subset inter_subset_left inter_subset_left
      rw [card_union_of_disjoint dj,card_neighborFinset_eq_degree,← degree]
      exact (b.rows x hx).2.2.1.ge
    rw [← sum_union dj,eq,edges]
    simp only [degree]
    exact cap x
  · intro a ha'
    obtain ⟨wt,n⟩ := each a ha'
    have h := column_limit G (edges ▸ b.lo) (fun x => by rw [← degree]; exact b.limit x) cap a
    have corr : (∑ x ∈ b.col a, (b.d x-1)) + (b.col a).card =
        ∑ x ∈ b.col a, b.d x := by
      rw [← mul_one (b.col a).card,← smul_eq_mul,← sum_const,← sum_add_distrib]
      exact sum_congr rfl fun x _ => Nat.sub_add_cancel (by have := b.positive x; omega)
    omega
  · intro a ha'
    obtain ⟨mem,da⟩ := mem_filter.mp ha'
    rw [degree] at da
    obtain ⟨wt,n⟩ := each a mem
    have h := cap a
    rw [da,show tax 9 = 31 by rfl] at h
    have corr : (∑ _x ∈ b.col a, 8) ≤ ∑ x ∈ b.col a, (b.d x + loss (b.d x)) := by
      refine sum_le_sum fun x _ => ?_
      unfold loss
      omega
    rw [sum_const,smul_eq_mul,sum_add_distrib] at corr
    omega

lemma forbid_four (b : Frame) (a : b.a = 9) (g : b.g = 4)
    (low : ∀ i ∈ b.A, b.d i ≤ 8) : False :=
  boosted_clash b _ _ _ _ _ _ _ approved5 a b.lo b.hi
    ⟨g,by decide,by decide,fun _ => low,fun h => by contradiction⟩

lemma forbid_five (b : Frame) (a : b.a = 8) (g : b.g = 5) : False :=
  boosted_clash b _ _ _ _ _ _ _ approved6 a b.lo b.hi
    ⟨g,by decide,by decide,fun h => by contradiction,fun h => by contradiction⟩

lemma forbid_six (b : Frame) (s : Strong b) : False := by
  have K := (masses b s).2.1
  have lo := b.lo
  have hi := b.hi
  have key (u : Scheme) (sub : u.k ≤ b.tall.card)
      (tight : u.tight = true → u.k = b.tall.card ∧ b.tall.card = b.m-96)
      (count : u.sign*b.crowd ≤ u.lim) : sharp 6 b u :=
    ⟨s.six,by decide,by decide,fun h => by contradiction,
      fun _ => ⟨s,sub,tight,count⟩⟩
  rcases show b.m = 97 ∨ b.m = 98 ∨ b.m = 99 by omega with m | m | m
  · apply boosted_clash b _ _ _ _ _ _ _ approved7 s.eight m.ge m.le
    exact key _ (show 1 ≤ b.tall.card by omega)
      (by intro e; contradiction) (show (0:ℤ)*b.crowd ≤ 0 by omega)
  · by_cases eq : b.tall.card = 2
    · apply boosted_clash b _ _ _ _ _ _ _ approved8 s.eight m.ge m.le
      exact key _ (show 2 ≤ b.tall.card by omega)
        (fun _ => ⟨eq.symm,by omega⟩) (show (0:ℤ)*b.crowd ≤ 0 by omega)
    · apply boosted_clash b _ _ _ _ _ _ _ approved9 s.eight m.ge m.le
      exact key _ (show 3 ≤ b.tall.card by omega)
        (by intro e; contradiction) (show (0:ℤ)*b.crowd ≤ 0 by omega)
  by_cases high : 2 ≤ b.crowd
  · apply boosted_clash b _ _ _ _ _ _ _ approved10 s.eight m.ge m.le
    exact key _ (show 3 ≤ b.tall.card by omega)
      (by intro e; contradiction) (show (-1:ℤ)*b.crowd ≤ -2 by omega)
  by_cases eq : b.tall.card = 3
  · apply boosted_clash b _ _ _ _ _ _ _ approved11 s.eight m.ge m.le
    exact key _ (show 3 ≤ b.tall.card by omega)
      (fun _ => ⟨eq.symm,by omega⟩) (show (1:ℤ)*b.crowd ≤ 1 by omega)
  · apply boosted_clash b _ _ _ _ _ _ _ approved12 s.eight m.ge m.le
    exact key _ (show 4 ≤ b.tall.card by omega)
      (by intro e; contradiction) (show (1:ℤ)*b.crowd ≤ 1 by omega)

lemma tax_bound (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (lo : 97 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 99)
    (deg : ∀ x, 3 ≤ G.degree x ∧ G.degree x ≤ 9)
    (bad : ∀ S : Points, (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (ind : ∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8)
    (x : Fin 25) : weight G x + tax (G.degree x) ≤ G.edgeFinset.card := by
  by_cases large : 8 ≤ G.degree x
  case neg =>
    have e : tax (G.degree x) = 26 := by unfold tax; split_ifs <;> omega
    rw [e]
    exact independent_cap G bad _ (independent_neighbors G tf x)
  have known := weight_cap G tf sat lo hi deg bad exclude_low x large
  have high := (deg x).2
  change weight G x + (39-G.degree x) ≤ G.edgeFinset.card at known
  let L := centered G tf sat x
  by_contra! h
  obtain ⟨b,side,_,degree,ha,_,q,_⟩ :=
    realize G tf sat lo hi (fun y => (deg y).1) bad L (G.degree x) 1
      (G.card_neighborFinset_eq_degree x) (card_singleton x) (fun y => (deg y).2)
      (G.edgeFinset.card-weight G x) (Nat.add_sub_of_le (show weight G x ≤ G.edgeFinset.card by omega))
      ⟨large,high,rfl⟩
  unfold tax at h
  by_cases dx : G.degree x = 9
  · rw [if_pos dx] at h
    refine forbid_four b (by omega) (by unfold Frame.g; omega) ?_
    intro a ha'
    rw [degree]
    rw [side] at ha'
    exact ind x a ((G.mem_neighborFinset x a).mp ha') dx
  have eight : G.degree x = 8 := by omega
  rw [if_neg dx,if_pos eight] at h
  exact forbid_five b (by omega) (by unfold Frame.g; omega)

lemma final_bound (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (lo : 97 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 99)
    (deg : ∀ x, 3 ≤ G.degree x ∧ G.degree x ≤ 9)
    (bad : ∀ S : Points, (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (ind : ∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8)
    (x : Fin 25) : (G.degree x = 9 → weight G x + 31 ≤ G.edgeFinset.card) ∧
      (G.degree x = 8 → weight G x + 33 ≤ G.edgeFinset.card) := by
  have cap := tax_bound G tf sat lo hi deg bad ind
  have here := cap x
  constructor
  · intro dx
    rw [dx] at here
    exact here
  intro dx
  rw [dx,show tax 8 = 32 from rfl] at here
  by_contra! h
  let L := centered G tf sat x
  obtain ⟨b,side,rows,degree,ha,edges,q,col,adj⟩ :=
    realize G tf sat lo hi (fun y => (deg y).1) bad L 8 1
      ((G.card_neighborFinset_eq_degree x).trans dx) (card_singleton x)
      (fun y => (deg y).2) 32 (show weight G x + 32 = G.edgeFinset.card by omega) (by decide)
  have out : x ∉ b.C := by
    rw [rows]
    exact fun z => (mem_sdiff.mp z).2 (mem_singleton_self x)
  have dis : Disjoint b.A b.C := by
    rw [side,rows]
    exact (layout_geom G L).2.1
  apply forbid_six b
  apply strong_frame G ind cap x dx b ha (by unfold Frame.g; omega) side out dis
    (by intro y; rw [degree]) edges
  · intro y
    rw [col]
    rfl
  · intro y
    rw [adj,rows]

end Rows

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro G _ tf sat lo hi deg bad ind x
  exact Rows.final_bound G tf sat lo hi deg bad ind x
