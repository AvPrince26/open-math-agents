import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378348
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378724

/- Move selected columns of the neighborhood cut and collect gains
   on independent subsets of the exterior. Five small tables bound
   neighborhood weights. Five more treat a distinguished incident edge.
   Comparing the two orientations cancels the three mixed moments.
   Every integer comparison is checked by the kernel. -/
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

/- The optional distinguished column is used only in the argument for
   an adjacent pair. If it is absent, every tag and every extra rate is
   zero. In either case the same intersection checker is used. -/
structure Extra where
  b : ℤ
  q : ℤ
  w : ℕ
  p : ℕ
  t : ℕ

structure Entry where
  tag : ℕ
  d : ℕ
  s : ℕ
  off : ℤ
  r : Rates
  h : Extra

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
    · exact ⟨⟨0,0,0,0,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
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

def plane0 : Plane := ⟨(-10274),15862,2612,302,7⟩

def entries0 : List Entry :=
  [⟨0,3,1,319,⟨0,(-2639),5402,11029,0,0,3236,0,0,0,3880,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,3,2,322,⟨0,1005,2869,0,0,0,134,0,0,0,3026,347,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,4,1,318,⟨0,(-2953),4772,8546,976,21502,523,0,0,0,3576,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,4,2,323,⟨0,(-532),3080,6346,0,0,2288,0,0,0,3098,380,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,4,3,311,⟨0,1343,3305,0,0,0,0,0,0,0,912,1173,604,0,0,14,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,2,317,⟨0,(-2684),4744,660,0,355,3032,0,0,0,3822,463,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,3,322,⟨0,0,3456,2613,0,0,771,0,0,0,2322,815,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,4,308,⟨0,1883,0,0,0,0,0,0,0,0,622,14,1450,154,431,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,2,321,⟨(-14836),460,1168,(-1186),5462,6285,0,0,0,0,2106,490,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,3,322,⟨1286,(-1526),3359,6247,0,369,2431,0,0,0,3258,322,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,4,319,⟨0,2244,0,0,0,1738,0,0,0,0,878,90,1344,692,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,5,327,⟨0,2856,0,0,0,517,0,0,0,0,66,0,728,0,544,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,3,323,⟨(-15163),2880,(-2744),(-1821),3105,911,704,1122,0,0,2230,0,142,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,4,323,⟨318,734,0,(-1419),0,1560,0,0,0,0,1450,232,724,1014,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,5,323,⟨118,979,3108,0,0,1651,0,0,0,0,958,0,830,1100,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,6,336,⟨0,2183,1295,0,0,43,0,0,0,0,384,0,494,0,1091,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,3,297,⟨(-8769),0,(-2122),(-5905),5725,2255,0,0,0,0,1418,0,986,254,0,140,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,4,318,⟨0,2918,(-5185),(-4999),0,0,783,0,0,0,1700,0,624,300,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,5,315,⟨17998,0,(-3037),(-28028),0,690,0,0,0,0,0,0,916,1574,358,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,6,325,⟨0,3426,673,(-29044),0,292,699,0,0,0,80,0,496,1438,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,7,318,⟨0,(-2760),13838,(-11691),0,2184,0,0,0,0,538,0,514,2082,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,4,338,⟨(-5037),0,(-3558),(-11769),7101,0,0,1980,0,0,2170,0,666,510,0,410,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,5,296,⟨14279,272,(-5300),(-24473),285,748,0,0,0,0,192,0,736,1822,289,166,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,6,315,⟨22642,(-1458),0,(-54859),5018,416,2355,0,0,0,0,0,604,3176,0,1326,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,7,331,⟨0,2510,4366,(-46506),3519,0,2539,0,0,0,114,0,394,1154,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,8,302,⟨(-5277),(-35),14682,(-21323),0,0,0,0,0,0,1314,0,170,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,9,5986,⟨0,8329,0,0,0,0,0,0,0,0,0,0,136,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩]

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
  [⟨0,3,1,4983,⟨0,(-859799),10815063,36536502,0,0,4671407,0,0,0,10751300,0,0,0,0,0,1098708⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,3,2,4984,⟨0,6011773,0,0,0,0,1777071,0,0,0,5681582,0,0,833062,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,4,1,4982,⟨(-5529145),(-8488592),27100591,24129256,11193570,0,0,35853023,0,0,11796132,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,4,2,4978,⟨0,0,8646173,5913289,981827,0,5297724,0,0,0,7712550,0,0,243910,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,4,3,5007,⟨0,218650,7907966,0,0,0,0,0,0,0,4267524,1131362,2173100,1231854,0,35038,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,1,4979,⟨(-74393985),(-9530745),44148862,10438748,15394732,0,0,0,0,0,12741612,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,2,4984,⟨(-57294147),(-3231377),23580960,(-3233339),17665163,0,0,0,11910577,0,7339262,0,0,2396422,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,3,4947,⟨0,411355,5396598,1243320,0,0,1345787,0,0,0,4781994,357312,677310,0,0,150040,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,4,4982,⟨20891564,(-2783891),5992353,0,0,0,0,0,0,0,3144024,0,2578460,1647226,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,2,4981,⟨(-70771321),599455,22208003,(-5602610),17119596,0,0,21796571,0,0,3724852,735289,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,3,4981,⟨(-50181074),9093936,(-195983),10648508,0,0,1346416,0,0,0,3760424,300556,425312,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,4,4980,⟨8903825,(-8737174),16347970,0,0,0,0,0,0,0,4238966,0,1980680,3028702,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,5,4976,⟨26187421,(-21248112),30720496,0,0,0,0,0,0,0,7342066,0,1364020,6695814,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,2,4980,⟨(-117665083),698907,32485825,(-10478748),6792559,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,3,4978,⟨(-90187672),7870478,10245243,(-6171624),11246530,0,0,0,6037325,0,2293510,130897,288956,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,4,4977,⟨(-8533779),(-4809695),11322924,(-4697239),0,0,0,0,0,0,3153288,0,1599120,1912872,0,186712,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,5,4972,⟨21317034,(-18350182),26230474,(-30098518),0,0,0,0,0,0,3818336,0,1440848,5875954,0,193236,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,6,4974,⟨24847839,(-39856760),66619747,0,0,0,0,0,0,0,11144678,0,591248,4924652,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,3,4968,⟨(-90542509),0,22999304,(-14177214),15358820,0,0,17411372,0,0,0,0,2015564,425816,0,88754,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,4,4982,⟨(-67436696),6884518,5113977,(-7309046),1682061,0,648209,0,0,0,1178984,0,1011920,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,5,4981,⟨18936986,(-17813712),23813732,(-44269960),0,0,0,0,0,0,419784,0,1411158,3528000,801322,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,6,4984,⟨63047881,(-44001611),56880059,(-74522339),0,0,0,0,0,0,4887634,0,863274,12593666,0,1060940,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,7,4999,⟨19141223,(-65336555),105650060,0,0,0,0,0,0,0,14717606,0,271456,8233020,2838296,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,3,4987,⟨(-70709132),(-17592751),47402927,(-22499715),9189935,0,0,0,0,0,0,0,4921636,1214690,0,294232,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,4,5004,⟨(-100758962),5063272,13398798,(-14089739),9699049,0,0,0,4778161,0,0,0,1085606,0,0,183366,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,5,4968,⟨(-28532178),(-7240045),16929462,(-31222392),0,242909,0,0,0,0,0,0,944796,2574330,97819,495098,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,6,4984,⟨42805515,(-30067364),34814246,(-95718293),0,357180,0,0,0,0,0,0,1007876,9980162,337331,3293390,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,7,4995,⟨68541918,(-49096199),55330232,(-139545987),3310200,0,0,0,0,0,2955456,0,921976,14192680,4190148,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,8,4986,⟨0,(-54320646),103295280,0,0,0,0,0,0,0,13178972,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,9,4981,⟨16125864,(-39454068),69886501,0,0,0,0,0,0,0,11544636,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩]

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
  [⟨0,3,1,285,⟨0,(-2694),4648,30871,0,0,2143,0,430,0,4736,0,0,0,0,0,286⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,3,2,279,⟨0,0,2818,12568,0,0,1020,0,0,0,2076,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,4,1,285,⟨0,(-6526),11298,8957,4159,0,2197,8614,0,0,9606,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,4,2,279,⟨0,0,679,19741,0,0,2674,0,0,0,1486,124,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,4,3,267,⟨0,589,0,2188,0,1640,1,0,0,0,972,216,152,0,0,360,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,1,277,⟨(-9352),(-6977),14280,5787,943,22178,0,0,0,0,9456,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,2,280,⟨(-2328),(-2199),3565,14105,0,0,1518,0,0,0,2330,438,0,0,0,0,526⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,3,281,⟨0,201,0,2517,0,919,715,0,0,0,1506,84,0,0,0,238,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,4,273,⟨0,0,0,0,0,0,0,0,0,0,552,181,316,0,537,132,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,2,280,⟨(-14908),(-867),4274,0,7049,1973,0,8806,0,0,2278,455,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,3,283,⟨4240,(-168),(-527),5746,0,0,1834,0,0,0,1776,9,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,4,276,⟨3772,0,0,0,0,594,317,0,0,0,916,0,562,270,143,92,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,5,283,⟨0,440,0,0,0,0,0,0,0,0,614,0,284,0,838,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,2,269,⟨(-17204),(-390),2871,(-4460),0,5073,0,0,0,0,140,1319,0,236,0,34,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,3,276,⟨(-10998),600,558,811,3376,0,507,0,3608,0,1514,29,648,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,4,282,⟨1769,0,(-437),(-148),0,0,450,0,0,0,996,44,406,982,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,5,276,⟨2140,185,554,(-10180),0,371,0,0,0,0,684,0,386,1272,0,374,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,6,288,⟨(-1359),0,3107,0,0,0,0,0,0,0,792,0,186,1872,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,3,293,⟨(-7796),0,0,(-4084),6123,786,0,8057,0,0,0,215,1300,22,0,38,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,4,271,⟨0,973,(-3404),(-7350),0,0,0,0,0,0,0,73,434,1614,6,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,5,290,⟨18393,(-2101),(-2721),(-32290),668,0,104,0,0,0,0,0,476,2402,78,2060,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,6,278,⟨2712,690,0,(-40054),0,0,2173,0,0,0,76,0,178,2278,207,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,7,277,⟨(-10730),0,7407,(-37012),0,0,306,0,0,0,944,0,148,970,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,8,283,⟨0,2076,3661,0,0,0,0,0,0,0,1004,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,3,281,⟨0,(-2511),1718,(-7271),0,3957,0,0,0,0,0,0,3188,0,0,122,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,4,284,⟨0,(-1675),(-912),(-11314),6068,0,0,0,1676,0,0,0,896,1318,162,106,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,5,278,⟨13588,(-1371),(-2920),(-22385),219,11,645,0,0,0,0,0,406,1552,318,500,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,6,289,⟨13239,(-1314),(-1439),(-47207),3916,0,432,0,0,0,0,0,232,2402,1085,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,7,271,⟨0,122,2727,(-57132),0,0,7149,0,0,0,0,0,194,2576,0,0,0⟩,⟨0,0,0,0,0⟩⟩]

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
  [⟨0,3,1,4366,⟨48089,(-170167),291144,1945212,0,0,7345,737196,0,0,120034,0,0,0,0,0,54642⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,3,2,4373,⟨0,(-36081),333447,108719,0,0,0,0,0,0,58062,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,4,1,4366,⟨380561,(-781388),1147586,1371766,296041,0,0,857309,132515,0,220318,0,0,0,0,0,151896⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,4,2,4376,⟨39022,169891,(-258350),1643052,0,0,0,0,0,0,78676,15453,0,8368,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,4,3,4331,⟨0,0,70138,8835,0,0,0,0,0,0,56680,8337,79346,0,17131,3986,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,1,4376,⟨(-536930),(-1018975),1781046,426008,883805,0,0,1129585,0,0,489084,0,0,94522,0,0,9532⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,2,4371,⟨(-6097),(-219102),333202,807005,0,0,41554,660866,0,0,139068,6328,0,0,0,0,59736⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,3,4372,⟨0,0,0,0,0,0,0,0,0,0,34398,16300,33808,0,15068,4440,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,4,4371,⟨0,(-112761),281618,0,0,0,0,0,0,0,160644,0,44946,143416,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,1,4373,⟨(-597457),(-1042373),1841178,349758,922738,0,0,0,0,0,464052,0,0,58590,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,2,4374,⟨(-508776),(-335088),591676,242942,343153,0,0,652600,141569,0,108934,8990,0,38080,0,0,29642⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,3,4373,⟨(-292499),280849,(-415979),482100,0,0,0,0,0,0,27488,2249,38736,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,4,4368,⟨63545,(-119408),241910,(-155179),0,0,0,0,0,0,112540,0,39342,117954,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,5,4374,⟨0,(-679266),1311479,0,0,0,0,0,0,0,284886,0,15148,224586,0,2364,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,2,4366,⟨(-889512),(-540794),987954,(-6145),629624,0,0,530678,0,0,125156,0,0,75460,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,3,4374,⟨(-420565),54331,(-45973),148452,12002,0,59388,277260,0,0,91414,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,4,4363,⟨0,43102,(-85636),(-104903),0,0,0,0,0,0,74742,0,28018,52954,0,8762,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,5,4362,⟨221212,(-326964),590883,(-1130207),0,0,0,0,0,0,138984,0,21708,170844,0,6998,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,6,4360,⟨0,(-1063697),2080370,0,0,0,0,0,0,0,368998,0,4308,244126,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,2,4373,⟨(-1003044),(-849066),1463279,(-97137),678373,0,0,0,0,0,101854,10772,0,122718,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,3,4369,⟨(-643464),(-137101),256575,(-33749),272149,15929,44188,423079,0,0,83514,0,0,23528,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,4,4374,⟨(-582879),350464,(-539483),(-349758),0,0,0,0,0,0,0,0,23952,5004,5142,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,5,4365,⟨720420,(-32512),(-172073),(-1677038),0,0,0,0,0,0,0,0,31492,108022,10863,67094,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,6,4371,⟨872447,(-631583),686894,(-3570497),114142,0,0,0,0,0,88446,0,21104,371362,109255,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,7,4372,⟨0,(-1368547),2696402,(-251298),0,0,0,0,0,0,406222,0,5080,260514,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,8,4372,⟨0,(-1212361),2785828,0,0,0,0,0,0,0,445530,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,3,4364,⟨(-139865),(-404463),504351,(-205563),310590,6826,38933,355578,0,0,18020,0,51450,52400,0,3610,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,4,4383,⟨0,(-31665),(-214661),(-776375),241591,83537,0,316433,0,0,0,0,35948,28338,25613,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,5,4363,⟨141460,153581,(-430100),(-1509766),175711,9142,0,0,0,0,0,0,20976,44032,24847,39876,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,6,4367,⟨932079,(-215933),0,(-3118998),84125,0,53061,0,0,0,0,0,25216,169800,122933,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,7,4389,⟨1044329,(-944036),1287637,(-3839520),0,0,116434,0,0,0,156372,0,18744,574474,0,0,0⟩,⟨0,0,0,0,0⟩⟩]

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
  [⟨0,3,1,279,⟨41079,(-37612),46502,328145,0,0,2146,74759,0,0,14140,0,0,0,0,0,7704⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,3,2,285,⟨0,0,23963,145390,0,0,4304,0,0,0,8360,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,4,1,290,⟨78016,(-109563),146597,178675,29024,0,0,105784,33107,0,33400,0,0,0,0,0,18686⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,4,2,286,⟨15459,11538,(-22786),225294,0,0,7711,0,0,0,7920,1527,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,4,3,261,⟨0,1240,472,0,0,0,0,0,0,0,15758,0,5058,0,0,3958,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,1,280,⟨(-5615),(-100999),153085,80392,72947,0,0,117138,0,0,56276,0,0,4266,0,0,3586⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,2,276,⟨26363,(-31515),32289,135543,0,0,0,80196,0,15188,12878,2466,0,0,0,0,8748⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,3,302,⟨0,0,(-117),24555,0,0,3588,0,0,0,15062,0,0,0,1325,548,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,5,4,279,⟨0,0,0,0,0,0,0,0,0,0,13884,0,2772,0,5131,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,1,281,⟨0,(-103571),153778,47312,81952,0,0,0,0,0,56814,0,0,1696,0,0,1800⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,2,280,⟨(-15306),(-35431),40780,64765,24633,0,0,62253,19477,0,9574,3115,0,0,0,0,8076⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,3,287,⟨0,28593,(-53560),66314,0,0,5280,0,0,0,3378,500,1726,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,4,297,⟨0,3716,0,0,0,0,0,0,0,0,10802,0,2148,6378,963,550,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,6,5,287,⟨0,(-22051),52552,0,0,0,0,0,0,0,11194,0,3108,26380,0,1030,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,2,283,⟨(-48886),(-30539),38100,(-5294),61183,0,0,61681,0,0,11966,928,0,1752,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,3,290,⟨94,10305,(-31481),30474,0,0,7403,23203,0,0,9066,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,4,283,⟨0,17599,(-32411),0,0,0,0,0,0,0,4942,1282,1176,7192,0,142,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,5,292,⟨1547,0,11153,(-111811),0,0,0,0,0,0,9892,0,2220,15686,0,2252,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,7,6,297,⟨0,(-72666),150302,0,0,0,0,0,0,0,30362,0,912,32058,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,2,281,⟨(-72357),(-46350),59506,(-19014),59665,0,0,0,0,0,6404,3126,0,5018,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,3,302,⟨(-46320),493,(-14184),(-3092),29037,0,7631,32340,6492,0,9234,0,1610,0,0,8,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,4,287,⟨(-14507),42142,(-82216),(-32917),0,0,0,0,0,0,0,0,2464,4894,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,5,281,⟨83101,16391,(-56432),(-202672),0,0,0,0,0,0,0,0,2962,13046,979,10248,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,6,285,⟨49209,0,(-30061),(-436506),0,0,0,0,0,0,312,0,2214,30056,16357,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,7,284,⟨(-75512),(-82874),198095,(-116991),0,0,0,0,0,0,35564,0,600,32744,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,8,8,280,⟨0,(-86023),240286,0,0,0,0,0,0,0,39492,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,3,296,⟨(-10397),(-21771),0,(-20744),52016,0,0,54555,0,0,2206,222,8200,3194,0,440,1320⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,4,292,⟨80143,2831,(-62881),(-99314),27735,2255,0,32628,0,0,0,0,5414,3946,3224,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,5,281,⟨67937,28609,(-82908),(-180982),14895,311,0,0,0,0,0,0,2178,12030,0,10348,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,6,293,⟨74364,12202,(-49232),(-360167),2459,0,11423,0,0,0,0,0,2294,17554,12063,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,7,267,⟨(-50086),(-49939),131638,(-444280),0,0,85886,0,0,0,26826,0,604,23478,0,0,0⟩,⟨0,0,0,0,0⟩⟩]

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

/- The center and an adjacent vertex both have degree nine. Mark the
   column of the latter vertex. Y consists of the eight rows using this
   column. Its complement in the rows has a total degree deficit that
   bounds the two available gains. -/
def tax (d : ℕ) := if d = 9 then 30 else if d = 8 then 31 else 26

structure Pivot where
  b : Frame
  p : Fin 25
  full : b.a = 9
  mem : p ∈ b.A
  deg : b.d p = 9
  h : ℕ
  large : 4 ≤ b.g
  high : 4 ≤ h
  opposite : (∑ x ∈ b.col p, b.d x) + 9 + 26 + h = b.m
  wt : ∀ x ∈ b.C, (∑ a ∈ b.S x, b.d a) + (∑ y ∈ b.D x, b.d y) + tax (b.d x) ≤ b.m

abbrev Pivot.Y (v : Pivot) := v.b.col v.p
abbrev Pivot.tag (v : Pivot) := v.b.i {v.p}
abbrev Pivot.q (v : Pivot) := 11-v.b.g-v.h
abbrev Pivot.miss (v : Pivot) (x) := defect (v.tag x) (v.b.d x)

lemma header (v : Pivot) : v.b.C.card = 15 ∧ v.Y.card = 8 := by
  have n := v.b.nc
  have a := v.full
  have k := v.b.side.2.2
  have d : v.Y.card + v.b.k = v.b.d v.p := (v.b.cols v.p v.mem).1
  have h := v.deg
  omega

lemma mark (v : Pivot) (x) (hx : x ∈ v.b.C) :
    v.tag x = if x ∈ v.Y then 1 else 0 := by
  have eq : x ∈ v.Y ↔ v.p ∈ v.b.S x := by simp [Pivot.Y,Frame.col,hx]
  simp only [Pivot.tag,Frame.i,eq]
  by_cases h : v.p ∈ v.b.S x <;> simp [h]

lemma marked_sum (v : Pivot) (f : Fin 25 → ℕ) :
    (∑ x ∈ v.b.C, v.tag x * f x) = ∑ x ∈ v.Y, f x := by
  have y : v.b.C.filter (fun x => x ∈ v.Y) = v.Y :=
    by rw [filter_mem_eq_inter,inter_eq_right.mpr (show v.Y ⊆ v.b.C from filter_subset _ _)]
  conv_rhs => rw [← y, sum_filter]
  exact sum_congr rfl fun x hx => by rw [mark v x hx,ite_mul,one_mul,zero_mul]

lemma header_totals (v : Pivot) :
    (∑ x ∈ v.b.C, v.tag x) = 8 ∧
    (∑ x ∈ v.b.C, v.miss x) + v.b.g + v.h = 11 := by
  have n := header v
  have tags := marked_sum v (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul,n.2] at tags
  have calcRow (x) (hx : x ∈ v.b.C) :
      v.miss x + v.b.d x + 9*v.tag x = 9 + v.tag x*v.b.d x := by
    have := v.b.limit x
    unfold Pivot.miss defect
    rw [mark v x hx]
    split <;> simp only [tsub_zero,tsub_self,one_mul,zero_mul,mul_zero,mul_one] <;> omega
  have s : (∑ x ∈ v.b.C, (v.miss x + v.b.d x + 9*v.tag x)) =
      ∑ x ∈ v.b.C, (9 + v.tag x*v.b.d x) := sum_congr rfl calcRow
  have sz := v.b.defC
  rw [v.b.side.2.2,v.full,one_mul] at sz
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,tags,
    sum_const,smul_eq_mul,n.1,marked_sum] at s
  have w : (∑ x ∈ v.Y, v.b.d x) + 9 + 26 + v.h = v.b.m := v.opposite
  have q := q_identity v.b
  exact ⟨tags,by omega⟩

lemma header_limit (v : Pivot) :
    v.b.g + v.h ≤ 11 ∧ (∑ x ∈ v.b.C, v.miss x) = v.q := by
  have h := (header_totals v).2
  unfold Pivot.q
  omega

lemma marked_erase (v : Pivot) (x) (f : Fin 25 → ℕ) :
    (∑ y ∈ v.b.C.erase x, v.tag y * f y) = ∑ y ∈ v.Y.erase x, f y := by
  have eq : (v.b.C.erase x).filter (fun y => y ∈ v.Y) = v.Y.erase x := by
    ext y
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩
  conv_rhs => rw [← eq, sum_filter]
  exact sum_congr rfl fun y hy =>
    by rw [mark v y (mem_erase.mp hy).2,ite_mul,one_mul,zero_mul]

def retained (p f : ℕ) (e : Bool) := if 0 < p ∧ e then f-2 else f

lemma pivot_low (v : Pivot) (x) (hx : x ∈ v.b.C) :
    (∑ y ∈ v.b.C.erase x, v.tag y * retained (v.b.p x) (v.b.p y) (v.b.e x y)) +
      v.b.p x ≤ v.b.g := by
  rw [marked_erase]
  let b := v.b
  have sub : v.Y.erase x ⊆ b.C.erase x :=
    fun y hy => mem_erase.mpr ⟨(mem_erase.mp hy).1,(mem_filter.mp (mem_erase.mp hy).2).1⟩
  have ind : ∀ y ∈ v.Y.erase x, ∀ z ∈ v.Y.erase x, z ∉ b.D y :=
    fun y hy z hz => star_ind b v.p y (mem_erase.mp hy).2 z (mem_erase.mp hz).2
  have zero := no_internal b _ ind
  by_cases pos : 0 < b.p x
  · have cut := peel b.C b.D b.p b.g
      (fun z hz y hy => ⟨fun h => (b.edge z hz y h).1,fun h => (b.edge y hy z h).1⟩)
      (fun y hy => (b.inner y hy).1) (fun z hz y _ h => (b.edge z hz y h).2.2)
      (low_budget b) x hx
    have low := cut.2.2 _ sub
    rw [zero,add_zero] at low
    have gain := Nat.add_le_add_right low (b.p x)
    rw [Nat.sub_add_cancel cut.1] at gain
    refine le_trans (le_of_eq (congrArg (· + b.p x) (sum_congr rfl ?_))) gain
    intro y _
    change retained (b.p x) (b.p y) (b.e x y) = _
    by_cases h : y ∈ b.D x <;> simp [retained,Frame.e,pos,h]
  · have low := low_budget b _ (sub.trans (erase_subset _ _))
    rw [zero,add_zero] at low
    have e : v.b.p x = 0 := Nat.eq_zero_of_not_pos pos
    simpa only [retained,e,lt_self_iff_false,false_and,if_false,add_zero] using low

def boosted (v d s : ℕ) := d+2*v-2*s

lemma pivot_high (v : Pivot) (x) (hx : x ∈ v.b.C) :
    (∑ y ∈ v.b.C.erase x, v.tag y * outsideGain (v.b.s x) (v.b.d x-v.b.s x)
      (v.b.d y) (v.b.s y) (v.b.e x y)) + boosted (v.tag x) (v.b.d x) (v.b.s x) ≤ v.b.g+9 := by
  rw [marked_erase, mark v x hx, ← v.deg]
  have st : v.b.s x + v.b.t x = v.b.d x := (v.b.rows x hx).2.2.1
  have eq : v.b.d x-v.b.s x = v.b.t x := by omega
  rw [eq]
  by_cases hy : x ∈ v.Y
  · rw [if_pos hy,boosted,mul_one]
    have h := star_bound v.b v.p v.mem
    change (∑ y ∈ v.Y, v.b.f y) ≤ _ at h
    rw [← sum_erase_add _ _ hy] at h
    refine le_trans (le_of_eq (congrArg (· + v.b.f x) (sum_congr rfl ?_))) h
    intro y hy'
    have ne := star_ind v.b v.p x hy y (mem_erase.mp hy').2
    simp only [outsideGain,Frame.e,decide_eq_true_eq,ne,and_false,if_false,Frame.f]
  · rw [if_neg hy,boosted,mul_zero,add_zero,erase_eq_of_notMem hy]
    exact beside v.b x hx v.p (mem_sdiff.mpr ⟨v.mem,fun h => hy (mem_filter.mpr ⟨hx,h⟩)⟩)

def addFace (d s tag f z i : ℕ) (e : Bool) (r : Extra) : ℤ :=
  r.b*tag + r.q*defect tag f + (r.w:ℤ)*((i+(if e then f else 0):ℕ):ℤ) +
    (r.p:ℤ)*((tag*retained (minor d s) (minor f z) e:ℕ):ℤ) +
    (r.t:ℤ)*((tag*outsideGain s (d-s) f z e:ℕ):ℤ)

def addCredit (m g h tag d s : ℕ) (r : Extra) : ℤ :=
  r.b*(8-(tag:ℤ)) + r.q*((((11-g-h:ℕ):ℤ))-defect tag d) +
    (r.w:ℤ)*((m:ℤ)-tax d-2*s) + (r.p:ℤ)*((g:ℤ)-minor d s) +
    (r.t:ℤ)*((g:ℤ)+9-boosted tag d s)

set_option maxHeartbeats 850000 in
lemma add_bound (v : Pivot) (x) (hx : x ∈ v.b.C) (r : Extra) :
    (∑ y ∈ v.b.C.erase x, addFace (v.b.d x) (v.b.s x) (v.tag y)
      (v.b.d y) (v.b.s y) (v.b.over x y) (v.b.e x y) r) ≤
    addCredit v.b.m v.b.g v.h (v.tag x) (v.b.d x) (v.b.s x) r := by
  have B : (∑ y ∈ v.b.C.erase x, (v.tag y:ℤ)) = 8-(v.tag x:ℤ) := by
    have h := (header_totals v).1
    rw [← sum_erase_add _ _ hx] at h
    rw [← Nat.cast_sum]
    omega
  have Q : (∑ y ∈ v.b.C.erase x, (defect (v.tag y) (v.b.d y):ℤ)) =
      (v.q:ℤ)-defect (v.tag x) (v.b.d x) := by
    have h := (header_limit v).2
    rw [← sum_erase_add _ _ hx] at h
    dsimp only [Pivot.miss] at h
    rw [← Nat.cast_sum]
    omega
  have W : (∑ y ∈ v.b.C.erase x,
      ((v.b.over x y+(if v.b.e x y then v.b.d y else 0):ℕ):ℤ)) ≤
      (v.b.m:ℤ)-tax (v.b.d x)-2*v.b.s x := by
    have h := v.wt x hx
    rw [← sum_support v.b x hx] at h
    rw [← Nat.cast_sum,sum_add_distrib,e_sum v.b x hx v.b.d]
    omega
  have U : (∑ y ∈ v.b.C.erase x,
      ((v.tag y * retained (v.b.p x) (v.b.p y) (v.b.e x y):ℕ):ℤ)) ≤
      (v.b.g:ℤ)-v.b.p x := by
    rw [← Nat.cast_sum]
    have := pivot_low v x hx
    omega
  have T : (∑ y ∈ v.b.C.erase x,
      ((v.tag y * outsideGain (v.b.s x) (v.b.d x-v.b.s x) (v.b.d y) (v.b.s y)
        (v.b.e x y):ℕ):ℤ)) ≤
      (v.b.g:ℤ)+9-boosted (v.tag x) (v.b.d x) (v.b.s x) := by
    rw [← Nat.cast_sum]
    have := pivot_high v x hx
    omega
  simp only [addFace,addCredit,sum_add_distrib,← mul_sum,B,Q]
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left W (Int.natCast_nonneg r.w)))
    (mul_le_mul_of_nonneg_left U (Int.natCast_nonneg r.p)))
    (mul_le_mul_of_nonneg_left T (Int.natCast_nonneg r.t))

/- The three mixed moments count ordered incidence pairs in a column.
   The vertical term in one orientation is a column count in the other.
   Scale the (1,1) term by fifteen to keep the arithmetic integral. -/
structure Factors where
  zz : ℤ
  zo : ℤ
  oo : ℤ

structure Shift where
  k : Factors
  c : ℤ
  y : ℤ
  q : ℤ

def cross (k : Factors) (u v : ℕ) : ℤ :=
  k.zz*(1-(u:ℤ))*(1-(v:ℤ)) + k.zo*(1-(u:ℤ))*v + 15*k.oo*u*v

def energy (k : Factors) (r s : ℤ) := k.zz*r*(r-1) + k.zo*r*s + 15*k.oo*s*(s-1)

def vertical (k : Factors) (d s : ℕ) := energy k ((d-s:ℕ):ℤ) ((s-1:ℕ):ℤ)

def loadY (v : Pivot) (a : Fin 25) : ℤ := ∑ x ∈ v.b.col a, (v.tag x:ℤ)
def loadR (v : Pivot) (a : Fin 25) : ℤ := ∑ x ∈ v.b.col a, (1-(v.tag x:ℤ))

lemma own_column (v : Pivot) (k : Factors) :
    energy k (loadR v v.p) (loadY v v.p) = 15*(56*k.oo) := by
  have one (x) (hx : x ∈ v.Y) : v.tag x = 1 := by
    rw [mark v x (mem_filter.mp hx).1, if_pos hx]
  have r : loadR v v.p = 0 := by
    refine sum_eq_zero fun x hx => ?_
    rw [one x hx]
    simp
  have s : loadY v v.p = 8 := by
    unfold loadY
    have e : (∑ x ∈ v.Y, (v.tag x:ℤ)) = ∑ _x ∈ v.Y, (1:ℤ) :=
      sum_congr rfl fun x hx => by rw [one x hx]; rfl
    change (∑ x ∈ v.Y, (v.tag x:ℤ)) = _
    rw [e,sum_const,nsmul_eq_mul,(header v).2]
    norm_num
  rw [r,s,energy]
  ring1

lemma product_column (v : Pivot) (k : Factors) (a : Fin 25) :
    (∑ x ∈ v.b.col a, ∑ y ∈ (v.b.col a).erase x, cross k (v.tag x) (v.tag y)) =
      energy k (loadR v a) (loadY v a) := by
  have diag (x) (hx : x ∈ v.b.col a) :
      cross k (v.tag x) (v.tag x) = k.zz*(1-(v.tag x:ℤ))+15*k.oo*v.tag x := by
    rw [mark v x (mem_filter.mp hx).1]
    split <;> simp [cross]
  have one (x) (hx : x ∈ v.b.col a) :
      (∑ y ∈ (v.b.col a).erase x, cross k (v.tag x) (v.tag y)) =
        (k.zz*loadR v a + k.zo*loadY v a-k.zz)*(1-(v.tag x:ℤ)) +
        (15*k.oo*loadY v a-15*k.oo)*v.tag x := by
    have h := sum_erase_add (v.b.col a) (fun y => cross k (v.tag x) (v.tag y)) hx
    rw [diag x hx] at h
    conv_rhs at h =>
      simp only [cross,sum_add_distrib,← mul_sum]
    dsimp only [loadY,loadR]
    linarith only [h]
  rw [sum_congr rfl one,sum_add_distrib,← mul_sum,← mul_sum]
  unfold energy loadR loadY
  ring1

lemma column_products (b : Frame) (f : Fin 25 → Fin 25 → ℤ) :
    (∑ x ∈ b.C, ∑ y ∈ b.C.erase x, f x y * b.over x y) =
      ∑ a ∈ b.A, ∑ x ∈ b.col a, ∑ y ∈ (b.col a).erase x, f x y := by
  have one (x) (hx : x ∈ b.C) (y) :
      f x y * b.over x y =
      ∑ a ∈ b.A, if a ∈ b.S x then (if a ∈ b.S y then f x y else 0) else 0 := by
    rw [← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
      inter_eq_right.mpr (b.rows x hx).1,sum_const,nsmul_eq_mul,inter_comm,mul_comm]
  have erase (a x) : (b.col a).erase x = (b.C.erase x).filter (fun y => a ∈ b.S y) := by
    ext y
    simp only [Frame.col,mem_erase,mem_filter,and_assoc]
  calc
    _ = ∑ x ∈ b.C, ∑ y ∈ b.C.erase x, ∑ a ∈ b.A,
          if a ∈ b.S x then (if a ∈ b.S y then f x y else 0) else 0 := by
      exact sum_congr rfl fun x hx => sum_congr rfl fun y _ => one x hx y
    _ = ∑ x ∈ b.C, ∑ a ∈ b.A, if a ∈ b.S x then
          (∑ y ∈ (b.col a).erase x, f x y) else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [erase,sum_filter]
      by_cases h : a ∈ b.S x <;> simp [h]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => by rw [Frame.col,sum_filter]

noncomputable def mixed (v : Pivot) (k : Factors) :=
  ∑ x ∈ v.b.C, ∑ y ∈ v.b.C.erase x, cross k (v.tag x) (v.tag y)*v.b.over x y
def selfPart (v : Pivot) (k : Factors) :=
  ∑ x ∈ v.Y, vertical k (v.b.d x) (v.b.s x)

structure Reverse (v w : Pivot) : Prop where
  mass : v.b.m = w.b.m
  slack : v.h = w.b.g
  matched : v.b.A.erase v.p = w.Y
  counts : ∀ a ∈ w.Y, loadR v a = (w.b.t a:ℤ) ∧ loadY v a = ((w.b.s a-1:ℕ):ℤ)

lemma exchange (v w : Pivot) (swap : Reverse v w) (k : Factors) :
    mixed v k = selfPart w k + 15*(56*k.oo) := by
  unfold mixed selfPart
  rw [column_products v.b (fun x y => cross k (v.tag x) (v.tag y))]
  simp_rw [product_column v k]
  rw [← sum_erase_add _ _ v.mem,own_column,swap.matched]
  refine congrArg (· + 15*(56*k.oo)) (sum_congr rfl fun a ha => ?_)
  obtain ⟨yr,yy⟩ := swap.counts a ha
  have st : w.b.s a + w.b.t a = w.b.d a := (w.b.rows a (mem_filter.mp ha).1).2.2.1
  rw [yr,yy,vertical,show w.b.d a-w.b.s a = w.b.t a by omega]

def turnover (m g h tag d s : ℕ) (u : Shift) :=
  u.y*(15*(tag:ℤ)-8) + u.q*(15*(defect tag d:ℤ)-((11-g-h:ℕ):ℤ)) +
  u.c*(99-(m:ℤ)) - (tag:ℤ)*vertical u.k d s - 56*u.k.oo

def value (v : Pivot) (u : Shift) (x) :=
  turnover v.b.m v.b.g v.h (v.tag x) (v.b.d x) (v.b.s x) u
def exchangeValue (v : Pivot) (u : Shift) (x y) :=
  cross u.k (v.tag x) (v.tag y)*v.b.over x y

lemma turnover_sum (v : Pivot) (u : Shift) :
    (∑ x ∈ v.b.C, value v u x) =
      15*u.c*(99-(v.b.m:ℤ)) - selfPart v u.k - 15*(56*u.k.oo) := by
  have one : (∑ x ∈ v.b.C, (v.tag x:ℤ)) = 8 := by
    rw [← Nat.cast_sum,(header_totals v).1]
    rfl
  have two : (∑ x ∈ v.b.C, (defect (v.tag x) (v.b.d x):ℤ)) =
      ((11-v.b.g-v.h:ℕ):ℤ) := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (header_limit v).2
  have self : (∑ x ∈ v.b.C, (v.tag x:ℤ)*vertical u.k (v.b.d x) (v.b.s x)) =
      selfPart v u.k := by
    have y : v.b.C.filter (fun x => x ∈ v.Y) = v.Y :=
      by rw [filter_mem_eq_inter,inter_eq_right.mpr (show v.Y ⊆ v.b.C from filter_subset _ _)]
    unfold selfPart
    conv_rhs => rw [← y,sum_filter]
    refine sum_congr rfl fun x hx => ?_
    rw [mark v x hx]
    split <;> simp
  simp only [value,turnover,sum_sub_distrib,sum_add_distrib,← mul_sum,
    sum_const,nsmul_eq_mul,one,two,self,(header v).1,Nat.cast_ofNat]
  ring1

def surplus (v w : Pivot) (u : Shift) :=
  selfPart w u.k - selfPart v u.k + 15*u.c*(99-(v.b.m:ℤ))

lemma flip_sign (v w : Pivot) (vw : Reverse v w) (r s : Shift)
    (same : r.k = s.k) (flip : r.c = -s.c) :
    surplus v w r + surplus w v s = 0 := by
  rw [surplus,surplus,flip,same,vw.mass]
  ring1

def joint (g : ℕ) (u : Plane) (k : Shift) (x y : Entry) (i : ℕ) (e : Bool) :=
  face 9 g x.d x.s y.d y.s i e x.r +
    addFace x.d x.s y.tag y.d y.s i e x.h + x.off - deduct 9 i u + cross k.k x.tag y.tag*i

def priced (m g h : ℕ) (u : Plane) (k : Shift) (x : Entry) :=
  decide (credit 9 m g x.d x.s x.r + addCredit m g h x.tag x.d x.s x.h + 14*x.off <
    subsidy 9 m g g x.d x.s u + turnover m g h x.tag x.d x.s k)

def pricedAt (g lo hi : ℕ) (u : Plane) (k : Shift) (x : Entry) :=
  through 97 (fun m => through lo (fun h => priced m g h u k x) (hi+1-lo)) 3

abbrev protocol (g lo hi : ℕ) (u : Plane) (k : Shift) (xs : List Entry) :=
  u.r ≤ 9 ∧ keys xs = legal 9 1 g (11-g-lo) ∧ allPairs 9 1 g (joint g u k) xs = true ∧
    xs.all (pricedAt g lo hi u k) = true

lemma joint_key (v : Pivot) (lo : ℕ) (hl : lo ≤ v.h) (x) (hx : x ∈ v.b.C) :
    (v.tag x,v.b.d x,v.b.s x) ∈ legal 9 1 v.b.g (11-v.b.g-lo) := by
  have wid := width v.b {v.p} (singleton_subset_iff.mpr v.mem) x hx
  rw [card_singleton] at wid
  have one : v.miss x ≤ ∑ y ∈ v.b.C, v.miss y :=
    single_le_sum (f := v.miss) (fun _ _ => Nat.zero_le _) hx
  rw [(header_limit v).2] at one
  rw [← v.full]
  exact row_key v.b _ le_rfl x hx _ _ _ wid.1 wid.2.1 wid.2.2
    (one.trans (Nat.sub_le_sub_left hl _))

set_option maxHeartbeats 850000 in
lemma joint_positive (v w : Pivot) (swap : Reverse v w) (g lo hi : ℕ)
    (u : Plane) (k : Shift) (xs : List Entry) (test : protocol g lo hi u k xs)
    (gain : v.b.g = g) (bot : lo ≤ v.h) (top : v.h ≤ hi) :
    0 < surplus v w k := by
  subst g
  obtain ⟨hr,cover,pairs,pay⟩ := test
  obtain ⟨R,mt,mem⟩ := represent v.b v.tag xs (by
    intro x hx
    rw [cover]
    exact joint_key v lo bot x hx)
  let cost (x y) :=
    face v.b.a v.b.g (R x).d (R x).s (R y).d (R y).s (v.b.over x y) (v.b.e x y) (R x).r +
    addFace (R x).d (R x).s (R y).tag (R y).d (R y).s (v.b.over x y) (v.b.e x y) (R x).h
  have row (x) (hx : x ∈ v.b.C) :
      (∑ y ∈ v.b.C.erase x, cost x y) + (23-(v.b.a:ℤ))*(R x).off <
        v.b.total v.b.g u x + value v k x := by
    obtain ⟨tx,dx,sx⟩ := mt x hx
    have eq : (∑ y ∈ v.b.C.erase x, cost x y) =
        ∑ y ∈ v.b.C.erase x,
          (face v.b.a v.b.g (v.b.d x) (v.b.s x) (v.b.d y) (v.b.s y) (v.b.over x y)
            (v.b.e x y) (R x).r + addFace (v.b.d x) (v.b.s x) (v.tag y)
            (v.b.d y) (v.b.s y) (v.b.over x y) (v.b.e x y) (R x).h) := by
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨ty,dy,sy⟩ := mt y (mem_erase.mp hy).2
      simp only [cost,dx,sx,dy,sy,ty]
    have h := List.all_eq_true.mp pay _ (mem x hx)
    have h' := through_get _ _ _ v.b.m v.b.lo (by have := v.b.hi; omega) h
    have cap := of_decide_eq_true (through_get _ _ _ v.h bot (by omega) h')
    rw [tx,dx,sx] at cap
    rw [eq,sum_add_distrib]
    apply lt_of_le_of_lt (add_le_add (add_le_add (credit_bound v.b _ le_rfl x hx (R x).r)
      (add_bound v x hx (R x).h)) le_rfl)
    rw [Frame.total,v.full]
    exact cap
  rw [← v.full,← card_singleton v.p] at pairs
  have p := valid_pairs v.b {v.p} (singleton_subset_iff.mpr v.mem) (by simp)
    v.b.g le_rfl _ _ pairs R mt mem
  have result := sum_forces v.b _ le_rfl u hr (fun x => (R x).off) (value v k)
    cost (exchangeValue v k) row (by
      intro x hx y hy ne
      have h := p x hx y hy ne
      simp only [joint,Frame.charge,exchangeValue,cost,v.full,(mt x hx).1,(mt y hy).1] at h ⊢
      exact h)
  change 0 < (∑ x ∈ v.b.C, value v k x) + mixed v k.k at result
  rw [turnover_sum,exchange v w swap] at result
  unfold surplus
  omega

def plane5 : Plane := ⟨(-375690),446387,0,0,7⟩
def shift5 : Shift := ⟨⟨(-72532),(-373166),(-9692)⟩,0,(-490228),(-34014)⟩

def entries5 : List Entry :=
  [⟨0,6,1,4997,⟨0,(-590814),1036623,(-120660),652409,0,0,0,0,0,234530,0,0,0,0,0,0⟩,⟨(-208123),217,0,0,0⟩⟩,
   ⟨0,6,2,4997,⟨0,(-116086),184951,(-35952),309258,18903,8355,0,337478,0,0,25718,0,0,0,0,0⟩,⟨(-40839),163065,0,242713,0⟩⟩,
   ⟨0,6,3,4997,⟨0,25237,0,0,39528,1604,96166,0,0,0,12992,17002,13914,0,0,0,0⟩,⟨0,0,0,0,119919⟩⟩,
   ⟨0,6,4,4994,⟨0,69975,16961,0,0,0,0,0,0,0,0,0,25336,50330,0,0,0⟩,⟨0,0,0,0,48077⟩⟩,
   ⟨0,6,5,4996,⟨0,159983,0,0,0,0,0,0,0,0,0,0,7502,22590,0,0,0⟩,⟨0,0,0,0,30775⟩⟩,
   ⟨0,7,2,(-297932),⟨0,(-219618),400394,(-213218),446833,0,0,366765,0,0,49676,42601,0,2268,0,0,0⟩,⟨(-33016),(-33195),0,2034,0⟩⟩,
   ⟨0,7,3,4995,⟨0,(-11704),0,(-138558),161916,47637,91333,1328,0,0,26824,10430,0,0,0,0,0⟩,⟨45778,(-64493),0,96887,0⟩⟩,
   ⟨0,7,4,4988,⟨0,18539,0,0,0,0,27463,0,0,0,0,3726,26918,50224,448,0,0⟩,⟨0,0,4834,0,82216⟩⟩,
   ⟨0,7,5,4993,⟨0,103102,42541,0,0,0,0,0,0,0,0,0,10374,0,0,0,0⟩,⟨0,0,0,0,83922⟩⟩,
   ⟨0,7,6,4994,⟨0,166691,37507,0,0,0,0,0,0,0,0,0,1270,0,0,0,0⟩,⟨0,0,0,0,108706⟩⟩,
   ⟨0,8,2,(-600687),⟨0,(-340459),652635,(-461364),526535,0,0,0,0,0,130258,56633,0,0,0,0,0⟩,⟨0,7518,0,0,0⟩⟩,
   ⟨0,8,3,(-111532),⟨0,(-110845),143829,(-280706),294649,0,9081,267767,40826,0,49288,3326,408,23356,0,0,0⟩,⟨(-7488),(-71557),0,120170,0⟩⟩,
   ⟨0,8,4,(-150665),⟨0,120131,(-206463),(-112900),71258,0,47453,0,0,0,6014,2232,21096,15634,0,0,0⟩,⟨152010,40826,0,96371,0⟩⟩,
   ⟨0,8,5,79081,⟨0,0,0,(-379864),0,16270,0,0,0,0,0,0,18560,91168,0,0,0⟩,⟨263312,0,0,77192,7138⟩⟩,
   ⟨0,8,6,4994,⟨0,0,225186,(-494460),0,0,0,0,0,0,0,0,10608,34054,0,0,0⟩,⟨89000,(-106075),0,0,127701⟩⟩,
   ⟨0,8,7,4994,⟨0,0,211145,0,0,0,0,0,0,0,26820,0,0,180242,0,0,0⟩,⟨0,0,0,0,30887⟩⟩,
   ⟨0,9,3,(-300971),⟨0,(-139230),193868,(-391258),331609,0,0,20794,0,0,66888,1975,12422,21916,0,338,0⟩,⟨(-36277),(-111204),0,84846,0⟩⟩,
   ⟨0,9,4,(-553176),⟨0,158580,(-245559),(-245027),178784,0,0,158175,0,0,21082,1284,7706,16282,0,0,0⟩,⟨181816,(-48916),0,0,0⟩⟩,
   ⟨0,9,5,64933,⟨0,67856,(-166176),(-462184),75128,0,0,0,0,0,0,0,14846,59920,0,2512,0⟩,⟨168080,0,0,5924,60342⟩⟩,
   ⟨0,9,6,328854,⟨0,(-37103),8180,(-842959),0,0,0,0,0,0,0,0,14500,125128,0,0,0⟩,⟨426238,(-49743),0,0,0⟩⟩,
   ⟨0,9,7,4989,⟨0,0,322624,(-608150),0,0,0,0,0,0,31412,0,0,0,0,0,0⟩,⟨0,(-132320),0,0,164901⟩⟩,
   ⟨0,9,8,74568,⟨0,57519,0,0,0,0,0,0,0,0,0,0,698,313948,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,3,1,4994,⟨0,28841,0,0,72054,0,47250,0,0,0,24894,0,0,1026,0,0,0⟩,⟨0,0,0,0,2681⟩⟩,
   ⟨1,3,2,4969,⟨0,20154,0,0,0,0,0,0,0,0,0,56725,0,0,9891,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,4,1,4992,⟨0,(-142959),223736,0,279666,0,32601,14331,25573,0,0,0,0,0,0,0,0⟩,⟨40102,0,0,45664,80537⟩⟩,
   ⟨1,4,2,4996,⟨0,22128,0,0,89273,0,24862,0,0,0,53372,30551,0,30196,0,0,0⟩,⟨0,28246,0,0,0⟩⟩,
   ⟨1,4,3,5006,⟨0,50225,0,0,0,0,0,0,0,0,0,22000,84358,19216,6973,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,5,1,4992,⟨0,(-325348),426225,15339,424341,0,0,572830,0,0,0,0,0,19986,0,0,0⟩,⟨382550,(-153594),0,0,0⟩⟩,
   ⟨1,5,2,(-93432),⟨0,(-13069),40239,(-514142),278867,71790,17667,73864,0,0,25992,19004,0,21902,0,0,0⟩,⟨(-19383),(-19308),0,0,0⟩⟩,
   ⟨1,5,3,5014,⟨0,18806,0,0,0,0,0,0,0,0,35638,14192,52204,34462,3866,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,5,4,4988,⟨0,62165,40364,0,0,0,0,0,0,0,0,0,58484,51302,0,0,0⟩,⟨0,0,0,0,64524⟩⟩,
   ⟨1,6,1,(-72534),⟨0,(-427607),609109,(-172132),606143,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨338694,(-117829),0,0,13010⟩⟩,
   ⟨1,6,2,4989,⟨0,(-109088),145862,(-595283),440822,201591,0,46020,0,0,0,10155,0,18834,0,0,0⟩,⟨(-55495),(-107586),0,0,0⟩⟩,
   ⟨1,6,3,(-129444),⟨0,179371,(-256869),(-398522),156130,0,0,0,0,0,21468,0,58614,8238,0,0,0⟩,⟨0,40254,0,0,0⟩⟩,
   ⟨1,6,4,(-53891),⟨0,(-3035),109197,(-300022),0,0,0,0,0,0,47860,0,44962,58356,0,0,0⟩,⟨0,6445,0,0,27062⟩⟩,
   ⟨1,6,5,4996,⟨0,(-299722),737784,0,0,0,0,0,0,0,139056,0,20778,74756,0,0,0⟩,⟨10198,0,0,0,32704⟩⟩,
   ⟨1,7,2,259782,⟨0,(-346664),460912,(-740837),552642,115424,0,279554,0,0,0,999,0,42750,0,0,0⟩,⟨(-164636),(-181680),0,0,0⟩⟩,
   ⟨1,7,3,(-157403),⟨0,131304,(-202002),(-605439),217935,40560,24712,48056,0,0,9106,0,53866,0,0,0,0⟩,⟨(-74582),(-30268),0,14905,0⟩⟩,
   ⟨1,7,4,4998,⟨0,107002,(-130711),(-406103),53278,0,0,0,0,0,14008,0,40922,34050,0,0,0⟩,⟨(-85677),29503,0,0,27742⟩⟩,
   ⟨1,7,5,273263,⟨0,(-73609),169509,(-885260),0,0,0,0,0,0,23892,0,32340,111712,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,7,6,143937,⟨0,(-413879),915534,(-366083),0,0,0,0,0,0,134936,0,17984,117662,0,0,0⟩,⟨(-18575),2106,0,0,46481⟩⟩,
   ⟨1,8,2,4990,⟨0,(-298559),387281,(-334095),247172,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨27089,(-10252),0,0,0⟩⟩,
   ⟨1,8,3,4995,⟨0,0,(-74380),(-582200),330109,0,8867,0,0,0,34690,0,54424,0,0,0,14916⟩,⟨(-7819),0,0,78487,0⟩⟩,
   ⟨1,8,4,(-241929),⟨0,213348,(-289590),(-557297),180636,0,0,0,0,0,11620,0,27862,5544,0,0,0⟩,⟨(-168941),67715,0,73846,22986⟩⟩,
   ⟨1,8,5,488220,⟨0,27110,(-86654),(-1041803),0,0,0,0,0,0,0,0,28952,68450,1390,12034,0⟩,⟨(-165165),(-26995),0,17912,0⟩⟩,
   ⟨1,8,6,331204,⟨0,(-144922),301394,(-1575072),0,0,0,0,0,0,20946,0,23472,149276,0,8938,0⟩,⟨42045,69747,0,0,0⟩⟩,
   ⟨1,8,7,4989,⟨0,(-548734),1156627,(-1334753),0,0,0,0,0,0,171758,0,6080,138464,0,0,0⟩,⟨(-44299),59005,123332,0,56228⟩⟩,
   ⟨1,9,3,4992,⟨0,(-69950),0,(-539319),67118,0,89055,0,0,0,0,0,82824,0,0,0,13050⟩,⟨(-90263),0,0,0,0⟩⟩,
   ⟨1,9,4,4987,⟨0,0,(-25794),(-492328),247336,0,27832,173789,0,0,16078,19461,10264,0,0,0,22718⟩,⟨(-234181),0,0,112325,0⟩⟩,
   ⟨1,9,5,4993,⟨0,141253,(-162803),(-684182),49079,0,40742,0,0,0,590,0,24306,17868,0,0,0⟩,⟨(-246712),51935,0,27487,70337⟩⟩,
   ⟨1,9,6,285156,⟨0,26989,39896,(-1150035),0,0,0,0,0,0,0,0,19118,87358,0,0,0⟩,⟨(-133172),25328,0,0,28422⟩⟩,
   ⟨1,9,7,4999,⟨0,(-293552),647895,(-1695395),0,0,0,0,0,0,100672,0,9180,130798,0,0,0⟩,⟨(-24845),82942,115435,0,33255⟩⟩,
   ⟨1,9,8,4989,⟨0,(-381373),1179396,0,0,0,0,0,0,0,166882,0,0,0,0,0,0⟩,⟨0,938,0,0,0⟩⟩,
   ⟨1,9,9,4989,⟨0,0,572184,0,0,0,0,0,0,0,63198,0,0,0,0,0,0⟩,⟨0,0,0,0,41094⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_0 : startPairs 9 1 4 (joint 4 plane5 shift5) 3 entries5 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_1 : startPairs 9 1 4 (joint 4 plane5 shift5) 2 (entries5.drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_2 : startPairs 9 1 4 (joint 4 plane5 shift5) 3 ((entries5.drop 3).drop 2) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_3 : startPairs 9 1 4 (joint 4 plane5 shift5) 3 (((entries5.drop 3).drop 2).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_4 : startPairs 9 1 4 (joint 4 plane5 shift5) 3 ((((entries5.drop 3).drop 2).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_5 : startPairs 9 1 4 (joint 4 plane5 shift5) 4 (((((entries5.drop 3).drop 2).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_6 : startPairs 9 1 4 (joint 4 plane5 shift5) 5 ((((((entries5.drop 3).drop 2).drop 3).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_7 : startPairs 9 1 4 (joint 4 plane5 shift5) 8 (((((((entries5.drop 3).drop 2).drop 3).drop 3).drop 3).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_8 : startPairs 9 1 4 (joint 4 plane5 shift5) 8 ((((((((entries5.drop 3).drop 2).drop 3).drop 3).drop 3).drop 4).drop 5).drop 8) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs5_9 : allPairs 9 1 4 (joint 4 plane5 shift5) (((((((((entries5.drop 3).drop 2).drop 3).drop 3).drop 3).drop 4).drop 5).drop 8).drop 8) = true := by decide +kernel

lemma pairs5 : allPairs 9 1 4 (joint 4 plane5 shift5) entries5 = true :=
  combine_pairs 9 1 4 (joint 4 plane5 shift5) entries5 3 pairs5_0 (combine_pairs 9 1 4 (joint 4 plane5 shift5) (entries5.drop 3) 2 pairs5_1 (combine_pairs 9 1 4 (joint 4 plane5 shift5) ((entries5.drop 3).drop 2) 3 pairs5_2 (combine_pairs 9 1 4 (joint 4 plane5 shift5) (((entries5.drop 3).drop 2).drop 3) 3 pairs5_3 (combine_pairs 9 1 4 (joint 4 plane5 shift5) ((((entries5.drop 3).drop 2).drop 3).drop 3) 3 pairs5_4 (combine_pairs 9 1 4 (joint 4 plane5 shift5) (((((entries5.drop 3).drop 2).drop 3).drop 3).drop 3) 4 pairs5_5 (combine_pairs 9 1 4 (joint 4 plane5 shift5) ((((((entries5.drop 3).drop 2).drop 3).drop 3).drop 3).drop 4) 5 pairs5_6 (combine_pairs 9 1 4 (joint 4 plane5 shift5) (((((((entries5.drop 3).drop 2).drop 3).drop 3).drop 3).drop 4).drop 5) 8 pairs5_7 (combine_pairs 9 1 4 (joint 4 plane5 shift5) ((((((((entries5.drop 3).drop 2).drop 3).drop 3).drop 3).drop 4).drop 5).drop 8) 8 pairs5_8 (pairs5_9)))))))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds5_0 : (entries5.take 48).all (pricedAt 4 4 4 plane5 shift5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds5_1 : (entries5.drop 48).all (pricedAt 4 4 4 plane5 shift5) = true := by decide +kernel

lemma funds5 : entries5.all (pricedAt 4 4 4 plane5 shift5) = true :=
  combine_tests entries5 _ 48 funds5_0 (funds5_1)

lemma approved5 : protocol 4 4 4 plane5 shift5 entries5 :=
  ⟨by decide +kernel,by decide +kernel,pairs5,funds5⟩

def plane6 : Plane := ⟨(-58554),82415,0,2694,7⟩
def shift6 : Shift := ⟨⟨0,0,0⟩,0,(-2379),23774⟩

def entries6 : List Entry :=
  [⟨0,7,2,(-58750),⟨0,(-130810),245884,(-26365),145175,0,0,186960,0,0,0,20636,0,7582,0,0,0⟩,⟨(-31879),0,0,40502,0⟩⟩,
   ⟨0,7,3,(-6343),⟨0,(-9324),26396,(-11938),41379,15522,25222,0,0,0,6056,1933,6600,0,0,0,0⟩,⟨(-33105),0,0,59642,0⟩⟩,
   ⟨0,7,4,307,⟨0,15996,0,0,0,0,0,0,0,0,7944,0,6926,0,0,0,0⟩,⟨0,8854,0,6767,26772⟩⟩,
   ⟨0,7,5,300,⟨0,0,43141,0,0,18199,0,0,0,0,5676,0,2828,1502,0,0,0⟩,⟨0,3620,0,0,38366⟩⟩,
   ⟨0,7,6,307,⟨0,7464,25580,0,0,0,0,0,0,0,17136,0,740,27372,0,0,0⟩,⟨0,2463,0,0,6845⟩⟩,
   ⟨0,8,2,(-159547),⟨0,(-134927),282541,(-108620),156605,0,0,0,0,0,1490,20532,0,0,0,0,0⟩,⟨(-26979),(-23774),0,0,0⟩⟩,
   ⟨0,8,3,(-23144),⟨0,(-31683),66231,(-70085),71738,3212,5702,0,32846,0,0,1638,9740,68,0,0,0⟩,⟨(-54193),59133,0,91520,0⟩⟩,
   ⟨0,8,4,(-19286),⟨0,6012,2459,(-13720),480,0,16382,0,0,0,7772,566,7068,0,0,0,0⟩,⟨(-15306),88821,0,50684,0⟩⟩,
   ⟨0,8,5,28026,⟨0,(-27900),57174,(-89218),0,20366,0,0,0,0,0,0,5014,16062,0,0,0⟩,⟨3097,0,0,0,31046⟩⟩,
   ⟨0,8,6,18228,⟨0,(-40570),112050,(-110404),0,0,0,0,0,0,12204,0,2888,12992,0,0,0⟩,⟨0,(-16247),0,0,30693⟩⟩,
   ⟨0,8,7,301,⟨0,(-57968),186936,0,0,0,0,0,0,0,26596,0,0,0,0,0,0⟩,⟨0,0,0,0,32436⟩⟩,
   ⟨0,9,3,339,⟨0,(-139379),230500,(-134468),108031,0,0,68577,0,0,12630,425,14856,18640,0,348,0⟩,⟨(-69684),(-23774),0,24609,0⟩⟩,
   ⟨0,9,4,(-94578),⟨0,21855,(-13385),(-78917),45147,0,0,63610,0,0,1728,754,4526,0,0,0,0⟩,⟨(-38538),(-22423),0,0,0⟩⟩,
   ⟨0,9,5,17536,⟨0,(-9950),16196,(-105288),0,0,0,0,0,0,0,0,5332,14408,425,132,0⟩,⟨(-15067),13364,0,0,14641⟩⟩,
   ⟨0,9,6,511542,⟨0,(-124247),109123,(-408026),0,0,0,0,0,0,0,0,5934,45392,0,5460,0⟩,⟨17526,(-23774),0,13086,566⟩⟩,
   ⟨0,9,7,325,⟨0,(-216970),445723,(-56996),0,0,0,0,0,0,46610,0,1172,26336,0,0,0⟩,⟨(-92912),0,0,6747,78717⟩⟩,
   ⟨0,9,8,303,⟨0,(-85510),127292,0,0,0,0,0,0,0,25974,0,0,115134,0,0,0⟩,⟨0,9102,0,0,0⟩⟩,
   ⟨1,3,1,305,⟨0,0,5161,0,22326,0,20182,0,0,0,72204,0,0,0,0,0,0⟩,⟨0,0,0,0,27289⟩⟩,
   ⟨1,3,2,298,⟨0,585,0,0,0,0,0,0,0,0,25056,1888,0,0,1753,0,0⟩,⟨0,0,0,0,64361⟩⟩,
   ⟨1,4,1,306,⟨0,(-34117),63630,0,106111,0,0,0,8563,0,79400,0,0,0,0,0,3312⟩,⟨0,(-23774),0,0,824⟩⟩,
   ⟨1,4,2,314,⟨0,925,0,0,27155,0,9441,0,0,0,46950,0,0,6536,0,0,0⟩,⟨0,82,0,0,38877⟩⟩,
   ⟨1,4,3,45743,⟨0,(-12522),31222,0,0,0,0,0,0,0,7688,8976,7844,10370,0,0,0⟩,⟨22355,0,0,0,46107⟩⟩,
   ⟨1,5,1,(-860693),⟨0,8731,138421,74222,78713,0,0,145850,0,0,0,0,0,4734,0,0,0⟩,⟨132833,772,0,0,44839⟩⟩,
   ⟨1,5,2,(-231993),⟨0,42854,(-25425),(-33023),57777,18352,1540,0,0,0,31366,476,0,174,0,0,0⟩,⟨41898,(-23774),0,25238,0⟩⟩,
   ⟨1,5,3,310,⟨0,8971,0,0,0,0,0,0,0,0,16126,3825,4844,5206,0,0,0⟩,⟨0,0,0,0,32172⟩⟩,
   ⟨1,5,4,51815,⟨0,(-41126),70866,0,0,0,0,0,0,0,10852,0,16680,24184,0,0,0⟩,⟨1950,0,0,0,63662⟩⟩,
   ⟨1,6,1,(-645637),⟨0,(-61699),222852,51655,108565,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨133195,(-23774),0,0,36009⟩⟩,
   ⟨1,6,2,(-566427),⟨0,44369,39056,(-84751),113622,54271,0,0,0,0,0,7064,0,0,0,0,0⟩,⟨24539,(-9347),0,10421,23692⟩⟩,
   ⟨1,6,3,(-98054),⟨0,42734,(-44843),(-26057),26343,0,0,0,0,0,10528,1325,7294,1184,0,0,0⟩,⟨(-38777),10047,0,0,31791⟩⟩,
   ⟨1,6,4,253904,⟨0,(-93116),118624,(-63735),0,0,0,0,0,0,20112,0,10066,28158,0,0,0⟩,⟨(-80187),(-23774),0,0,58665⟩⟩,
   ⟨1,6,5,19262,⟨0,(-138355),244922,0,0,0,0,0,0,0,37462,0,7808,42976,0,0,0⟩,⟨0,0,0,0,70029⟩⟩,
   ⟨1,7,2,(-697956),⟨0,(-62217),225471,(-84083),98919,15946,0,109266,0,0,0,11942,0,24348,0,0,0⟩,⟨73095,(-23774),0,9542,0⟩⟩,
   ⟨1,7,3,(-358234),⟨0,43141,6102,(-106242),57832,0,12158,20476,0,0,8396,3091,4308,0,0,0,0⟩,⟨(-26762),(-5909),0,6980,18673⟩⟩,
   ⟨1,7,4,304,⟨0,2782,0,(-77647),0,0,0,0,0,0,3212,0,10970,14422,0,0,0⟩,⟨(-22904),8614,0,2214,27683⟩⟩,
   ⟨1,7,5,216280,⟨0,(-108932),147115,(-198379),0,0,0,0,0,0,14014,0,8502,40640,0,462,0⟩,⟨(-22306),(-8662),0,0,44557⟩⟩,
   ⟨1,7,6,313,⟨0,(-189462),351204,0,0,0,0,0,0,0,51706,0,3984,42096,0,2688,0⟩,⟨0,0,0,0,76968⟩⟩,
   ⟨1,8,2,(-495676),⟨0,(-68862),215790,(-92733),165382,0,0,0,0,0,0,4645,0,0,0,0,0⟩,⟨66186,(-23774),0,0,0⟩⟩,
   ⟨1,8,3,(-192975),⟨0,0,41432,(-126250),96076,0,11271,0,0,0,4100,4303,3246,0,0,0,0⟩,⟨(-22640),(-23774),0,30343,0⟩⟩,
   ⟨1,8,4,(-176781),⟨0,58898,(-77960),(-236776),19476,0,172,0,0,0,0,0,5346,5682,0,414,0⟩,⟨721,30963,19367,0,2197⟩⟩,
   ⟨1,8,5,361709,⟨0,(-78103),36560,(-392361),0,0,0,0,0,0,0,0,8096,27726,4247,3734,0⟩,⟨(-7103),(-17504),0,8705,0⟩⟩,
   ⟨1,8,6,369822,⟨0,(-189454),180826,(-1604626),0,0,94301,0,0,0,0,0,10812,76304,1509,42308,0⟩,⟨86379,337827,0,41209,21759⟩⟩,
   ⟨1,8,7,318,⟨0,(-194621),427902,0,0,0,0,0,0,0,56366,0,252,6868,1030,0,0⟩,⟨0,(-663),0,0,51664⟩⟩,
   ⟨1,9,3,345,⟨0,(-70901),91327,(-191999),57722,0,15797,69665,0,0,0,0,36450,0,0,3002,0⟩,⟨(-45075),(-23774),0,0,0⟩⟩,
   ⟨1,9,4,(-44481),⟨0,486,0,(-148306),31111,451,20931,34405,0,0,592,0,11972,5226,81,792,0⟩,⟨(-38538),0,0,0,0⟩⟩,
   ⟨1,9,5,84930,⟨0,(-7534),(-28085),(-357843),24678,3860,0,0,0,0,0,0,4710,9000,4208,5294,0⟩,⟨(-3958),24738,285,0,0⟩⟩,
   ⟨1,9,6,251238,⟨0,(-72225),51825,(-589570),0,0,10317,0,0,0,0,0,5376,16136,14096,0,0⟩,⟨40291,33453,0,0,2317⟩⟩,
   ⟨1,9,7,301,⟨0,(-100796),197806,(-627590),0,0,0,0,0,0,34746,0,0,15214,0,0,0⟩,⟨19958,11343,48019,0,32451⟩⟩,
   ⟨1,9,8,307,⟨0,(-163672),381779,0,0,0,0,0,0,0,49046,0,0,0,0,0,0⟩,⟨26838,0,0,0,53265⟩⟩,
   ⟨1,9,9,299,⟨0,(-60486),194144,0,0,0,0,0,0,0,28454,0,0,0,0,0,0⟩,⟨0,4969,0,0,109378⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs6_0 : startPairs 9 1 4 (joint 4 plane6 shift6) 3 entries6 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs6_1 : startPairs 9 1 4 (joint 4 plane6 shift6) 3 (entries6.drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs6_2 : startPairs 9 1 4 (joint 4 plane6 shift6) 3 ((entries6.drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs6_3 : startPairs 9 1 4 (joint 4 plane6 shift6) 4 (((entries6.drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs6_4 : startPairs 9 1 4 (joint 4 plane6 shift6) 5 ((((entries6.drop 3).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs6_5 : startPairs 9 1 4 (joint 4 plane6 shift6) 8 (((((entries6.drop 3).drop 3).drop 3).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs6_6 : startPairs 9 1 4 (joint 4 plane6 shift6) 8 ((((((entries6.drop 3).drop 3).drop 3).drop 4).drop 5).drop 8) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs6_7 : allPairs 9 1 4 (joint 4 plane6 shift6) (((((((entries6.drop 3).drop 3).drop 3).drop 4).drop 5).drop 8).drop 8) = true := by decide +kernel

lemma pairs6 : allPairs 9 1 4 (joint 4 plane6 shift6) entries6 = true :=
  combine_pairs 9 1 4 (joint 4 plane6 shift6) entries6 3 pairs6_0 (combine_pairs 9 1 4 (joint 4 plane6 shift6) (entries6.drop 3) 3 pairs6_1 (combine_pairs 9 1 4 (joint 4 plane6 shift6) ((entries6.drop 3).drop 3) 3 pairs6_2 (combine_pairs 9 1 4 (joint 4 plane6 shift6) (((entries6.drop 3).drop 3).drop 3) 4 pairs6_3 (combine_pairs 9 1 4 (joint 4 plane6 shift6) ((((entries6.drop 3).drop 3).drop 3).drop 4) 5 pairs6_4 (combine_pairs 9 1 4 (joint 4 plane6 shift6) (((((entries6.drop 3).drop 3).drop 3).drop 4).drop 5) 8 pairs6_5 (combine_pairs 9 1 4 (joint 4 plane6 shift6) ((((((entries6.drop 3).drop 3).drop 3).drop 4).drop 5).drop 8) 8 pairs6_6 (pairs6_7)))))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds6_0 : (entries6.take 16).all (pricedAt 4 5 7 plane6 shift6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds6_1 : ((entries6.drop 16).take 16).all (pricedAt 4 5 7 plane6 shift6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds6_2 : (((entries6.drop 16).drop 16).take 16).all (pricedAt 4 5 7 plane6 shift6) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds6_3 : (((entries6.drop 16).drop 16).drop 16).all (pricedAt 4 5 7 plane6 shift6) = true := by decide +kernel

lemma funds6 : entries6.all (pricedAt 4 5 7 plane6 shift6) = true :=
  combine_tests entries6 _ 16 funds6_0 (combine_tests (entries6.drop 16) _ 16 funds6_1 (combine_tests ((entries6.drop 16).drop 16) _ 16 funds6_2 (funds6_3)))

lemma approved6 : protocol 4 5 7 plane6 shift6 entries6 :=
  ⟨by decide +kernel,by decide +kernel,pairs6,funds6⟩

def plane7 : Plane := ⟨(-154457),138419,0,0,7⟩
def shift7 : Shift := ⟨⟨(-42431),(-192976),(-4681)⟩,0,(-306064),(-314)⟩

def entries7 : List Entry :=
  [⟨0,8,2,(-206069),⟨0,(-218476),456412,(-259028),285281,0,0,185172,0,0,35514,44310,0,2780,0,0,0⟩,⟨(-102719),0,0,0,54813⟩⟩,
   ⟨0,8,3,(-55491),⟨0,(-4922),30983,(-229250),130649,0,9141,210956,0,0,506,6279,488,0,0,0,0⟩,⟨24833,0,0,0,0⟩⟩,
   ⟨0,8,4,(-148187),⟨0,39139,(-46468),(-102971),87302,0,0,0,0,0,0,761,11566,17982,0,0,0⟩,⟨153668,0,0,27316,0⟩⟩,
   ⟨0,8,5,74,⟨0,(-29830),64534,(-179552),0,0,0,0,0,0,0,0,8424,41156,0,0,0⟩,⟨212392,0,0,0,0⟩⟩,
   ⟨0,8,6,79,⟨0,(-168869),421282,0,0,0,0,0,0,0,40480,0,244,19518,0,0,0⟩,⟨0,0,0,0,55356⟩⟩,
   ⟨0,8,7,79,⟨0,(-23694),200211,0,0,0,0,0,0,0,16194,0,0,0,0,0,0⟩,⟨0,0,0,0,49987⟩⟩,
   ⟨0,9,2,71,⟨0,(-388494),691019,(-851612),382331,0,0,0,0,0,136258,29232,0,13224,0,0,0⟩,⟨(-57199),(-92423),60725,0,0⟩⟩,
   ⟨0,9,3,(-391736),⟨0,(-90178),229725,(-323586),204783,0,0,0,37723,0,27606,6851,0,12384,0,0,0⟩,⟨49388,(-48568),0,162799,0⟩⟩,
   ⟨0,9,4,(-430650),⟨0,88772,(-91996),(-262889),75877,0,0,0,0,0,0,0,5778,4474,0,0,0⟩,⟨176824,(-20888),14787,0,0⟩⟩,
   ⟨0,9,5,(-45583),⟨0,(-32644),43760,(-225320),32165,0,0,0,0,0,0,0,8482,40936,0,1314,0⟩,⟨175567,(-14672),0,0,6304⟩⟩,
   ⟨0,9,6,157413,⟨0,(-110749),171952,(-411215),0,0,0,0,0,0,0,0,6942,66126,0,0,0⟩,⟨169271,0,0,0,0⟩⟩,
   ⟨0,9,7,73,⟨0,(-165316),436899,(-123449),0,0,0,0,0,0,37986,0,0,5186,0,0,0⟩,⟨0,0,0,0,54652⟩⟩,
   ⟨0,9,8,72,⟨0,(-34091),152118,0,0,0,0,0,0,0,10654,0,0,78152,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,3,1,82,⟨0,22885,0,0,84720,0,14953,0,0,0,32464,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,3,2,92,⟨0,3713,0,0,0,0,0,0,0,0,0,32849,0,0,5321,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,4,1,72,⟨0,(-82879),148239,0,153241,0,32794,66611,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,59281⟩⟩,
   ⟨1,4,2,78,⟨0,10060,0,0,86333,0,0,0,0,0,33334,17444,0,18768,0,0,0⟩,⟨0,0,0,0,1912⟩⟩,
   ⟨1,4,3,111,⟨0,42092,5414,0,0,0,0,0,0,0,0,11300,24506,0,0,50,0⟩,⟨0,0,0,0,15625⟩⟩,
   ⟨1,5,1,301527,⟨0,(-159304),252990,(-249871),211191,0,0,0,0,0,36592,0,0,0,0,0,0⟩,⟨(-162706),0,0,118753,0⟩⟩,
   ⟨1,5,2,80,⟨0,12742,0,(-178694),149554,0,0,20194,0,0,28492,0,0,0,0,0,0⟩,⟨0,0,0,19646,0⟩⟩,
   ⟨1,5,3,78,⟨0,4268,0,0,0,0,0,0,0,0,1566,10781,27670,33642,0,0,0⟩,⟨0,0,0,0,8521⟩⟩,
   ⟨1,5,4,74,⟨0,(-23903),77474,0,0,0,0,0,0,0,32024,0,24608,28410,0,0,0⟩,⟨104929,0,0,0,2915⟩⟩,
   ⟨1,6,1,(-141521),⟨0,(-206729),395392,(-139387),217062,0,0,207019,0,0,9060,0,0,0,0,0,0⟩,⟨(-17954),(-197061),0,0,0⟩⟩,
   ⟨1,6,2,(-141171),⟨0,(-27743),105250,(-364361),226180,20708,0,36838,0,0,12582,2484,0,0,0,0,0⟩,⟨(-105076),(-110866),0,75764,0⟩⟩,
   ⟨1,6,3,(-143855),⟨0,64985,(-71431),(-175845),106448,0,0,0,0,0,11312,21,28126,4898,0,0,0⟩,⟨0,(-11557),0,0,22843⟩⟩,
   ⟨1,6,4,28263,⟨0,(-24247),53999,(-143474),0,0,0,0,0,0,15188,0,26892,31746,0,0,0⟩,⟨62397,0,0,0,7635⟩⟩,
   ⟨1,6,5,83,⟨0,(-238436),480969,0,0,0,0,0,0,0,89838,0,6644,50764,0,0,0⟩,⟨24401,18354,0,0,20926⟩⟩,
   ⟨1,7,1,(-351327),⟨0,(-525653),996805,(-113091),681324,0,0,0,0,0,211034,0,0,0,0,0,0⟩,⟨0,74050,0,0,0⟩⟩,
   ⟨1,7,2,(-75705),⟨0,(-112154),237048,(-433161),240709,94357,0,0,0,0,0,354,0,2744,0,0,0⟩,⟨(-164691),(-33632),0,111288,0⟩⟩,
   ⟨1,7,3,(-233484),⟨0,46610,(-21857),(-305911),159133,0,0,0,0,0,10910,0,25750,0,0,0,0⟩,⟨(-19287),53130,0,75504,0⟩⟩,
   ⟨1,7,4,80,⟨0,15443,(-13109),(-190086),32839,0,0,0,0,0,0,0,21032,21382,0,0,0⟩,⟨(-18839),0,0,0,24420⟩⟩,
   ⟨1,7,5,262924,⟨0,(-133817),183304,(-352654),0,0,0,0,0,0,20320,0,16494,66582,0,494,0⟩,⟨39894,0,0,0,4225⟩⟩,
   ⟨1,7,6,368255,⟨0,(-315104),519887,(-315515),0,0,0,0,0,0,78076,0,7412,84756,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,8,2,82,⟨0,(-182160),332342,(-280901),106082,0,0,201995,0,0,0,0,0,0,0,0,0⟩,⟨(-131209),0,0,0,0⟩⟩,
   ⟨1,8,3,83,⟨0,(-7687),19410,(-386034),190192,1238,0,0,0,0,4582,0,28440,0,0,0,0⟩,⟨(-54415),0,0,83232,0⟩⟩,
   ⟨1,8,4,(-225198),⟨0,77725,(-72281),(-398296),138337,0,0,0,0,0,0,0,11924,0,0,0,0⟩,⟨(-70949),32619,10594,28424,29469⟩⟩,
   ⟨1,8,5,378015,⟨0,(-61846),35927,(-472218),0,0,0,0,0,0,0,0,13882,37152,0,7488,0⟩,⟨(-33208),(-14800),0,0,0⟩⟩,
   ⟨1,8,6,544020,⟨0,(-207504),227114,(-2007429),0,0,128061,0,0,0,3256,0,15570,80242,0,33620,0⟩,⟨90026,555404,0,0,0⟩⟩,
   ⟨1,8,7,81,⟨0,(-325717),583316,(-1167969),0,0,0,0,0,0,101702,0,0,65492,0,0,0⟩,⟨(-3882),(-7011),118625,0,0⟩⟩,
   ⟨1,9,2,76,⟨0,(-256623),450857,(-243216),115170,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-107870),0,0,0,0⟩⟩,
   ⟨1,9,3,79,⟨0,(-26352),50688,(-406888),108531,0,0,0,0,0,13576,0,0,0,0,0,0⟩,⟨(-50451),0,0,15482,0⟩⟩,
   ⟨1,9,4,81,⟨0,9035,0,(-352844),161132,12443,1952,0,0,0,13390,0,9792,0,0,0,0⟩,⟨(-106500),0,0,79693,0⟩⟩,
   ⟨1,9,5,85,⟨0,8351,7735,(-358683),70441,0,0,0,0,0,0,0,10880,21070,0,0,0⟩,⟨(-60903),24304,0,50733,14777⟩⟩,
   ⟨1,9,6,223901,⟨0,(-68519),84429,(-648825),0,0,0,0,0,0,0,0,9336,31842,11339,0,0⟩,⟨18680,47949,0,0,0⟩⟩,
   ⟨1,9,7,87,⟨0,(-80276),217255,(-1162339),0,0,0,0,0,0,44518,0,16,0,0,0,0⟩,⟨0,36523,84100,0,0⟩⟩,
   ⟨1,9,8,87,⟨0,(-291157),707855,0,0,0,0,0,0,0,93014,0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,9,9,93,⟨0,(-200563),548000,0,0,0,0,0,0,0,82522,0,0,0,0,0,0⟩,⟨0,0,0,0,19453⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs7_0 : startPairs 9 1 5 (joint 5 plane7 shift7) 3 entries7 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs7_1 : startPairs 9 1 5 (joint 5 plane7 shift7) 3 (entries7.drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs7_2 : startPairs 9 1 5 (joint 5 plane7 shift7) 4 ((entries7.drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs7_3 : startPairs 9 1 5 (joint 5 plane7 shift7) 7 (((entries7.drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs7_4 : startPairs 9 1 5 (joint 5 plane7 shift7) 8 ((((entries7.drop 3).drop 3).drop 4).drop 7) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs7_5 : startPairs 9 1 5 (joint 5 plane7 shift7) 8 (((((entries7.drop 3).drop 3).drop 4).drop 7).drop 8) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs7_6 : allPairs 9 1 5 (joint 5 plane7 shift7) ((((((entries7.drop 3).drop 3).drop 4).drop 7).drop 8).drop 8) = true := by decide +kernel

lemma pairs7 : allPairs 9 1 5 (joint 5 plane7 shift7) entries7 = true :=
  combine_pairs 9 1 5 (joint 5 plane7 shift7) entries7 3 pairs7_0 (combine_pairs 9 1 5 (joint 5 plane7 shift7) (entries7.drop 3) 3 pairs7_1 (combine_pairs 9 1 5 (joint 5 plane7 shift7) ((entries7.drop 3).drop 3) 4 pairs7_2 (combine_pairs 9 1 5 (joint 5 plane7 shift7) (((entries7.drop 3).drop 3).drop 4) 7 pairs7_3 (combine_pairs 9 1 5 (joint 5 plane7 shift7) ((((entries7.drop 3).drop 3).drop 4).drop 7) 8 pairs7_4 (combine_pairs 9 1 5 (joint 5 plane7 shift7) (((((entries7.drop 3).drop 3).drop 4).drop 7).drop 8) 8 pairs7_5 (pairs7_6))))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds7 : entries7.all (pricedAt 5 5 5 plane7 shift7) = true := by decide +kernel

lemma approved7 : protocol 5 5 5 plane7 shift7 entries7 :=
  ⟨by decide +kernel,by decide +kernel,pairs7,funds7⟩

def plane8 : Plane := ⟨(-954065),808508,0,0,7⟩
def shift8 : Shift := ⟨⟨(-257175),(-1381740),(-39223)⟩,50000,(-1516679),0⟩

def entries8 : List Entry :=
  [⟨0,9,2,(-3265137),⟨0,(-2732573),5772901,(-7182771),3223424,0,0,0,0,0,718116,103475,0,0,0,0,0⟩,⟨(-577562),0,600212,0,0⟩⟩,
   ⟨0,9,3,(-414747),⟨0,(-617308),1366441,(-2404845),1249604,0,0,0,531368,0,0,17014,0,0,0,0,0⟩,⟨(-910351),0,0,340501,0⟩⟩,
   ⟨0,9,4,(-1166140),⟨0,242187,(-169181),(-1083376),747477,0,0,0,0,0,0,5248,31490,0,0,0,0⟩,⟨145766,0,0,0,0⟩⟩,
   ⟨0,9,5,4132,⟨0,(-456512),586088,(-1553275),190014,0,0,0,0,0,0,0,57166,277980,0,23706,0⟩,⟨618477,0,0,0,281123⟩⟩,
   ⟨0,9,6,637285,⟨0,(-1207768),1682320,(-3192302),0,0,0,0,0,0,0,0,64700,631172,0,0,0⟩,⟨2204189,0,0,0,0⟩⟩,
   ⟨0,9,7,4143,⟨0,(-1653658),3826622,(-1663576),0,0,0,0,0,0,272918,0,0,0,0,0,0⟩,⟨0,0,0,0,1020421⟩⟩,
   ⟨0,9,8,4141,⟨0,(-861817),941807,0,0,0,0,0,0,0,0,0,0,1732024,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,3,1,4147,⟨0,96066,0,0,1098331,0,132463,0,0,0,292510,0,0,53534,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,3,2,4143,⟨0,72296,0,0,211155,0,0,0,0,0,56586,181726,0,298174,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,4,1,4144,⟨0,(-451678),840690,0,1464205,0,31452,1303190,0,0,0,0,0,0,0,0,78428⟩,⟨0,0,0,0,153067⟩⟩,
   ⟨1,4,2,918,⟨0,220054,(-282712),0,956385,0,78566,0,0,0,0,179587,0,73614,0,0,0⟩,⟨142170,0,0,0,182035⟩⟩,
   ⟨1,4,3,4137,⟨0,225082,107306,0,0,0,0,0,0,0,0,89986,212562,0,0,0,0⟩,⟨348404,0,0,0,163638⟩⟩,
   ⟨1,5,1,(-220710),⟨0,(-1031028),2000318,(-942169),1265483,0,0,0,1482368,0,480938,0,0,0,0,0,0⟩,⟨(-235981),0,0,184314,0⟩⟩,
   ⟨1,5,2,4135,⟨0,95916,0,(-1335699),1478929,0,0,0,0,0,364868,16214,0,0,0,0,0⟩,⟨12557,0,0,0,0⟩⟩,
   ⟨1,5,3,4135,⟨0,20582,0,0,193036,0,0,0,0,0,0,85324,247456,230164,0,0,0⟩,⟨91012,0,0,0,122035⟩⟩,
   ⟨1,5,4,4142,⟨0,(-428856),890996,0,0,0,0,0,0,0,212440,0,216012,251366,0,0,0⟩,⟨876583,0,0,0,305153⟩⟩,
   ⟨1,6,1,(-3720136),⟨0,(-1490840),3212344,0,1019955,0,0,2926486,0,0,0,0,0,91944,0,0,0⟩,⟨946405,0,0,0,76724⟩⟩,
   ⟨1,6,2,4139,⟨0,(-213631),698703,(-3081973),1704793,286656,0,914402,0,0,61844,68784,0,0,0,0,0⟩,⟨(-1372832),0,0,0,8686⟩⟩,
   ⟨1,6,3,(-612540),⟨0,495943,(-577824),(-1615489),1039398,0,0,0,0,0,71384,0,266666,16370,0,0,0⟩,⟨(-273997),0,0,0,173522⟩⟩,
   ⟨1,6,4,1299215,⟨0,(-749983),1149845,(-1139484),0,0,0,0,0,0,67408,0,206674,359052,0,0,0⟩,⟨(-304097),0,0,0,380757⟩⟩,
   ⟨1,6,5,4126,⟨0,(-2233198),4065036,0,0,0,0,0,0,0,619632,0,83754,567294,0,0,0⟩,⟨0,0,0,0,746651⟩⟩,
   ⟨1,7,1,(-2274507),⟨0,(-2096522),3976029,0,2084389,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨1257235,0,0,0,0⟩⟩,
   ⟨1,7,2,2513,⟨0,(-1237177),2320298,(-3227472),2068418,1604784,0,0,0,0,0,77429,0,126614,0,0,0⟩,⟨(-1405788),0,0,284196,0⟩⟩,
   ⟨1,7,3,(-517515),⟨0,344260,(-299682),(-2699980),1147091,539,0,0,0,0,56506,0,194290,28428,0,0,0⟩,⟨(-837689),0,0,607560,0⟩⟩,
   ⟨1,7,4,386487,⟨0,56106,0,(-1731698),381350,0,0,0,0,0,0,0,167040,152654,0,0,0⟩,⟨(-396031),0,0,0,187013⟩⟩,
   ⟨1,7,5,3482240,⟨0,(-1490169),1805117,(-3993201),0,0,0,0,0,0,154432,0,131458,561966,0,43494,0⟩,⟨(-211984),0,0,0,238446⟩⟩,
   ⟨1,7,6,1697984,⟨0,(-3016590),5148426,0,0,0,0,0,0,0,738992,0,59718,657786,0,0,0⟩,⟨167037,0,0,0,498835⟩⟩,
   ⟨1,8,2,4144,⟨0,(-761634),1726034,(-4110467),1576661,0,0,785962,0,0,0,0,0,0,0,0,0⟩,⟨(-1725284),0,0,0,0⟩⟩,
   ⟨1,8,3,913,⟨0,70347,0,(-2383435),1067846,444588,73403,0,0,0,0,0,137604,0,0,0,0⟩,⟨(-956914),0,0,0,0⟩⟩,
   ⟨1,8,4,(-790409),⟨0,444797,(-469965),(-2465376),799200,0,0,0,0,0,0,0,126026,98174,0,0,0⟩,⟨(-643011),0,0,284422,102096⟩⟩,
   ⟨1,8,5,3833137,⟨0,(-997176),678550,(-5998256),0,0,0,0,0,0,0,0,125182,447200,17425,108244,0⟩,⟨(-361076),0,0,359697,0⟩⟩,
   ⟨1,8,6,2904765,⟨0,(-1129442),1272401,(-15483623),0,0,927335,0,0,0,0,0,100804,637884,0,165600,0⟩,⟨962901,0,0,0,0⟩⟩,
   ⟨1,8,7,4143,⟨0,(-3214531),6547331,(-938961),0,0,0,0,0,0,876154,0,2406,63190,204850,0,0⟩,⟨0,0,0,0,518099⟩⟩,
   ⟨1,9,2,4070,⟨0,(-2214364),3680186,0,0,0,0,0,0,0,0,0,0,0,0,14700,0⟩,⟨(-464815),0,0,0,0⟩⟩,
   ⟨1,9,3,4137,⟨0,(-88556),338732,(-3238062),681476,0,171588,0,0,0,211040,0,0,0,0,0,0⟩,⟨(-1017857),0,0,0,0⟩⟩,
   ⟨1,9,4,4118,⟨0,95439,0,(-1931994),555639,0,220068,0,0,0,82686,0,124264,0,0,0,0⟩,⟨(-1183214),0,0,0,366846⟩⟩,
   ⟨1,9,5,4140,⟨0,0,179859,(-3251177),593840,0,33206,0,0,0,0,0,95978,170968,0,0,0⟩,⟨(-415027),0,58260,180154,191305⟩⟩,
   ⟨1,9,6,642528,⟨0,(-115369),86404,(-8493114),0,0,0,0,0,0,0,0,54042,465398,65335,0,0⟩,⟨551916,0,0,0,0⟩⟩,
   ⟨1,9,7,4116,⟨0,(-1543101),3659831,(-5583344),0,0,0,0,0,0,498482,0,5508,0,0,0,0⟩,⟨181921,0,218016,0,297656⟩⟩,
   ⟨1,9,8,4132,⟨0,(-2468208),5714036,0,0,0,0,0,0,0,697954,0,0,0,0,0,0⟩,⟨0,0,0,0,557476⟩⟩,
   ⟨1,9,9,4139,⟨0,(-1592111),4046084,0,0,0,0,0,0,0,567468,0,0,0,0,0,0⟩,⟨0,0,0,0,915753⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs8_0 : startPairs 9 1 5 (joint 5 plane8 shift8) 4 entries8 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs8_1 : startPairs 9 1 5 (joint 5 plane8 shift8) 7 (entries8.drop 4) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs8_2 : startPairs 9 1 5 (joint 5 plane8 shift8) 8 ((entries8.drop 4).drop 7) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs8_3 : startPairs 9 1 5 (joint 5 plane8 shift8) 8 (((entries8.drop 4).drop 7).drop 8) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs8_4 : allPairs 9 1 5 (joint 5 plane8 shift8) ((((entries8.drop 4).drop 7).drop 8).drop 8) = true := by decide +kernel

lemma pairs8 : allPairs 9 1 5 (joint 5 plane8 shift8) entries8 = true :=
  combine_pairs 9 1 5 (joint 5 plane8 shift8) entries8 4 pairs8_0 (combine_pairs 9 1 5 (joint 5 plane8 shift8) (entries8.drop 4) 7 pairs8_1 (combine_pairs 9 1 5 (joint 5 plane8 shift8) ((entries8.drop 4).drop 7) 8 pairs8_2 (combine_pairs 9 1 5 (joint 5 plane8 shift8) (((entries8.drop 4).drop 7).drop 8) 8 pairs8_3 (pairs8_4))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds8 : entries8.all (pricedAt 5 6 6 plane8 shift8) = true := by decide +kernel

lemma approved8 : protocol 5 6 6 plane8 shift8 entries8 :=
  ⟨by decide +kernel,by decide +kernel,pairs8,funds8⟩

def plane9 : Plane := ⟨(-1167350),1122000,0,0,7⟩
def shift9 : Shift := ⟨⟨(-257175),(-1381740),(-39223)⟩,(-50000),(-1822983),0⟩

def entries9 : List Entry :=
  [⟨0,9,2,(-3017130),⟨0,(-1539682),3385293,(-3138618),2368235,0,0,1591191,0,0,439314,268088,0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,9,3,(-2969534),⟨0,119930,328447,(-2265707),1057128,0,0,905676,0,0,57008,4857,0,0,0,0,0⟩,⟨199191,0,0,73898,0⟩⟩,
   ⟨0,9,4,(-2651173),⟨0,427484,(-431570),(-1572395),716437,0,0,182760,0,0,0,0,66980,96342,0,0,0⟩,⟨960469,0,25645,0,0⟩⟩,
   ⟨0,9,5,(-790962),⟨0,(-29745),86036,(-1894335),480247,0,0,0,0,0,0,0,54396,241224,0,5038,0⟩,⟨1183925,0,0,0,96582⟩⟩,
   ⟨0,9,6,2345705,⟨0,(-754694),943360,(-3081830),0,0,0,0,0,0,0,0,50252,390086,0,0,0⟩,⟨1232868,0,0,258278,80391⟩⟩,
   ⟨0,9,7,854,⟨0,(-687175),2224547,0,0,0,0,0,0,0,152166,0,0,0,0,0,0⟩,⟨0,0,0,0,666961⟩⟩,
   ⟨0,9,8,849,⟨0,0,141434,0,0,0,0,0,0,0,0,0,0,1124302,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,3,1,861,⟨0,67838,0,0,390942,0,0,0,0,0,265820,0,0,175490,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,3,2,871,⟨0,86869,0,0,0,0,0,0,0,0,139652,218337,0,54092,28022,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,4,1,860,⟨0,0,133954,0,672311,0,56410,0,0,0,166616,0,0,0,0,0,0⟩,⟨0,0,0,13230,0⟩⟩,
   ⟨1,4,2,858,⟨0,89213,0,0,518626,0,0,0,0,0,190366,135221,0,153478,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,4,3,845,⟨0,260264,126088,0,0,0,0,0,0,0,0,85083,218138,56748,0,0,0⟩,⟨0,0,0,0,144934⟩⟩,
   ⟨1,5,1,248846,⟨0,(-495731),771868,(-1210618),1212204,0,0,2054521,0,0,36166,0,0,0,0,0,37280⟩,⟨(-43550),0,0,0,0⟩⟩,
   ⟨1,5,2,850,⟨0,53204,(-11354),(-1058342),683983,0,16009,673681,0,0,143164,60667,0,76052,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,5,3,851,⟨0,98392,0,0,0,0,0,0,0,0,7270,71171,231944,200972,0,0,0⟩,⟨0,0,0,0,82109⟩⟩,
   ⟨1,5,4,852,⟨0,0,470668,0,0,0,0,0,0,0,110822,0,192572,121452,0,0,0⟩,⟨428188,0,0,0,300460⟩⟩,
   ⟨1,6,1,423471,⟨0,(-858197),1524643,(-2613754),1349293,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨(-1043891),0,0,1343081,0⟩⟩,
   ⟨1,6,2,931895,⟨0,(-157249),275150,(-2719997),1308307,250896,0,0,0,0,77446,42941,0,0,0,0,0⟩,⟨(-925455),0,0,77971,0⟩⟩,
   ⟨1,6,3,(-1579151),⟨0,595592,(-621624),(-1181724),663018,0,0,0,0,0,30500,23001,230332,40828,0,0,0⟩,⟨259117,0,0,0,99733⟩⟩,
   ⟨1,6,4,857,⟨0,0,197338,(-684667),0,0,0,0,0,0,84744,0,181696,206412,0,0,0⟩,⟨507394,0,0,0,108149⟩⟩,
   ⟨1,6,5,853,⟨0,(-1108100),2327587,0,0,0,0,0,0,0,398820,0,83908,377682,0,0,0⟩,⟨539962,0,0,0,326791⟩⟩,
   ⟨1,7,1,856,⟨0,(-1554111),2573425,(-1211512),989097,0,0,1966887,0,0,0,0,0,0,0,0,0⟩,⟨(-260561),0,0,0,0⟩⟩,
   ⟨1,7,2,(-92263),⟨0,(-373498),859571,(-3711311),1627472,357356,0,1023308,0,0,0,17502,0,0,0,0,0⟩,⟨(-1514489),0,0,254908,35738⟩⟩,
   ⟨1,7,3,(-1280396),⟨0,473529,(-453828),(-2307659),948926,0,0,484622,0,0,55286,0,191108,0,0,0,0⟩,⟨(-404071),0,0,284901,39767⟩⟩,
   ⟨1,7,4,858,⟨0,152496,(-150469),(-1196653),272473,0,0,0,0,0,15650,0,167536,156118,0,0,0⟩,⟨0,0,0,85054,145049⟩⟩,
   ⟨1,7,5,1378931,⟨0,(-658130),1137350,(-1423328),0,0,0,0,0,0,155192,0,97746,340768,0,0,0⟩,⟨94190,0,0,0,177575⟩⟩,
   ⟨1,7,6,2684696,⟨0,(-1721852),3026333,(-737358),0,0,0,0,0,0,404020,0,54906,446526,0,0,0⟩,⟨0,0,0,0,239117⟩⟩,
   ⟨1,8,1,(-254669),⟨0,(-2212472),3622207,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,55258,0,0⟩⟩,
   ⟨1,8,2,854,⟨0,(-960379),1475739,(-2752575),1286602,1354215,0,0,0,0,0,0,0,24782,0,0,97314⟩,⟨(-503779),0,0,0,0⟩⟩,
   ⟨1,8,3,4076,⟨0,8594,0,(-2476315),1196135,0,0,0,0,0,242624,0,83606,0,0,0,0⟩,⟨(-358654),0,0,145257,0⟩⟩,
   ⟨1,8,4,(-2093706),⟨0,712190,(-715363),(-2675825),726923,0,0,0,0,0,0,0,89600,0,0,0,0⟩,⟨(-311101),0,121074,117548,181732⟩⟩,
   ⟨1,8,5,1816774,⟨0,(-278859),247397,(-2651170),0,0,0,0,0,0,0,0,101166,274992,0,30438,0⟩,⟨(-75343),0,0,241547,0⟩⟩,
   ⟨1,8,6,3029690,⟨0,(-814492),996518,(-6890590),0,0,278612,0,0,0,24406,0,86422,497796,0,37218,0⟩,⟨584473,0,0,0,0⟩⟩,
   ⟨1,8,7,857,⟨0,(-1565355),3962915,(-914931),0,0,0,0,0,0,557552,0,1508,0,54045,0,0⟩,⟨303727,0,97943,0,136082⟩⟩,
   ⟨1,9,2,854,⟨0,(-1311553),1896594,(-2452637),716102,0,0,1305155,0,0,0,0,0,0,0,0,222334⟩,⟨0,0,0,0,0⟩⟩,
   ⟨1,9,3,4078,⟨0,(-36292),0,(-3095485),962937,0,28912,0,0,0,245884,0,16328,0,0,0,0⟩,⟨(-225713),0,0,0,0⟩⟩,
   ⟨1,9,4,4077,⟨0,183551,(-246029),(-1854152),843145,0,9066,456961,0,0,74620,6163,81568,2516,0,0,0⟩,⟨(-844514),0,0,141941,215895⟩⟩,
   ⟨1,9,5,835,⟨0,111730,54681,(-2065677),423790,16795,74025,0,0,0,0,0,81580,82912,0,1004,0⟩,⟨(-462509),0,0,287138,170347⟩⟩,
   ⟨1,9,6,590759,⟨0,0,200094,(-3976991),0,0,0,0,0,0,800,0,54010,239310,0,0,0⟩,⟨205508,0,131556,0,85899⟩⟩,
   ⟨1,9,7,856,⟨0,(-921030),2568718,(-3112666),0,0,0,0,0,0,413410,0,0,0,25971,0,0⟩,⟨270313,0,234855,0,0⟩⟩,
   ⟨1,9,8,854,⟨0,(-957838),3118619,0,0,0,0,0,0,0,410704,0,0,0,0,0,0⟩,⟨0,0,0,0,280963⟩⟩,
   ⟨1,9,9,856,⟨0,(-119374),1730892,0,0,0,0,0,0,0,215242,0,0,0,0,0,0⟩,⟨0,0,0,0,451168⟩⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_0 : startPairs 9 1 6 (joint 6 plane9 shift9) 3 entries9 = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_1 : startPairs 9 1 6 (joint 6 plane9 shift9) 5 (entries9.drop 3) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_2 : startPairs 9 1 6 (joint 6 plane9 shift9) 7 ((entries9.drop 3).drop 5) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_3 : startPairs 9 1 6 (joint 6 plane9 shift9) 8 (((entries9.drop 3).drop 5).drop 7) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_4 : startPairs 9 1 6 (joint 6 plane9 shift9) 10 ((((entries9.drop 3).drop 5).drop 7).drop 8) = true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma pairs9_5 : allPairs 9 1 6 (joint 6 plane9 shift9) (((((entries9.drop 3).drop 5).drop 7).drop 8).drop 10) = true := by decide +kernel

lemma pairs9 : allPairs 9 1 6 (joint 6 plane9 shift9) entries9 = true :=
  combine_pairs 9 1 6 (joint 6 plane9 shift9) entries9 3 pairs9_0 (combine_pairs 9 1 6 (joint 6 plane9 shift9) (entries9.drop 3) 5 pairs9_1 (combine_pairs 9 1 6 (joint 6 plane9 shift9) ((entries9.drop 3).drop 5) 7 pairs9_2 (combine_pairs 9 1 6 (joint 6 plane9 shift9) (((entries9.drop 3).drop 5).drop 7) 8 pairs9_3 (combine_pairs 9 1 6 (joint 6 plane9 shift9) ((((entries9.drop 3).drop 5).drop 7).drop 8) 10 pairs9_4 (pairs9_5)))))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2000 in
lemma funds9 : entries9.all (pricedAt 6 5 5 plane9 shift9) = true := by decide +kernel

lemma approved9 : protocol 6 5 5 plane9 shift9 entries9 :=
  ⟨by decide +kernel,by decide +kernel,pairs9,funds9⟩

lemma impossible (v w : Pivot) (vw : Reverse v w) (wv : Reverse w v)
    (ord : v.b.g ≤ w.b.g) : False := by
  have large := v.large
  have h := (header_limit v).1
  have bound := vw.slack
  have rev := wv.slack
  by_cases a : v.b.g = 4
  · by_cases b : v.h = 4
    · have l := joint_positive v w vw _ _ _ _ _ _ approved5 a (by omega) (by omega)
      have r := joint_positive w v wv _ _ _ _ _ _ approved5 (by omega) (by omega) (by omega)
      have e := flip_sign v w vw shift5 shift5 rfl (by decide)
      omega
    · have l := joint_positive v w vw _ _ _ _ _ _ approved6 a (by omega) (by omega)
      have no (z : Pivot) : selfPart z shift6.k = 0 := by
        refine sum_eq_zero fun x _ => ?_
        simp [vertical,energy,shift6]
      rw [surplus,no,no] at l
      simp [shift6] at l
  have a5 : v.b.g = 5 := by omega
  by_cases b : v.h = 5
  · have l := joint_positive v w vw _ _ _ _ _ _ approved7 a5 (by omega) (by omega)
    have r := joint_positive w v wv _ _ _ _ _ _ approved7 (by omega) (by omega) (by omega)
    have e := flip_sign v w vw shift7 shift7 rfl (by decide)
    omega
  · have l := joint_positive v w vw _ _ _ _ _ _ approved8 a5 (by omega) (by omega)
    have r := joint_positive w v wv _ _ _ _ _ _ approved9 (by omega) (by omega) (by omega)
    have e := flip_sign v w vw shift8 shift9 rfl (by decide)
    omega

/- Relate the two views of a graph. The row set for one endpoint,
   restricted to the distinguished column, is the other endpoint's
   neighborhood with just the first endpoint removed. -/
abbrev weight (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (x : Fin 25) :=
  ∑ y ∈ G.neighborFinset x, G.degree y
abbrev slack (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (x : Fin 25) :=
  G.edgeFinset.card - weight G x - 26

structure Real (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (c u : Fin 25) (v : Pivot) : Prop where
  other : v.p = u
  side : v.b.A = G.neighborFinset c
  col : ∀ a ∈ v.b.A, v.b.col a = (G.neighborFinset a).erase c
  columns : ∀ x, v.b.S x = G.neighborFinset x ∩ G.neighborFinset c
  degree : ∀ x, v.b.d x = G.degree x
  edges : v.b.m = G.edgeFinset.card
  center : v.b.g = slack G c
  opposite : v.h = slack G u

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

lemma sum_mark (v : Pivot) (a : Fin 25) :
    loadY v a = (((v.b.col a ∩ v.Y).card:ℕ):ℤ) ∧
    loadR v a + loadY v a = ((v.b.col a).card:ℤ) := by
  constructor
  · rw [loadY,← Nat.cast_sum, ← filter_mem_eq_inter,card_filter]
    refine congrArg Nat.cast (sum_congr rfl fun x hx => ?_)
    exact mark v x (mem_filter.mp hx).1
  · unfold loadR loadY
    rw [sum_sub_distrib,sub_add_cancel,sum_const,nsmul_eq_mul,mul_one]

lemma reverse_view (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (c u : Fin 25) (v w : Pivot) (left : Real G c u v) (right : Real G u c w) :
    Reverse v w := by
  have y : v.Y = (G.neighborFinset u).erase c := by
    rw [Pivot.Y,left.col _ v.mem,left.other]
  have z : w.Y = (G.neighborFinset c).erase u := by
    rw [Pivot.Y,right.col _ w.mem,right.other]
  refine ⟨left.edges.trans right.edges.symm,left.opposite.trans right.center.symm,?_,?_⟩
  · rw [left.side,left.other,z]
  intro a ha
  have hv : a ∈ v.b.A := by
    rw [left.side]
    rw [z] at ha
    exact (mem_erase.mp ha).2
  have edge (r) (hr : r ∈ v.b.A) : c ∈ G.neighborFinset r :=
    (G.mem_neighborFinset r c).mpr ((G.mem_neighborFinset c r).mp (left.side ▸ hr)).symm
  have pu : u ∈ v.b.A := left.other ▸ v.mem
  have cm : c ∈ w.b.S a := by
    rw [right.columns]
    exact mem_inter.mpr ⟨edge a hv,edge u pu⟩
  have inter : v.b.col a ∩ v.Y = (w.b.S a).erase c := by
    rw [left.col a hv,y,right.columns]
    ext x
    simp only [mem_erase,mem_inter]
    tauto
  obtain ⟨ty,tr⟩ := sum_mark v a
  rw [inter,card_erase_of_mem cm] at ty
  change loadY v a = ((w.b.s a-1:ℕ):ℤ) at ty
  have h : (v.b.col a).card + 1 = w.b.d a := by
    rw [right.degree,← left.degree,← v.b.side.2.2]
    exact (v.b.cols a hv).1
  obtain ⟨_,_,st,pos,_⟩ := w.b.rows a (mem_filter.mp ha).1
  change w.b.s a + w.b.t a = w.b.d a at st
  change 1 ≤ w.b.s a at pos
  exact ⟨by omega,ty⟩

set_option maxHeartbeats 550000 in
lemma make_view (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (lo : 97 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 99)
    (deg : ∀ x, 3 ≤ G.degree x ∧ G.degree x ≤ 9)
    (bad : ∀ S : Points, (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (c u : Fin 25) (edge : G.Adj c u) (dc : G.degree c = 9) (du : G.degree u = 9) :
    ∃ v : Pivot, Real G c u v := by
  let m := G.edgeFinset.card
  have cap (x) : weight G x + tax (G.degree x) ≤ m := by
    by_cases large : 8 ≤ G.degree x
    · have h := weight_cap G tf sat lo hi deg bad exclude_low x large
      have top := (deg x).2
      have e : tax (G.degree x) = 39-G.degree x := by unfold tax; split_ifs <;> omega
      rw [e]
      exact h
    · have e : tax (G.degree x) = 26 := by unfold tax; split_ifs <;> omega
      rw [e]
      exact independent_cap G bad _ (independent_neighbors G tf x)
  have hc : weight G c + 30 ≤ m := by have := cap c; rw [dc] at this; exact this
  have hu : weight G u + 30 ≤ m := by have := cap u; rw [du] at this; exact this
  let L := centered G tf sat c
  obtain ⟨b,side,rows,deg',a,edges,q,s,d⟩ :=
    realize G tf sat lo hi (fun x => (deg x).1) bad L 9 1
      ((G.card_neighborFinset_eq_degree c).trans dc) (card_singleton c)
      (fun x => (deg x).2) (m-weight G c)
      (Nat.add_sub_of_le (show weight G c ≤ m by omega)) (by decide)
  change b.A = G.neighborFinset c at side
  have center : c ∉ b.C := by
    rw [rows]
    exact fun h => (mem_sdiff.mp h).2 (mem_singleton_self c)
  have supp (x) : b.S x = G.neighborFinset x ∩ G.neighborFinset c := by rw [s]; rfl
  have degree (x) : b.d x = G.degree x := by rw [deg']
  have cols := col_description G c b side center supp degree
  have ua : u ∈ b.A := by rw [side]; exact (G.mem_neighborFinset _ _).mpr edge
  have adj : c ∈ G.neighborFinset u := (G.mem_neighborFinset _ _).mpr edge.symm
  have gu : b.g = slack G c := by rw [Frame.g,q]
  have opp : (∑ x ∈ b.col u, b.d x) + 9 + 26 + slack G u = b.m := by
    rw [cols u ua,deg',edges]
    have eq : (∑ x ∈ (G.neighborFinset u).erase c, G.degree x) + 9 = weight G u := by
      have h := sum_erase_add (G.neighborFinset u) (fun x => G.degree x) adj
      rw [dc] at h
      exact h
    rw [eq]
    change weight G u + 26 + (m-weight G u-26) = m
    omega
  have wt (x) (hx : x ∈ b.C) :
      (∑ p ∈ b.S x, b.d p) + (∑ y ∈ b.D x, b.d y) + tax (b.d x) ≤ b.m := by
    obtain ⟨_,_,_,_,_,rest⟩ := layout_geom G L
    simp only [s,d,deg',edges]
    have eq := rest x (rows ▸ hx)
    rw [← eq,add_comm (∑ p ∈ G.neighborFinset x ∩ L.A, G.degree p),
      ← sum_union (disjoint_sdiff_inter (G.neighborFinset x) L.A),sdiff_union_inter]
    exact cap x
  have large : 4 ≤ b.g := by rw [gu]; change 4 ≤ m-weight G c-26; omega
  have high : 4 ≤ slack G u := by change 4 ≤ m-weight G u-26; omega
  exact ⟨⟨b,u,a,ua,(degree u).trans du,slack G u,large,high,opp,wt⟩,
    rfl,side,cols,supp,degree,edges,gu,rfl⟩

lemma finish : H3 := by
  intro G _ tf sat lo hi deg _cap bad _pin u v edge du dv
  exfalso
  obtain ⟨p,hp⟩ := make_view G tf sat lo hi deg bad u v edge du dv
  obtain ⟨q,hq⟩ := make_view G tf sat lo hi deg bad v u edge.symm dv du
  have f := reverse_view G u v p q hp hq
  have r := reverse_view G v u q p hq hp
  rcases le_total p.b.g q.b.g with h|h
  · exact impossible p q f r h
  · exact impossible q p r f h

end Rows

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1.H3 :=
  Rows.finish
