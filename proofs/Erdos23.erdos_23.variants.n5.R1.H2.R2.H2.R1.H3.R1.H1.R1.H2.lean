import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378348
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378724

/- For a center of degree 8, 9 or 10, bound the weight of its
   neighborhood. First sharpen the degree sum bound on edges to 18.
   Then sharpen the weight bounds and use a second moment estimate.
   The integer combinations used below are verified in the kernel. -/
open Finset
namespace Ten
open SimpleGraph
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1

/- A is a neighborhood of size a. The k=1 omitted vertex is its
   center. The other vertices C have supports S and outside neighbors D.
   E bounds the sum of degrees on each edge. -/
abbrev Points := Finset (Fin 25)
def minor (d s : ℕ) := d - 2*s
def star (d s : ℕ) := d + 2 - 2*s

def tax (a E q d : ℕ) :=
  if d = 10 then (if a = 10 then q else 30)
  else if E = 19 then (if a = 8 ∧ d = 9 then 30 else 26)
  else if d = 9 then (if a = 9 then 30 else 31)
  else if d = 8 then (if a = 10 then 32 else 31)
  else 26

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
  E : ℕ
  side : 8 ≤ a ∧ a ≤ 10 ∧ k = 1 ∧ 18 ≤ E ∧ E ≤ 19
  na : A.card = a
  nc : C.card + a + k = 25
  lo : 97 ≤ m
  hi : m ≤ 99
  qlo : 26 ≤ q
  qhi : q ≤ 75
  limit : ∀ x, d x ≤ 10
  positive : ∀ x, 3 ≤ d x
  defA : (∑ p ∈ A, d p) + q = m
  defC : (∑ x ∈ C, d x) + k*a = m + q
  rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧
    (S x).card + (D x).card = d x ∧ 1 ≤ (S x).card ∧
    ((D x).card = 0 → (S x).card = a)
  cols : ∀ p ∈ A, (C.filter fun x => p ∈ S x).card + k = d p ∧ d p + a ≤ E ∧
    (∑ x ∈ C.filter (fun x => p ∈ S x), d x) + a + tax a E q (d p) ≤ m
  inner : ∀ x ∈ C, x ∉ D x ∧ (D x).card + a ≤ 18
  edge : ∀ x ∈ C, ∀ y ∈ D x, x ∈ D y ∧
    Disjoint (S x) (S y) ∧ Disjoint (D x) (D y)
  pair : ∀ x ∈ C, ∀ y ∈ D x, d x + d y ≤ E
  link : ∀ x ∈ C, ∀ p ∈ S x, d x + d p ≤ E
  witness : a = 9 → E = 18 → ∃ x ∈ C, d x = 10
  wt : ∀ x ∈ C, (∑ p ∈ S x, d p) + (∑ y ∈ D x, d y) + tax a E q (d x) ≤ m
  pin : ∀ x ∈ C, ∀ I : Points, I ⊆ C → x ∈ I → (∀ y ∈ I, ∀ z ∈ I, z ∉ D y) →
    26 ≤ k * min (S x).card (a - (S x).card) + (∑ y ∈ I, (S y \ S x).card) +
      ∑ y ∈ C \ (I ∪ D x), d y / 2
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
abbrev Frame.fixed (b : Frame) (u : ℕ) := b.k * min u (b.a-u)

lemma side_le (b : Frame) : b.a ≤ 11 := by
  have := b.side
  omega

lemma no_internal_graph (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (X Y : Points) (no : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) :
    (∑ x ∈ X, (G.neighborFinset x ∩ Y).card) = 0 := by
  refine sum_eq_zero fun x hx => card_eq_zero.mpr ?_
  refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
  exact no x hx y (mem_inter.mp hy).2 ((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1)

lemma inside_join (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (X Y : Points) (dis : Disjoint X Y) :
    (∑ x ∈ X ∪ Y, (G.neighborFinset x ∩ (X ∪ Y)).card) =
      (∑ x ∈ X, (G.neighborFinset x ∩ X).card) +
      (∑ y ∈ Y, (G.neighborFinset y ∩ Y).card) +
      2 * ∑ x ∈ X, (G.neighborFinset x ∩ Y).card := by
  have eq (z) : (G.neighborFinset z ∩ (X ∪ Y)).card =
      (G.neighborFinset z ∩ X).card + (G.neighborFinset z ∩ Y).card := by
    rw [inter_union_distrib_left,card_union_of_disjoint
      (dis.mono inter_subset_right inter_subset_right)]
  rw [sum_union dis]
  simp_rw [eq,sum_add_distrib]
  rw [sum_flip G Y X]
  omega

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

lemma gain_limit (C : Finset (Fin 25)) (D : Fin 25 → Finset (Fin 25))
    (p : Fin 25 → ℕ)
    (sym : ∀ x ∈ C, ∀ y ∈ C, y ∈ D x ↔ x ∈ D y)
    (loop : ∀ x ∈ C, x ∉ D x)
    (tri : ∀ x ∈ C, ∀ y ∈ C, y ∈ D x → Disjoint (D x) (D y))
    (cut : ∀ T : Finset (Fin 25), T ⊆ C →
      (∑ x ∈ T, p x) ≤ 3 + ∑ x ∈ T, (D x ∩ T).card) :
    (∑ x ∈ C, (2 * p x - 1)) ≤ 9 := by
  let w := fun x => 2 * p x - 1
  -- The bounds for budgets 0, 1, 2 and 3 are 0, 2, 5 and 9.
  -- Budget 2 occurs only after removing a vertex of maximum profit 1.
  have aux (k : ℕ) : ∀ U : Finset (Fin 25), U ⊆ C → k ≤ 3 →
      (k = 2 → ∀ x ∈ U, p x ≤ 1) →
      (∀ T : Finset (Fin 25), T ⊆ U →
        (∑ x ∈ T, p x) ≤ k + ∑ x ∈ T, (D x ∩ T).card) →
      (∑ x ∈ U, w x) ≤ 2 * k + (k - 1) + (k - 2) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U sub lim unit cuts
      by_cases pos : ∃ x ∈ U, 0 < p x
      · obtain ⟨x, hx, px⟩ := pos
        obtain ⟨z, hz, best⟩ := exists_max_image U p ⟨x, hx⟩
        have pz : 0 < p z := lt_of_lt_of_le px (best x hx)
        obtain ⟨zk, nb, drop⟩ := peel U D p k
          (fun a ha b hb => sym a (sub ha) b (sub hb))
          (fun a ha => loop a (sub ha))
          (fun a ha b hb => tri a (sub ha) b (sub hb)) cuts z hz
        have ns : D z ∩ U ⊆ U.erase z := by
          intro y hy
          obtain ⟨yn, yu⟩ := mem_inter.mp hy
          exact mem_erase.mpr ⟨fun e => loop z (sub hz) (e ▸ yn), yu⟩
        let R := U.erase z \ (D z ∩ U)
        have re : R ⊆ U.erase z := fun _ h => (mem_sdiff.mp h).1
        have ru : R ⊆ U := fun _ h => (mem_erase.mp (re h)).2
        have residual : ∀ T : Finset (Fin 25), T ⊆ R →
            (∑ y ∈ T, p y) ≤ k - p z + ∑ y ∈ T, (D y ∩ T).card := by
          intro T ht
          have h := drop T (fun _ hy => re (ht hy))
          have eq : (∑ y ∈ T, (p y - if y ∈ D z then 2 else 0)) = ∑ y ∈ T, p y := by
            refine sum_congr rfl fun y hy => ?_
            have no : y ∉ D z := fun yn =>
              (mem_sdiff.mp (ht hy)).2 (mem_inter.mpr ⟨yn, ru (ht hy)⟩)
            rw [if_neg no, Nat.sub_zero]
          rwa [eq] at h
        have nextUnit : k - p z = 2 → ∀ y ∈ R, p y ≤ 1 := by
          intro h y hy
          have b := best y (ru hy)
          omega
        have rest := ih (k - p z) (by omega) R (fun _ h => sub (ru h))
          (by omega) nextUnit residual
        have pair : ∀ y ∈ D z ∩ U, p y ≤ 2 := by
          intro y hy
          obtain ⟨yn, yu⟩ := mem_inter.mp hy
          have b := best y yu
          have h := drop {y} (singleton_subset_iff.mpr (ns hy))
          have empty : D y ∩ {y} = ∅ :=
            disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr (loop y (sub yu)))
          rw [sum_singleton, if_pos yn, sum_singleton, empty, card_empty] at h
          omega
        have light : p z = 1 → (∑ y ∈ D z ∩ U, w y) ≤ k := by
          intro one
          refine le_trans ?_ nb
          refine sum_le_sum fun y hy => ?_
          have b := best y (mem_inter.mp hy).2
          dsimp only [w]
          omega
        have heavy : (∑ y ∈ D z ∩ U, 2 * w y) ≤ ∑ y ∈ D z ∩ U, 3 * p y := by
          refine sum_le_sum fun y hy => ?_
          have b := pair y hy
          dsimp only [w]
          omega
        rw [← mul_sum, ← mul_sum] at heavy
        have split : (∑ y ∈ R, w y) + (∑ y ∈ D z ∩ U, w y) + w z = ∑ y ∈ U, w y := by
          unfold R
          rw [sum_sdiff ns, sum_erase_add U w hz]
        have wz : w z = 2 * p z - 1 := rfl
        by_cases one : p z = 1
        · have cost := light one
          omega
        · have ne : k ≠ 2 := by
            intro h
            have b := unit h z hz
            omega
          omega
      · have zero : ∀ x ∈ U, w x = 0 := by
          intro x hx
          have h : ¬ 0 < p x := fun h => pos ⟨x, hx, h⟩
          dsimp only [w]
          omega
        rw [sum_eq_zero zero]
        exact Nat.zero_le _
  exact aux 3 C (fun _ h => h) (by decide) (by intro h; omega) cut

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

set_option maxHeartbeats 500000 in
lemma layout_pin (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (L : Layout G)
    (tf : G.CliqueFree 3)
    (bad : ∀ S : Points, (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (x) (hx : x ∈ L.C) (I : Points) (ic : I ⊆ L.C) (xi : x ∈ I)
    (ii : ∀ y ∈ I, ∀ z ∈ I, z ∉ G.neighborFinset y ∩ L.C) :
    let S := G.neighborFinset x ∩ L.A
    let D := G.neighborFinset x ∩ L.C
    26 ≤ L.O.card * min S.card (L.A.card - S.card) +
      (∑ y ∈ I, ((G.neighborFinset y ∩ L.A) \ S).card) +
      ∑ y ∈ L.C \ (I ∪ D), G.degree y / 2 := by
  obtain ⟨ao,ac,oc,oi,no,rest⟩ := layout_geom G L
  let X := G.neighborFinset x
  let S := X ∩ L.A
  let D := X ∩ L.C
  let J := L.A \ S
  let Y := I ∪ J
  have ja : J ⊆ L.A := sdiff_subset
  have ni : ∀ y ∈ I, ∀ z ∈ I, ¬ G.Adj y z := fun y hy z hz e =>
    ii y hy z hz (mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr e,ic hz⟩)
  have nj : ∀ y ∈ J, ∀ z ∈ J, ¬ G.Adj y z :=
    fun y hy z hz => L.ai y (ja hy) z (ja hz)
  have ij : Disjoint I J := ac.symm.mono ic ja
  have xy : Disjoint X Y := by
    refine disjoint_left.mpr fun z hz hy => ?_
    rcases mem_union.mp hy with hi | hj
    · exact ni x xi z hi ((G.mem_neighborFinset x z).mp hz)
    · exact (mem_sdiff.mp hj).2 (mem_inter.mpr ⟨hz,ja hj⟩)
  have ox : Disjoint L.O X := disjoint_left.mpr fun z hz h =>
    no z hz x hx ((G.mem_neighborFinset x z).mp h).symm
  have oy : Disjoint L.O Y := disjoint_union_right.mpr ⟨oc.mono_right ic,ao.symm.mono_right ja⟩
  have xx := inside_zero G X (independent_neighbors G tf x)
  have oo := inside_zero G L.O oi
  have yy : (∑ y ∈ Y, (G.neighborFinset y ∩ Y).card) =
      2 * ∑ y ∈ I, ((G.neighborFinset y ∩ L.A) \ S).card := by
    rw [inside_join G I J ij, inside_zero G I ni, inside_zero G J nj,zero_add,zero_add]
    refine congrArg (2 * ·) (sum_congr rfl fun y _ => congrArg Finset.card ?_)
    ext z
    simp only [J,mem_inter,mem_sdiff,and_assoc]
  have weight (U : Points) : (∑ z ∈ L.O, (G.neighborFinset z ∩ U).card) =
      L.O.card * (L.A ∩ U).card := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun z hz => by rw [L.center z hz]
  have ax : (L.A ∩ X).card = S.card := congrArg Finset.card (inter_comm _ _)
  have ay : (L.A ∩ Y).card = L.A.card - S.card := by
    have same : L.A ∩ Y = J := by
      rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp (ac.mono_right ic),
        inter_eq_right.mpr ja,empty_union]
    rw [same,card_sdiff_of_subset (show S ⊆ L.A from inter_subset_right)]
  have split : X = S ∪ D := by
    have e : X \ L.A = D := rest x hx
    rw [← e]
    rw [union_comm]
    exact (sdiff_union_inter _ _).symm
  have sides : X ∪ Y = L.A ∪ (I ∪ D) := by
    rw [split, ← sdiff_union_of_subset (show S ⊆ L.A from inter_subset_right)]
    change S ∪ D ∪ (I ∪ J) = (J ∪ S) ∪ (I ∪ D)
    ac_rfl
  have free : (L.O ∪ X ∪ Y)ᶜ = L.C \ (I ∪ D) := by
    rw [union_assoc,sides]
    ext z
    simp only [Layout.C,mem_compl,mem_union,mem_sdiff,not_or]
    exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩,fun h => ⟨h.1.2,h.1.1,h.2⟩⟩
  have move : X ∪ (L.O ∪ Y) = L.O ∪ X ∪ Y := by ac_rfl
  have first := pinned G bad (L.O ∪ X) Y (disjoint_union_left.mpr ⟨oy,xy⟩)
  have second := pinned G bad X (L.O ∪ Y) (disjoint_union_right.mpr ⟨ox.symm,xy⟩)
  rw [inside_join G L.O X ox,oo,xx,yy,weight,ax,free] at first
  rw [inside_join G L.O Y oy,oo,xx,yy,weight,ay,move,free] at second
  dsimp only
  change 26 ≤ L.O.card * min S.card (L.A.card - S.card) +
    (∑ y ∈ I, ((G.neighborFinset y ∩ L.A) \ S).card) +
    ∑ y ∈ L.C \ (I ∪ D), G.degree y / 2
  rcases le_total S.card (L.A.card-S.card) with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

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

lemma bundle_row (b : Frame) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ 3)
    (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, subtotal j (b.s x) (b.over x y) (b.d y) (b.s y)) +
      subtotal j (b.s x) (b.s x) (b.d x) (b.s x) ≤
    aCount j (b.s x) * b.g + coef j (b.s x) * (∑ a ∈ b.S x, b.d a) := by
  have sub := (b.rows x hx).1
  have hk : b.s x ≤ 11 := (card_le_card sub).trans (b.na.trans_le (side_le b))
  obtain ⟨ck,cost⟩ := count_coef j (b.s x) hj hk
  have h := bundle_bound b j hj (b.S x) sub
  have iden := column_total b (b.S x) sub
  have self : b.over x x = b.s x := by simp [Frame.over,Frame.i,Frame.s]
  have sc := sum_erase_add b.C
    (fun y => subtotal j (b.s x) (b.over x y) (b.d y) (b.s y)) hx
  rw [self] at sc
  change (∑ y ∈ b.C, subtotal j (b.s x) (b.over x y) (b.d y) (b.s y)) ≤
    aCount j (b.s x) * (b.g+b.k*j) + ∑ y ∈ b.C, aCost j (b.s x) (b.over x y) at h
  simp_rw [cost] at h
  have prod : aCount j (b.s x) * (b.k*j) = coef j (b.s x) * (b.k*b.s x) := by
    rw [mul_left_comm,ck,mul_left_comm]
  rw [mul_add, prod, ← mul_sum, add_assoc, ← mul_add,
    add_comm (b.k*b.s x) (∑ y ∈ b.C, b.over x y)] at h
  rw [sc, ← iden]
  exact h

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

def pinnedPay (s i d z : ℕ) := i*(z-i) + (s-i)*(d/2)

def mult (s i : ℕ) := if s < 2*i then 2 else if s = 2*i then 1 else 0
def majorityPay (s i d z : ℕ) := mult s i * (z-i) + (2-mult s i)*(d/2)

lemma pin_family (b : Frame) (x) (hx : x ∈ b.C) (I : Fin 25 → Points)
    (sub : ∀ a ∈ b.S x, I a ⊆ b.C) (mem : ∀ a ∈ b.S x, x ∈ I a)
    (ind : ∀ a ∈ b.S x, ∀ y ∈ I a, ∀ z ∈ I a, z ∉ b.D y) :
    b.s x * 26 ≤ b.s x * b.fixed (b.s x) +
      ∑ y ∈ b.C.erase x, (if y ∈ b.D x then 0 else
        ∑ a ∈ b.S x, if y ∈ I a then b.s y-b.over x y else b.d y/2) := by
  let f (a y : Fin 25) := if y ∈ b.D x then 0 else
    if y ∈ I a then (b.S y \ b.S x).card else b.d y / 2
  have one (a) (ha : a ∈ b.S x) :
      26 ≤ b.fixed (b.s x) + ∑ y ∈ b.C, f a y := by
    have h := b.pin x hx (I a) (sub a ha) (mem a ha) (ind a ha)
    have eq : b.C \ (I a ∪ b.D x) = b.C.filter (fun y => y ∉ I a ∧ y ∉ b.D x) := by
      ext y
      simp only [mem_sdiff,mem_filter,mem_union,not_or]
    have cost : (∑ y ∈ I a, (b.S y \ b.S x).card) +
        (∑ y ∈ b.C \ (I a ∪ b.D x), b.d y / 2) = ∑ y ∈ b.C, f a y := by
      have keep : b.C.filter (fun y => y ∈ I a) = I a := by
        rw [filter_mem_eq_inter,inter_eq_right.mpr (sub a ha)]
      rw [eq,← keep]
      simp only [sum_filter,mem_filter,← sum_add_distrib]
      refine sum_congr rfl fun y hy => ?_
      by_cases dy : y ∈ b.D x
      · have na : y ∉ I a := fun k => ind a ha x (mem a ha) y k dy
        simp [f,hy,dy,na]
      · by_cases hay : y ∈ I a <;> simp [f,hy,dy,hay]
    rw [← cost, ← add_assoc]
    exact h
  have all := sum_le_sum one
  rw [sum_const, sum_add_distrib, sum_const, smul_eq_mul, smul_eq_mul, sum_comm] at all
  have self : (∑ a ∈ b.S x, f a x) = 0 := by
    exact sum_eq_zero fun a ha => by simp [f, mem a ha]
  rw [← sum_erase_add _ _ hx,self,add_zero] at all
  refine le_trans all (le_of_eq (congrArg (_ + ·) (sum_congr rfl fun y _ => ?_)))
  have size : (b.S y \ b.S x).card = b.s y - b.over x y := by
    have z := card_sdiff_add_card_inter (b.S y) (b.S x)
    dsimp only [Frame.s, Frame.over, Frame.i]
    omega
  by_cases h : y ∈ b.D x <;> simp [f,h,size]

lemma star_ind (b : Frame) (a) :
    ∀ x ∈ b.col a, ∀ y ∈ b.col a, y ∉ b.D x := by
  intro x hx y hy adj
  exact disjoint_left.mp (b.edge x (mem_filter.mp hx).1 y adj).2.1
    (mem_filter.mp hx).2 (mem_filter.mp hy).2

lemma pin_total (b : Frame) (x) (hx : x ∈ b.C) :
    b.s x * 26 ≤ b.s x * b.fixed (b.s x) +
      ∑ y ∈ b.C.erase x, (if y ∈ b.D x then 0 else
        pinnedPay (b.s x) (b.over x y) (b.d y) (b.s y)) := by
  have h := pin_family b x hx b.col (fun _ _ => filter_subset _ _)
    (fun _ ha => mem_filter.mpr ⟨hx,ha⟩) (fun a _ => star_ind b a)
  refine le_trans h (le_of_eq (congrArg (_ + ·) (sum_congr rfl fun y hy => ?_)))
  simp only [Frame.col,mem_filter,(mem_erase.mp hy).2,true_and,integrate]
  rfl

lemma average_pin (X Y : Points) (u v : ℕ) :
    2 * (∑ a ∈ X, if chosen X Y a then u else v) =
      X.card * (mult X.card (Y ∩ X).card*u + (2-mult X.card (Y ∩ X).card)*v) := by
  unfold mult chosen
  split_ifs with h₁ h₂
  · simp only [h₁,true_or,if_true,sum_const,smul_eq_mul,Nat.sub_self,zero_mul,add_zero]
    rw [mul_left_comm]
  · simp only [h₂,lt_self_iff_false,false_or,true_and,integrate]
    rw [show 2*(Y ∩ X).card - (Y ∩ X).card = (Y ∩ X).card by omega,
      ← mul_add,← mul_assoc,one_mul,show 2-1=1 by decide,one_mul]
  · simp only [h₁,h₂,false_and,or_self,if_false,sum_const,smul_eq_mul,Nat.sub_zero,
      zero_mul,zero_add]
    rw [mul_left_comm]

lemma majority_pin (b : Frame) (x) (hx : x ∈ b.C) :
    2 * 26 ≤ 2 * b.fixed (b.s x) +
      ∑ y ∈ b.C.erase x, (if y ∈ b.D x then 0 else
        majorityPay (b.s x) (b.over x y) (b.d y) (b.s y)) := by
  let I (a : Fin 25) := b.C.filter fun y => chosen (b.S x) (b.S y) a
  have pos : 0 < (b.S x).card := (b.rows x hx).2.2.2.1
  have mem (a) (_ha : a ∈ b.S x) : x ∈ I a := by
    refine mem_filter.mpr ⟨hx,Or.inl ?_⟩
    rw [inter_self]
    omega
  have h := pin_family b x hx I (fun _ _ => filter_subset _ _) mem
    (fun a _ => major_ind b (b.S x) a)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [mul_add,mul_left_comm _ 2 (b.fixed _),mul_left_comm _ 2 26]
  apply le_trans (Nat.mul_le_mul_left 2 h)
  rw [mul_add,mul_sum,mul_sum]
  apply Nat.add_le_add_left
  refine sum_le_sum fun y hy => le_of_eq ?_
  by_cases e : y ∈ b.D x
  · simp [e]
  · simp only [e,if_false,I,mem_filter,(mem_erase.mp hy).2,true_and,average_pin]
    rfl

def gain (d s i : ℕ) := d+2*i-2*s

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

lemma support_star (b : Frame) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, b.over x y * gain (b.d y) (b.s y) (b.over x y)) +
      b.s x * b.d x + b.s x * b.center (b.s x) ≤
    b.s x * (b.g + ∑ p ∈ b.S x, b.d p) := by
  let f (y) := gain (b.d y) (b.s y) (b.over x y)
  have one (a) (_ha : a ∈ b.S x) : (∑ y ∈ b.col a, f y) + b.center (b.s x) ≤
      b.g + ∑ p ∈ b.S x, b.d p := by
    have h := take_full b (b.S x) (b.col a) (b.rows x hx).1 (filter_subset _ _)
    rw [no_internal b _ (star_ind b a),add_zero] at h
    exact h
  have h := sum_le_sum one
  rw [sum_add_distrib, mix_cols, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    ← sum_erase_add b.C _ hx] at h
  have self : f x = b.d x := by
    simp [f,gain,Frame.over,Frame.i,Frame.s]
  rw [self, inter_self] at h
  exact h

/- If x is profitable and a is outside its support, adjoining x
   first reduces the profit of its neighbors in the column of a. -/
def outsideGain (s t d z : ℕ) (e : Bool) :=
  if s < t ∧ e then minor d z else star d z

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

lemma small_two (b : Frame) (T : Points) (sub : T ⊆ b.C) (p : Fin 25 → ℕ)
    (budget : ∀ I : Points, I ⊆ T → (∑ x ∈ I, p x) ≤ 2 + ∑ x ∈ I, (b.D x ∩ I).card) :
    (∑ x ∈ T, (3*p x-1)) ≤ 10 := by
  have split (x) (hx : x ∈ T) := peel T b.D p 2 (fun z hz y hy =>
    ⟨fun h => (b.edge z (sub hz) y h).1,fun h => (b.edge y (sub hy) z h).1⟩)
    (fun z hz => (b.inner z (sub hz)).1)
    (fun z hz y _ h => (b.edge z (sub hz) y h).2.2) budget x hx
  by_cases high : ∃ x ∈ T, 2 ≤ p x
  · obtain ⟨x,hx,px⟩ := high
    obtain ⟨low,nb,drop⟩ := split x hx
    have peak : p x = 2 := by omega
    let V := b.D x ∩ T
    have vt : V ⊆ T.erase x := fun y hy => mem_erase.mpr
      ⟨fun h => (b.inner x (sub hx)).1 (h ▸ (mem_inter.mp hy).1),(mem_inter.mp hy).2⟩
    have eq : (∑ y ∈ V, (3*p y-1)) = ∑ y ∈ T.erase x, (3*p y-1) := by
      refine sum_subset vt fun y hy hn => ?_
      have miss : y ∉ b.D x := fun e => hn (mem_inter.mpr ⟨e,(mem_erase.mp hy).2⟩)
      have h := drop {y} (singleton_subset_iff.mpr hy)
      have emp : b.D y ∩ {y} = ∅ := disjoint_iff_inter_eq_empty.mp
        (disjoint_singleton_right.mpr (b.inner y (sub (mem_erase.mp hy).2)).1)
      rw [sum_singleton,sum_singleton,emp,card_empty,if_neg miss] at h
      omega
    have max : (∑ y ∈ V, 2*(3*p y-1)) ≤ ∑ y ∈ V, 5*p y := by
      refine sum_le_sum fun y hy => ?_
      have := (split y (mem_inter.mp hy).2).1
      omega
    rw [← mul_sum, ← mul_sum] at max
    rw [← sum_erase_add _ _ hx,← eq]
    change (∑ y ∈ V, p y) ≤ 2 at nb
    omega
  · have c := high_rows b T sub p 2 3 (by decide) budget
    change (∑ x ∈ T, countHits 3 (p x) 2) ≤ 5 at c
    have h : (∑ x ∈ T, (3*p x-1)) ≤ ∑ x ∈ T, 2*countHits 3 (p x) 2 := by
      refine sum_le_sum fun x hx => ?_
      have le : ¬ 2 ≤ p x := fun e => high ⟨x,hx,e⟩
      unfold countHits
      split <;> omega
    rw [← mul_sum] at h
    omega

lemma small_four (b : Frame) (T : Points) (sub : T ⊆ b.C) (few : T.card ≤ 15)
    (p : Fin 25 → ℕ)
    (budget : ∀ I : Points, I ⊆ T → (∑ x ∈ I, p x) ≤ 4 + ∑ x ∈ I, (b.D x ∩ I).card) :
    (∑ x ∈ T, (2*p x-1)) ≤ 15 := by
  let w (y) := 2*p y-1
  by_cases high : ∃ x ∈ T, 2 ≤ p x
  · obtain ⟨z,hz,pz⟩ := high
    obtain ⟨x,hx,best⟩ := exists_max_image T p ⟨z,hz⟩
    have big := pz.trans (best z hz)
    obtain ⟨low,nb,drop⟩ := peel T b.D p 4 (fun v hv y hy =>
        ⟨fun h => (b.edge v (sub hv) y h).1,fun h => (b.edge y (sub hy) v h).1⟩)
      (fun v hv => (b.inner v (sub hv)).1)
      (fun v hv y _ h => (b.edge v (sub hv) y h).2.2) budget x hx
    let V := b.D x ∩ T
    let R := T.erase x \ V
    have vt : V ⊆ T.erase x := fun y hy => mem_erase.mpr
      ⟨fun h => (b.inner x (sub hx)).1 (h ▸ (mem_inter.mp hy).1),(mem_inter.mp hy).2⟩
    have rt : R ⊆ T := sdiff_subset.trans (erase_subset _ _)
    have cut (I : Points) (it : I ⊆ R) :
        (∑ y ∈ I, p y) ≤ 4-p x + ∑ y ∈ I, (b.D y ∩ I).card := by
      have h := drop I (it.trans sdiff_subset)
      have eq : (∑ y ∈ I, (p y - if y ∈ b.D x then 2 else 0)) = ∑ y ∈ I, p y := by
        refine sum_congr rfl fun y hy => ?_
        have miss : y ∉ b.D x := fun e => (mem_sdiff.mp (it hy)).2 (mem_inter.mpr ⟨e,rt (it hy)⟩)
        rw [if_neg miss,Nat.sub_zero]
      rwa [eq] at h
    have one (y) (hy : y ∈ R) : p y ≤ 4-p x := by
      have h := cut {y} (singleton_subset_iff.mpr hy)
      have emp : b.D y ∩ {y} = ∅ := disjoint_iff_inter_eq_empty.mp
        (disjoint_singleton_right.mpr (b.inner y (sub (rt hy))).1)
      simpa only [sum_singleton,emp,card_empty,Nat.add_zero] using h
    have split : (∑ y ∈ R, w y) + (∑ y ∈ V, w y) + w x = ∑ y ∈ T, w y := by
      unfold R
      rw [sum_sdiff vt,sum_erase_add _ _ hx]
    change (∑ y ∈ V, p y) ≤ 4 at nb
    change (∑ y ∈ T, w y) ≤ 15
    have wx : w x = 2*p x-1 := rfl
    by_cases two : p x = 2
    · have h := small_two b R (rt.trans sub) p (by simpa only [two] using cut)
      have r : (∑ y ∈ R, 5*w y) ≤ ∑ y ∈ R, 3*(3*p y-1) := by
        refine sum_le_sum fun y hy => ?_
        have := one y hy
        unfold w
        omega
      have v : (∑ y ∈ V, 2*w y) ≤ ∑ y ∈ V, 3*p y := by
        refine sum_le_sum fun y hy => ?_
        have := best y (mem_inter.mp hy).2
        unfold w
        omega
      rw [← mul_sum,← mul_sum] at r v
      omega
    · have v : (∑ y ∈ V, 4*w y) ≤ ∑ y ∈ V, 7*p y := by
        refine sum_le_sum fun y hy => ?_
        have := best y (mem_inter.mp hy).2
        unfold w
        omega
      rw [← mul_sum,← mul_sum] at v
      by_cases four : p x = 4
      · have zero : ∑ y ∈ R, w y = 0 := by
          refine sum_eq_zero fun y hy => ?_
          have := one y hy
          unfold w
          omega
        omega
      · have h := high_rows b R (rt.trans sub) p (4-p x) 2 (by decide) cut
        have r : (∑ y ∈ R, w y) ≤ ∑ y ∈ R, countHits 2 (p y) (4-p x) := by
          refine sum_le_sum fun y hy => ?_
          have := one y hy
          unfold w countHits
          split <;> omega
        change (∑ y ∈ R, countHits 2 (p y) (4-p x)) ≤ 2 at h
        omega
  · have h : (∑ x ∈ T, (2*p x-1)) ≤ ∑ _x ∈ T, 1 := by
      refine sum_le_sum fun x hx => ?_
      have : ¬ 2 ≤ p x := fun e => high ⟨x,hx,e⟩
      omega
    rw [sum_const,smul_eq_mul,mul_one] at h
    exact h.trans few

def leftover (q p : ℕ) := (if q = 2 then 3 else 2)*p-1
def residualBound (q : ℕ) := if q = 2 then 10 else if q = 4 then 15 else 9

def kept (p f : ℕ) (e : Bool) := f - if 0 < p ∧ e then 2 else 0

lemma residual_bound (b : Frame) (G : ℕ) (gg : b.g ≤ G) (x) (hx : x ∈ b.C)
    (small : G-b.p x = 2 ∨ G-b.p x = 3 ∨ G-b.p x = 4) :
    (∑ y ∈ b.C.erase x, leftover (G-b.p x) (kept (b.p x) (b.p y) (b.e x y))) ≤
      residualBound (G-b.p x) := by
  have sym : ∀ z ∈ b.C, ∀ y ∈ b.C, y ∈ b.D z ↔ z ∈ b.D y :=
    fun z hz y hy => ⟨fun h => (b.edge z hz y h).1,fun h => (b.edge y hy z h).1⟩
  let f (y) := kept (b.p x) (b.p y) (b.e x y)
  have cut (T : Points) (sub : T ⊆ b.C.erase x) :
      (∑ y ∈ T, f y) ≤ G-b.p x + ∑ y ∈ T, (b.D y ∩ T).card := by
    by_cases pos : 0 < b.p x
    · have h := (peel b.C b.D b.p _ sym (fun y hy => (b.inner y hy).1)
        (fun z hz y _ h => (b.edge z hz y h).2.2) (low_budget b) x hx).2.2 T sub
      simp only [f,kept,pos,true_and,Frame.e,decide_eq_true_eq]
      exact h.trans (Nat.add_le_add_right (Nat.sub_le_sub_right gg _) _)
    · have low := low_budget b T (sub.trans (erase_subset _ _))
      have zero := Nat.eq_zero_of_not_pos pos
      simp only [f,kept,false_and,if_false,zero,lt_self_iff_false,tsub_zero]
      exact low.trans (Nat.add_le_add_right gg _)
  rcases small with he|he|he <;> rw [he] at cut ⊢
  · exact small_two b _ (erase_subset _ _) f cut
  · exact gain_limit (b.C.erase x) b.D f
      (fun z hz y hy => sym z (mem_erase.mp hz).2 y (mem_erase.mp hy).2)
      (fun y hy => (b.inner y (mem_erase.mp hy).2).1)
      (fun z hz y _ h => (b.edge z (mem_erase.mp hz).2 y h).2.2) cut
  · have size : (b.C.erase x).card ≤ 15 := by
      rw [card_erase_of_mem hx]
      have := b.nc
      have := b.side
      omega
    exact small_four b _ (erase_subset _ _) size f cut

/- In addition to single columns outside a support, use the whole
   complement as a move, with a choice of whether to shift the row too. -/
def fullPay (s t d z j : ℕ) (e : Bool) :=
  gain d z j - if s < t ∧ e then 2 else 0

lemma pay_column (b : Frame) (x) (hx : x ∈ b.C) (a) (ha : a ∈ b.A \ b.S x) :
    let K := b.A \ b.S x
    (∑ y ∈ b.col a, fullPay (b.s x) (b.t x) (b.d y) (b.s y) (b.i K y) (b.e x y)) +
      b.p x + b.center K.card ≤ b.g + ∑ p ∈ K, b.d p := by
  let K := b.A \ b.S x
  let f (y) := gain (b.d y) (b.s y) (b.i K y)
  let lim := b.g + ∑ p ∈ K, b.d p
  have cap : b.center K.card ≤ lim := by
    have := take_full b K ∅ sdiff_subset (empty_subset _)
    simpa only [sum_empty,zero_add,add_zero] using this
  have budget (T) (tc : T ⊆ b.C) :
      (∑ y ∈ T, f y) ≤ lim - b.center K.card + ∑ y ∈ T, (b.D y ∩ T).card := by
    have h : (∑ y ∈ T, f y) + b.center K.card ≤ lim + ∑ y ∈ T, (b.D y ∩ T).card :=
      take_full b K T sdiff_subset tc
    omega
  have ind := no_internal b _ (star_ind b a)
  have st : b.s x + b.t x = b.d x := (b.rows x hx).2.2.1
  have zero : b.i K x = 0 := by
    have inter : b.S x ∩ K = ∅ := by ext; simp [K]
    rw [Frame.i,inter,card_empty]
  have self : f x = b.p x := by simp only [f,gain,zero,mul_zero,add_zero,Frame.p,minor]
  change (∑ y ∈ b.col a, fullPay (b.s x) (b.t x) (b.d y) (b.s y) (b.i K y) (b.e x y)) +
      b.p x + b.center K.card ≤ lim
  by_cases pos : b.s x < b.t x
  · have sub : b.col a ⊆ b.C.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp ha).2 (e ▸ (mem_filter.mp hy).2),
        (mem_filter.mp hy).1⟩
    have cut := peel b.C b.D f _ (fun z hz y hy =>
      ⟨fun h => (b.edge z hz y h).1,fun h => (b.edge y hy z h).1⟩)
      (fun z hz => (b.inner z hz).1) (fun z hz y _ h => (b.edge z hz y h).2.2)
      budget x hx
    have h := cut.2.2 (b.col a) sub
    have hh := cut.1
    rw [ind,add_zero,self] at h
    rw [self] at hh
    simp only [fullPay,pos,true_and,Frame.e,decide_eq_true_eq]
    dsimp only [f] at h
    omega
  · have h := budget (b.col a) (filter_subset _ _)
    rw [ind,add_zero] at h
    have nil : b.p x = 0 := by unfold Frame.p minor; omega
    simp only [fullPay,pos,false_and,if_false,tsub_zero,nil,add_zero]
    dsimp only [f] at h
    omega

lemma full_outer (b : Frame) (x) (hx : x ∈ b.C) :
    let n := b.a-b.s x
    (∑ y ∈ b.C.erase x, (b.s y-b.over x y) *
      fullPay (b.s x) (b.t x) (b.d y) (b.s y) (b.s y-b.over x y) (b.e x y)) +
      n*b.p x + n*b.center n ≤ n*(b.g + ∑ p ∈ b.A \ b.S x, b.d p) := by
  let K := b.A \ b.S x
  let f (y) := fullPay (b.s x) (b.t x) (b.d y) (b.s y) (b.i K y) (b.e x y)
  have h : (∑ a ∈ K, ((∑ y ∈ b.col a, f y) + b.p x + b.center K.card)) ≤
      ∑ _a ∈ K, (b.g + ∑ p ∈ K, b.d p) := sum_le_sum (pay_column b x hx)
  have nk : K.card = b.a-b.s x := by unfold K; rw [card_sdiff_of_subset (b.rows x hx).1,b.na]
  rw [sum_add_distrib,sum_add_distrib,mix_cols] at h
  simp only [sum_const,smul_eq_mul,nk] at h
  change (∑ y ∈ b.C, b.i K y * f y) + _ + _ ≤ _ at h
  have empty : b.i K x = 0 := by simp [Frame.i,K,show b.S x ∩ (b.A \ b.S x) = ∅ by ext; simp]
  rw [← sum_erase_add _ _ hx,empty,zero_mul,add_zero] at h
  refine le_trans (le_of_eq (congrArg (· + _) (congrArg (· + _) ?_))) h
  refine sum_congr rfl fun y hy => ?_
  dsimp only [K,f]
  rw [outer_size b x y (mem_erase.mp hy).2]

set_option maxHeartbeats 900000 in
lemma assemble (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (lo : 97 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 99)
    (pos : ∀ x, 3 ≤ G.degree x)
    (bad : ∀ S : Points, (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (L : Layout G) (a k : ℕ) (na : L.A.card = a) (nk : L.O.card = k)
    (deg : ∀ x, G.degree x ≤ 10)
    (q : ℕ) (weight : (∑ z ∈ L.A, G.degree z) + q = G.edgeFinset.card)
    (E : ℕ) (side : 8 ≤ a ∧ a ≤ 10 ∧ k = 1 ∧ 18 ≤ E ∧ E ≤ 19)
    (ten : ∃ v, G.degree v = 10)
    (pair : ∀ x y, G.Adj x y → G.degree x + G.degree y ≤ E)
    (lim : ∀ x, (∑ y ∈ G.neighborFinset x, G.degree y) + tax a E q (G.degree x) ≤
      G.edgeFinset.card) : ∃ b : Frame, b.a = a ∧ b.E = E ∧ b.q = q := by
  obtain ⟨ao,ac,oc,oi,no,rest⟩ := layout_geom G L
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
  have one : L.O.card = 1 := nk.trans side.2.2.1
  obtain ⟨c,cc⟩ := card_eq_one.mp one
  have hc : c ∈ L.O := by rw [cc]; exact mem_singleton_self _
  have dc : G.degree c = a := by rw [← card_neighborFinset_eq_degree,L.center c hc,na]
  have hits (p) (hp : p ∈ A) : G.Adj c p :=
    (G.mem_neighborFinset c p).mp (by rw [L.center c hc]; exact hp)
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
    E := E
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
    pair := ?_
    link := ?_
    witness := ?_
    wt := ?_
    pin := by rw [← nk,← na]; exact layout_pin G L tf bad
    budget := by rw [← nk,← na]; exact layout_budget G L bad q weight
  },rfl,rfl,rfl⟩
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
    have cp := pair p c (hits p hp).symm
    rw [dc] at cp
    refine ⟨?_,cp,?_⟩
    · rw [eq,← nk,card_sdiff_of_subset inc,Nat.sub_add_cancel (card_le_card inc),
        card_neighborFinset_eq_degree]
    · have h := lim p
      rw [← sum_sdiff inc,cc,sum_singleton,dc] at h
      rw [eq,cc]
      exact h
  · intro x hx
    refine ⟨fun h => G.notMem_neighborFinset_self x (mem_inter.mp h).1, ?_⟩
    have dC : D x ⊆ L.C := inter_subset_right
    have sep : Disjoint L.O (D x) := oc.mono_right dC
    have dis : Disjoint (L.O ∪ D x) L.A :=
      disjoint_union_left.mpr ⟨ao.symm,(ac.symm.mono_left dC)⟩
    have independent : ∀ y ∈ L.O ∪ D x, ∀ z ∈ L.O ∪ D x, ¬ G.Adj y z := by
      intro y hy z hz
      rcases mem_union.mp hy with yo|yd <;> rcases mem_union.mp hz with zo|zd
      · exact oi y yo z zo
      · exact no y yo z (dC zd)
      · exact fun h => no z zo y (dC yd) h.symm
      · exact independent_neighbors G tf x y (mem_inter.mp yd).1 z (mem_inter.mp zd).1
    have h := two_sides G maxd bad _ _ dis independent ai
    rw [card_union_of_disjoint sep,one,na] at h
    omega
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
  · intro x _ p hp
    exact pair x p ((G.mem_neighborFinset x p).mp (mem_inter.mp hp).1)
  · intro small strong
    obtain ⟨v,hv⟩ := ten
    have off : v ∉ A := by
      intro va
      have := pair c v (hits v va)
      omega
    exact ⟨v, mem_sdiff.mpr ⟨mem_compl.mpr off,by
      rw [cc,mem_singleton]
      intro h
      rw [h] at hv
      omega⟩,hv⟩
  · intro x hx
    have h := lim x
    have dis : Disjoint (G.neighborFinset x \ A) (S x) :=
      disjoint_sdiff_inter (G.neighborFinset x) A
    have eq : G.neighborFinset x \ A = D x := rest x hx
    rw [← eq, add_comm (∑ a ∈ S x, G.degree a), ← sum_union dis,
      show (G.neighborFinset x \ A) ∪ S x = G.neighborFinset x from sdiff_union_inter _ _]
    exact h

/- The hypotheses used from H2. -/
structure Ground (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] : Prop where
  tf : G.CliqueFree 3
  sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z
  lo : 97 ≤ G.edgeFinset.card
  hi : G.edgeFinset.card ≤ 99
  deg : ∀ x, 3 ≤ G.degree x ∧ G.degree x ≤ 10
  bad : ∀ S : Points, (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card
  pair : ∀ x y, G.Adj x y → G.degree x + G.degree y ≤ 19
  ten : ∃ v, G.degree v = 10

abbrev weight (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (x : Fin 25) :=
  ∑ y ∈ G.neighborFinset x, G.degree y

def Bound (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (a z : ℕ) :=
  ∀ x, G.degree x = a → weight G x + z ≤ G.edgeFinset.card

lemma generic (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (h : Ground G) (x) :
    weight G x + 26 ≤ G.edgeFinset.card :=
  independent_cap G h.bad _ (independent_neighbors G h.tf x)

lemma edge_gap (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (h : Ground G)
    (t : Bound G 10 30) (n : Bound G 9 30)
    (x y) (e : G.Adj x y) (dx : G.degree x = 10) (dy : G.degree y = 9) : False := by
  let R := (G.neighborFinset x ∪ G.neighborFinset y)ᶜ
  have nr : R.card = 6 := by
    dsimp only [R]
    rw [Finset.card_compl, Fintype.card_fin,card_union_of_disjoint (opposite G h.tf e),
      card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,dx,dy]
  have total := sum_add_sum_compl (G.neighborFinset x ∪ G.neighborFinset y) (fun z => G.degree z)
  rw [sum_degrees_eq_twice_card_edges,sum_union (opposite G h.tf e)] at total
  change weight G x + weight G y + (∑ z ∈ R, G.degree z) = 2*G.edgeFinset.card at total
  have a := t x dx
  have b := n y dy
  have large : 60 ≤ ∑ z ∈ R, G.degree z := by omega
  have ten (z) (hz : z ∈ R) : G.degree z = 10 := by
    have high : (∑ v ∈ R.erase z, G.degree v) ≤ ∑ _v ∈ R.erase z, 10 :=
      sum_le_sum fun v _ => (h.deg v).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem hz,nr] at high
    rw [← sum_erase_add _ _ hz] at large
    have := (h.deg z).2
    omega
  have ind : ∀ v ∈ R, ∀ z ∈ R, ¬ G.Adj v z := by
    intro v hv z hz adj
    have := h.pair v z adj
    rw [ten v hv,ten z hz] at this
    omega
  have rx : G.neighborFinset x ∩ R = ∅ := disjoint_iff_inter_eq_empty.mp
    (disjoint_left.mpr fun _ f r => mem_compl.mp r (mem_union_left _ f))
  have ry : G.neighborFinset y ∩ R = ∅ := disjoint_iff_inter_eq_empty.mp
    (disjoint_left.mpr fun _ f r => mem_compl.mp r (mem_union_right _ f))
  have miss : Disjoint R {x,y} := by
    refine disjoint_left.mpr fun z hz hz' => mem_compl.mp hz ?_
    rcases mem_insert.mp hz' with rfl|f
    · exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr e.symm)
    · rw [mem_singleton.mp f]
      exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr e)
  have cut := move_bound G R ind h.bad ∅ {x,y} (empty_subset _) miss
  have two : (G.neighborFinset x ∩ {x,y}).card ≤ 2 :=
    (card_le_card inter_subset_right).trans (by rw [card_insert_of_notMem
       (show x ∉ ({y} : Points) by simpa using e.ne),card_singleton])
  have two' : (G.neighborFinset y ∩ {x,y}).card ≤ 2 :=
    (card_le_card inter_subset_right).trans (by rw [card_insert_of_notMem
       (show x ∉ ({y} : Points) by simpa using e.ne),card_singleton])
  simp only [sum_empty,sum_insert (show x ∉ ({y} : Points) by simpa using e.ne),
    sum_singleton,dx,dy,inter_empty,card_empty,rx,ry] at cut
  have := h.hi
  omega

lemma edge18 (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (h : Ground G)
    (t : Bound G 10 30) (n : Bound G 9 30)
    (x y) (e : G.Adj x y) : G.degree x + G.degree y ≤ 18 := by
  have d := (h.deg x).2
  have f := (h.deg y).2
  have g := h.pair x y e
  by_contra! hxy
  by_cases dx : G.degree x = 10
  · exact edge_gap G h t n x y e dx (by omega)
  · exact edge_gap G h t n y x e.symm (by omega) (by omega)

def regime (a E q : ℕ) :=
  (E = 19 ∧ ((a = 10 ∨ a = 9) ∧ q ≤ 29 ∨ a = 8 ∧ q ≤ 30)) ∨
  (E = 18 ∧ (a = 9 ∧ q = 30 ∨ a = 8 ∧ q = 31 ∨ a = 10 ∧ 30 ≤ q))

def Closes := ∀ b : Frame, regime b.a b.E b.q → False

lemma improve (close : Closes) (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (h : Ground G) (a E low high : ℕ) (prior : Bound G a low)
    (edges : ∀ x y, G.Adj x y → G.degree x + G.degree y ≤ E)
    (side : 8 ≤ a ∧ a ≤ 10 ∧ 1 = 1 ∧ 18 ≤ E ∧ E ≤ 19)
    (interval : ∀ q, low ≤ q → q < high → regime a E q ∧ tax a E q a ≤ q)
    (other : ∀ q, low ≤ q → q < high → ∀ x, G.degree x ≠ a →
      weight G x + tax a E q (G.degree x) ≤ G.edgeFinset.card) : Bound G a high := by
  intro u du
  by_contra! contra
  let V := univ.filter (fun z => G.degree z = a)
  have mem (x) (dx : G.degree x = a) : x ∈ V := mem_filter.mpr ⟨mem_univ _,dx⟩
  obtain ⟨v,hv,best⟩ := exists_max_image V (weight G) ⟨u,mem u du⟩
  have dv := (mem_filter.mp hv).2
  have start := prior v dv
  have bigger := best u (mem u du)
  let q := G.edgeFinset.card - weight G v
  have eq : weight G v + q = G.edgeFinset.card := by unfold q; omega
  have lq : low ≤ q := by omega
  have hq : q < high := by omega
  obtain ⟨here,small⟩ := interval q lq hq
  have lim (x) : weight G x + tax a E q (G.degree x) ≤ G.edgeFinset.card := by
    by_cases dx : G.degree x = a
    · have := best x (mem x dx)
      rw [dx]
      omega
    · exact other q lq hq x dx
  let L := centered G h.tf h.sat v
  have size : L.A.card = a := (G.card_neighborFinset_eq_degree v).trans dv
  obtain ⟨b,ba,be,bq⟩ := assemble G h.tf h.sat h.lo h.hi (fun x => (h.deg x).1)
    h.bad L a 1 size (card_singleton v) (fun x => (h.deg x).2) q eq E side h.ten edges lim
  exact close b (by rw [ba,be,bq]; exact here)

lemma finish (close : Closes) : H2 := by
  intro G _ tf sat lo hi deg _ind bad _pin pair _count _avoid v dv _best
  have h : Ground G := ⟨tf,sat,lo,hi,deg,bad,pair,v,dv⟩
  have prior (a) : Bound G a 26 := fun x _ => generic G h x
  have t : Bound G 10 30 := by
    refine improve close G h 10 19 26 30 (prior 10) pair (by decide) ?_ ?_
    · intro q low high
      exact ⟨Or.inl ⟨rfl,Or.inl ⟨Or.inl rfl,by omega⟩⟩,le_rfl⟩
    · intro q _ _ x ne
      simp only [tax,if_neg ne,if_true,show ¬(10:ℕ)=8 by decide,false_and,if_false]
      exact generic G h x
  have n : Bound G 9 30 := by
    refine improve close G h 9 19 26 30 (prior 9) pair (by decide) ?_ ?_
    · intro q low high
      exact ⟨Or.inl ⟨rfl,Or.inl ⟨Or.inr rfl,by omega⟩⟩,low⟩
    · intro q _ _ x _
      by_cases d : G.degree x = 10
      · rw [d]; exact t x d
      · simp only [tax,if_neg d,if_true,show ¬ (9:ℕ)=8 by decide,false_and,if_false]
        exact generic G h x
  have y : Bound G 8 31 := by
    refine improve close G h 8 19 26 31 (prior 8) pair (by decide) ?_ ?_
    · intro q low high
      exact ⟨Or.inl ⟨rfl,Or.inr ⟨rfl,by omega⟩⟩,low⟩
    · intro q _ _ x _
      by_cases d : G.degree x = 10
      · rw [d]; exact t x d
      by_cases f : G.degree x = 9
      · rw [f]; exact n x f
      simp only [tax,if_neg d,if_true,f,and_false,if_false]
      exact generic G h x
  have pairs := edge18 G h t n
  have m : Bound G 9 31 := by
    refine improve close G h 9 18 30 31 n pairs (by decide) ?_ ?_
    · intro q low high
      exact ⟨Or.inr ⟨rfl,Or.inl ⟨rfl,by omega⟩⟩,low⟩
    · intro q _ _ x ne
      by_cases d : G.degree x = 10
      · rw [d]; exact t x d
      by_cases f : G.degree x = 8
      · rw [f]; exact y x f
      simp only [tax,if_neg d,if_neg ne,if_neg f,show ¬(18:ℕ)=19 by decide,if_false]
      exact generic G h x
  have z : Bound G 8 32 := by
    refine improve close G h 8 18 31 32 y pairs (by decide) ?_ ?_
    · intro q low high
      exact ⟨Or.inr ⟨rfl,Or.inr (Or.inl ⟨rfl,by omega⟩)⟩,low⟩
    · intro q _ _ x ne
      by_cases d : G.degree x = 10
      · rw [d]; exact t x d
      by_cases f : G.degree x = 9
      · rw [f]; exact m x f
      simp only [tax,if_neg d,if_neg f,if_neg ne,show ¬(18:ℕ)=19 by decide,if_false]
      exact generic G h x
  have last : Bound G 10 100 := by
    refine improve close G h 10 18 30 100 t pairs (by decide) ?_ ?_
    · intro q low _
      exact ⟨Or.inr ⟨rfl,Or.inr (Or.inr ⟨rfl,low⟩)⟩,le_rfl⟩
    · intro q _ _ x ne
      by_cases d : G.degree x = 9
      · rw [d]; exact m x d
      by_cases f : G.degree x = 8
      · rw [f]; exact z x f
      simp only [tax,if_neg ne,if_neg d,if_neg f,show ¬(18:ℕ)=19 by decide,if_false]
      exact generic G h x
  have := last v dv
  omega

/- The column and row second moments give a short upper bound on
   q. This also keeps the final arithmetic checks small. -/
lemma moments (b : Frame) :
    (∑ a ∈ b.A, (b.col a).card * b.d a) + (∑ x ∈ b.C, b.t x * b.d x) +
      (∑ x ∈ b.C, tax b.a b.E b.q (b.d x)) ≤ b.C.card * b.m := by
  have first : (∑ x ∈ b.C, ∑ a ∈ b.S x, b.d a) =
      ∑ a ∈ b.A, (b.col a).card * b.d a := by
    have eq (a) : (b.col a).card * b.d a = ∑ _x ∈ b.col a, b.d a := by
      rw [sum_const, smul_eq_mul]
    simp_rw [eq, Frame.col, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (b.rows x hx).1]
  have second : (∑ x ∈ b.C, ∑ y ∈ b.D x, b.d y) =
      ∑ y ∈ b.C, b.t y * b.d y := by
    have forward : (∑ x ∈ b.C, ∑ y ∈ b.D x, b.d y) =
        ∑ x ∈ b.C, ∑ y ∈ b.C, if y ∈ b.D x then b.d y else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (b.rows x hx).2.1]
    rw [forward,sum_comm]
    refine sum_congr rfl fun y hy => ?_
    have sym : b.C.filter (fun x => y ∈ b.D x) = b.D y := by
      ext x
      exact ⟨fun h => (b.edge x (mem_filter.mp h).1 y (mem_filter.mp h).2).1,
        fun h => mem_filter.mpr ⟨(b.rows y hy).2.1 h,(b.edge y hy x h).1⟩⟩
    rw [← sum_filter,sym,sum_const,smul_eq_mul]
  have ok := sum_le_sum (s := b.C) fun x hx => b.wt x hx
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,first,second] at ok
  exact ok

lemma q_bound (b : Frame) (a : b.a = 10) (e : b.E = 18) : b.q ≤ 36 := by
  by_contra! h
  have k := b.side.2.2.1
  have n : b.C.card = 14 := by have := b.nc; omega
  have lo := b.lo
  have sumA := b.defA
  have sumC := b.defC
  have sumS := (row_totals b).1
  have m := moments b
  have col : (∑ p ∈ b.A, 24*b.d p) ≤
      ∑ p ∈ b.A, (2*((b.col p).card * b.d p) + 84) := by
    refine sum_le_sum fun p hp => ?_
    have lim := b.limit p
    have id : (b.col p).card + b.k = b.d p := (b.cols p hp).1
    have ht : ∀ d : Fin 11, 24*d.val ≤ 2*((d.val-1)*d.val)+84 := by decide
    rw [show (b.col p).card = b.d p - 1 by omega]
    exact ht ⟨b.d p,by omega⟩
  have row : (∑ x ∈ b.C, 35*b.d x) ≤ ∑ x ∈ b.C,
      (2*(b.t x * b.d x + tax b.a b.E b.q (b.d x)) + 19*b.s x + 90) := by
    refine sum_le_sum fun x hx => ?_
    have lim := b.limit x
    have st : b.s x + b.t x = b.d x := (b.rows x hx).2.2.1
    have pos : 1 ≤ b.s x := (b.rows x hx).2.2.2.1
    have tab : ∀ s d : Fin 11, 1 ≤ s.val → s.val ≤ d.val →
        35*d.val ≤ 2*((d.val-s.val)*d.val+tax 10 18 37 d.val)+19*s.val+90 := by decide
    have c := tab ⟨b.s x,by omega⟩ ⟨b.d x,by omega⟩ pos (show b.s x ≤ b.d x by omega)
    have inc : tax 10 18 37 (b.d x) ≤ tax b.a b.E b.q (b.d x) := by
      rw [a,e]
      unfold tax
      split_ifs <;> omega
    rw [show b.t x = b.d x-b.s x by omega]
    exact c.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left inc _)) _) _)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,b.na] at col row
  rw [a] at col
  rw [k,a] at sumC sumS
  rw [n] at row m
  omega

/- Bookkeeping for the number of degree-ten rows and of rows
   whose profit alone exceeds half the allowed budget. -/
def ten (d : ℕ) := if d = 10 then 1 else 0
def rich (G p : ℕ) := if (if G ≤ 5 then 3 else 4) ≤ p then 1 else 0

def Frame.H (b : Frame) := ∑ x ∈ b.C, ten (b.d x)
def Frame.N (b : Frame) (G : ℕ) := ∑ x ∈ b.C, rich G (b.p x)

structure Info where
  G : ℕ
  h : ℕ
  n : ℕ
  exactH : Bool
  exactN : Bool

structure Matches (b : Frame) (l : Info) : Prop where
  gg : b.g ≤ l.G
  floor : 6 ≤ l.G → 32 ≤ b.q
  h : l.h ≤ b.H
  n : l.n ≤ b.N l.G
  he : l.exactH → l.h = b.H
  ne : l.exactN → l.n = b.N l.G

def ceilingH (l : Info) := if l.exactH then l.h else 25

lemma col_tens (b : Frame) (l : Info) (mat : Matches b l) (v) :
    (∑ x ∈ b.col v, ten (b.d x)) ≤ ceilingH l := by
  have cap : b.H ≤ ceilingH l := by
    unfold ceilingH
    split
    next h => exact (mat.he h).symm.le
    next =>
      have c : b.H ≤ ∑ _x ∈ b.C, 1 := by
        refine sum_le_sum fun x _ => ?_
        unfold ten
        split <;> omega
      rw [sum_const,smul_eq_mul,mul_one] at c
      have := b.nc
      omega
  exact le_trans (sum_le_sum_of_subset (show b.col v ⊆ b.C from filter_subset _ _)) cap

/- The first six entries of a row multiply equalities. The other
   entries multiply inequalities, hence their type is natural. -/
structure Rates where
  c : ℤ
  n : ℤ
  s : ℤ
  t : ℤ
  o : ℤ
  a : ℤ
  g : ℕ
  w : ℕ
  u : ℕ
  v : ℕ
  z : ℕ
  p : ℕ
  h : ℕ
  j : ℕ
  f : ℕ
  l : ℕ
  l1 : ℕ
  l2 : ℕ
  l3 : ℕ
  y : ℕ
  ig : ℕ
  og : ℕ
  q2 : ℕ
  q3 : ℕ
  q4 : ℕ
  high : ℤ
  rich : ℤ
  fee : ℕ

structure Column where
  d : ℤ
  l : ℕ
  w : ℕ
  t : ℕ

structure Plane where
  r : ℤ
  b : ℤ
  s : ℤ
  t : ℤ
  d : ℤ
  high : ℤ
  rich : ℤ

def credit (j s d : ℕ) (g : ℕ) : ℤ :=
  (aCount j s : ℤ)*g - subtotal j s s d s

def basePrice (a k E m q s t : ℕ) (r : Rates) : ℤ :=
  let g := q - 26
  r.c*s + r.n*(24-(a:ℤ)-k) + r.s*((m:ℤ)-q-((k*a:ℕ):ℤ)-s) + r.t*(2*(q:ℤ)-t) - r.o*(((k*s:ℕ):ℤ)+s) + r.a*t +
  (r.g:ℤ)*g + (r.w:ℤ)*((m:ℤ)-tax a E q (s+t)) + (r.u:ℤ)*credit 1 s (s+t) g +
  (r.v:ℤ)*credit 2 s (s+t) g + (r.z:ℤ)*credit 3 s (s+t) g +
  (r.p:ℤ)*s*(((k * min s (a-s):ℕ):ℤ)-26)

def colPrice (l : Info) (a k E m q c : ℕ) (h : Column) : ℤ :=
  h.d*((c:ℤ)-k) + (h.l:ℤ)*((q-26:ℕ)+c : ℕ) + (h.w:ℤ)*((m:ℤ)-tax a E q c-a) + (h.t:ℤ)*ceilingH l

def baseFace (s : ℕ) (r : Rates) (z w i : ℕ) (e : Bool) : ℤ :=
  let d := z+w
  r.n + r.s*z + r.t*w + r.o*i + r.a*(if e then (1:ℕ) else 0) +
  (r.g:ℤ)*(if e then minor d z else 0) + (r.w:ℤ)*(if e then d else 0) +
  (r.u:ℤ)*subtotal 1 s i d z + (r.v:ℤ)*subtotal 2 s i d z +
  (r.z:ℤ)*subtotal 3 s i d z - (r.p:ℤ)*(if e then 0 else pinnedPay s i d z)

def baseLink (s : ℕ) (r : Rates) (c : ℕ) : ℤ :=
  r.c + ((r.w:ℤ) - r.o - (r.u:ℤ)*coef 1 s - (r.v:ℤ)*coef 2 s - (r.z:ℤ)*coef 3 s)*c

def colLink (h : Column) (s t : ℕ) : ℤ :=
  h.d + (h.l:ℤ)*star (s+t) s + (h.w:ℤ)*((s+t:ℕ):ℤ) + (h.t:ℤ)*ten (s+t)
abbrev Frame.val0 (b : Frame) (x) (r : Rates) (y) :=
  baseFace (b.s x) r (b.s y) (b.t y) (b.over x y) (b.e x y)

lemma e_sum (b : Frame) (x) (hx : x ∈ b.C) (f : Fin 25 → ℕ) :
    (∑ y ∈ b.C.erase x, if b.e x y then f y else 0) = ∑ y ∈ b.D x, f y := by
  have eq : (b.C.erase x).filter (fun y => b.e x y = true) = b.D x := by
    ext y
    simp only [mem_filter, mem_erase, Frame.e, decide_eq_true_eq]
    exact ⟨fun h => h.2,fun hy =>
      ⟨⟨fun e => (b.inner x hx).1 (e ▸ hy), (b.rows x hx).2.1 hy⟩, hy⟩⟩
  rw [← sum_filter, eq]

lemma elided (b : Frame) (x) (hx : x ∈ b.C) :
    ((b.C.erase x).card : ℤ) = 24 - (b.a : ℤ) - b.k ∧
    (∑ y ∈ b.C.erase x, (b.s y : ℤ)) = (b.m:ℤ) - b.q - ((b.k*b.a:ℕ):ℤ) - b.s x ∧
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
  have n := b.nc
  have side := b.side
  simp only [← Nat.cast_sum,card_erase_of_mem hx]
  change (∑ y ∈ b.C, b.over x y) + b.k*b.s x = _ at h
  refine ⟨?_,?_,?_,?_⟩ <;> omega

lemma credit_bound (b : Frame) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ 3) (x) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, (subtotal j (b.s x) (b.over x y) (b.d y) (b.s y) : ℤ)) ≤
    credit j (b.s x) (b.d x) b.g +
      (coef j (b.s x) : ℤ)*(∑ a ∈ b.S x, (b.d a : ℤ)) := by
  have h := bundle_row b j hj x hx
  rw [credit,← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_mul, ← Nat.cast_mul]
  omega

lemma column_bound (b : Frame) (l : Info) (mat : Matches b l) (a) (ha : a ∈ b.A) (h : Column) :
    (∑ x ∈ b.col a, colLink h (b.s x) (b.t x)) ≤ colPrice l b.a b.k b.E b.m b.q (b.d a) h := by
  have changeD : (∑ x ∈ b.col a, colLink h (b.s x) (b.t x)) =
      ∑ x ∈ b.col a, (h.d + (h.l:ℤ)*b.f x + (h.w:ℤ)*b.d x + (h.t:ℤ)*ten (b.d x)) := by
    refine sum_congr rfl fun x hx => ?_
    have d : b.s x + b.t x = b.d x := (b.rows x (mem_filter.mp hx).1).2.2.1
    rw [colLink,d]
  have size : (b.col a).card + b.k = b.d a := (b.cols a ha).1
  have eq : ((b.col a).card : ℤ) = (b.d a : ℤ) - b.k := by omega
  have wt : (∑ x ∈ b.col a, (b.d x:ℤ)) ≤ (b.m:ℤ)-tax b.a b.E b.q (b.d a)-b.a := by
    have h' : (∑ x ∈ b.col a, b.d x) + b.a + tax b.a b.E b.q (b.d a) ≤ b.m :=
      (b.cols a ha).2.2
    rw [← Nat.cast_sum]
    omega
  rw [changeD, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, eq,
    mul_comm _ h.d, ← mul_sum, ← mul_sum, ← mul_sum, ← Nat.cast_sum, colPrice]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg h.t))
  · exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Int.ofNat_le.mpr (star_bound b a ha)) (Int.natCast_nonneg _)))
      (mul_le_mul_of_nonneg_left wt (Int.natCast_nonneg _))
  · rw [← Nat.cast_sum]
    exact Int.ofNat_le.mpr (col_tens b l mat a)

set_option maxHeartbeats 800000 in
lemma base_bound (b : Frame) (x) (hx : x ∈ b.C) (r : Rates) :
    (∑ y ∈ b.C.erase x, b.val0 x r y) + (∑ a ∈ b.S x, baseLink (b.s x) r (b.d a)) ≤
      basePrice b.a b.k b.E b.m b.q (b.s x) (b.t x) r := by
  let lim := ∑ a ∈ b.S x, (b.d a : ℤ)
  have st : b.s x + b.t x = b.d x := (b.rows x hx).2.2.1
  obtain ⟨nc,ss,ts,os⟩ := elided b x hx
  have adjc : (∑ y ∈ b.C.erase x, if b.e x y then (1:ℕ) else 0) = b.t x := by
    rw [e_sum b x hx (fun _ => 1),sum_const,smul_eq_mul,mul_one]
  have pay : (∑ y ∈ b.C.erase x, if b.e x y then 0 else
        pinnedPay (b.s x) (b.over x y) (b.d y) (b.s y) : ℕ) ≥
      b.s x * 26 - b.s x * (b.fixed (b.s x)) := by
    simp only [Frame.e,decide_eq_true_eq]
    have h := pin_total b x hx
    omega
  have pp : (b.s x:ℤ)*26 - (b.s x:ℤ)*(b.fixed (b.s x)) ≤
      ∑ y ∈ b.C.erase x, ((if b.e x y then 0 else
        pinnedPay (b.s x) (b.over x y) (b.d y) (b.s y) : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, ← Nat.cast_mul (b.s x) ((b.fixed (b.s x)))]
    omega
  have gg : (∑ y ∈ b.C.erase x, ((if b.e x y then b.p y else 0 : ℕ) : ℤ)) ≤
      (b.g:ℤ) := by
    rw [← Nat.cast_sum, e_sum b x hx b.p]
    exact Int.ofNat_le.mpr (nbhd_gain b x hx)
  have ww : (∑ y ∈ b.C.erase x, ((if b.e x y then b.d y else 0 : ℕ) : ℤ)) ≤
      (b.m:ℤ) - tax b.a b.E b.q (b.d x) - lim := by
    dsimp only [lim]
    rw [← Nat.cast_sum, e_sum b x hx b.d, ← Nat.cast_sum]
    have h := b.wt x hx
    omega
  have aa : (∑ y ∈ b.C.erase x, ((if b.e x y then 1 else 0 : ℕ) : ℤ)) = (b.t x : ℤ) := by
    rw [← Nat.cast_sum, adjc]
  have eq : (∑ y ∈ b.C.erase x, b.val0 x r y) =
      ∑ y ∈ b.C.erase x, (r.n + r.s*b.s y + r.t*b.t y + r.o*b.over x y +
        r.a*((if b.e x y then 1 else 0 : ℕ) : ℤ) +
        (r.g:ℤ)*((if b.e x y then b.p y else 0 : ℕ) : ℤ) +
        (r.w:ℤ)*((if b.e x y then b.d y else 0 : ℕ) : ℤ) +
        (r.u:ℤ)*subtotal 1 (b.s x) (b.over x y) (b.d y) (b.s y) +
        (r.v:ℤ)*subtotal 2 (b.s x) (b.over x y) (b.d y) (b.s y) +
        (r.z:ℤ)*subtotal 3 (b.s x) (b.over x y) (b.d y) (b.s y) -
        (r.p:ℤ)*((if b.e x y then 0 else
          pinnedPay (b.s x) (b.over x y) (b.d y) (b.s y) : ℕ) : ℤ)) := by
    refine sum_congr rfl fun y hy => ?_
    have d : b.s y + b.t y = b.d y := (b.rows y (mem_erase.mp hy).2).2.2.1
    simp only [Frame.val0, baseFace, d, Frame.p]
  rw [eq, basePrice, st]
  simp only [baseLink, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, nc, ss, ts, os, aa]
  have u := mul_le_mul_of_nonneg_left (credit_bound b 1 (by decide) x hx) (Int.natCast_nonneg r.u)
  have v := mul_le_mul_of_nonneg_left (credit_bound b 2 (by decide) x hx) (Int.natCast_nonneg r.v)
  have z := mul_le_mul_of_nonneg_left (credit_bound b 3 (by decide) x hx) (Int.natCast_nonneg r.z)
  have g := mul_le_mul_of_nonneg_left gg (Int.natCast_nonneg r.g)
  have w := mul_le_mul_of_nonneg_left ww (Int.natCast_nonneg r.w)
  have p := mul_le_mul_of_nonneg_left pp (Int.natCast_nonneg r.p)
  dsimp only [lim] at w
  linarith only [g,w,u,v,z,p]

def extraFace (s t : ℕ) (r : Rates) (z w i : ℕ) (e : Bool) : ℤ :=
  let d := z+w
  (r.h:ℤ)*majority s i d z + (r.j:ℤ)*((i*gain d z i:ℕ):ℤ) -
    (r.f:ℤ)*(if e then 0 else majorityPay s i d z) +
    (r.l:ℤ)*(((z-i)*outsideGain s t d z e:ℕ):ℤ)

def extraLink (s : ℕ) (r : Rates) (c : ℕ) : ℤ :=
  ((r.l:ℤ) - 2*r.h - (r.j:ℤ)*s)*c

def extraPrice (a k m q s t : ℕ) (r : Rates) : ℤ :=
  let g : ℤ := (q-26:ℕ)
  let d : ℤ := (s+t:ℕ)
  let center : ℤ := (k * (2*s-a):ℕ)
  let fixed : ℤ := (k * min s (a-s):ℕ)
  (2*(r.h:ℤ) + (r.j:ℤ)*s)*(g-center-d) + 2*(r.f:ℤ)*(fixed-26) +
    (r.l:ℤ)*(((a-s:ℕ):ℤ)*(g-minor (s+t) s) + m - q)

abbrev Frame.val1 (b : Frame) (x) (r : Rates) (y) :=
  extraFace (b.s x) (b.t x) r (b.s y) (b.t y) (b.over x y) (b.e x y)

set_option maxHeartbeats 850000 in
lemma extra_bound (b : Frame) (x) (hx : x ∈ b.C) (r : Rates) :
    (∑ y ∈ b.C.erase x, b.val1 x r y) + (∑ a ∈ b.S x, extraLink (b.s x) r (b.d a)) ≤
      extraPrice b.a b.k b.m b.q (b.s x) (b.t x) r := by
  let D := ∑ a ∈ b.S x, (b.d a:ℤ)
  have st : b.s x + b.t x = b.d x := (b.rows x hx).2.2.1
  have H : (∑ y ∈ b.C.erase x, (majority (b.s x) (b.over x y) (b.d y) (b.s y):ℤ)) ≤
      2 * ((b.g:ℤ)+D-b.d x-b.center (b.s x)) := by
    have h := support_majority b x hx
    dsimp only [D]
    rw [← Nat.cast_sum,← Nat.cast_sum]
    omega
  have J : (∑ y ∈ b.C.erase x,
      ((b.over x y * gain (b.d y) (b.s y) (b.over x y):ℕ):ℤ)) ≤
      (b.s x:ℤ) * ((b.g:ℤ)+D-b.d x-b.center (b.s x)) := by
    have h := support_star b x hx
    dsimp only [D]
    rw [← Nat.cast_sum,← Nat.cast_sum,mul_sub,mul_sub,← Nat.cast_add,
      ← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul]
    omega
  have K : 2*26 - 2*(b.fixed (b.s x):ℤ) ≤
      ∑ y ∈ b.C.erase x, ((if b.e x y then 0 else
        majorityPay (b.s x) (b.over x y) (b.d y) (b.s y):ℕ):ℤ) := by
    have h := majority_pin b x hx
    simp only [Frame.e,decide_eq_true_eq,← Nat.cast_sum]
    omega
  have L : (∑ y ∈ b.C.erase x,
      (((b.s y-b.over x y) *
        outsideGain (b.s x) (b.t x) (b.d y) (b.s y) (b.e x y):ℕ):ℤ)) ≤
      ((b.a-b.s x:ℕ):ℤ)*((b.g:ℤ)-b.p x) + b.m - b.q - D := by
    have h := outside_row b x hx
    dsimp only [D,Frame.e]
    rw [← Nat.cast_sum,← Nat.cast_sum,mul_sub,← Nat.cast_mul,← Nat.cast_mul]
    omega
  have eq : (∑ y ∈ b.C.erase x, b.val1 x r y) =
      ∑ y ∈ b.C.erase x,
        ((r.h:ℤ)*majority (b.s x) (b.over x y) (b.d y) (b.s y) +
          (r.j:ℤ)*((b.over x y * gain (b.d y) (b.s y) (b.over x y):ℕ):ℤ) -
          (r.f:ℤ)*((if b.e x y then 0 else
            majorityPay (b.s x) (b.over x y) (b.d y) (b.s y):ℕ):ℤ) +
          (r.l:ℤ)*(((b.s y-b.over x y) *
            outsideGain (b.s x) (b.t x) (b.d y) (b.s y) (b.e x y):ℕ):ℤ)) := by
    refine sum_congr rfl fun y hy => ?_
    have d : b.s y + b.t y = b.d y := (b.rows y (mem_erase.mp hy).2).2.2.1
    simp only [Frame.val1, extraFace, d]
  rw [eq,extraPrice,st]
  simp only [extraLink,sum_sub_distrib,sum_add_distrib,← mul_sum]
  have h := mul_le_mul_of_nonneg_left H (Int.natCast_nonneg r.h)
  have j := mul_le_mul_of_nonneg_left J (Int.natCast_nonneg r.j)
  have k := mul_le_mul_of_nonneg_left K (Int.natCast_nonneg r.f)
  have l := mul_le_mul_of_nonneg_left L (Int.natCast_nonneg r.l)
  dsimp only [D] at h j l
  linarith only [h,j,k,l]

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

lemma sum_links (b : Frame) (F H : Fin 25 → Fin 25 → ℤ)
    (ok : ∀ x ∈ b.C, ∀ a ∈ b.S x, 0 ≤ F x a + H a x) :
    0 ≤ (∑ x ∈ b.C, ∑ a ∈ b.S x, F x a) + ∑ a ∈ b.A, ∑ x ∈ b.col a, H a x := by
  have eq : (∑ a ∈ b.A, ∑ x ∈ b.col a, H a x) = ∑ x ∈ b.C, ∑ a ∈ b.S x, H a x := by
    simp_rw [Frame.col,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (b.rows x hx).1]
  rw [eq,← sum_add_distrib]
  refine sum_nonneg fun x hx => ?_
  rw [← sum_add_distrib]
  exact sum_nonneg (ok x hx)

def outerFace (a s t : ℕ) (r : Rates) (z w i : ℕ) (e : Bool) : ℤ :=
  let n := a-s
  (r.l1:ℤ)*subtotal 1 n (z-i) (z+w) z + (r.l2:ℤ)*subtotal 2 n (z-i) (z+w) z +
  (r.l3:ℤ)*subtotal 3 n (z-i) (z+w) z +
  (r.y:ℤ)*(((z-i) * fullPay s t (z+w) z (z-i) e:ℕ):ℤ)

def outerLink (a s : ℕ) (r : Rates) (c : ℕ) : ℤ :=
  let n := a-s
  ((r.l1:ℤ)*coef 1 n + (r.l2:ℤ)*coef 2 n + (r.l3:ℤ)*coef 3 n + (r.y:ℤ)*n)*c

def outerCost (j n g : ℕ) (w : ℤ) := (aCount j n:ℤ)*g + (coef j n:ℤ)*w

def outerPrice (a m q s t : ℕ) (r : Rates) : ℤ :=
  let n := a-s
  let g := q-26
  let w := (m:ℤ)-q
  (r.l1:ℤ)*outerCost 1 n g w + (r.l2:ℤ)*outerCost 2 n g w +
  (r.l3:ℤ)*outerCost 3 n g w +
  (r.y:ℤ)*n*((g:ℤ)-minor (s+t) s-((2*n-a:ℕ):ℤ)+w)

lemma exterior_degrees (b : Frame) (x) (hx : x ∈ b.C) :
    (∑ p ∈ b.A \ b.S x, (b.d p:ℤ)) =
      (b.m:ℤ)-b.q-(∑ p ∈ b.S x, (b.d p:ℤ)) := by
  have h := b.defA
  rw [← sum_sdiff (b.rows x hx).1] at h
  simp only [← Nat.cast_sum]
  omega

lemma fee_out (b : Frame) (x) (hx : x ∈ b.C) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ 3) :
    let n := b.a-b.s x
    (∑ y ∈ b.C.erase x, (subtotal j n (b.s y-b.over x y) (b.d y) (b.s y):ℤ)) ≤
      outerCost j n b.g ((b.m:ℤ)-b.q) -
      (coef j n:ℤ)*(∑ p ∈ b.S x, (b.d p:ℤ)) := by
  have h := Int.ofNat_le.mpr (outside_bundle b j hj x hx)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,exterior_degrees b x hx] at h
  dsimp only [outerCost]
  linarith only [h]

lemma all_out (b : Frame) (x) (hx : x ∈ b.C) :
    let n := b.a-b.s x
    (∑ y ∈ b.C.erase x, (((b.s y-b.over x y) * fullPay (b.s x) (b.t x) (b.d y)
      (b.s y) (b.s y-b.over x y) (b.e x y):ℕ):ℤ)) ≤
      (n:ℤ)*((b.g:ℤ)-b.p x-((2*n-b.a:ℕ):ℤ)+(b.m:ℤ)-b.q -
        (∑ p ∈ b.S x, (b.d p:ℤ))) := by
  have h := Int.ofNat_le.mpr (full_outer b x hx)
  simp only [Frame.center, b.side.2.2.1, one_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,
    exterior_degrees b x hx] at h
  simp only [Nat.cast_mul]
  linarith only [h]

abbrev Frame.val2 (b : Frame) (x) (r : Rates) (y) :=
  outerFace b.a (b.s x) (b.t x) r (b.s y) (b.t y) (b.over x y) (b.e x y)

set_option maxHeartbeats 650000 in
lemma outer_bound (b : Frame) (x) (hx : x ∈ b.C) (r : Rates) :
    (∑ y ∈ b.C.erase x, b.val2 x r y) +
      (∑ a ∈ b.S x, outerLink b.a (b.s x) r (b.d a)) ≤
      outerPrice b.a b.m b.q (b.s x) (b.t x) r := by
  have eq : (∑ y ∈ b.C.erase x, b.val2 x r y) =
      ∑ y ∈ b.C.erase x,
        ((r.l1:ℤ)*subtotal 1 (b.a-b.s x) (b.s y-b.over x y) (b.d y) (b.s y) +
         (r.l2:ℤ)*subtotal 2 (b.a-b.s x) (b.s y-b.over x y) (b.d y) (b.s y) +
         (r.l3:ℤ)*subtotal 3 (b.a-b.s x) (b.s y-b.over x y) (b.d y) (b.s y) +
         (r.y:ℤ)*(((b.s y-b.over x y) * fullPay (b.s x) (b.t x) (b.d y)
             (b.s y) (b.s y-b.over x y) (b.e x y):ℕ):ℤ)) := by
    refine sum_congr rfl fun y hy => ?_
    have d : b.s y+b.t y = b.d y := (b.rows y (mem_erase.mp hy).2).2.2.1
    simp only [Frame.val2,outerFace,d]
  have st : b.s x+b.t x = b.d x := (b.rows x hx).2.2.1
  have p := mul_le_mul_of_nonneg_left (fee_out b x hx 1 (by decide)) (Int.natCast_nonneg r.l1)
  have q := mul_le_mul_of_nonneg_left (fee_out b x hx 2 (by decide)) (Int.natCast_nonneg r.l2)
  have z := mul_le_mul_of_nonneg_left (fee_out b x hx 3 (by decide)) (Int.natCast_nonneg r.l3)
  have y := mul_le_mul_of_nonneg_left (all_out b x hx) (Int.natCast_nonneg r.y)
  rw [eq]
  simp only [outerLink,outerPrice,st,sum_add_distrib,← mul_sum,Frame.g,Frame.p] at p q z y ⊢
  linarith only [p,q,z,y]

def signed (l : Info) (h n : ℤ) : Bool :=
  (l.exactH || decide (0 ≤ h)) && (l.exactN || decide (0 ≤ n))

def valid (l : Info) (p : ℕ) (r : Rates) : Bool :=
  signed l r.high r.rich &&
    decide (r.fee = 0 ∨ l.G-p = 2 ∨ l.G-p = 3 ∨ l.G-p = 4)

lemma rare (b : Frame) (G : ℕ) (low : b.g ≤ G) (high : G ≤ 7) : b.N G ≤ 2 := by
  let L : ℕ := if G ≤ 5 then 5 else 7
  have lg : b.g ≤ L := by unfold L; split <;> omega
  have eq (x) : rich G (b.p x) = countHits 2 (b.p x) L := by
    unfold rich countHits L
    split_ifs <;> omega
  unfold Frame.N
  simp_rw [eq]
  refine high_rows b _ (Subset.refl _) b.p L 2 (by decide) fun T ht => ?_
  exact (low_budget b T ht).trans (Nat.add_le_add_right lg _)

lemma scaled (a b : ℕ) (d : Bool) (x : ℤ) (le : a ≤ b) (eq : d → a = b)
    (ok : d || decide (0 ≤ x)) : x * (a:ℤ) ≤ x * (b:ℤ) := by
  rcases Bool.or_eq_true_iff.mp ok with h|h
  · rw [eq h]
  · exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr le) (of_decide_eq_true h)

lemma scale_both (b : Frame) (l : Info) (m : Matches b l) (h n : ℤ)
    (ok : signed l h n) :
    h*l.h ≤ h*(b.H:ℤ) ∧ n*l.n ≤ n*(b.N l.G:ℤ) := by
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨scaled _ _ _ _ m.h m.he p,scaled _ _ _ _ m.n m.ne q⟩

lemma withheld (U : Points) (x) (hx : x ∈ U) (f : Fin 25 → ℕ) (d : ℤ) (h : ℕ)
    (cap : d*h ≤ d*((∑ y ∈ U, f y : ℕ):ℤ)) :
    d*h - d*(f x:ℤ) ≤ d * ∑ y ∈ U.erase x, (f y:ℤ) := by
  rw [← sum_erase_add _ _ hx,Nat.cast_add,mul_add] at cap
  rw [← Nat.cast_sum]
  omega

lemma residual_fee (b : Frame) (l : Info) (m : Matches b l) (x) (hx : x ∈ b.C)
    (r : Rates) (ok : valid l (b.p x) r) :
    (r.fee:ℤ) * (∑ y ∈ b.C.erase x,
      (leftover (l.G-b.p x) (kept (b.p x) (b.p y) (b.e x y)):ℤ)) ≤
      (r.fee:ℤ)*residualBound (l.G-b.p x) := by
  rcases of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2 with zero|small
  · simp only [zero,Nat.cast_zero,zero_mul,le_refl]
  · rw [← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr
      (residual_bound b l.G m.gg x hx small)) (Int.natCast_nonneg r.fee)

def constraintFace (l : Info) (p : ℕ) (r : Rates) (z d i : ℕ) (e : Bool) : ℤ :=
  let f := minor d z
  (r.ig:ℤ)*((i*f:ℕ):ℤ) + (r.og:ℤ)*(((z-i)*f:ℕ):ℤ) +
  (r.q2:ℤ)*condHit l.G 2 p f e + (r.q3:ℤ)*condHit l.G 3 p f e +
  (r.q4:ℤ)*condHit l.G 4 p f e - r.high*ten d - r.rich*rich l.G f +
  (r.fee:ℤ)*leftover (l.G-p) (kept p f e)

def constraintPrice (l : Info) (a q s d : ℕ) (r : Rates) : ℤ :=
  let g := q-26
  let p := minor d s
  (r.ig:ℤ)*s*((g:ℤ)-p) + (r.og:ℤ)*(a-s:ℕ)*g +
  2*(r.q2:ℤ)+5*(r.q3:ℤ)+8*(r.q4:ℤ) +
  r.high*((ten d:ℤ)-l.h) + r.rich*((rich l.G p:ℤ)-l.n) +
  (r.fee:ℤ)*residualBound (l.G-p)

lemma paid (U : Points) (f : Fin 25 → ℕ) (z : ℕ) (v : ℤ)
    (bound : (∑ x ∈ U, (f x:ℤ)) ≤ v) :
    (z:ℤ)*(∑ x ∈ U, (f x:ℤ)) ≤ (z:ℤ)*v :=
  mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg z)

lemma conditional_fee (b : Frame) (l : Info) (m : Matches b l) (x) (hx : x ∈ b.C)
    (k : ℕ) (hk : k = 2 ∨ k = 3 ∨ k = 4) (v : ℕ) :
    (v:ℤ) * (∑ y ∈ b.C.erase x, (condHit l.G k (b.p x) (b.p y) (b.e x y):ℤ)) ≤
      (v:ℤ)*(ramsey k:ℤ) := by
  apply paid
  rw [← Nat.cast_sum]
  exact Int.ofNat_le.mpr (conditional b l.G m.gg x hx k hk)

abbrev Frame.val3 (b : Frame) (l : Info) (x) (r : Rates) (y) :=
  constraintFace l (b.p x) r (b.s y) (b.d y) (b.over x y) (b.e x y)

set_option maxHeartbeats 600000 in
lemma constraint_bound (b : Frame) (l : Info) (m : Matches b l) (x) (hx : x ∈ b.C)
    (r : Rates) (ok : valid l (b.p x) r) :
    (∑ y ∈ b.C.erase x, b.val3 l x r y) ≤
      constraintPrice l b.a b.q (b.s x) (b.d x) r := by
  have I := paid (b.C.erase x) (fun y => b.over x y*b.p y) r.ig
    ((b.s x:ℤ)*((b.g:ℤ)-b.p x)) (by
      have h := gin b x hx
      rw [← Nat.cast_sum,mul_sub,← Nat.cast_mul,← Nat.cast_mul]
      omega)
  have J := paid (b.C.erase x) (fun y => (b.s y-b.over x y)*b.p y) r.og
    (((b.a-b.s x:ℕ):ℤ)*b.g) (by
      rw [← Nat.cast_sum,← Nat.cast_mul]
      exact Int.ofNat_le.mpr (gout b x hx))
  have p := conditional_fee b l m x hx 2 (by decide) r.q2
  have q := conditional_fee b l m x hx 3 (by decide) r.q3
  have w := conditional_fee b l m x hx 4 (by decide) r.q4
  have z := residual_fee b l m x hx r ok
  obtain ⟨hl,nl⟩ := scale_both b l m _ _ (Bool.and_eq_true_iff.mp ok).1
  have h := withheld b.C x hx (fun y => ten (b.d y)) r.high l.h hl
  have n := withheld b.C x hx (fun y => rich l.G (b.p y)) r.rich l.n nl
  simp only [ramsey,show ¬(3:ℕ)=2 from by decide,show ¬(4:ℕ)=3 from by decide,
    show ¬(4:ℕ)=2 from by decide,if_true,if_false,Nat.cast_ofNat] at p q w
  simp only [Frame.val3,constraintFace,constraintPrice,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,Frame.p,Frame.g] at I J p q w z n ⊢
  linarith only [I,J,p,q,w,z,h,n]

def face (l : Info) (a s t : ℕ) (r : Rates) (z w i : ℕ) (e : Bool) :=
  baseFace s r z w i e + extraFace s t r z w i e + outerFace a s t r z w i e +
    constraintFace l (minor (s+t) s) r z (z+w) i e

def rowLink (a s : ℕ) (r : Rates) (c : ℕ) :=
  baseLink s r c + extraLink s r c + outerLink a s r c

def price (l : Info) (a k E m q s t : ℕ) (r : Rates) :=
  basePrice a k E m q s t r + extraPrice a k m q s t r +
    outerPrice a m q s t r + constraintPrice l a q s (s+t) r

abbrev Frame.val (b : Frame) (l : Info) (x) (r : Rates) (y) :=
  face l b.a (b.s x) (b.t x) r (b.s y) (b.t y) (b.over x y) (b.e x y)

lemma row_bound (b : Frame) (l : Info) (m : Matches b l) (x) (hx : x ∈ b.C)
    (r : Rates) (ok : valid l (b.p x) r) :
    (∑ y ∈ b.C.erase x, b.val l x r y) + (∑ a ∈ b.S x, rowLink b.a (b.s x) r (b.d a)) ≤
      price l b.a b.k b.E b.m b.q (b.s x) (b.t x) r := by
  have eq : (∑ y ∈ b.C.erase x, b.val l x r y) = ∑ y ∈ b.C.erase x,
      (b.val0 x r y + b.val1 x r y + b.val2 x r y + b.val3 l x r y) := by
    refine sum_congr rfl fun y hy => ?_
    have d : b.s y+b.t y = b.d y := (b.rows y (mem_erase.mp hy).2).2.2.1
    have e : b.s x+b.t x = b.d x := (b.rows x hx).2.2.1
    simp only [Frame.val,face,d,e,Frame.val3,Frame.p,Frame.val0,Frame.val1,Frame.val2]
  rw [eq]
  simp only [rowLink,sum_add_distrib,price]
  rw [add_right_comm,add_add_add_comm,add_add_add_comm
    (∑ y ∈ b.C.erase x, b.val0 x r y)]
  refine add_le_add (add_le_add (add_le_add (base_bound b x hx r) (extra_bound b x hx r))
    (outer_bound b x hx r)) ?_
  rw [show b.s x+b.t x = b.d x from (b.rows x hx).2.2.1]
  exact constraint_bound b l m x hx r ok

def ceilingValue (l : Info) (a k m q : ℕ) (u : Plane) : ℤ :=
  (25-(a:ℤ)-k)*u.r + (a:ℤ)*u.b + ((m:ℤ)-q-(k:ℤ)*a)*(u.s+u.d) + 2*q*u.t - u.high*l.h - u.rich*l.n

lemma combine (b : Frame) (l : Info) (mat : Matches b l) (R : Fin 25 → Rates) (H : Fin 25 → Column) (u : Plane)
    (ok : ∀ x ∈ b.C, valid l (b.p x) (R x)) (vu : signed l u.high u.rich)
    (pair : ∀ x ∈ b.C, ∀ y ∈ b.C, x ≠ y →
      0 ≤ b.val l x (R x) y + b.val l y (R y) x)
    (link : ∀ x ∈ b.C, ∀ a ∈ b.S x,
      0 ≤ rowLink b.a (b.s x) (R x) (b.d a) + colLink (H a) (b.s x) (b.t x))
    (rows : ∀ x ∈ b.C, price l b.a b.k b.E b.m b.q (b.s x) (b.t x) (R x) ≤
      u.r + u.s*b.s x + u.t*b.t x - u.high*ten (b.d x) - u.rich*rich l.G (b.p x))
    (cols : ∀ a ∈ b.A, colPrice l b.a b.k b.E b.m b.q (b.d a) (H a) ≤ u.b + u.d*((b.d a:ℤ)-b.k))
    (neg : ceilingValue l b.a b.k b.m b.q u < 0) : False := by
  have p := sum_pairs b.C (fun x y => b.val l x (R x) y) pair
  have lk := sum_links b (fun x a => rowLink b.a (b.s x) (R x) (b.d a))
    (fun a x => colLink (H a) (b.s x) (b.t x)) link
  have r := sum_le_sum (s := b.C) fun x hx =>
    (row_bound b l mat x hx (R x) (ok x hx)).trans (rows x hx)
  have c := sum_le_sum (s := b.A) fun a ha =>
    (column_bound b l mat a ha (H a)).trans (cols a ha)
  have h : 0 ≤ (∑ x ∈ b.C, (u.r + u.s*b.s x + u.t*b.t x - u.high*ten (b.d x) - u.rich*rich l.G (b.p x))) +
      ∑ a ∈ b.A, (u.b + u.d*((b.d a:ℤ)-b.k)) := by
    refine le_trans ?_ (add_le_add r c)
    rw [sum_add_distrib, add_assoc]
    exact add_nonneg p lk
  obtain ⟨totS,totT⟩ := row_totals b
  have totA := b.defA
  have ss : ∑ x ∈ b.C, (b.s x:ℤ) = (b.m:ℤ)-b.q-(b.k:ℤ)*b.a := by
    rw [← Nat.cast_sum,← Nat.cast_mul]
    omega
  have ts : ∑ x ∈ b.C, (b.t x:ℤ) = 2*(b.q:ℤ) := by rw [← Nat.cast_sum]; omega
  have aa : ∑ a ∈ b.A, (b.d a:ℤ) = (b.m:ℤ)-b.q := by rw [← Nat.cast_sum]; omega
  have nc : (b.C.card:ℤ) = 25-(b.a:ℤ)-b.k := by have := b.nc; omega
  obtain ⟨hl,nl⟩ := scale_both b l mat _ _ vu
  simp only [Frame.H,Frame.N, Nat.cast_sum] at hl nl
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
    nc, b.na, ss, ts, aa] at h
  unfold ceilingValue at neg
  linarith only [h,hl,nl,neg]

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

lemma has_ten (b : Frame) (x) (hx : x ∈ b.C) (eq : b.d x = 10) : 1 ≤ b.H := by
  unfold Frame.H
  rw [← sum_erase_add _ _ hx,eq,show ten 10 = 1 by rfl]
  omega

lemma no_ten (b : Frame) (eq : b.H = 0) (x) (hx : x ∈ b.C) : b.d x ≤ 9 := by
  by_contra! h
  have := b.limit x
  have := has_ten b x hx (by omega)
  omega

def upper (l : Info) := if l.exactH ∧ l.h = 0 then 9 else 10

def legal (l : Info) (a E : ℕ) : List (ℕ × ℕ) :=
  ((List.range 11).flatMap fun s => (List.range 12).map fun t => (s,t)).filter
    (fun p => decide (1 ≤ p.1 ∧ p.1 ≤ a ∧ p.2+a ≤ E ∧ 3 ≤ p.1+p.2 ∧ p.1+p.2 ≤ upper l ∧
      (p.2 = 0 ↔ p.1 = a) ∧ minor (p.1+p.2) p.1 ≤ l.G))

lemma row_legal (b : Frame) (l : Info) (m : Matches b l) (x) (hx : x ∈ b.C) :
    (b.s x,b.t x) ∈ legal l b.a b.E := by
  have side := b.side
  have ad : b.d x ≤ upper l := by
    unfold upper
    split
    next h => exact no_ten b ((m.he h.1).symm.trans h.2) x hx
    next => exact b.limit x
  have ld := b.positive x
  have ht : b.t x + b.a ≤ 18 := (b.inner x hx).2
  obtain ⟨sub,_,st,pos,empty⟩ := b.rows x hx
  have ss : b.s x ≤ b.a := (card_le_card sub).trans_eq b.na
  have d : b.s x+b.t x = b.d x := st
  refine List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩
  · exact List.mem_flatMap.mpr ⟨b.s x,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨b.t x,List.mem_range.mpr (by omega),rfl⟩⟩
  · have eq : b.t x = 0 ↔ b.s x = b.a := by rw [full_row b x hx]; omega
    exact ⟨pos,ss,ht.trans side.2.2.2.1,ld.trans_eq d.symm,d.trans_le ad,eq,
      by rw [show (b.s x,b.t x).1 + (b.s x,b.t x).2 = b.d x from d]
         exact (p_bound b x hx).trans m.gg⟩

lemma col_seven (b : Frame) (a : b.a = 10) (e : b.E = 18) (h : b.H = 0)
    (q : 32 ≤ b.q) (v) (hv : v ∈ b.A) : b.d v ≤ 7 := by
  have id : (b.col v).card + b.k = b.d v := (b.cols v hv).1
  have high := (b.cols v hv).2.1
  have k := b.side.2.2.1
  have n := b.nc
  by_contra! bad
  have d : b.d v = 8 := by omega
  have w : (∑ x ∈ b.col v, b.d x) + b.a + tax b.a b.E b.q (b.d v) ≤ b.m :=
    (b.cols v hv).2.2
  rw [a,e,d,show tax 10 18 b.q 8 = 32 from rfl] at w
  have rest : (∑ x ∈ b.C \ b.col v, b.d x) ≤ ∑ _x ∈ b.C \ b.col v, 9 :=
    sum_le_sum fun x hx => no_ten b h x (mem_sdiff.mp hx).1
  have sub : b.col v ⊆ b.C := filter_subset _ _
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub] at rest
  have f := b.defC
  rw [← sum_sdiff sub,k,one_mul] at f
  omega

def maxCol (l : Info) (a E lo : ℕ) :=
  if a = 10 ∧ E = 18 ∧ l.exactH ∧ l.h = 0 ∧ 32 ≤ lo then 7 else min 10 (E-a)

lemma col_legal (b : Frame) (l : Info) (m : Matches b l) (lo : ℕ) (bot : lo ≤ b.q)
    (v) (hv : v ∈ b.A) : b.d v < 3 + (maxCol l b.a b.E lo - 2) := by
  have high := (b.cols v hv).2.1
  have ad := b.limit v
  have low := b.positive v
  unfold maxCol
  split
  next h =>
    obtain ⟨a,e,z,d,q⟩ := h
    have := col_seven b a e ((m.he z).symm.trans d) (q.trans bot) v hv
    omega
  next => omega

lemma rem_degree (b : Frame) (T U V : Points) (ut : U ⊆ T) (vt : V ⊆ T)
    (dis : Disjoint U V) (m : ℕ) (upper : ∀ a ∈ T, b.d a ≤ m) :
    (∑ a ∈ T, b.d a) + (U.card + V.card)*m ≤
      (∑ a ∈ U, b.d a) + (∑ a ∈ V, b.d a) + T.card*m := by
  have sub := union_subset ut vt
  have r : (∑ a ∈ T \ (U ∪ V), b.d a) ≤ ∑ _x ∈ T \ (U ∪ V), m :=
    sum_le_sum fun x hx => upper x (mem_sdiff.mp hx).1
  have eq := card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint dis] at eq
  have f := congrArg (fun n => n*m) eq
  rw [add_mul] at f
  rw [sum_const,smul_eq_mul] at r
  rw [← sum_sdiff sub,sum_union dis]
  omega

lemma spread (b : Frame) (a : b.a = 10) (e : b.E = 18) (h : b.H = 0)
    (q : 32 ≤ b.q) (x y) (hx : x ∈ b.C) (hy : y ∈ b.C) (adj : y ∈ b.D x)
    (dx : b.d x = 9) (dy : b.d y = 9) : 9 ≤ b.s x + b.s y := by
  obtain ⟨_,ss,dd⟩ := b.edge x hx y adj
  have sx := b.rows x hx
  have sy := b.rows y hy
  have left := rem_degree b b.A _ _ sx.1 sy.1 ss 7 (col_seven b a e h q)
  have right := rem_degree b b.C _ _ sx.2.1 sy.2.1 dd 9 (no_ten b h)
  have u := b.wt x hx
  have v := b.wt y hy
  have k := b.side.2.2.1
  have n := b.nc
  have l := b.defA
  have g := b.defC
  rw [k,a] at g
  rw [b.na] at left
  rw [a,e,dx,show tax 10 18 b.q 9 = 31 by rfl] at u
  rw [a,e,dy,show tax 10 18 b.q 9 = 31 by rfl] at v
  dsimp only [Frame.s]
  omega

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

def both (l : Info) (a : ℕ) (x y : Entry) (i : ℕ) (e : Bool) :=
  face l a x.s x.t x.r y.s y.t i e + face l a y.s y.t y.r x.s x.t i e

abbrev Entry.profit (x : Entry) := minor (x.s+x.t) x.s

def keepEdge (l : Info) (a E : ℕ) (x y : Entry) : Bool :=
  if a = 10 ∧ E = 18 ∧ l.exactH ∧ l.h = 0 ∧ 6 ≤ l.G ∧ x.s+x.t = 9 ∧ y.s+y.t = 9 then
    decide (9 ≤ x.s+y.s)
  else true

def comparePair (l : Info) (a E : ℕ) (x y : Entry) : Bool :=
  let lo := x.s + y.s - a
  let hi := min x.s y.s
  (if x.profit+y.profit ≤ l.G then through lo (fun i => decide (0 ≤ both l a x y i false)) (hi+1-lo) else true) &&
  (if x.s+y.s ≤ a ∧ x.s+x.t+(y.s+y.t) ≤ E ∧ 0 < x.t ∧ 0 < y.t ∧ keepEdge l a E x y ∧ x.profit+y.profit ≤ l.G+2 then
    decide (0 ≤ both l a x y 0 true) else true)

def allPairs (l : Info) (a E : ℕ) : List Entry → Bool
  | [] => true
  | x :: xs => comparePair l a E x x && xs.all (comparePair l a E x) && allPairs l a E xs

lemma found_pair (l : Info) (a E : ℕ) (xs : List Entry) (ok : allPairs l a E xs = true) (x y : Entry)
    (hx : x ∈ xs) (hy : y ∈ xs) : comparePair l a E x y = true ∨ comparePair l a E y x = true := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [allPairs,Bool.and_eq_true,List.all_eq_true] at ok
    rcases List.mem_cons.mp hx with rfl | tx <;> rcases List.mem_cons.mp hy with rfl | ty
    · exact Or.inl ok.1.1
    · exact Or.inl (ok.1.2 y ty)
    · exact Or.inr (ok.1.2 x tx)
    · exact ih ok.2 tx ty

lemma read_pair (l : Info) (a E : ℕ) (x y : Entry) (i : ℕ) (e : Bool)
    (small : i ≤ x.s) (small' : i ≤ y.s) (large : x.s+y.s ≤ a+i)
    (adj : e = true → i = 0 ∧ x.s+x.t+(y.s+y.t) ≤ E ∧ 0 < x.t ∧ 0 < y.t ∧ keepEdge l a E x y)
    (amount : x.profit+y.profit ≤ l.G + if e then 2 else 0)
    (ok : comparePair l a E x y = true) : 0 ≤ both l a x y i e := by
  simp only [comparePair,Bool.and_eq_true] at ok
  cases e with
  | false =>
    have h := ok.1
    rw [if_pos (show x.profit+y.profit ≤ l.G from amount)] at h
    exact of_decide_eq_true (through_get _ _ _ i (by omega) (by omega) h)
  | true =>
    obtain ⟨rfl,deg⟩ := adj rfl
    have h := ok.2
    rw [if_pos (show x.s+y.s ≤ a ∧ x.s+x.t+(y.s+y.t) ≤ E ∧ 0 < x.t ∧ 0 < y.t ∧ keepEdge l a E x y ∧ x.profit+y.profit ≤ l.G+2 from ⟨by omega,deg.1,deg.2.1,deg.2.2.1,deg.2.2.2,amount⟩)] at h
    exact of_decide_eq_true h

lemma pair_valid (b : Frame) (l : Info) (mat : Matches b l) (xs : List Entry) (ok : allPairs l b.a b.E xs = true)
    (R : Fin 25 → Rates) (entries : ∀ x ∈ b.C, (⟨b.s x,b.t x,R x⟩ : Entry) ∈ xs)
    (x) (hx : x ∈ b.C) (y) (hy : y ∈ b.C) (ne : x ≠ y) :
    0 ≤ b.val l x (R x) y + b.val l y (R y) x := by
  have orient (z) (hz : z ∈ b.C) (w) (hw : w ∈ b.C) (nw : z ≠ w)
      (test : comparePair l b.a b.E ⟨b.s z,b.t z,R z⟩ ⟨b.s w,b.t w,R w⟩ = true)
      (sub : b.S w ⊆ b.A) :
      0 ≤ both l b.a ⟨b.s z,b.t z,R z⟩ ⟨b.s w,b.t w,R w⟩ (b.over z w) (b.e z w) := by
    refine read_pair l b.a b.E _ _ _ _ (card_le_card inter_subset_right)
      (card_le_card inter_subset_left) ?_ ?_ ?_ test
    · have h := card_le_card (union_subset sub (b.rows z hz).1)
      rw [b.na] at h
      have u := card_union_add_card_inter (b.S w) (b.S z)
      dsimp only [Frame.s, Frame.over, Frame.i]
      omega
    · intro adj
      have e : w ∈ b.D z := of_decide_eq_true adj
      have dis := (b.edge z hz w e).2.1.symm
      have deg := b.pair z hz w e
      refine ⟨card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp dis),
        by dsimp only [Frame.s,Frame.t]; rw [(b.rows z hz).2.2.1,(b.rows w hw).2.2.1]; exact deg,
        card_pos.mpr ⟨w,e⟩,card_pos.mpr ⟨z,(b.edge z hz w e).1⟩,?_⟩
      simp only [keepEdge]
      split
      next h =>
        obtain ⟨a,E,k,t,q,u,v⟩ := h
        have dx : b.s z+b.t z = b.d z := (b.rows z hz).2.2.1
        have dy : b.s w+b.t w = b.d w := (b.rows w hw).2.2.1
        exact decide_eq_true (spread b a E ((mat.he k).symm.trans t) (mat.floor q)
          z w hz hw e (dx.symm.trans u) (dy.symm.trans v))
      next => rfl
    · dsimp only [Entry.profit,Frame.s,Frame.t]
      rw [(b.rows z hz).2.2.1,(b.rows w hw).2.2.1]
      simp only [Frame.e,decide_eq_true_eq]
      exact (pair_gain b z w hz hw nw).trans (Nat.add_le_add_right mat.gg _)
  have inter : b.over y x = b.over x y := congrArg Finset.card (inter_comm _ _)
  have sym : b.e y x = b.e x y := by
    simp only [Frame.e,decide_eq_decide]
    exact ⟨fun h => (b.edge y hy x h).1,fun h => (b.edge x hx y h).1⟩
  unfold Frame.val
  rcases found_pair l b.a b.E xs ok _ _ (entries x hx) (entries y hy) with t | t
  · rw [inter,sym]
    exact orient x hx y hy ne t (b.rows y hy).1
  · rw [← inter,← sym,add_comm]
    exact orient y hy x hx ne.symm t (b.rows x hx).1

structure Ticket where
  m : ℕ
  q : ℕ
  u : Plane

def links (l : Info) (a E lo : ℕ) (xs : List Entry) (h : ℕ → Column) : Bool :=
  xs.all fun x => through 3 (fun c =>
    if x.t+c+a ≤ 25 ∧ x.s+x.t+c ≤ E then
      decide (0 ≤ rowLink a x.s x.r c + colLink (h c) x.s x.t)
    else true) (maxCol l a E lo - 2)

def priced (l : Info) (a E lo : ℕ) (xs : List Entry) (h : ℕ → Column) (item : Ticket) : Bool :=
  let m := item.m
  let q := item.q
  let u := item.u
  signed l u.high u.rich && decide (ceilingValue l a 1 m q u < 0) &&
  through 3 (fun c => decide (colPrice l a 1 E m q c (h c) ≤ u.b + u.d*((c:ℤ)-1)))
    (maxCol l a E lo - 2) &&
  xs.all fun x =>
    if x.profit ≤ q-26 then
      decide (price l a 1 E m q x.s x.t x.r ≤ u.r + u.s*x.s + u.t*x.t -
        u.high*ten (x.s+x.t) - u.rich*rich l.G x.profit)
    else true

def keys (xs : List Entry) := xs.map fun x => (x.s,x.t)
def domain (ks : List Ticket) := ks.map fun k => (k.m,k.q)

lemma represented (b : Frame) (l : Info) (m : Matches b l) (xs : List Entry)
    (covers : keys xs = legal l b.a b.E) :
    ∃ R : Fin 25 → Rates, ∀ x ∈ b.C, (⟨b.s x,b.t x,R x⟩ : Entry) ∈ xs := by
  have one (x : Fin 25) : ∃ r : Rates, x ∈ b.C → (⟨b.s x,b.t x,r⟩ : Entry) ∈ xs := by
    by_cases hx : x ∈ b.C
    · have h := row_legal b l m x hx
      rw [← covers] at h
      obtain ⟨⟨s,t,r⟩,mem,e⟩ := List.mem_map.mp h
      have eq : (s,t) = (b.s x,b.t x) := e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨r,fun _ => mem⟩
    · exact ⟨⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,fun h => False.elim (hx h)⟩
  exact ⟨fun x => Classical.choose (one x), fun x => Classical.choose_spec (one x)⟩

def rectangle (lo hi u v : ℕ) : List (ℕ × ℕ) :=
  (List.range (v+1-u)).flatMap fun i => (List.range (hi+1-lo)).map fun j => (u+i,lo+j)

abbrev verifies (l : Info) (a E lo hi u v : ℕ) (xs : List Entry) (h : ℕ → Column)
    (ks : List Ticket) :=
  keys xs = legal l a E ∧ domain ks = rectangle lo hi u v ∧
  (xs.all fun x => valid l x.profit x.r) = true ∧
  allPairs l a E xs = true ∧ links l a E lo xs h = true ∧ ks.all (priced l a E lo xs h) = true

lemma exclusion (b : Frame) (l : Info) (a E lo hi u v : ℕ) (xs : List Entry) (h : ℕ → Column)
    (ks : List Ticket) (checked : verifies l a E lo hi u v xs h ks)
    (mat : Matches b l) (ha : b.a = a) (he : b.E = E) (bot : lo ≤ b.q) (top : b.q ≤ hi)
    (low : u ≤ b.m) (high : b.m ≤ v) : False := by
  subst a E
  obtain ⟨covers,rect,signs,pairs,linked,cap⟩ := checked
  obtain ⟨R,mem⟩ := represented b l mat xs covers
  have holds : (b.m,b.q) ∈ domain ks := by
    rw [rect]
    exact List.mem_flatMap.mpr ⟨b.m-u,List.mem_range.mpr (by omega),List.mem_map.mpr
      ⟨b.q-lo,List.mem_range.mpr (by omega),Prod.ext (Nat.add_sub_of_le low) (Nat.add_sub_of_le bot)⟩⟩
  obtain ⟨⟨m,q,z⟩,kin,e⟩ := List.mem_map.mp holds
  have eq : (m,q) = (b.m,b.q) := e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have good := List.all_eq_true.mp cap _ kin
  simp only [priced, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at good
  have one := b.side.2.2.1
  refine combine b l mat R (fun a => h (b.d a)) z ?_ good.1.1.1
    (pair_valid b l mat xs pairs R mem) ?_ ?_ ?_ ?_
  · intro x hx
    have d : b.s x+b.t x = b.d x := (b.rows x hx).2.2.1
    have h := List.all_eq_true.mp signs _ (mem x hx)
    simp only [Entry.profit,d] at h
    exact h
  · intro x hx a ha
    have low := b.positive a
    have high := col_legal b l mat lo bot a ((b.rows x hx).1 ha)
    have ok := List.all_eq_true.mp linked _ (mem x hx)
    have z := through_get _ _ _ (b.d a) low high ok
    have d : b.s x+b.t x = b.d x := (b.rows x hx).2.2.1
    have eligible : b.t x + b.d a + b.a ≤ 25 ∧ b.s x+b.t x+b.d a ≤ b.E :=
      ⟨t_link b x hx a ha, by rw [d]; exact b.link x hx a ha⟩
    rw [if_pos eligible] at z
    exact of_decide_eq_true z
  · intro x hx
    have z := good.2 _ (mem x hx)
    have d : b.s x+b.t x = b.d x := (b.rows x hx).2.2.1
    simp only [Entry.profit,d,if_pos (show minor (b.d x) (b.s x) ≤ b.q - 26 from
      p_bound b x hx)] at z
    rw [one]
    exact of_decide_eq_true z
  · intro a ha
    have high := col_legal b l mat lo bot a ha
    rw [one]
    exact of_decide_eq_true (through_get _ _ _ (b.d a) (b.positive a) high good.1.2)
  · rw [one]
    exact good.1.1.2

/- Bound the memory used in reducing the integer tests by splitting the list
   of rows. The tail of each block is compared with all remaining rows. -/
def startPairs (l : Info) (a E : ℕ) : ℕ → List Entry → Bool
  | 0, _ => true
  | _+1, [] => true
  | n+1, x::xs => comparePair l a E x x && xs.all (comparePair l a E x) && startPairs l a E n xs

lemma combine_pairs (l : Info) (a E : ℕ) (xs : List Entry) (n : ℕ)
    (test : startPairs l a E n xs = true) (rest : allPairs l a E (xs.drop n) = true) :
    allPairs l a E xs = true := by
  induction n generalizing xs with
  | zero => exact rest
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [startPairs, Bool.and_eq_true] at test
      rw [allPairs, Bool.and_eq_true]
      exact ⟨by rw [Bool.and_eq_true]; exact test.1, ih xs test.2 rest⟩

lemma combine_prices (xs : List Ticket) (f : Ticket → Bool) (n : ℕ)
    (test : (xs.take n).all f = true) (rest : (xs.drop n).all f = true) :
    xs.all f = true := by
  rw [← List.take_append_drop n xs,List.all_append,test,rest]
  rfl

def info0 : Info := ⟨3,0,0,false,false⟩

def rows0 : List Entry :=
  [
    ⟨1,2,⟨17433,13192,151,(-4928),289,16726,0,0,1648,0,0,0,0,0,0,0,0,0,0,0,3069,0,0,0,0,0,0,1508⟩⟩,
    ⟨1,3,⟨5967,10748,1458,(-5683),(-1747),12836,0,0,2410,0,0,0,0,0,0,0,0,0,0,0,1435,0,5124,0,0,0,0,0⟩⟩,
    ⟨1,4,⟨(-32452),11787,3893,(-7774),(-7326),5145,3830,0,3720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨54315,20897,(-3994),(-2868),6035,24338,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨(-12330),3753,230,(-1975),(-4152),18965,0,0,2782,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨(-47466),13889,1582,(-4778),(-10678),4512,0,0,2728,0,0,0,0,1226,0,0,0,0,0,0,936,348,0,0,0,0,0,16⟩⟩,
    ⟨2,4,⟨(-42383),10946,2405,(-5050),(-8535),774,3047,0,2072,0,0,0,0,804,0,0,0,0,0,0,3712,0,0,0,0,0,0,0⟩⟩,
    ⟨2,5,⟨(-59324),10122,5549,(-7641),(-10979),(-5088),7015,0,2046,0,0,0,0,984,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,1,⟨30267,10765,(-3295),(-875),2825,26939,0,0,0,0,538,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨(-4779),6980,(-852),(-1562),(-2535),15592,0,0,1240,0,764,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨(-41549),7047,1688,(-2612),(-8190),1712,0,0,1790,0,650,0,0,328,0,0,0,0,0,0,0,458,0,0,0,0,0,43⟩⟩,
    ⟨3,4,⟨(-47474),4523,2983,(-3188),(-8201),(-4970),3519,0,1604,0,1182,0,0,0,0,0,84,0,0,0,495,0,0,0,0,0,0,847⟩⟩,
    ⟨3,5,⟨(-55564),7336,4573,(-5324),(-10277),(-7010),5515,0,1234,0,1210,0,0,474,0,0,130,0,0,0,1193,0,1823,0,0,0,0,0⟩⟩,
    ⟨3,6,⟨(-73796),20284,5413,(-8041),(-12490),(-12449),7873,0,104,0,3354,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,1,⟨25083,20916,(-4770),(-1832),2081,18204,0,0,352,0,118,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨(-26298),19188,244,(-4310),(-7022),3912,0,0,998,0,1034,0,0,0,0,0,0,0,0,0,38,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨(-30213),15273,550,(-3419),(-6725),472,0,0,938,62,686,0,0,0,0,0,0,0,0,0,0,237,0,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-41591),9588,1677,(-2334),(-7804),(-6847),1102,0,728,0,582,0,99,90,0,0,0,0,0,0,0,0,0,0,0,0,0,1133⟩⟩,
    ⟨4,5,⟨(-66263),10756,3478,(-2905),(-11933),(-14031),3895,0,172,0,352,0,870,228,0,0,130,0,0,0,0,0,0,0,0,0,0,925⟩⟩,
    ⟨4,6,⟨(-59813),14432,3819,(-4689),(-9908),(-11305),5904,0,0,0,920,0,0,0,0,0,0,0,0,0,605,0,586,0,0,0,0,0⟩⟩,
    ⟨5,1,⟨3501,19403,(-2840),(-2135),(-1529),(-154),0,0,548,0,116,0,337,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨(-29702),27237,127,(-5221),(-6745),(-7524),0,0,418,0,460,0,179,0,0,92,0,0,0,0,716,0,0,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨(-29682),29156,(-1165),(-6040),(-4778),(-15416),0,0,402,0,434,0,148,0,0,542,0,0,0,256,449,0,0,0,0,0,0,41⟩⟩,
    ⟨5,4,⟨(-35707),21408,427,(-4657),(-6057),(-13759),1032,0,186,0,478,0,5,10,0,218,0,0,24,148,190,0,0,0,0,0,0,960⟩⟩,
    ⟨5,5,⟨(-54140),18075,1072,(-3310),(-7537),(-25315),2118,1449,0,0,332,0,119,170,0,0,0,0,110,0,0,0,0,0,0,0,0,1669⟩⟩,
    ⟨6,1,⟨(-29673),31108,84,(-5530),(-7247),(-22282),0,0,1360,0,0,0,1454,0,0,318,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨(-29690),34481,(-627),(-7441),(-5009),(-26662),0,0,350,0,232,0,544,0,0,2048,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,3,⟨(-29664),39182,(-3393),(-6434),(-2770),(-33533),0,0,12,0,168,0,635,0,0,1112,0,0,0,594,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,4,⟨(-29619),51412,(-6118),(-9637),531,(-46410),2346,0,0,0,88,0,1063,0,0,1526,0,0,186,1186,0,0,0,0,0,0,0,2162⟩⟩,
    ⟨7,1,⟨(-29696),29405,9891,(-17140),(-9922),(-34337),3481,0,3200,0,0,0,280,636,0,1590,0,0,0,0,83,2936,0,0,0,0,0,0⟩⟩,
    ⟨7,2,⟨(-29714),37818,1005,(-9712),(-6187),(-40105),0,0,892,0,82,0,422,356,0,2574,0,0,0,0,0,317,0,0,0,0,0,0⟩⟩,
    ⟨7,3,⟨(-29682),40414,(-1715),(-7549),(-3356),(-45187),194,0,0,0,124,0,422,116,0,2092,0,0,178,396,0,0,0,0,0,0,0,691⟩⟩,
    ⟨8,1,⟨(-29682),27535,9623,(-13712),(-8398),(-34978),824,0,3014,0,0,0,1043,0,0,0,0,0,0,0,0,3874,0,0,0,0,0,0⟩⟩,
    ⟨8,2,⟨(-29673),34466,11390,(-20474),(-6737),(-48124),11571,0,3914,0,0,0,1166,0,0,2806,0,0,0,0,0,442,0,0,0,0,0,1521⟩⟩,
    ⟨9,1,⟨(-29682),(-2),13382,(-9875),(-5322),(-25177),0,0,2024,0,0,0,0,0,0,0,0,0,0,0,364,5203,0,0,0,0,0,0⟩⟩,
    ⟨10,0,⟨(-29690),(-1944),10038,(-4560),(-3299),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

def cols0 : ℕ → Column
  | 3 => ⟨46701,0,0,0⟩
  | 4 => ⟨36230,288,0,0⟩
  | 5 => ⟨19722,1877,0,0⟩
  | 6 => ⟨9896,2424,0,0⟩
  | 7 => ⟨6597,795,0,0⟩
  | 8 => ⟨3299,61,0,0⟩
  | _ => ⟨0,0,0,0⟩

def planes0 : List Ticket :=
  [
    ⟨97,26,⟨5631,174537,4236,(-14905),(-21565),0,0⟩⟩,
    ⟨97,27,⟨15801,179730,2864,(-15970),(-22298),0,0⟩⟩,
    ⟨97,28,⟨32497,182625,1475,(-18546),(-22648),0,0⟩⟩,
    ⟨97,29,⟨43118,190122,0,(-19585),(-23765),0,0⟩⟩,
    ⟨98,26,⟨1988,174537,4148,(-13502),(-21565),0,0⟩⟩,
    ⟨98,27,⟨15243,179730,2460,(-14961),(-22298),0,0⟩⟩,
    ⟨98,28,⟨28023,184929,1005,(-16545),(-23032),0,0⟩⟩,
    ⟨98,29,⟨40083,190122,(-424),(-17963),(-23765),0,0⟩⟩,
    ⟨99,26,⟨694,174537,3883,(-12451),(-21565),0,0⟩⟩,
    ⟨99,27,⟨12184,179730,2306,(-13607),(-22298),0,0⟩⟩,
    ⟨99,28,⟨23674,184929,728,(-14762),(-23032),0,0⟩⟩,
    ⟨99,29,⟨35159,190122,(-849),(-15917),(-23765),0,0⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs0_0 : startPairs info0 10 19 4 rows0 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs0_1 : startPairs info0 10 19 3 (rows0.drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs0_2 : startPairs info0 10 19 3 ((rows0.drop 4).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs0_3 : startPairs info0 10 19 3 (((rows0.drop 4).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs0_4 : startPairs info0 10 19 4 ((((rows0.drop 4).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs0_5 : startPairs info0 10 19 4 (((((rows0.drop 4).drop 3).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs0_6 : startPairs info0 10 19 7 ((((((rows0.drop 4).drop 3).drop 3).drop 3).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs0_7 : allPairs info0 10 19 (((((((rows0.drop 4).drop 3).drop 3).drop 3).drop 4).drop 4).drop 7) = true := by decide +kernel

lemma pairs0 : allPairs info0 10 19 rows0 = true :=
  combine_pairs info0 10 19 rows0 4 pairs0_0 (combine_pairs info0 10 19 (rows0.drop 4) 3 pairs0_1 (combine_pairs info0 10 19 ((rows0.drop 4).drop 3) 3 pairs0_2 (combine_pairs info0 10 19 (((rows0.drop 4).drop 3).drop 3) 3 pairs0_3 (combine_pairs info0 10 19 ((((rows0.drop 4).drop 3).drop 3).drop 3) 4 pairs0_4 (combine_pairs info0 10 19 (((((rows0.drop 4).drop 3).drop 3).drop 3).drop 4) 4 pairs0_5 (combine_pairs info0 10 19 ((((((rows0.drop 4).drop 3).drop 3).drop 3).drop 4).drop 4) 7 pairs0_6 (pairs0_7)))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices0_0 : (planes0.take 4).all (priced info0 10 19 26 rows0 cols0) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices0_1 : ((planes0.drop 4).take 4).all (priced info0 10 19 26 rows0 cols0) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices0_2 : ((planes0.drop 4).drop 4).all (priced info0 10 19 26 rows0 cols0) = true := by decide +kernel

lemma prices0 : planes0.all (priced info0 10 19 26 rows0 cols0) = true :=
  combine_prices planes0 _ 4 prices0_0 (combine_prices (planes0.drop 4) _ 4 prices0_1 (prices0_2))

lemma check0 : verifies info0 10 19 26 29 97 99 rows0 cols0 planes0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs0,by decide +kernel,prices0⟩

lemma stop0 (b : Frame) (ha : b.a = 10) (he : b.E = 19) (bot : 26 ≤ b.q)
    (top : b.q ≤ 29) : False := by
  refine exclusion b info0 10 19 26 29 97 99 rows0 cols0 planes0 check0 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 3 → _; omega,
    Nat.zero_le _,Nat.zero_le _,(by intro eq; cases eq),(by intro eq; cases eq)⟩

def info1 : Info := ⟨3,0,0,false,false⟩

def rows1 : List Entry :=
  [
    ⟨1,2,⟨(-29757),10285,4368,(-8918),(-15492),38489,0,0,9566,0,0,0,0,0,0,0,0,0,0,0,0,697,0,0,0,0,0,3633⟩⟩,
    ⟨1,3,⟨(-41649),17555,6707,(-12558),(-17241),17105,4526,0,10024,0,0,0,0,0,0,280,0,0,0,0,0,0,10338,0,0,0,0,0⟩⟩,
    ⟨1,4,⟨(-42936),22239,8178,(-13348),(-17108),2395,3226,0,9550,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨42782,3994,(-880),(-2232),1603,41465,0,0,246,0,0,0,0,0,0,0,0,0,0,0,2946,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨(-17739),23189,1262,(-8411),(-10784),26745,0,0,4568,0,0,0,0,892,0,0,0,0,0,0,0,1780,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨(-17421),4761,6186,(-8136),(-9610),5281,4368,0,4678,0,0,0,0,274,0,0,0,0,0,0,0,439,0,0,0,0,0,3204⟩⟩,
    ⟨2,4,⟨(-13150),429,6795,(-6594),(-7574),(-2607),9806,0,2704,0,0,0,0,514,0,0,0,0,0,0,0,0,3420,0,0,0,0,0⟩⟩,
    ⟨2,5,⟨(-13735),13145,7887,(-10051),(-9233),(-4958),2494,0,2354,0,0,0,0,1486,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,1,⟨51612,13513,(-3662),(-2526),1508,27729,0,0,752,0,472,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨18382,11848,(-280),(-4267),(-3019),17222,0,0,2428,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨(-23633),11019,4079,(-6674),(-10065),2759,0,0,3194,0,442,0,0,420,0,0,0,0,0,0,0,1627,0,0,0,0,0,0⟩⟩,
    ⟨3,4,⟨(-30051),5012,6217,(-6407),(-9733),(-4990),6982,0,2272,0,1174,0,0,108,0,0,0,0,0,0,48,0,0,0,0,0,0,2268⟩⟩,
    ⟨3,5,⟨(-36483),(-181),7711,(-5400),(-9467),(-8966),10679,0,936,0,1628,0,0,48,0,0,0,0,0,0,211,0,2156,0,0,0,0,0⟩⟩,
    ⟨3,6,⟨(-42936),8426,8653,(-7153),(-10604),(-13521),6023,0,244,0,2802,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,1,⟨25612,11025,(-1154),(-3357),(-2052),3708,0,0,0,0,728,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨(-10804),24882,925,(-7413),(-8006),127,0,0,1278,0,1036,0,142,0,0,246,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨(-11385),17721,1533,(-5563),(-7066),(-2654),1035,0,1154,0,624,0,0,144,0,182,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-23587),14409,2687,(-4281),(-8337),(-8000),3234,0,1038,0,132,0,202,334,0,0,0,0,0,0,0,73,0,0,0,0,0,0⟩⟩,
    ⟨4,5,⟨(-30065),8881,4597,(-3953),(-8669),(-10651),6392,0,442,0,282,0,0,354,0,0,0,0,0,0,0,0,0,0,0,0,0,628⟩⟩,
    ⟨4,6,⟨(-41635),7277,7679,(-5616),(-10843),(-13863),12531,0,0,0,1044,0,0,54,0,0,0,0,0,0,125,0,118,0,0,0,0,0⟩⟩,
    ⟨5,1,⟨(-4384),13379,2922,(-6572),(-6492),(-9404),0,0,610,0,440,0,187,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨(-10774),29797,(-528),(-7447),(-6258),(-17113),0,0,0,0,550,0,287,0,0,852,0,0,114,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨(-10720),42417,(-2786),(-9861),(-3922),(-25768),0,0,0,0,498,0,367,0,0,1382,0,0,2,496,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,4,⟨(-17278),33982,(-635),(-7687),(-5212),(-21868),2018,0,0,0,330,0,283,120,143,934,0,0,0,346,149,0,0,0,0,0,0,0⟩⟩,
    ⟨5,5,⟨(-23654),26818,(-129),(-5443),(-5304),(-26113),4445,1186,0,0,50,0,343,410,0,278,0,0,0,360,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,1,⟨(-4438),16375,6495,(-13309),(-5270),(-22310),0,0,2580,0,10,0,747,0,0,1778,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨(-10853),34469,1828,(-12103),(-5535),(-42022),3282,0,0,0,414,0,147,0,0,2488,0,0,0,0,0,124,0,0,0,0,0,0⟩⟩,
    ⟨6,3,⟨(-10853),44460,(-334),(-11642),(-4215),(-44371),3119,0,0,0,288,0,345,0,0,2142,0,0,802,0,0,480,0,0,0,0,0,0⟩⟩,
    ⟨6,4,⟨(-10804),56468,(-5225),(-10358),(-404),(-54066),3891,0,0,0,0,0,1146,0,0,1428,0,0,958,1028,127,0,0,0,0,0,0,0⟩⟩,
    ⟨7,1,⟨(-4366),21606,10279,(-24137),(-2264),(-35244),0,0,3766,0,0,0,694,82,0,6330,0,0,0,0,1319,55,0,0,0,0,0,0⟩⟩,
    ⟨7,2,⟨(-10765),33614,3683,(-13427),(-4485),(-68695),0,0,1114,0,0,0,567,260,0,3160,0,0,0,0,0,5991,0,0,0,0,0,0⟩⟩,
    ⟨7,3,⟨(-10684),37315,4030,(-11510),(-5336),(-59006),0,0,0,0,156,0,263,0,0,1098,0,0,0,0,0,6323,0,0,0,0,0,0⟩⟩,
    ⟨8,1,⟨(-10790),(-3833),22491,(-21662),(-7294),(-70840),0,0,3714,0,0,0,0,0,0,0,0,0,0,0,0,20708,0,0,0,0,0,0⟩⟩,
    ⟨8,2,⟨(-10783),30570,6514,(-10250),(-5023),(-95390),0,0,316,0,0,0,564,0,0,0,0,0,0,0,0,12934,0,0,0,0,0,0⟩⟩,
    ⟨9,0,⟨(-10783),(-20730),22841,(-17070),(-5267),0,0,0,1688,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

def cols1 : ℕ → Column
  | 3 => ⟨52388,0,0,0⟩
  | 4 => ⟨19650,0,0,0⟩
  | 5 => ⟨2481,534,0,0⟩
  | 6 => ⟨(-8268),1234,0,0⟩
  | 7 => ⟨(-14270),860,0,0⟩
  | 8 => ⟨(-17849),66,0,0⟩
  | 9 => ⟨(-21428),0,0,0⟩
  | _ => ⟨(-24292),0,0,0⟩

def planes1 : List Ticket :=
  [
    ⟨97,26,⟨(-4188),204634,20096,(-2289),(-47007),0,0⟩⟩,
    ⟨97,27,⟨23649,196428,3451,8418,(-45825),0,0⟩⟩,
    ⟨97,28,⟨14760,200587,2290,10897,(-46410),0,0⟩⟩,
    ⟨97,29,⟨530,206211,2158,13547,(-47204),0,0⟩⟩,
    ⟨98,26,⟨(-1845),196426,18888,(-995),(-45825),0,0⟩⟩,
    ⟨98,27,⟨29138,196428,1838,9530,(-45825),0,0⟩⟩,
    ⟨98,28,⟨19515,200587,726,12114,(-46410),0,0⟩⟩,
    ⟨98,29,⟨8371,206211,306,14195,(-47204),0,0⟩⟩,
    ⟨99,26,⟨494,204634,17980,0,(-47007),0,0⟩⟩,
    ⟨99,27,⟨34777,205162,0,10847,(-47073),0,0⟩⟩,
    ⟨99,28,⟨23738,200587,(-845),13607,(-46410),0,0⟩⟩,
    ⟨99,29,⟨14386,206211,(-1399),15287,(-47204),0,0⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs1_0 : startPairs info1 9 19 4 rows1 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs1_1 : startPairs info1 9 19 3 (rows1.drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs1_2 : startPairs info1 9 19 3 ((rows1.drop 4).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs1_3 : startPairs info1 9 19 4 (((rows1.drop 4).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs1_4 : startPairs info1 9 19 4 ((((rows1.drop 4).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs1_5 : startPairs info1 9 19 6 (((((rows1.drop 4).drop 3).drop 3).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs1_6 : allPairs info1 9 19 ((((((rows1.drop 4).drop 3).drop 3).drop 4).drop 4).drop 6) = true := by decide +kernel

lemma pairs1 : allPairs info1 9 19 rows1 = true :=
  combine_pairs info1 9 19 rows1 4 pairs1_0 (combine_pairs info1 9 19 (rows1.drop 4) 3 pairs1_1 (combine_pairs info1 9 19 ((rows1.drop 4).drop 3) 3 pairs1_2 (combine_pairs info1 9 19 (((rows1.drop 4).drop 3).drop 3) 4 pairs1_3 (combine_pairs info1 9 19 ((((rows1.drop 4).drop 3).drop 3).drop 4) 4 pairs1_4 (combine_pairs info1 9 19 (((((rows1.drop 4).drop 3).drop 3).drop 4).drop 4) 6 pairs1_5 (pairs1_6))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices1_0 : (planes1.take 4).all (priced info1 9 19 26 rows1 cols1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices1_1 : ((planes1.drop 4).take 4).all (priced info1 9 19 26 rows1 cols1) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices1_2 : ((planes1.drop 4).drop 4).all (priced info1 9 19 26 rows1 cols1) = true := by decide +kernel

lemma prices1 : planes1.all (priced info1 9 19 26 rows1 cols1) = true :=
  combine_prices planes1 _ 4 prices1_0 (combine_prices (planes1.drop 4) _ 4 prices1_1 (prices1_2))

lemma check1 : verifies info1 9 19 26 29 97 99 rows1 cols1 planes1 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs1,by decide +kernel,prices1⟩

lemma stop1 (b : Frame) (ha : b.a = 9) (he : b.E = 19) (bot : 26 ≤ b.q)
    (top : b.q ≤ 29) : False := by
  refine exclusion b info1 9 19 26 29 97 99 rows1 cols1 planes1 check1 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 3 → _; omega,
    Nat.zero_le _,Nat.zero_le _,(by intro eq; cases eq),(by intro eq; cases eq)⟩

def info2 : Info := ⟨4,0,0,false,false⟩

def rows2 : List Entry :=
  [
    ⟨1,2,⟨(-16249),2035,554,(-1385),(-3110),10391,0,0,1390,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,658⟩⟩,
    ⟨1,3,⟨(-19408),2686,1773,(-2975),(-5467),4467,525,0,3482,0,0,0,0,0,0,56,0,0,0,0,0,170,0,0,0,0,0,1248⟩⟩,
    ⟨1,4,⟨(-21559),3681,2332,(-3452),(-6341),1711,1268,0,4090,0,0,0,0,0,0,0,0,0,0,0,0,0,3515,0,0,0,0,0⟩⟩,
    ⟨1,5,⟨(-21576),3737,2846,(-3683),(-6430),1180,0,0,4206,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨13053,2614,(-924),(-401),1258,10531,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨(-9519),1596,242,(-779),(-1724),6723,0,0,732,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨(-11471),2107,779,(-1496),(-2584),4282,23,0,604,0,0,0,0,400,0,0,0,0,0,0,0,23,0,0,0,0,0,784⟩⟩,
    ⟨2,4,⟨(-18887),2226,1940,(-2318),(-3963),(-1095),2370,0,660,0,0,0,0,664,0,0,0,0,0,0,0,0,0,0,0,0,0,635⟩⟩,
    ⟨2,5,⟨(-22216),1933,2141,(-2031),(-4338),(-2375),1960,0,230,0,0,0,0,896,0,0,0,0,0,0,165,0,446,0,0,0,0,0⟩⟩,
    ⟨2,6,⟨(-25518),1430,2644,(-2044),(-4814),(-3413),1245,0,0,0,0,0,0,1080,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,1,⟨9241,3050,(-798),(-656),820,5567,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨759,2691,(-450),(-609),(-243),4159,0,0,140,0,146,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨(-8903),3207,287,(-1084),(-1598),1499,0,0,428,0,8,0,0,82,0,0,0,0,0,0,0,178,0,0,0,0,0,0⟩⟩,
    ⟨3,4,⟨(-15009),2624,1250,(-1538),(-2661),(-1250),1304,0,512,0,50,0,0,178,0,0,0,0,0,0,0,0,0,0,0,0,0,383⟩⟩,
    ⟨3,5,⟨(-19352),2202,1970,(-1839),(-3435),(-3410),2894,0,474,0,310,0,0,206,0,0,0,0,0,0,0,0,0,0,0,0,0,368⟩⟩,
    ⟨3,6,⟨(-18544),3673,1778,(-1871),(-3230),(-3186),1598,0,128,0,1154,0,0,16,0,0,0,0,0,0,0,0,1458,0,0,0,0,0⟩⟩,
    ⟨3,7,⟨(-17661),3433,1886,(-1665),(-2897),(-3244),123,0,0,0,1124,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,1,⟨4469,3956,(-798),(-758),294,809,0,0,0,0,0,0,60,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨(-4497),7618,(-564),(-1865),(-864),85,0,0,304,0,114,0,0,0,0,150,0,0,36,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨(-6461),6129,(-273),(-1534),(-943),(-1063),0,0,162,0,54,0,104,6,0,222,0,0,0,14,0,19,0,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-11129),5492,167,(-1487),(-1509),(-3182),224,0,48,0,0,0,124,108,0,374,0,0,0,0,0,69,0,0,0,0,0,0⟩⟩,
    ⟨4,5,⟨(-14601),3695,961,(-1046),(-2324),(-4046),1529,28,30,0,0,0,0,202,0,0,0,0,0,0,0,0,0,0,0,0,0,165⟩⟩,
    ⟨4,6,⟨(-16691),3043,1578,(-1285),(-2693),(-4453),2810,0,0,0,0,0,305,92,0,0,0,0,0,0,0,0,0,0,0,0,0,167⟩⟩,
    ⟨5,1,⟨1787,4901,(-810),(-868),11,(-4326),0,0,0,0,0,0,71,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨(-4217),8560,(-815),(-1517),(-649),(-6223),0,0,0,0,60,0,14,0,0,180,0,0,0,0,0,103,0,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨(-3937),10074,(-1505),(-1923),288,(-8908),0,0,0,0,4,0,164,0,0,382,0,0,178,162,78,0,0,0,0,0,0,0⟩⟩,
    ⟨5,4,⟨(-7190),9315,(-526),(-1893),(-962),(-7015),0,0,0,0,0,0,106,108,0,214,0,0,122,64,0,426,0,0,0,0,0,0⟩⟩,
    ⟨5,5,⟨(-10528),9803,(-110),(-2138),(-1808),(-7096),1404,0,0,0,0,0,103,216,0,208,0,0,122,76,0,186,0,0,0,0,0,0⟩⟩,
    ⟨6,1,⟨(-4165),6181,524,(-2331),(-863),(-8682),0,0,384,0,0,0,40,0,0,36,0,0,0,0,0,397,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨(-3797),8308,(-454),(-1836),(-441),(-12999),0,0,0,0,30,0,34,0,0,318,0,0,0,0,0,569,0,0,0,0,0,0⟩⟩,
    ⟨6,3,⟨(-3599),9637,(-696),(-1758),(-98),(-13710),0,0,0,0,0,0,75,0,0,416,0,0,0,0,0,843,0,0,0,0,0,0⟩⟩,
    ⟨6,4,⟨(-6953),12247,(-664),(-1939),(-717),(-15496),0,0,0,0,0,0,193,0,0,424,0,0,0,14,0,1322,0,0,0,0,0,0⟩⟩,
    ⟨7,1,⟨(-3887),4114,2076,(-3366),(-944),(-16062),0,0,544,0,0,0,0,0,0,0,0,0,0,0,0,1694,0,0,0,0,0,0⟩⟩,
    ⟨7,2,⟨(-3589),7112,28,(-1416),(-421),(-19169),0,0,0,0,0,0,29,0,0,0,0,0,0,0,0,1334,0,0,0,0,0,0⟩⟩,
    ⟨7,3,⟨(-2007),7713,176,(-1651),(-199),(-17250),0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,1844,0,0,0,0,0,0⟩⟩,
    ⟨8,0,⟨(-3887),610,3674,(-4394),(-1178),0,0,0,778,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

def cols2 : ℕ → Column
  | 3 => ⟨17564,0,0,0⟩
  | 4 => ⟨10405,751,0,0⟩
  | 5 => ⟨5369,1147,0,0⟩
  | 6 => ⟨2859,1123,0,0⟩
  | 7 => ⟨1473,912,0,0⟩
  | 8 => ⟨689,600,0,0⟩
  | 9 => ⟨0,224,36,0⟩
  | _ => ⟨(-689),0,72,0⟩

def planes2 : List Ticket :=
  [
    ⟨97,26,⟨307,52828,(-595),(-378),(-6086),0,0⟩⟩,
    ⟨97,27,⟨6752,53330,(-4610),2203,(-6120),0,0⟩⟩,
    ⟨97,28,⟨4759,54426,(-4380),2211,(-6229),0,0⟩⟩,
    ⟨97,29,⟨2364,57658,(-4090),2253,(-6605),0,0⟩⟩,
    ⟨97,30,⟨371,60890,(-3819),2234,(-6981),0,0⟩⟩,
    ⟨98,26,⟨252,52576,(-635),(-189),(-6050),0,0⟩⟩,
    ⟨98,27,⟨9456,54584,(-4556),1562,(-6273),0,0⟩⟩,
    ⟨98,28,⟨7644,56600,(-4869),2094,(-6497),0,0⟩⟩,
    ⟨98,29,⟨4401,58616,(-4728),2512,(-6721),0,0⟩⟩,
    ⟨98,30,⟨1607,60631,(-4447),2687,(-6944),0,0⟩⟩,
    ⟨99,26,⟨193,52324,(-674),0,(-6014),0,0⟩⟩,
    ⟨99,27,⟨10406,54332,(-4800),1765,(-6237),0,0⟩⟩,
    ⟨99,28,⟨9867,54354,(-5445),2323,(-6211),0,0⟩⟩,
    ⟨99,29,⟨7028,57150,(-5334),2719,(-6532),0,0⟩⟩,
    ⟨99,30,⟨3420,60379,(-5018),3028,(-6908),0,0⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs2_0 : startPairs info2 8 19 4 rows2 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs2_1 : startPairs info2 8 19 3 (rows2.drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs2_2 : startPairs info2 8 19 4 ((rows2.drop 4).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs2_3 : startPairs info2 8 19 4 (((rows2.drop 4).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs2_4 : startPairs info2 8 19 5 ((((rows2.drop 4).drop 3).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs2_5 : startPairs info2 8 19 9 (((((rows2.drop 4).drop 3).drop 4).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs2_6 : allPairs info2 8 19 ((((((rows2.drop 4).drop 3).drop 4).drop 4).drop 5).drop 9) = true := by decide +kernel

lemma pairs2 : allPairs info2 8 19 rows2 = true :=
  combine_pairs info2 8 19 rows2 4 pairs2_0 (combine_pairs info2 8 19 (rows2.drop 4) 3 pairs2_1 (combine_pairs info2 8 19 ((rows2.drop 4).drop 3) 4 pairs2_2 (combine_pairs info2 8 19 (((rows2.drop 4).drop 3).drop 4) 4 pairs2_3 (combine_pairs info2 8 19 ((((rows2.drop 4).drop 3).drop 4).drop 4) 5 pairs2_4 (combine_pairs info2 8 19 (((((rows2.drop 4).drop 3).drop 4).drop 4).drop 5) 9 pairs2_5 (pairs2_6))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices2_0 : (planes2.take 4).all (priced info2 8 19 26 rows2 cols2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices2_1 : ((planes2.drop 4).take 4).all (priced info2 8 19 26 rows2 cols2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices2_2 : (((planes2.drop 4).drop 4).take 4).all (priced info2 8 19 26 rows2 cols2) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices2_3 : (((planes2.drop 4).drop 4).drop 4).all (priced info2 8 19 26 rows2 cols2) = true := by decide +kernel

lemma prices2 : planes2.all (priced info2 8 19 26 rows2 cols2) = true :=
  combine_prices planes2 _ 4 prices2_0 (combine_prices (planes2.drop 4) _ 4 prices2_1 (combine_prices ((planes2.drop 4).drop 4) _ 4 prices2_2 (prices2_3)))

lemma check2 : verifies info2 8 19 26 30 97 99 rows2 cols2 planes2 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs2,by decide +kernel,prices2⟩

lemma stop2 (b : Frame) (ha : b.a = 8) (he : b.E = 19) (bot : 26 ≤ b.q)
    (top : b.q ≤ 30) : False := by
  refine exclusion b info2 8 19 26 30 97 99 rows2 cols2 planes2 check2 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 4 → _; omega,
    Nat.zero_le _,Nat.zero_le _,(by intro eq; cases eq),(by intro eq; cases eq)⟩

def info3 : Info := ⟨4,1,0,false,false⟩

def rows3 : List Entry :=
  [
    ⟨1,2,⟨(-471199),199959,97925,(-155605),(-201860),458368,0,0,111122,0,0,0,0,0,0,4248,0,0,0,0,0,0,0,0,0,0,0,72878⟩⟩,
    ⟨1,3,⟨(-348436),197395,95432,(-167479),(-221430),468252,0,0,147060,0,0,0,0,0,0,4082,0,0,0,0,0,0,0,0,0,0,0,67709⟩⟩,
    ⟨1,4,⟨(-553783),161315,123104,(-172222),(-238686),256076,46792,0,135754,0,0,0,0,0,0,0,0,0,0,0,0,0,151108,0,0,0,0,0⟩⟩,
    ⟨1,5,⟨(-513377),151521,134576,(-175277),(-206351),153843,29011,0,109658,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨737497,4062,(-119),(-3823),42293,525605,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨(-57806),33406,36072,(-37817),(-88748),307442,0,0,30510,0,0,0,0,6082,0,0,0,0,0,0,0,0,0,0,0,0,0,10440⟩⟩,
    ⟨2,3,⟨(-381113),10863,73808,(-64611),(-143797),108744,18595,0,41376,0,0,0,0,9348,0,0,0,0,0,0,0,0,0,0,0,0,0,35360⟩⟩,
    ⟨2,4,⟨(-416460),(-25387),93646,(-73748),(-128935),1152,70588,0,29332,0,0,0,0,6324,0,0,0,0,0,0,0,0,0,0,0,0,0,26619⟩⟩,
    ⟨2,5,⟨(-505103),(-2),116445,(-100773),(-151945),(-17611),76046,0,22018,0,0,0,0,16540,0,0,0,0,0,0,0,0,60453,0,0,38121,0,0⟩⟩,
    ⟨2,6,⟨(-942383),64652,141357,(-125155),(-215483),(-81052),49156,0,0,0,0,0,0,32582,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,1,⟨998497,42187,(-4774),(-27859),69265,415273,0,0,0,0,2028,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨400798,46659,1150,(-22243),(-17642),302562,0,0,13348,0,9176,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨(-211302),58014,55059,(-58920),(-113841),64228,0,0,33462,0,12432,0,0,1420,0,0,0,0,0,0,0,0,0,0,0,0,0,21732⟩⟩,
    ⟨3,4,⟨(-471192),42759,81394,(-66467),(-140915),(-73848),55398,0,26738,0,9334,0,0,3286,0,0,0,0,0,0,0,0,0,0,0,29754,0,29775⟩⟩,
    ⟨3,5,⟨(-628251),60642,94600,(-79565),(-152035),(-88821),71114,0,12972,0,24278,0,0,452,0,0,0,0,0,0,0,0,0,0,0,0,0,31249⟩⟩,
    ⟨3,6,⟨(-696159),31010,119789,(-93790),(-157495),(-91534),66065,0,6480,0,29692,0,0,198,0,0,0,0,0,0,0,0,76032,0,0,0,0,0⟩⟩,
    ⟨3,7,⟨(-1156989),66855,172320,(-132094),(-241631),(-158825),74411,0,0,0,40344,0,0,6770,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,1,⟨741097,48999,(-4774),(-29894),31841,298455,0,0,1960,0,0,0,4446,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨(-22),254676,15925,(-83874),(-91704),156988,0,0,17928,0,13512,0,0,0,0,6414,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨(-85595),158145,(-864),(-54498),(-56516),(-163410),0,0,10154,0,8074,0,0,1758,0,2104,0,0,0,6390,0,0,0,0,0,0,0,4709⟩⟩,
    ⟨4,4,⟨(-314133),81888,46776,(-36962),(-122799),(-119793),0,0,8308,0,7666,0,0,3738,0,0,0,0,0,0,0,0,0,0,0,30349,0,16820⟩⟩,
    ⟨4,5,⟨(-471213),54314,66614,(-42717),(-140116),(-131078),36586,0,4254,0,7326,0,0,4724,0,0,0,0,0,0,0,0,0,0,0,25466,0,27041⟩⟩,
    ⟨4,6,⟨(-871914),64975,90145,(-52993),(-165717),(-383264),100449,27771,2010,0,8024,1478,0,4792,0,0,0,0,0,0,0,0,0,0,0,0,0,14935⟩⟩,
    ⟨5,1,⟨597520,(-2),21262,(-39622),11716,(-85560),0,0,4204,0,0,0,5410,0,0,0,0,0,0,0,0,0,0,0,0,71,0,0⟩⟩,
    ⟨5,2,⟨(-8),192355,22052,(-51116),(-78372),(-211968),0,0,0,0,6124,0,1852,0,0,0,0,0,576,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨64,329616,(-29110),(-72071),(-40204),(-333353),0,0,1308,0,5436,0,3529,0,0,2854,0,0,0,9392,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,4,⟨(-157027),301600,(-12674),(-72811),(-61649),(-333379),0,0,0,0,5618,0,4377,360,0,6130,0,33,0,8594,0,0,0,0,0,11936,0,15433⟩⟩,
    ⟨5,5,⟨(-476785),292708,(-28759),(-60096),(-25766),(-743519),14821,75607,0,0,4178,0,2050,0,0,9888,0,0,4868,770,0,0,0,0,0,0,0,14475⟩⟩,
    ⟨6,1,⟨(-29),51053,108002,(-104586),(-95623),(-311951),0,0,6128,0,4984,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11580,0,0⟩⟩,
    ⟨6,2,⟨(-8),195092,38283,(-88911),(-46488),(-526293),0,0,10274,0,0,0,12040,0,0,27518,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,3,⟨(-78),368860,(-20644),(-79366),(-37974),(-576048),0,0,0,0,1658,0,11336,0,0,21086,0,0,16182,1224,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,4,⟨8,734976,(-121798),(-138366),32168,(-901597),9830,0,0,0,0,0,24941,0,0,33448,0,0,5470,27594,0,0,0,0,0,0,0,23282⟩⟩,
    ⟨7,1,⟨10,(-125817),212330,(-163201),(-83866),(-215560),0,0,31176,0,0,0,6520,0,0,0,0,0,0,0,0,5999,0,0,0,979,0,0⟩⟩,
    ⟨7,2,⟨(-8),25301,97920,(-210084),41143,(-797128),0,52083,32716,0,0,0,4901,0,0,55270,0,0,0,7980,0,0,0,0,0,0,0,27375⟩⟩,
    ⟨7,3,⟨8,541601,(-61492),(-113532),(-420),(-1050628),0,0,0,0,0,0,8456,5522,0,56208,0,0,0,19294,0,0,0,0,0,0,0,0⟩⟩,
    ⟨8,1,⟨(-15),(-270444),246650,(-146791),(-61339),(-448938),0,0,21686,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2807,0,0⟩⟩,
    ⟨8,2,⟨429216,(-193901),200137,(-163347),(-11055),(-1009771),199718,0,25056,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨9,0,⟨(-8),(-326655),195225,(-72068),(-39652),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

def cols3 : ℕ → Column
  | 3 => ⟨614072,0,0,0⟩
  | 4 => ⟨186108,41164,0,0⟩
  | 5 => ⟨(-95614),57954,0,0⟩
  | 6 => ⟨(-226234),52180,0,0⟩
  | 7 => ⟨(-277556),27951,0,0⟩
  | 8 => ⟨(-317208),9507,0,0⟩
  | _ => ⟨(-356860),0,0,0⟩

def planes3 : List Ticket :=
  [
    ⟨97,30,⟨1838324,3133156,23435,(-228878),(-748504),0,0⟩⟩,
    ⟨98,30,⟨1899682,3133156,0,(-209040),(-748504),0,0⟩⟩,
    ⟨99,30,⟨1970221,3133156,(-21873),(-192326),(-748504),0,0⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs3_0 : startPairs info3 9 18 3 rows3 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs3_1 : startPairs info3 9 18 3 (rows3.drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs3_2 : startPairs info3 9 18 3 ((rows3.drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs3_3 : startPairs info3 9 18 3 (((rows3.drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs3_4 : startPairs info3 9 18 3 ((((rows3.drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs3_5 : startPairs info3 9 18 4 (((((rows3.drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs3_6 : startPairs info3 9 18 5 ((((((rows3.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs3_7 : allPairs info3 9 18 (((((((rows3.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 5) = true := by decide +kernel

lemma pairs3 : allPairs info3 9 18 rows3 = true :=
  combine_pairs info3 9 18 rows3 3 pairs3_0 (combine_pairs info3 9 18 (rows3.drop 3) 3 pairs3_1 (combine_pairs info3 9 18 ((rows3.drop 3).drop 3) 3 pairs3_2 (combine_pairs info3 9 18 (((rows3.drop 3).drop 3).drop 3) 3 pairs3_3 (combine_pairs info3 9 18 ((((rows3.drop 3).drop 3).drop 3).drop 3) 3 pairs3_4 (combine_pairs info3 9 18 (((((rows3.drop 3).drop 3).drop 3).drop 3).drop 3) 4 pairs3_5 (combine_pairs info3 9 18 ((((((rows3.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) 5 pairs3_6 (pairs3_7)))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices3 : planes3.all (priced info3 9 18 30 rows3 cols3) = true := by decide +kernel

lemma check3 : verifies info3 9 18 30 30 97 99 rows3 cols3 planes3 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs3,by decide +kernel,prices3⟩

lemma stop3 (b : Frame) (ha : b.a = 9) (he : b.E = 18) (bot : 30 ≤ b.q)
    (top : b.q ≤ 30) (hh : 1 ≤ b.H) : False := by
  refine exclusion b info3 9 18 30 30 97 99 rows3 cols3 planes3 check3 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 4 → _; omega,
    hh,Nat.zero_le _,(by intro eq; cases eq),(by intro eq; cases eq)⟩

def info4 : Info := ⟨5,0,0,false,false⟩

def rows4 : List Entry :=
  [
    ⟨1,2,⟨(-135430),(-1280),22324,(-12563),(-47463),150149,0,0,19030,0,0,0,0,0,0,144,0,0,0,0,0,3653,4777,5784,0,0,0,0⟩⟩,
    ⟨1,3,⟨(-158998),9335,35892,(-34163),(-60369),100044,0,0,33202,0,0,0,0,0,0,3470,0,0,0,0,0,0,0,0,0,0,0,21884⟩⟩,
    ⟨1,4,⟨(-9300),11189,43189,(-44562),(-49743),69002,1961,0,39852,0,0,0,0,0,0,3554,0,0,0,0,0,0,0,0,0,0,0,24579⟩⟩,
    ⟨1,5,⟨(-47185),11040,57992,(-55142),(-63585),42027,10194,0,48870,0,0,0,0,0,0,2380,0,0,0,0,0,0,72098,0,0,0,0,0⟩⟩,
    ⟨1,6,⟨(-118780),0,73214,(-59772),(-80115),17055,10995,0,55624,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨209280,(-4495),(-166),4829,6624,141516,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨85895,(-21097),12271,(-1722),(-9640),107953,0,0,4820,0,0,0,0,0,0,0,0,0,0,0,1586,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨(-96352),528,28354,(-21086),(-44985),39915,5492,0,9672,0,0,0,0,6098,0,0,0,0,0,0,0,6526,2479,0,0,0,0,0⟩⟩,
    ⟨2,4,⟨(-141978),(-20376),44197,(-28530),(-53176),(-7994),27070,0,9608,0,0,0,0,7970,0,0,0,0,0,0,0,0,0,0,4829,0,0,13760⟩⟩,
    ⟨2,5,⟨(-164295),(-23898),50857,(-30732),(-55381),(-25945),26948,0,5336,0,0,0,0,10248,0,0,0,0,0,0,0,0,0,0,0,0,0,10475⟩⟩,
    ⟨2,6,⟨(-181083),(-29936),57357,(-32200),(-56915),(-39440),23919,0,898,0,0,0,0,12470,0,0,0,0,0,0,0,0,27493,0,0,0,0,0⟩⟩,
    ⟨2,7,⟨(-206341),(-61793),72615,(-36593),(-62452),(-50449),32062,0,0,0,0,0,0,14394,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,1,⟨196675,18927,(-5587),(-2160),3468,91681,0,0,304,0,2486,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨89750,(-2429),6032,(-4362),(-9084),60140,0,0,1544,300,2800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨20915,(-16777),14712,(-6950),(-15907),33298,0,0,4336,0,170,0,0,788,0,492,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,4,⟨(-82154),(-27605),30920,(-14481),(-32656),(-19012),16536,0,6426,0,0,0,0,1936,0,0,0,0,0,0,0,176,4117,6321,0,0,0,0⟩⟩,
    ⟨3,5,⟨(-118637),(-43930),40930,(-17134),(-39006),(-45723),33365,0,4644,0,722,0,0,3076,0,0,0,0,0,0,0,0,0,0,0,0,0,4984⟩⟩,
    ⟨3,6,⟨(-106400),(-53376),46423,(-18279),(-34880),(-56320),33121,0,3320,0,3620,0,0,1876,0,0,0,0,0,0,0,0,0,0,0,0,0,3811⟩⟩,
    ⟨3,7,⟨(-145299),(-52842),53332,(-20069),(-39194),(-66935),20732,0,0,0,6716,0,0,1958,0,0,0,0,0,0,0,0,13318,0,0,0,0,0⟩⟩,
    ⟨4,1,⟨21,8016,21941,(-23304),(-25385),21758,0,0,5606,0,2422,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨20925,54393,4969,(-28878),(-13002),(-12599),0,0,4818,0,2250,0,0,0,0,3762,0,0,1444,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨29,25141,9018,(-20316),(-13668),(-21609),0,0,1952,0,1464,0,1239,0,0,3524,0,0,296,508,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-831),(-3230),11899,(-14647),(-10879),(-43101),2524,0,0,0,0,0,2082,764,0,4312,0,0,0,714,0,740,0,0,0,0,0,0⟩⟩,
    ⟨4,5,⟨(-84786),(-30598),25192,(-8577),(-26541),(-83088),18783,4538,0,0,0,0,576,2294,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,6,⟨(-97829),(-47215),37647,(-13096),(-38741),(-67968),37135,0,0,0,38,0,0,4204,0,0,0,0,0,0,0,0,0,0,0,0,0,598⟩⟩,
    ⟨5,1,⟨20965,32592,23088,(-42361),(-18254),(-33662),0,0,9266,0,386,0,473,0,0,3798,0,0,0,0,0,2763,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨41031,60296,(-3440),(-28021),(-2525),(-117359),0,0,0,0,890,0,1576,0,0,5500,0,792,1814,740,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨81315,68733,(-13546),(-28283),14258,(-133728),0,0,0,0,136,0,2031,0,0,4196,0,0,710,5310,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,4,⟨80543,43359,(-4983),(-25136),8432,(-103531),4274,1288,0,0,0,0,1719,610,0,4156,0,0,1390,3104,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,5,⟨(-42127),53146,(-1065),(-26805),(-2202),(-190072),24042,14019,0,0,0,0,1955,1804,0,2948,0,0,780,2990,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,1,⟨51100,(-4),43671,(-67352),(-11304),(-37578),0,0,14268,0,0,0,0,0,0,8580,0,0,0,0,0,1475,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨81325,36292,2871,(-38070),8461,(-191056),0,0,2792,0,0,0,2040,0,0,9684,0,0,0,3674,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,3,⟨121559,57278,(-6651),(-32450),15049,(-186062),0,0,0,0,0,0,2091,0,0,8764,0,0,0,3568,0,1938,0,0,0,0,0,0⟩⟩,
    ⟨6,4,⟨73591,140071,(-16796),(-41706),6037,(-239218),18693,0,0,0,0,0,4249,734,0,4212,0,0,0,8696,0,364,0,0,0,0,0,0⟩⟩,
    ⟨7,1,⟨81315,(-33488),54485,(-75907),(-5496),(-105262),0,0,13786,0,0,0,0,0,0,9990,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,2,⟨121575,52470,(-8518),(-38914),19667,(-320423),0,0,620,0,0,0,2039,0,0,21032,0,0,0,0,0,11194,0,0,0,0,0,0⟩⟩,
    ⟨7,3,⟨36527,42601,19122,(-35672),(-5214),(-314246),37944,0,0,0,0,0,1819,0,0,5722,0,0,0,0,0,1318,0,0,0,0,0,0⟩⟩,
    ⟨8,0,⟨81305,(-68336),73761,(-83207),(-18123),0,0,0,16422,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

def cols4 : ℕ → Column
  | 3 => ⟨105351,0,0,0⟩
  | 4 => ⟨31862,5689,0,0⟩
  | 5 => ⟨(-37135),10737,0,0⟩
  | 6 => ⟨(-72758),12242,0,0⟩
  | 7 => ⟨(-87612),9049,0,0⟩
  | 8 => ⟨(-94911),4563,0,0⟩
  | 9 => ⟨(-136856),0,5031,0⟩
  | _ => ⟨(-169875),0,8945,0⟩

def planes4 : List Ticket :=
  [
    ⟨97,31,⟨1242100,781118,(-238684),(-13000),(-198021),0,0⟩⟩,
    ⟨98,31,⟨1279766,745909,(-248767),(-6340),(-192991),0,0⟩⟩,
    ⟨99,31,⟨1318938,710692,(-258693),0,(-187960),0,0⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs4_0 : startPairs info4 8 18 3 rows4 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs4_1 : startPairs info4 8 18 3 (rows4.drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs4_2 : startPairs info4 8 18 3 ((rows4.drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs4_3 : startPairs info4 8 18 4 (((rows4.drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs4_4 : startPairs info4 8 18 4 ((((rows4.drop 3).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs4_5 : startPairs info4 8 18 5 (((((rows4.drop 3).drop 3).drop 3).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs4_6 : startPairs info4 8 18 9 ((((((rows4.drop 3).drop 3).drop 3).drop 4).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs4_7 : allPairs info4 8 18 (((((((rows4.drop 3).drop 3).drop 3).drop 4).drop 4).drop 5).drop 9) = true := by decide +kernel

lemma pairs4 : allPairs info4 8 18 rows4 = true :=
  combine_pairs info4 8 18 rows4 3 pairs4_0 (combine_pairs info4 8 18 (rows4.drop 3) 3 pairs4_1 (combine_pairs info4 8 18 ((rows4.drop 3).drop 3) 3 pairs4_2 (combine_pairs info4 8 18 (((rows4.drop 3).drop 3).drop 3) 4 pairs4_3 (combine_pairs info4 8 18 ((((rows4.drop 3).drop 3).drop 3).drop 4) 4 pairs4_4 (combine_pairs info4 8 18 (((((rows4.drop 3).drop 3).drop 3).drop 4).drop 4) 5 pairs4_5 (combine_pairs info4 8 18 ((((((rows4.drop 3).drop 3).drop 3).drop 4).drop 4).drop 5) 9 pairs4_6 (pairs4_7)))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices4 : planes4.all (priced info4 8 18 31 rows4 cols4) = true := by decide +kernel

lemma check4 : verifies info4 8 18 31 31 97 99 rows4 cols4 planes4 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs4,by decide +kernel,prices4⟩

lemma stop4 (b : Frame) (ha : b.a = 8) (he : b.E = 18) (bot : 31 ≤ b.q)
    (top : b.q ≤ 31) : False := by
  refine exclusion b info4 8 18 31 31 97 99 rows4 cols4 planes4 check4 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 5 → _; omega,
    Nat.zero_le _,Nat.zero_le _,(by intro eq; cases eq),(by intro eq; cases eq)⟩

def info5 : Info := ⟨4,0,0,false,true⟩

def rows5 : List Entry :=
  [
    ⟨1,2,⟨327595,57709,(-1546),(-13444),21413,57203,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-27598),0⟩⟩,
    ⟨1,3,⟨204451,(-2),10519,(-9709),4102,44081,0,0,1918,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23893,4068⟩⟩,
    ⟨1,4,⟨(-5),(-3),0,0,(-19537),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-4),0⟩⟩,
    ⟨1,5,⟨156291,(-6),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,503066,0⟩⟩,
    ⟨2,1,⟨296235,129817,(-11500),(-25061),17493,61020,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-84206),0⟩⟩,
    ⟨2,2,⟨221883,41488,(-4120),(-10402),8199,82541,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-66373),0⟩⟩,
    ⟨2,3,⟨141803,31236,7632,(-14860),(-6003),34805,0,0,4192,0,0,0,0,0,0,0,0,0,0,0,0,0,5671,0,0,0,(-38533),0⟩⟩,
    ⟨2,4,⟨15763,19966,16111,(-13572),(-30028),2787,360,0,3254,0,0,0,0,4604,0,0,0,0,0,0,0,0,0,0,0,0,(-25461),422⟩⟩,
    ⟨2,5,⟨(-5),(-4),0,0,(-19537),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-4),0⟩⟩,
    ⟨2,6,⟨(-5),(-3),0,0,(-19537),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,709029,0⟩⟩,
    ⟨3,1,⟨287483,51006,(-1408),(-22319),16399,110469,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-118877),0⟩⟩,
    ⟨3,2,⟨245411,37689,(-165),(-16551),11140,46855,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-103860),0⟩⟩,
    ⟨3,3,⟨117499,35015,5547,(-14325),(-7607),21068,0,0,2422,0,336,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-83129),0⟩⟩,
    ⟨3,4,⟨42171,29789,14961,(-15989),(-22673),(-8970),3135,0,2480,0,1398,0,0,1510,0,0,0,0,0,0,0,0,4687,0,0,0,(-52706),0⟩⟩,
    ⟨3,5,⟨(-27207),40518,22453,(-19962),(-35717),(-34184),10895,0,0,0,6080,0,0,2098,0,0,362,0,0,0,0,0,0,0,0,0,(-10033),3275⟩⟩,
    ⟨3,6,⟨(-5),(-3),0,0,(-19537),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-4),0⟩⟩,
    ⟨3,7,⟨(-5),20,0,0,(-19537),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,797769,0⟩⟩,
    ⟨4,1,⟨223483,68427,(-2151),(-25225),8399,32234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-148025),0⟩⟩,
    ⟨4,2,⟨194771,54192,(-3105),(-18567),4538,39954,0,0,272,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-125192),0⟩⟩,
    ⟨4,3,⟨137363,38679,6931,(-19513),(-5490),12750,0,0,1624,250,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-106466),0⟩⟩,
    ⟨4,4,⟨47630,48537,13271,(-19216),(-21562),(-22610),4655,0,782,0,564,0,695,956,0,82,0,0,0,0,0,151,0,0,0,0,(-93651),0⟩⟩,
    ⟨4,5,⟨9933,43991,17617,(-18190),(-22223),(-61090),6110,3493,390,0,0,0,2366,504,0,0,292,0,0,0,0,0,110,0,0,0,(-75450),0⟩⟩,
    ⟨4,6,⟨(-27219),47346,23695,(-20457),(-25815),(-88500),14798,6589,0,0,716,0,2058,608,0,0,0,0,0,0,0,0,0,0,0,0,(-20362),802⟩⟩,
    ⟨5,1,⟨214699,70060,(-5868),(-24951),7301,19691,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-158922),0⟩⟩,
    ⟨5,2,⟨187595,64142,(-4111),(-21788),3013,13264,0,0,0,0,150,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-141609),0⟩⟩,
    ⟨5,3,⟨121355,80935,2162,(-26576),(-6821),(-15993),0,0,800,0,564,0,0,0,0,0,0,0,170,142,0,0,0,0,0,0,(-130632),0⟩⟩,
    ⟨5,4,⟨84150,53180,8140,(-21355),(-6312),(-59433),1215,5659,0,0,462,0,0,0,0,0,0,0,2,0,0,55,0,0,0,0,(-122637),0⟩⟩,
    ⟨5,5,⟨47140,46273,14098,(-22011),(-7219),(-88936),3817,9305,172,0,416,0,0,56,0,0,0,0,0,90,0,632,0,0,0,0,(-116971),0⟩⟩,
    ⟨6,1,⟨214619,71560,(-9637),(-25001),7291,(-2849),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-169099),0⟩⟩,
    ⟨6,2,⟨129363,94142,(-2002),(-28654),(-6996),(-22983),0,0,604,0,176,0,633,0,0,0,0,0,0,0,0,0,0,0,0,0,(-160399),0⟩⟩,
    ⟨6,3,⟨121317,82893,(-2774),(-30071),4569,(-87501),0,6057,674,0,140,0,0,0,0,440,0,0,162,1008,0,0,0,0,0,0,(-157216),0⟩⟩,
    ⟨6,4,⟨121311,72256,(-43),(-27387),8123,(-94651),138,8764,0,0,44,0,0,0,0,172,0,0,232,826,0,0,0,0,0,0,(-150231),0⟩⟩,
    ⟨7,1,⟨192923,90115,(-5887),(-34643),2749,(-42765),0,0,1830,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-212818),0⟩⟩,
    ⟨7,2,⟨121387,98907,(-1209),(-36419),(-1055),(-88056),0,5668,1896,0,0,0,79,150,0,0,0,0,270,158,115,0,0,0,0,0,(-181472),0⟩⟩,
    ⟨7,3,⟨121317,105442,(-2449),(-30485),(-351),(-87596),0,4103,0,0,0,0,410,0,0,0,0,0,270,156,0,0,0,0,0,0,(-174972),0⟩⟩,
    ⟨8,1,⟨184867,88038,2624,(-45703),(-318),(-48533),0,0,3890,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-229472),0⟩⟩,
    ⟨8,2,⟨121323,98706,(-4218),(-36721),4316,(-125514),0,9607,920,0,0,0,0,0,0,0,0,0,0,0,86,0,0,0,0,0,(-199072),0⟩⟩,
    ⟨9,1,⟨121331,75649,15690,(-50152),(-8670),(-69918),0,0,4300,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-235579),0⟩⟩,
    ⟨10,0,⟨121323,59154,5172,(-38720),(-4371),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-268100),0⟩⟩]

def cols5 : ℕ → Column
  | 3 => ⟨0,0,0,0⟩
  | 4 => ⟨(-83585),3993,0,0⟩
  | 5 => ⟨(-132660),10336,0,0⟩
  | 6 => ⟨(-147549),8133,0,0⟩
  | 7 => ⟨(-151920),3299,0,0⟩
  | _ => ⟨(-156291),0,0,0⟩

def planes5 : List Ticket :=
  [
    ⟨97,30,⟨30158,437620,2391,125424,(-218807),0,0⟩⟩,
    ⟨98,30,⟨16823,437620,996,133491,(-218807),0,0⟩⟩,
    ⟨99,30,⟨394,437620,0,141956,(-218807),0,0⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs5_0 : startPairs info5 10 18 3 rows5 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs5_1 : startPairs info5 10 18 3 (rows5.drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs5_2 : startPairs info5 10 18 3 ((rows5.drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs5_3 : startPairs info5 10 18 3 (((rows5.drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs5_4 : startPairs info5 10 18 3 ((((rows5.drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs5_5 : startPairs info5 10 18 4 (((((rows5.drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs5_6 : startPairs info5 10 18 4 ((((((rows5.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs5_7 : startPairs info5 10 18 6 (((((((rows5.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs5_8 : allPairs info5 10 18 ((((((((rows5.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4).drop 6) = true := by decide +kernel

lemma pairs5 : allPairs info5 10 18 rows5 = true :=
  combine_pairs info5 10 18 rows5 3 pairs5_0 (combine_pairs info5 10 18 (rows5.drop 3) 3 pairs5_1 (combine_pairs info5 10 18 ((rows5.drop 3).drop 3) 3 pairs5_2 (combine_pairs info5 10 18 (((rows5.drop 3).drop 3).drop 3) 3 pairs5_3 (combine_pairs info5 10 18 ((((rows5.drop 3).drop 3).drop 3).drop 3) 3 pairs5_4 (combine_pairs info5 10 18 (((((rows5.drop 3).drop 3).drop 3).drop 3).drop 3) 4 pairs5_5 (combine_pairs info5 10 18 ((((((rows5.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) 4 pairs5_6 (combine_pairs info5 10 18 (((((((rows5.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) 6 pairs5_7 (pairs5_8))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices5 : planes5.all (priced info5 10 18 30 rows5 cols5) = true := by decide +kernel

lemma check5 : verifies info5 10 18 30 30 97 99 rows5 cols5 planes5 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs5,by decide +kernel,prices5⟩

lemma stop5 (b : Frame) (ha : b.a = 10) (he : b.E = 18) (bot : 30 ≤ b.q)
    (top : b.q ≤ 30) (nn : 0 = b.N 4) : False := by
  refine exclusion b info5 10 18 30 30 97 99 rows5 cols5 planes5 check5 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 4 → _; omega,
    Nat.zero_le _,nn.le,(by intro eq; cases eq),fun _ => nn⟩

def info6 : Info := ⟨4,0,1,false,true⟩

def rows6 : List Entry :=
  [
    ⟨1,2,⟨83272,71675,(-2970),(-16738),13395,51219,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-23215),0⟩⟩,
    ⟨1,3,⟨25120,28481,2524,(-10851),6126,40899,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,66424,486⟩⟩,
    ⟨1,4,⟨5600,(-52689),(-4892),5721,970,42667,25841,0,2716,0,0,0,0,0,0,0,0,0,0,0,0,0,38587,0,0,0,121585,0⟩⟩,
    ⟨1,5,⟨(-28128),(-39777),(-3174),3202,(-6518),23265,34915,0,5988,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨47864,108593,(-6436),(-22072),8969,54327,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-81553),0⟩⟩,
    ⟨2,2,⟨33120,38145,(-962),(-12015),7126,48135,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-66118),0⟩⟩,
    ⟨2,3,⟨(-30536),28255,2137,(-10735),(-2845),30732,0,0,2014,0,0,0,0,0,0,0,0,0,0,0,0,0,967,0,0,0,(-18528),0⟩⟩,
    ⟨2,4,⟨(-74448),39618,3192,(-11499),(-10368),12530,0,0,2876,0,0,0,0,586,0,0,0,0,0,0,0,0,0,0,0,0,49100,0⟩⟩,
    ⟨2,5,⟨(-108598),(-41054),(-2956),6275,(-15485),(-891),35683,0,652,0,0,0,0,2122,0,0,0,0,0,0,2252,0,29798,0,0,0,120359,0⟩⟩,
    ⟨2,6,⟨(-116756),(-23625),(-1979),2951,(-16853),(-6761),41058,0,2204,0,0,0,0,1520,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,1,⟨42024,72370,(-2950),(-18173),8239,49850,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-86162),0⟩⟩,
    ⟨3,2,⟨28992,16655,907,(-9686),6610,43235,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-77113),0⟩⟩,
    ⟨3,3,⟨(-84152),29127,5076,(-11583),(-12085),8097,0,0,1208,681,620,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-63416),0⟩⟩,
    ⟨3,4,⟨(-92303),30699,5351,(-10430),(-12820),(-2680),0,0,1922,0,864,0,0,494,0,0,0,0,0,0,0,0,0,0,0,0,(-8859),543⟩⟩,
    ⟨3,5,⟨(-134369),56318,5550,(-14695),(-19928),(-18286),4725,0,0,0,3418,0,0,1058,0,0,1080,0,0,0,0,0,0,0,0,0,55567,1517⟩⟩,
    ⟨3,6,⟨(-154196),(-17568),0,1969,(-25183),(-20591),43340,0,0,0,4438,0,0,1214,0,0,0,0,0,0,0,0,36251,0,0,0,139905,0⟩⟩,
    ⟨3,7,⟨(-164807),0,68,0,(-26504),(-21713),44728,0,0,0,4808,0,0,1074,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,1,⟨34672,44628,(-432),(-15002),7320,42277,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-94875),0⟩⟩,
    ⟨4,2,⟨(-9728),19451,(-253),(-7753),648,33625,0,0,0,0,374,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-76110),0⟩⟩,
    ⟨4,3,⟨(-58256),26579,3755,(-10259),(-7888),5568,0,0,814,133,660,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-65801),0⟩⟩,
    ⟨4,4,⟨(-94841),39107,3223,(-9435),(-14174),(-13950),0,0,244,0,1122,0,0,424,0,192,0,0,0,0,0,0,0,0,0,0,(-49237),0⟩⟩,
    ⟨4,5,⟨(-119652),52589,3429,(-11146),(-16710),(-29417),0,993,240,0,628,0,1105,434,0,0,826,0,0,0,0,0,0,0,0,0,(-541),318⟩⟩,
    ⟨4,6,⟨(-136970),60466,3708,(-11468),(-17259),(-40838),3266,2645,70,0,668,0,441,722,0,0,728,0,0,0,0,0,0,0,0,0,61426,470⟩⟩,
    ⟨5,1,⟨10168,34563,(-1395),(-10814),4257,19759,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-96758),0⟩⟩,
    ⟨5,2,⟨(-5288),8624,1292,(-6641),1841,11019,0,0,0,0,0,0,242,0,0,0,0,0,0,0,0,0,0,0,0,0,(-88341),0⟩⟩,
    ⟨5,3,⟨(-67906),34577,(-142),(-9105),(-5922),(-28662),0,958,34,0,612,0,0,0,0,0,0,0,0,466,0,0,0,0,0,0,(-69381),0⟩⟩,
    ⟨5,4,⟨(-85080),33620,17,(-7210),(-5740),(-48724),0,3991,0,0,478,0,0,0,0,0,0,0,148,12,0,0,0,0,0,0,(-51564),0⟩⟩,
    ⟨5,5,⟨(-102408),41654,(-908),(-7316),(-5093),(-65064),0,6658,0,0,416,0,0,0,0,262,0,0,104,0,0,0,0,0,0,0,(-35788),0⟩⟩,
    ⟨6,1,⟨21848,23263,(-1443),(-9314),5717,(-10470),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-102890),0⟩⟩,
    ⟨6,2,⟨(-67824),32017,5158,(-10644),(-9588),(-28825),0,0,0,0,384,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,(-96543),0⟩⟩,
    ⟨6,3,⟨(-67888),47646,(-1051),(-11128),(-5421),(-47198),0,0,0,0,280,0,568,0,0,1344,0,0,0,668,0,0,0,0,0,0,(-80430),0⟩⟩,
    ⟨6,4,⟨(-67876),35545,(-6043),(-6299),4679,(-79613),0,6532,0,0,0,0,332,0,0,790,0,0,0,880,0,0,0,0,0,0,(-56316),0⟩⟩,
    ⟨7,1,⟨17576,(-2132),3684,(-8847),4397,(-26850),0,0,348,0,0,0,219,0,0,0,0,0,0,0,0,0,0,0,0,0,(-122221),0⟩⟩,
    ⟨7,2,⟨(-67900),36760,2392,(-8289),(-8899),(-67851),1893,0,0,0,32,0,724,378,0,1178,0,0,0,0,0,0,0,0,0,0,(-100420),0⟩⟩,
    ⟨7,3,⟨(-67840),41196,2121,(-7595),(-7290),(-69559),4396,0,0,0,82,0,0,300,740,1534,0,0,0,0,0,0,0,0,0,0,(-81169),0⟩⟩,
    ⟨8,1,⟨(-16),1,10329,(-16048),358,(-22644),0,0,2626,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-141552),0⟩⟩,
    ⟨8,2,⟨(-67870),23213,6924,(-16264),1071,(-95541),4934,6971,2548,0,0,0,0,0,804,2146,0,0,0,0,0,0,0,0,0,0,(-107799),0⟩⟩,
    ⟨9,1,⟨(-67870),(-9353),13061,(-6450),(-6234),(-65597),0,0,736,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-136023),0⟩⟩,
    ⟨10,0,⟨(-67864),41298,11345,(-15523),(-5497),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-128656),0⟩⟩]

def cols6 : ℕ → Column
  | 3 => ⟨134353,0,0,0⟩
  | 4 => ⟨76313,2433,0,0⟩
  | 5 => ⟨47487,4240,0,0⟩
  | 6 => ⟨34882,3340,0,0⟩
  | 7 => ⟨29385,1018,0,0⟩
  | _ => ⟨23888,0,0,0⟩

def planes6 : List Ticket :=
  [
    ⟨97,30,⟨13901,309302,(-29233),(-3667),(-20298),0,252948⟩⟩,
    ⟨98,30,⟨6528,309302,(-28369),(-1834),(-20298),0,260281⟩⟩,
    ⟨99,30,⟨533,309302,(-27851),0,(-20298),0,268305⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs6_0 : startPairs info6 10 18 3 rows6 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs6_1 : startPairs info6 10 18 3 (rows6.drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs6_2 : startPairs info6 10 18 3 ((rows6.drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs6_3 : startPairs info6 10 18 3 (((rows6.drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs6_4 : startPairs info6 10 18 3 ((((rows6.drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs6_5 : startPairs info6 10 18 4 (((((rows6.drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs6_6 : startPairs info6 10 18 4 ((((((rows6.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs6_7 : startPairs info6 10 18 6 (((((((rows6.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs6_8 : allPairs info6 10 18 ((((((((rows6.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4).drop 6) = true := by decide +kernel

lemma pairs6 : allPairs info6 10 18 rows6 = true :=
  combine_pairs info6 10 18 rows6 3 pairs6_0 (combine_pairs info6 10 18 (rows6.drop 3) 3 pairs6_1 (combine_pairs info6 10 18 ((rows6.drop 3).drop 3) 3 pairs6_2 (combine_pairs info6 10 18 (((rows6.drop 3).drop 3).drop 3) 3 pairs6_3 (combine_pairs info6 10 18 ((((rows6.drop 3).drop 3).drop 3).drop 3) 3 pairs6_4 (combine_pairs info6 10 18 (((((rows6.drop 3).drop 3).drop 3).drop 3).drop 3) 4 pairs6_5 (combine_pairs info6 10 18 ((((((rows6.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) 4 pairs6_6 (combine_pairs info6 10 18 (((((((rows6.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) 6 pairs6_7 (pairs6_8))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices6 : planes6.all (priced info6 10 18 30 rows6 cols6) = true := by decide +kernel

lemma check6 : verifies info6 10 18 30 30 97 99 rows6 cols6 planes6 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs6,by decide +kernel,prices6⟩

lemma stop6 (b : Frame) (ha : b.a = 10) (he : b.E = 18) (bot : 30 ≤ b.q)
    (top : b.q ≤ 30) (nn : 1 = b.N 4) : False := by
  refine exclusion b info6 10 18 30 30 97 99 rows6 cols6 planes6 check6 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 4 → _; omega,
    Nat.zero_le _,nn.le,(by intro eq; cases eq),fun _ => nn⟩

def info7 : Info := ⟨4,0,2,false,true⟩

def rows7 : List Entry :=
  [
    ⟨1,2,⟨24190,35271,(-334),(-8923),2756,20272,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-19229),0⟩⟩,
    ⟨1,3,⟨26974,32414,334,(-8262),3104,15726,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9312,0⟩⟩,
    ⟨1,4,⟨2214,(-18302),(-1652),982,(-3087),12725,4404,0,3096,0,0,0,0,0,0,0,0,0,0,0,0,0,10551,0,0,0,19118,0⟩⟩,
    ⟨1,5,⟨2142,3641,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,249846,0⟩⟩,
    ⟨2,1,⟨30982,52046,(-1479),(-12031),3605,21866,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-32950),0⟩⟩,
    ⟨2,2,⟨2510,16986,2671,(-8028),(-830),19071,0,0,876,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-32103),0⟩⟩,
    ⟨2,3,⟨(-33762),19295,3044,(-7280),(-7600),6916,0,0,1284,0,0,0,0,914,0,0,0,0,0,0,0,0,0,0,0,0,(-8751),1229⟩⟩,
    ⟨2,4,⟨(-20330),21086,2390,(-6465),(-4359),3366,5323,0,1534,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,18379,0⟩⟩,
    ⟨2,5,⟨(-46481),(-11444),0,0,(-9556),(-4667),11463,0,1794,0,0,0,0,842,0,0,0,0,0,0,0,0,7574,0,0,0,25844,0⟩⟩,
    ⟨2,6,⟨2142,10079,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,336293,0⟩⟩,
    ⟨3,1,⟨30582,33988,(-5),(-9944),3555,19116,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-38234),0⟩⟩,
    ⟨3,2,⟨18990,11685,1349,(-6022),2106,16092,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-33440),0⟩⟩,
    ⟨3,3,⟨(-26298),12606,2599,(-5367),(-5711),3537,0,0,120,303,824,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-26853),0⟩⟩,
    ⟨3,4,⟨(-33866),17553,2791,(-5487),(-6611),(-3599),0,0,554,0,572,0,0,328,0,0,0,0,0,0,0,0,0,0,0,0,(-12566),0⟩⟩,
    ⟨3,5,⟨(-40154),24399,2730,(-5853),(-7363),(-6410),4989,0,548,0,646,0,0,294,0,0,0,0,0,0,0,0,0,0,0,0,15724,135⟩⟩,
    ⟨3,6,⟨(-66949),15,927,(-1726),(-13324),(-11902),12632,0,550,0,2390,0,0,514,0,0,160,0,0,0,0,0,9950,0,0,0,30761,0⟩⟩,
    ⟨3,7,⟨2142,18007,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,442074,0⟩⟩,
    ⟨4,1,⟨31838,15800,1738,(-8122),3712,15760,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-42797),0⟩⟩,
    ⟨4,2,⟨11118,4552,723,(-3717),966,13580,0,0,0,0,52,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-37132),0⟩⟩,
    ⟨4,3,⟨(-10890),9823,2202,(-4843),(-3065),2042,0,0,242,123,152,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-29329),0⟩⟩,
    ⟨4,4,⟨(-27586),16127,1858,(-4464),(-5886),(-5603),0,0,0,0,688,0,0,42,0,62,0,0,0,0,0,0,0,0,0,0,(-23598),0⟩⟩,
    ⟨4,5,⟨(-46194),27013,2270,(-5744),(-9110),(-12064),797,0,60,0,294,0,504,306,0,0,326,0,0,0,0,0,0,0,0,0,(-8228),27⟩⟩,
    ⟨4,6,⟨(-40185),33257,972,(-4920),(-7321),(-9595),7511,0,116,0,78,0,840,0,0,0,0,0,0,0,64,0,0,0,0,0,29982,0⟩⟩,
    ⟨5,1,⟨29254,7226,1781,(-6525),3389,11846,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-45625),0⟩⟩,
    ⟨5,2,⟨11678,4883,736,(-3810),928,5996,0,0,0,0,44,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-38801),0⟩⟩,
    ⟨5,3,⟨(-14970),12163,770,(-4749),(-2609),(-10559),0,0,0,0,310,0,0,0,0,0,0,0,0,278,0,0,0,0,0,0,(-35955),0⟩⟩,
    ⟨5,4,⟨(-23628),14811,1194,(-3978),(-3719),(-15296),0,992,0,0,228,0,0,52,0,0,0,0,30,0,0,0,0,0,0,0,(-26541),0⟩⟩,
    ⟨5,5,⟨(-35755),18169,271,(-3962),(-2233),(-31886),1594,3340,0,0,192,0,0,0,0,174,0,0,48,0,0,0,0,0,0,0,(-18218),0⟩⟩,
    ⟨6,1,⟨32334,(-1956),2133,(-5308),3774,712,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-48293),0⟩⟩,
    ⟨6,2,⟨6606,8905,126,(-3459),178,(-8272),0,0,0,0,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-38186),0⟩⟩,
    ⟨6,3,⟨(-15024),18732,(-338),(-4342),(-2031),(-19189),0,0,78,0,58,0,297,0,0,0,0,0,0,342,0,0,0,0,0,0,(-34194),0⟩⟩,
    ⟨6,4,⟨(-14970),10853,(-1926),(-2296),1889,(-31305),0,2664,0,0,0,0,82,0,0,0,0,0,0,382,0,0,0,0,0,0,(-27909),0⟩⟩,
    ⟨7,1,⟨30182,(-2565),557,(-3768),3505,(-11506),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-48203),0⟩⟩,
    ⟨7,2,⟨1598,11195,(-207),(-2906),(-476),(-21431),0,0,0,0,0,0,204,0,0,0,0,0,0,0,0,0,0,0,0,0,(-41305),0⟩⟩,
    ⟨7,3,⟨(-14858),17569,922,(-2958),(-3155),(-25958),437,0,0,0,2,0,52,128,250,0,0,0,0,0,0,0,0,0,0,0,(-36144),0⟩⟩,
    ⟨8,1,⟨6518,(-1),1851,(-3549),177,(-13786),0,0,370,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-43950),0⟩⟩,
    ⟨8,2,⟨(-14986),24923,138,(-3349),(-2265),(-59863),7051,0,124,0,0,0,0,0,709,0,0,0,0,0,0,832,0,0,0,0,(-41386),0⟩⟩,
    ⟨9,1,⟨(-14994),890,3457,(-2276),(-2142),(-17954),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-42182),0⟩⟩,
    ⟨10,0,⟨(-14994),(-38905),14707,(-4172),(-2142),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-80944),0⟩⟩]

def cols7 : ℕ → Column
  | 3 => ⟨51623,0,0,0⟩
  | 4 => ⟨21486,1893,0,0⟩
  | 5 => ⟨7478,2893,0,0⟩
  | 6 => ⟨2142,2160,0,0⟩
  | 7 => ⟨0,787,0,0⟩
  | _ => ⟨(-2142),0,0,0⟩

def planes7 : List Ticket :=
  [
    ⟨97,30,⟨22139,150550,107,(-677),(-23648),0,218305⟩⟩,
    ⟨98,30,⟨21779,150550,0,0,(-23648),0,221223⟩⟩,
    ⟨99,30,⟨21419,150550,(-107),677,(-23648),0,224034⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs7_0 : startPairs info7 10 18 3 rows7 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs7_1 : startPairs info7 10 18 3 (rows7.drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs7_2 : startPairs info7 10 18 3 ((rows7.drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs7_3 : startPairs info7 10 18 3 (((rows7.drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs7_4 : startPairs info7 10 18 3 ((((rows7.drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs7_5 : startPairs info7 10 18 4 (((((rows7.drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs7_6 : startPairs info7 10 18 4 ((((((rows7.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs7_7 : startPairs info7 10 18 6 (((((((rows7.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs7_8 : allPairs info7 10 18 ((((((((rows7.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4).drop 6) = true := by decide +kernel

lemma pairs7 : allPairs info7 10 18 rows7 = true :=
  combine_pairs info7 10 18 rows7 3 pairs7_0 (combine_pairs info7 10 18 (rows7.drop 3) 3 pairs7_1 (combine_pairs info7 10 18 ((rows7.drop 3).drop 3) 3 pairs7_2 (combine_pairs info7 10 18 (((rows7.drop 3).drop 3).drop 3) 3 pairs7_3 (combine_pairs info7 10 18 ((((rows7.drop 3).drop 3).drop 3).drop 3) 3 pairs7_4 (combine_pairs info7 10 18 (((((rows7.drop 3).drop 3).drop 3).drop 3).drop 3) 4 pairs7_5 (combine_pairs info7 10 18 ((((((rows7.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) 4 pairs7_6 (combine_pairs info7 10 18 (((((((rows7.drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) 6 pairs7_7 (pairs7_8))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices7 : planes7.all (priced info7 10 18 30 rows7 cols7) = true := by decide +kernel

lemma check7 : verifies info7 10 18 30 30 97 99 rows7 cols7 planes7 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs7,by decide +kernel,prices7⟩

lemma stop7 (b : Frame) (ha : b.a = 10) (he : b.E = 18) (bot : 30 ≤ b.q)
    (top : b.q ≤ 30) (nn : 2 = b.N 4) : False := by
  refine exclusion b info7 10 18 30 30 97 99 rows7 cols7 planes7 check7 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 4 → _; omega,
    Nat.zero_le _,nn.le,(by intro eq; cases eq),fun _ => nn⟩

def info8 : Info := ⟨5,0,0,false,true⟩

def rows8 : List Entry :=
  [
    ⟨1,2,⟨153612,58527,4616,(-20137),18887,29837,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-68588),0⟩⟩,
    ⟨1,3,⟨62300,32973,5840,(-15552),6941,23263,0,0,532,0,0,0,0,0,0,0,0,0,0,0,0,0,12351,0,0,0,(-30472),0⟩⟩,
    ⟨1,4,⟨(-4),(-3),0,0,(-315),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-25331),0⟩⟩,
    ⟨1,5,⟨(-4),(-126),0,0,(-315),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-29845),0⟩⟩,
    ⟨1,6,⟨2516,(-2),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-36252),0⟩⟩,
    ⟨2,1,⟨63564,109019,2395,(-27516),7631,24101,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-78810),0⟩⟩,
    ⟨2,2,⟨43212,53514,3630,(-16974),5087,20101,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-58052),0⟩⟩,
    ⟨2,3,⟨(-40692),44505,3191,(-13090),(-8487),12145,0,0,3086,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-37570),0⟩⟩,
    ⟨2,4,⟨(-89740),29668,6466,(-11670),(-18550),(-2428),3740,0,2274,0,0,0,0,2372,0,0,0,0,0,0,0,0,4085,0,0,0,(-18744),0⟩⟩,
    ⟨2,5,⟨(-4),(-1034),0,0,(-315),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-30476),0⟩⟩,
    ⟨2,6,⟨(-4),(-831),0,0,(-315),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-34990),0⟩⟩,
    ⟨2,7,⟨(-4),(-3),0,0,(-315),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-39504),0⟩⟩,
    ⟨3,1,⟨73076,48458,10010,(-22516),8820,19733,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-89140),0⟩⟩,
    ⟨3,2,⟨45324,37584,4495,(-14800),5351,18762,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-57031),0⟩⟩,
    ⟨3,3,⟨(-516),22445,1462,(-7770),(-1219),18567,0,0,840,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-29037),0⟩⟩,
    ⟨3,4,⟨(-74763),32118,3212,(-7636),(-14459),(-7568),0,0,928,0,0,0,0,1246,0,0,0,0,0,0,0,0,0,0,0,0,(-22492),0⟩⟩,
    ⟨3,5,⟨(-97326),42818,3321,(-9144),(-18332),(-18292),4650,0,0,0,2508,0,0,1124,0,0,164,0,0,0,0,0,5499,0,0,0,(-8013),0⟩⟩,
    ⟨3,6,⟨(-4),(-2),0,0,(-315),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-35621),0⟩⟩,
    ⟨3,7,⟨(-4),8,0,0,(-315),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-40135),0⟩⟩,
    ⟨4,1,⟨46116,45786,6694,(-18357),5450,14269,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-69329),0⟩⟩,
    ⟨4,2,⟨33716,15934,2161,(-8215),3786,26279,0,0,0,0,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-37261),0⟩⟩,
    ⟨4,3,⟨1308,12830,2192,(-6504),(-1303),16249,0,0,1152,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-28333),0⟩⟩,
    ⟨4,4,⟨(-44868),25105,1785,(-5930),(-8147),(-9937),139,794,658,0,216,0,364,246,0,0,0,0,0,0,0,0,0,0,0,0,(-14986),0⟩⟩,
    ⟨4,5,⟨(-75525),37345,635,(-5511),(-11002),(-36522),3702,2346,308,0,0,0,953,308,0,0,0,0,0,0,0,0,0,0,0,0,(-6971),0⟩⟩,
    ⟨4,6,⟨(-97326),63762,1688,(-11564),(-18107),(-32199),4332,457,0,0,814,0,1839,250,0,0,1172,0,0,0,0,0,1929,0,0,0,(-4102),0⟩⟩,
    ⟨5,1,⟨55100,30397,4130,(-13902),6573,15298,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-58667),0⟩⟩,
    ⟨5,2,⟨19644,11779,449,(-4657),2141,5472,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-19936),0⟩⟩,
    ⟨5,3,⟨(-54),17044,79,(-5515),(-1008),(-2382),0,0,602,0,150,0,0,0,0,0,0,0,136,0,0,0,0,0,0,0,(-20154),0⟩⟩,
    ⟨5,4,⟨(-31908),20797,(-328),(-3712),(-3571),(-26901),0,2417,0,0,272,0,0,0,0,32,0,0,14,0,0,0,0,0,0,0,(-11605),0⟩⟩,
    ⟨5,5,⟨(-53772),26651,(-554),(-3492),(-4939),(-41875),2216,4113,0,0,246,0,0,76,0,0,0,0,0,0,0,0,0,0,0,0,(-4267),0⟩⟩,
    ⟨6,1,⟨48940,21932,593,(-9113),5803,5738,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-40682),0⟩⟩,
    ⟨6,2,⟨6268,589,973,(-1656),(-211),(-8560),0,0,0,0,68,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-17625),0⟩⟩,
    ⟨6,3,⟨60,3801,(-3032),(-3804),5991,(-47184),0,3148,624,0,16,0,0,0,0,394,0,0,420,570,0,0,0,0,0,0,(-41078),0⟩⟩,
    ⟨6,4,⟨(-10127),15853,(-4719),(-2525),5223,(-53616),0,4556,0,0,10,0,0,0,0,410,0,0,330,282,0,0,0,0,0,0,(-26349),0⟩⟩,
    ⟨7,1,⟨25540,(-4),487,(-2396),2878,(-28072),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-43881),0⟩⟩,
    ⟨7,2,⟨76,(-4652),1816,(-247),(-1975),(-29015),0,0,202,0,12,0,0,184,0,0,0,0,0,0,0,0,0,0,0,0,(-33336),0⟩⟩,
    ⟨7,3,⟨(-4),(-383),(-1789),(-44),3536,(-45149),0,3199,0,0,0,0,0,0,0,0,0,0,316,112,0,0,0,0,0,0,(-30948),0⟩⟩,
    ⟨8,1,⟨(-4),(-44466),5708,5374,(-315),(-52146),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-69413),0⟩⟩,
    ⟨8,2,⟨(-4),(-15692),3059,2279,(-315),(-53246),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-56769),0⟩⟩,
    ⟨9,1,⟨(-4),(-68561),7680,9116,(-315),(-59708),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-84130),0⟩⟩,
    ⟨10,0,⟨(-10134),(-37915),25323,(-10753),(-1762),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-78877),0⟩⟩]

def cols8 : ℕ → Column
  | 3 => ⟨86334,0,0,0⟩
  | 4 => ⟨38891,1993,0,0⟩
  | 5 => ⟨7292,6739,0,0⟩
  | 6 => ⟨(-438),5517,0,0⟩
  | 7 => ⟨(-2200),2804,0,0⟩
  | _ => ⟨(-2516),0,0,0⟩

def planes8 : List Ticket :=
  [
    ⟨97,31,⟨(-6265),248784,0,(-4514),(-38056),0,0⟩⟩,
    ⟨98,31,⟨(-3235),248784,(-503),(-4116),(-38056),0,0⟩⟩,
    ⟨99,31,⟨648,248784,(-1006),(-3844),(-38056),0,0⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs8_0 : startPairs info8 10 18 3 rows8 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs8_1 : startPairs info8 10 18 3 (rows8.drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs8_2 : startPairs info8 10 18 3 ((rows8.drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs8_3 : startPairs info8 10 18 3 (((rows8.drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs8_4 : startPairs info8 10 18 3 ((((rows8.drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs8_5 : startPairs info8 10 18 3 (((((rows8.drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs8_6 : startPairs info8 10 18 4 ((((((rows8.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs8_7 : startPairs info8 10 18 4 (((((((rows8.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs8_8 : startPairs info8 10 18 7 ((((((((rows8.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs8_9 : allPairs info8 10 18 (((((((((rows8.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4).drop 7) = true := by decide +kernel

lemma pairs8 : allPairs info8 10 18 rows8 = true :=
  combine_pairs info8 10 18 rows8 3 pairs8_0 (combine_pairs info8 10 18 (rows8.drop 3) 3 pairs8_1 (combine_pairs info8 10 18 ((rows8.drop 3).drop 3) 3 pairs8_2 (combine_pairs info8 10 18 (((rows8.drop 3).drop 3).drop 3) 3 pairs8_3 (combine_pairs info8 10 18 ((((rows8.drop 3).drop 3).drop 3).drop 3) 3 pairs8_4 (combine_pairs info8 10 18 (((((rows8.drop 3).drop 3).drop 3).drop 3).drop 3) 3 pairs8_5 (combine_pairs info8 10 18 ((((((rows8.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) 4 pairs8_6 (combine_pairs info8 10 18 (((((((rows8.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) 4 pairs8_7 (combine_pairs info8 10 18 ((((((((rows8.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) 7 pairs8_8 (pairs8_9)))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices8 : planes8.all (priced info8 10 18 31 rows8 cols8) = true := by decide +kernel

lemma check8 : verifies info8 10 18 31 31 97 99 rows8 cols8 planes8 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs8,by decide +kernel,prices8⟩

lemma stop8 (b : Frame) (ha : b.a = 10) (he : b.E = 18) (bot : 31 ≤ b.q)
    (top : b.q ≤ 31) (nn : 0 = b.N 5) : False := by
  refine exclusion b info8 10 18 31 31 97 99 rows8 cols8 planes8 check8 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 5 → _; omega,
    Nat.zero_le _,nn.le,(by intro eq; cases eq),fun _ => nn⟩

def info9 : Info := ⟨5,0,1,false,true⟩

def rows9 : List Entry :=
  [
    ⟨1,2,⟨(-8),(-25789),(-3213),14502,0,425997,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-8513),0⟩⟩,
    ⟨1,3,⟨513304,93264,(-11841),(-25143),64164,429086,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,170332,0⟩⟩,
    ⟨1,4,⟨(-675696),(-173935),32593,(-35652),(-142515),311738,127399,0,58054,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,444293,87566⟩⟩,
    ⟨1,5,⟨(-916248),(-14299),48095,(-83922),(-203320),125648,206612,0,88790,0,0,0,0,0,0,0,0,0,0,0,0,0,194324,0,0,0,960222,0⟩⟩,
    ⟨1,6,⟨(-246664),0,67692,(-129420),(-154454),110117,294156,0,123622,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨(-8),14535,(-13759),12984,0,497910,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-176154),0⟩⟩,
    ⟨2,2,⟨(-8),(-2),(-12982),12984,0,429404,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-167515),0⟩⟩,
    ⟨2,3,⟨(-131120),238050,(-15585),(-43997),(-33313),327158,0,0,16924,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-9732),0⟩⟩,
    ⟨2,4,⟨(-753936),151710,26411,(-49041),(-146943),88640,0,0,26514,0,0,0,0,13094,0,0,0,0,0,0,0,0,0,0,0,0,168424,0⟩⟩,
    ⟨2,5,⟨(-835120),(-69138),72278,(-89646),(-184767),(-26327),260271,0,39614,0,0,0,0,20382,0,0,0,0,0,0,15755,0,0,0,0,0,493854,98456⟩⟩,
    ⟨2,6,⟨(-1362837),7009,94925,(-106533),(-265678),(-169720),283465,0,27888,0,0,0,0,30658,0,0,1854,0,0,0,0,0,224824,0,0,0,1063722,0⟩⟩,
    ⟨2,7,⟨(-1565911),336143,115186,(-166694),(-311430),(-296484),307652,0,54872,0,0,18496,0,25334,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,1,⟨40840,28841,(-18464),30717,5106,427445,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-115975),0⟩⟩,
    ⟨3,2,⟨114336,52976,(-24310),9978,14293,427795,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-149056),0⟩⟩,
    ⟨3,3,⟨(-166080),98198,(-3315),(-22355),(-37441),242359,0,0,11940,0,4742,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-224436),0⟩⟩,
    ⟨3,4,⟨(-672800),123701,24571,(-32252),(-129973),(-8772),2249,0,17588,0,2432,0,0,8618,0,0,0,0,0,0,0,0,0,0,0,0,(-24384),0⟩⟩,
    ⟨3,5,⟨(-1078810),219660,27827,(-40711),(-200803),(-176192),31380,0,0,0,28292,0,0,11462,0,0,2526,0,0,0,0,0,35192,0,0,0,208602,0⟩⟩,
    ⟨3,6,⟨(-1241189),156327,90260,(-113927),(-179212),(-440534),272550,4211,0,0,37544,15976,0,0,0,0,16520,0,0,0,0,0,0,0,0,0,639187,116437⟩⟩,
    ⟨3,7,⟨(-1403542),233216,80893,(-115782),(-248481),(-281485),272512,0,0,0,22968,0,0,13790,3012,0,0,0,0,0,0,0,248536,0,0,0,0,0⟩⟩,
    ⟨4,1,⟨33864,29588,(-14724),29308,4234,304131,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-85403),0⟩⟩,
    ⟨4,2,⟨67024,279921,(-37588),(-23062),3927,297965,0,0,0,0,1484,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-137143),0⟩⟩,
    ⟨4,3,⟨(-89832),155010,2108,(-38806),(-28596),144913,0,0,13696,0,1224,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-193215),0⟩⟩,
    ⟨4,4,⟨(-649106),212640,14234,(-37066),(-128543),(-95179),3676,0,3704,0,9626,0,0,4132,0,2730,0,0,0,0,0,0,0,0,0,0,(-223353),0⟩⟩,
    ⟨4,5,⟨(-916444),230543,17444,(-37143),(-145902),(-369362),23578,19015,1262,0,6092,0,5752,4994,0,0,5006,0,0,0,0,0,0,0,0,0,(-30283),0⟩⟩,
    ⟨4,6,⟨(-1078810),226561,(-2472),(-26697),(-94685),(-722301),46152,72996,0,0,10072,0,0,0,0,0,3186,0,0,0,0,0,0,0,0,0,223379,0⟩⟩,
    ⟨5,1,⟨24672,29063,(-8515),29246,3085,16880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-48526),0⟩⟩,
    ⟨5,2,⟨86696,135744,(-29848),6748,5922,70943,0,0,0,0,0,0,2458,0,0,0,0,0,0,0,0,0,0,0,0,0,(-94192),0⟩⟩,
    ⟨5,3,⟨(-429389),314347,(-24681),(-36328),(-51275),(-290030),0,22923,2566,0,4398,0,0,0,0,0,0,0,0,1686,0,0,0,0,0,0,(-165896),0⟩⟩,
    ⟨5,4,⟨(-591677),191864,(-16248),(-13995),(-44998),(-511478),0,49526,0,0,3408,0,0,0,0,0,0,0,222,0,0,0,0,0,0,0,(-163425),0⟩⟩,
    ⟨5,5,⟨(-754097),174722,(-12758),(-15299),(-44774),(-663697),15605,67772,0,0,2928,0,0,276,0,0,0,0,594,0,0,0,0,0,0,0,(-239657),0⟩⟩,
    ⟨6,1,⟨155744,146955,(-34193),19267,19469,(-99436),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,52749,0⟩⟩,
    ⟨6,2,⟨(-416152),401563,(-35705),(-25280),(-41852),(-447874),0,31172,1978,0,1128,0,4330,0,0,0,0,0,0,228,192,0,0,0,0,0,(-11782),0⟩⟩,
    ⟨6,3,⟨(-429389),330187,(-61440),(-26410),21568,(-754047),0,62562,1392,0,882,0,0,0,0,0,0,1178,0,3956,0,0,0,0,0,0,(-76203),0⟩⟩,
    ⟨6,4,⟨(-429344),215593,(-67824),(-10645),59541,(-861952),0,93998,0,0,0,0,0,0,0,66,0,0,0,4786,0,0,0,0,0,0,(-184533),0⟩⟩,
    ⟨7,1,⟨181664,374928,(-30212),(-44134),11937,(-176804),0,0,10772,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,110023,0⟩⟩,
    ⟨7,2,⟨(-429352),373116,(-54036),(-6714),7462,(-851281),0,64630,576,0,0,0,1462,0,0,0,0,0,0,0,0,0,0,0,0,0,58737,0⟩⟩,
    ⟨7,3,⟨(-429359),389534,(-45290),(-4244),(-2487),(-798297),4570,51182,0,0,0,260,0,0,4505,0,0,0,0,0,0,5196,0,0,0,0,(-27406),0⟩⟩,
    ⟨8,1,⟨266984,267775,303,(-61204),18030,(-426154),0,0,15344,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-70695),0⟩⟩,
    ⟨8,2,⟨(-429371),549037,(-33742),(-59565),(-12800),(-948111),0,58547,8360,0,0,0,4658,0,0,0,0,0,0,0,4946,0,0,0,0,0,(-51116),0⟩⟩,
    ⟨9,1,⟨(-429359),(-2),104251,(-4845),(-60561),(-480350),0,0,6892,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨10,0,⟨212576,81448,(-9148),6763,26573,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,135400,0⟩⟩]

def cols9 : ℕ → Column
  | 3 => ⟨1109348,0,0,0⟩
  | 4 => ⟨478633,37674,0,0⟩
  | 5 => ⟨219670,45256,0,0⟩
  | 6 => ⟨107345,31890,0,0⟩
  | 7 => ⟨53677,10144,0,0⟩
  | _ => ⟨8,0,0,0⟩

def planes9 : List Ticket :=
  [
    ⟨97,31,⟨2801093,3106158,(-28422),(-705267),(-443728),0,118471⟩⟩,
    ⟨98,31,⟨2651054,3106158,(-12692),(-679248),(-443728),0,55654⟩⟩,
    ⟨99,31,⟨2525315,3106158,0,(-656265),(-443728),0,0⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs9_0 : startPairs info9 10 18 3 rows9 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs9_1 : startPairs info9 10 18 3 (rows9.drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs9_2 : startPairs info9 10 18 3 ((rows9.drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs9_3 : startPairs info9 10 18 3 (((rows9.drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs9_4 : startPairs info9 10 18 3 ((((rows9.drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs9_5 : startPairs info9 10 18 3 (((((rows9.drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs9_6 : startPairs info9 10 18 4 ((((((rows9.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs9_7 : startPairs info9 10 18 4 (((((((rows9.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs9_8 : startPairs info9 10 18 7 ((((((((rows9.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs9_9 : allPairs info9 10 18 (((((((((rows9.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4).drop 7) = true := by decide +kernel

lemma pairs9 : allPairs info9 10 18 rows9 = true :=
  combine_pairs info9 10 18 rows9 3 pairs9_0 (combine_pairs info9 10 18 (rows9.drop 3) 3 pairs9_1 (combine_pairs info9 10 18 ((rows9.drop 3).drop 3) 3 pairs9_2 (combine_pairs info9 10 18 (((rows9.drop 3).drop 3).drop 3) 3 pairs9_3 (combine_pairs info9 10 18 ((((rows9.drop 3).drop 3).drop 3).drop 3) 3 pairs9_4 (combine_pairs info9 10 18 (((((rows9.drop 3).drop 3).drop 3).drop 3).drop 3) 3 pairs9_5 (combine_pairs info9 10 18 ((((((rows9.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) 4 pairs9_6 (combine_pairs info9 10 18 (((((((rows9.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) 4 pairs9_7 (combine_pairs info9 10 18 ((((((((rows9.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) 7 pairs9_8 (pairs9_9)))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices9 : planes9.all (priced info9 10 18 31 rows9 cols9) = true := by decide +kernel

lemma check9 : verifies info9 10 18 31 31 97 99 rows9 cols9 planes9 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs9,by decide +kernel,prices9⟩

lemma stop9 (b : Frame) (ha : b.a = 10) (he : b.E = 18) (bot : 31 ≤ b.q)
    (top : b.q ≤ 31) (nn : 1 = b.N 5) : False := by
  refine exclusion b info9 10 18 31 31 97 99 rows9 cols9 planes9 check9 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 5 → _; omega,
    Nat.zero_le _,nn.le,(by intro eq; cases eq),fun _ => nn⟩

def info10 : Info := ⟨5,0,2,false,true⟩

def rows10 : List Entry :=
  [
    ⟨1,2,⟨90650,496243,55587,(-185221),31789,216807,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-392116),0⟩⟩,
    ⟨1,3,⟨(-47862),446924,33176,(-153924),12871,191330,0,0,1604,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-199123),0⟩⟩,
    ⟨1,4,⟨(-225374),(-144564),11281,0,(-22420),114997,16994,0,14706,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25985,17751⟩⟩,
    ⟨1,5,⟨(-244542),100378,(-29535),(-13922),(-41744),86566,32586,0,31634,0,0,0,0,0,0,0,0,0,0,0,0,0,50674,0,0,0,309179,0⟩⟩,
    ⟨1,6,⟨(-163662),209081,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3747155,0⟩⟩,
    ⟨2,1,⟨69634,334657,77292,(-166315),29162,264718,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-569270),0⟩⟩,
    ⟨2,2,⟨(-26102),93308,77984,(-119525),15125,287664,0,0,2070,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-436813),0⟩⟩,
    ⟨2,3,⟨(-375838),317563,54993,(-133822),(-39954),79707,0,0,13432,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-253169),0⟩⟩,
    ⟨2,4,⟨(-534299),500523,18286,(-131629),(-74067),20931,0,0,6892,0,0,0,0,9640,0,0,0,0,0,0,0,0,0,0,0,0,(-32000),1792⟩⟩,
    ⟨2,5,⟨(-478998),(-130678),(-13684),36561,(-59961),(-15530),52109,0,10412,0,0,0,0,5066,0,0,0,0,0,0,0,0,0,0,0,0,202310,18382⟩⟩,
    ⟨2,6,⟨(-571555),137255,(-45442),12325,(-85149),(-37763),76087,0,17760,0,0,0,0,7664,0,0,0,0,0,0,0,0,49160,0,0,0,491458,0⟩⟩,
    ⟨2,7,⟨(-163662),322424,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5294478,0⟩⟩,
    ⟨3,1,⟨115906,(-5),100933,(-115394),34946,192956,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-575758),0⟩⟩,
    ⟨3,2,⟨(-41814),(-18061),72475,(-82298),15231,158863,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-421457),0⟩⟩,
    ⟨3,3,⟨(-252542),108652,46792,(-79006),(-18222),82573,0,0,5902,127,702,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-271312),0⟩⟩,
    ⟨3,4,⟨(-414262),316007,13268,(-81976),(-48579),(-2274),0,0,5792,0,1682,0,0,3260,0,0,0,0,0,0,0,0,0,0,0,0,(-73861),0⟩⟩,
    ⟨3,5,⟨(-540452),527228,(-23946),(-85412),(-70600),(-57706),10574,0,0,0,12254,0,0,3526,0,0,1006,0,0,0,0,0,0,0,0,0,142803,6712⟩⟩,
    ⟨3,6,⟨(-622320),8,(-46413),45041,(-82780),(-93819),67303,0,0,0,14548,0,0,4928,0,0,6444,0,0,0,0,0,0,0,0,0,381709,26960⟩⟩,
    ⟨3,7,⟨(-680629),203973,(-81836),50165,(-98037),(-87872),77318,0,2930,0,15812,0,0,3884,0,0,0,0,0,0,0,0,69092,0,0,0,670990,0⟩⟩,
    ⟨4,1,⟨50530,(-251859),107556,(-62841),26774,158863,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-573686),0⟩⟩,
    ⟨4,2,⟨(-79166),(-235737),75864,(-33421),9428,121605,0,0,0,0,378,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-438926),0⟩⟩,
    ⟨4,3,⟨(-202054),(-44589),43911,(-39055),(-10727),50983,0,0,3762,117,488,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-269505),0⟩⟩,
    ⟨4,4,⟨(-402333),176321,9179,(-42759),(-46181),(-40465),0,0,328,0,3290,0,0,1912,0,1864,0,0,0,0,0,0,0,0,0,0,(-112980),0⟩⟩,
    ⟨4,5,⟨(-501622),366882,(-28843),(-40481),(-53220),(-139371),9140,7291,0,0,1842,0,1389,2424,0,0,1294,0,0,0,0,0,0,0,0,0,92761,0⟩⟩,
    ⟨4,6,⟨(-561942),543502,(-63754),(-33723),(-51272),(-196960),19319,12194,0,0,1322,956,0,1914,1475,0,0,0,0,0,0,0,1311,0,0,0,316363,0⟩⟩,
    ⟨5,1,⟨(-31830),(-486047),113954,(-9334),16479,58504,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-554319),0⟩⟩,
    ⟨5,2,⟨(-124334),(-397856),74449,12808,4364,25115,0,0,0,0,92,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-410043),0⟩⟩,
    ⟨5,3,⟨(-317054),(-146132),38065,(-2922),(-19458),(-97296),0,7872,918,0,1548,0,0,0,0,0,0,0,0,410,0,0,0,0,0,0,(-270971),0⟩⟩,
    ⟨5,4,⟨(-381028),4958,(-1018),4368,(-15228),(-192788),0,18686,0,0,1176,0,0,0,0,0,0,0,146,0,0,0,0,0,0,0,(-102583),0⟩⟩,
    ⟨5,5,⟨(-441260),180597,(-38420),4888,(-16333),(-243524),5656,25087,0,0,1094,0,0,64,0,0,0,0,204,0,0,0,0,0,0,0,49683,0⟩⟩,
    ⟨6,1,⟨31282,(-697282),114979,34017,24368,20922,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-544655),0⟩⟩,
    ⟨6,2,⟨(-164182),(-490872),69972,45141,(-4425),(-46515),0,0,0,0,436,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-381450),0⟩⟩,
    ⟨6,3,⟨(-317086),(-290986),29251,36339,(-2122),(-219017),0,15572,1090,0,498,0,0,0,0,1522,0,0,0,1508,0,0,0,0,0,0,(-243108),0⟩⟩,
    ⟨6,4,⟨(-320690),(-142353),(-26796),43591,30365,(-345157),0,37259,0,0,0,0,0,0,0,30,0,0,0,3192,0,0,0,0,0,0,(-99425),0⟩⟩,
    ⟨7,1,⟨(-6998),(-873213),106253,86665,19583,(-71086),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-503912),0⟩⟩,
    ⟨7,2,⟨(-317162),(-568174),74633,74876,(-27640),(-223989),10930,5122,1222,0,0,0,1171,1430,0,0,0,0,0,0,672,0,0,0,0,0,(-368769),0⟩⟩,
    ⟨7,3,⟨(-317134),(-432579),34278,89207,(-9031),(-274483),0,8763,0,0,0,808,0,0,1685,1390,0,0,0,0,0,4293,0,0,0,0,(-227454),0⟩⟩,
    ⟨8,1,⟨(-317126),(-962493),138851,110020,(-23995),(-106422),0,0,4812,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-460240),0⟩⟩,
    ⟨8,2,⟨(-317126),(-731226),83323,108901,(-13465),(-460557),67466,10386,4668,0,0,0,0,0,3986,0,0,0,0,0,0,4735,0,0,0,0,(-359687),0⟩⟩,
    ⟨9,1,⟨(-317134),(-1172662),130027,175075,(-19184),(-156601),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-426983),0⟩⟩,
    ⟨10,0,⟨(-320683),(-1526841),217723,179086,(-19691),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-670100),0⟩⟩]

def cols10 : ℕ → Column
  | 3 => ⟨572818,0,0,0⟩
  | 4 => ⟨353694,9395,0,0⟩
  | 5 => ⟨246403,16002,0,0⟩
  | 6 => ⟨202538,12086,0,0⟩
  | 7 => ⟨182846,4047,0,0⟩
  | _ => ⟨163662,0,0,0⟩

def planes10 : List Ticket :=
  [
    ⟨97,31,⟨292,1145640,(-10032),(-174906),0,0,33216⟩⟩,
    ⟨98,31,⟨112440,1145640,(-4013),(-206208),0,0,14601⟩⟩,
    ⟨99,31,⟨232794,1145640,0,(-237509),0,0,0⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs10_0 : startPairs info10 10 18 3 rows10 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs10_1 : startPairs info10 10 18 3 (rows10.drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs10_2 : startPairs info10 10 18 3 ((rows10.drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs10_3 : startPairs info10 10 18 3 (((rows10.drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs10_4 : startPairs info10 10 18 3 ((((rows10.drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs10_5 : startPairs info10 10 18 3 (((((rows10.drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs10_6 : startPairs info10 10 18 4 ((((((rows10.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs10_7 : startPairs info10 10 18 4 (((((((rows10.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs10_8 : startPairs info10 10 18 7 ((((((((rows10.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs10_9 : allPairs info10 10 18 (((((((((rows10.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4).drop 7) = true := by decide +kernel

lemma pairs10 : allPairs info10 10 18 rows10 = true :=
  combine_pairs info10 10 18 rows10 3 pairs10_0 (combine_pairs info10 10 18 (rows10.drop 3) 3 pairs10_1 (combine_pairs info10 10 18 ((rows10.drop 3).drop 3) 3 pairs10_2 (combine_pairs info10 10 18 (((rows10.drop 3).drop 3).drop 3) 3 pairs10_3 (combine_pairs info10 10 18 ((((rows10.drop 3).drop 3).drop 3).drop 3) 3 pairs10_4 (combine_pairs info10 10 18 (((((rows10.drop 3).drop 3).drop 3).drop 3).drop 3) 3 pairs10_5 (combine_pairs info10 10 18 ((((((rows10.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) 4 pairs10_6 (combine_pairs info10 10 18 (((((((rows10.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) 4 pairs10_7 (combine_pairs info10 10 18 ((((((((rows10.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) 7 pairs10_8 (pairs10_9)))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices10 : planes10.all (priced info10 10 18 31 rows10 cols10) = true := by decide +kernel

lemma check10 : verifies info10 10 18 31 31 97 99 rows10 cols10 planes10 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs10,by decide +kernel,prices10⟩

lemma stop10 (b : Frame) (ha : b.a = 10) (he : b.E = 18) (bot : 31 ≤ b.q)
    (top : b.q ≤ 31) (nn : 2 = b.N 5) : False := by
  refine exclusion b info10 10 18 31 31 97 99 rows10 cols10 planes10 check10 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 5 → _; omega,
    Nat.zero_le _,nn.le,(by intro eq; cases eq),fun _ => nn⟩

def info11 : Info := ⟨6,0,0,true,true⟩

def rows11 : List Entry :=
  [
    ⟨1,2,⟨99400,10189508,(-935076),(-1331126),14200,186027,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-998530),0⟩⟩,
    ⟨1,3,⟨56126,3505725,(-257445),(-527227),8018,125209,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-574551),0⟩⟩,
    ⟨1,4,⟨24724,1448136,(-47598),(-276803),3532,76706,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-507981),0⟩⟩,
    ⟨1,5,⟨(-7),(-2),0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-49137),0⟩⟩,
    ⟨1,6,⟨(-7),(-7370),0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-58962),0⟩⟩,
    ⟨1,7,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-68793),0⟩⟩,
    ⟨2,1,⟨108822,14506583,(-1408343),(-1817279),15546,203555,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1031060),0⟩⟩,
    ⟨2,2,⟨134267,3559170,(-217874),(-572789),19181,228784,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-886106),0⟩⟩,
    ⟨2,3,⟨99400,1748769,(-69683),(-322477),14200,130405,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-647943),0⟩⟩,
    ⟨2,4,⟨(-70035),850104,(-14361),(-174150),(-10005),51563,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-346112),0⟩⟩,
    ⟨2,5,⟨(-331828),1035674,(-29923),(-213896),(-83028),0,0,0,17390,0,0,0,0,13800,0,0,9366,0,0,0,0,0,0,0,0,0,(-390331),0⟩⟩,
    ⟨2,6,⟨(-7),3,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-58964),0⟩⟩,
    ⟨2,7,⟨(-7),(-2),0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-68789),0⟩⟩,
    ⟨3,1,⟨147609,5929060,(-476788),(-841198),21087,183825,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-912908),0⟩⟩,
    ⟨3,2,⟨108822,2567104,(-160998),(-414444),15546,147933,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-656005),0⟩⟩,
    ⟨3,3,⟨38787,971646,(-32485),(-188151),5541,110140,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-410387),0⟩⟩,
    ⟨3,4,⟨0,422381,6804,(-102734),0,60582,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-283158),0⟩⟩,
    ⟨3,5,⟨(-362285),570263,(-13978),(-107556),(-74423),(-68590),6674,0,3350,0,5700,0,0,6408,0,0,5606,0,0,0,0,0,0,0,0,0,(-180313),0⟩⟩,
    ⟨3,6,⟨(-509947),983776,(-41663),(-128397),(-78865),(-365711),78501,0,9752,0,0,16048,0,0,1067,0,6116,0,0,0,0,0,0,0,0,0,181490,9913⟩⟩,
    ⟨4,1,⟨145362,3338845,(-218721),(-524470),20766,141132,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-769892),0⟩⟩,
    ⟨4,2,⟨87752,1026278,(-9828),(-217974),12536,116442,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-519201),0⟩⟩,
    ⟨4,3,⟨40474,388268,3944,(-93910),5782,72782,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-265161),0⟩⟩,
    ⟨4,4,⟨(-212744),88560,28124,(-42202),(-46994),(-32539),27721,0,0,0,5694,0,0,596,0,2864,0,0,0,0,0,0,0,0,0,0,(-221001),0⟩⟩,
    ⟨4,5,⟨(-314566),304432,(-17840),(-33920),(-29355),(-290153),26849,21653,4486,0,528,1694,0,0,2769,0,0,0,0,0,0,0,0,0,0,0,(-17964),0⟩⟩,
    ⟨5,1,⟨123753,1736569,(-71992),(-313921),17679,99934,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-604866),0⟩⟩,
    ⟨5,2,⟨85260,406007,26890,(-117253),12180,63894,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-387878),0⟩⟩,
    ⟨5,3,⟨39788,(-317454),55926,14734,4674,36723,0,0,0,0,44,0,373,0,0,0,0,0,0,0,0,0,0,0,0,0,(-187863),0⟩⟩,
    ⟨5,4,⟨(-219177),(-158176),10704,24295,(-772),(-283638),0,30864,0,0,322,0,0,0,0,0,0,0,268,0,0,0,0,0,0,0,(-124483),0⟩⟩,
    ⟨6,1,⟨158683,764480,2601,(-176374),22669,82103,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-467541),0⟩⟩,
    ⟨6,2,⟨85260,(-199491),65265,(-20400),12180,27816,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-277032),0⟩⟩,
    ⟨6,3,⟨(-171434),(-443261),42097,45875,13219,(-330210),0,30662,2728,0,0,0,0,0,0,3074,0,0,2234,0,0,0,0,0,0,0,(-299597),0⟩⟩,
    ⟨7,1,⟨162379,(-4),56744,(-60971),23197,(-2418),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-372480),0⟩⟩,
    ⟨7,2,⟨105378,(-664130),84448,61335,15054,(-6518),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-279530),0⟩⟩,
    ⟨8,1,⟨131131,(-80694),35092,(-19141),18733,(-476170),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-655765),0⟩⟩]

def cols11 : ℕ → Column
  | 3 => ⟨408492,0,0,0⟩
  | 4 => ⟨194669,2873,0,0⟩
  | 5 => ⟨63402,14080,0,0⟩
  | 6 => ⟨24488,6817,0,0⟩
  | _ => ⟨0,0,0,0⟩

def planes11 : List Ticket :=
  [
    ⟨97,32,⟨(-181486),1225476,(-24370),44523,(-204246),0,0⟩⟩,
    ⟨98,32,⟨(-72277),1225476,(-14216),15318,(-204246),0,0⟩⟩,
    ⟨99,32,⟨402,1225476,0,(-9825),(-204246),0,0⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs11_0 : startPairs info11 10 18 4 rows11 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs11_1 : startPairs info11 10 18 4 (rows11.drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs11_2 : startPairs info11 10 18 4 ((rows11.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs11_3 : startPairs info11 10 18 4 (((rows11.drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs11_4 : startPairs info11 10 18 4 ((((rows11.drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs11_5 : startPairs info11 10 18 5 (((((rows11.drop 4).drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs11_6 : allPairs info11 10 18 ((((((rows11.drop 4).drop 4).drop 4).drop 4).drop 4).drop 5) = true := by decide +kernel

lemma pairs11 : allPairs info11 10 18 rows11 = true :=
  combine_pairs info11 10 18 rows11 4 pairs11_0 (combine_pairs info11 10 18 (rows11.drop 4) 4 pairs11_1 (combine_pairs info11 10 18 ((rows11.drop 4).drop 4) 4 pairs11_2 (combine_pairs info11 10 18 (((rows11.drop 4).drop 4).drop 4) 4 pairs11_3 (combine_pairs info11 10 18 ((((rows11.drop 4).drop 4).drop 4).drop 4) 4 pairs11_4 (combine_pairs info11 10 18 (((((rows11.drop 4).drop 4).drop 4).drop 4).drop 4) 5 pairs11_5 (pairs11_6))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices11 : planes11.all (priced info11 10 18 32 rows11 cols11) = true := by decide +kernel

lemma check11 : verifies info11 10 18 32 32 97 99 rows11 cols11 planes11 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs11,by decide +kernel,prices11⟩

lemma stop11 (b : Frame) (ha : b.a = 10) (he : b.E = 18) (bot : 32 ≤ b.q)
    (top : b.q ≤ 32) (hh : 0 = b.H) (nn : 0 = b.N 6) : False := by
  refine exclusion b info11 10 18 32 32 97 99 rows11 cols11 planes11 check11 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 6 → _; omega,
    hh.le,nn.le,fun _ => hh,fun _ => nn⟩

def info12 : Info := ⟨6,0,1,true,true⟩

def rows12 : List Entry :=
  [
    ⟨1,2,⟨(-65157),19136,4985,(-12060),0,9020,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5195,0⟩⟩,
    ⟨1,3,⟨(-65157),40024,912,(-13645),0,44929,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,134601,0⟩⟩,
    ⟨1,4,⟨4822,61703,(-3952),(-14437),9997,82421,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,408801,0⟩⟩,
    ⟨1,5,⟨62789,2,415,(-9160),1208,93473,70331,0,17070,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,520026,40765⟩⟩,
    ⟨1,6,⟨61494,179479,0,(-47568),(-2127),59315,89541,0,20220,0,0,0,0,0,0,0,0,0,0,0,7738,0,116741,0,0,0,0,0⟩⟩,
    ⟨1,7,⟨(-134695),50912,31823,(-42302),(-70370),10271,123802,0,60436,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨(-65157),(-617),5888,(-11158),0,4420,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-103113),0⟩⟩,
    ⟨2,2,⟨(-65157),17579,2185,(-10789),0,26801,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-72086),0⟩⟩,
    ⟨2,3,⟨(-76665),46210,(-320),(-14094),(-1644),42577,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30299,0⟩⟩,
    ⟨2,4,⟨(-199137),115981,1451,(-27206),(-23844),20982,0,0,4704,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,134737,0⟩⟩,
    ⟨2,5,⟨(-269088),220518,5701,(-52441),(-54843),(-13888),35939,0,25710,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,453077,6057⟩⟩,
    ⟨2,6,⟨(-759591),71501,64936,(-60469),(-180738),(-118834),173247,0,37244,0,0,0,0,22144,0,0,0,0,0,0,0,0,0,0,0,0,632307,43921⟩⟩,
    ⟨2,7,⟨(-825630),76047,55181,(-36673),(-157829),(-158375),151987,0,17810,0,0,0,0,15690,0,0,0,0,0,0,0,0,91524,0,0,0,0,0⟩⟩,
    ⟨3,1,⟨(-65871),(-7403),5512,(-8379),(-102),18681,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-113927),0⟩⟩,
    ⟨3,2,⟨(-65157),8203,2554,(-7932),0,30802,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-59873),0⟩⟩,
    ⟨3,3,⟨23470,89474,(-6423),(-22396),12661,58105,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-55167),0⟩⟩,
    ⟨3,4,⟨(-99352),148981,(-5265),(-32269),(-9611),32590,0,0,4726,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28504,0⟩⟩,
    ⟨3,5,⟨(-546567),220662,9936,(-37222),(-97375),(-104105),24013,0,0,0,7328,0,0,7258,0,0,500,0,0,0,0,0,0,0,0,0,206738,0⟩⟩,
    ⟨3,6,⟨(-642370),253703,15340,(-38057),(-111805),(-146907),29789,0,0,0,7470,0,0,7292,66,0,0,0,0,0,0,0,0,0,0,0,385981,901⟩⟩,
    ⟨4,1,⟨(-65157),(-24874),8427,(-3752),0,12675,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-76955),0⟩⟩,
    ⟨4,2,⟨(-33594),14709,679,(-8101),4509,43638,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-86128),0⟩⟩,
    ⟨4,3,⟨29959,140657,(-14221),(-27796),12258,69352,0,0,1330,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-38368),0⟩⟩,
    ⟨4,4,⟨(-282353),179901,(-661),(-31979),(-49462),(-35523),10539,0,0,0,6188,0,0,0,0,130,0,0,0,0,0,0,0,0,0,0,(-34584),0⟩⟩,
    ⟨4,5,⟨(-440048),215335,3132,(-35896),(-63851),(-174491),13586,10635,0,0,6036,0,0,1056,0,0,1402,0,0,0,0,0,0,0,0,0,71265,0⟩⟩,
    ⟨5,1,⟨(-64443),(-32509),5888,3071,102,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-27881),0⟩⟩,
    ⟨5,2,⟨(-23990),22945,(-2706),(-4707),5881,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-40906),0⟩⟩,
    ⟨5,3,⟨(-32740),129951,(-13437),(-20782),759,8954,0,0,0,484,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-53065),0⟩⟩,
    ⟨5,4,⟨(-226983),161572,(-8143),(-23772),(-19394),(-136879),0,12346,186,0,1406,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,1,⟨(-1),1,(-3319),1297,9308,(-22629),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-3506),0⟩⟩,
    ⟨6,2,⟨6901,55648,(-10045),(-5068),10294,(-41256),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4429,0⟩⟩,
    ⟨6,3,⟨13376,154366,(-25492),(-35751),24697,(-103683),0,0,5250,0,0,0,0,0,0,4616,0,0,0,3528,0,0,0,0,0,0,(-36227),0⟩⟩,
    ⟨7,1,⟨114736,56257,(-22155),(-3968),25699,(-27301),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7999,0⟩⟩,
    ⟨7,2,⟨158045,157240,(-29942),(-22376),31886,(-58081),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-6),0⟩⟩,
    ⟨8,1,⟨190280,42218,(-27951),(-5289),36491,(-20770),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-18026),0⟩⟩]

def cols12 : ℕ → Column
  | 3 => ⟨499720,0,0,0⟩
  | 4 => ⟨192913,28309,0,0⟩
  | 5 => ⟨102307,26876,0,0⟩
  | 6 => ⟨73061,15217,0,0⟩
  | _ => ⟨65157,0,0,0⟩

def planes12 : List Ticket :=
  [
    ⟨97,32,⟨204,1332734,(-9468),(-85192),(-156965),0,(-1274765)⟩⟩,
    ⟨98,32,⟨(-84298),1332734,(-4590),(-69061),(-156965),0,(-1317581)⟩⟩,
    ⟨99,32,⟨(-164338),1332734,0,(-53790),(-156965),0,(-1361833)⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs12_0 : startPairs info12 10 18 4 rows12 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs12_1 : startPairs info12 10 18 4 (rows12.drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs12_2 : startPairs info12 10 18 4 ((rows12.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs12_3 : startPairs info12 10 18 4 (((rows12.drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs12_4 : startPairs info12 10 18 4 ((((rows12.drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs12_5 : startPairs info12 10 18 5 (((((rows12.drop 4).drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs12_6 : allPairs info12 10 18 ((((((rows12.drop 4).drop 4).drop 4).drop 4).drop 4).drop 5) = true := by decide +kernel

lemma pairs12 : allPairs info12 10 18 rows12 = true :=
  combine_pairs info12 10 18 rows12 4 pairs12_0 (combine_pairs info12 10 18 (rows12.drop 4) 4 pairs12_1 (combine_pairs info12 10 18 ((rows12.drop 4).drop 4) 4 pairs12_2 (combine_pairs info12 10 18 (((rows12.drop 4).drop 4).drop 4) 4 pairs12_3 (combine_pairs info12 10 18 ((((rows12.drop 4).drop 4).drop 4).drop 4) 4 pairs12_4 (combine_pairs info12 10 18 (((((rows12.drop 4).drop 4).drop 4).drop 4).drop 4) 5 pairs12_5 (pairs12_6))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices12 : planes12.all (priced info12 10 18 32 rows12 cols12) = true := by decide +kernel

lemma check12 : verifies info12 10 18 32 32 97 99 rows12 cols12 planes12 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs12,by decide +kernel,prices12⟩

lemma stop12 (b : Frame) (ha : b.a = 10) (he : b.E = 18) (bot : 32 ≤ b.q)
    (top : b.q ≤ 32) (hh : 0 = b.H) (nn : 1 = b.N 6) : False := by
  refine exclusion b info12 10 18 32 32 97 99 rows12 cols12 planes12 check12 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 6 → _; omega,
    hh.le,nn.le,fun _ => hh,fun _ => nn⟩

def info13 : Info := ⟨6,0,2,true,true⟩

def rows13 : List Entry :=
  [
    ⟨1,2,⟨12726,(-188354),52501,89630,1818,8504,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,265271,0⟩⟩,
    ⟨1,3,⟨12726,(-329500),84922,89643,1818,5203,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,164273,0⟩⟩,
    ⟨1,4,⟨21840,253222,30749,13028,3120,7554,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,185835,0⟩⟩,
    ⟨1,5,⟨8092,(-2),(-34348),0,1156,3225,5795,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2843,2158⟩⟩,
    ⟨1,6,⟨0,(-119076),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,290087,0⟩⟩,
    ⟨1,7,⟨0,(-50699),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1237369,0⟩⟩,
    ⟨2,1,⟨55034,(-90124),28504,63696,7862,5825,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,187869,0⟩⟩,
    ⟨2,2,⟨30310,(-257911),58273,70683,4330,20816,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,85077,0⟩⟩,
    ⟨2,3,⟨3122,(-2),44283,27367,446,4903,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29261,0⟩⟩,
    ⟨2,4,⟨343,(-437580),106880,62171,49,3380,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-99073),0⟩⟩,
    ⟨2,5,⟨(-9163),(-512997),129876,56415,(-1309),896,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-162815),0⟩⟩,
    ⟨2,6,⟨(-42567),(-126835),0,(-34348),(-13327),(-5825),16357,0,3686,0,0,0,0,1780,0,0,0,0,0,0,0,0,0,0,0,0,(-257370),3191⟩⟩,
    ⟨2,7,⟨0,(-68194),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2499584,0⟩⟩,
    ⟨3,1,⟨43477,(-101202),27979,37280,6211,42986,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10127,0⟩⟩,
    ⟨3,2,⟨14966,324052,(-5994),(-23574),2138,6557,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-30640),0⟩⟩,
    ⟨3,3,⟨6846,(-240398),70604,25556,978,4407,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-177158),0⟩⟩,
    ⟨3,4,⟨(-5544),(-506545),114319,41960,(-792),(-1095),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-284000),0⟩⟩,
    ⟨3,5,⟨(-24815),(-646872),144733,43545,(-4873),(-5042),0,0,0,0,512,0,0,272,0,0,0,0,0,0,0,0,0,0,0,0,(-378766),0⟩⟩,
    ⟨3,6,⟨(-12012),(-761648),171150,41787,(-1818),(-1038),0,0,0,0,102,0,0,0,0,0,0,0,0,0,0,0,2016,0,0,0,(-458709),0⟩⟩,
    ⟨4,1,⟨12726,628384,(-53905),(-71901),1818,5338,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-91480),0⟩⟩,
    ⟨4,2,⟨12726,(-63729),36907,(-8919),1818,4660,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-254869),0⟩⟩,
    ⟨4,3,⟨5215,(-317801),78930,5902,745,1901,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-361531),0⟩⟩,
    ⟨4,4,⟨(-10423),(-514227),115538,13617,(-2409),(-2109),795,0,0,0,296,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,(-470438),0⟩⟩,
    ⟨4,5,⟨(-23659),(-639107),143686,13519,(-3372),(-13312),62,1114,0,0,302,0,0,50,0,0,0,0,0,0,0,0,0,0,0,0,(-562829),0⟩⟩,
    ⟨5,1,⟨16821,193782,(-6591),(-51649),2403,4624,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-312334),0⟩⟩,
    ⟨5,2,⟨12726,(-156331),46780,(-26947),1818,3109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-439450),0⟩⟩,
    ⟨5,3,⟨5481,(-375190),84989,(-16200),615,773,0,0,0,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-549506),0⟩⟩,
    ⟨5,4,⟨(-10997),(-517687),115806,(-14298),(-2583),(-4291),0,16,0,0,108,0,0,76,0,0,0,0,0,0,0,0,0,0,0,0,(-646089),0⟩⟩,
    ⟨6,1,⟨18557,69187,6351,(-65879),2651,3802,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-495929),0⟩⟩,
    ⟨6,2,⟨7399,(-224807),54617,(-47531),1057,(-1642),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-620838),0⟩⟩,
    ⟨6,3,⟨3871,(-391537),86410,(-42528),325,(-1732),0,0,188,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-723859),0⟩⟩,
    ⟨7,1,⟨20349,(-2),13162,(-86278),2907,1038,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-673377),0⟩⟩,
    ⟨7,2,⟨11193,(-228217),52942,(-74386),1599,(-3225),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-787645),0⟩⟩,
    ⟨8,1,⟨20979,(-40413),17495,(-110431),2997,(-3225),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-849860),0⟩⟩]

def cols13 : ℕ → Column
  | 3 => ⟨24329,0,0,0⟩
  | 4 => ⟨9125,1520,0,0⟩
  | 5 => ⟨2808,1560,0,0⟩
  | 6 => ⟨676,901,0,0⟩
  | _ => ⟨0,0,0,0⟩

def planes13 : List Ticket :=
  [
    ⟨97,32,⟨7132211,85164,(-1489647),(-58524),(-14193),0,7129021⟩⟩,
    ⟨98,32,⟨7130433,85254,(-1489580),(-29262),(-14209),0,7302950⟩⟩,
    ⟨99,32,⟨7128655,85164,(-1489513),0,(-14193),0,7476879⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs13_0 : startPairs info13 10 18 4 rows13 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs13_1 : startPairs info13 10 18 4 (rows13.drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs13_2 : startPairs info13 10 18 4 ((rows13.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs13_3 : startPairs info13 10 18 4 (((rows13.drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs13_4 : startPairs info13 10 18 4 ((((rows13.drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs13_5 : startPairs info13 10 18 5 (((((rows13.drop 4).drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs13_6 : allPairs info13 10 18 ((((((rows13.drop 4).drop 4).drop 4).drop 4).drop 4).drop 5) = true := by decide +kernel

lemma pairs13 : allPairs info13 10 18 rows13 = true :=
  combine_pairs info13 10 18 rows13 4 pairs13_0 (combine_pairs info13 10 18 (rows13.drop 4) 4 pairs13_1 (combine_pairs info13 10 18 ((rows13.drop 4).drop 4) 4 pairs13_2 (combine_pairs info13 10 18 (((rows13.drop 4).drop 4).drop 4) 4 pairs13_3 (combine_pairs info13 10 18 ((((rows13.drop 4).drop 4).drop 4).drop 4) 4 pairs13_4 (combine_pairs info13 10 18 (((((rows13.drop 4).drop 4).drop 4).drop 4).drop 4) 5 pairs13_5 (pairs13_6))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices13 : planes13.all (priced info13 10 18 32 rows13 cols13) = true := by decide +kernel

lemma check13 : verifies info13 10 18 32 32 97 99 rows13 cols13 planes13 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs13,by decide +kernel,prices13⟩

lemma stop13 (b : Frame) (ha : b.a = 10) (he : b.E = 18) (bot : 32 ≤ b.q)
    (top : b.q ≤ 32) (hh : 0 = b.H) (nn : 2 = b.N 6) : False := by
  refine exclusion b info13 10 18 32 32 97 99 rows13 cols13 planes13 check13 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 6 → _; omega,
    hh.le,nn.le,fun _ => hh,fun _ => nn⟩

def info14 : Info := ⟨6,1,0,true,false⟩

def rows14 : List Entry :=
  [
    ⟨1,2,⟨9760,158223,(-14426),(-22613),1220,13616,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-80102),0,0⟩⟩,
    ⟨1,3,⟨9384,42940,(-2335),(-8789),1173,11347,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-49489),0,0⟩⟩,
    ⟨1,4,⟨(-10160),32070,(-676),(-7610),(-2356),7058,0,0,1086,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-32460),0,270⟩⟩,
    ⟨1,5,⟨(-23072),31912,(-664),(-7515),(-5742),5191,16,0,2928,0,0,0,0,0,0,70,0,0,0,0,0,0,0,0,0,(-16600),0,518⟩⟩,
    ⟨1,6,⟨(-23080),39609,9,(-9835),(-7539),3677,1363,0,4654,0,0,0,0,0,0,0,0,0,0,0,0,0,5295,0,0,1774,0,0⟩⟩,
    ⟨1,7,⟨(-22128),51682,(-927),(-11357),(-7396),512,2635,0,4630,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9195,0,0⟩⟩,
    ⟨2,1,⟨9648,233232,(-22282),(-31451),1206,14537,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-95877),0,0⟩⟩,
    ⟨2,2,⟨3792,82289,(-6791),(-13077),474,12041,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-61803),0,0⟩⟩,
    ⟨2,3,⟨488,24173,(-883),(-5710),(-47),9111,0,0,108,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-38371),0,0⟩⟩,
    ⟨2,4,⟨(-19744),22246,(-445),(-4974),(-3616),4212,0,0,468,0,0,0,0,340,0,0,0,0,0,0,0,0,0,0,0,(-20059),0,114⟩⟩,
    ⟨2,5,⟨(-23072),26464,(-528),(-5456),(-4486),(-49),1101,0,546,0,0,0,0,528,0,0,0,0,0,0,0,0,0,0,0,(-2965),0,377⟩⟩,
    ⟨2,6,⟨(-23080),32686,(-573),(-5529),(-3703),(-7769),1973,0,818,0,0,540,0,0,0,0,0,0,0,0,0,0,0,0,0,11275,0,305⟩⟩,
    ⟨2,7,⟨(-23080),52642,(-1318),(-7571),(-3847),(-17440),3206,0,962,0,0,1498,0,0,0,0,0,0,0,0,0,0,2414,0,0,10459,0,0⟩⟩,
    ⟨2,8,⟨(-63470),318753,(-5353),(-69372),(-14239),(-16042),35353,0,0,0,0,0,0,2792,0,0,0,0,0,0,0,0,0,0,0,6710,0,0⟩⟩,
    ⟨3,1,⟨6960,124935,(-11160),(-18314),870,12198,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-76721),0,0⟩⟩,
    ⟨3,2,⟨5376,44545,(-2746),(-8498),672,10091,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-48889),0,0⟩⟩,
    ⟨3,3,⟨(-272),13775,(-455),(-3659),(-242),7919,0,0,162,0,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-28163),0,0⟩⟩,
    ⟨3,4,⟨(-19728),17471,(-236),(-3448),(-3532),443,517,0,84,0,196,0,0,262,0,0,0,0,0,0,0,0,0,0,0,(-8090),0,0⟩⟩,
    ⟨3,5,⟨(-23095),20298,(-562),(-3448),(-3393),(-7938),1408,533,132,0,300,0,0,202,0,0,0,0,0,0,0,0,106,0,0,9647,0,235⟩⟩,
    ⟨3,6,⟨(-23080),31203,(-956),(-3818),(-2648),(-15825),2283,343,112,0,0,464,0,0,204,0,6,0,0,0,0,0,0,0,0,12495,0,578⟩⟩,
    ⟨3,7,⟨(-98088),57483,0,(-1055),(-11236),(-81574),4586,3871,740,0,0,2956,0,0,0,0,58,0,0,0,0,0,0,0,0,(-40046),0,0⟩⟩,
    ⟨4,1,⟨8928,67768,(-4854),(-11678),1116,10488,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-59612),0,0⟩⟩,
    ⟨4,2,⟨6800,12993,(-385),(-3801),838,9040,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-38573),0,0⟩⟩,
    ⟨4,3,⟨(-4704),9737,(-222),(-2473),(-1036),4466,0,0,82,0,122,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-17468),0,0⟩⟩,
    ⟨4,4,⟨(-23056),14406,(-846),(-2403),(-1634),(-15670),529,1802,0,0,112,0,27,64,0,92,0,0,0,0,0,0,0,0,0,4268,0,0⟩⟩,
    ⟨4,5,⟨(-23072),18460,(-1485),(-2199),(-1362),(-20512),1415,1956,0,0,58,0,34,48,0,0,0,0,0,0,0,0,490,0,0,9180,0,0⟩⟩,
    ⟨4,6,⟨(-87806),21489,(-3700),1980,(-3263),(-94558),1447,10164,184,0,238,200,0,0,178,0,182,0,0,0,0,0,0,0,0,(-36193),0,0⟩⟩,
    ⟨5,1,⟨6792,30923,(-1078),(-6877),849,7752,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-46515),0,0⟩⟩,
    ⟨5,2,⟨(-1536),6352,(-109),(-1930),(-432),5353,0,0,0,0,32,0,24,0,0,0,0,0,0,0,0,0,0,0,0,(-24849),0,0⟩⟩,
    ⟨5,3,⟨(-23095),13670,(-417),(-2375),(-2092),(-14268),0,1624,0,0,78,0,0,72,0,0,0,0,0,0,0,0,0,0,0,(-5596),0,0⟩⟩,
    ⟨5,4,⟨(-23064),12569,(-1510),(-1427),131,(-26707),466,2944,0,0,4,0,7,0,0,0,0,0,18,0,0,0,0,0,0,1251,0,0⟩⟩,
    ⟨5,5,⟨(-98042),13150,(-5547),3088,1260,(-126536),224,15177,0,0,14,0,0,0,0,104,0,0,80,0,0,0,0,0,0,(-41453),0,0⟩⟩,
    ⟨6,1,⟨5008,18563,(-8),(-4782),626,4882,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-27443),0,0⟩⟩,
    ⟨6,2,⟨(-14688),12193,1248,(-3158),(-2854),(-1639),0,0,78,0,94,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-13431),0,0⟩⟩,
    ⟨6,3,⟨(-23008),10128,(-1301),(-1914),907,(-31308),0,3261,120,0,2,0,0,0,0,206,0,0,0,114,0,0,0,0,0,(-8187),0,0⟩⟩,
    ⟨6,4,⟨(-65570),17400,(-10949),(-181),10742,(-128633),1119,14425,0,0,0,0,0,0,0,1016,0,0,30,1054,0,0,0,0,0,(-43565),0,0⟩⟩,
    ⟨7,1,⟨(-1848),(-1),1195,(-1192),(-425),(-4015),0,0,78,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,(-20646),0,0⟩⟩,
    ⟨7,2,⟨(-23080),3772,742,(-1656),(-199),(-27383),0,2864,226,0,0,0,24,0,0,96,0,0,0,0,0,0,0,0,0,(-15947),0,0⟩⟩,
    ⟨7,3,⟨(-63488),0,(-5795),2595,5475,(-107791),0,11469,0,0,0,0,0,0,0,1356,0,0,0,436,0,0,0,0,0,(-31555),0,0⟩⟩,
    ⟨8,1,⟨(-23085),(-3503),5780,(-2292),(-3414),(-9084),0,0,528,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-24570),0,0⟩⟩,
    ⟨8,2,⟨(-63463),(-1260),(-1514),(-1248),2531,(-106064),1259,10209,1284,0,0,0,0,0,0,1120,0,0,0,570,0,1324,0,0,0,(-4106),0,0⟩⟩,
    ⟨9,1,⟨(-62420),(-11412),4784,(-1953),(-2004),(-82083),0,8319,1818,0,0,0,0,0,0,0,0,0,0,0,0,2091,0,0,0,11651,0,0⟩⟩,
    ⟨10,0,⟨(-63470),(-25532),14445,364,(-10105),0,0,0,1450,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17867,0,0⟩⟩]

def cols14 : ℕ → Column
  | 3 => ⟨31734,0,0,23079⟩
  | 4 => ⟨14425,0,0,25964⟩
  | 5 => ⟨8655,0,0,17309⟩
  | 6 => ⟨5770,0,0,5770⟩
  | 7 => ⟨2885,0,0,0⟩
  | _ => ⟨0,0,0,0⟩

def planes14 : List Ticket :=
  [
    ⟨97,32,⟨(-1074),121166,0,(-4000),(-17309),0,0⟩⟩,
    ⟨98,32,⟨302,121166,515,(-4593),(-17309),(-6738),0⟩⟩,
    ⟨99,32,⟨1737,121166,999,(-5156),(-17309),(-13507),0⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs14_0 : startPairs info14 10 18 3 rows14 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs14_1 : startPairs info14 10 18 3 (rows14.drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs14_2 : startPairs info14 10 18 3 ((rows14.drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs14_3 : startPairs info14 10 18 3 (((rows14.drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs14_4 : startPairs info14 10 18 3 ((((rows14.drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs14_5 : startPairs info14 10 18 3 (((((rows14.drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs14_6 : startPairs info14 10 18 3 ((((((rows14.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs14_7 : startPairs info14 10 18 4 (((((((rows14.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs14_8 : startPairs info14 10 18 5 ((((((((rows14.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs14_9 : allPairs info14 10 18 (((((((((rows14.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 5) = true := by decide +kernel

lemma pairs14 : allPairs info14 10 18 rows14 = true :=
  combine_pairs info14 10 18 rows14 3 pairs14_0 (combine_pairs info14 10 18 (rows14.drop 3) 3 pairs14_1 (combine_pairs info14 10 18 ((rows14.drop 3).drop 3) 3 pairs14_2 (combine_pairs info14 10 18 (((rows14.drop 3).drop 3).drop 3) 3 pairs14_3 (combine_pairs info14 10 18 ((((rows14.drop 3).drop 3).drop 3).drop 3) 3 pairs14_4 (combine_pairs info14 10 18 (((((rows14.drop 3).drop 3).drop 3).drop 3).drop 3) 3 pairs14_5 (combine_pairs info14 10 18 ((((((rows14.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) 3 pairs14_6 (combine_pairs info14 10 18 (((((((rows14.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) 4 pairs14_7 (combine_pairs info14 10 18 ((((((((rows14.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) 5 pairs14_8 (pairs14_9)))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices14 : planes14.all (priced info14 10 18 32 rows14 cols14) = true := by decide +kernel

lemma check14 : verifies info14 10 18 32 32 97 99 rows14 cols14 planes14 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs14,by decide +kernel,prices14⟩

lemma stop14 (b : Frame) (ha : b.a = 10) (he : b.E = 18) (bot : 32 ≤ b.q)
    (top : b.q ≤ 32) (hh : 1 = b.H) : False := by
  refine exclusion b info14 10 18 32 32 97 99 rows14 cols14 planes14 check14 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 6 → _; omega,
    hh.le,Nat.zero_le _,fun _ => hh,(by intro eq; cases eq)⟩

def info15 : Info := ⟨6,2,0,false,false⟩

def rows15 : List Entry :=
  [
    ⟨1,2,⟨33437,801192,(-69767),(-116644),1493,279594,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨122293,184274,(-10129),(-43539),12600,227926,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1069,0,0,0,0,0⟩⟩,
    ⟨1,4,⟨55245,144489,4831,(-46210),877,108100,0,0,3342,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7849⟩⟩,
    ⟨1,5,⟨(-133019),206376,(-484),(-51885),(-43436),59362,2900,0,24122,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5422⟩⟩,
    ⟨1,6,⟨(-150451),270876,(-5443),(-59054),(-47221),18497,8648,0,25728,0,0,0,0,0,0,0,0,0,0,0,0,0,17272,0,0,4795,0,0⟩⟩,
    ⟨1,7,⟨(-150443),299760,(-4776),(-62921),(-49498),(-21597),20971,0,28006,0,0,982,0,0,0,0,0,0,0,0,0,0,0,0,0,3678,0,0⟩⟩,
    ⟨2,1,⟨37557,959132,(-83609),(-132440),2008,268652,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨55709,466950,(-28192),(-81533),4277,195207,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨14565,159283,(-6606),(-37545),(-2570),167404,0,0,1704,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,4,⟨(-199339),146381,3458,(-36151),(-43541),47860,4224,0,2588,0,0,0,0,6238,0,0,0,0,0,0,0,0,2245,3702,0,0,0,0⟩⟩,
    ⟨2,5,⟨(-201432),180000,243,(-37902),(-42682),(-5678),10255,0,3310,0,0,0,0,5298,0,0,0,0,0,0,0,0,0,0,0,0,0,1807⟩⟩,
    ⟨2,6,⟨(-210630),198416,(-171),(-36102),(-41756),(-52551),15804,0,3402,0,0,1104,0,4132,0,0,0,0,0,0,0,0,0,0,0,20973,0,2129⟩⟩,
    ⟨2,7,⟨(-300900),354178,1974,(-43307),(-47415),(-188908),21522,0,2280,0,0,16014,0,0,0,0,0,0,0,0,0,0,12962,0,0,0,0,0⟩⟩,
    ⟨2,8,⟨(-300906),443186,(-8688),(-50345),(-37827),(-293253),25259,12807,5498,0,0,16312,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,1,⟨162109,474823,(-23255),(-87602),17577,204087,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨21781,430708,(-36566),(-66497),36,182893,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨49749,72947,(-3608),(-20706),3378,118536,0,0,0,0,154,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,4,⟨(-135451),107776,747,(-21916),(-28338),13497,2638,0,884,0,1746,0,0,2030,0,0,0,0,0,0,0,0,25,0,0,0,0,0⟩⟩,
    ⟨3,5,⟨(-198744),150830,(-3707),(-24836),(-29268),(-99778),10961,8140,1196,0,1088,0,0,2244,0,0,0,0,0,0,0,0,4476,0,0,21682,0,0⟩⟩,
    ⟨3,6,⟨(-210630),211966,(-4593),(-29130),(-30935),(-125268),14313,4269,98,0,2338,2060,0,1252,1394,0,1078,0,0,0,0,0,0,0,0,7857,0,4353⟩⟩,
    ⟨3,7,⟨(-300911),327996,(-21557),(-33927),(-17577),(-326096),15757,28622,1254,0,0,3538,0,0,0,0,192,0,0,0,0,0,0,0,0,0,0,2718⟩⟩,
    ⟨4,1,⟨(-19947),453916,(-30846),(-70046),(-5180),152927,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨18213,144635,(-3407),(-31850),(-410),98977,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨6501,69594,(-953),(-18627),(-4130),60039,0,0,1086,0,390,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-157444),94189,(-3687),(-15986),(-15674),(-109786),3674,12310,0,0,1206,0,0,572,0,414,0,0,0,0,0,0,0,0,0,17146,0,0⟩⟩,
    ⟨4,5,⟨(-210602),129335,(-9644),(-15246),(-13577),(-205523),9972,20827,142,0,544,0,484,394,0,0,0,0,0,0,0,0,699,0,0,10556,0,0⟩⟩,
    ⟨4,6,⟨(-300900),263361,(-28427),(-24941),(-3558),(-383270),14990,42467,890,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,1,⟨(-30827),124849,9354,(-32432),(-6540),70686,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨55677,32971,(-1183),(-12242),4127,79241,0,0,0,0,0,0,73,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨(-150458),78812,(-2115),(-14989),(-10053),(-133670),0,15759,408,0,510,0,0,170,0,0,0,0,0,0,0,0,0,0,0,7169,0,0⟩⟩,
    ⟨5,4,⟨(-177072),78271,(-8552),(-8849),(-2539),(-218227),4480,23401,0,0,264,0,0,0,0,88,0,0,142,0,0,0,0,0,0,6754,0,0⟩⟩,
    ⟨5,5,⟨(-300870),183775,(-25294),(-13985),3290,(-410126),8494,47158,0,0,0,0,0,0,0,134,0,0,188,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,1,⟨16965,29683,12607,(-17910),(-566),45506,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨(-150500),52700,5643,(-17049),(-12562),(-134996),0,13954,1358,0,448,0,312,0,0,1446,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,3,⟨(-160748),53261,(-3737),(-8957),(-783),(-220609),0,22225,568,0,138,0,0,0,0,614,0,0,430,0,0,0,0,0,0,4111,0,0⟩⟩,
    ⟨6,4,⟨(-216426),142927,(-33347),(-13675),24828,(-406184),7720,42548,0,0,0,0,0,0,0,924,0,0,140,2998,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,1,⟨6781,(-2),13412,(-13182),(-4889),5997,0,0,2344,0,0,0,353,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,2,⟨(-150458),11050,6788,(-10659),(-299),(-218426),0,20943,2298,0,0,0,118,0,0,454,0,0,1666,222,0,0,0,0,0,4153,0,0⟩⟩,
    ⟨7,3,⟨(-210642),110429,(-23885),(-11511),20759,(-406803),0,42521,0,0,0,0,0,0,0,2124,0,0,2360,1282,0,0,0,0,0,0,0,0⟩⟩,
    ⟨8,1,⟨(-150443),(-34894),42988,(-14157),(-25810),(-74521),0,0,4318,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7215,0,0⟩⟩,
    ⟨8,2,⟨(-210636),38707,(-15078),(-1801),17847,(-444589),3011,40190,0,0,0,0,0,0,0,0,0,0,0,3874,0,0,0,0,0,0,0,0⟩⟩,
    ⟨9,1,⟨(-187222),(-43917),14670,(-4763),6036,(-364609),0,34656,1874,0,0,0,0,0,0,0,0,0,0,0,0,663,0,0,0,0,0,0⟩⟩,
    ⟨10,0,⟨(-210630),(-160112),66323,9433,(-30090),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

def cols15 : ℕ → Column
  | 3 => ⟨300905,0,0,0⟩
  | 4 => ⟨150452,0,0,0⟩
  | 5 => ⟨75226,0,0,0⟩
  | 6 => ⟨30090,0,0,0⟩
  | 7 => ⟨0,0,0,0⟩
  | _ => ⟨(-21493),0,0,0⟩

def planes15 : List Ticket :=
  [
    ⟨97,32,⟨53340,902714,0,(-23617),(-150452),0,0⟩⟩,
    ⟨98,32,⟨29920,902714,6413,(-21810),(-150452),0,0⟩⟩,
    ⟨99,32,⟨331,902714,13500,(-19327),(-150452),0,0⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs15_0 : startPairs info15 10 18 3 rows15 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs15_1 : startPairs info15 10 18 3 (rows15.drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs15_2 : startPairs info15 10 18 3 ((rows15.drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs15_3 : startPairs info15 10 18 3 (((rows15.drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs15_4 : startPairs info15 10 18 3 ((((rows15.drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs15_5 : startPairs info15 10 18 3 (((((rows15.drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs15_6 : startPairs info15 10 18 3 ((((((rows15.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs15_7 : startPairs info15 10 18 4 (((((((rows15.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs15_8 : startPairs info15 10 18 5 ((((((((rows15.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs15_9 : allPairs info15 10 18 (((((((((rows15.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 5) = true := by decide +kernel

lemma pairs15 : allPairs info15 10 18 rows15 = true :=
  combine_pairs info15 10 18 rows15 3 pairs15_0 (combine_pairs info15 10 18 (rows15.drop 3) 3 pairs15_1 (combine_pairs info15 10 18 ((rows15.drop 3).drop 3) 3 pairs15_2 (combine_pairs info15 10 18 (((rows15.drop 3).drop 3).drop 3) 3 pairs15_3 (combine_pairs info15 10 18 ((((rows15.drop 3).drop 3).drop 3).drop 3) 3 pairs15_4 (combine_pairs info15 10 18 (((((rows15.drop 3).drop 3).drop 3).drop 3).drop 3) 3 pairs15_5 (combine_pairs info15 10 18 ((((((rows15.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) 3 pairs15_6 (combine_pairs info15 10 18 (((((((rows15.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) 4 pairs15_7 (combine_pairs info15 10 18 ((((((((rows15.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) 5 pairs15_8 (pairs15_9)))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices15 : planes15.all (priced info15 10 18 32 rows15 cols15) = true := by decide +kernel

lemma check15 : verifies info15 10 18 32 32 97 99 rows15 cols15 planes15 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs15,by decide +kernel,prices15⟩

lemma stop15 (b : Frame) (ha : b.a = 10) (he : b.E = 18) (bot : 32 ≤ b.q)
    (top : b.q ≤ 32) (hh : 2 ≤ b.H) : False := by
  refine exclusion b info15 10 18 32 32 97 99 rows15 cols15 planes15 check15 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 6 → _; omega,
    hh,Nat.zero_le _,(by intro eq; cases eq),(by intro eq; cases eq)⟩

def info16 : Info := ⟨7,0,0,true,false⟩

def rows16 : List Entry :=
  [
    ⟨1,2,⟨(-52),(-25264),(-10476),17871,40,80840,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨(-3),(-41663),(-11874),18636,47,61315,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,4,⟨(-52),(-59429),(-13131),20361,40,57131,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,5,⟨(-19414),(-35931),(-9213),7466,(-2726),27174,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9536,0,0,0,0,0,0,0⟩⟩,
    ⟨1,6,⟨(-158504),(-49654),(-3816),1597,(-43648),4481,4720,0,21052,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3002⟩⟩,
    ⟨1,7,⟨(-287146),3,7401,(-19897),(-70067),(-45902),30357,0,28220,0,0,3424,0,0,0,0,0,0,0,0,0,0,17168,0,0,0,0,0⟩⟩,
    ⟨1,8,⟨(-272856),190538,(-5705),(-49735),(-47982),(-79075),36922,0,9050,0,0,8860,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨(-612),790,(-9429),18493,(-40),79955,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨(-332),(-16067),(-10506),18540,0,70745,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨(-332),(-32452),(-11834),18791,0,53481,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,4,⟨(-612),(-51308),(-11497),18770,(-40),51492,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,5,⟨(-164272),(-15594),(-7363),8197,(-33782),(-8293),4586,0,2114,0,0,0,0,4124,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,6,⟨(-205684),(-22953),9328,4483,(-38288),(-101480),19234,0,8952,0,0,9090,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3514⟩⟩,
    ⟨2,7,⟨(-249089),108344,0,(-16473),(-48147),(-129987),24920,0,12110,0,0,9226,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,1,⟨(-661),8580,(-9391),19821,(-47),60191,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨(-332),(-8076),(-10578),19906,0,51009,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨(-332),(-24176),(-11796),19868,0,42011,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,4,⟨(-52),(-40298),(-10227),17868,40,27843,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,5,⟨(-160884),(-20113),(-4068),9702,(-33726),(-32319),7732,0,0,0,1720,0,0,3218,0,0,584,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,6,⟨(-249991),67702,(-5844),7040,(-28020),(-208665),11954,9234,0,0,0,5318,0,0,2281,0,0,0,0,0,0,0,7047,0,0,0,0,0⟩⟩,
    ⟨4,1,⟨(-661),16684,(-9393),21078,(-47),40593,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨(-332),1,(-10536),21094,0,31659,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨(-3727),(-16096),(-11175),20946,(-485),20874,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-33197),(-3453),(-12041),13801,(-7263),9847,0,0,0,0,1056,0,0,4,0,616,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,5,⟨(-138491),(-32492),(-9431),15457,(-7731),(-143571),7564,14650,0,0,658,0,0,172,0,0,18,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,1,⟨(-52),23814,(-9287),22624,40,20089,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨(-248),8275,(-10578),22309,12,12260,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨12905,37140,(-16149),14536,1891,14435,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,4,⟨(-93731),20867,(-15122),13179,136,(-122745),758,13587,0,0,68,0,0,0,0,0,0,0,50,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,1,⟨(-3),31850,(-9346),24136,47,(-492),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨29726,72982,(-18468),14620,4294,12337,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,3,⟨(-71319),81436,(-22261),6043,7948,(-141311),0,14381,1148,0,0,0,0,0,0,0,0,0,0,1214,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,1,⟨42592,92169,(-19156),17395,6132,(-38101),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,2,⟨(-21906),154534,(-13535),(-9638),(-3444),(-28121),0,2892,5300,0,0,0,0,0,0,2046,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨8,1,⟨50782,113156,(-21457),14690,7302,(-55979),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

def cols16 : ℕ → Column
  | 3 => ⟨184923,0,0,0⟩
  | 4 => ⟨69670,6261,0,0⟩
  | 5 => ⟨20616,8621,0,0⟩
  | 6 => ⟨10474,3199,0,0⟩
  | _ => ⟨332,0,0,0⟩

def planes16 : List Ticket :=
  [
    ⟨97,33,⟨1499793,553777,69553,(-383733),(-91964),0,0⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs16_0 : startPairs info16 10 18 4 rows16 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs16_1 : startPairs info16 10 18 4 (rows16.drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs16_2 : startPairs info16 10 18 4 ((rows16.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs16_3 : startPairs info16 10 18 4 (((rows16.drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs16_4 : startPairs info16 10 18 4 ((((rows16.drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs16_5 : startPairs info16 10 18 5 (((((rows16.drop 4).drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs16_6 : allPairs info16 10 18 ((((((rows16.drop 4).drop 4).drop 4).drop 4).drop 4).drop 5) = true := by decide +kernel

lemma pairs16 : allPairs info16 10 18 rows16 = true :=
  combine_pairs info16 10 18 rows16 4 pairs16_0 (combine_pairs info16 10 18 (rows16.drop 4) 4 pairs16_1 (combine_pairs info16 10 18 ((rows16.drop 4).drop 4) 4 pairs16_2 (combine_pairs info16 10 18 (((rows16.drop 4).drop 4).drop 4) 4 pairs16_3 (combine_pairs info16 10 18 ((((rows16.drop 4).drop 4).drop 4).drop 4) 4 pairs16_4 (combine_pairs info16 10 18 (((((rows16.drop 4).drop 4).drop 4).drop 4).drop 4) 5 pairs16_5 (pairs16_6))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices16 : planes16.all (priced info16 10 18 33 rows16 cols16) = true := by decide +kernel

lemma check16 : verifies info16 10 18 33 33 97 97 rows16 cols16 planes16 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs16,by decide +kernel,prices16⟩

lemma stop16 (b : Frame) (ha : b.a = 10) (he : b.E = 18) (bot : 33 ≤ b.q)
    (top : b.q ≤ 33) (hh : 0 = b.H) (mv : b.m ≤ 97) : False := by
  refine exclusion b info16 10 18 33 33 97 97 rows16 cols16 planes16 check16 ?_
    ha he bot top b.lo mv
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 7 → _; omega,
    hh.le,Nat.zero_le _,fun _ => hh,(by intro eq; cases eq)⟩

def info17 : Info := ⟨7,0,0,true,false⟩

def rows17 : List Entry :=
  [
    ⟨1,2,⟨0,345929,(-53234),(-26687),0,22259,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨(-1435),240066,(-39112),(-16434),(-205),16810,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,4,⟨0,127559,(-35117),3167,0,11772,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,5,⟨(-3213),(-121474),(-821),25874,(-687),6528,0,0,228,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,6,⟨(-26418),(-158239),10062,24858,(-5574),1285,0,0,1800,0,0,0,0,0,0,0,0,0,0,0,173,0,0,0,0,0,0,0⟩⟩,
    ⟨1,7,⟨(-28883),(-169699),22346,19790,(-4181),(-19570),4961,0,0,0,0,4180,0,0,0,0,0,0,0,0,0,0,6072,0,0,0,0,0⟩⟩,
    ⟨1,8,⟨1309,5,6236,(-4525),187,(-17466),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨48727,731021,(-87855),(-76252),6961,34155,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨21714,476919,(-62463),(-45809),3102,25844,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨0,337254,(-58586),(-20641),0,14666,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,4,⟨0,(-2750),(-14081),12093,0,9422,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,5,⟨(-5663),(-88088),903,17511,(-1213),4179,0,0,404,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,6,⟨(-26579),(-122993),13762,16693,(-5023),(-13762),1946,0,1226,0,0,1344,0,0,0,0,0,0,0,0,0,0,1301,0,0,0,0,0⟩⟩,
    ⟨2,7,⟨(-26585),(-46502),11968,1032,(-5686),(-19637),4346,0,1852,0,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,1,⟨45892,620030,(-75332),(-64780),6556,27055,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨0,545701,(-70041),(-53811),0,16113,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨0,123505,(-25257),(-4862),0,12316,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,4,⟨0,2901,(-10043),7425,0,7072,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,5,⟨(-22078),(-41034),2287,6977,(-4636),(-3458),785,0,0,0,308,0,0,476,0,0,254,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,6,⟨(-45557),(-30254),11693,3580,(-7010),(-40800),3848,0,50,0,0,2144,0,0,108,0,0,0,0,0,0,0,2190,0,0,0,0,114⟩⟩,
    ⟨4,1,⟨0,1085016,(-129266),(-114938),0,16113,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨0,338554,(-44202),(-33360),0,14226,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨0,133126,(-22510),(-9291),0,8519,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-7553),46824,(-8894),(-2783),(-1581),2427,0,0,58,0,146,0,0,70,0,274,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,5,⟨(-26579),2297,1537,(-1685),0,(-35096),1447,3797,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,1,⟨0,626321,(-76520),(-65703),0,12316,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨0,306489,(-38615),(-31724),0,8519,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨0,155124,(-21120),(-15110),0,4723,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,4,⟨(-26572),100328,(-9697),(-12985),9,(-33641),297,3795,0,0,2,0,0,0,0,22,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,1,⟨0,484100,(-58939),(-51631),0,8519,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨0,293438,(-34642),(-32599),0,4723,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,3,⟨(-26572),201370,(-22090),(-24764),1276,(-40355),0,4344,0,0,0,0,0,0,0,0,0,0,0,182,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,1,⟨0,446952,(-53032),(-49234),0,(-6814),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,2,⟨4095,288742,(-31756),(-34393),585,(-4167),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨8,1,⟨9093,361396,(-40746),(-42608),1299,(-7680),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

def cols17 : ℕ → Column
  | 3 => ⟨37966,0,0,0⟩
  | 4 => ⟨18983,0,0,0⟩
  | 5 => ⟨7593,633,0,0⟩
  | 6 => ⟨3797,0,0,0⟩
  | _ => ⟨0,0,0,0⟩

def planes17 : List Ticket :=
  [
    ⟨98,33,⟨75515,113900,0,(-17464),(-18983),0,0⟩⟩,
    ⟨99,33,⟨251,113900,2747,(-3542),(-18983),0,0⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs17_0 : startPairs info17 10 18 4 rows17 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs17_1 : startPairs info17 10 18 4 (rows17.drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs17_2 : startPairs info17 10 18 4 ((rows17.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs17_3 : startPairs info17 10 18 4 (((rows17.drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs17_4 : startPairs info17 10 18 4 ((((rows17.drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs17_5 : startPairs info17 10 18 5 (((((rows17.drop 4).drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs17_6 : allPairs info17 10 18 ((((((rows17.drop 4).drop 4).drop 4).drop 4).drop 4).drop 5) = true := by decide +kernel

lemma pairs17 : allPairs info17 10 18 rows17 = true :=
  combine_pairs info17 10 18 rows17 4 pairs17_0 (combine_pairs info17 10 18 (rows17.drop 4) 4 pairs17_1 (combine_pairs info17 10 18 ((rows17.drop 4).drop 4) 4 pairs17_2 (combine_pairs info17 10 18 (((rows17.drop 4).drop 4).drop 4) 4 pairs17_3 (combine_pairs info17 10 18 ((((rows17.drop 4).drop 4).drop 4).drop 4) 4 pairs17_4 (combine_pairs info17 10 18 (((((rows17.drop 4).drop 4).drop 4).drop 4).drop 4) 5 pairs17_5 (pairs17_6))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices17 : planes17.all (priced info17 10 18 33 rows17 cols17) = true := by decide +kernel

lemma check17 : verifies info17 10 18 33 33 98 99 rows17 cols17 planes17 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs17,by decide +kernel,prices17⟩

lemma stop17 (b : Frame) (ha : b.a = 10) (he : b.E = 18) (bot : 33 ≤ b.q)
    (top : b.q ≤ 33) (hh : 0 = b.H) (mu : 98 ≤ b.m) : False := by
  refine exclusion b info17 10 18 33 33 98 99 rows17 cols17 planes17 check17 ?_
    ha he bot top mu b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 7 → _; omega,
    hh.le,Nat.zero_le _,fun _ => hh,(by intro eq; cases eq)⟩

def info18 : Info := ⟨7,1,0,false,false⟩

def rows18 : List Entry :=
  [
    ⟨1,2,⟨12251,264388,(-36124),(-25884),791,76284,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨10907,138504,(-21479),(-13432),623,61940,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,4,⟨16979,(-8708),(-6332),3835,746,46652,0,0,636,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,5,⟨(-44310),(-2),(-711),(-1708),(-10804),23838,0,0,4474,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1775⟩⟩,
    ⟨1,6,⟨(-60340),(-28241),6549,(-1268),(-18594),4206,4054,0,9974,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2013⟩⟩,
    ⟨1,7,⟨(-72554),(-27644),12240,(-3273),(-20463),(-19077),9890,0,10098,0,0,2648,0,0,0,0,0,0,0,0,0,0,6537,0,0,0,0,0⟩⟩,
    ⟨1,8,⟨(-72548),(-8538),13644,(-4008),(-14258),(-39661),8592,0,3894,0,0,5916,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨45227,327105,(-41896),(-33423),4913,74801,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨11139,229547,(-34151),(-21052),652,74278,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨(-23797),106920,(-15957),(-10150),(-3715),41142,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,4,⟨(-41445),21916,(-5086),(-1156),(-7797),23566,0,0,0,0,0,0,0,938,0,0,0,0,0,0,0,0,259,0,0,0,0,0⟩⟩,
    ⟨2,5,⟨(-68180),4395,759,(-1109),(-14246),1224,1963,0,622,0,0,0,0,1942,0,0,0,0,0,0,0,0,1116,368,0,0,0,0⟩⟩,
    ⟨2,6,⟨(-72654),1460,6603,58,(-11859),(-34783),4920,0,1474,0,0,2882,0,0,0,0,0,0,0,0,0,0,1608,0,0,3158,0,0⟩⟩,
    ⟨2,7,⟨(-72548),8619,11279,(-2537),(-11578),(-54060),6949,0,1490,0,0,4576,0,0,0,0,276,0,0,0,0,0,0,0,0,0,0,680⟩⟩,
    ⟨2,8,⟨(-111769),17925,12377,(-3835),(-12962),(-102233),6548,5914,668,0,0,3692,0,0,0,0,0,0,0,0,0,0,6166,0,0,0,0,0⟩⟩,
    ⟨3,1,⟨15227,313236,(-40941),(-31448),1163,68233,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨14419,193635,(-26979),(-19651),1062,54308,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨4867,102108,(-15389),(-10496),(-132),38259,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,4,⟨(-11205),30255,(-5753),(-2475),(-2943),15636,0,0,62,0,386,0,0,118,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,5,⟨(-63959),24688,(-1692),(-3045),(-6966),(-43505),2195,4387,86,0,444,0,0,562,0,0,0,0,0,0,0,0,158,0,0,4679,0,0⟩⟩,
    ⟨3,6,⟨(-68187),25339,1766,(-3230),(-4982),(-66631),3652,5121,362,0,0,778,0,0,115,0,0,0,0,0,0,0,629,0,0,799,0,0⟩⟩,
    ⟨3,7,⟨(-77399),42616,844,(-6669),(-1870),(-99625),3534,9924,460,0,0,20,0,0,149,0,0,0,0,0,0,0,0,0,0,0,0,256⟩⟩,
    ⟨4,1,⟨15771,266971,(-34206),(-27990),1231,52682,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨(-8485),145032,(-17728),(-15630),(-1801),25003,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨(-1077),62663,(-8935),(-6307),(-875),12769,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-41421),49923,(-5648),(-5928),(-4012),(-27216),1263,3294,0,0,312,0,0,156,0,172,0,0,0,0,0,0,0,0,0,4417,0,0⟩⟩,
    ⟨4,5,⟨(-59750),38196,(-2302),(-5256),(-2847),(-64374),2759,6621,0,0,256,0,0,42,0,0,4,0,0,0,0,0,0,0,0,2932,0,0⟩⟩,
    ⟨4,6,⟨(-78689),51291,(-1423),(-7030),(-1163),(-100044),2854,10531,102,0,0,68,0,0,53,0,0,0,0,0,0,0,1728,0,0,0,0,0⟩⟩,
    ⟨5,1,⟨(-37957),165418,(-15366),(-18951),(-5485),13269,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨(-10669),107034,(-11589),(-12212),(-2074),9893,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨(-30181),88869,(-10564),(-9878),(-3055),(-21668),0,2774,82,0,6,0,119,192,0,0,0,0,0,0,0,0,0,0,0,682,0,0⟩⟩,
    ⟨5,4,⟨(-51268),68876,(-6617),(-8692),(-890),(-62685),1152,6818,0,0,70,0,0,0,0,0,0,0,6,0,0,0,0,0,0,2428,0,0⟩⟩,
    ⟨5,5,⟨(-84706),84545,(-6282),(-11035),554,(-117127),2145,13146,0,0,0,0,0,0,0,0,0,0,34,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,1,⟨(-26733),165363,(-14874),(-19757),(-4082),6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨(-21869),122969,(-12743),(-13962),(-5476),(-1100),0,0,214,0,0,0,270,208,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,3,⟨(-47047),102646,(-11596),(-12826),1651,(-71921),0,7886,38,0,0,0,0,0,0,100,0,0,0,106,0,0,0,0,0,1755,0,0⟩⟩,
    ⟨6,4,⟨(-90789),114593,(-11846),(-15012),3906,(-144075),865,16298,0,0,0,0,0,0,0,16,0,0,20,386,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,1,⟨20739,142283,(-18716),(-16115),1852,5066,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,2,⟨(-41429),139304,(-13636),(-18876),(-83),(-54932),0,6358,690,0,0,0,0,0,0,60,0,0,0,36,0,0,0,0,0,224,0,0⟩⟩,
    ⟨7,3,⟨(-47072),142592,(-17052),(-19178),7361,(-109475),0,11178,0,0,0,0,0,0,0,472,0,0,0,812,0,0,0,0,0,0,0,0⟩⟩,
    ⟨8,1,⟨(-41461),160775,(-10142),(-19987),(-5941),(-40114),0,0,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3510,0,0⟩⟩,
    ⟨8,2,⟨(-47060),189735,(-20426),(-24367),4636,(-134093),3681,9739,0,0,0,0,0,0,0,0,0,0,0,810,0,1171,0,0,0,0,0,0⟩⟩,
    ⟨9,1,⟨(-47060),206509,(-12675),(-29718),(-4663),(-71481),0,3190,1130,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨10,0,⟨(-47054),208869,(-9779),(-29801),(-7568),0,0,0,846,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

def cols18 : ℕ → Column
  | 3 => ⟨82917,0,0,0⟩
  | 4 => ⟨41459,0,0,0⟩
  | 5 => ⟨20729,0,0,0⟩
  | 6 => ⟨6722,604,0,0⟩
  | 7 => ⟨0,0,0,0⟩
  | _ => ⟨(-5923),0,0,0⟩

def planes18 : List Ticket :=
  [
    ⟨97,33,⟨64925,248757,0,(-17731),(-41459),0,0⟩⟩,
    ⟨98,33,⟨33932,248757,1757,(-12034),(-41459),0,0⟩⟩,
    ⟨99,33,⟨203,248757,3873,(-6042),(-41459),0,0⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs18_0 : startPairs info18 10 18 3 rows18 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs18_1 : startPairs info18 10 18 3 (rows18.drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs18_2 : startPairs info18 10 18 3 ((rows18.drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs18_3 : startPairs info18 10 18 3 (((rows18.drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs18_4 : startPairs info18 10 18 3 ((((rows18.drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs18_5 : startPairs info18 10 18 3 (((((rows18.drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs18_6 : startPairs info18 10 18 3 ((((((rows18.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs18_7 : startPairs info18 10 18 4 (((((((rows18.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs18_8 : startPairs info18 10 18 4 ((((((((rows18.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs18_9 : startPairs info18 10 18 7 (((((((((rows18.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs18_10 : allPairs info18 10 18 ((((((((((rows18.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4).drop 7) = true := by decide +kernel

lemma pairs18 : allPairs info18 10 18 rows18 = true :=
  combine_pairs info18 10 18 rows18 3 pairs18_0 (combine_pairs info18 10 18 (rows18.drop 3) 3 pairs18_1 (combine_pairs info18 10 18 ((rows18.drop 3).drop 3) 3 pairs18_2 (combine_pairs info18 10 18 (((rows18.drop 3).drop 3).drop 3) 3 pairs18_3 (combine_pairs info18 10 18 ((((rows18.drop 3).drop 3).drop 3).drop 3) 3 pairs18_4 (combine_pairs info18 10 18 (((((rows18.drop 3).drop 3).drop 3).drop 3).drop 3) 3 pairs18_5 (combine_pairs info18 10 18 ((((((rows18.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) 3 pairs18_6 (combine_pairs info18 10 18 (((((((rows18.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) 4 pairs18_7 (combine_pairs info18 10 18 ((((((((rows18.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) 4 pairs18_8 (combine_pairs info18 10 18 (((((((((rows18.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) 7 pairs18_9 (pairs18_10))))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices18 : planes18.all (priced info18 10 18 33 rows18 cols18) = true := by decide +kernel

lemma check18 : verifies info18 10 18 33 33 97 99 rows18 cols18 planes18 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs18,by decide +kernel,prices18⟩

lemma stop18 (b : Frame) (ha : b.a = 10) (he : b.E = 18) (bot : 33 ≤ b.q)
    (top : b.q ≤ 33) (hh : 1 ≤ b.H) : False := by
  refine exclusion b info18 10 18 33 33 97 99 rows18 cols18 planes18 check18 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 7 → _; omega,
    hh,Nat.zero_le _,(by intro eq; cases eq),(by intro eq; cases eq)⟩

def info19 : Info := ⟨10,0,0,false,false⟩

def rows19 : List Entry :=
  [
    ⟨1,2,⟨4743,69100,(-40537),17770,759,13164,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨1268,(-1),(-29375),21294,380,10813,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,4,⟨657,(-63389),(-18650),24112,359,9263,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,5,⟨(-2658),(-117509),(-9030),26193,0,6560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,6,⟨(-16773),(-172542),1159,28564,(-2071),486,136,0,362,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,7,⟨(-21405),(-197420),8000,27260,(-862),(-17939),430,1767,170,0,0,348,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,8,⟨(-30763),(-231570),16787,27260,(-3346),(-16683),921,757,84,0,0,1048,0,0,0,0,0,0,0,0,71,0,902,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨20493,140585,(-46688),10510,2715,15425,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨7130,86518,(-37552),12863,1100,12311,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨543,28055,(-27555),15424,332,9352,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,4,⟨(-15084),(-31386),(-16973),18244,(-1566),4130,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,5,⟨(-4143),(-85206),(-7513),20064,(-169),3530,0,0,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,6,⟨(-16277),(-121145),796,20230,(-674),(-10431),258,947,0,0,0,228,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,7,⟨(-24825),(-149521),8620,19404,(-1814),(-18693),781,1249,2,0,0,378,0,16,0,0,0,0,0,0,0,0,100,0,0,0,0,0⟩⟩,
    ⟨2,8,⟨(-27603),(-183308),16802,19306,(-2719),(-18643),857,777,4,0,0,442,0,0,0,0,0,0,0,0,101,0,0,0,0,0,0,0⟩⟩,
    ⟨3,1,⟨(-1144),189008,(-47791),3299,53,11631,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨3269,116627,(-35977),6827,660,9761,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨(-4502),60540,(-26053),9172,(-256),7159,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,4,⟨(-6833),957,(-15637),11889,(-492),3240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,5,⟨(-17709),(-37352),(-7472),12029,(-602),(-12274),232,1449,0,0,28,0,0,60,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,6,⟨(-22251),(-67268),353,11444,(-800),(-20533),637,1800,0,0,0,132,0,0,43,0,0,0,0,0,5,0,0,0,0,0,0,0⟩⟩,
    ⟨3,7,⟨(-21537),(-101329),8425,11320,(-1240),(-18974),672,1241,0,0,0,142,0,0,34,0,0,0,0,0,45,0,0,0,0,0,0,0⟩⟩,
    ⟨4,1,⟨(-1536),215979,(-45754),(-2571),53,9761,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨(-4936),150429,(-34469),482,(-323),6123,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨(-5987),90808,(-23970),2915,(-399),5201,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-13968),47829,(-15736),3858,(-327),(-8405),164,1139,0,0,24,0,2,14,0,8,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,5,⟨(-18404),10604,(-7572),3918,0,(-17984),430,1959,8,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,6,⟨(-17695),(-20626),165,3484,(-288),(-17932),463,1563,10,0,0,0,0,0,39,0,0,0,0,0,7,0,0,0,0,0,0,0⟩⟩,
    ⟨5,1,⟨(-18277),225655,(-39943),(-6712),(-1991),1902,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨(-13832),176576,(-31261),(-5312),(-1386),2335,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨(-7696),134038,(-23956),(-4441),(-363),(-30),0,327,0,0,10,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,4,⟨(-19808),96221,(-15822),(-4273),0,(-19740),357,2193,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,5,⟨(-18035),61197,(-7805),(-4328),(-53),(-19109),409,1870,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,1,⟨(-15540),270796,(-40115),(-14399),(-1600),1022,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨(-9432),221672,(-31701),(-12935),(-787),1526,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,3,⟨(-19957),182945,(-24176),(-12629),0,(-19993),241,2233,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,4,⟨(-19075),147275,(-16086),(-12592),(-53),(-20791),332,2052,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,1,⟨(-12796),307833,(-39151),(-21357),(-1208),142,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,2,⟨(-10059),268968,(-32479),(-20895),53,(-7741),0,870,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,3,⟨(-18396),231582,(-24164),(-20681),(-53),(-20944),496,1955,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨8,1,⟨(-10052),354257,(-39793),(-29067),(-816),(-2043),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨8,2,⟨(-19131),315804,(-32234),(-28759),(-51),(-20831),208,2062,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨9,1,⟨(-20517),399933,(-39979),(-36825),(-366),(-19305),0,1945,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨10,0,⟨(-20517),486600,(-46349),(-45182),(-2311),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩]

def cols19 : ℕ → Column
  | 3 => ⟨18711,0,0,0⟩
  | 4 => ⟨14273,46,0,0⟩
  | 5 => ⟨8962,190,0,0⟩
  | 6 => ⟨6651,0,0,0⟩
  | 7 => ⟨4340,117,0,0⟩
  | _ => ⟨0,51,392,0⟩

def planes19 : List Ticket :=
  [
    ⟨97,34,⟨99180,60547,100247,(-103219),(-5453),0,0⟩⟩,
    ⟨97,35,⟨241151,59512,81736,(-113593),(-5251),0,0⟩⟩,
    ⟨97,36,⟨360269,60014,66831,(-121994),(-5329),0,0⟩⟩,
    ⟨98,34,⟨51074,59567,100512,(-94931),(-5257),0,0⟩⟩,
    ⟨98,35,⟨184822,59485,83574,(-104814),(-5238),0,0⟩⟩,
    ⟨98,36,⟨346280,59858,62411,(-116943),(-5284),0,0⟩⟩,
    ⟨99,34,⟨210,58587,101083,(-86336),(-5061),0,0⟩⟩,
    ⟨99,35,⟨157911,58960,81035,(-98618),(-5107),0,0⟩⟩,
    ⟨99,36,⟨306885,59340,61838,(-109678),(-5154),0,0⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs19_0 : startPairs info19 10 18 3 rows19 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs19_1 : startPairs info19 10 18 3 (rows19.drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs19_2 : startPairs info19 10 18 3 ((rows19.drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs19_3 : startPairs info19 10 18 3 (((rows19.drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs19_4 : startPairs info19 10 18 3 ((((rows19.drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs19_5 : startPairs info19 10 18 3 (((((rows19.drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs19_6 : startPairs info19 10 18 3 ((((((rows19.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs19_7 : startPairs info19 10 18 4 (((((((rows19.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs19_8 : startPairs info19 10 18 4 ((((((((rows19.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs19_9 : startPairs info19 10 18 7 (((((((((rows19.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma pairs19_10 : allPairs info19 10 18 ((((((((((rows19.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4).drop 7) = true := by decide +kernel

lemma pairs19 : allPairs info19 10 18 rows19 = true :=
  combine_pairs info19 10 18 rows19 3 pairs19_0 (combine_pairs info19 10 18 (rows19.drop 3) 3 pairs19_1 (combine_pairs info19 10 18 ((rows19.drop 3).drop 3) 3 pairs19_2 (combine_pairs info19 10 18 (((rows19.drop 3).drop 3).drop 3) 3 pairs19_3 (combine_pairs info19 10 18 ((((rows19.drop 3).drop 3).drop 3).drop 3) 3 pairs19_4 (combine_pairs info19 10 18 (((((rows19.drop 3).drop 3).drop 3).drop 3).drop 3) 3 pairs19_5 (combine_pairs info19 10 18 ((((((rows19.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) 3 pairs19_6 (combine_pairs info19 10 18 (((((((rows19.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3) 4 pairs19_7 (combine_pairs info19 10 18 ((((((((rows19.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4) 4 pairs19_8 (combine_pairs info19 10 18 (((((((((rows19.drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 3).drop 4).drop 4) 7 pairs19_9 (pairs19_10))))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices19_0 : (planes19.take 4).all (priced info19 10 18 34 rows19 cols19) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices19_1 : ((planes19.drop 4).take 4).all (priced info19 10 18 34 rows19 cols19) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2500 in
lemma prices19_2 : ((planes19.drop 4).drop 4).all (priced info19 10 18 34 rows19 cols19) = true := by decide +kernel

lemma prices19 : planes19.all (priced info19 10 18 34 rows19 cols19) = true :=
  combine_prices planes19 _ 4 prices19_0 (combine_prices (planes19.drop 4) _ 4 prices19_1 (prices19_2))

lemma check19 : verifies info19 10 18 34 36 97 99 rows19 cols19 planes19 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,pairs19,by decide +kernel,prices19⟩

lemma stop19 (b : Frame) (ha : b.a = 10) (he : b.E = 18) (bot : 34 ≤ b.q)
    (top : b.q ≤ 36) : False := by
  refine exclusion b info19 10 18 34 36 97 99 rows19 cols19 planes19 check19 ?_
    ha he bot top b.lo b.hi
  exact ⟨Nat.sub_le_sub_right top 26,by change 6 ≤ 10 → _; omega,
    Nat.zero_le _,Nat.zero_le _,(by intro eq; cases eq),(by intro eq; cases eq)⟩

lemma close_ten (b : Frame) (ha : b.a = 10) (he : b.E = 18) (lo : 30 ≤ b.q) : False := by
  have g : b.g = b.q - 26 := rfl
  by_cases a : b.q = 30
  · have k := rare b 4 (by omega) (by decide)
    rcases show 0 = b.N 4 ∨ 1 = b.N 4 ∨ 2 = b.N 4 by omega with nn | nn | nn
    · exact stop5 b ha he lo a.le nn
    · exact stop6 b ha he lo a.le nn
    · exact stop7 b ha he lo a.le nn
  by_cases c : b.q = 31
  · have k := rare b 5 (by omega) (by decide)
    rcases show 0 = b.N 5 ∨ 1 = b.N 5 ∨ 2 = b.N 5 by omega with nn | nn | nn
    · exact stop8 b ha he c.ge c.le nn
    · exact stop9 b ha he c.ge c.le nn
    · exact stop10 b ha he c.ge c.le nn
  by_cases d : b.q = 32
  · rcases show 0 = b.H ∨ 1 = b.H ∨ 2 ≤ b.H by omega with hh | hh | hh
    · have k := rare b 6 (by omega) (by decide)
      rcases show 0 = b.N 6 ∨ 1 = b.N 6 ∨ 2 = b.N 6 by omega with nn | nn | nn
      · exact stop11 b ha he d.ge d.le hh nn
      · exact stop12 b ha he d.ge d.le hh nn
      · exact stop13 b ha he d.ge d.le hh nn
    · exact stop14 b ha he d.ge d.le hh
    · exact stop15 b ha he d.ge d.le hh
  by_cases e : b.q = 33
  · by_cases hh : 0 = b.H
    · by_cases m : b.m ≤ 97
      · exact stop16 b ha he e.ge e.le hh m
      · exact stop17 b ha he e.ge e.le hh (by omega)
    · exact stop18 b ha he e.ge e.le (by omega)
  exact stop19 b ha he (by omega) (q_bound b ha he)

lemma clash : Closes := by
  intro b r
  rcases r with ⟨he,left⟩ | ⟨he,right⟩
  · rcases left with ⟨ha|ha,q⟩ | ⟨ha,q⟩
    · exact stop0 b ha he b.qlo q
    · exact stop1 b ha he b.qlo q
    · exact stop2 b ha he b.qlo q
  · rcases right with ⟨ha,q⟩ | ⟨ha,q⟩ | ⟨ha,q⟩
    · obtain ⟨x,hx,dx⟩ := b.witness ha he
      exact stop3 b ha he q.ge q.le (has_ten b x hx dx)
    · exact stop4 b ha he q.ge q.le
    · exact close_ten b ha he q

end Ten

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1.H2 :=
  Ten.finish Ten.clash
