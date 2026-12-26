import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378348
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378724

/- Index the incidence matrix by one independent set and its exterior
   vertices. Three choices of independent set lead to eleven small
   tables of integer multipliers. Each table is verified in the kernel.
   In particular the table generator is not needed to check the proof. -/
open Finset
namespace Family
open SimpleGraph
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1

/- The independent side A has a points. O consists of k centers whose
   common neighborhood is A, with k equal to zero or one. Removing A
   and O leaves the rows C. For a row x, S x is its support in A
   and D x its neighborhood in C. -/
abbrev Points := Finset (Fin 25)
def minor (d s : ℕ) := d - 2*s
def star (d s : ℕ) := d + 2 - 2*s

def tax (a k q d : ℕ) :=
  if a+k = 11 ∧ d = 10 then (if k = 1 then q else 30) else 26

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
  side : (a = 10 ∧ k = 1 ∧ q ≤ 29) ∨ (a = 11 ∧ k ≤ 1)
  na : A.card = a
  nc : C.card + a + k = 25
  lo : 97 ≤ m
  hi : m ≤ 99
  qlo : 26 ≤ q
  qhi : q ≤ 75
  limit : ∀ x, d x ≤ a+k-1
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
  pair : ∀ x ∈ C, ∀ y ∈ D x, d x + d y ≤ 19
  wt : ∀ x ∈ C, (∑ p ∈ S x, d p) + (∑ y ∈ D x, d y) + tax a k q (d x) ≤ m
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

set_option maxHeartbeats 550000 in
lemma realize (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (lo : 97 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 99)
    (pos : ∀ x, 3 ≤ G.degree x)
    (bad : ∀ S : Points, (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (L : Layout G) (a k : ℕ) (na : L.A.card = a) (nk : L.O.card = k)
    (deg : ∀ x, G.degree x ≤ a+k-1)
    (q : ℕ) (weight : (∑ z ∈ L.A, G.degree z) + q = G.edgeFinset.card)
    (side : (a = 10 ∧ k = 1 ∧ q ≤ 29) ∨ (a = 11 ∧ k ≤ 1))
    (lim : ∀ x, (∑ y ∈ G.neighborFinset x, G.degree y) + tax a k q (G.degree x) ≤
      G.edgeFinset.card) : Nonempty Frame := by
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
    pair := ?_
    wt := ?_
    pin := by rw [← nk,← na]; exact layout_pin G L tf bad
    budget := by rw [← nk,← na]; exact layout_budget G L bad q weight
  }⟩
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
  · intro x _ y hy
    exact degree_pair G maxd bad tf x y ((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1)
  · intro x hx
    have h := lim x
    have dis : Disjoint (G.neighborFinset x \ A) (S x) :=
      disjoint_sdiff_inter (G.neighborFinset x) A
    have eq : G.neighborFinset x \ A = D x := rest x hx
    rw [← eq, add_comm (∑ a ∈ S x, G.degree a), ← sum_union dis,
      show (G.neighborFinset x \ A) ∪ S x = G.neighborFinset x from sdiff_union_inter _ _]
    exact h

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

/- First prefer a center of degree eleven. With no such center, use a
   degree-ten center of greatest neighborhood weight if this weight is at
   least m-29. Otherwise use the given independent set with no center. -/
lemma reduce_to_frame (clash : ∀ _b : Frame, False) : H1 := by
  intro G _ tf sat lo hi deg cap bad _pinned _pair B bi nb
  have pos (x) := (deg x).1
  let W (x) := ∑ y ∈ G.neighborFinset x, G.degree y
  let m := G.edgeFinset.card
  have wt (v) : W v + 26 ≤ m := (cap _ (independent_neighbors G tf v)).2
  have eq (v) : W v + (m - W v) = m := Nat.add_sub_of_le (by have := wt v; omega)
  apply fun h : Nonempty Frame => Nonempty.elim h clash
  by_cases large : ∃ v, G.degree v = 11
  · obtain ⟨v,hv⟩ := large
    refine realize G tf sat lo hi pos bad (centered G tf sat v) 11 1
      ((G.card_neighborFinset_eq_degree v).trans hv) (card_singleton v)
      (fun x => (deg x).2) (m-W v) (eq v) (by omega) ?_
    intro x
    simpa [tax] using wt x
  have ten (x) : G.degree x ≤ 10 := by
    have d := (deg x).2
    have n : G.degree x ≠ 11 := fun h => large ⟨x,h⟩
    omega
  by_cases high : ∃ v, G.degree v = 10 ∧ m ≤ W v + 29
  · obtain ⟨u,hu,near⟩ := high
    let T := univ.filter fun y => G.degree y = 10
    have mem : u ∈ T := mem_filter.mpr ⟨mem_univ _,hu⟩
    obtain ⟨v,hv,best⟩ := exists_max_image T W ⟨u,mem⟩
    have dv := (mem_filter.mp hv).2
    have w := best u mem
    refine realize G tf sat lo hi pos bad (centered G tf sat v) 10 1
      ((G.card_neighborFinset_eq_degree v).trans dv) (card_singleton v)
      ten (m-W v) (eq v) (by omega) ?_
    intro x
    change W x + tax 10 1 (m-W v) (G.degree x) ≤ m
    by_cases dx : G.degree x = 10
    · have h := best x (mem_filter.mpr ⟨mem_univ _,dx⟩)
      simp [tax,dx]
      have := eq v
      omega
    · simpa [tax,dx] using wt x
  have hits (x) (hx : x ∈ Bᶜ \ (∅ : Points)) : 1 ≤ (G.neighborFinset x ∩ B).card := by
    have xb := mem_compl.mp (mem_sdiff.mp hx).1
    by_contra hn
    have no (y) (hy : y ∈ B) (e : G.Adj x y) : False :=
      hn (card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr e,hy⟩⟩)
    have ind : ∀ y ∈ insert x B, ∀ z ∈ insert x B, ¬ G.Adj y z := by
      intro y hy' z hz'
      rcases mem_insert.mp hy' with rfl | hy <;> rcases mem_insert.mp hz' with rfl | hz
      · exact G.loopless.irrefl _
      · exact no _ hz
      · exact fun e => no _ hy e.symm
      · exact bi _ hy _ hz
    have h := (cap _ ind).1
    rw [card_insert_of_notMem xb,nb] at h
    omega
  let L : Layout G := ⟨B,∅,bi,by simp,hits⟩
  have w := (cap B bi).2
  refine realize G tf sat lo hi pos bad L 11 0 nb rfl ten
    (m-∑ a ∈ B, G.degree a) (Nat.add_sub_of_le ?_) (by omega) ?_
  · change (∑ a ∈ B, G.degree a) ≤ G.edgeFinset.card
    omega
  · intro x
    change W x + tax 11 0 _ (G.degree x) ≤ m
    by_cases dx : G.degree x = 10
    · have h : ¬ m ≤ W x + 29 := fun h => high ⟨x,dx,h⟩
      simp [tax,dx]
      omega
    · simpa [tax,dx] using wt x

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

lemma sparse_profit (b : Frame) (hq : b.q ≤ 29) :
    (∑ x ∈ b.C, (2 * b.p x - 1)) ≤ 9 := by
  refine gain_limit b.C b.D b.p ?_ (fun x hx => (b.inner x hx).1) ?_ ?_
  · intro x hx y hy
    exact ⟨fun h => (b.edge x hx y h).1,fun h => (b.edge y hy x h).1⟩
  · exact fun x hx y _ h => (b.edge x hx y h).2.2
  · intro T ht
    have low : b.g ≤ 3 := by dsimp only [Frame.g]; omega
    exact (low_budget b T ht).trans (Nat.add_le_add_right low _)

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

structure Column where
  d : ℤ
  l : ℕ

structure Plane where
  r : ℤ
  b : ℤ
  s : ℤ
  t : ℤ
  d : ℤ

def credit (j s d : ℕ) (g : ℕ) : ℤ :=
  (aCount j s : ℤ)*g - subtotal j s s d s

def basePrice (a k m q s t : ℕ) (r : Rates) : ℤ :=
  let g := q - 26
  r.c*s + r.n*(24-(a:ℤ)-k) + r.s*((m:ℤ)-q-((k*a:ℕ):ℤ)-s) + r.t*(2*(q:ℤ)-t) - r.o*(((k*s:ℕ):ℤ)+s) + r.a*t +
  (r.g:ℤ)*g + (r.w:ℤ)*((m:ℤ)-tax a k q (s+t)) + (r.u:ℤ)*credit 1 s (s+t) g +
  (r.v:ℤ)*credit 2 s (s+t) g + (r.z:ℤ)*credit 3 s (s+t) g +
  (r.p:ℤ)*s*(((k * min s (a-s):ℕ):ℤ)-26)

def colPrice (k q c : ℕ) (h : Column) : ℤ :=
  h.d*((c:ℤ)-k) + (h.l:ℤ)*((q-26:ℕ)+c : ℕ)

def baseFace (s : ℕ) (r : Rates) (z w i : ℕ) (e : Bool) : ℤ :=
  let d := z+w
  r.n + r.s*z + r.t*w + r.o*i + r.a*(if e then (1:ℕ) else 0) +
  (r.g:ℤ)*(if e then minor d z else 0) + (r.w:ℤ)*(if e then d else 0) +
  (r.u:ℤ)*subtotal 1 s i d z + (r.v:ℤ)*subtotal 2 s i d z +
  (r.z:ℤ)*subtotal 3 s i d z - (r.p:ℤ)*(if e then 0 else pinnedPay s i d z)

def baseLink (s : ℕ) (r : Rates) (c : ℕ) : ℤ :=
  r.c + ((r.w:ℤ) - r.o - (r.u:ℤ)*coef 1 s - (r.v:ℤ)*coef 2 s - (r.z:ℤ)*coef 3 s)*c

def colLink (h : Column) (s t : ℕ) : ℤ :=
  h.d + (h.l:ℤ)*star (s+t) s

abbrev Frame.e (b : Frame) (x y) := decide (y ∈ b.D x)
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

lemma column_bound (b : Frame) (a) (ha : a ∈ b.A) (h : Column) :
    (∑ x ∈ b.col a, colLink h (b.s x) (b.t x)) ≤ colPrice b.k b.q (b.d a) h := by
  have changeD : (∑ x ∈ b.col a, colLink h (b.s x) (b.t x)) =
      ∑ x ∈ b.col a, (h.d + (h.l:ℤ)*b.f x) := by
    refine sum_congr rfl fun x hx => ?_
    have d : b.s x + b.t x = b.d x := (b.rows x (mem_filter.mp hx).1).2.2.1
    rw [colLink,d]
  have size : (b.col a).card + b.k = b.d a := (b.cols a ha).1
  have eq : ((b.col a).card : ℤ) = (b.d a : ℤ) - b.k := by omega
  rw [changeD, sum_add_distrib, sum_const, nsmul_eq_mul, eq, mul_comm _ h.d,
    ← mul_sum, ← Nat.cast_sum, colPrice]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr (star_bound b a ha)) (Int.natCast_nonneg _)) _

set_option maxHeartbeats 800000 in
lemma base_bound (b : Frame) (x) (hx : x ∈ b.C) (r : Rates) :
    (∑ y ∈ b.C.erase x, b.val0 x r y) + (∑ a ∈ b.S x, baseLink (b.s x) r (b.d a)) ≤
      basePrice b.a b.k b.m b.q (b.s x) (b.t x) r := by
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
      (b.m:ℤ) - tax b.a b.k b.q (b.d x) - lim := by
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

def face (s t : ℕ) (r : Rates) (z w i : ℕ) (e : Bool) :=
  baseFace s r z w i e + extraFace s t r z w i e

def rowLink (s : ℕ) (r : Rates) (c : ℕ) := baseLink s r c + extraLink s r c

def price (a k m q s t : ℕ) (r : Rates) :=
  basePrice a k m q s t r + extraPrice a k m q s t r

abbrev Frame.val (b : Frame) (x) (r : Rates) (y) :=
  face (b.s x) (b.t x) r (b.s y) (b.t y) (b.over x y) (b.e x y)

lemma row_bound (b : Frame) (x) (hx : x ∈ b.C) (r : Rates) :
    (∑ y ∈ b.C.erase x, b.val x r y) + (∑ a ∈ b.S x, rowLink (b.s x) r (b.d a)) ≤
      price b.a b.k b.m b.q (b.s x) (b.t x) r := by
  simp only [Frame.val,face,rowLink,sum_add_distrib,price]
  rw [add_add_add_comm]
  exact add_le_add (base_bound b x hx r) (extra_bound b x hx r)

lemma mass_bound (b : Frame) (mass : ℕ) (small : mass = 0 ∨ b.q ≤ 29) :
    (mass:ℤ)*(∑ x ∈ b.C, ((2*b.p x-1 : ℕ):ℤ)) ≤ 9*(mass:ℤ) := by
  rcases small with rfl | low
  · simp
  rw [← Nat.cast_sum,mul_comm 9]
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (sparse_profit b low)) (Int.natCast_nonneg _)

def ceilingValue (a k m q mass : ℕ) (u : Plane) : ℤ :=
  (25-(a:ℤ)-k)*u.r + (a:ℤ)*u.b + ((m:ℤ)-q-(k:ℤ)*a)*(u.s+u.d) + 2*q*u.t + 9*mass

lemma combine (b : Frame) (R : Fin 25 → Rates) (H : Fin 25 → Column) (u : Plane)
    (mass : ℕ) (small : mass = 0 ∨ b.q ≤ 29)
    (pair : ∀ x ∈ b.C, ∀ y ∈ b.C, x ≠ y →
      0 ≤ b.val x (R x) y + b.val y (R y) x)
    (link : ∀ x ∈ b.C, ∀ a ∈ b.S x,
      0 ≤ rowLink (b.s x) (R x) (b.d a) + colLink (H a) (b.s x) (b.t x))
    (rows : ∀ x ∈ b.C, price b.a b.k b.m b.q (b.s x) (b.t x) (R x) ≤
      u.r + u.s*b.s x + u.t*b.t x + (mass:ℤ)*((2*minor (b.s x+b.t x) (b.s x)-1:ℕ):ℤ))
    (cols : ∀ a ∈ b.A, colPrice b.k b.q (b.d a) (H a) ≤ u.b + u.d*((b.d a:ℤ)-b.k))
    (neg : ceilingValue b.a b.k b.m b.q mass u < 0) : False := by
  have p := sum_pairs b.C (fun x y => b.val x (R x) y) pair
  have l := sum_links b (fun x a => rowLink (b.s x) (R x) (b.d a))
    (fun a x => colLink (H a) (b.s x) (b.t x)) link
  have r := sum_le_sum (s := b.C) fun x hx =>
    (row_bound b x hx (R x)).trans (rows x hx)
  have c := sum_le_sum (s := b.A) fun a ha =>
    (column_bound b a ha (H a)).trans (cols a ha)
  have h : 0 ≤ (∑ x ∈ b.C, (u.r + u.s*b.s x + u.t*b.t x +
      (mass:ℤ)*((2*minor (b.s x+b.t x) (b.s x)-1:ℕ):ℤ))) +
      ∑ a ∈ b.A, (u.b + u.d*((b.d a:ℤ)-b.k)) := by
    refine le_trans ?_ (add_le_add r c)
    rw [sum_add_distrib, add_assoc]
    exact add_nonneg p l
  obtain ⟨totS,totT⟩ := row_totals b
  have totA := b.defA
  have ss : ∑ x ∈ b.C, (b.s x:ℤ) = (b.m:ℤ)-b.q-(b.k:ℤ)*b.a := by
    rw [← Nat.cast_sum,← Nat.cast_mul]
    omega
  have ts : ∑ x ∈ b.C, (b.t x:ℤ) = 2*(b.q:ℤ) := by rw [← Nat.cast_sum]; omega
  have aa : ∑ a ∈ b.A, (b.d a:ℤ) = (b.m:ℤ)-b.q := by rw [← Nat.cast_sum]; omega
  have credit : (∑ x ∈ b.C, ((2*minor (b.s x+b.t x) (b.s x)-1:ℕ):ℤ)) =
      ∑ x ∈ b.C, ((2*b.p x-1 : ℕ):ℤ) := by
    refine sum_congr rfl fun x hx => ?_
    rw [show b.s x+b.t x = b.d x from (b.rows x hx).2.2.1]
  have nc : (b.C.card:ℤ) = 25-(b.a:ℤ)-b.k := by have := b.nc; omega
  have cap := mass_bound b mass small
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
    nc, b.na, ss, ts, aa,credit] at h
  unfold ceilingValue at neg
  linarith only [h,cap,neg]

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

def comparePair (a g : ℕ) (x y : Entry) : Bool :=
  let lo := x.s + y.s - a
  let hi := min x.s y.s
  (if x.profit+y.profit ≤ g then through lo (fun i => decide (0 ≤ both x y i false)) (hi+1-lo) else true) &&
  (if x.s+y.s ≤ a ∧ x.s+x.t+(y.s+y.t) ≤ 19 ∧ x.profit+y.profit ≤ g+2 then
    decide (0 ≤ both x y 0 true) else true)

def allPairs (a g : ℕ) : List Entry → Bool
  | [] => true
  | x :: xs => comparePair a g x x && xs.all (comparePair a g x) && allPairs a g xs

lemma found_pair (a g : ℕ) (xs : List Entry) (ok : allPairs a g xs = true) (x y : Entry)
    (hx : x ∈ xs) (hy : y ∈ xs) : comparePair a g x y = true ∨ comparePair a g y x = true := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [allPairs,Bool.and_eq_true,List.all_eq_true] at ok
    rcases List.mem_cons.mp hx with rfl | tx <;> rcases List.mem_cons.mp hy with rfl | ty
    · exact Or.inl ok.1.1
    · exact Or.inl (ok.1.2 y ty)
    · exact Or.inr (ok.1.2 x tx)
    · exact ih ok.2 tx ty

lemma read_pair (a g : ℕ) (x y : Entry) (i : ℕ) (e : Bool)
    (small : i ≤ x.s) (small' : i ≤ y.s) (large : x.s+y.s ≤ a+i)
    (adj : e = true → i = 0 ∧ x.s+x.t+(y.s+y.t) ≤ 19)
    (amount : x.profit+y.profit ≤ g + if e then 2 else 0)
    (ok : comparePair a g x y = true) : 0 ≤ both x y i e := by
  simp only [comparePair,Bool.and_eq_true] at ok
  cases e with
  | false =>
    have h := ok.1
    rw [if_pos (show x.profit+y.profit ≤ g from amount)] at h
    exact of_decide_eq_true (through_get _ _ _ i (by omega) (by omega) h)
  | true =>
    obtain ⟨rfl,deg⟩ := adj rfl
    have h := ok.2
    rw [if_pos (show x.s+y.s ≤ a ∧ x.s+x.t+(y.s+y.t) ≤ 19 ∧ x.profit+y.profit ≤ g+2 from ⟨by omega,deg,amount⟩)] at h
    exact of_decide_eq_true h

lemma pair_valid (b : Frame) (g : ℕ) (hg : b.g ≤ g) (xs : List Entry) (ok : allPairs b.a g xs = true)
    (R : Fin 25 → Rates) (entries : ∀ x ∈ b.C, (⟨b.s x,b.t x,R x⟩ : Entry) ∈ xs)
    (x) (hx : x ∈ b.C) (y) (hy : y ∈ b.C) (ne : x ≠ y) :
    0 ≤ b.val x (R x) y + b.val y (R y) x := by
  have orient (z) (hz : z ∈ b.C) (w) (hw : w ∈ b.C) (nw : z ≠ w)
      (test : comparePair b.a g ⟨b.s z,b.t z,R z⟩ ⟨b.s w,b.t w,R w⟩ = true)
      (sub : b.S w ⊆ b.A) :
      0 ≤ both ⟨b.s z,b.t z,R z⟩ ⟨b.s w,b.t w,R w⟩ (b.over z w) (b.e z w) := by
    refine read_pair b.a g _ _ _ _ (card_le_card inter_subset_right)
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
      exact ⟨card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp dis),
        by dsimp only [Frame.s,Frame.t]; rw [(b.rows z hz).2.2.1,(b.rows w hw).2.2.1]; exact deg⟩
    · dsimp only [Entry.profit,Frame.s,Frame.t]
      rw [(b.rows z hz).2.2.1,(b.rows w hw).2.2.1]
      simp only [Frame.e,decide_eq_true_eq]
      exact (pair_gain b z w hz hw nw).trans (Nat.add_le_add_right hg _)
  have inter : b.over y x = b.over x y := congrArg Finset.card (inter_comm _ _)
  have sym : b.e y x = b.e x y := by
    simp only [Frame.e,decide_eq_decide]
    exact ⟨fun h => (b.edge y hy x h).1,fun h => (b.edge x hx y h).1⟩
  unfold Frame.val
  rcases found_pair b.a g xs ok _ _ (entries x hx) (entries y hy) with t | t
  · rw [inter,sym]
    exact orient x hx y hy ne t (b.rows y hy).1
  · rw [← inter,← sym,add_comm]
    exact orient y hy x hx ne.symm t (b.rows x hx).1

def legal (a k g : ℕ) : List (ℕ × ℕ) :=
  ((List.range 12).flatMap fun s => (List.range 10).map fun t => (s,t)).filter
    (fun p => decide (1 ≤ p.1 ∧ p.2+a ≤ 19 ∧ 3 ≤ p.1+p.2 ∧ p.1+p.2 ≤ a+k-1 ∧
      (p.2 = 0 → p.1 = a) ∧ minor (p.1+p.2) p.1 ≤ g))

lemma row_legal (b : Frame) (g : ℕ) (hg : b.g ≤ g) (x) (hx : x ∈ b.C) :
    (b.s x,b.t x) ∈ legal b.a b.k g := by
  have side := b.side
  have ad := b.limit x
  have ld := b.positive x
  have ht : b.t x + b.a ≤ 19 := (b.inner x hx).2
  obtain ⟨_,_,st,pos,empty⟩ := b.rows x hx
  have d : b.s x+b.t x = b.d x := st
  refine List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩
  · exact List.mem_flatMap.mpr ⟨b.s x,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨b.t x,List.mem_range.mpr (by omega),rfl⟩⟩
  · exact ⟨pos,ht,ld.trans_eq d.symm,d.trans_le ad,empty,
      by rw [show (b.s x,b.t x).1 + (b.s x,b.t x).2 = b.d x from d]
         exact (p_bound b x hx).trans hg⟩

structure Ticket where
  m : ℕ
  q : ℕ
  u : Plane

def links (a : ℕ) (xs : List Entry) (h : ℕ → Column) : Bool :=
  xs.all fun x => through 3 (fun c =>
    if x.t+c+a ≤ 25 then decide (0 ≤ rowLink x.s x.r c + colLink (h c) x.s x.t)
    else true) (17-a)

def priced (a k mass : ℕ) (xs : List Entry) (h : ℕ → Column) (item : Ticket) : Bool :=
  let m := item.m
  let q := item.q
  let u := item.u
  decide (ceilingValue a k m q mass u < 0) &&
  through 3 (fun c => decide (colPrice k q c (h c) ≤ u.b + u.d*((c:ℤ)-k))) (17-a) &&
  xs.all fun x =>
    if minor (x.s+x.t) x.s ≤ q-26 then
      decide (price a k m q x.s x.t x.r ≤ u.r + u.s*x.s + u.t*x.t +
        (mass:ℤ)*((2*x.profit-1:ℕ):ℤ))
    else true

def keys (xs : List Entry) := xs.map fun x => (x.s,x.t)
def domain (ks : List Ticket) := ks.map fun k => (k.m,k.q)

lemma represented (b : Frame) (g : ℕ) (hg : b.g ≤ g) (xs : List Entry)
    (covers : keys xs = legal b.a b.k g) :
    ∃ R : Fin 25 → Rates, ∀ x ∈ b.C, (⟨b.s x,b.t x,R x⟩ : Entry) ∈ xs := by
  have one (x : Fin 25) : ∃ r : Rates, x ∈ b.C → (⟨b.s x,b.t x,r⟩ : Entry) ∈ xs := by
    by_cases hx : x ∈ b.C
    · have h := row_legal b g hg x hx
      rw [← covers] at h
      obtain ⟨⟨s,t,r⟩,mem,e⟩ := List.mem_map.mp h
      have eq : (s,t) = (b.s x,b.t x) := e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨r,fun _ => mem⟩
    · exact ⟨⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,fun h => False.elim (hx h)⟩
  exact ⟨fun x => Classical.choose (one x), fun x => Classical.choose_spec (one x)⟩

def rectangle (lo hi : ℕ) : List (ℕ × ℕ) :=
  [97,98,99].flatMap fun m => (List.range (hi+1-lo)).map fun i => (m,lo+i)

abbrev verifies (a k lo hi mass : ℕ) (xs : List Entry) (h : ℕ → Column) (ks : List Ticket) :=
  keys xs = legal a k (hi-26) ∧ domain ks = rectangle lo hi ∧
  allPairs a (hi-26) xs = true ∧ links a xs h = true ∧ ks.all (priced a k mass xs h) = true

lemma exclusion (b : Frame) (a k lo hi mass : ℕ) (xs : List Entry) (h : ℕ → Column)
    (ks : List Ticket) (checked : verifies a k lo hi mass xs h ks)
    (light : mass = 0 ∨ hi ≤ 29) (ha : b.a = a) (hk : b.k = k)
    (bot : lo ≤ b.q) (top : b.q ≤ hi) : False := by
  subst a k
  obtain ⟨covers,rect,pairs,linked,cap⟩ := checked
  have hg : b.g ≤ hi-26 := Nat.sub_le_sub_right top _
  obtain ⟨R,mem⟩ := represented b _ hg xs covers
  have holds : (b.m,b.q) ∈ domain ks := by
    rw [rect]
    have range : b.m ∈ ([97,98,99] : List ℕ) := by
      have := b.lo
      have := b.hi
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    exact List.mem_flatMap.mpr ⟨b.m,range,List.mem_map.mpr
      ⟨b.q-lo,List.mem_range.mpr (by omega),Prod.ext rfl (Nat.add_sub_of_le bot)⟩⟩
  obtain ⟨⟨m,q,u⟩,kin,e⟩ := List.mem_map.mp holds
  have eq : (m,q) = (b.m,b.q) := e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have good := List.all_eq_true.mp cap _ kin
  simp only [priced, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at good
  refine combine b R (fun a => h (b.d a)) u mass (by omega)
    (pair_valid b _ hg xs pairs R mem) ?_ ?_ ?_ good.1.1
  · intro x hx a ha
    have low := b.positive a
    have high := (b.cols a ((b.rows x hx).1 ha)).2
    have ok := List.all_eq_true.mp linked _ (mem x hx)
    have z := through_get _ _ _ (b.d a) low (by omega) ok
    rw [if_pos (t_link b x hx a ha)] at z
    exact of_decide_eq_true z
  · intro x hx
    have z := good.2 _ (mem x hx)
    have low : minor (b.s x+b.t x) (b.s x) ≤ b.q - 26 := by
      rw [show b.s x + b.t x = b.d x from (b.rows x hx).2.2.1]
      exact p_bound b x hx
    rw [if_pos low] at z
    exact of_decide_eq_true z
  · intro a ha
    have high := (b.cols a ha).2
    exact of_decide_eq_true (through_get _ _ _ (b.d a) (b.positive a) (by omega) good.1.2)

/- The column and row second moments give a short upper bound on
   q. This also keeps the final arithmetic checks small. -/
lemma moments (b : Frame) :
    (∑ a ∈ b.A, (b.col a).card * b.d a) + (∑ x ∈ b.C, b.t x * b.d x) +
      26 * b.C.card ≤ b.C.card * b.m := by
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
  have ok : (∑ x ∈ b.C, ((∑ a ∈ b.S x, b.d a) + (∑ y ∈ b.D x, b.d y) + 26)) ≤
      ∑ _x ∈ b.C, b.m := by
    refine sum_le_sum fun x hx => le_trans ?_ (b.wt x hx)
    apply Nat.add_le_add_left
    have := b.qlo
    unfold tax
    split_ifs <;> omega
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,first,second,mul_comm _ 26] at ok
  exact ok

lemma q_bound (b : Frame) : b.q ≤ 39 := by
  have side := b.side
  have n := b.nc
  have lo := b.lo
  have sumA := b.defA
  have sumC := b.defC
  have sumS := (row_totals b).1
  have m := moments b
  have col : (∑ p ∈ b.A, ((b.col p).card * b.d p + 30 + b.k*b.d p)) ≥
      ∑ p ∈ b.A, 11*b.d p := by
    refine sum_le_sum fun p hp => ?_
    have lim := b.limit p
    have id : (b.col p).card + b.k = b.d p := (b.cols p hp).1
    have h : ∀ d : Fin 12, 11*d.val ≤ d.val*d.val + 30 := by decide
    rw [add_right_comm, ← add_mul, id]
    exact h ⟨b.d p,by omega⟩
  have row : (∑ x ∈ b.C, (b.t x * b.d x + 90 + 11*b.s x)) ≥
      ∑ x ∈ b.C, 19*b.d x := by
    refine sum_le_sum fun x hx => ?_
    have lim := b.limit x
    have h : ∀ D : Fin 12, 19*D.val ≤ D.val*D.val+90 := by decide
    have left := h ⟨b.d x,by omega⟩
    have right := Nat.mul_le_mul_right (b.s x) (show b.d x ≤ 11 by omega)
    have st : b.s x + b.t x = b.d x := (b.rows x hx).2.2.1
    change 19*b.d x ≤ b.d x*b.d x + 90 at left
    calc
      _ ≤ b.d x*b.d x + 90 := left
      _ = b.t x*b.d x+90+b.d x*b.s x := by
        rw [mul_comm (b.d x) (b.s x),add_right_comm,← add_mul,add_comm (b.t x),st]
      _ ≤ _ := Nat.add_le_add_left right _
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,b.na] at col row
  rcases side with small | ⟨eleven,cap⟩
  · omega
  rcases show b.k = 0 ∨ b.k = 1 by omega with hk | hk
  · have size : b.C.card = 14 := by omega
    rw [eleven,hk] at sumC sumS
    rw [eleven,hk,zero_mul,add_zero] at col
    rw [size] at row m
    omega
  · have size : b.C.card = 13 := by omega
    rw [eleven,hk] at sumC sumS
    rw [eleven,hk,one_mul] at col
    rw [size] at row m
    omega

/- Bound the memory used in reducing the integer tests by splitting the list
   of rows. The tail of each block is compared with all remaining rows. -/
def startPairs (a g : ℕ) : ℕ → List Entry → Bool
  | 0, _ => true
  | _+1, [] => true
  | n+1, x::xs => comparePair a g x x && xs.all (comparePair a g x) && startPairs a g n xs

lemma combine_pairs (a g : ℕ) (xs : List Entry) (n : ℕ)
    (test : startPairs a g n xs = true) (rest : allPairs a g (xs.drop n) = true) :
    allPairs a g xs = true := by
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

def rows0 : List Entry :=
  [
    ⟨1,2,⟨(-18),30279,(-1879),(-7176),5191,12205,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨(-13690),17495,(-1244),(-5414),2685,6298,0,0,797,0,0,0,0,0,0,0⟩⟩,
    ⟨1,4,⟨(-65682),29130,(-1787),(-6697),(-6408),(-7331),3146,0,3391,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨3774,34050,(-1538),(-7519),5665,16701,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨(-20346),15694,(-799),(-4505),2650,14629,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨(-57202),12686,(-669),(-3374),(-3194),4750,0,0,1237,0,0,0,0,0,0,0⟩⟩,
    ⟨2,4,⟨(-67650),24650,(-1526),(-5049),(-5908),(-5601),3144,0,1831,407,0,0,0,0,0,0⟩⟩,
    ⟨2,5,⟨(-88990),36062,(-1959),(-6427),(-10345),(-14456),4851,0,1797,1137,0,0,0,0,0,0⟩⟩,
    ⟨3,1,⟨(-11874),20930,310,(-5758),3709,13857,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨(-24738),15779,(-1348),(-3212),2101,10977,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨(-58826),10231,(-917),(-1659),(-3492),6093,0,0,85,208,415,0,0,0,0,0⟩⟩,
    ⟨3,4,⟨(-77096),17506,(-729),(-2804),(-6919),(-6409),3219,0,246,369,547,0,0,0,0,0⟩⟩,
    ⟨3,5,⟨(-83036),25929,(-1514),(-3669),(-8264),(-13111),5093,0,479,415,664,0,0,0,0,0⟩⟩,
    ⟨3,6,⟨(-89316),40071,(-2673),(-3676),(-8536),(-23963),5311,0,792,157,788,697,0,0,0,0⟩⟩,
    ⟨4,1,⟨(-19650),14061,(-1025),(-2356),2737,33388,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨(-21578),10217,(-1730),(-1222),2496,11041,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨(-42922),8474,(-1539),(-571),(-1005),5940,0,0,155,86,54,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-71128),16513,(-1359),(-1271),(-6181),(-3451),2661,0,147,0,733,0,0,0,0,0⟩⟩,
    ⟨4,5,⟨(-83816),21612,(-806),(-1175),(-7681),(-17570),5730,0,114,123,353,337,0,0,0,0⟩⟩,
    ⟨4,6,⟨(-88519),28710,(-1995),(-612),(-7541),(-23550),6188,0,206,44,232,522,0,0,0,0⟩⟩,
    ⟨4,7,⟨(-89717),42208,(-3656),(-2474),(-7853),(-24342),6174,0,237,149,109,249,0,0,0,0⟩⟩,
    ⟨5,1,⟨(-24866),9972,(-662),(-558),2085,4979,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨(-25858),4192,(-885),122,1601,6318,0,0,0,0,60,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨(-48130),10755,(-1756),469,(-2023),865,0,0,0,0,200,0,0,0,0,0⟩⟩,
    ⟨5,4,⟨(-65200),16096,(-1242),(-59),(-4861),(-7664),2757,0,191,0,274,134,0,0,0,0⟩⟩,
    ⟨5,5,⟨(-71121),19690,(-2022),574,(-5190),(-13746),5200,0,0,0,226,226,0,0,0,0⟩⟩,
    ⟨5,6,⟨(-77102),25017,(-2718),698,(-5753),(-18193),5790,0,88,0,169,298,0,0,0,0⟩⟩,
    ⟨6,1,⟨(-19818),4568,(-851),883,2716,3212,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨(-47970),14054,(-745),197,(-2333),(-3394),0,0,0,0,153,0,0,0,0,0⟩⟩,
    ⟨6,3,⟨(-59138),16440,(-718),561,(-3839),(-11140),1495,0,0,0,164,102,0,0,0,0⟩⟩,
    ⟨6,4,⟨(-59246),20099,(-2394),1734,(-2883),(-16929),2644,130,0,0,80,240,0,0,0,0⟩⟩,
    ⟨6,5,⟨(-65428),20990,(-2511),2380,(-3704),(-18974),4472,0,0,0,64,344,0,0,0,0⟩⟩,
    ⟨7,1,⟨(-22922),5839,1208,(-1292),1274,8615,0,0,1054,0,0,0,0,0,0,0⟩⟩,
    ⟨7,2,⟨(-59252),20765,1267,(-1117),(-4571),(-22333),6636,0,227,0,142,98,0,0,0,0⟩⟩,
    ⟨7,3,⟨(-59178),18467,(-447),1655,(-3689),(-22999),3204,0,0,0,99,191,0,0,0,0⟩⟩,
    ⟨7,4,⟨(-59264),22757,(-2481),2906,(-2801),(-22866),2836,0,0,0,39,247,0,0,0,0⟩⟩,
    ⟨8,1,⟨(-24570),753,2066,(-361),1039,4208,0,0,1083,0,0,0,0,0,0,0⟩⟩,
    ⟨8,2,⟨(-59282),18093,5254,(-1877),(-3671),(-33560),7888,0,1452,0,0,431,0,0,0,0⟩⟩,
    ⟨8,3,⟨(-59186),23921,(-764),2321,(-3465),(-32581),4837,0,0,0,60,216,0,0,0,0⟩⟩,
    ⟨9,1,⟨(-59234),(-5053),3441,5375,(-2306),(-18882),0,0,95,0,0,0,0,0,0,0⟩⟩,
    ⟨9,2,⟨(-59226),3598,3454,3102,(-2720),(-30808),6350,0,510,0,0,0,0,0,0,0⟩⟩,
    ⟨10,1,⟨(-59234),(-7110),5353,4853,(-2211),(-14865),0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨11,0,⟨(-59234),0,6791,3289,(-2211),0,0,0,0,0,0,0,0,0,0,0⟩⟩]

def cols0 : ℕ → Column
  | 3 => ⟨70532,0⟩
  | 4 => ⟨58547,1118⟩
  | 5 => ⟨49963,1671⟩
  | 6 => ⟨45968,1076⟩
  | 7 => ⟨43757,263⟩
  | _ => ⟨41546,0⟩

def planes0 : List Ticket :=
  [
    ⟨97,26,⟨(-3724),95847,(-7092),(-43625),28090⟩⟩,
    ⟨97,27,⟨(-18680),100987,(-4934),(-40562),27277⟩⟩,
    ⟨97,28,⟨(-32995),106128,(-2552),(-38041),26464⟩⟩,
    ⟨97,29,⟨(-52885),111269,224,(-34707),25651⟩⟩,
    ⟨98,26,⟨(-1955),95847,(-7462),(-44037),28090⟩⟩,
    ⟨98,27,⟨(-17479),100987,(-5113),(-41066),27277⟩⟩,
    ⟨98,28,⟨(-32034),106128,(-2854),(-38374),26464⟩⟩,
    ⟨98,29,⟨(-51084),111269,10,(-35355),25651⟩⟩,
    ⟨99,26,⟨114,95847,(-7759),(-44597),28090⟩⟩,
    ⟨99,27,⟨(-15397),100987,(-5469),(-41556),27277⟩⟩,
    ⟨99,28,⟨(-30535),106128,(-3179),(-38729),26464⟩⟩,
    ⟨99,29,⟨(-51596),111269,0,(-35647),25651⟩⟩]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs0_0 : startPairs 11 3 4 rows0 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs0_1 : startPairs 11 3 4 (rows0.drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs0_2 : startPairs 11 3 4 ((rows0.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs0_3 : startPairs 11 3 4 (((rows0.drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs0_4 : startPairs 11 3 4 ((((rows0.drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs0_5 : startPairs 11 3 5 (((((rows0.drop 4).drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs0_6 : startPairs 11 3 8 ((((((rows0.drop 4).drop 4).drop 4).drop 4).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs0_7 : allPairs 11 3 (((((((rows0.drop 4).drop 4).drop 4).drop 4).drop 4).drop 5).drop 8) = true := by decide +kernel

lemma pairs0 : allPairs 11 3 rows0 = true :=
  combine_pairs 11 3 rows0 4 pairs0_0 (combine_pairs 11 3 (rows0.drop 4) 4 pairs0_1 (combine_pairs 11 3 ((rows0.drop 4).drop 4) 4 pairs0_2 (combine_pairs 11 3 (((rows0.drop 4).drop 4).drop 4) 4 pairs0_3 (combine_pairs 11 3 ((((rows0.drop 4).drop 4).drop 4).drop 4) 4 pairs0_4 (combine_pairs 11 3 (((((rows0.drop 4).drop 4).drop 4).drop 4).drop 4) 5 pairs0_5 (combine_pairs 11 3 ((((((rows0.drop 4).drop 4).drop 4).drop 4).drop 4).drop 5) 8 pairs0_6 (pairs0_7)))))))

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices0_0 : (planes0.take 6).all (priced 11 1 0 rows0 cols0) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices0_1 : (planes0.drop 6).all (priced 11 1 0 rows0 cols0) = true := by decide +kernel

lemma prices0 : planes0.all (priced 11 1 0 rows0 cols0) = true :=
  combine_prices planes0 _ 6 prices0_0 (prices0_1)

lemma check0 : verifies 11 1 26 29 0 rows0 cols0 planes0 :=
  ⟨by decide +kernel,by decide +kernel,pairs0,by decide +kernel,prices0⟩

def rows1 : List Entry :=
  [
    ⟨1,2,⟨52184,122598,(-8733),(-19334),6523,41382,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨54992,62756,(-4484),(-11044),6874,19826,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,4,⟨47320,30796,(-1010),(-7228),5915,4810,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,5,⟨(-37888),59210,(-1637),(-11012),(-14510),(-9504),2841,0,9774,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨80640,145764,(-8803),(-24498),10080,55714,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨49768,78832,(-4561),(-15076),6221,45720,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨21256,41533,(-2875),(-8069),2657,20856,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,4,⟨(-25928),28167,915,(-7232),(-6462),(-675),2529,0,1891,665,0,0,0,0,0,0⟩⟩,
    ⟨2,5,⟨(-75566),45179,1331,(-9066),(-16536),(-16871),5333,0,2103,2154,0,0,0,0,0,0⟩⟩,
    ⟨2,6,⟨(-124076),62492,2730,(-11013),(-26943),(-37500),8909,0,1039,4019,0,0,0,0,0,0⟩⟩,
    ⟨3,1,⟨39512,86515,(-5810),(-15723),4939,113538,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨32440,75185,(-5094),(-13527),4055,35353,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨(-6200),18458,(-200),(-4952),(-1826),18476,0,0,0,0,1051,0,0,0,0,0⟩⟩,
    ⟨3,4,⟨(-41022),23417,1779,(-6007),(-8013),(-3119),3543,0,42,529,652,0,0,0,0,0⟩⟩,
    ⟨3,5,⟨(-69416),33915,2054,(-6505),(-13931),(-18296),5847,0,240,679,1722,0,0,0,0,0⟩⟩,
    ⟨3,6,⟨(-88025),61906,3334,(-7674),(-15483),(-50480),9096,0,279,499,1102,1675,0,0,0,0⟩⟩,
    ⟨3,7,⟨(-124082),104307,5082,(-9642),(-19397),(-90407),12544,0,1530,0,0,3470,0,0,0,0⟩⟩,
    ⟨4,1,⟨67832,77440,(-2560),(-17635),8479,40412,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨6976,53154,(-3013),(-9398),872,16883,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨8744,15307,(-401),(-4564),547,14412,0,0,0,0,182,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-49076),25583,870,(-4666),(-10125),(-3453),3072,0,0,0,1255,6,0,0,0,0⟩⟩,
    ⟨4,5,⟨(-75587),31038,4295,(-3110),(-12438),(-38653),6990,0,0,0,636,1160,0,0,0,0⟩⟩,
    ⟨4,6,⟨(-89474),64537,4568,(-6393),(-14437),(-60961),10271,0,461,0,460,1769,0,0,0,0⟩⟩,
    ⟨4,7,⟨(-102551),68401,5304,(-5997),(-15835),(-67768),12367,0,3,2,431,1577,0,0,0,0⟩⟩,
    ⟨5,1,⟨13024,59104,(-1484),(-11769),1628,10537,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨21240,27801,(-3656),(-4737),2589,19236,0,0,0,0,11,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨(-16464),31241,(-680),(-5720),(-3840),2377,0,0,0,0,297,0,0,0,0,0⟩⟩,
    ⟨5,4,⟨(-38927),32511,846,(-4979),(-7245),(-11841),3238,0,0,0,388,286,0,0,0,0⟩⟩,
    ⟨5,5,⟨(-51110),27797,3151,(-3247),(-8133),(-30530),8092,0,0,0,239,630,0,0,0,0⟩⟩,
    ⟨5,6,⟨(-77909),48205,5407,(-3134),(-11039),(-58825),10654,0,122,0,0,1525,0,0,0,0⟩⟩,
    ⟨6,1,⟨34560,49968,(-1866),(-11395),4320,10819,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨(-8080),52512,(-3081),(-7992),(-2530),(-4677),0,0,0,0,152,0,0,0,0,0⟩⟩,
    ⟨6,3,⟨(-31747),52311,(-1356),(-6356),(-5839),(-20150),554,0,0,0,187,358,0,0,0,0⟩⟩,
    ⟨6,4,⟨(-31728),40433,(-2767),(-5258),(-1574),(-40810),3497,3272,0,0,88,0,0,0,0,0⟩⟩,
    ⟨6,5,⟨(-47145),37576,(-1460),(-4536),(-1656),(-57657),7342,5011,0,0,38,89,0,0,0,0⟩⟩,
    ⟨7,1,⟨25024,61170,(-3615),(-12577),1957,9593,0,0,1171,0,0,0,0,0,0,0⟩⟩,
    ⟨7,2,⟨(-28064),76892,(-1649),(-12472),(-6754),(-21587),1696,0,291,0,197,115,0,0,0,0⟩⟩,
    ⟨7,3,⟨(-31712),53682,(-4745),(-6906),497,(-61766),2949,5061,0,0,40,0,0,0,0,0⟩⟩,
    ⟨7,4,⟨(-31762),48018,(-3043),(-5032),(-501),(-53762),4596,3566,50,0,3,157,0,0,0,0⟩⟩,
    ⟨8,1,⟨(-31736),64709,2308,(-12542),(-5303),(-26778),0,0,1336,0,0,0,0,0,0,0⟩⟩,
    ⟨8,2,⟨(-31736),86618,3610,(-15998),(-5901),(-61061),12292,0,1934,0,0,720,0,0,0,0⟩⟩,
    ⟨8,3,⟨(-31736),78957,(-2662),(-6637),(-4075),(-71517),10607,0,108,0,0,579,0,0,0,0⟩⟩,
    ⟨9,1,⟨(-31736),64182,(-1157),(-7933),(-4263),(-47304),0,0,296,0,0,0,0,0,0,0⟩⟩,
    ⟨9,2,⟨(-31736),73920,(-1908),(-8184),(-3967),(-73206),7295,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨10,1,⟨(-31736),66464,1034,(-9599),(-3967),(-41808),0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨11,0,⟨(-31736),0,15605,(-7663),(-3967),0,0,0,0,0,0,0,0,0,0,0⟩⟩]

def cols1 : ℕ → Column
  | 3 => ⟨65080,901⟩
  | 4 => ⟨23409,4868⟩
  | 5 => ⟨11902,3808⟩
  | 6 => ⟨7934,1491⟩
  | 7 => ⟨4466,45⟩
  | _ => ⟨0,0⟩

def planes1 : List Ticket :=
  [
    ⟨97,30,⟨18880,191053,0,(-13706),(-27293)⟩⟩,
    ⟨98,30,⟨9544,191053,566,(-11766),(-27293)⟩⟩,
    ⟨99,30,⟨36,191053,1097,(-9774),(-27293)⟩⟩]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs1_0 : startPairs 11 4 4 rows1 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs1_1 : startPairs 11 4 4 (rows1.drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs1_2 : startPairs 11 4 4 ((rows1.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs1_3 : startPairs 11 4 4 (((rows1.drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs1_4 : startPairs 11 4 4 ((((rows1.drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs1_5 : startPairs 11 4 4 (((((rows1.drop 4).drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs1_6 : startPairs 11 4 5 ((((((rows1.drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs1_7 : startPairs 11 4 9 (((((((rows1.drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs1_8 : allPairs 11 4 ((((((((rows1.drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 5).drop 9) = true := by decide +kernel

lemma pairs1 : allPairs 11 4 rows1 = true :=
  combine_pairs 11 4 rows1 4 pairs1_0 (combine_pairs 11 4 (rows1.drop 4) 4 pairs1_1 (combine_pairs 11 4 ((rows1.drop 4).drop 4) 4 pairs1_2 (combine_pairs 11 4 (((rows1.drop 4).drop 4).drop 4) 4 pairs1_3 (combine_pairs 11 4 ((((rows1.drop 4).drop 4).drop 4).drop 4) 4 pairs1_4 (combine_pairs 11 4 (((((rows1.drop 4).drop 4).drop 4).drop 4).drop 4) 4 pairs1_5 (combine_pairs 11 4 ((((((rows1.drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) 5 pairs1_6 (combine_pairs 11 4 (((((((rows1.drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 5) 9 pairs1_7 (pairs1_8))))))))

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices1 : planes1.all (priced 11 1 0 rows1 cols1) = true := by decide +kernel

lemma check1 : verifies 11 1 30 30 0 rows1 cols1 planes1 :=
  ⟨by decide +kernel,by decide +kernel,pairs1,by decide +kernel,prices1⟩

def rows2 : List Entry :=
  [
    ⟨1,2,⟨(-37),257468,(-2220),(-43672),4728,78678,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨(-7749),119316,23029,(-30779),3764,56629,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,4,⟨11267,61999,35663,(-20338),6141,31526,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,5,⟨(-101207),41135,51849,(-18511),(-15082),2754,1147,0,6959,0,0,0,0,0,0,0⟩⟩,
    ⟨1,6,⟨(-148415),72642,67025,(-18102),(-20985),(-64524),6698,0,6118,0,0,10345,0,0,0,0⟩⟩,
    ⟨1,7,⟨(-231463),157501,77529,(-23523),(-28668),(-124917),9317,0,299,0,0,17588,0,0,0,0⟩⟩,
    ⟨1,8,⟨(-267538),179041,89552,(-24548),(-39138),(-141798),10077,0,0,0,0,18046,0,0,0,0⟩⟩,
    ⟨2,1,⟨(-3413),319461,(-17905),(-61579),4306,126555,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨1403,182922,9678,(-51162),4908,75488,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨(-40133),109363,23989,(-39163),(-284),48900,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,4,⟨(-89748),30644,42201,(-27644),(-9364),10853,0,0,584,1147,0,0,0,0,0,0⟩⟩,
    ⟨2,5,⟨(-134350),51434,54777,(-30464),(-18967),(-17369),4872,0,2369,1870,0,1002,0,0,0,0⟩⟩,
    ⟨2,6,⟨(-195663),69975,69665,(-28422),(-27659),(-74726),9729,0,783,2012,0,4295,0,0,0,0⟩⟩,
    ⟨2,7,⟨(-207890),132388,80423,(-32369),(-24665),(-117538),10717,0,0,0,0,7967,0,0,0,0⟩⟩,
    ⟨2,8,⟨(-234541),191233,89349,(-35087),(-29138),(-150478),10030,0,0,0,0,8922,0,0,0,0⟩⟩,
    ⟨3,1,⟨10563,264963,(-6310),(-72418),6053,77260,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨(-3413),167957,10135,(-59438),4306,65219,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨(-32813),69583,24047,(-41811),631,41102,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,4,⟨(-76381),32259,41235,(-36584),(-6025),4526,0,0,0,0,1210,434,0,0,0,0⟩⟩,
    ⟨3,5,⟨(-124913),46980,54791,(-38416),(-15294),(-24842),4305,0,425,359,1923,854,0,0,0,0⟩⟩,
    ⟨3,6,⟨(-177754),71590,70940,(-38635),(-21738),(-79414),9645,0,0,0,1646,3084,0,0,0,0⟩⟩,
    ⟨3,7,⟨(-207323),154881,78874,(-44683),(-23792),(-140769),11038,1978,586,0,0,4868,0,0,0,0⟩⟩,
    ⟨3,8,⟨(-213566),165924,90075,(-44126),(-25611),(-135933),10881,0,0,0,0,4557,0,0,0,0⟩⟩,
    ⟨4,1,⟨4299,243110,(-6796),(-78761),5270,65219,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨(-40421),104570,16010,(-60300),(-320),31790,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨(-15661),41562,27537,(-50564),2535,31579,0,0,0,0,80,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-106009),45056,42493,(-48969),(-12838),(-5768),2339,0,0,0,1343,350,0,0,0,0⟩⟩,
    ⟨4,5,⟨(-130116),47609,57457,(-47839),(-14869),(-43299),6580,0,32,0,745,1344,0,0,0,0⟩⟩,
    ⟨4,6,⟨(-159857),78607,71036,(-48901),(-17807),(-87230),10322,0,326,0,49,2636,0,0,0,0⟩⟩,
    ⟨4,7,⟨(-177760),126898,81151,(-52753),(-20023),(-118719),11535,597,527,0,0,3281,0,0,0,0⟩⟩,
    ⟨5,1,⟨(-30805),171515,1762,(-80926),882,34407,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨(-20701),115024,12652,(-71496),2145,32696,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨(-68677),63512,28751,(-62454),(-5862),4003,0,0,0,0,335,164,0,0,0,0⟩⟩,
    ⟨5,4,⟨(-96572),61708,42331,(-60918),(-9813),(-21935),3037,0,18,0,389,660,0,0,0,0⟩⟩,
    ⟨5,5,⟨(-124056),53518,53551,(-60468),(-6809),(-84877),8456,6520,0,0,252,378,0,0,0,0⟩⟩,
    ⟨5,6,⟨(-141948),78784,63906,(-61533),(-6053),(-118132),9430,8702,181,0,0,783,0,0,0,0⟩⟩,
    ⟨6,1,⟨(-41845),143349,3532,(-86541),(-498),14803,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨(-41237),91032,12999,(-76256),(-1992),10908,0,0,0,0,157,0,0,0,0,0⟩⟩,
    ⟨6,3,⟨(-88265),94938,28597,(-72994),(-6852),(-40134),68,0,0,0,55,1120,0,0,0,0⟩⟩,
    ⟨6,4,⟨(-88245),83143,37263,(-74077),(-2054),(-67156),3839,4884,0,0,64,235,0,0,0,0⟩⟩,
    ⟨6,5,⟨(-106148),70148,49136,(-72515),(-395),(-95287),6148,8662,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,1,⟨14627,91249,(-396),(-88529),6456,1822,0,0,0,0,7,0,0,0,0,0⟩⟩,
    ⟨7,2,⟨(-88245),133030,15485,(-87113),(-6298),(-63077),0,0,0,0,0,1306,0,0,0,0⟩⟩,
    ⟨7,3,⟨(-88245),113093,27230,(-85854),(-4806),(-71759),2632,1492,0,0,0,844,0,0,0,0⟩⟩,
    ⟨7,4,⟨(-88245),88452,35751,(-85147),633,(-84580),3596,6931,0,0,0,0,0,0,0,0⟩⟩,
    ⟨8,1,⟨(-88245),144634,2495,(-99558),(-6348),(-73394),0,0,50,0,0,652,0,0,0,0⟩⟩,
    ⟨8,2,⟨(-88245),157544,15978,(-102489),(-6798),(-84028),3700,0,500,0,0,1149,0,0,0,0⟩⟩,
    ⟨8,3,⟨(-88237),113488,21654,(-98973),2329,(-101851),2038,8626,0,0,0,0,0,0,0,0⟩⟩,
    ⟨9,1,⟨(-88245),142101,5824,(-114138),(-6298),(-53445),0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨9,2,⟨(-88245),139332,12755,(-112376),(-2430),(-122160),8820,3868,0,0,0,0,0,0,0,0⟩⟩,
    ⟨10,1,⟨(-88245),142073,4793,(-123263),(-6298),(-67519),0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨11,0,⟨(-88245),154422,(-7645),(-135173),(-6298),0,0,0,0,0,0,0,0,0,0,0⟩⟩]

def cols2 : ℕ → Column
  | 3 => ⟨123151,2997⟩
  | 4 => ⟨72384,5701⟩
  | 5 => ⟨56755,4108⟩
  | 6 => ⟨50457,1349⟩
  | 7 => ⟨44346,0⟩
  | _ => ⟨37861,0⟩

def planes2 : List Ticket :=
  [
    ⟨97,31,⟨81310,272378,(-706214),561883,(-1050)⟩⟩,
    ⟨97,32,⟨64444,281792,(-729363),555745,(-2395)⟩⟩,
    ⟨97,33,⟨55433,291375,(-751158),546610,(-3764)⟩⟩,
    ⟨97,34,⟨103728,300966,(-774304),527395,(-5134)⟩⟩,
    ⟨97,35,⟨160312,310942,(-797659),507170,(-6559)⟩⟩,
    ⟨97,36,⟨206848,320918,(-819270),487983,(-7984)⟩⟩,
    ⟨97,37,⟨275109,330894,(-842158),466240,(-9409)⟩⟩,
    ⟨97,38,⟨374413,340873,(-866873),440845,(-10835)⟩⟩,
    ⟨97,39,⟨513758,350849,(-893757),410716,(-12260)⟩⟩,
    ⟨98,31,⟨43479,272378,(-703721),578957,(-1050)⟩⟩,
    ⟨98,32,⟨33308,281792,(-726244),570823,(-2395)⟩⟩,
    ⟨98,33,⟨23127,291375,(-747452),561379,(-3764)⟩⟩,
    ⟨98,34,⟨69496,300966,(-770432),542384,(-5134)⟩⟩,
    ⟨98,35,⟨135996,310942,(-795977),521899,(-6559)⟩⟩,
    ⟨98,36,⟨185588,320918,(-816738),501518,(-7984)⟩⟩,
    ⟨98,37,⟨253680,330894,(-839617),479795,(-9409)⟩⟩,
    ⟨98,38,⟨354326,340873,(-864410),454242,(-10835)⟩⟩,
    ⟨98,39,⟨504740,350849,(-892131),422834,(-12260)⟩⟩,
    ⟨99,31,⟨(-49),272378,(-700934),596911,(-1050)⟩⟩,
    ⟨99,32,⟨(-9666),281792,(-722284),587472,(-2395)⟩⟩,
    ⟨99,33,⟨(-19155),291375,(-742890),577288,(-3764)⟩⟩,
    ⟨99,34,⟨(-28791),300966,(-763266),566875,(-5134)⟩⟩,
    ⟨99,35,⟨116543,310942,(-792522),534387,(-6559)⟩⟩,
    ⟨99,36,⟨149521,318281,(-813335),516795,(-7105)⟩⟩,
    ⟨99,37,⟨228323,330894,(-836844),493812,(-9409)⟩⟩,
    ⟨99,38,⟨329827,340873,(-861687),468158,(-10835)⟩⟩,
    ⟨99,39,⟨484526,350849,(-889661),436246,(-12260)⟩⟩]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs2_0 : startPairs 11 13 4 rows2 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs2_1 : startPairs 11 13 4 (rows2.drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs2_2 : startPairs 11 13 3 ((rows2.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs2_3 : startPairs 11 13 4 (((rows2.drop 4).drop 4).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs2_4 : startPairs 11 13 3 ((((rows2.drop 4).drop 4).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs2_5 : startPairs 11 13 4 (((((rows2.drop 4).drop 4).drop 3).drop 4).drop 3) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs2_6 : startPairs 11 13 4 ((((((rows2.drop 4).drop 4).drop 3).drop 4).drop 3).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs2_7 : startPairs 11 13 4 (((((((rows2.drop 4).drop 4).drop 3).drop 4).drop 3).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs2_8 : startPairs 11 13 5 ((((((((rows2.drop 4).drop 4).drop 3).drop 4).drop 3).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs2_9 : startPairs 11 13 9 (((((((((rows2.drop 4).drop 4).drop 3).drop 4).drop 3).drop 4).drop 4).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs2_10 : allPairs 11 13 ((((((((((rows2.drop 4).drop 4).drop 3).drop 4).drop 3).drop 4).drop 4).drop 4).drop 5).drop 9) = true := by decide +kernel

lemma pairs2 : allPairs 11 13 rows2 = true :=
  combine_pairs 11 13 rows2 4 pairs2_0 (combine_pairs 11 13 (rows2.drop 4) 4 pairs2_1 (combine_pairs 11 13 ((rows2.drop 4).drop 4) 3 pairs2_2 (combine_pairs 11 13 (((rows2.drop 4).drop 4).drop 3) 4 pairs2_3 (combine_pairs 11 13 ((((rows2.drop 4).drop 4).drop 3).drop 4) 3 pairs2_4 (combine_pairs 11 13 (((((rows2.drop 4).drop 4).drop 3).drop 4).drop 3) 4 pairs2_5 (combine_pairs 11 13 ((((((rows2.drop 4).drop 4).drop 3).drop 4).drop 3).drop 4) 4 pairs2_6 (combine_pairs 11 13 (((((((rows2.drop 4).drop 4).drop 3).drop 4).drop 3).drop 4).drop 4) 4 pairs2_7 (combine_pairs 11 13 ((((((((rows2.drop 4).drop 4).drop 3).drop 4).drop 3).drop 4).drop 4).drop 4) 5 pairs2_8 (combine_pairs 11 13 (((((((((rows2.drop 4).drop 4).drop 3).drop 4).drop 3).drop 4).drop 4).drop 4).drop 5) 9 pairs2_9 (pairs2_10))))))))))

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices2_0 : (planes2.take 6).all (priced 11 1 0 rows2 cols2) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices2_1 : ((planes2.drop 6).take 6).all (priced 11 1 0 rows2 cols2) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices2_2 : (((planes2.drop 6).drop 6).take 6).all (priced 11 1 0 rows2 cols2) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices2_3 : ((((planes2.drop 6).drop 6).drop 6).take 6).all (priced 11 1 0 rows2 cols2) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices2_4 : ((((planes2.drop 6).drop 6).drop 6).drop 6).all (priced 11 1 0 rows2 cols2) = true := by decide +kernel

lemma prices2 : planes2.all (priced 11 1 0 rows2 cols2) = true :=
  combine_prices planes2 _ 6 prices2_0 (combine_prices (planes2.drop 6) _ 6 prices2_1 (combine_prices ((planes2.drop 6).drop 6) _ 6 prices2_2 (combine_prices (((planes2.drop 6).drop 6).drop 6) _ 6 prices2_3 (prices2_4))))

lemma check2 : verifies 11 1 31 39 0 rows2 cols2 planes2 :=
  ⟨by decide +kernel,by decide +kernel,pairs2,by decide +kernel,prices2⟩

def rows3 : List Entry :=
  [
    ⟨1,2,⟨134105,57430,(-2482),(-16263),12181,73674,0,0,492,0,0,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨(-22),39617,9275,(-21756),(-12395),20620,2233,0,10165,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨64256,8022,(-2851),(-2310),4912,72903,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨11750,18810,3024,(-11139),(-6932),61727,0,0,5204,0,0,0,0,403,0,0⟩⟩,
    ⟨2,3,⟨(-100595),38010,10981,(-19987),(-27547),394,11086,0,6925,0,0,0,0,3249,0,0⟩⟩,
    ⟨2,4,⟨(-66064),39976,13365,(-23494),(-22695),(-9803),18541,0,8439,0,0,0,0,2344,0,0⟩⟩,
    ⟨3,1,⟨154562,27995,(-2679),(-11887),14946,62371,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨17915,31509,999,(-11403),(-5000),31445,0,0,1816,0,2947,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨(-64506),20303,5038,(-9166),(-20048),6057,3420,0,4057,0,563,0,0,2011,0,0⟩⟩,
    ⟨3,4,⟨(-87785),35841,8611,(-14682),(-24035),(-16857),13922,0,4679,0,0,0,0,2354,0,0⟩⟩,
    ⟨3,5,⟨(-107546),41736,11583,(-17715),(-24445),(-25808),20952,0,3655,0,5673,0,0,0,0,0⟩⟩,
    ⟨4,1,⟨29336,48500,2758,(-17727),(-4654),25444,0,0,1804,0,1294,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨(-89596),58114,8120,(-19749),(-27210),(-5910),0,0,3827,0,3610,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨(-88987),42455,5278,(-11964),(-23159),(-9661),1976,0,2458,0,2497,0,0,186,0,0⟩⟩,
    ⟨4,4,⟨(-90494),26556,5502,(-7244),(-20472),(-19306),10542,0,2579,0,316,0,500,816,0,0⟩⟩,
    ⟨4,5,⟨(-121252),52305,7921,(-13047),(-26777),(-35358),17561,0,3018,0,0,0,830,1256,0,0⟩⟩,
    ⟨4,6,⟨(-123541),65819,11810,(-19883),(-27898),(-39464),25118,0,3680,0,2272,0,0,0,0,0⟩⟩,
    ⟨5,1,⟨(-34510),61498,4438,(-17778),(-13966),(-29459),0,0,196,0,1096,0,566,0,0,0⟩⟩,
    ⟨5,2,⟨(-86988),63670,5431,(-15173),(-22617),(-39968),0,0,0,0,1596,0,407,0,0,0⟩⟩,
    ⟨5,3,⟨(-89612),67713,4541,(-17057),(-21743),(-39236),0,0,430,0,1733,0,118,0,0,1876⟩⟩,
    ⟨5,4,⟨(-90613),50386,6179,(-12550),(-21444),(-35943),7557,0,1327,0,988,184,0,493,0,974⟩⟩,
    ⟨5,5,⟨(-123534),54589,7153,(-9988),(-26912),(-47663),16988,330,1841,0,15,0,201,1583,923,407⟩⟩,
    ⟨6,1,⟨(-62940),60582,16285,(-33196),(-25353),(-42158),0,0,2606,0,1611,0,0,0,0,2584⟩⟩,
    ⟨6,2,⟨(-89596),70648,11143,(-28788),(-20353),(-72665),0,0,426,0,1323,0,0,0,0,5856⟩⟩,
    ⟨6,3,⟨(-89572),77506,5295,(-19727),(-19263),(-67993),0,0,0,0,891,0,758,0,0,3713⟩⟩,
    ⟨6,4,⟨(-123534),69883,(-169),(-9668),(-14532),(-115722),4603,7324,0,0,335,0,1511,0,0,1917⟩⟩,
    ⟨7,1,⟨(-62940),79486,26370,(-50159),(-23973),(-98892),14976,0,7241,0,0,0,534,1895,0,6822⟩⟩,
    ⟨7,2,⟨(-89626),98351,12235,(-32217),(-22765),(-114575),9175,0,3250,0,0,0,1026,1484,0,5482⟩⟩,
    ⟨7,3,⟨(-89619),96434,3057,(-17447),(-17671),(-108755),5677,0,0,0,265,0,1144,345,314,3563⟩⟩,
    ⟨8,1,⟨(-62923),34335,47111,(-51367),(-19657),(-110683),37009,0,8472,0,0,0,983,0,0,0⟩⟩,
    ⟨8,2,⟨(-89604),84239,21396,(-28952),(-20599),(-151555),25125,0,3377,0,0,0,2334,0,0,0⟩⟩,
    ⟨9,1,⟨(-89612),0,40106,(-29456),(-17730),(-73674),0,0,5175,0,0,0,0,0,0,0⟩⟩,
    ⟨10,0,⟨(-89612),(-31926),45243,(-22765),(-12555),0,0,0,0,0,0,0,0,0,0,0⟩⟩]

def cols3 : ℕ → Column
  | 3 => ⟨71335,0⟩
  | 4 => ⟨53933,0⟩
  | 5 => ⟨36531,0⟩
  | 6 => ⟨19129,0⟩
  | 7 => ⟨1727,0⟩
  | 8 => ⟨(-10828),87⟩
  | _ => ⟨(-20048),0⟩

def planes3 : List Ticket :=
  [
    ⟨97,26,⟨46229,522060,5236,(-19038),(-85283)⟩⟩,
    ⟨97,27,⟨32408,522060,823,(-11324),(-85283)⟩⟩,
    ⟨97,28,⟨(-38),522060,0,(-3448),(-85283)⟩⟩,
    ⟨98,26,⟨42914,522588,6607,(-18233),(-85371)⟩⟩,
    ⟨98,27,⟨25256,522060,2545,(-9850),(-85283)⟩⟩,
    ⟨98,28,⟨(-3266),522060,1486,(-2711),(-85283)⟩⟩,
    ⟨99,26,⟨49672,507195,10455,(-23948),(-82310)⟩⟩,
    ⟨99,27,⟨18977,522588,4458,(-8857),(-85371)⟩⟩,
    ⟨99,28,⟨(-8142),522060,3303,(-1974),(-85283)⟩⟩]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs3_0 : startPairs 10 2 5 rows3 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs3_1 : startPairs 10 2 5 (rows3.drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs3_2 : startPairs 10 2 5 ((rows3.drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs3_3 : startPairs 10 2 8 (((rows3.drop 5).drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs3_4 : allPairs 10 2 ((((rows3.drop 5).drop 5).drop 5).drop 8) = true := by decide +kernel

lemma pairs3 : allPairs 10 2 rows3 = true :=
  combine_pairs 10 2 rows3 5 pairs3_0 (combine_pairs 10 2 (rows3.drop 5) 5 pairs3_1 (combine_pairs 10 2 ((rows3.drop 5).drop 5) 5 pairs3_2 (combine_pairs 10 2 (((rows3.drop 5).drop 5).drop 5) 8 pairs3_3 (pairs3_4))))

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices3_0 : (planes3.take 6).all (priced 10 1 0 rows3 cols3) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices3_1 : (planes3.drop 6).all (priced 10 1 0 rows3 cols3) = true := by decide +kernel

lemma prices3 : planes3.all (priced 10 1 0 rows3 cols3) = true :=
  combine_prices planes3 _ 6 prices3_0 (prices3_1)

lemma check3 : verifies 10 1 26 28 0 rows3 cols3 planes3 :=
  ⟨by decide +kernel,by decide +kernel,pairs3,by decide +kernel,prices3⟩

def rows4 : List Entry :=
  [
    ⟨1,2,⟨68883,14050,(-964),(-4941),3859,34305,0,0,1286,0,0,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨(-21),24446,(-690),(-6771),(-7021),20141,0,0,4510,0,0,0,0,0,0,0⟩⟩,
    ⟨1,4,⟨20418,26867,0,(-8157),(-3642),10186,0,0,3402,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨50748,982,634,(-2241),3130,37295,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨1122,6832,2211,(-4894),(-5067),21951,0,0,2683,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨(-24669),13024,2743,(-6167),(-9504),3536,0,0,3687,0,0,0,0,202,0,0⟩⟩,
    ⟨2,4,⟨(-38141),20394,834,(-5295),(-11813),(-872),0,0,2632,0,0,0,0,1042,0,0⟩⟩,
    ⟨2,5,⟨(-44453),31914,(-1027),(-5849),(-11718),(-2173),740,0,2532,0,0,0,0,650,0,0⟩⟩,
    ⟨3,1,⟨95370,10745,(-880),(-4184),8088,34931,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨26223,3393,572,(-2432),(-1347),20465,0,0,1112,0,640,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨(-25540),13336,2070,(-4445),(-9238),(-317),0,0,1299,377,909,0,0,0,0,0⟩⟩,
    ⟨3,4,⟨(-31821),14635,887,(-3448),(-9877),(-3666),171,0,1661,0,508,0,0,467,0,0⟩⟩,
    ⟨3,5,⟨(-42427),21046,(-10),(-3473),(-10517),(-5010),1174,0,1525,78,551,0,0,140,0,0⟩⟩,
    ⟨3,6,⟨(-46917),29608,(-1161),(-4242),(-11047),(-4105),1776,0,1804,0,774,0,0,77,0,0⟩⟩,
    ⟨4,1,⟨73410,2141,0,(-2131),5099,23065,0,0,0,0,183,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨9591,9163,270,(-1647),(-4977),7477,0,0,147,0,1129,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨(-12917),12095,2369,(-3837),(-7685),(-4294),0,0,939,413,108,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-25501),14101,444,(-2099),(-9172),(-6710),0,0,1036,0,749,0,0,93,0,0⟩⟩,
    ⟨4,5,⟨(-41053),19007,221,(-2343),(-11334),(-9159),1443,0,1058,0,614,0,108,148,0,0⟩⟩,
    ⟨4,6,⟨(-38149),26265,(-1464),(-2606),(-9447),(-6533),1411,0,1251,0,366,0,0,0,0,0⟩⟩,
    ⟨5,1,⟨55914,357,0,(-347),2582,3088,0,0,0,0,101,0,258,0,0,0⟩⟩,
    ⟨5,2,⟨20067,6762,(-531),275,(-2719),(-4646),0,0,0,0,355,0,155,0,0,0⟩⟩,
    ⟨5,3,⟨(-12923),20492,(-463),(-1352),(-7867),(-11451),0,0,164,0,568,0,0,70,0,0⟩⟩,
    ⟨5,4,⟨(-27173),19726,101,(-169),(-9070),(-19545),0,0,261,0,461,290,0,35,0,0⟩⟩,
    ⟨5,5,⟨(-38103),21550,(-1421),(-577),(-9419),(-24265),981,1452,284,0,385,0,0,192,0,0⟩⟩,
    ⟨6,1,⟨40884,(-6605),1269,1539,348,(-12563),0,0,0,0,112,0,283,0,0,0⟩⟩,
    ⟨6,2,⟨(-5196),12229,1783,62,(-6292),(-25444),0,0,0,0,224,0,483,0,0,0⟩⟩,
    ⟨6,3,⟨(-12916),20577,(-267),315,(-7600),(-24504),0,0,0,0,234,0,448,70,0,0⟩⟩,
    ⟨6,4,⟨(-32227),23004,(-2819),1346,(-5809),(-48040),0,3662,0,0,215,0,309,0,0,0⟩⟩,
    ⟨7,1,⟨(-12930),14524,6373,(-2804),(-11936),(-29930),0,0,570,0,0,0,294,976,0,0⟩⟩,
    ⟨7,2,⟨(-12923),17710,2098,998,(-9672),(-38524),265,0,0,0,0,0,396,705,0,0⟩⟩,
    ⟨7,3,⟨(-12873),5912,(-156),2659,(-1615),(-49985),943,3735,0,0,65,0,218,0,0,0⟩⟩,
    ⟨8,1,⟨(-12900),(-17703),9817,3403,(-5225),(-34601),0,0,357,0,0,0,463,0,0,0⟩⟩,
    ⟨8,2,⟨(-12900),18384,2431,2185,(-7338),(-64283),8359,0,360,0,0,0,1518,0,0,0⟩⟩,
    ⟨9,1,⟨(-12153),(-22953),9179,6681,(-3859),(-34305),0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨10,0,⟨(-32215),(-35196),12138,10756,(-6701),0,0,0,0,0,0,0,0,0,0,0⟩⟩]

def cols4 : ℕ → Column
  | 3 => ⟨60220,0⟩
  | 4 => ⟨23421,0⟩
  | 5 => ⟨4550,236⟩
  | 6 => ⟨(-7991),1096⟩
  | 7 => ⟨(-14692),789⟩
  | 8 => ⟨(-18635),0⟩
  | _ => ⟨(-22578),0⟩

def planes4 : List Ticket :=
  [
    ⟨97,29,⟨(-39),220800,58429,(-49938),(-50177)⟩⟩,
    ⟨98,29,⟨(-1542),220800,58632,(-49924),(-50177)⟩⟩,
    ⟨99,29,⟨(-2870),220800,58821,(-49914),(-50177)⟩⟩]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs4_0 : startPairs 10 3 5 rows4 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs4_1 : startPairs 10 3 5 (rows4.drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs4_2 : startPairs 10 3 5 ((rows4.drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs4_3 : startPairs 10 3 6 (((rows4.drop 5).drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs4_4 : allPairs 10 3 ((((rows4.drop 5).drop 5).drop 5).drop 6) = true := by decide +kernel

lemma pairs4 : allPairs 10 3 rows4 = true :=
  combine_pairs 10 3 rows4 5 pairs4_0 (combine_pairs 10 3 (rows4.drop 5) 5 pairs4_1 (combine_pairs 10 3 ((rows4.drop 5).drop 5) 5 pairs4_2 (combine_pairs 10 3 (((rows4.drop 5).drop 5).drop 5) 6 pairs4_3 (pairs4_4))))

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices4 : planes4.all (priced 10 1 22851 rows4 cols4) = true := by decide +kernel

lemma check4 : verifies 10 1 29 29 22851 rows4 cols4 planes4 :=
  ⟨by decide +kernel,by decide +kernel,pairs4,by decide +kernel,prices4⟩

def rows5 : List Entry :=
  [
    ⟨1,2,⟨24271,1404,(-607),(-370),2773,11491,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨21167,0,76,(-904),2385,10730,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨2199,5650,(-3963),2286,14,33892,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨11495,3095,(-2748),1205,1176,30046,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨(-11681),3273,471,(-1402),(-4322),6963,0,0,1213,0,0,0,0,694,0,0⟩⟩,
    ⟨2,4,⟨(-21041),4097,1458,(-2104),(-7376),1415,0,0,827,0,0,0,0,1829,0,0⟩⟩,
    ⟨3,1,⟨3351,10690,(-3962),1207,158,15344,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨2775,6248,(-2885),1208,86,16803,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨(-14241),11635,(-1078),(-1149),(-3182),4958,0,0,71,0,668,0,0,134,0,0⟩⟩,
    ⟨3,4,⟨(-26680),8385,998,(-1809),(-6733),(-2828),849,0,322,0,1029,0,0,544,0,0⟩⟩,
    ⟨3,5,⟨(-32333),5804,2525,(-2435),(-7872),(-6927),3235,0,298,0,1675,0,0,465,0,0⟩⟩,
    ⟨4,1,⟨1975,15274,(-3935),532,(-14),9143,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨3871,10656,(-2431),(-144),223,7382,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨(-3561),8078,(-1207),(-595),(-1351),4860,0,0,0,0,215,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-21003),7209,840,(-1211),(-4556),(-4625),1698,0,65,0,71,0,229,207,0,0⟩⟩,
    ⟨4,5,⟨(-26661),5153,2426,(-1234),(-5221),(-11486),2808,0,98,0,108,211,144,191,0,0⟩⟩,
    ⟨4,6,⟨(-32326),4803,2393,(-1666),(-4675),(-20117),5365,1295,0,0,71,0,55,286,0,0⟩⟩,
    ⟨5,1,⟨1975,20278,(-3908),(-564),(-14),6666,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨5015,18427,(-3064),(-1549),234,7343,0,0,0,0,22,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨(-8777),15754,(-1033),(-2024),(-2498),(-314),0,0,36,0,22,0,161,130,0,0⟩⟩,
    ⟨5,4,⟨(-15331),11814,667,(-1965),(-3514),(-6862),1363,0,79,0,0,81,140,184,0,0⟩⟩,
    ⟨5,5,⟨(-24604),9244,868,(-1976),(-2494),(-21734),2122,2030,18,0,5,0,74,147,0,0⟩⟩,
    ⟨6,1,⟨4711,26134,(-4071),(-2024),328,(-565),0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨815,25282,(-3027),(-2732),(-441),(-1447),0,0,0,0,4,0,121,0,0,0⟩⟩,
    ⟨6,3,⟨(-9666),21737,(-1047),(-2705),(-2163),(-7995),499,0,56,0,0,70,194,40,0,0⟩⟩,
    ⟨6,4,⟨(-16825),14776,(-729),(-2363),(-416),(-24457),151,2412,0,0,0,0,78,0,0,0⟩⟩,
    ⟨7,1,⟨575,34938,(-4161),(-3679),(-431),(-6327),0,0,24,0,0,0,109,0,0,0⟩⟩,
    ⟨7,2,⟨(-9105),35391,(-2551),(-4381),(-2427),(-13685),2522,0,72,0,0,0,107,106,0,0⟩⟩,
    ⟨7,3,⟨(-9685),24657,(-1839),(-3447),(-316),(-18930),0,1326,57,0,0,17,13,11,0,0⟩⟩,
    ⟨8,1,⟨(-9113),44848,(-3350),(-5638),(-2333),(-24681),726,0,237,0,0,0,348,0,0,0⟩⟩,
    ⟨8,2,⟨(-9073),38818,(-2160),(-4835),(-2001),(-23450),550,0,128,0,0,99,83,39,0,0⟩⟩,
    ⟨9,1,⟨(-9113),41922,(-4426),(-5321),439,(-39492),0,1867,0,0,0,0,14,0,0,0⟩⟩]

def cols5 : ℕ → Column
  | 3 => ⟨17156,417⟩
  | 4 => ⟨8223,1524⟩
  | 5 => ⟨3465,1587⟩
  | 6 => ⟨793,1129⟩
  | 7 => ⟨(-687),373⟩
  | _ => ⟨(-2087),0⟩

def planes5 : List Ticket :=
  [
    ⟨97,26,⟨804,93906,0,(-1424),(-13729)⟩⟩,
    ⟨97,27,⟨12124,99571,(-1877),(-2305),(-14485)⟩⟩,
    ⟨97,28,⟨24003,105242,(-3807),(-3250),(-15242)⟩⟩,
    ⟨98,26,⟨(-6007),93906,479,0,(-13729)⟩⟩,
    ⟨98,27,⟨5581,99571,(-1676),(-584),(-14485)⟩⟩,
    ⟨98,28,⟨18036,105104,(-3606),(-1678),(-15219)⟩⟩,
    ⟨99,26,⟨(-13057),93906,498,2119,(-13729)⟩⟩,
    ⟨99,27,⟨(-11),99571,(-1500),953,(-14485)⟩⟩,
    ⟨99,28,⟨12424,105242,(-3434),(-148),(-15242)⟩⟩]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs5_0 : startPairs 11 2 5 rows5 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs5_1 : startPairs 11 2 5 (rows5.drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs5_2 : startPairs 11 2 5 ((rows5.drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs5_3 : startPairs 11 2 6 (((rows5.drop 5).drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs5_4 : allPairs 11 2 ((((rows5.drop 5).drop 5).drop 5).drop 6) = true := by decide +kernel

lemma pairs5 : allPairs 11 2 rows5 = true :=
  combine_pairs 11 2 rows5 5 pairs5_0 (combine_pairs 11 2 (rows5.drop 5) 5 pairs5_1 (combine_pairs 11 2 ((rows5.drop 5).drop 5) 5 pairs5_2 (combine_pairs 11 2 (((rows5.drop 5).drop 5).drop 5) 6 pairs5_3 (pairs5_4))))

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices5_0 : (planes5.take 6).all (priced 11 0 0 rows5 cols5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices5_1 : (planes5.drop 6).all (priced 11 0 0 rows5 cols5) = true := by decide +kernel

lemma prices5 : planes5.all (priced 11 0 0 rows5 cols5) = true :=
  combine_prices planes5 _ 6 prices5_0 (prices5_1)

lemma check5 : verifies 11 0 26 28 0 rows5 cols5 planes5 :=
  ⟨by decide +kernel,by decide +kernel,pairs5,by decide +kernel,prices5⟩

def rows6 : List Entry :=
  [
    ⟨1,2,⟨(-10),7318,559,(-3936),0,26044,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨33870,48477,(-2148),(-10314),3938,13535,0,0,297,0,0,0,0,0,0,0⟩⟩,
    ⟨1,4,⟨9830,29839,0,(-8226),670,8670,0,0,560,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨14,496,1382,(-3184),3,25640,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨3166,5163,533,(-3112),397,26458,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨(-586),37436,(-1108),(-8447),(-1037),12203,0,0,965,0,0,0,0,0,0,0⟩⟩,
    ⟨2,4,⟨(-28081),17887,1881,(-6099),(-8682),423,1560,0,1275,0,0,0,0,1949,0,0⟩⟩,
    ⟨2,5,⟨(-44809),34108,821,(-7606),(-10374),(-6839),2634,0,0,0,0,0,0,2268,0,0⟩⟩,
    ⟨3,1,⟨(-34),(-2247),1464,(-2131),(-3),12907,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨30,3059,391,(-2105),5,15168,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨(-2338),12288,(-380),(-3386),(-969),13705,0,0,0,0,678,0,0,0,0,0⟩⟩,
    ⟨3,4,⟨(-35118),30261,(-135),(-5578),(-7197),(-2810),1060,0,0,0,810,0,0,604,0,0⟩⟩,
    ⟨3,5,⟨(-44655),27336,1150,(-5314),(-9848),(-11665),3880,0,313,0,1390,0,0,735,0,0⟩⟩,
    ⟨3,6,⟨(-49929),41719,197,(-7037),(-10857),(-13700),3855,0,0,0,1970,0,0,764,0,0⟩⟩,
    ⟨4,1,⟨(-10),(-4668),1418,(-1001),0,9172,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨5198,2498,407,(-2061),651,10671,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨(-2922),10900,(-260),(-2890),(-1003),7833,0,0,0,45,123,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-28245),16764,576,(-2981),(-5522),(-4737),1165,0,0,0,104,0,216,281,0,0⟩⟩,
    ⟨4,5,⟨(-35104),20950,943,(-2794),(-6092),(-14112),3367,0,0,0,145,227,138,202,0,0⟩⟩,
    ⟨4,6,⟨(-44667),37313,(-1066),(-5170),(-5953),(-31940),4740,2602,285,0,378,0,405,96,0,0⟩⟩,
    ⟨5,1,⟨3558,(-2354),655,(-916),446,7667,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨2606,6512,(-646),(-1638),147,8209,0,0,0,0,30,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨(-9258),15486,(-218),(-3234),(-2095),1764,0,0,75,0,115,0,87,0,0,0⟩⟩,
    ⟨5,4,⟨(-21360),16974,417,(-2437),(-4056),(-8004),1187,0,0,0,37,134,144,163,0,0⟩⟩,
    ⟨5,5,⟨(-34137),22770,(-1304),(-2541),(-2233),(-32695),3248,3166,0,0,18,0,105,89,0,0⟩⟩,
    ⟨6,1,⟨4646,4992,(-737),(-1147),582,2566,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨(-2482),9733,(-695),(-1659),(-765),(-441),0,0,0,0,15,0,153,0,0,0⟩⟩,
    ⟨6,3,⟨(-14466),15853,(-32),(-1839),(-2331),(-9604),0,0,72,0,7,159,191,0,0,0⟩⟩,
    ⟨6,4,⟨(-23612),15261,(-1188),(-1728),(-582),(-31249),1385,3015,0,0,0,0,133,0,0,0⟩⟩,
    ⟨7,1,⟨(-5290),11856,(-865),(-1393),(-938),(-12063),0,0,0,0,0,0,139,0,0,0⟩⟩,
    ⟨7,2,⟨(-14487),21490,(-371),(-3144),(-3583),(-12121),0,0,218,0,0,0,95,195,0,0⟩⟩,
    ⟨7,3,⟨(-17457),10009,(-1084),(-994),189,(-29038),0,2588,48,0,0,0,23,0,0,0⟩⟩,
    ⟨8,1,⟨(-14466),19779,0,(-2997),(-3113),(-24339),0,0,402,0,0,0,452,0,0,0⟩⟩,
    ⟨8,2,⟨(-14474),10232,(-948),(-1099),(-19),(-32654),0,2066,199,0,0,18,39,0,0,0⟩⟩,
    ⟨9,1,⟨(-14474),9292,(-1816),(-877),1154,(-49057),0,2963,1,0,0,0,0,0,0,0⟩⟩]

def cols6 : ℕ → Column
  | 3 => ⟨26894,650⟩
  | 4 => ⟨13351,2040⟩
  | 5 => ⟨6957,2000⟩
  | 6 => ⟨3627,1347⟩
  | 7 => ⟨1818,425⟩
  | _ => ⟨10,0⟩

def planes6 : List Ticket :=
  [
    ⟨97,29,⟨69,135291,(-2750),(-2655),(-16901)⟩⟩,
    ⟨98,29,⟨(-2909),135291,(-2365),(-2075),(-16901)⟩⟩,
    ⟨99,29,⟨(-5157),135291,(-2038),(-1586),(-16901)⟩⟩]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs6_0 : startPairs 11 3 5 rows6 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs6_1 : startPairs 11 3 4 (rows6.drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs6_2 : startPairs 11 3 4 ((rows6.drop 5).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs6_3 : startPairs 11 3 5 (((rows6.drop 5).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs6_4 : startPairs 11 3 6 ((((rows6.drop 5).drop 4).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs6_5 : allPairs 11 3 (((((rows6.drop 5).drop 4).drop 4).drop 5).drop 6) = true := by decide +kernel

lemma pairs6 : allPairs 11 3 rows6 = true :=
  combine_pairs 11 3 rows6 5 pairs6_0 (combine_pairs 11 3 (rows6.drop 5) 4 pairs6_1 (combine_pairs 11 3 ((rows6.drop 5).drop 4) 4 pairs6_2 (combine_pairs 11 3 (((rows6.drop 5).drop 4).drop 4) 5 pairs6_3 (combine_pairs 11 3 ((((rows6.drop 5).drop 4).drop 4).drop 5) 6 pairs6_4 (pairs6_5)))))

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices6 : planes6.all (priced 11 0 0 rows6 cols6) = true := by decide +kernel

lemma check6 : verifies 11 0 29 29 0 rows6 cols6 planes6 :=
  ⟨by decide +kernel,by decide +kernel,pairs6,by decide +kernel,prices6⟩

def rows7 : List Entry :=
  [
    ⟨1,2,⟨(-40419),(-33337),(-24493),28920,0,86795,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨99421,(-44215),(-22641),22289,17480,141089,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,4,⟨(-12115),171826,(-30592),(-16255),(-5802),88605,0,0,9340,0,0,0,0,0,0,0⟩⟩,
    ⟨1,5,⟨(-144659),0,(-223),(-8764),(-30428),33068,8586,0,17398,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨(-40419),50994,(-35886),20787,0,110855,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨29501,31154,(-30251),14679,8740,139542,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨47349,171060,(-34686),(-11724),10862,119408,0,0,109,0,0,0,0,0,0,0⟩⟩,
    ⟨2,4,⟨(-213690),55885,(-9442),(-5924),(-48543),55036,0,0,10552,0,0,0,0,8166,0,0⟩⟩,
    ⟨2,5,⟨(-345477),12486,11399,(-11508),(-81048),(-30091),17453,0,7806,0,0,0,0,16487,0,0⟩⟩,
    ⟨2,6,⟨(-381364),(-24882),26976,(-17053),(-85296),(-73920),37935,0,5969,0,0,0,0,17075,0,0⟩⟩,
    ⟨3,1,⟨(-40419),90261,(-35886),17407,0,68221,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨(-40419),58626,(-29592),15666,0,66044,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨(-30763),76563,(-28756),7808,1207,76082,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,4,⟨(-116451),49738,(-13281),124,(-15912),37333,0,0,1843,0,4565,0,0,0,0,0⟩⟩,
    ⟨3,5,⟨(-332589),82278,3835,(-11054),(-61556),(-64976),17160,0,1413,0,7893,0,0,4351,0,0⟩⟩,
    ⟨3,6,⟨(-356905),83509,19416,(-23002),(-72335),(-114596),36953,0,2634,0,3301,1057,0,8076,0,0⟩⟩,
    ⟨3,7,⟨(-480307),330521,6923,(-59643),(-82133),(-328951),49224,19673,4469,0,5537,0,0,8945,0,0⟩⟩,
    ⟨4,1,⟨(-19),149661,(-38747),5338,5050,65652,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨10029,122095,(-30251),(-541),6306,66273,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨(-37123),155390,(-33168),(-4961),(-1475),76545,0,0,0,0,629,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-237137),77596,(-5011),(-2170),(-38673),(-30100),8668,0,0,0,1013,0,2251,1422,0,0⟩⟩,
    ⟨4,5,⟨(-273248),42535,14250,3744,(-32197),(-139241),20997,0,0,0,604,4991,0,0,0,0⟩⟩,
    ⟨4,6,⟨(-357921),75713,8502,(-15721),(-29062),(-294216),32534,26954,1497,0,0,0,1282,1923,0,0⟩⟩,
    ⟨5,1,⟨79317,234107,(-43968),(-14258),14967,85830,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨23557,265908,(-44786),(-18824),7997,77723,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨(-128979),267318,(-29735),(-23659),(-16536),5863,0,0,0,0,656,0,765,0,0,0⟩⟩,
    ⟨5,4,⟨(-201033),163125,(-5266),(-11631),(-25316),(-84355),10949,0,111,0,103,2367,969,429,0,0⟩⟩,
    ⟨5,5,⟨(-283993),140945,(-8614),(-17476),(-6990),(-279229),19626,28884,0,0,0,0,218,437,0,0⟩⟩,
    ⟨6,1,⟨69341,386309,(-58424),(-33191),13720,77043,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨(-77387),419837,(-54034),(-33280),(-7261),10605,0,0,0,0,0,0,1320,0,0,0⟩⟩,
    ⟨6,3,⟨(-164915),319843,(-25472),(-26542),(-18949),(-77307),0,0,325,0,0,1563,1531,0,0,0⟩⟩,
    ⟨6,4,⟨(-235367),244026,(-22099),(-27701),(-431),(-268006),7622,27183,0,0,31,0,0,0,0,0⟩⟩,
    ⟨7,1,⟨(-42619),597932,(-74397),(-52140),(-1101),(-28399),0,0,0,0,0,0,413,0,0,0⟩⟩,
    ⟨7,2,⟨(-164907),523452,(-46958),(-49438),(-23097),(-91122),0,0,0,0,0,472,1115,758,0,0⟩⟩,
    ⟨7,3,⟨(-235385),392454,(-38012),(-42609),489,(-292807),0,27910,0,0,0,0,57,0,0,0⟩⟩,
    ⟨8,1,⟨(-164915),699894,(-61160),(-73129),(-25001),(-178859),0,0,2173,0,0,0,3633,0,0,0⟩⟩,
    ⟨8,2,⟨(-164915),569346,(-56126),(-61133),475,(-251820),0,16333,296,0,0,0,0,0,0,0⟩⟩,
    ⟨9,1,⟨(-164915),692687,(-72052),(-74328),5313,(-396524),0,20875,0,0,0,0,0,0,0,0⟩⟩]

def cols7 : ℕ → Column
  | 3 => ⟨227332,9680⟩
  | 4 => ⟨138955,13582⟩
  | 5 => ⟨98850,9439⟩
  | 6 => ⟨71543,6466⟩
  | 7 => ⟨55981,1524⟩
  | _ => ⟨40419,0⟩

def planes7 : List Ticket :=
  [
    ⟨97,30,⟨(-39),1005601,0,(-89200),(-85280)⟩⟩,
    ⟨98,30,⟨(-103922),1005601,4664,(-68833),(-85280)⟩⟩,
    ⟨99,30,⟨(-196134),1005601,8479,(-50349),(-85280)⟩⟩]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs7_0 : startPairs 11 4 5 rows7 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs7_1 : startPairs 11 4 4 (rows7.drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs7_2 : startPairs 11 4 4 ((rows7.drop 5).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs7_3 : startPairs 11 4 5 (((rows7.drop 5).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs7_4 : startPairs 11 4 5 ((((rows7.drop 5).drop 4).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs7_5 : startPairs 11 4 8 (((((rows7.drop 5).drop 4).drop 4).drop 5).drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs7_6 : allPairs 11 4 ((((((rows7.drop 5).drop 4).drop 4).drop 5).drop 5).drop 8) = true := by decide +kernel

lemma pairs7 : allPairs 11 4 rows7 = true :=
  combine_pairs 11 4 rows7 5 pairs7_0 (combine_pairs 11 4 (rows7.drop 5) 4 pairs7_1 (combine_pairs 11 4 ((rows7.drop 5).drop 4) 4 pairs7_2 (combine_pairs 11 4 (((rows7.drop 5).drop 4).drop 4) 5 pairs7_3 (combine_pairs 11 4 ((((rows7.drop 5).drop 4).drop 4).drop 5) 5 pairs7_4 (combine_pairs 11 4 (((((rows7.drop 5).drop 4).drop 4).drop 5).drop 5) 8 pairs7_5 (pairs7_6))))))

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices7 : planes7.all (priced 11 0 0 rows7 cols7) = true := by decide +kernel

lemma check7 : verifies 11 0 30 30 0 rows7 cols7 planes7 :=
  ⟨by decide +kernel,by decide +kernel,pairs7,by decide +kernel,prices7⟩

def rows8 : List Entry :=
  [
    ⟨1,2,⟨348828,(-35397),(-39103),37253,4220,214766,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨490892,(-57738),(-11752),23165,21978,142257,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,4,⟨650692,150000,(-14055),(-19589),41953,135217,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,5,⟨12317,67721,20259,(-21178),(-74437),47477,0,0,35663,0,0,0,0,0,0,0⟩⟩,
    ⟨1,6,⟨(-9),0,51433,(-33605),(-81451),(-15717),25554,0,40961,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨404628,112035,(-65108),18186,11195,258907,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨281308,30844,(-30662),19463,(-4220),166029,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨344740,148590,(-22545),(-13858),3709,145767,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,4,⟨138044,443414,(-33012),(-60076),(-37369),128586,0,0,15241,0,0,0,0,0,0,0⟩⟩,
    ⟨2,5,⟨(-122510),135582,31213,(-42977),(-105693),(-21487),34416,0,15663,0,0,0,0,15975,0,0⟩⟩,
    ⟨2,6,⟨(-160996),(-13665),73707,(-41920),(-138284),(-118529),51509,0,21163,0,0,0,0,26794,0,0⟩⟩,
    ⟨2,7,⟨(-188610),56534,90872,(-63750),(-142698),(-184161),69481,0,16177,0,0,0,0,29544,0,0⟩⟩,
    ⟨3,1,⟨315068,179075,(-65108),16254,0,139206,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨296244,131924,(-45133),5270,(-2353),145949,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨317772,78112,(-25159),948,338,126048,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,4,⟨253300,102386,(-6819),(-15255),(-12681),64545,0,0,0,0,4960,0,0,0,0,0⟩⟩,
    ⟨3,5,⟨(-122692),24383,41289,(-18887),(-101229),(-110355),34083,0,1497,0,9541,0,0,10358,0,0⟩⟩,
    ⟨3,6,⟨(-141158),154105,60998,(-50256),(-104413),(-210313),60956,0,2848,0,0,3960,0,13459,0,0⟩⟩,
    ⟨3,7,⟨(-332373),279816,86841,(-74856),(-129873),(-399460),75847,6879,1968,0,5911,0,0,10355,10139,0⟩⟩,
    ⟨4,1,⟨418532,282200,(-65108),(-21763),12933,163849,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨377740,223072,(-45133),(-20770),7834,122682,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨358676,229903,(-36387),(-27659),5451,111109,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-1316),149728,10116,(-29940),(-62565),(-34078),16105,0,0,0,3049,0,3671,1514,0,881⟩⟩,
    ⟨4,5,⟨(-41712),83933,45300,(-15490),(-46681),(-221516),33850,0,54,0,0,4602,0,0,6568,0⟩⟩,
    ⟨4,6,⟨(-350477),539999,15880,(-95732),(-69060),(-782881),57964,67441,2703,0,0,0,0,7281,0,0⟩⟩,
    ⟨5,1,⟨430644,438461,(-78719),(-44863),14447,128819,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨432852,444092,(-65542),(-58189),14723,128479,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨223156,470384,(-42594),(-68006),(-18633),41094,0,0,0,0,1141,0,149,0,0,0⟩⟩,
    ⟨5,4,⟨39094,311316,11138,(-51272),(-39401),(-155534),19613,0,0,0,443,4805,1180,0,0,790⟩⟩,
    ⟨5,5,⟨(-85724),257521,7792,(-59073),(-666),(-513931),33079,54527,0,0,0,0,42,28,0,0⟩⟩,
    ⟨6,1,⟨443460,746790,(-112888),(-85508),16049,132242,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨275068,799450,(-89778),(-103470),(-9522),58389,0,0,0,0,253,0,996,0,0,0⟩⟩,
    ⟨6,3,⟨79476,623805,(-29849),(-90429),(-35892),(-126269),0,0,1631,0,0,3072,2406,0,0,0⟩⟩,
    ⟨6,4,⟨(-48780),477827,(-20495),(-88641),(-47),(-498002),15017,51079,301,0,0,0,0,0,0,0⟩⟩,
    ⟨7,1,⟨348764,1094592,(-132593),(-137048),4212,(-42987),0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,2,⟨79464,1007013,(-75661),(-135263),(-37894),(-176564),0,0,775,0,0,1895,1146,768,0,0⟩⟩,
    ⟨7,3,⟨(-48785),696979,(-49446),(-116034),(-917),(-512677),0,51181,0,0,0,0,636,0,0,0⟩⟩,
    ⟨8,1,⟨79476,1272889,(-102925),(-180620),(-50555),(-261908),0,0,4566,0,0,0,4298,993,755,0⟩⟩,
    ⟨8,2,⟨79476,1034678,(-91255),(-157427),2044,(-438180),0,31734,572,0,0,0,0,0,0,331⟩⟩,
    ⟨9,1,⟨79476,1163060,(-115785),(-177323),9105,(-677620),0,40104,1550,0,0,0,0,0,0,0⟩⟩]

def cols8 : ℕ → Column
  | 3 => ⟨31462,1249⟩
  | 4 => ⟨(-152639),21105⟩
  | 5 => ⟨(-205345),8113⟩
  | 6 => ⟨(-256170),6040⟩
  | 7 => ⟨(-285619),314⟩
  | _ => ⟨(-315068),0⟩

def planes8 : List Ticket :=
  [
    ⟨97,31,⟨200173,1679330,0,215692,(-524984)⟩⟩,
    ⟨98,31,⟨73,1679330,10878,257587,(-524984)⟩⟩,
    ⟨99,31,⟨(-188418),1679330,21030,297307,(-524984)⟩⟩]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs8_0 : startPairs 11 5 5 rows8 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs8_1 : startPairs 11 5 4 (rows8.drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs8_2 : startPairs 11 5 4 ((rows8.drop 5).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs8_3 : startPairs 11 5 4 (((rows8.drop 5).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs8_4 : startPairs 11 5 5 ((((rows8.drop 5).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs8_5 : startPairs 11 5 6 (((((rows8.drop 5).drop 4).drop 4).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs8_6 : allPairs 11 5 ((((((rows8.drop 5).drop 4).drop 4).drop 4).drop 5).drop 6) = true := by decide +kernel

lemma pairs8 : allPairs 11 5 rows8 = true :=
  combine_pairs 11 5 rows8 5 pairs8_0 (combine_pairs 11 5 (rows8.drop 5) 4 pairs8_1 (combine_pairs 11 5 ((rows8.drop 5).drop 4) 4 pairs8_2 (combine_pairs 11 5 (((rows8.drop 5).drop 4).drop 4) 4 pairs8_3 (combine_pairs 11 5 ((((rows8.drop 5).drop 4).drop 4).drop 4) 5 pairs8_4 (combine_pairs 11 5 (((((rows8.drop 5).drop 4).drop 4).drop 4).drop 5) 6 pairs8_5 (pairs8_6))))))

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices8 : planes8.all (priced 11 0 0 rows8 cols8) = true := by decide +kernel

lemma check8 : verifies 11 0 31 31 0 rows8 cols8 planes8 :=
  ⟨by decide +kernel,by decide +kernel,pairs8,by decide +kernel,prices8⟩

def rows9 : List Entry :=
  [
    ⟨1,2,⟨(-10),(-2746),(-3446),3099,0,13256,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨(-10),(-4789),(-3122),2639,0,10860,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,4,⟨(-10),(-6189),(-3083),2319,0,8651,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,5,⟨(-9922),12677,(-5204),12,(-1526),10206,0,0,287,0,0,0,0,0,0,0⟩⟩,
    ⟨1,6,⟨(-35467),3543,(-2689),37,(-6988),(-1985),934,0,1503,0,0,0,0,0,0,0⟩⟩,
    ⟨1,7,⟨(-31565),0,(-206),820,(-5424),(-19330),2329,0,773,0,0,3076,0,0,0,0⟩⟩,
    ⟨1,8,⟨(-23463),2765,(-589),(-386),(-3838),(-16418),2196,0,861,0,0,2322,0,0,0,0⟩⟩,
    ⟨2,1,⟨(-10),7757,(-4275),1641,0,18909,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨(-10),1817,(-3408),2521,0,12435,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨(-10),518,(-3350),2062,0,10619,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,4,⟨(-10),(-910),(-3213),1835,0,8329,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,5,⟨(-12650),9789,(-3804),198,(-2018),4480,26,0,0,0,0,0,0,219,0,0⟩⟩,
    ⟨2,6,⟨(-27214),566,(-1502),407,(-6188),(-5746),1558,0,140,0,0,0,0,1080,0,0⟩⟩,
    ⟨2,7,⟨(-38250),8333,(-436),570,(-4614),(-37644),2757,1661,158,0,0,1673,0,37,0,0⟩⟩,
    ⟨2,8,⟨(-28915),1568,0,778,(-3908),(-25825),2602,597,384,0,0,1291,0,0,0,0⟩⟩,
    ⟨3,1,⟨(-10),10930,(-4099),1583,0,14754,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨(-10),8000,(-3764),1648,0,12001,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨(-10),5402,(-3447),1648,0,9337,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,4,⟨(-1890),12255,(-4190),499,(-235),8610,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,5,⟨(-20368),8646,(-2405),371,(-3862),(-2964),1102,0,0,2,77,0,0,366,0,0⟩⟩,
    ⟨3,6,⟨(-22224),2719,(-686),1439,(-3235),(-14089),1672,0,156,0,0,706,0,45,0,0⟩⟩,
    ⟨3,7,⟨(-31499),4549,(-588),1026,(-3329),(-30057),2408,1489,73,0,0,589,0,0,0,0⟩⟩,
    ⟨4,1,⟨(-10),14529,(-3994),1454,0,10881,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨(-10),12058,(-3683),1379,0,8487,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨(-10),10135,(-3491),1278,0,6280,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨(-12018),13043,(-3078),569,(-2295),1175,721,0,0,0,0,0,397,0,0,0⟩⟩,
    ⟨4,5,⟨(-18486),13285,(-1895),686,(-2581),(-10465),1335,0,0,0,57,378,0,0,0,0⟩⟩,
    ⟨4,6,⟨(-25308),20749,(-3802),(-807),(-754),(-32260),1135,3132,0,0,0,0,0,68,0,0⟩⟩,
    ⟨5,1,⟨(-10),18590,(-3994),1388,0,6759,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨270,16782,(-3812),1188,35,4969,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨(-1506),25353,(-4628),(-184),(-187),3662,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,4,⟨(-14734),19300,(-2424),621,(-1942),(-9005),895,0,12,0,0,291,28,0,0,0⟩⟩,
    ⟨5,5,⟨(-26927),19056,(-3511),(-226),(-206),(-37008),1440,3905,0,0,0,0,18,6,0,0⟩⟩,
    ⟨6,1,⟨2670,23600,(-4018),699,335,4913,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨(-554),30982,(-4947),(-155),(-68),2772,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,3,⟨(-12864),36075,(-4012),(-795),(-1681),(-7474),391,0,22,0,0,170,26,0,0,0⟩⟩,
    ⟨6,4,⟨(-20891),30062,(-4353),(-998),53,(-29506),684,2998,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,1,⟨5638,36687,(-5440),(-553),706,2275,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,2,⟨(-12864),49681,(-5059),(-2167),(-2423),(-4883),0,0,27,0,0,17,20,107,0,0⟩⟩,
    ⟨7,3,⟨(-20886),44901,(-5494),(-2166),23,(-30667),151,2980,13,0,0,0,0,0,0,0⟩⟩,
    ⟨8,1,⟨(-12858),64518,(-5980),(-3322),(-1630),(-7538),0,0,0,0,0,0,12,0,0,0⟩⟩,
    ⟨8,2,⟨(-12858),41410,(-5367),(-1257),809,(-25515),0,2415,0,0,0,0,0,0,0,0⟩⟩,
    ⟨9,1,⟨(-12858),68574,(-7179),(-3891),(-7),(-25764),0,1650,51,0,0,0,0,0,0,0⟩⟩]

def cols9 : ℕ → Column
  | 3 => ⟨17713,344⟩
  | 4 => ⟨9552,647⟩
  | 5 => ⟨6166,268⟩
  | 6 => ⟨3222,268⟩
  | 7 => ⟨1616,0⟩
  | _ => ⟨10,0⟩

def planes9 : List Ticket :=
  [
    ⟨97,32,⟨26543,89940,25004,(-35282),(-11232)⟩⟩,
    ⟨97,33,⟨25911,90364,25128,(-34035),(-11258)⟩⟩,
    ⟨97,34,⟨32280,91766,25094,(-34167),(-11447)⟩⟩,
    ⟨98,32,⟨6862,89940,26440,(-32681),(-11232)⟩⟩,
    ⟨98,33,⟨10584,90364,26457,(-32308),(-11258)⟩⟩,
    ⟨98,34,⟨18056,91766,26094,(-32380),(-11447)⟩⟩,
    ⟨99,32,⟨(-11790),89940,27802,(-30253),(-11232)⟩⟩,
    ⟨99,33,⟨27,90364,27209,(-31043),(-11258)⟩⟩,
    ⟨99,34,⟨14040,91766,25518,(-31233),(-11447)⟩⟩]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs9_0 : startPairs 11 8 4 rows9 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs9_1 : startPairs 11 8 4 (rows9.drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs9_2 : startPairs 11 8 4 ((rows9.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs9_3 : startPairs 11 8 4 (((rows9.drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs9_4 : startPairs 11 8 4 ((((rows9.drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs9_5 : startPairs 11 8 5 (((((rows9.drop 4).drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs9_6 : startPairs 11 8 6 ((((((rows9.drop 4).drop 4).drop 4).drop 4).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs9_7 : allPairs 11 8 (((((((rows9.drop 4).drop 4).drop 4).drop 4).drop 4).drop 5).drop 6) = true := by decide +kernel

lemma pairs9 : allPairs 11 8 rows9 = true :=
  combine_pairs 11 8 rows9 4 pairs9_0 (combine_pairs 11 8 (rows9.drop 4) 4 pairs9_1 (combine_pairs 11 8 ((rows9.drop 4).drop 4) 4 pairs9_2 (combine_pairs 11 8 (((rows9.drop 4).drop 4).drop 4) 4 pairs9_3 (combine_pairs 11 8 ((((rows9.drop 4).drop 4).drop 4).drop 4) 4 pairs9_4 (combine_pairs 11 8 (((((rows9.drop 4).drop 4).drop 4).drop 4).drop 4) 5 pairs9_5 (combine_pairs 11 8 ((((((rows9.drop 4).drop 4).drop 4).drop 4).drop 4).drop 5) 6 pairs9_6 (pairs9_7)))))))

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices9_0 : (planes9.take 6).all (priced 11 0 0 rows9 cols9) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices9_1 : (planes9.drop 6).all (priced 11 0 0 rows9 cols9) = true := by decide +kernel

lemma prices9 : planes9.all (priced 11 0 0 rows9 cols9) = true :=
  combine_prices planes9 _ 6 prices9_0 (prices9_1)

lemma check9 : verifies 11 0 32 34 0 rows9 cols9 planes9 :=
  ⟨by decide +kernel,by decide +kernel,pairs9,by decide +kernel,prices9⟩

def rows10 : List Entry :=
  [
    ⟨1,2,⟨0,0,0,0,0,(-3),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,3,⟨0,0,0,0,0,(-4),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,4,⟨0,0,0,0,0,(-5),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,5,⟨0,0,0,0,0,(-6),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,6,⟨0,0,0,0,0,(-7),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,7,⟨0,0,0,0,0,(-8),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨1,8,⟨0,0,0,0,0,(-9),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,1,⟨0,0,0,0,0,(-3),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,2,⟨0,0,0,0,0,(-4),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,3,⟨0,0,0,0,0,(-5),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,4,⟨0,0,0,0,0,(-6),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,5,⟨0,0,0,0,0,(-7),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,6,⟨0,0,0,0,0,(-8),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,7,⟨0,0,0,0,0,(-9),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨2,8,⟨0,0,0,0,0,(-10),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,1,⟨0,0,0,0,0,(-4),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,2,⟨0,0,0,0,0,(-5),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,3,⟨0,0,0,0,0,(-6),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,4,⟨0,0,0,0,0,(-7),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,5,⟨0,0,0,0,0,(-8),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,6,⟨0,0,0,0,0,(-9),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨3,7,⟨0,0,0,0,0,(-10),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,1,⟨0,0,0,0,0,(-5),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,2,⟨0,0,0,0,0,(-6),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,3,⟨0,0,0,0,0,(-7),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,4,⟨0,0,0,0,0,(-8),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,5,⟨0,0,0,0,0,(-9),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨4,6,⟨0,0,0,0,0,(-10),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,1,⟨0,0,0,0,0,(-6),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,2,⟨0,0,0,0,0,(-7),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,3,⟨0,0,0,0,0,(-8),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,4,⟨0,0,0,0,0,(-9),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨5,5,⟨0,0,0,0,0,(-10),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,1,⟨0,0,0,0,0,(-7),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,2,⟨0,0,0,0,0,(-8),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,3,⟨0,0,0,0,0,(-9),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨6,4,⟨0,0,0,0,0,(-10),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,1,⟨0,0,0,0,0,(-8),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,2,⟨0,0,0,0,0,(-9),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨7,3,⟨0,0,0,0,0,(-10),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨8,1,⟨0,0,0,0,0,(-9),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨8,2,⟨0,0,0,0,0,(-10),0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨9,1,⟨0,0,0,0,0,(-10),0,1,0,0,0,0,0,0,0,0⟩⟩]

def cols10 : ℕ → Column
  | 3 => ⟨(-3),0⟩
  | 4 => ⟨(-4),0⟩
  | 5 => ⟨(-5),0⟩
  | 6 => ⟨(-6),0⟩
  | 7 => ⟨(-7),0⟩
  | _ => ⟨(-8),0⟩

def planes10 : List Ticket :=
  [
    ⟨97,35,⟨197,30,(-13),(-23),(-11)⟩⟩,
    ⟨97,36,⟨197,30,(-13),(-23),(-11)⟩⟩,
    ⟨97,37,⟨197,30,(-13),(-23),(-11)⟩⟩,
    ⟨97,38,⟨197,30,(-13),(-23),(-11)⟩⟩,
    ⟨97,39,⟨197,30,(-13),(-23),(-11)⟩⟩,
    ⟨98,35,⟨198,30,(-13),(-23),(-11)⟩⟩,
    ⟨98,36,⟨198,30,(-13),(-23),(-11)⟩⟩,
    ⟨98,37,⟨198,30,(-13),(-23),(-11)⟩⟩,
    ⟨98,38,⟨198,30,(-13),(-23),(-11)⟩⟩,
    ⟨98,39,⟨198,30,(-13),(-23),(-11)⟩⟩,
    ⟨99,35,⟨199,30,(-13),(-23),(-11)⟩⟩,
    ⟨99,36,⟨199,30,(-13),(-23),(-11)⟩⟩,
    ⟨99,37,⟨199,30,(-13),(-23),(-11)⟩⟩,
    ⟨99,38,⟨199,30,(-13),(-23),(-11)⟩⟩,
    ⟨99,39,⟨199,30,(-13),(-23),(-11)⟩⟩]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs10_0 : startPairs 11 13 4 rows10 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs10_1 : startPairs 11 13 4 (rows10.drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs10_2 : startPairs 11 13 4 ((rows10.drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs10_3 : startPairs 11 13 4 (((rows10.drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs10_4 : startPairs 11 13 4 ((((rows10.drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs10_5 : startPairs 11 13 5 (((((rows10.drop 4).drop 4).drop 4).drop 4).drop 4) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs10_6 : startPairs 11 13 6 ((((((rows10.drop 4).drop 4).drop 4).drop 4).drop 4).drop 5) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma pairs10_7 : allPairs 11 13 (((((((rows10.drop 4).drop 4).drop 4).drop 4).drop 4).drop 5).drop 6) = true := by decide +kernel

lemma pairs10 : allPairs 11 13 rows10 = true :=
  combine_pairs 11 13 rows10 4 pairs10_0 (combine_pairs 11 13 (rows10.drop 4) 4 pairs10_1 (combine_pairs 11 13 ((rows10.drop 4).drop 4) 4 pairs10_2 (combine_pairs 11 13 (((rows10.drop 4).drop 4).drop 4) 4 pairs10_3 (combine_pairs 11 13 ((((rows10.drop 4).drop 4).drop 4).drop 4) 4 pairs10_4 (combine_pairs 11 13 (((((rows10.drop 4).drop 4).drop 4).drop 4).drop 4) 5 pairs10_5 (combine_pairs 11 13 ((((((rows10.drop 4).drop 4).drop 4).drop 4).drop 4).drop 5) 6 pairs10_6 (pairs10_7)))))))

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices10_0 : (planes10.take 6).all (priced 11 0 0 rows10 cols10) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices10_1 : ((planes10.drop 6).take 6).all (priced 11 0 0 rows10 cols10) = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2500 in
lemma prices10_2 : ((planes10.drop 6).drop 6).all (priced 11 0 0 rows10 cols10) = true := by decide +kernel

lemma prices10 : planes10.all (priced 11 0 0 rows10 cols10) = true :=
  combine_prices planes10 _ 6 prices10_0 (combine_prices (planes10.drop 6) _ 6 prices10_1 (prices10_2))

lemma check10 : verifies 11 0 35 39 0 rows10 cols10 planes10 :=
  ⟨by decide +kernel,by decide +kernel,pairs10,by decide +kernel,prices10⟩

lemma clash (b : Frame) : False := by
  have lo := b.qlo
  have hi := q_bound b
  rcases b.side with ⟨ha,hk,stop⟩ | ⟨ha,hk⟩
  · by_cases s : b.q ≤ 28
    · exact exclusion b 10 1 26 28 0 rows3 cols3 planes3 check3 (by decide) ha hk (by omega) (by omega)
    · exact exclusion b 10 1 29 29 22851 rows4 cols4 planes4 check4 (by decide) ha hk (by omega) (by omega)
  rcases show b.k = 1 ∨ b.k = 0 by omega with hk|hk
  · by_cases s : b.q ≤ 29
    · exact exclusion b 11 1 26 29 0 rows0 cols0 planes0 check0 (by decide) ha hk (by omega) (by omega)
    by_cases t : b.q ≤ 30
    · exact exclusion b 11 1 30 30 0 rows1 cols1 planes1 check1 (by decide) ha hk (by omega) (by omega)
    · exact exclusion b 11 1 31 39 0 rows2 cols2 planes2 check2 (by decide) ha hk (by omega) (by omega)
  by_cases s : b.q ≤ 28
  · exact exclusion b 11 0 26 28 0 rows5 cols5 planes5 check5 (by decide) ha hk (by omega) (by omega)
  by_cases t : b.q ≤ 29
  · exact exclusion b 11 0 29 29 0 rows6 cols6 planes6 check6 (by decide) ha hk (by omega) (by omega)
  by_cases u : b.q ≤ 30
  · exact exclusion b 11 0 30 30 0 rows7 cols7 planes7 check7 (by decide) ha hk (by omega) (by omega)
  by_cases v : b.q ≤ 31
  · exact exclusion b 11 0 31 31 0 rows8 cols8 planes8 check8 (by decide) ha hk (by omega) (by omega)
  by_cases w : b.q ≤ 34
  · exact exclusion b 11 0 32 34 0 rows9 cols9 planes9 check9 (by decide) ha hk (by omega) (by omega)
  · exact exclusion b 11 0 35 39 0 rows10 cols10 planes10 check10 (by decide) ha hk (by omega) (by omega)

end Family

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1.H1 :=
  Family.reduce_to_frame Family.clash
